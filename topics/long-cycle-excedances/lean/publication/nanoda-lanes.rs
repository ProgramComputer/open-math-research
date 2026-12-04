// Scheduler for the pinned nanoda_lib. Each process loads the
// complete export. Only the outer loop over declarations is partitioned.
use nanoda_lib::util::Config;
use std::io::{BufWriter, Write};
use std::path::Path;
use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};
use std::sync::Mutex;
use std::thread;

fn main() {
    let args: Vec<_> = std::env::args().collect();
    assert_eq!(args.len(), 5);
    let selected = |i: usize| {
        let arithmetic = [60416, 60423, 61082, 61089].contains(&i);
        match args[4].as_str() {
            "all" => true,
            "ordinary" => !arithmetic,
            "arithmetic" => arithmetic,
            _ => panic!("unknown job"),
        }
    };
    let lane: usize = args[1].parse().unwrap();
    let lanes: usize = args[2].parse().unwrap();
    assert!(lane < lanes);
    let cfg = Config::try_from(Path::new(&args[3])).unwrap();
    let (export, skipped) = cfg.to_export_file().unwrap();
    assert!(skipped.is_empty());
    let n = export.declars.len();
    assert_eq!(n, 572831);
    let mut order = BufWriter::new(std::fs::File::create("order.txt").unwrap());
    for key in export.declars.keys() {
        writeln!(order, "{key:?}").unwrap();
    }
    order.flush().unwrap();
    let next = AtomicUsize::new(lane);
    let checked = Mutex::new(Vec::new());
    thread::scope(|scope| {
        let mut workers = Vec::new();
        for _ in 0..1 {
            workers.push(thread::Builder::new().stack_size(1usize << 33).spawn_scoped(scope, || loop {
                let idx = next.fetch_add(lanes, Relaxed);
                if idx >= n { break; }
                if !selected(idx) { continue; }
                let (_, decl) = export.declars.get_index(idx).unwrap();
                eprintln!("Checking {idx}");
                export.check_declar(decl);
                let mut done = checked.lock().unwrap();
                done.push(idx);
                if done.len() % 250 == 0 {
                    eprintln!("Lane {lane} checked {} declarations", done.len());
                }
            }).unwrap());
        }
        for worker in workers { worker.join().unwrap(); }
    });
    let mut actual = checked.into_inner().unwrap();
    actual.sort_unstable();
    assert!(actual.iter().copied().eq((lane..n).step_by(lanes).filter(|&i| selected(i))));
    let mut out = BufWriter::new(std::fs::File::create("checked.txt").unwrap());
    for entry in &actual { writeln!(out, "{entry}").unwrap(); }
    out.flush().unwrap();
    println!("Checked {} declarations in lane {lane} of {lanes}", actual.len());
}
