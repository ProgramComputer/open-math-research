"""Package the exact sources after a stable rebuild, or reconstitute them from Git."""
from hashlib import sha256
from pathlib import Path
import gzip, io, json, re, shutil, sys, tarfile, zipfile

VISIBLE = {'OriginalLongCycleExcedance', 'OriginalLongCycleExcedanceStatement',
           'RepositoryOriginalAllCutoffs', 'LiteralCycleLengthStatement',
           'OriginalCompleteAtLeastEight', 'AuditLongCycleAll'}
EXTERNAL = {'Cluster','LongCycleBounds','LongCycleFinite','LongCycles','Statement'}

def path(n):
    if not re.fullmatch(r'\w+(?:\.\w+)*', n):
        raise ValueError(n)
    return n.replace('.', '/') + '.lean'

def read(source, manifest):
    hashes = json.loads(manifest.read_text())
    if len(hashes) != 9614 or not VISIBLE <= hashes.keys():
        raise ValueError('Unexpected proof inventory')
    for n,h in sorted(hashes.items()):
        data=(source/path(n)).read_bytes()
        if sha256(data).hexdigest()!=h:
            raise ValueError(n)
        yield n,data

def pack(source, package, manifest):
    package.mkdir()
    shutil.copyfile(manifest,package/'modules.json')
    outputs={}
    try:
        for n,data in read(source,manifest):
            if n in VISIBLE:
                (package/path(n)).write_bytes(data)
                continue
            group=('fixed' if n.split('.')[0] in EXTERNAL else
                   'finite' if n.startswith(('Physical','Finite','Occupation')) else 'analytic')
            if group not in outputs:
                stream=(package/(group+'.tar.gz')).open('wb')
                gz=gzip.GzipFile(filename='',mode='wb',fileobj=stream,mtime=0,compresslevel=6)
                outputs[group]=(tarfile.open(fileobj=gz,mode='w|'),gz,stream)
            member=tarfile.TarInfo(path(n))
            member.size=len(data)
            outputs[group][0].addfile(member,io.BytesIO(data))
    finally:
        for streams in outputs.values():
            for stream in streams:
                stream.close()

def unpack(package, dest):
    expected={path(n) for n in json.loads((package/'modules.json').read_text())}
    dest.mkdir()
    for n in VISIBLE:
        expected.remove(path(n))
        shutil.copyfile(package/path(n),dest/path(n))
    for part in ('fixed','finite','analytic'):
        with tarfile.open(package/(part+'.tar.gz'),mode='r|gz') as tar:
            for entry in tar:
                if not entry.isfile() or entry.name not in expected:
                    raise ValueError(entry.name)
                expected.remove(entry.name)
                p=dest/entry.name
                p.parent.mkdir(parents=True,exist_ok=True)
                p.write_bytes(tar.extractfile(entry).read())
    if expected:
        raise ValueError(expected)
    for _ in read(dest,package/'modules.json'):
        pass
    shutil.copyfile(package/'modules.json',dest/'modules.json')

def archive(source,output):
    with zipfile.ZipFile(output,'x') as z:
        for n,data in read(source,source/'modules.json'):
            info=zipfile.ZipInfo(path(n))
            if n.split('.')[0] in EXTERNAL:
                info.comment=b'Bowen Zuo, Apache-2.0. Stable port by ProgramComputer. See AuditLongCycleAll.lean for notices.'
            z.writestr(info,data,compress_type=zipfile.ZIP_DEFLATED,compresslevel=6)
    with zipfile.ZipFile(output) as z:
        expected=json.loads((source/'modules.json').read_text())
        if z.namelist()!=[path(n) for n in sorted(expected)]:
            raise ValueError('Archive file list mismatch')
        for n,h in expected.items():
            if sha256(z.read(path(n))).hexdigest()!=h:
                raise ValueError(n)
    print(sha256(output.read_bytes()).hexdigest(),output)

if __name__=='__main__':
    {'pack':pack,'unpack':unpack,'archive':archive}[sys.argv[1]](*map(Path,sys.argv[2:]))
