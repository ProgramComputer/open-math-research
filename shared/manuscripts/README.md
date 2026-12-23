# Manuscript checks

Use Python 3.10 or later and Git. To compile, install [Tectonic 0.17.0](https://github.com/tectonic-typesetting/tectonic/releases/tag/tectonic%400.17.0) with its default bundle. The first build downloads TeX packages. Run the commands from the repository root.

1. Run `python3 shared/manuscripts/check.py --inventory` to count ranked entries linking to local TeX and PDF files. A format count measures link coverage only.
2. Run `python3 shared/manuscripts/check.py` to check all manuscripts with review records. Each record identifies the reviewed inputs, PDF, topic records and specific scope or attribution statements. The command prints `PASS` once for each matched article. A changed topic record calls for a new comparison with the paper. A digest cannot decide whether a mathematical statement is true.
3. Run `python3 shared/manuscripts/check.py --build topics/long-cycle-excedances/paper.tex` to compile a paper in an empty temporary directory. The checker collects its local TeX inputs, sets `SOURCE_DATE_EPOCH=1797897600` and compares the new PDF with the checked copy. It rejects missing inputs, unresolved references, missing glyphs and overfull boxes. For a byte mismatch check the compiler and package versions first.
4. To check cited URLs, add `--links`. This step needs curl and network access. The checker resolves pinned repository paths from local Git objects when available. It checks other URLs over HTTPS and checks SymCat anchors against the returned HTML. Investigate non-success responses against publisher metadata and dated sources. A server can deny automated requests to valid pages. Read the linked statements to confirm authors, version and scope.

For revisions, `--write` with an explicit TeX file replaces its PDF with a clean build. Inspect every page and resolve the reader's concerns before recording the new hashes. Keep the reader report in the topic. Keep separate reports of formal verification with the theorem they cover.

## Test the checker

Run `python3 -B shared/manuscripts/test_check.py` from the repository root. Expect eight tests and `OK`. The temporary fixtures exercise missing root and included files, scope changes, PDF and README mismatches, new dependencies and the write guard. The offline check follows each `*.review.json` record even if the main TeX source disappears.
