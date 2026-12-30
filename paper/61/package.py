"""Package the manuscript and proof sources, excluding caches and dependencies."""
from pathlib import Path
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo

ROOT = Path(__file__).resolve().parents[2]
FILES = """
    Church.lean Audit.lean lakefile.toml lean-toolchain lake-manifest.json nanoda.json
    replay-lean.sh OrdinalBridge/Bridge.lean OrdinalBridge/Audit.lean
    OrdinalBridge/lakefile.toml OrdinalBridge/lean-toolchain
    OrdinalBridge/lake-manifest.json OrdinalBridge/replay.sh
    paper/61/README.md paper/61/hydra.typ paper/61/figures.py
    paper/61/calls.pdf paper/61/field.pdf paper/61/move.pdf paper/61/stairs.pdf
    paper/61/package.py paper/61/Review.lean paper/61/check.py
    paper/61/replay.sh paper/61/replay.txt
""".split()
README = """# The 61-bit hydra

Church Growth project · Working paper 03

Start with [the proof map and build instructions](paper/61/README.md).
The [manuscript](paper/61/hydra.typ), [replay record](paper/61/replay.txt)
and both Lean projects are included. Run commands from this directory.

The [project](https://github.com/rain-1/church-growth) also hosts the
[mathematical note](https://github.com/rain-1/church-growth/blob/main/reports/532-hydra.md)
and [finished PDF](https://github.com/rain-1/church-growth/blob/main/output/pdf/hydra-61.pdf).
"""


def package():
    files = set(FILES)
    for folder in ("Church", "OrdinalBridge/Bridge"):
        files.update(p.relative_to(ROOT).as_posix() for p in (ROOT / folder).rglob("*.lean"))
    path = ROOT / "output/pdf/hydra-61-source.zip"
    path.parent.mkdir(parents=True, exist_ok=True)
    with ZipFile(path, "w") as archive:
        for name in ["README.md", *sorted(files)]:
            data = README.encode("utf-8") if name == "README.md" else (ROOT / name).read_bytes()
            info = ZipInfo(name)
            info.create_system = 3
            info.external_attr = (0o100755 if name.endswith(".sh") else 0o100644) << 16
            archive.writestr(info, data, compress_type=ZIP_DEFLATED, compresslevel=9)


if __name__ == "__main__":
    package()
