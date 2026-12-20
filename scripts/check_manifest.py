"""Verify the SHA-256 list for all tracked files except the list itself."""
import argparse
from hashlib import sha256
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[1]
MANIFEST = ROOT / "MANIFEST.sha256"


def render():
    raw = subprocess.check_output(["git", "ls-files", "-z"], cwd=ROOT)
    paths = raw.removesuffix(b"\0").split(b"\0")
    if len(paths) != len(set(paths)) or b"README.md" not in paths:
        raise ValueError("Incomplete or unmerged Git index")
    rows = []
    for name in sorted(paths):
        path = ROOT / name.decode("utf-8")
        if path == MANIFEST:
            continue
        if path.is_symlink() or not path.is_file() or any(c in name for c in (b"\r", b"\n", b"\\")):
            raise ValueError(f"Unsupported tracked path {path}")
        digest = sha256(path.read_bytes()).hexdigest().encode("ascii")
        rows.append(digest + b"  " + name + b"\n")
    return b"".join(rows)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="Update after staging file additions and removals")
    args = parser.parse_args()
    expected = render()
    if args.write:
        MANIFEST.write_bytes(expected)
    elif MANIFEST.read_bytes() != expected:
        raise SystemExit("Manifest mismatch. Inspect tracked paths, contents and line endings.")
    print("Wrote" if args.write else "Verified", expected.count(b"\n"), "tracked file digests")
