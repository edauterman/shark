"""Embed the Lean sources for the offline reader, or check for stale source lines.

The page and its numbered annotations live in proof.html. When changing a
quoted Lean declaration, review the relevant notes before refreshing.
"""
import argparse
import json
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parent
PAGE = ROOT / "proof.html"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="fail on a stale snapshot")
    parser.add_argument("--reviewed", action="store_true", help="accept edited or moved excerpts after reviewing the notes")
    args = parser.parse_args()
    page = PAGE.read_text(encoding="utf-8")

    def block(name):
        tag = f'<script type="application/json" id="{name}">'
        start = page.index(tag) + len(tag)
        return slice(start, page.index("</script>", start))

    guide = json.loads(page[block("guide")])
    old = json.loads(page[block("sources")])
    ids = {p["id"] for p in guide}
    if len(ids) != len(guide):
        raise SystemExit("Duplicate section ID")
    sources = {}
    changed = []
    for p in guide:
        file = p["file"]
        if file not in sources:
            sources[file] = (ROOT / "Shark" / (file + ".lean")).read_text(encoding="utf-8")
        lines = sources[file].splitlines()
        before = old.get("files", {}).get(file, "").splitlines()
        last = 0
        for a, b, title, body in p["notes"]:
            if not last < a <= b <= len(lines) or not lines[a-1].strip() or not lines[b-1].strip():
                raise SystemExit(f'Check {file}:{a}-{b} in {p["id"]}')
            if lines[a-1:b] != before[a-1:b]:
                changed.append(f'{p["id"]} ({file}:{a}-{b})')
            for ref in re.findall(r"\]\(([^)]+)\)", body):
                if ref not in ids:
                    raise SystemExit(f"Unknown section {ref}")
            last = b
    version = (ROOT / "lean-toolchain").read_text().strip().split(":v")[-1]
    snapshot = {"version": version, "files": sources}
    if args.check:
        if snapshot != old:
            raise SystemExit("Snapshot differs from the Lean tree. Run refresh_proof.py.")
    else:
        if changed and not args.reviewed:
            raise SystemExit("Review these excerpts and rerun with --reviewed:\n" + "\n".join(changed))
        data = json.dumps(snapshot, ensure_ascii=False, indent=2).replace("<", r"\u003c")
        pos = block("sources")
        PAGE.write_text(page[:pos.start] + "\n" + data + "\n" + page[pos.stop:], encoding="utf-8")
    print(f"{len(guide)} sections, {sum(len(p['notes']) for p in guide)} notes, "
          f"{len(sources)} source files, Lean {version}.")


if __name__ == "__main__":
    main()
