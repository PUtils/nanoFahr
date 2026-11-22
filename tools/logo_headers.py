#!/usr/bin/env python3
"""Puts the project's mark in the header of every Markdown page of a repository of the Fahr family, in one form:

    <h1><img src="RELATIVE/docs/logo/MARK-mark.svg" alt="" height="32"> Title</h1>

in place of the page's first `# Title` line. The repository's README keeps its full logo at height 64; pages a tool generates get the
header from that tool, and are skipped here. Running it again changes nothing. docs/logo/README.md says which mark goes where.

usage: logo_headers.py REPO [--check]
  REPO is the root of nanoFahr, microFahr, Fahr or fahrdraw (a worktree of one counts, by its remote's name); --check reports pages
  without the header and changes nothing.
"""
import html
import os
import re
import subprocess
import sys

HEADER = re.compile(r'^<h1><img src="[^"]*logo/[a-z-]+-mark\.svg" alt="" height="32"> ')


def project(repo):
    """Which repository this is, by its remote, so that a worktree of it counts too."""
    url = subprocess.run(["git", "-C", repo, "remote", "get-url", "origin"], capture_output=True, text=True).stdout.strip()
    return os.path.basename(url).removesuffix(".git").lower() or os.path.basename(os.path.abspath(repo)).lower()


def mark_for(name, path):
    """The mark a page carries: its project's, by where the page is."""
    if name == "nanofahr":
        if path.startswith("prover/") or path in ("docs/design/prover.md", "docs/design/certificates.md"):
            return "fahr-prover"
        if path.startswith("hol/gpu/") or path == "docs/design/graphics.md":
            return "fahrgpu"
        return "nanofahr"
    return {"microfahr": "microfahr", "fahr": "fahr", "fahrdraw": "fahrdraw"}.get(name)


def skipped(repo, name, path):
    """Pages that keep another header: the README's full logo, generated pages, and the logos' own folder."""
    if path == "README.md" or path.startswith("docs/logo/"):
        return True
    if name == "microfahr" and path.startswith("docs/internals/"):
        return True    # tools/gen_internals.py writes the header
    if name == "nanofahr" and path == "TRUST.md" and os.path.exists(os.path.join(repo, "TRUST.in.md")):
        return True    # tools/trust.py writes TRUST.md from TRUST.in.md
    return False


def title_html(md):
    """A Markdown title as HTML, since Markdown is not read inside <h1>: code spans, links and emphasis."""
    out, i = [], 0
    for m in re.finditer(r"`([^`]*)`|\[([^\]]*)\]\(([^)]*)\)|\*([^*]+)\*", md):
        out.append(html.escape(md[i:m.start()], quote=False))
        if m.group(1) is not None:
            out.append("<code>" + html.escape(m.group(1), quote=False) + "</code>")
        elif m.group(2) is not None:
            out.append('<a href="' + html.escape(m.group(3)) + '">' + html.escape(m.group(2), quote=False) + "</a>")
        else:
            out.append("<em>" + html.escape(m.group(4), quote=False) + "</em>")
        i = m.end()
    out.append(html.escape(md[i:], quote=False))
    return "".join(out)


def header(name, path, title):
    rel = os.path.relpath(os.path.join("docs", "logo", mark_for(name, path) + "-mark.svg"), os.path.dirname(path) or ".")
    return f'<h1><img src="{rel}" alt="" height="32"> {title_html(title)}</h1>'


def main():
    if len(sys.argv) < 2:
        print(__doc__)
        return 2
    repo, check = sys.argv[1], "--check" in sys.argv[2:]
    name = project(repo)
    files = subprocess.run(["git", "-C", repo, "ls-files", "*.md"], capture_output=True, text=True, check=True).stdout.split()
    changed, missing = [], []
    for path in files:
        if skipped(repo, name, path) or mark_for(name, path) is None:
            continue
        full = os.path.join(repo, path)
        lines = open(full, encoding="utf8").read().split("\n")
        if any(HEADER.match(l) for l in lines[:5]):
            continue
        at = next((n for n, l in enumerate(lines) if l.startswith("# ")), None)
        if at is None:
            missing.append(path + " (no # title)")
            continue
        if check:
            missing.append(path)
            continue
        lines[at] = header(name, path, lines[at][2:].strip())
        open(full, "w", encoding="utf8").write("\n".join(lines))
        changed.append(path)
    for p in changed:
        print("header:", p)
    if missing:
        print(("without the header: " if check else "left alone: ") + ", ".join(missing))
    return 1 if check and missing else 0


if __name__ == "__main__":
    sys.exit(main())
