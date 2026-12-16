"""Materialize the readable projects from the archived source and editable TSV maps.

Run from the workspace with Python 3.12+. Pass --check to validate an existing
edition. A failed round trip or broken project import aborts either operation.
"""
import argparse
import csv
import hashlib
import re
from collections import defaultdict
from functools import lru_cache
from pathlib import Path

BASE = Path(__file__).resolve().parent
SOURCE = BASE / "original" / "Arithmetic"
OUTPUT = BASE / "readable"
ATOM = re.compile(rb"[A-Za-z_][A-Za-z_0-9']*")
MASK = re.compile(rb"(?:[vwfoVWFO][0-9]{6}|E291425|n746359|m768693|e721402|p531163)(?![0-9])")
OLD_MODULE = re.compile(rb"\b[PQR]\.M[0-9]{5}\b")
NEW_MODULE = re.compile(rb"\b[PQR]\.[A-Za-z_][A-Za-z0-9_]*\.[A-Za-z_][A-Za-z0-9_]*\b")
IMPORT = re.compile(rb'(?m)^[ \t]*(?:(?:public|private|meta)[ \t]+)*import[ \t]+(?:all[ \t]+)?([A-Za-z0-9_.]+)')

def table(name):
    with (BASE / "names" / name).open() as stream:
        yield from csv.DictReader(stream, delimiter="\t")

def align(data, edits, reverse=False):
    if not edits:
        return data
    lines = data.splitlines(keepends=True)
    for index, before, after in edits:
        if reverse:
            before, after = after, before
        line = lines[index - 1]
        if len(line) - len(line.lstrip(b" ")) != before:
            raise ValueError(f"Unexpected indentation on line {index}")
        lines[index - 1] = b" " * after + line[before:]
    return b"".join(lines)

def main(check):
    names = {r["original"].encode(): r["readable"].encode() for r in table("identifiers.tsv")}
    if len(set(names.values())) != len(names):
        raise ValueError("Identifier map has duplicate destinations")
    projects = defaultdict(dict)
    for row in table("modules.tsv"):
        projects[row["project"]][row["original"].encode()] = row["readable"].encode()
    layout = defaultdict(list)
    for r in table("layout.tsv"):
        layout[r["source_sha256"]].append(tuple(int(r[col]) for col in ("line","original_indent","readable_indent")))
    inverse = {}
    vocabulary = set()

    scopes = defaultdict(dict)
    for r in table("scoped.tsv"):
        scopes[r["project"], r["module"].encode()][r["original"].encode()] = r["readable"].encode()

    @lru_cache(maxsize=None)
    def atom_mapper(overrides):
        replacements = dict(overrides)

        def replace_fragment(match):
            raw = match[0]
            if raw in replacements:
                return replacements[raw]
            if raw in names:
                return names[raw]
            result = replacements.get(raw.lower(), names.get(raw.lower()))
            if result is None:
                return raw
            # Lean capitalizes an inductive's name inside derived instance names.
            return result[:1].upper() + result[1:] if raw[:1].isupper() else result

        @lru_cache(maxsize=None)
        def rename_atom(old):
            new = MASK.sub(replace_fragment, old)
            if old == new:
                vocabulary.add(new)
            else:
                previous = inverse.setdefault(new, old)
                if previous != old:
                    raise ValueError(f"Spelling collision between {previous!r} and {old!r}")
            return new

        return rename_atom

    count = edges = 0
    for project in sorted(SOURCE.iterdir()):
        dest = OUTPUT / project.name
        modules = projects[project.name]
        reverse = {v:k for k,v in modules.items()}
        if len(reverse) != len(modules):
            raise ValueError(f"Duplicate module destination in {project.name}")
        paths = sorted((project / "src").rglob("*.lean"))
        original_modules = {
            ".".join(p.relative_to(project / "src").with_suffix("").parts).encode() for p in paths
        }
        if set(modules) != {m for m in original_modules if OLD_MODULE.fullmatch(m)}:
            raise ValueError(f"Incomplete module map for {project.name}")
        dest_modules = {modules.get(m,m) for m in original_modules}
        for p in paths:
            old = ".".join(p.relative_to(project / "src").with_suffix("").parts).encode()
            new = modules.get(old,old)
            target = (dest / "src").joinpath(*new.decode().split(".")).with_suffix(".lean")
            data = p.read_bytes()
            imports = IMPORT.findall(data)
            expected = [modules.get(m,m) for m in imports]
            for dep in expected:
                if dep.split(b".")[0] in (b"P", b"Q", b"R", b"Statements") and dep not in dest_modules:
                    raise ValueError(f"Missing import {dep!r} from {p}")
            overrides = {
                **scopes.get((project.name, b"*"), {}),
                **scopes.get(("*", old), {}),
                **scopes.get((project.name, old), {}),
            }
            rename_atom = atom_mapper(tuple(sorted(overrides.items())))
            result = ATOM.sub(lambda m: rename_atom(m[0]), data)
            result = OLD_MODULE.sub(lambda m: modules[m[0]], result)
            edits = layout.get(hashlib.sha256(data).hexdigest(), [])
            result = align(result, edits)
            if not check:
                target.parent.mkdir(parents=True, exist_ok=True)
                if not target.exists() or target.read_bytes() != result:
                    target.write_bytes(result)
            written = target.read_bytes()
            if written != result or IMPORT.findall(written) != expected:
                raise ValueError(f"Unexpected source text or import list in {target}")
            restored = NEW_MODULE.sub(lambda m: reverse.get(m[0],m[0]), align(written, edits, reverse=True))
            restored = ATOM.sub(lambda m: inverse.get(m[0],m[0]), restored)
            if restored != data:
                raise ValueError(f"Source round trip failed for {target}")
            count += 1
            edges += sum(m in original_modules for m in imports)
        for p in project.iterdir():
            if p.is_file():
                dst = dest / p.name
                if not check: dst.write_bytes(p.read_bytes())
                if dst.read_bytes() != p.read_bytes(): raise ValueError(f"Changed configuration {dst}")
        if set(dest_modules) != {
            ".".join(p.relative_to(dest / "src").with_suffix("").parts).encode()
            for p in (dest / "src").rglob("*.lean")
        }:
            raise ValueError(f"Unexpected destination files in {dest}")
        print(f"{project.name}   {len(paths):,} files",flush=True)
    if overlap := vocabulary.intersection(inverse):
        raise ValueError(f"New spellings shadow source tokens: {sorted(overlap)[:12]}")
    print(f"Checked {count:,} Lean files and {edges:,} project imports. Every source round trip matched.")

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check",action="store_true",help="check the existing files without replacing them")
    main(parser.parse_args().check)
