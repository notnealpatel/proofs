#!/usr/bin/env python3
"""Validate and merge the repository-local conjecture-mining manifests.

This performs schema and conservative textual checks only.  It does not run Lean,
query sources, or establish mathematical correctness.
"""

from __future__ import annotations

import argparse
import json
import re
import sys
from collections import Counter, defaultdict
from dataclasses import dataclass, asdict
from pathlib import Path, PurePosixPath
from typing import Any, Iterable

TEAMS = ("NumberTheory", "Enumerative", "Graphs")
TEAM_VALUES = {"number-theory", "enumerative", "graphs"}
STATUSES = ("formalized_sorry", "proved", "refuted", "blocked", "duplicate")
CLAIM_KINDS = {"conjecture", "question", "problem"}
RELATIONS = {"seed_paper", "cites", "cited_by", "shared_object", "formalizes"}
TOP_KEYS = {"round", "team", "seeds", "papers", "edges", "frontier", "checks"}
SEED_KEYS = {"oeis_id", "url", "novelty_evidence"}
PAPER_KEYS = {"id", "title", "url", "selection_reason", "inventory_complete", "claims"}
CLAIM_KEYS = {"id", "location", "kind", "statement", "status", "lean_file", "lean_declaration", "notes"}
EDGE_KEYS = {"relation", "nodes", "evidence"}
FRONTIER_KEYS = {"id", "reason", "next_action"}
CHECK_KEYS = {"command", "result"}


@dataclass(frozen=True)
class Diagnostic:
    severity: str
    manifest: str
    field: str
    code: str
    message: str


@dataclass
class Manifest:
    path: Path
    relative: str
    data: dict[str, Any]


def _diag(diags: list[Diagnostic], severity: str, manifest: str, field: str,
          code: str, message: str) -> None:
    diags.append(Diagnostic(severity, manifest, field, code, message))


def _nonempty(value: Any) -> bool:
    return type(value) is str and bool(value.strip())


def _object(value: Any, manifest: str, field: str, keys: set[str],
            diags: list[Diagnostic]) -> bool:
    if type(value) is not dict:
        _diag(diags, "error", manifest, field, "type", "must be an object")
        return False
    missing = sorted(keys - value.keys())
    unknown = sorted(value.keys() - keys)
    for key in missing:
        _diag(diags, "error", manifest, f"{field}.{key}", "missing", "required field is missing")
    for key in unknown:
        _diag(diags, "error", manifest, f"{field}.{key}", "unknown", "unknown field")
    return not missing


def _string(obj: dict[str, Any], key: str, manifest: str, field: str,
            diags: list[Diagnostic]) -> bool:
    if key not in obj:
        return False
    if not _nonempty(obj[key]):
        _diag(diags, "error", manifest, f"{field}.{key}", "string", "must be a nonempty string")
        return False
    return True


def _list(obj: dict[str, Any], key: str, manifest: str, field: str,
          diags: list[Diagnostic]) -> list[Any] | None:
    if key not in obj:
        return None
    if type(obj[key]) is not list:
        _diag(diags, "error", manifest, f"{field}.{key}", "type", "must be a list")
        return None
    return obj[key]


def _load_json(path: Path, relative: str, diags: list[Diagnostic]) -> dict[str, Any] | None:
    def no_duplicate_keys(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
        result: dict[str, Any] = {}
        for key, value in pairs:
            if key in result:
                raise ValueError(f"duplicate JSON object key {key!r}")
            result[key] = value
        return result

    def no_constants(value: str) -> None:
        raise ValueError(f"non-standard JSON constant {value}")

    try:
        with path.open("r", encoding="utf-8") as handle:
            value = json.load(handle, object_pairs_hook=no_duplicate_keys, parse_constant=no_constants)
    except (OSError, UnicodeError, json.JSONDecodeError, ValueError) as exc:
        _diag(diags, "error", relative, "$", "json", str(exc))
        return None
    if type(value) is not dict:
        _diag(diags, "error", relative, "$", "type", "top level must be an object")
        return None
    return value


def discover(repo: Path, diags: list[Diagnostic]) -> list[Manifest]:
    manifests: list[Manifest] = []
    for directory in TEAMS:
        relative = f"Proofs/Sorry/Mining/{directory}/manifest.json"
        path = repo / PurePosixPath(relative)
        if not path.exists():
            _diag(diags, "info", relative, "$", "absent", "manifest is not present")
            continue
        if not path.is_file():
            _diag(diags, "error", relative, "$", "file", "manifest is not a regular file")
            continue
        value = _load_json(path, relative, diags)
        if value is not None:
            manifests.append(Manifest(path, relative, value))
    return manifests


def _safe_lean_path(repo: Path, value: Any, manifest: str, field: str,
                    diags: list[Diagnostic]) -> Path | None:
    if not _nonempty(value):
        _diag(diags, "error", manifest, field, "lean_path", "must be a nonempty repo-relative string")
        return None
    assert isinstance(value, str)
    if "\\" in value:
        _diag(diags, "error", manifest, field, "lean_path", "must use '/' path separators")
        return None
    raw_parts = value.split("/")
    path = PurePosixPath(value)
    if path.is_absolute() or any(part in {"", ".", ".."} for part in raw_parts):
        _diag(diags, "error", manifest, field, "lean_path", "must not be absolute or contain empty, '.' or '..' components")
        return None
    if not raw_parts or raw_parts[0] != "Proofs" or path.suffix != ".lean":
        _diag(diags, "error", manifest, field, "lean_path", "must be a .lean path beneath Proofs/")
        return None
    root = repo.resolve()
    proofs = (repo / "Proofs").resolve()
    candidate = repo / path
    try:
        resolved = candidate.resolve(strict=True)
        resolved.relative_to(root)
        resolved.relative_to(proofs)
    except (OSError, ValueError):
        _diag(diags, "error", manifest, field, "lean_path", "file is missing or resolves outside repository Proofs/")
        return None
    if not resolved.is_file():
        _diag(diags, "error", manifest, field, "lean_path", "must resolve to a regular file")
        return None
    return resolved


def _strip_lean_comments_and_strings(text: str) -> str:
    """Replace comments/string contents with spaces while retaining newlines."""
    out: list[str] = []
    i, depth = 0, 0
    in_string = False
    while i < len(text):
        pair = text[i:i + 2]
        ch = text[i]
        if depth:
            if pair == "/-":
                depth += 1
                out.extend("  ")
                i += 2
            elif pair == "-/":
                depth -= 1
                out.extend("  ")
                i += 2
            else:
                out.append("\n" if ch == "\n" else " ")
                i += 1
        elif in_string:
            if ch == "\\" and i + 1 < len(text):
                out.extend("  ")
                i += 2
            elif ch == '"':
                in_string = False
                out.append(" ")
                i += 1
            else:
                out.append("\n" if ch == "\n" else " ")
                i += 1
        elif pair == "--":
            while i < len(text) and text[i] != "\n":
                out.append(" ")
                i += 1
        elif pair == "/-":
            depth = 1
            out.extend("  ")
            i += 2
        elif ch == '"':
            in_string = True
            out.append(" ")
            i += 1
        else:
            out.append(ch)
            i += 1
    return "".join(out)


_NAME = r"[A-Za-z_][\w'.]*"
_DECL_RE = re.compile(rf"^\s*(?:(?:private|protected|noncomputable|unsafe)\s+)*(?:theorem|lemma|def|abbrev|opaque|axiom|instance)\s+({_NAME})\b")
_NS_RE = re.compile(rf"^\s*namespace\s+({_NAME})\b")
_SECTION_RE = re.compile(r"^\s*(?:section|noncomputable\s+section)(?:\s+\S+)?\s*$")
_END_RE = re.compile(r"^\s*end(?:\s+\S+)?\s*$")


def lean_declarations(path: Path) -> set[str]:
    clean = _strip_lean_comments_and_strings(path.read_text(encoding="utf-8"))
    namespaces: list[str] = []
    frames: list[tuple[str, int]] = []
    declarations: set[str] = set()
    for line in clean.splitlines():
        match = _NS_RE.match(line)
        if match:
            parts = match.group(1).split(".")
            namespaces.extend(parts)
            frames.append(("namespace", len(parts)))
            continue
        if _SECTION_RE.match(line):
            frames.append(("section", 0))
            continue
        if _END_RE.match(line):
            if frames:
                kind, count = frames.pop()
                if kind == "namespace" and count:
                    del namespaces[-count:]
            continue
        match = _DECL_RE.match(line)
        if match:
            name = match.group(1)
            declarations.add(name if "." in name else ".".join((*namespaces, name)))
    return declarations


def _validate_claim(repo: Path, claim: Any, manifest: str, field: str,
                    diags: list[Diagnostic]) -> None:
    if not _object(claim, manifest, field, CLAIM_KEYS, diags):
        return
    assert isinstance(claim, dict)
    for key in ("id", "location", "kind", "statement", "status", "notes"):
        _string(claim, key, manifest, field, diags)
    if _nonempty(claim.get("kind")) and claim["kind"] not in CLAIM_KINDS:
        _diag(diags, "error", manifest, f"{field}.kind", "enum", f"must be one of {sorted(CLAIM_KINDS)}")
    if _nonempty(claim.get("status")) and claim["status"] not in STATUSES:
        _diag(diags, "error", manifest, f"{field}.status", "enum", f"must be one of {list(STATUSES)}")
    for key in ("lean_file", "lean_declaration"):
        if key in claim and claim[key] is not None and not _nonempty(claim[key]):
            _diag(diags, "error", manifest, f"{field}.{key}", "string", "must be null or a nonempty string")
    requires_artifact = _nonempty(claim.get("status")) and claim["status"] in {"formalized_sorry", "proved"}
    if requires_artifact and (claim.get("lean_file") is None or claim.get("lean_declaration") is None):
        _diag(diags, "error", manifest, field, "artifact_required", "formalized_sorry/proved requires lean_file and lean_declaration")
        return
    if claim.get("lean_file") is None:
        if claim.get("lean_declaration") is not None:
            _diag(diags, "error", manifest, field, "artifact_pair", "lean_file and lean_declaration must both be null or both be strings")
        return
    if claim.get("lean_declaration") is None:
        _diag(diags, "error", manifest, field, "artifact_pair", "lean_file and lean_declaration must both be null or both be strings")
        return
    if not _nonempty(claim.get("lean_declaration")):
        return
    target = _safe_lean_path(repo, claim.get("lean_file"), manifest, f"{field}.lean_file", diags)
    if target is not None:
        try:
            found = lean_declarations(target)
        except (OSError, UnicodeError) as exc:
            _diag(diags, "error", manifest, f"{field}.lean_file", "lean_read", str(exc))
            return
        if claim["lean_declaration"] not in found:
            _diag(diags, "error", manifest, f"{field}.lean_declaration", "declaration_not_found",
                  "qualified declaration was not found by the conservative text scan")


def validate(repo: Path, manifests: list[Manifest], diags: list[Diagnostic]) -> None:
    for manifest in manifests:
        data, name = manifest.data, manifest.relative
        _object(data, name, "$", TOP_KEYS, diags)
        round_value = data.get("round")
        if type(round_value) is not int or round_value <= 0:
            _diag(diags, "error", name, "$.round", "round", "must be a positive integer")
        team_ok = _string(data, "team", name, "$", diags)
        if team_ok and data["team"] not in TEAM_VALUES:
            _diag(diags, "error", name, "$.team", "enum", f"must be one of {sorted(TEAM_VALUES)}")
        expected = {"NumberTheory": "number-theory", "Enumerative": "enumerative", "Graphs": "graphs"}[manifest.path.parent.name]
        if team_ok and data["team"] in TEAM_VALUES and data["team"] != expected:
            _diag(diags, "error", name, "$.team", "team_path", f"must be {expected!r} at this path")

        seeds = _list(data, "seeds", name, "$", diags)
        if seeds is not None:
            for index, seed in enumerate(seeds):
                field = f"$.seeds[{index}]"
                if _object(seed, name, field, SEED_KEYS, diags):
                    for key in SEED_KEYS:
                        _string(seed, key, name, field, diags)
                    if _nonempty(seed.get("oeis_id")) and not re.fullmatch(r"A\d+", seed["oeis_id"]):
                        _diag(diags, "error", name, f"{field}.oeis_id", "oeis_id", "must match A followed by digits")

        papers = _list(data, "papers", name, "$", diags)
        local_claims: set[tuple[str, str]] = set()
        if papers is not None:
            for pi, paper in enumerate(papers):
                pfield = f"$.papers[{pi}]"
                if not _object(paper, name, pfield, PAPER_KEYS, diags):
                    continue
                for key in ("id", "title", "url", "selection_reason"):
                    _string(paper, key, name, pfield, diags)
                if type(paper.get("inventory_complete")) is not bool:
                    _diag(diags, "error", name, f"{pfield}.inventory_complete", "type", "must be a boolean")
                claims = _list(paper, "claims", name, pfield, diags)
                if claims is not None:
                    for ci, claim in enumerate(claims):
                        cfield = f"{pfield}.claims[{ci}]"
                        _validate_claim(repo, claim, name, cfield, diags)
                        if type(claim) is dict and _nonempty(paper.get("id")) and _nonempty(claim.get("id")):
                            identity = (paper["id"], claim["id"])
                            if identity in local_claims:
                                _diag(diags, "error", name, f"{cfield}.id", "duplicate_claim", "paper-local claim identity is repeated in this manifest")
                            local_claims.add(identity)

        edges = _list(data, "edges", name, "$", diags)
        if edges is not None:
            for index, edge in enumerate(edges):
                field = f"$.edges[{index}]"
                if not _object(edge, name, field, EDGE_KEYS, diags):
                    continue
                relation_ok = _string(edge, "relation", name, field, diags)
                _string(edge, "evidence", name, field, diags)
                if relation_ok and edge["relation"] not in RELATIONS:
                    _diag(diags, "error", name, f"{field}.relation", "enum", f"must be one of {sorted(RELATIONS)}")
                nodes = _list(edge, "nodes", name, field, diags)
                if nodes is not None:
                    if len(nodes) < 2:
                        _diag(diags, "error", name, f"{field}.nodes", "length", "must contain at least two node ids")
                    for ni, node in enumerate(nodes):
                        if not _nonempty(node):
                            _diag(diags, "error", name, f"{field}.nodes[{ni}]", "string", "must be a nonempty string")

        frontier = _list(data, "frontier", name, "$", diags)
        if frontier is not None:
            for index, item in enumerate(frontier):
                field = f"$.frontier[{index}]"
                if _object(item, name, field, FRONTIER_KEYS, diags):
                    for key in FRONTIER_KEYS:
                        _string(item, key, name, field, diags)

        checks = _list(data, "checks", name, "$", diags)
        if checks is not None:
            for index, check in enumerate(checks):
                field = f"$.checks[{index}]"
                if _object(check, name, field, CHECK_KEYS, diags):
                    for key in CHECK_KEYS:
                        _string(check, key, name, field, diags)


def _records(manifests: Iterable[Manifest], collection: str) -> Iterable[tuple[Manifest, dict[str, Any]]]:
    for manifest in manifests:
        values = manifest.data.get(collection)
        if type(values) is list:
            for value in values:
                if type(value) is dict:
                    yield manifest, value


def duplicate_diagnostics(manifests: list[Manifest], diags: list[Diagnostic]) -> None:
    identities: dict[tuple[str, str], list[tuple[Manifest, dict[str, Any]]]] = defaultdict(list)
    for manifest, seed in _records(manifests, "seeds"):
        if _nonempty(seed.get("oeis_id")):
            identities[("seed", seed["oeis_id"])].append((manifest, seed))
    for manifest, paper in _records(manifests, "papers"):
        if not _nonempty(paper.get("id")):
            continue
        identities[("paper", paper["id"])].append((manifest, paper))
        claims = paper.get("claims")
        if type(claims) is list:
            for claim in claims:
                if type(claim) is dict and _nonempty(claim.get("id")):
                    identities[("claim", f"{paper['id']}::{claim['id']}")].append((manifest, claim))
    for (kind, identity), occurrences in sorted(identities.items()):
        if len(occurrences) < 2:
            continue
        canonical = [json.dumps(record, sort_keys=True, ensure_ascii=False) for _, record in occurrences]
        conflict = len(set(canonical)) > 1
        manifests_text = ", ".join(item.relative for item, _ in occurrences)
        _diag(diags, "warning" if conflict else "info", "<merged>", f"{kind}:{identity}",
              f"duplicate_{kind}",
              f"identity occurs {len(occurrences)} times ({manifests_text}); " +
              ("records differ and were retained" if conflict else "records agree and were retained"))


def status_counts(manifests: list[Manifest]) -> dict[str, int]:
    counts: Counter[str] = Counter()
    for _, paper in _records(manifests, "papers"):
        if type(paper.get("claims")) is list:
            for claim in paper["claims"]:
                if type(claim) is dict and _nonempty(claim.get("status")) and claim["status"] in STATUSES:
                    counts[claim["status"]] += 1
    return {status: counts[status] for status in STATUSES}


def merged_document(manifests: list[Manifest]) -> dict[str, Any]:
    grouped: dict[tuple[str, str], list[dict[str, Any]]] = defaultdict(list)
    frontier: list[dict[str, Any]] = []
    edges: list[dict[str, Any]] = []
    for manifest in manifests:
        team = manifest.data.get("team")
        for seed in manifest.data.get("seeds", []):
            grouped[("seed", seed["oeis_id"])].append({"manifest": manifest.relative, "record": seed})
        for paper in manifest.data.get("papers", []):
            grouped[("paper", paper["id"])].append({"manifest": manifest.relative, "record": {k: v for k, v in paper.items() if k != "claims"}})
            for claim in paper.get("claims", []):
                grouped[("claim", f"{paper['id']}::{claim['id']}")].append({"manifest": manifest.relative, "record": claim})
        for item in manifest.data.get("frontier", []):
            frontier.append({"manifest": manifest.relative, "team": team, **item})
        for edge in manifest.data.get("edges", []):
            edges.append({"manifest": manifest.relative, "team": team, **edge})
    nodes = [
        {"kind": kind, "id": identity, "occurrences": sorted(occurrences, key=lambda x: (x["manifest"], json.dumps(x["record"], sort_keys=True)))}
        for (kind, identity), occurrences in sorted(grouped.items())
    ]
    return {
        "schema_version": 1,
        "manifests": [m.relative for m in sorted(manifests, key=lambda m: m.relative)],
        "status_counts": status_counts(manifests),
        "frontier": sorted(frontier, key=lambda x: (x["id"], x["manifest"])),
        "hypergraph": {
            "nodes": nodes,
            "edges": sorted(edges, key=lambda x: (x["relation"], json.dumps(x["nodes"]), x["manifest"])),
        },
    }


def sorted_diagnostics(diags: Iterable[Diagnostic]) -> list[Diagnostic]:
    order = {"error": 0, "warning": 1, "info": 2}
    return sorted(diags, key=lambda d: (order[d.severity], d.manifest, d.field, d.code, d.message))


def report(manifests: list[Manifest], diags: list[Diagnostic], as_json: bool) -> None:
    counts = status_counts(manifests)
    if as_json:
        print(json.dumps({
            "manifest_count": len(manifests),
            "status_counts": counts,
            "diagnostics": [asdict(d) for d in sorted_diagnostics(diags)],
        }, indent=2, sort_keys=True, ensure_ascii=False))
        return
    print(f"manifests: {len(manifests)}")
    print("claims: " + ", ".join(f"{key}={value}" for key, value in counts.items()))
    for diagnostic in sorted_diagnostics(diags):
        print(f"{diagnostic.severity}: {diagnostic.manifest}:{diagnostic.field}: "
              f"{diagnostic.code}: {diagnostic.message}")


def build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, default=Path.cwd(), help="repository root (default: current directory)")
    subparsers = parser.add_subparsers(dest="command", required=True)
    validate_parser = subparsers.add_parser("validate", help="validate manifests and summarize claim statuses")
    validate_parser.add_argument("--json", action="store_true", help="emit the validation report as JSON")
    merge_parser = subparsers.add_parser("merge", help="validate and emit a merged frontier/hypergraph JSON document")
    merge_parser.add_argument("--output", "-o", type=Path, help="output path (default: stdout)")
    return parser


def main(argv: list[str] | None = None) -> int:
    args = build_parser().parse_args(argv)
    repo = args.repo.resolve()
    if not repo.is_dir():
        print(f"error: repository root is not a directory: {repo}", file=sys.stderr)
        return 1
    diags: list[Diagnostic] = []
    manifests = discover(repo, diags)
    validate(repo, manifests, diags)
    duplicate_diagnostics(manifests, diags)
    has_errors = any(d.severity == "error" for d in diags)
    if args.command == "validate":
        report(manifests, diags, args.json)
    elif has_errors:
        report(manifests, diags, False)
        print("merge refused because validation reported errors", file=sys.stderr)
    else:
        content = json.dumps(merged_document(manifests), indent=2, sort_keys=True, ensure_ascii=False) + "\n"
        if args.output:
            try:
                args.output.write_text(content, encoding="utf-8")
            except OSError as exc:
                print(f"error: could not write {args.output}: {exc}", file=sys.stderr)
                return 1
        else:
            sys.stdout.write(content)
    return 1 if has_errors else 0


if __name__ == "__main__":
    raise SystemExit(main())
