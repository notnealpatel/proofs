#!/usr/bin/env python3
"""Literal finite-word checks for A400000 counterexamples (no search imports).

Indices: word[0]=H is the seed; endpoints t=1..L, sources 0<=j<t,
intermediates j<k<t. At trial h>=0, j is visible exactly when
    (t-j)*word[k] <= (t-k)*word[j] + (k-j)*h
for EVERY intermediate k. Equality is visible; adjacency is vacuous. The
implementation scans these inequalities, stopping only at a genuine blocker.
It uses neither hulls nor producer thresholds, and Python integers throughout.

Pure geometry accepts arbitrary nonnegative terrain. Curated certificates also
require 0<=word[t]<=t. analyze_word checks every lower trial 0<=h<word[t]
and the selected trial, even after a failed property. Its flags are separate:
selected_equality: F_t(b_t)=b_t; unit_lowering: b_t>0 and F_t(b_t-1)=b_t;
underchoice: F_t(h)>h at ALL lower trials; lower_fixed_point_exclusion:
F_t(h)!=h there; full_leastness: selected equality AND that exclusion.
None of these words is claimed to be a canonical-orbit counterexample.
Dselected=sum(F_t(b_t)-b_t) is SIGNED, as is
Dminus=sum_{t:b_t>0}(F_t(b_t-1)-b_t). At zero height the Dminus contribution
is defined to be zero, unit_lowering is false, and lower trials are empty.
For L=0 all universal flags are vacuous, sums zero, minimum surplus null.

Repeat certificates require positive heights and underchoice. At each endpoint,
process levels 0..b_t-1 in order, choose the least-index visible source not yet
chosen AT THIS ENDPOINT. Core=min(chosen). Classify every noncore source against
the union of ALL earlier endpoint certificates (including their cores), then
update that union once, after classification. No capacity-unit interpretation.

JSON schema a400000-words-v1 is deliberately closed except metadata objects:
metadata is retained descriptive provenance, NOT mathematical certification.
All supplied expected summary/row claims are checked, never trusted. Sources
record original path, byte size, SHA256, top-level schema and the deliberate
conversion; these identify provenance, not a proof of original producer claims.
Duplicate JSON keys, record IDs, words and source paths are rejected. Parsing,
schema validation, geometry, analysis, certificate checks and CLI are separate.
Imports do not read files, run checks, parse arguments or write anything.

CLI defaults to <=2000 endpoints and <=20000 trial evaluations per record.
These are execution guards, not skipped trials: exceeding them is an error.
Worst-case literal inequality bound is printed by --estimate before execution;
actual counts include early exits. Use a managed external timeout for large
inputs. CLI prints results only; it never overwrites evidence.
"""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import platform
import re
import sys
import time


class ValidationError(ValueError):
    """Malformed input or a contradicted certificate, with local context."""


def _require(condition, message):
    if not condition:
        raise ValidationError(message)


def _integer(value, where, minimum=0):
    _require(type(value) is int and value >= minimum,
             f"{where}: expected integer >= {minimum}, not {value!r}")
    return value


def _keys(obj, required, optional, where):
    _require(type(obj) is dict, f"{where}: expected object")
    _require(set(required) <= obj.keys(), f"{where}: missing fields {set(required) - obj.keys()}")
    _require(obj.keys() <= set(required) | set(optional),
             f"{where}: unknown fields {obj.keys() - set(required) - set(optional)}")


def _text(value, where):
    _require(type(value) is str and bool(value), f"{where}: expected nonempty string")


def validate_word(word, *, certificate=False):
    """Return immutable terrain; bool/float heights are not integers here."""
    _require(type(word) in (list, tuple) and len(word) >= 1,
             "word: expected nonempty list/tuple including the seed")
    for t, height in enumerate(word):
        _integer(height, f"word[{t}]")
        if certificate and t:
            _require(height <= t, f"word[{t}]={height}: certificate requires height <= endpoint")
    return tuple(word)


def _indices(word, t, h):
    _integer(t, "endpoint", 1)
    _require(t < len(word), f"endpoint {t}: outside word length {len(word)}")
    _integer(h, "trial")


def _scan_source(word, t, h, j):
    """Return (first obstruction (k,lhs,rhs) or None, inequalities tested)."""
    tested = 0
    for k in range(j + 1, t):
        lhs = (t - j) * word[k]
        rhs = (t - k) * word[j] + (k - j) * h
        tested += 1
        if lhs > rhs:
            return (k, lhs, rhs), tested
    return None, tested


def visibility_obstruction(word, t, h, j):
    """Return None iff visible, else decisive {k,lhs,rhs} with lhs>rhs."""
    word = validate_word(word)
    _indices(word, t, h)
    _integer(j, "source")
    _require(j < t, f"source {j}: requires source < endpoint {t}")
    obstruction, _ = _scan_source(word, t, h, j)
    if obstruction is None:
        return None
    k, lhs, rhs = obstruction
    return {"k": k, "lhs": lhs, "rhs": rhs}


def _trial(word, t, h):
    sources, tested = [], 0
    for j in range(t):
        obstruction, n = _scan_source(word, t, h, j)
        tested += n
        if obstruction is None:
            sources.append(j)
    return sources, tested


def visible_sources(word, t, h):
    """Return increasing 0-based source identities, using literal inequalities."""
    word = validate_word(word)
    _indices(word, t, h)
    return _trial(word, t, h)[0]


def visible_count(word, t, h):
    """Return len(visible_sources(word,t,h)); identical exact domain contract."""
    return len(visible_sources(word, t, h))


def workload(word, trial_maxima=None):
    """Exact trial/source counts and conservative no-early-exit comparison bound."""
    word = validate_word(word)
    if trial_maxima is None:
        trial_maxima = list(word[1:])
    _require(type(trial_maxima) in (list, tuple) and len(trial_maxima) == len(word) - 1,
             "trial_maxima: length must equal L")
    for t, h in enumerate(trial_maxima, 1):
        _integer(h, f"trial_maxima[{t-1}]")
        _require(h >= word[t], f"endpoint {t}: trial maximum must include selected height")
    return {
        "trial_evaluations": sum(h + 1 for h in trial_maxima),
        "source_evaluations": sum(t * (h + 1) for t, h in enumerate(trial_maxima, 1)),
        "inequality_upper_bound": sum(t * (t - 1) // 2 * (h + 1)
                                      for t, h in enumerate(trial_maxima, 1)),
    }


def analyze_word(word, *, repeat=False, trial_maxima=None,
                 max_endpoints=2000, max_trials=20000):
    """Return {summary, rows, execution}; never infer missing trials.

    rows[t-1].counts contains F_t(h) for h=0..trial_maxima[t-1], default
    0..b_t. selected_sources and lastlower_sources retain full source identities.
    Repeat rows also contain the ordered level choices and their partition.
    Limits cause explicit failure before any calculation; no partial success.
    """
    word = validate_word(word)
    _require(type(repeat) is bool, "repeat: expected bool")
    _integer(max_endpoints, "max_endpoints")
    _integer(max_trials, "max_trials")
    L = len(word) - 1
    estimate = workload(word, trial_maxima)
    _require(L <= max_endpoints, f"L={L} exceeds max_endpoints={max_endpoints}")
    _require(estimate["trial_evaluations"] <= max_trials,
             f"{estimate['trial_evaluations']} trials exceeds max_trials={max_trials}; nothing skipped")
    maxima = list(word[1:]) if trial_maxima is None else trial_maxima
    rows, used = [], set()
    summary = dict(H=word[0], L=L, S=sum(word[1:]), Dminus=0, Dselected=0,
                   required_lower_trials=sum(word[1:]), selected_equality=True,
                   unit_lowering=True, underchoice=True, lower_fixed_point_exclusion=True,
                   full_leastness=True, minimum_lower_surplus=None,
                   strict_underchoices=0, first_selected_failure=None,
                   first_underchoice_failure=None, first_smaller_fixed_point=None)
    tested = N = R = 0
    minimum = None
    for t, maximum in enumerate(maxima, 1):
        v = word[t]
        sources = []
        for h in range(maximum + 1):
            visible, n = _trial(word, t, h)
            sources.append(visible)
            tested += n
        counts = list(map(len, sources))
        row = dict(t=t, b=v, counts=counts, selected_sources=sources[v],
                   lastlower_sources=sources[v - 1] if v else None)
        summary["Dselected"] += counts[v] - v
        summary["Dminus"] += counts[v - 1] - v if v else 0
        summary["strict_underchoices"] += int(counts[v] > v)
        if counts[v] != v:
            summary["selected_equality"] = False
            if summary["first_selected_failure"] is None:
                summary["first_selected_failure"] = dict(t=t, chosen=v, count=counts[v])
        if not v or counts[v - 1] != v:
            summary["unit_lowering"] = False
        for h in range(v):
            surplus = counts[h] - h
            minimum = surplus if minimum is None else min(minimum, surplus)
            if surplus <= 0:
                summary["underchoice"] = False
                if summary["first_underchoice_failure"] is None:
                    summary["first_underchoice_failure"] = dict(t=t, chosen=v, h=h, count=counts[h])
            if surplus == 0:
                summary["lower_fixed_point_exclusion"] = False
                if summary["first_smaller_fixed_point"] is None:
                    summary["first_smaller_fixed_point"] = dict(t=t, chosen=v, h=h, count=counts[h])
        if repeat:
            _require(v > 0, f"repeat endpoint {t}: empty certificate has no minimum core")
            for h in range(v):
                _require(counts[h] > h,
                         f"repeat endpoint {t}, trial {h}: F={counts[h]} <= {h}; underchoice required")
            chosen, local = [], set()
            for h in range(v):
                eligible = [j for j in sources[h] if j not in local]
                _require(bool(eligible), f"repeat endpoint {t}, trial {h}: no unused visible source")
                j = eligible[0]  # _trial enumerates increasing j, no global eligibility filter.
                chosen.append(j)
                local.add(j)
            core = min(chosen)
            new_sources = [j for j in chosen if j != core and j not in used]
            repeat_sources = [j for j in chosen if j != core and j in used]
            row.update(chosen_at_levels=chosen, core=core,
                       new_noncore=len(new_sources), repeat_noncore=len(repeat_sources),
                       new_sources=new_sources, repeat_sources=repeat_sources)
            N += len(new_sources)
            R += len(repeat_sources)
            used.update(chosen)  # IMPORTANT: classification used the entire PRE-event state.
        rows.append(row)
    summary["minimum_lower_surplus"] = minimum
    summary["full_leastness"] = (summary["selected_equality"] and
                                  summary["lower_fixed_point_exclusion"])
    summary["lastlower_count_sum"] = sum(len(r["lastlower_sources"])
                                         for r in rows if r["lastlower_sources"] is not None)
    summary["selected_count_sum"] = sum(len(r["selected_sources"]) for r in rows)
    base = summary["S"] - 3 * L - summary["H"]
    summary.update(base_excess=base, lastlower_excess=base - summary["Dminus"],
                   selected_excess=base - summary["Dselected"])
    if repeat:
        summary.update(N=N, R=R, repeat_excess=R - L - word[0] - summary["Dminus"])
        _require(summary["S"] == L + N + R, "repeat accounting S != L+N+R")
    return dict(summary=summary, rows=rows,
                execution=dict(estimate, literal_inequalities_tested=tested,
                               checked_endpoints=L, checked_lower_trials=sum(word[1:]),
                               complete=True))


def _unique_pairs(pairs):
    obj = {}
    for k, v in pairs:
        _require(k not in obj, f"JSON: duplicate key {k!r}")
        obj[k] = v
    return obj


def parse_json(text):
    """Decode JSON without accepting duplicate keys, NaN or Infinity."""
    def bad_constant(value):
        raise ValidationError(f"JSON: invalid constant {value}")
    try:
        return json.loads(text, object_pairs_hook=_unique_pairs, parse_constant=bad_constant)
    except (json.JSONDecodeError, UnicodeDecodeError) as exc:
        raise ValidationError(f"JSON: {exc}") from exc


SUMMARY_INTS = frozenset(("H", "L", "S", "Dminus", "Dselected", "required_lower_trials",
                          "strict_underchoices", "lastlower_count_sum", "selected_count_sum",
                          "base_excess", "lastlower_excess", "selected_excess", "N", "R", "repeat_excess"))
SUMMARY_FLAGS = frozenset(("selected_equality", "unit_lowering", "underchoice",
                           "lower_fixed_point_exclusion", "full_leastness"))
SUMMARY_FAILURES = frozenset(("first_selected_failure", "first_underchoice_failure",
                              "first_smaller_fixed_point"))
KINDS = frozenset(("equality-unit-lowering", "underchoice", "repeat", "full-leastness"))


def validate_document(doc):
    """Schema only. Geometry and expected claims are checked by check_record."""
    _keys(doc, ("schema", "metadata", "records"), (), "document")
    _require(doc["schema"] == "a400000-words-v1", "unsupported schema")
    _require(type(doc["metadata"]) is dict, "metadata: expected object (not verified claims)")
    _require(type(doc["records"]) is list and bool(doc["records"]), "records: expected nonempty list")
    ids, words, paths = set(), set(), set()
    for i, rec in enumerate(doc["records"]):
        where = f"record[{i}]"
        _keys(rec, ("id", "kind", "source", "word", "expected_summary", "expected_rows", "metadata"), (), where)
        _text(rec["id"], where + ".id")
        _require(rec["id"] not in ids, f"duplicate record id {rec['id']}")
        ids.add(rec["id"])
        _require(type(rec["kind"]) is str and rec["kind"] in KINDS, f"{where}: unknown kind")
        word = validate_word(rec["word"], certificate=True)
        _require(word not in words, f"{where}: duplicate word")
        words.add(word)
        _require(type(rec["metadata"]) is dict, f"{where}.metadata: expected object")
        src = rec["source"]
        _keys(src, ("original_path", "bytes", "sha256", "schema_keys", "conversion"), ("preserved_copy",), where + ".source")
        _text(src["original_path"], "source.original_path")
        _require(src["original_path"] not in paths, "duplicate original source path")
        paths.add(src["original_path"])
        _integer(src["bytes"], "source.bytes", 1)
        _require(type(src["sha256"]) is str and re.fullmatch(r"[0-9a-f]{64}", src["sha256"]) is not None,
                 "source.sha256: expected lowercase SHA256")
        keys = src["schema_keys"]
        _require(type(keys) is list and all(type(k) is str for k in keys) and len(set(keys)) == len(keys),
                 "source.schema_keys: expected distinct string keys")
        _text(src["conversion"], "source.conversion")
        if "preserved_copy" in src:
            name = src["preserved_copy"]
            _text(name, "source.preserved_copy")
            _require(Path(name).name == name and name not in (".", ".."), "preserved_copy must be a basename")
        expected = rec["expected_summary"]
        _require(type(expected) is dict and bool(expected), "expected_summary: expected nonempty object")
        allowed = SUMMARY_INTS | SUMMARY_FLAGS | SUMMARY_FAILURES | {"minimum_lower_surplus"}
        _require(expected.keys() <= allowed, f"{where}: unknown expected summary keys {expected.keys() - allowed}")
        for k, v in expected.items():
            if k in SUMMARY_INTS:
                _require(type(v) is int, f"expected_summary.{k}: expected signed integer, not {v!r}")
            elif k in SUMMARY_FLAGS:
                _require(type(v) is bool, f"expected_summary.{k}: expected bool")
            elif k == "minimum_lower_surplus":
                _require(v is None or type(v) is int, "minimum_lower_surplus: expected integer or null")
            elif v is not None:
                required = ("t", "chosen", "count") if k == "first_selected_failure" else ("t", "chosen", "h", "count")
                _keys(v, required, (), k)
                for name, number in v.items():
                    _integer(number, k + "." + name, 1 if name == "t" else 0)
        for k, actual in (("H", word[0]), ("L", len(word)-1), ("S", sum(word[1:])),
                          ("required_lower_trials", sum(word[1:]))):
            if k in expected:
                _require(expected[k] == actual, f"{where}.{k}: expected {expected[k]} contradicts word-derived {actual}")
        rows = rec["expected_rows"]
        _require(type(rows) is list and len(rows) == len(word)-1, "expected_rows: length must be L")
        seen = set()
        for row in rows:
            _keys(row, ("t", "counts"), ("chosen_at_levels", "core", "new_noncore", "repeat_noncore"), "expected row")
            t = _integer(row["t"], "row.t", 1)
            _require(t < len(word) and t not in seen, f"duplicate/out-of-range endpoint {t}")
            seen.add(t)
            counts = row["counts"]
            _require(type(counts) is list and max(1, word[t]) <= len(counts) <= t+1,
                     f"endpoint {t}: counts must cover every lower trial and at most 0..t")
            for h, count in enumerate(counts):
                _integer(count, f"endpoint {t}, trial {h}, count")
                _require(count <= t, f"endpoint {t}, trial {h}: count > number of sources")
            repeat_fields = {"chosen_at_levels", "core", "new_noncore", "repeat_noncore"}
            _require(not (row.keys() & repeat_fields) or repeat_fields <= row.keys(), "repeat row fields must be supplied together")
            if row.keys() & repeat_fields:
                _require(rec["kind"] == "repeat", "repeat row supplied for non-repeat kind")
                chosen = row["chosen_at_levels"]
                _require(type(chosen) is list and len(chosen) == word[t], f"endpoint {t}: chosen length != height")
                for j in chosen:
                    _integer(j, f"endpoint {t} chosen source")
                    _require(j < t, f"endpoint {t}: chosen source {j} >= endpoint")
                _require(len(set(chosen)) == len(chosen), f"endpoint {t}: duplicate chosen source")
                for k in ("core", "new_noncore", "repeat_noncore"):
                    _integer(row[k], f"endpoint {t}.{k}")
                _require(bool(chosen) and row["core"] == min(chosen), f"endpoint {t}: core is not minimum")
                _require(row["new_noncore"] + row["repeat_noncore"] == len(chosen)-1,
                         f"endpoint {t}: wrong noncore partition total")
    return doc


def load_document(path):
    """Explicit file I/O boundary: parse and schema-validate, no math execution."""
    return validate_document(parse_json(Path(path).read_bytes()))


def record_workload(record):
    rows = {row["t"]: row for row in record["expected_rows"]}
    maxima = [max(record["word"][t], len(rows[t]["counts"])-1)
              for t in range(1, len(record["word"]))]
    return maxima, workload(record["word"], maxima)


def check_record(record, *, max_endpoints=2000, max_trials=20000):
    """Validate a standalone record, recompute every supplied numeric/math claim.

    A contradiction raises ValidationError (id, endpoint/trial or summary key).
    Successful return contains computed facts, not merely an acceptance label.
    Provenance copy hashes are checked separately by check_preserved_copy.
    """
    validate_document(dict(schema="a400000-words-v1", metadata={}, records=[record]))
    maxima, _ = record_workload(record)
    result = analyze_word(record["word"], repeat=record["kind"] == "repeat",
                          trial_maxima=maxima, max_endpoints=max_endpoints, max_trials=max_trials)
    summary = result["summary"]
    required = {"equality-unit-lowering": ("selected_equality", "unit_lowering"),
                "underchoice": ("underchoice",), "repeat": ("underchoice",),
                "full-leastness": ("full_leastness",)}[record["kind"]]
    for flag in required:
        _require(summary[flag], f"{record['id']}: certificate kind requires {flag}; computed summary={summary}")
    for key, expected in record["expected_summary"].items():
        _require(key in summary and summary[key] == expected,
                 f"{record['id']} summary.{key}: supplied {expected!r}, computed {summary.get(key)!r}")
    for supplied in record["expected_rows"]:
        t = supplied["t"]
        actual = result["rows"][t-1]
        for key, expected in supplied.items():
            if key == "counts":
                for h, value in enumerate(expected):
                    _require(actual["counts"][h] == value,
                             f"{record['id']}, endpoint {t}, trial {h}: supplied F={value}, computed F={actual['counts'][h]}")
            else:
                _require(actual[key] == expected,
                         f"{record['id']}, endpoint {t}, {key}: supplied {expected!r}, computed {actual[key]!r}")
    return result


def check_preserved_copy(source, directory):
    """Explicit I/O check of any byte-identical companion, no /tmp dependency."""
    if "preserved_copy" not in source:
        return None
    data = (Path(directory) / source["preserved_copy"]).read_bytes()
    actual = dict(bytes=len(data), sha256=hashlib.sha256(data).hexdigest())
    for key in ("bytes", "sha256"):
        _require(actual[key] == source[key], f"preserved copy {source['preserved_copy']}: {key} mismatch")
    return actual


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("path", nargs="?", type=Path, default=Path(__file__).with_suffix(".json"))
    parser.add_argument("--id", action="append", dest="ids", help="check only these record IDs (repeatable)")
    parser.add_argument("--estimate", action="store_true", help="print conservative work bounds without geometry")
    parser.add_argument("--max-endpoints", type=int, default=2000)
    parser.add_argument("--max-trials", type=int, default=20000)
    args = parser.parse_args(argv)
    try:
        doc = load_document(args.path)
        selected = doc["records"]
        if args.ids:
            _require(len(set(args.ids)) == len(args.ids), "duplicate --id")
            available = {r["id"] for r in selected}
            _require(set(args.ids) <= available, f"unknown ids: {set(args.ids) - available}")
            selected = [r for r in selected if r["id"] in args.ids]
        for rec in selected:
            start = time.perf_counter()
            preserved = check_preserved_copy(rec["source"], args.path.parent)
            if args.estimate:
                output = dict(id=rec["id"], estimate=record_workload(rec)[1])
            else:
                result = check_record(rec, max_endpoints=args.max_endpoints, max_trials=args.max_trials)
                output = dict(id=rec["id"], summary=result["summary"], execution=result["execution"])
            output.update(preserved_copy=preserved, python=platform.python_version(),
                          seconds=round(time.perf_counter()-start, 6))
            print(json.dumps(output, sort_keys=True), flush=True)
    except (ValidationError, OSError) as exc:
        print(f"validation failed: {exc}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
