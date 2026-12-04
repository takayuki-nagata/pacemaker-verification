# Findings

One file per suspected bug of Pacemaker 2.1.11 (or of its documentation), named
`F-NNNN.md`. Numbers are never reused. `python3 -I scripts/inventory.py new-finding ...`
creates one from the template; `python3 -I scripts/inventory.py check` (part of
`scripts/check_all.sh`) checks every file.

A file starts with a JSON metadata block and continues in Markdown:

````
```json
{
  "id": "F-0001",
  "title": "one line",
  "status": "suspected",
  "kind": "undefined-behaviour",
  "subsystem": "scores",
  "upstream": ["lib/common/scores.c:pcmk__add_scores @ Pacemaker-2.1.11"],
  "discovered": {"date": "2026-12-04", "how": "model-writing"},
  "evidence": [{"type": "doc", "path": "docs/METHODOLOGY.md"}],
  "upstream_main": null,
  "report": null
}
```

## Summary
...
````

Body sections: `## Summary` (required), `## Evidence`, `## Reproduction`, `## Upstream`.

| Key | Values |
|---|---|
| `status` | `suspected` (not reproduced yet), `reproduced-model` (in the model or a proof attempt), `reproduced-impl` (in Pacemaker itself), `confirmed`, `not-a-bug` (for example a counterexample that real timing excludes), `intended`, `duplicate` (with `duplicate_of`), `fixed-upstream` |
| `kind` | `spec-mismatch`, `undefined-behaviour`, `crash`, `safety`, `liveness`, `documentation` |
| `discovered.how` | `model-writing`, `proof`, `difftest`, `explore`, `trace`, `testbed`, `review` |
| `upstream` | references `<path>:<function> @ Pacemaker-2.1.11`; the function must appear in that file of `upstream/pacemaker` |
| `evidence` | `{"type": "lean", "name": <declaration>}`, `{"type": "corpus", "path": "difftest/corpus/...", "line": n}`, `{"type": "campaign", "id": "C-NNNN"}`, `{"type": "doc", "path": <file in the repository>}` |
| `upstream_main` | `null`, or `{"checked": date, "commit": <sha>, "result": "reproduces" \| "fixed" \| "unknown"}`: whether the problem is still in upstream's development branch |
| `report` | `null` or the https URL of the report to upstream |

`fixed-upstream` needs `upstream_main.result` `fixed`; `reproduced-impl` and `confirmed`
need evidence other than a Lean declaration.

A suspected bug that may be a security problem (for example one that defeats fencing) is
not committed until it has been disclosed to upstream: keep it in the same format in the
private directory (`pcmk-private-findings/` inside the git directory, or `--private DIR`),
which `check` and `report` also read.
