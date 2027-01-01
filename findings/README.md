# Findings

One file per suspected bug of Pacemaker 2.1.11 (or of its documentation), named
`F-NNNN.md`. Numbers are never reused. `uv run --locked --group dev python scripts/inventory new-finding ...`
creates one from the template; `uv run --locked --group dev python scripts/inventory check` (part of
`scripts/check_all.sh`) checks every file: the shapes against the JSON Schema
`scripts/inventory/schemas/inventory.schema.json`, then the rules below.

A finding is what this project suspects, with its evidence. The analysis is done by AI
agents and approved by the maintainer on the strength of their explanation
(`docs/METHODOLOGY.md`, "Who checks what"). Pacemaker's developers have not reviewed the
findings, and a status, `confirmed` included, is this project's judgement, not theirs.

A file starts with a JSON metadata block and continues in Markdown:

````
```json
{
  "id": "F-0001",
  "title": "one line",
  "status": "suspected",
  "kind": "undefined-behaviour",
  "subsystem": "scores",
  "upstream": [{"path": "lib/common/scores.c", "function": "pcmk__add_scores"}],
  "discovered": {"date": "2026-12-04", "how": "model-writing"},
  "evidence": [{"type": "doc", "path": "docs/METHODOLOGY.md"}],
  "upstream_main": null,
  "report": null,
  "fork_issue": null
}
```

## Summary
...
````

Body sections: `## Summary` (required), `## Evidence`, `## Reproduction`, `## Upstream`.

| Key | Values |
|---|---|
| `status` | see "Status" below |
| `kind` | `spec-mismatch`, `undefined-behaviour`, `crash`, `safety`, `liveness`, `documentation` |
| `discovered.how` | `model-writing`, `proof`, `difftest`, `explore`, `trace`, `testbed`, `review` |
| `upstream` | references `{"path": <file of upstream/pacemaker>, "function": <name>}` to Pacemaker 2.1.11; that file must define the name, by tree-sitter's syntax tree of the C: a function, or outside of functions a variable (a table such as `fsa_next_states`), a macro, a typedef, or a struct, union or enum with its body. A prototype or an `extern` declaration does not count, nor does a constant of an enum (name the enum), nor what tree-sitter cannot parse. The key is `function` for all of them |
| `evidence` | `{"type": "lean", "name": <declaration>}` (of any kind), `{"type": "corpus", "path": "difftest/corpus/...", "line": n}`, `{"type": "campaign", "id": "C-NNNN"}`, `{"type": "upstream", "path": ..., "function": ..., "lines": [first, last], "excerpt": <text>}` (lines of the pinned source that overlap the definition; `excerpt` is text of one of those lines, so that the lines are the ones meant), `{"type": "doc", "path": <file in the repository>}` |
| `upstream_main` | `null`, or `{"checked": date, "commit": <sha>, "result": "reproduces" \| "fixed" \| "unknown"}`: whether the problem is still in upstream's development branch |
| `report` | `null` or the https URL of the report to upstream, which only the maintainer files, by hand |
| `fork_issue` | `null` or `https://github.com/takayuki-nagata/pacemaker/issues/<n>`: the issue on the maintainer's fork of Pacemaker that publishes the finding's details (below) |

## Status

| Status | Meaning | Evidence `check` requires |
|---|---|---|
| `suspected` | a reason to think Pacemaker or its documentation is wrong, not yet reproduced | none |
| `reproduced-model` | the problem shows in the model: a failed proof attempt with a counterexample, or a counterexample of an exploration | a `lean` or `campaign` entry |
| `reproduced-impl` | the problem shows in Pacemaker itself | a `corpus` line, or a `campaign` whose `triage` names this finding |
| `confirmed` | the project considers the problem shown: reproduced on Pacemaker (or, for undefined behaviour, shown by the source) and traced to the code, and the maintainer accepted that explanation; not reviewed by Pacemaker's developers | as for `reproduced-impl`; or, for `undefined-behaviour` only, the `upstream` lines that show it (undefined behaviour need not be observable to be a bug) |
| `not-a-bug` | on closer reading, not a problem (for example a counterexample that real timing excludes) | none |
| `intended` | the project judges the behaviour deliberate upstream (for example documented or commented as such) | none |
| `duplicate` | the same problem as `duplicate_of` | `duplicate_of` |
| `fixed-upstream` | fixed in upstream's development branch | `upstream_main.result` `fixed` |

A `doc` entry points at our own prose and never establishes a status.

## Issues on the fork

The details of a public finding are published as an issue on the maintainer's fork of
Pacemaker, `takayuki-nagata/pacemaker`, never on the upstream repository.
`uv run --locked --group dev python scripts/fork_issue.py F-NNNN` shows the issue; with
`--post` it creates it and records its URL in `fork_issue` (rewriting the metadata block as
JSON). Only post after the maintainer agrees to publish that finding. For a finding that has
a `fork_issue`, the same command reads the issue and shows how it differs from the finding;
`--update` edits the issue's title and body to match and reads it back. The script:

- checks through GitHub's API, before posting or updating, that the target is that fork;
- refuses while the inventory check reports any problem;
- refuses private findings, `--post` for findings that already have a `fork_issue`, and
  `--update` for findings that have none;
- refuses an issue that GitHub serves from another URL than the recorded one (transferred);
- refuses text that would reach upstream: references to upstream issues or pull requests,
  which add a cross-reference there, and `@` mentions outside code spans and blocks (which
  it tells apart with a Markdown parser; raw HTML counts as outside, even `<code>` and
  comments, where GitHub would not notify: reword or use a Markdown code span).

The file in `findings/` stays the record. When it changes, show the difference to the
maintainer, and run `--update` only after they agree to publish it.

A suspected bug that may be a security problem is not committed until it has been disclosed
to upstream. That is one by which somebody whom the cluster does not trust gets what their
rights do not give them: a local user who is neither root nor `hacluster` nor in the group
`haclient`, or somebody on the network who is no node of the cluster. ACLs, which restrict
members of `haclient`, do not count as such a boundary (`F-0016.md`). How much harm a bug
does is another question: one that only faults or those trusted users bring about is
published like any other, even if it has a resource run twice. The finding then says who can
bring it about. Where that is in doubt, the maintainer decides. Keep a private finding in the
same format in the
private directory (`pcmk-private-findings/` inside the git directory, or `--private DIR`),
which `check` and `report` also read. Nothing in the tree (corpus lines, campaign triage,
`duplicate_of` of a public finding) may name a private finding: that would publish it, or
its triggering input, before disclosure.
