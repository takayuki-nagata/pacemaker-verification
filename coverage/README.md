# Coverage

What the project means to search (scope), and what it has searched (campaigns).
`uv run --locked --group dev python scripts/inventory check` checks these files (their shapes against the JSON
Schema `scripts/inventory/schemas/inventory.schema.json`, then the rules below) and
`uv run --locked --group dev python scripts/inventory report` summarizes them.

## Areas: `<area>.json`

```json
{
  "area": "scores",
  "targets": [
    {"id": "scores/add_scores", "kind": "difftest", "description": "...",
     "upstream": [{"path": "lib/common/scores.c", "function": "pcmk__add_scores"}],
     "goal": {"compared": 100000}}
  ],
  "fault_model": [],
  "out_of_scope": ["..."]
}
```

A target is something to establish, by one method (`kind`), with a goal (the bounds that a model has are
in the documentation of its module `PcmkVerif/Cli/<Area>Explore.lean`):

| `kind` | `goal` | Reached when |
|---|---|---|
| `difftest` | `{"compared": n}` | the campaigns of the target compared at least `n` requests |
| `explore` | bounds, for example `{"nodes": 3, "depth": 12, "client_ops": 2, "faults": {"partition": 1, "hang": 1}}` | a complete exploration reached every bound |
| `trace` | `{"runs": n}` | the campaigns of the target gave a verdict on at least `n` runs |
| `testbed` | `{"runs": n}` | the campaigns of the target made at least `n` runs of the test bed |
| `proof` | `{"theorems": [<Lean names>]}` | each name is a `theorem` of the library, not another kind of declaration (the Lean checks establish them) |

`fault_model` lists the faults (from `faults.json`) that the area's models and test runs
consider; explorations and test runs of the area may use only those. `out_of_scope` says
what the area deliberately leaves out.

## Faults: `faults.json`

The vocabulary of faults shared by the models (how a fault is represented) and the test bed
(how it is injected), and the faults left out of every area. Claims about distributed
behaviour hold relative to this fault model; see `docs/METHODOLOGY.md`.

## Campaigns: `campaigns/C-NNNN.json`

One record per run, numbered by `uv run --locked --group dev python scripts/inventory
add-campaign FILE`
(`difftest/run.py --campaign FILE` writes such a file for a differential test).
Common keys: `date`, `kind`,
`area`, `targets` (of that area and of the same kind), `commit` (full id of the commit that
ran), `pacemaker` (`2.1.11`), optional `image` (oracle image tag), `params`, `result` and
`triage`.

The `image` tag is the one `oracle/image-tag.sh` prints in a checkout of the campaign's
`commit`. The registry may no longer have it; the image can then be built again from that
commit, but not identically, because the versions of the Ubuntu packages are not pinned.

| `kind` | `params` | `result` | Failures |
|---|---|---|---|
| `difftest` | `seed`, `count` | `compared`, `agree`, `disagree`, `skipped` | `disagree` |
| `explore` | `model`, `properties`, `bounds` | `states`, `complete`, `violations` | `violations` |
| `trace` | `scenario`, `faults`, `workload`, `runs` | `events`, `accepted`, `rejected`, optional `no_verdict`, `transitions`, `properties` | `rejected` |
| `testbed` | `scenario`, `faults`, `workload`, `runs` | `events`, `passed`, `failed`, optional `errors` | `failed` |

A `difftest` result splits its counts by target in `by_target` (target -> the four
counts), as `difftest/run.py` does; it is required when the campaign has several targets,
so that each target is credited with its own counts. For a `trace`, `accepted + rejected`
and the number of runs in `no_verdict` add up to `runs`; for a `testbed`, `passed + failed` do. A test-bed run that could not be
carried out (the cluster did not start or settle, a command of the test bed failed) is
failed, and also counted in `errors`.

A `trace` campaign records runs that a model judged: a run is accepted when the model has
the recorded trace among its behaviours. Its `no_verdict` lists the runs that were tried
without a verdict, each with its `seed` (one of `params.seeds`), `result` (`inconclusive`: the
search reached its limit; `unsupported`: the reducer does not take the run) and `reason`. They
are evidence neither for nor against the model: the report shows how many there are, but they
count neither for the goal nor as failures, and need no `triage`. At least one run has a verdict.

Its `transitions` say what the accepted runs exercised of the model: for each kind of transition,
how many of those runs took it (`runs`) and how often in all (`steps`), as in `{"crash": {"runs":
5, "steps": 14}, "resume": {"runs": 0, "steps": 0}}`; `params.model` names the model. They are
counted in the witnesses that the search found, and a trace may have others: a kind counted here
was used to explain a run, not shown to be needed for it, and one that no observation shows may
have happened though no witness takes it. A fault that changes nothing in the model's state (a
hang of a node whose attribute manager is down) is no transition, and is not counted. The report lists, for each area, the kinds that no
accepted run took; the trace campaigns recorded before these counts are left out of it. A kind
may be out of the reach of trace validation (the CIB model's `modify` and `replace`, which stand
for the clients of an exploration: a trace has its requests as `daemon`).

Its `properties` judge the model's properties, those that explorations check, on the same
witnesses: for each, to how many of the accepted runs it applied (`runs`), at how many of their
states and steps (`checked`), and the `seed` of each run whose witness violates it (`violated`),
as in `{"agreement": {"runs": 5, "checked": 444, "violated": [400]}}`. A state counts each time a run
comes to it. The states with no node or a single one running count too, so a property of settled
states applies to every run, the start being one. A violation is a
candidate: the witness is one run of the model that explains the trace, and Pacemaker may have
taken another; a step of an attribute manager that a crash cut short counts with all its
effects. That there is none does not say either that Pacemaker kept the property. So
violations are no failures and need no `triage`; the report names the campaigns that have them.
A known finding may be behind one.

A `testbed` campaign records runs of the test bed
judged only by checks made from outside, without a model (for example that no sanitizer
reported an error and that no resource was active on two nodes at once); a run passes when
every check passed.

`commit` must be in the history of `HEAD` (checked where the clone is not shallow). A
campaign with failures lists in `triage` where each went: `{"finding": "F-NNNN"}` or
`{"corpus": <file>}`, a file under the corpus of the campaign's kind (`difftest/corpus/`,
`explore/corpus/`, `trace/corpus/` or `testbed/corpus/`; for `explore` and `trace`, a
record that names the campaign); the findings must be in the tree, not private. Only a
complete exploration (`complete: true`) supports an *explored* claim.

The report shows each target as `open`, `reached` (the goal is met and no campaign of the
target counts as failed) or `failing` (some campaign of the target had failures that count;
for the corpus of the test bed and of the model, see below). Differential-test runs with the
same seed and count are counted once. A fault counts as explored, traced or checked (by the
test bed) only through complete, failure-free campaigns, and as traced only through those with a
verdict on every run. A `proof` target is shown as
`stated`: no campaign counts for it, since the Lean checks establish its theorems.

A `testbed`, `trace` or `explore` campaign whose triage names only corpus files, and no
finding, failed through errors of our own tools, not of Pacemaker: of the test bed
(`testbed/corpus/`), or of the model or a reducer (`trace/corpus/`, `explore/corpus/`). Its failures are
shown next to the target but do not make it `failing`, and its runs (for an exploration,
its bounds) still count. The verdict is per campaign, so a campaign whose triage names a
finding makes its targets `failing` even if some of its failures went to the corpus. A
`difftest` campaign has no such exception: running the same seed and count again after
the fix replaces it. Records are never rewritten: a campaign run after the test bed or the
model was fixed is a new campaign.

## Design properties: `design/<area>.json`

See "Design properties" in `docs/METHODOLOGY.md`: one record for every property of a
design module, the definitions whose names start with `design`.

```json
{
  "area": "cib",
  "module": "PcmkVerif.Model.Cib.Design",
  "properties": [
    {"id": "cib/written", "lean": "PcmkVerif.Model.Cib.Design.designWritten", "statement": "...",
     "satisfied": {"theorems": ["PcmkVerif.Proofs.design_written"]},
     "happens": {"gap": "..."},
     "logs": {"checks": ["written"]},
     "limits": ["..."]}
  ]
}
```

- `satisfied`: the theorems that steps of the model have the property;
- `happens`: the theorems that the model has a step for what the property says can happen;
- `logs`: the checks of the test bed's logs for it (`testbed/design_cib.py` for the area `cib`,
  `testbed/design_controld.py` for `controld`).

Each of the three is either such a list or `{"gap": <why there is none>}`. `limits` says what
the theorems and checks named leave out. The place in the C code is in the docstring of the
Lean definition, not here. The check requires that the names exist, that the records are
exactly the properties of the module, and that every check of the logs belongs to one. It does
not judge whether a theorem says what the property needs: that is for the review.

## Marks in documents

A document that states numbers of a campaign (the README, `docs/`, a finding) marks them
with an HTML comment next to the prose, which Markdown does not show:

```
394,149 requests compared <!-- inv {"C-0001": {"result.compared": 394149}} -->
```

After `inv` comes a JSON object: campaign ids, each with dotted keys of its record and the
values the prose states. The check reads the Markdown files git tracks (outside
`upstream/`) with a CommonMark parser, and reports a mark whose campaign does not exist or
whose values differ from the record. Marks in code, like the one above, are examples and
are not checked. The prose itself is not read: a number without a mark is not checked.
