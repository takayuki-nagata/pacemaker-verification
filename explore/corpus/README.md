# Corpus of the explorations

Counterexamples of `explore` campaigns that were errors of the model, not of Pacemaker
(see `docs/METHODOLOGY.md`). A counterexample that may
show a problem of Pacemaker or of its documentation becomes a finding instead
(`findings/`).

One JSON file per record:

```json
{"class": "model-bug", "campaign": "C-NNNN", "note": "what was wrong in the model",
 "property": "agreement", "start": {...}, "events": [...], "last": {...}}
```

`class` is always `model-bug`; `campaign` is the `explore` campaign whose violation the
record explains, and whose `triage` names the file. The other keys are the
counterexample as `explore/run.py --out` writes it: the property violated, the initial
state, the events of the shortest run that violates it and the state it ends in, in the
form `pcmk-model explore` prints them. `scripts/inventory check` checks
`class`, `note`, that `campaign` is an `explore` campaign, and that every corpus file an
`explore` campaign's triage names is a record of this campaign. `report` does not count
the violations of a campaign triaged only to corpus files against its target
(`coverage/README.md`).
