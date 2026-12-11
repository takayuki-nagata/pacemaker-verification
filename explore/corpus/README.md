# Corpus of the explorations

Counterexamples of `explore` campaigns that were errors of the model, not of Pacemaker
(no exploration has been made yet; see `docs/METHODOLOGY.md`). A counterexample that may
show a problem of Pacemaker or of its documentation becomes a finding instead
(`findings/`).

One JSON file per record:

```json
{"class": "model-bug", "campaign": "C-NNNN", "note": "what was wrong in the model", ...}
```

`class` is always `model-bug`; `campaign` is the `explore` campaign whose violation the
record explains, and whose `triage` names the file. The counterexample itself goes in
further keys, whose form is defined with the explorer. `scripts/inventory check` checks
`class`, `note`, that `campaign` is an `explore` campaign, and that every corpus file an
`explore` campaign's triage names is a record of this campaign. `report` does not count
the violations of a campaign triaged only to corpus files against its target
(`coverage/README.md`).
