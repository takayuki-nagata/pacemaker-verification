# Corpus of the trace validations

Traces that `trace` campaigns rejected through errors of the model, not of Pacemaker
(trace validation is not built yet; see `docs/METHODOLOGY.md`). A rejection that may
show a problem of Pacemaker or of its documentation becomes a finding instead
(`findings/`).

One JSON file per record:

```json
{"class": "model-bug", "campaign": "C-NNNN", "note": "what was wrong in the model", ...}
```

`class` is always `model-bug`; `campaign` is the `trace` campaign whose rejected run the
record explains, and whose `triage` names the file. The trace, or where it is kept, goes
in further keys, whose form is defined with the trace validation. `scripts/inventory
check` checks `class`, `note`, that `campaign` is a `trace` campaign, and that every
corpus file a `trace` campaign's triage names is a record of this campaign. `report` does
not count the rejected runs of a campaign triaged only to corpus files against its target
(`coverage/README.md`).
