# Corpus of the trace validations

Traces that `trace` campaigns rejected through errors of our own, of the model or of the reducer that
makes the trace from the logs, not of Pacemaker (`testbed/validate.py`; see `docs/METHODOLOGY.md`). A rejection that may
show a problem of Pacemaker or of its documentation becomes a finding instead
(`findings/`).

One JSON file per record:

```json
{"class": "model-bug", "campaign": "C-NNNN", "note": "what was wrong in the model or the reducer",
 "archive": "<name>.tar.gz", "sha256": "<of the archive>", "run": "<run directory>",
 "seed": 0, "consumed": 76, "observations": 170}
```

`class` is always `model-bug`, also for an error of the reducer, which the `note` then says; `campaign` is the `trace` campaign whose rejected run the
record explains, and whose `triage` names the file. The other keys say where the run is:
`archive` is the archive of the test bed's runs the campaign validated (kept outside the
repository: the logs are large), with its `sha256`; `run` is the run's directory in it and
`seed` its seed; `consumed` and `observations` are what its `validation.json` reported,
how far the model followed the trace. `scripts/inventory check` checks `class`, `note`,
that `campaign` is a `trace` campaign, and that every corpus file a `trace` campaign's
triage names is a record of this campaign. `report` does
not count the rejected runs of a campaign triaged only to corpus files against its target
(`coverage/README.md`).
