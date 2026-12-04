# Regression corpus

Inputs on which `pcmk-model` and Pacemaker once disagreed, one directory per subsystem
(`scores/`, ...). Each `*.jsonl` file holds one object per line:

```json
{"request": {"op": "...", "input": {...}}, "class": "model-bug", "note": "what was wrong"}
```

`class` is one of:

- `model-bug`: the model did not follow Pacemaker; fixed in the model.
- `implementation-bug`: Pacemaker does something its documentation says it should not;
  the model follows Pacemaker, and the finding is described in `note`.
- `intended`: a difference kept on purpose, with the reason in `note`; the model answers
  `unsupported` for such inputs, so that replaying them skips rather than fails.

`difftest/run.py` replays every request here before the generated ones.
