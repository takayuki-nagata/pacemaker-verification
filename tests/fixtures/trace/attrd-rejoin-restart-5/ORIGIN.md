# Origin of this fixture

A run of the test bed (scenario `attrd-rejoin-restart`, seed 5) made to tune the reducer,
not for a campaign: with the test bed of commit 80323e74 with `cpg.c` added to `TRACE_FILES`
in `testbed/lab.py`, as the commit before the one that brought this fixture does, in the CI image
c3b9afde49ea. Kept from its `events.jsonl`: the driver's events, the lines of corosync about
new memberships, and the log lines of `pacemaker-attrd` of the calls `testbed/logcat.py`
lists, which are all the reducer reads. `summary.json` keeps the keys `testbed/validate.py`
reads.

`testbed/validate.py` accepts this run against the model of the attribute manager
(tests/scripts/test_testbed_validate.py).
