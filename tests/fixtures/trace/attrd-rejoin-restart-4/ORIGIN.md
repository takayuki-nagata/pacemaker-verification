# Origin of this fixture

A run of the test bed: campaign C-0008 (scenario `attrd-rejoin-restart`, seed 4), made at
commit b448aaeb01badd062335af4058a914ee41d659dc in the CI image b4559eedd19a. Kept from its
`events.jsonl`: the driver's events and the log lines of `pacemaker-attrd`, without those of
libqb, the CIB connection, IPC connections, CIB writes, alerts and the node cache, which the
reducer does not read. `summary.json` keeps the keys `testbed/validate.py` reads.

`testbed/validate.py` accepts this run against the model of the attribute manager
(tests/scripts/test_testbed_validate.py).
