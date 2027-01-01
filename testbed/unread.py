# SPDX-License-Identifier: GPL-2.0-or-later
"""The log calls of Pacemaker 2.1.11 that the reducers do not read, with the reason.

The reducers (testbed/reduce_*.py) skip every line of a call that testbed/logcat.py does not
list, so a line they should have read would go unnoticed. This module accounts for the rest:
UNREAD lists, for the files that hold the modeled code (each .c file that a docstring of the
models names, but for the few that tests/scripts/test_logcat.py excepts, and for the attribute
manager and the CIB manager those next to them), every call of a logging macro that is not in
logcat.SITES, and tests/scripts/test_logcat.py checks against the
pinned upstream source that the two together are exactly the calls of those files. A call added
upstream, or one forgotten here, fails the test. OTHER_FILES names the further files whose
lines the daemons logged in recorded runs, with a reason why no reducer reads them but those that
the catalog lists. CATALOG_ONLY names the kinds of the catalog's lines
that no reducer reads, only other checks. `unlisted` counts the lines of a run that neither
accounts for; testbed/validate.py reports them.

The reasons are our reading of each call, by its function, its level and its text; no check
shows that a reason is right. GAP is the one that matters: the model has what the line tells,
and nothing that is read shows it, so trace validation could be stricter there. The lines of
the CIB manager, of election.c and of the controller below the level that the test bed asks for
are not even in the log (testbed/lab.py, TRACE_FILES and PCMK_DEBUG); a gap among those needs that
first.

Not in the list: the assertions (CRM_CHECK, CRM_LOG_ASSERT, pcmk__assert), which log from
lib/common/results.c, the two calls in the header controld_cib.h, for a missing connection, so
that `unlisted` shows one of either that logs; and the macros that set or clear flags, which log
from include/crm/common/internal.h.
"""

from __future__ import annotations

from collections import Counter
from collections.abc import Iterable
from typing import Any

from testbed import logcat

# starting and stopping, connections, IPC and notifications to clients, the transport of
# messages (whose sending and arrival the lines of send_cpg_text and check_message_sanity show),
# files and backups
PLUMBING = "plumbing"
# a failure of the daemon's environment, a malformed message or a call that should not happen:
# no model has it. The worst of them are caught by testbed/checks.py (bad-news)
FAILURE = "failure"
# a step on the way to what another line tells, or the same again
REPEATS = "repeats"
# belongs to a part that the models leave out, or whose outcome they leave free, such as the
# comparison of CPU times in an election of attribute managers (docs/METHODOLOGY.md, "Attribute
# manager" and "CIB versions"; for the controllers, PcmkVerif/Model/Controld/Node.lean)
OUTSIDE = "outside"
# the model has it, and no line that is read shows it
GAP = "gap"

DAEMONS = ("pacemaker-attrd", "pacemaker-based", "pacemaker-controld")

# pragma: no mutate start
# file -> function -> reason -> the lines the calls begin on
UNREAD: dict[str, dict[str, dict[str, tuple[int, ...]]]] = {
    "daemons/attrd/attrd_alerts.c": {
        "attrd_lrmd_callback": {OUTSIDE: (30,)},
        "attrd_lrmd_connect": {OUTSIDE: (56,)},
        "config_query_callback": {OUTSIDE: (88, 91, 100)},
        "attrd_read_options": {OUTSIDE: (123,)},
    },
    "daemons/attrd/attrd_attributes.c": {
        "attrd_create_attribute": {FAILURE: (45, 70), REPEATS: (73,)},
        "attrd_update_dampening": {FAILURE: (89, 96)},
        "attrd_populate_attribute": {FAILURE: (205,)},
    },
    "daemons/attrd/attrd_cib.c": {
        "attrd_cib_destroy_cb": {PLUMBING: (38,), FAILURE: (42,)},
        "attrd_cib_updated_cb": {OUTSIDE: (56, 91)},
        "attrd_cib_connect": {PLUMBING: (115, 126), FAILURE: (121, 130, 138)},
        "attrd_erase_cb": {OUTSIDE: (165,), FAILURE: (167,)},
        "attrd_cib_erase_transient_attrs": {OUTSIDE: (192,)},
        "attribute_timer_cb": {GAP: (234,)},
        "attrd_cib_callback": {OUTSIDE: (251, 280, 286, 290, 302, 317)},
        "send_alert_attributes_value": {OUTSIDE: (449,)},
        "write_attribute": {OUTSIDE: (505, 510, 517, 519, 585, 592, 608, 621, 631), FAILURE: (529,
            601)},
        "attrd_write_attributes": {OUTSIDE: (668, 691)},
    },
    "daemons/attrd/attrd_corosync.c": {
        "attrd_peer_message": {REPEATS: (93,)},
        "attrd_cpg_dispatch": {FAILURE: (121,)},
        "attrd_cpg_destroy": {PLUMBING: (137,), FAILURE: (140,)},
        "update_attr_on_host": {GAP: (305,), OUTSIDE: (341,)},
        "attrd_peer_update_one": {FAILURE: (361,), REPEATS: (374,)},
        "broadcast_unseen_local_values": {REPEATS: (413, 425)},
        "attrd_cluster_connect": {FAILURE: (447,)},
        "attrd_peer_clear_failure": {OUTSIDE: (473, 486)},
        "attrd_peer_sync_response": {REPEATS: (506,)},
        "attrd_peer_remove": {GAP: (547, 554)},
        "attrd_peer_sync": {REPEATS: (586,)},
        "attrd_peer_update": {REPEATS: (629,)},
    },
    "daemons/attrd/attrd_elections.c": {
        "attrd_handle_election_op": {REPEATS: (79,), FAILURE: (110,)},
    },
    "daemons/attrd/attrd_ipc.c": {
        "build_query_reply": {REPEATS: (62,)},
        "attrd_client_peer_remove": {OUTSIDE: (174, 179)},
        "attrd_client_refresh": {OUTSIDE: (224,)},
        "handle_missing_host": {REPEATS: (237,)},
        "expand_regexes": {REPEATS: (267,)},
        "handle_regexes": {FAILURE: (315,)},
        "handle_value_expansion": {REPEATS: (345,)},
        "attrd_ipc_accept": {PLUMBING: (492, 494)},
        "attrd_ipc_closed": {PLUMBING: (519, 521)},
        "attrd_ipc_destroy": {PLUMBING: (547,)},
        "attrd_ipc_dispatch": {PLUMBING: (562, 569)},
    },
    "daemons/attrd/attrd_messages.c": {
        "remove_unsupported_sync_points": {OUTSIDE: (49,)},
        "handle_unknown_request": {FAILURE: (58,)},
        "handle_confirm_request": {REPEATS: (108,)},
        "attrd_handle_request": {FAILURE: (290,)},
    },
    "daemons/attrd/attrd_nodes.c": {},
    "daemons/attrd/attrd_sync.c": {
        "attrd_ack_waitlist_clients": {FAILURE: (244,)},
        "attrd_cluster_sync_point_update": {REPEATS: (286,)},
        "confirmation_timeout_cb": {GAP: (386,)},
        "attrd_do_not_expect_from_peer": {REPEATS: (413,)},
        "attrd_do_not_wait_for_client": {REPEATS: (448,), GAP: (450,)},
        "attrd_expect_confirmations": {FAILURE: (488, 493), GAP: (518, 519)},
        "attrd_handle_confirmation": {GAP: (564, 569)},
    },
    "daemons/attrd/attrd_utils.c": {
        "attrd_failure_regex": {OUTSIDE: (216,)},
        "attrd_update_minimum_protocol_ver": {OUTSIDE: (298,)},
    },
    "daemons/attrd/pacemaker-attrd.c": {
        "ipc_already_running": {PLUMBING: (77,)},
        "main": {FAILURE: (146,), PLUMBING: (165, 174, 191)},
    },
    "lib/cluster/election.c": {
        "election_init": {FAILURE: (98, 104), PLUMBING: (114,)},
        "election_remove": {REPEATS: (131,)},
        "election_reset": {REPEATS: (145, 148)},
        "election_fini": {PLUMBING: (168,)},
        "election_timeout_set_period": {FAILURE: (209,)},
        "get_uptime": {FAILURE: (232,)},
        "election_vote": {PLUMBING: (296, 303)},
        "election_check": {PLUMBING: (352,), REPEATS: (356,), FAILURE: (375, 379, 385)},
        "parse_election_message": {FAILURE: (444, 460, 466, 474, 483)},
        "election_count_vote": {FAILURE: (582,), OUTSIDE: (637,)},
    },
    "lib/cluster/cpg.c": {
        "pcmk__cpg_local_nodeid": {PLUMBING: (119, 120, 156, 157, 167, 170), FAILURE: (125, 132,
            141, 148, 161)},
        "crm_cs_flush": {PLUMBING: (208, 222, 235, 244), FAILURE: (214, 217)},
        "pcmk_cpg_dispatch": {FAILURE: (275, 282)},
        "check_message_sanity": {FAILURE: (354, 366, 378, 395)},
        "pcmk__cpg_message_data": {FAILURE: (444, 468, 507, 532), PLUMBING: (450, 457, 471, 479,
            499, 528)},
        "node_left": {FAILURE: (660, 664)},
        "pcmk__cpg_confchg_cb": {FAILURE: (735, 765, 778)},
        "pcmk__cpg_connect": {PLUMBING: (865, 904), FAILURE: (867, 874, 882, 889, 897, 906)},
        "pcmk__cpg_disconnect": {PLUMBING: (937, 943)},
        "send_cluster_text": {FAILURE: (1151,)},
    },
    "daemons/based/based_callbacks.c": {
        "cib_ipc_accept": {PLUMBING: (72,)},
        "cib_ipc_dispatch_rw": {PLUMBING: (88,)},
        "cib_ipc_dispatch_ro": {PLUMBING: (97,)},
        "cib_ipc_closed": {PLUMBING: (110,)},
        "cib_ipc_destroy": {PLUMBING: (118,)},
        "create_cib_reply": {PLUMBING: (173, 177)},
        "do_local_notify": {PLUMBING: (196, 226), FAILURE: (232,)},
        "cib_common_callback_worker": {FAILURE: (252,), PLUMBING: (285,)},
        "cib_common_callback": {FAILURE: (337,), PLUMBING: (343, 349)},
        "cib_digester_cb": {GAP: (408,)},
        "process_ping_reply": {FAILURE: (436, 444), GAP: (452, 455, 458, 468), REPEATS: (464,
            499, 500)},
        "parse_local_options_v1": {OUTSIDE: (573, 578, 583, 593)},
        "parse_local_options_v2": {REPEATS: (621, 644, 651, 655), FAILURE: (627,)},
        "parse_peer_options_v1": {OUTSIDE: (696, 699, 705, 725, 734, 738, 743, 750, 754, 758, 762,
            766, 771, 772)},
        "parse_peer_options_v2": {REPEATS: (826, 887, 892, 900), OUTSIDE: (849, 856, 864), PLUMBING:
            (871,)},
        "send_peer_reply": {OUTSIDE: (1004, 1020, 1029)},
        "cib_process_request": {FAILURE: (1081, 1113, 1119, 1227, 1228), REPEATS: (1100, 1105,
            1222), PLUMBING: (1156, 1235, 1242, 1259, 1272, 1275, 1278, 1281, 1288), OUTSIDE:
            (1166,)},
        "cib_process_command": {FAILURE: (1422, 1509), REPEATS: (1427, 1452, 1462, 1502, 1542, 1549,
            1560, 1566), PLUMBING: (1577,)},
        "cib_peer_callback": {FAILURE: (1616,)},
        "cib_force_exit": {PLUMBING: (1623,)},
        "disconnect_remote_client": {OUTSIDE: (1633,)},
        "initiate_exit": {PLUMBING: (1649,)},
        "cib_shutdown": {PLUMBING: (1678, 1690, 1702, 1710, 1712, 1718, 1722)},
        "terminate_cib": {PLUMBING: (1740,)},
    },
    "daemons/based/based_io.c": {
        "cib_rename": {FAILURE: (52, 56)},
        "retrieveCib": {PLUMBING: (74,), FAILURE: (78, 83)},
        "cib_archive_filter": {PLUMBING: (115, 134, 137, 140, 143)},
        "cib_archive_sort": {PLUMBING: (179,)},
        "readCibXmlFile": {FAILURE: (222, 237, 257, 276, 277, 279, 306, 318), PLUMBING: (227, 234,
            239, 301, 315), REPEATS: (250,)},
        "uninitializeCib": {PLUMBING: (332, 338, 342)},
        "activateCibXml": {REPEATS: (361,), FAILURE: (367, 369, 371)},
        "cib_diskwrite_complete": {REPEATS: (387,)},
    },
    "daemons/based/based_messages.c": {
        "cib_process_shutdown_req": {PLUMBING: (52, 61), FAILURE: (57,)},
        "cib_process_noop": {REPEATS: (72,)},
        "cib_process_readwrite": {REPEATS: (84, 100), GAP: (97,)},
        "send_sync_request": {OUTSIDE: (122,)},
        "cib_process_ping": {REPEATS: (147,)},
        "cib_process_upgrade_server": {OUTSIDE: (218, 229, 260, 276)},
        "cib_server_process_diff": {OUTSIDE: (323, 330, 341, 345, 348)},
        "sync_our_cib": {GAP: (431,)},
        "cib_process_commit_transaction": {REPEATS: (487,)},
        "cib_process_schemas": {OUTSIDE: (511, 517)},
    },
    "daemons/based/based_notify.c": {
        "cib_notify_send_one": {FAILURE: (51, 85, 99), PLUMBING: (94,)},
        "cib_notify_send": {PLUMBING: (122,)},
        "cib_diff_notify": {REPEATS: (173, 186, 209, 212, 229)},
    },
    "daemons/based/based_operation.c": {},
    "daemons/based/based_remote.c": {
        "remote_connection_destroy": {OUTSIDE: (84,)},
        "init_remote_listener": {OUTSIDE: (108, 111, 122, 125, 131, 137, 146, 156, 162, 169)},
        "check_group_membership": {OUTSIDE: (183, 194, 209)},
        "cib_remote_auth": {OUTSIDE: (226, 228, 234, 236, 243, 245, 249)},
        "remote_auth_timeout_cb": {OUTSIDE: (267,)},
        "cib_remote_listen": {OUTSIDE: (294, 302, 337)},
        "cib_remote_connection_destroy": {OUTSIDE: (358, 362, 385, 396)},
        "cib_handle_remote_msg": {OUTSIDE: (408, 438)},
        "cib_remote_msg": {OUTSIDE: (450, 468, 493, 518, 533)},
        "construct_pam_passwd": {OUTSIDE: (572, 579, 583)},
        "authenticate_user": {OUTSIDE: (633, 642, 653, 659, 666, 675)},
    },
    "daemons/based/based_transaction.c": {
        "process_transaction_requests": {REPEATS: (83, 90), GAP: (86, 92)},
        "based_commit_transaction": {REPEATS: (140, 147)},
    },
    "daemons/based/pacemaker-based.c": {
        "cib_enable_writes": {PLUMBING: (63,)},
        "main": {PLUMBING: (230, 263, 281), FAILURE: (245, 268)},
        "cib_cs_dispatch": {FAILURE: (334,)},
        "cib_cs_destroy": {PLUMBING: (350,), FAILURE: (352,)},
        "cib_peer_update_callback": {OUTSIDE: (369,), PLUMBING: (381,)},
        "cib_init": {FAILURE: (404, 412)},
    },
    "lib/cib/cib_ops.c": {
        "cib__get_operation": {FAILURE: (161,)},
        "cib_process_query": {REPEATS: (174,), FAILURE: (206,)},
        "update_counter": {REPEATS: (230,)},
        "cib_process_erase": {REPEATS: (246,)},
        "cib_process_upgrade": {OUTSIDE: (270,)},
        "cib_process_bump": {REPEATS: (294,)},
        "cib_process_replace": {REPEATS: (310,), OUTSIDE: (352, 357, 362), GAP: (408,)},
        "delete_child": {GAP: (421,)},
        "cib_process_delete": {REPEATS: (434,), FAILURE: (442,)},
        "cib_process_modify": {REPEATS: (463, 513, 520), FAILURE: (471,)},
        "add_cib_object": {REPEATS: (553, 556)},
        "update_results": {GAP: (594,)},
        "cib_process_create": {REPEATS: (609,), FAILURE: (624,), GAP: (658,)},
        "cib_process_diff": {OUTSIDE: (678,)},
        "cib_process_xpath": {REPEATS: (774,), GAP: (786, 789, 812), FAILURE: (818,), OUTSIDE:
            (878,)},
    },
    "lib/cib/cib_utils.c": {
        "cib__get_notify_patchset": {FAILURE: (84, 91, 101), PLUMBING: (93,)},
        "cib__element_in_patchset": {FAILURE: (214,)},
        "cib_acl_enabled": {OUTSIDE: (279,)},
        "cib_perform_op": {REPEATS: (349, 438, 504, 530, 536, 656), OUTSIDE: (378, 382, 453, 622,
            628, 644), FAILURE: (470, 485, 487, 488, 495, 497, 498, 557)},
        "cib__create_op": {PLUMBING: (683,)},
        "validate_transaction_request": {FAILURE: (721, 726)},
        "cib__extend_transaction": {FAILURE: (764,), REPEATS: (766,)},
        "cib_native_callback": {PLUMBING: (789, 793, 802, 808, 817, 820), REPEATS: (807,)},
        "cib_native_notify": {FAILURE: (831, 838, 842), PLUMBING: (846, 850, 852)},
        "cib_apply_patch_event": {PLUMBING: (938, 946, 950)},
        "cib__signon_query": {PLUMBING: (996, 1009)},
        "cib__signon_attempts": {PLUMBING: (1029, 1043)},
        "cib_metadata": {FAILURE: (1116,)},
    },
    "lib/cib/cib_file.c": {
        "cib_file_process_request": {OUTSIDE: (242, 269)},
        "cib_file_perform_op_delegate": {OUTSIDE: (304, 325)},
        "load_file_cib": {OUTSIDE: (406,)},
        "cib_file_signon": {OUTSIDE: (429, 436)},
        "cib_file_write_live": {OUTSIDE: (464, 473)},
        "cib_file_signoff": {OUTSIDE: (539, 565, 568)},
        "cib_file_new": {OUTSIDE: (692,)},
        "cib_file_verify_digest": {FAILURE: (729, 734, 737)},
        "cib_file_read_and_verify": {REPEATS: (777,), FAILURE: (780, 787)},
        "cib_file_backup": {FAILURE: (847, 853, 866, 871, 877), PLUMBING: (883,)},
        "cib_file_write_with_digest": {REPEATS: (954, 969, 1032, 1035, 1041), FAILURE: (957, 976,
            984, 990, 998, 1012, 1017, 1025, 1043, 1047)},
        "cib_file_process_transaction_requests": {OUTSIDE: (1090, 1093, 1097, 1100)},
        "cib_file_commit_transaction": {OUTSIDE: (1141, 1150)},
        "cib_file_process_commit_transaction": {OUTSIDE: (1187,)},
    },
    "lib/common/digest.c": {
        "calculate_xml_digest_v1": {OUTSIDE: (63, 65, 75)},
        "calculate_xml_digest_v2": {REPEATS: (96, 106, 116)},
        "calculate_xml_versioned_digest": {OUTSIDE: (181,), REPEATS: (185,)},
        "pcmk__verify_digest": {FAILURE: (208, 216), REPEATS: (214,)},
        "crm_md5sum": {REPEATS: (262, 270), FAILURE: (273,)},
    },
    "lib/common/patchset.c": {
        "add_xml_changes_to_patchset": {OUTSIDE: (131,)},
        "xml_repair_v1_diff": {OUTSIDE: (195, 245)},
        "xml_create_patchset": {REPEATS: (338, 348, 356, 367), FAILURE: (379,)},
        "subtract_v1_xml_object": {OUTSIDE: (471, 486, 582, 594)},
        "process_v1_removals": {OUTSIDE: (656,)},
        "process_v1_additions": {OUTSIDE: (705,), FAILURE: (711,)},
        "find_patch_xml_node": {FAILURE: (778,)},
        "xml_patch_versions": {OUTSIDE: (809, 820)},
        "xml_patch_version_check": {OUTSIDE: (853, 871, 877, 880, 892, 897)},
        "apply_v1_patchset": {OUTSIDE: (940, 957), FAILURE: (951, 972)},
        "search_v2_xpath": {OUTSIDE: (1089, 1093)},
        "apply_v2_patchset": {OUTSIDE: (1157, 1166, 1169, 1238, 1256, 1260, 1284, 1299), FAILURE:
            (1173, 1219, 1304)},
        "xml_apply_patchset": {OUTSIDE: (1329, 1368, 1381), FAILURE: (1357,)},
        "apply_xml_diff": {OUTSIDE: (1484, 1505, 1532, 1546), FAILURE: (1499, 1521)},
    },
    "lib/common/xml.c": {
        "xml_track_changes": {REPEATS: (347,)},
        "xml_accept_changes": {REPEATS: (452,)},
        "pcmk__xe_first_child": {REPEATS: (526, 529)},
        "pcmk__xe_set_score": {OUTSIDE: (626, 638)},
        "free_xml_with_position": {REPEATS: (931,)},
        "mark_attr_deleted": {REPEATS: (1350,)},
        "mark_attr_changed": {REPEATS: (1365,)},
        "mark_attr_moved": {OUTSIDE: (1395,)},
        "mark_created_attrs": {REPEATS: (1477,)},
        "mark_child_moved": {OUTSIDE: (1549,)},
        "pcmk__xml_update": {REPEATS: (1704, 1705, 1752, 1756, 1782, 1786)},
        "delete_xe_if_matching": {REPEATS: (1832, 1833)},
        "replace_xe_if_matching": {REPEATS: (1948, 1949)},
        "update_xe_if_matching": {REPEATS: (2040, 2041)},
        "expand_idref": {FAILURE: (2185,)},
        "pcmk__xml_artefact_root": {FAILURE: (2217,)},
        "find_artefact": {FAILURE: (2245,)},
        "find_xml_node": {FAILURE: (2545, 2552)},
        "replace_xml_child": {REPEATS: (2612, 2613, 2617, 2618)},
        "copy_in_properties": {FAILURE: (2705, 2708), REPEATS: (2717,)},
    },
    "lib/common/nvpair.c": {
        "crm_xml_add": {REPEATS: (334,)},
        "crm_element_value": {FAILURE: (463, 468)},
        "crm_element_value_int": {FAILURE: (506, 510)},
        "crm_element_value_ll": {FAILURE: (595,)},
        "crm_element_value_ms": {FAILURE: (625, 631)},
        "hash2smartfield": {REPEATS: (801, 804)},
        "hash2field": {REPEATS: (831,)},
        "hash2nvpair": {REPEATS: (925,)},
        "xml2list": {REPEATS: (954, 955, 958, 966, 977)},
        "crm_xml_replace": {REPEATS: (1128,)},
    },
    "daemons/controld/controld_matrix.c": {},
    "daemons/controld/controld_callbacks.c": {
        "peer_update_callback": {OUTSIDE: (129, 268, 281, 294, 297, 304, 314, 317, 330, 362),
            REPEATS: (142, 193), PLUMBING: (207, 211, 219)},
        "crm_fsa_trigger": {PLUMBING: (375, 378)},
    },
    "lib/cluster/membership.c": {
        "pcmk__cluster_lookup_remote_node": {PLUMBING: (184,)},
        "pcmk__cluster_forget_remote_node": {PLUMBING: (208,)},
        "pcmk__cluster_is_node_active": {FAILURE: (372,)},
        "should_forget_cluster_node": {PLUMBING: (423,)},
        "pcmk__cluster_forget_cluster_node": {PLUMBING: (455, 477)},
        "destroy_crm_node": {PLUMBING: (528,)},
        "pcmk__cluster_destroy_node_caches": {PLUMBING: (566, 573, 580)},
        "dump_peer_hash": {PLUMBING: (636,)},
        "search_cluster_member_cache": {PLUMBING: (674, 685, 697, 708, 711, 724, 734, 756), FAILURE:
            (715, 728, 738, 745)},
        "pcmk__purge_node_from_cache": {PLUMBING: (845,)},
        "remove_conflicting_peer": {FAILURE: (880,)},
        "pcmk__get_node": {PLUMBING: (942, 955, 961, 978, 981)},
        "update_peer_uname": {FAILURE: (1005, 1007, 1017), PLUMBING: (1011,)},
        "crm_update_peer_proc": {FAILURE: (1084,), REPEATS: (1119, 1122, 1158)},
        "pcmk__update_peer_expected": {FAILURE: (1179,), PLUMBING: (1194, 1198)},
        "update_peer_state_iter": {FAILURE: (1226,), REPEATS: (1249, 1264, 1276)},
        "pcmk__reap_unseen_nodes": {PLUMBING: (1316, 1330)},
        "find_cib_cluster_node": {PLUMBING: (1349, 1361, 1371, 1374, 1384, 1406)},
        "reap_crm_member": {PLUMBING: (1540, 1549, 1556)},
    },
    "daemons/controld/controld_join_client.c": {
        "do_cl_join_announce": {GAP: (75, 92)},
        "do_cl_join_offer_respond": {REPEATS: (117,), OUTSIDE: (122, 139)},
        "join_query_callback": {OUTSIDE: (154,), FAILURE: (160,)},
        "set_join_state": {OUTSIDE: (196, 206, 216, 219)},
        "do_cl_join_finalize_respond": {OUTSIDE: (268, 364)},
    },
    "daemons/controld/controld_join_dc.c": {
        "crm_update_peer_join": {GAP: (133, 140, 146)},
        "join_make_offer": {REPEATS: (228,)},
        "do_dc_join_offer_all": {OUTSIDE: (278,)},
        "do_dc_join_offer_one": {FAILURE: (317,)},
        "compare_int_fields": {FAILURE: (365, 371)},
        "do_dc_join_filter_offer": {OUTSIDE: (408,), REPEATS: (524, 560)},
        "join_node_state_commit_callback": {OUTSIDE: (701, 704)},
        "do_dc_join_ack": {OUTSIDE: (738, 742, 753, 845)},
        "finalize_join_for": {OUTSIDE: (870, 879, 887)},
    },
    "daemons/controld/controld_election.c": {
        "do_election_vote": {FAILURE: (102,)},
        "do_election_count_vote": {FAILURE: (151,), OUTSIDE: (178,)},
        "feature_update_callback": {OUTSIDE: (188,)},
        "do_dc_release": {REPEATS: (289,), FAILURE: (286,)},
    },
    "daemons/controld/controld_cib.c": {
        "handle_cib_disconnect": {PLUMBING: (45,)},
        "controld_disconnect_cib_manager": {PLUMBING: (104,)},
        "do_cib_control": {PLUMBING: (141, 170), FAILURE: (154, 174, 179, 190, 196)},
        "cib_op_timeout": {OUTSIDE: (224, 232)},
        "crmd_cib_smart_opt": {OUTSIDE: (253,)},
        "cib_delete_callback": {REPEATS: (267, 269)},
        "controld_delete_resource_history": {FAILURE: (421, 435), OUTSIDE: (446, 448, 453)},
        "build_parameter_list": {OUTSIDE: (524, 533, 540, 545)},
        "append_restart_list": {OUTSIDE: (603, 605)},
        "append_secure_list": {OUTSIDE: (636, 639)},
        "controld_add_resource_history_xml_as": {OUTSIDE: (686, 711), FAILURE: (693,)},
        "cib_rsc_callback": {OUTSIDE: (771, 776, 779)},
        "controld_update_cib": {REPEATS: (836,), FAILURE: (843,)},
        "controld_update_resource_history": {FAILURE: (887,), OUTSIDE: (934, 947)},
        "controld_delete_action_history": {OUTSIDE: (977, 982)},
    },
    "daemons/controld/controld_utils.c": {
        "fsa_input2string": {FAILURE: (132,)},
        "fsa_state2string": {FAILURE: (193,)},
        "fsa_cause2string": {FAILURE: (236,)},
        "fsa_action2string": {FAILURE: (440,)},
        "fsa_dump_inputs": {OUTSIDE: tuple(range(458, 525, 3))},
        "fsa_dump_actions": {OUTSIDE: tuple(range(532, 683, 3))},
    },
    "daemons/controld/controld_control.c": {
        "do_ha_control": {PLUMBING: (52, 85), FAILURE: (72, 89)},
        "do_shutdown_req": {OUTSIDE: (116,)},
        "crmd_fast_exit": {REPEATS: (130, 137)},
        "crmd_exit": {PLUMBING: (159, 170, 179, 189, 200, 287, 294, 299, 314), FAILURE: (163,),
            GAP: (212,)},
        "do_exit": {REPEATS: (329,)},
        "do_startup": {PLUMBING: (343, 353)},
        "accept_controller_client": {PLUMBING: (366,)},
        "dispatch_controller_ipc": {PLUMBING: (396,)},
        "ipc_client_disconnected": {PLUMBING: (412,)},
        "ipc_connection_destroyed": {PLUMBING: (425,)},
        "do_stop": {PLUMBING: (435,)},
        "do_started": {GAP: (455, 460, 467, 474, 481, 488), PLUMBING: (493,), FAILURE: (496,)},
        "config_query_callback": {FAILURE: (532, 536, 550), OUTSIDE: (555,)},
        "controld_trigger_config_as": {OUTSIDE: (630,)},
        "crm_read_options": {OUTSIDE: (645,)},
        "crm_shutdown": {OUTSIDE: (673,)},
    },
    "daemons/controld/controld_corosync.c": {
        "crmd_cs_dispatch": {FAILURE: (44, 64), REPEATS: (56,)},
        "crmd_cs_destroy": {FAILURE: (81,)},
    },
    "daemons/controld/controld_membership.c": {
        "reap_dead_nodes": {GAP: (37,)},
        "crmd_node_update_complete": {OUTSIDE: (97,), FAILURE: (100, 101, 105, 106)},
        "create_node_state_update": {OUTSIDE: (130, 142)},
        "remove_conflicting_node_callback": {OUTSIDE: (202,)},
        "search_conflicting_node_callback": {OUTSIDE: (216, 263)},
        "node_list_update_callback": {FAILURE: (291, 292, 296, 297)},
        "populate_cib_nodes": {OUTSIDE: (329, 362)},
        "cib_quorum_update_complete": {REPEATS: (401,), FAILURE: (404, 405)},
    },
    "daemons/controld/controld_messages.c": {
        "register_fsa_input_adv": {FAILURE: (70, 124, 142, 164), GAP: (98, 113, 158),
            PLUMBING: (125, 132)},
        "fsa_dump_queue": {GAP: (181,)},
        "delete_fsa_input": {PLUMBING: (212, 238), FAILURE: (232,)},
        "get_message": {REPEATS: (253,)},
        "fsa_typed_data_adv": {FAILURE: (263, 266, 269)},
        "relay_message": {PLUMBING: (364, 366, 474, 476, 495, 498, 499, 515, 517), FAILURE: (372,
            375, 381, 383, 508, 510), OUTSIDE: (461, 463), REPEATS: (467, 489), GAP: (488,)},
        "authorize_version": {PLUMBING: (533,)},
        "controld_authorize_ipc_message": {PLUMBING: (569, 584, 597, 598, 606)},
        "handle_message": {FAILURE: (630, 632)},
        "handle_failcount_op": {FAILURE: (670,), OUTSIDE: (678,)},
        "handle_lrm_delete": {OUTSIDE: (737, 763)},
        "create_ping_reply": {OUTSIDE: (842,)},
        "verify_feature_set": {OUTSIDE: (981, 984)},
        "handle_shutdown_self_ack": {OUTSIDE: (1001, 1007, 1014, 1021)},
        "handle_shutdown_ack": {OUTSIDE: (1033, 1041, 1044, 1051)},
        "handle_request": {REPEATS: (1064,), FAILURE: (1066, 1217, 1218), OUTSIDE: (1120, 1139,
            1183, 1185)},
        "handle_response": {OUTSIDE: (1229, 1249), FAILURE: (1231, 1238, 1258)},
        "handle_shutdown_request": {OUTSIDE: (1281, 1283)},
        "send_msg_via_ipc": {FAILURE: (1342,)},
        "broadcast_remote_state_message": {OUTSIDE: (1369,)},
    },
    "daemons/controld/controld_schedulerd.c": {
        "save_cib_contents": {FAILURE: (68, 71)},
        "handle_disconnect": {FAILURE: (92,)},
        "handle_reply": {FAILURE: (129,), OUTSIDE: (158,)},
        "new_schedulerd_ipc_connection": {FAILURE: (193, 202)},
        "do_pe_control": {OUTSIDE: (230,), FAILURE: (233,)},
        "controld_stop_sched_timer": {OUTSIDE: (276,)},
        "do_pe_invoke": {FAILURE: (331, 356), OUTSIDE: (338, 342, 351, 365)},
        "force_local_option": {FAILURE: (383,), OUTSIDE: (396, 406)},
        "do_pe_invoke_callback": {FAILURE: (449, 500), OUTSIDE: (455, 461, 465, 471, 506)},
    },
    "daemons/controld/controld_te_actions.c": {
        "execute_cluster_action": {OUTSIDE: (148, 155), FAILURE: (182, 190)},
        "controld_record_action_event": {FAILURE: (278,), OUTSIDE: (314,)},
        "controld_record_action_timeout": {OUTSIDE: (330,)},
        "execute_rsc_action": {FAILURE: (376, 445, 462), OUTSIDE: (452, 458)},
        "te_update_job_count_on": {OUTSIDE: (524,)},
        "allowed_on_node": {OUTSIDE: (600, 607, 613)},
        "notify_crmd": {REPEATS: (707,), FAILURE: (748,)},
    },
    "daemons/controld/controld_te_events.c": {
        "fail_incompletable_actions": {REPEATS: (156,)},
        "update_failcount": {OUTSIDE: (196, 243), FAILURE: (204,)},
        "get_cancel_action": {OUTSIDE: (335, 339)},
        "confirm_cancel_action": {OUTSIDE: (363,)},
        "process_graph_event": {OUTSIDE: (474, 538), FAILURE: (464,)},
    },
    "daemons/controld/controld_te_callbacks.c": {
        "te_update_diff_v1": {OUTSIDE: (120, 122, 188, 196)},
        "process_resource_updates": {OUTSIDE: (258, 266)},
        "abort_unless_down": {OUTSIDE: (320, 324), FAILURE: (312,)},
        "process_op_deletion": {FAILURE: (343,)},
        "process_delete_diff": {OUTSIDE: (372,)},
        "te_update_diff_element_v2": {OUTSIDE: (428, 438, 462, 468), FAILURE: (455, 493, 528)},
        "te_update_diff_v2": {OUTSIDE: (538,)},
        "te_update_diff": {OUTSIDE: (557, 561, 568, 579), FAILURE: (592,)},
        "process_te_message": {OUTSIDE: (611, 619, 627, 632), FAILURE: (639,)},
        "cib_action_updated": {FAILURE: (655,)},
        "action_timer_callback": {OUTSIDE: (683,)},
    },
    "lib/pacemaker/pcmk_graph_consumer.c": {
        "free_graph_action": {FAILURE: (38,)},
        "update_synapse_ready": {OUTSIDE: (118, 124, 129)},
        "update_synapse_confirmed": {OUTSIDE: (149, 156, 163)},
        "pcmk__set_graph_functions": {OUTSIDE: (218,)},
        "should_fire_synapse": {OUTSIDE: (241, 249, 256, 268, 275)},
        "initiate_action": {OUTSIDE: (304, 308, 314, 318), FAILURE: (322,)},
        "fire_synapse": {FAILURE: (347,)},
        "pseudo_action_dummy": {OUTSIDE: (393,), FAILURE: (389,)},
        "pcmk__execute_graph": {OUTSIDE: (448, 458, 486, 514), FAILURE: (474,)},
        "unpack_action": {OUTSIDE: (616,), FAILURE: (545, 547, 561, 563, 569, 570, 611)},
        "unpack_synapse": {OUTSIDE: (637, 654, 672, 680, 701)},
        "pcmk__unpack_graph": {OUTSIDE: (813,)},
        "pcmk__event_from_graph_action": {OUTSIDE: (876,), FAILURE: (853,)},
    },
    "daemons/controld/controld_te_utils.c": {
        "stop_te_timer": {OUTSIDE: (28, 32)},
        "te_graph_trigger": {REPEATS: (42,), OUTSIDE: (46, 73, 77, 82)},
        "controld_trigger_graph_as": {PLUMBING: (121,)},
        "node_pending_timer_popped": {OUTSIDE: (194,)},
        "init_node_pending_timer": {OUTSIDE: (226,)},
        "update_abort_priority": {OUTSIDE: (323, 326, 333)},
    },
    "daemons/controld/controld_timers.c": {
        "controld_stop_timer": {GAP: (96, 103)},
        "crm_timer_popped": {OUTSIDE: (189, 211), GAP: (217,)},
        "controld_configure_fsa_timers": {PLUMBING: (323, 333)},
        "controld_shutdown_start_countdown": {OUTSIDE: (480,)},
    },
    "daemons/controld/controld_transition.c": {
        "do_te_control": {GAP: (57,), OUTSIDE: (61,), FAILURE: (71, 77)},
        "do_te_invoke": {GAP: (103, 139), OUTSIDE: (156,), FAILURE: (133, 161, 162)},
    },
    # the models have no fencing that ends, but for the news that a node was fenced (`fenced`)
    "daemons/controld/controld_fencing.c": {
        "update_stonith_max_attempts": {OUTSIDE: (55,)},
        "set_fence_reaction": {FAILURE: (75,)},
        "cib_fencing_updated": {FAILURE: (199, 201), OUTSIDE: (206,)},
        "update_node_state_after_fencing": {OUTSIDE: (245,)},
        "remove_stonith_cleanup": {OUTSIDE: (336,)},
        "fail_incompletable_stonith": {OUTSIDE: (431, 438)},
        "tengine_stonith_connection_destroy": {PLUMBING: (452, 457)},
        "handle_fence_notification": {FAILURE: (498,), OUTSIDE: (524, 527)},
        "controld_timer_fencer_connect": {PLUMBING: (676, 701, 710, 729), FAILURE: (670, 684)},
        "do_stonith_history_sync": {OUTSIDE: (776,)},
        "tengine_stonith_callback": {FAILURE: (791, 828, 837)},
        "controld_execute_fence_action": {FAILURE: (979,)},
        "tengine_stonith_history_synced": {OUTSIDE: (1060,)},
        "te_trigger_stonith_history_sync": {OUTSIDE: (1103, 1112)},
    },
    "daemons/controld/controld_fsa.c": {
        "init_dotfile": {OUTSIDE: tuple(range(44, 83))},
        "do_fsa_action": {OUTSIDE: (93,)},
        "do_log": {OUTSIDE: (118, 125, 130, 135)},
        "controld_trigger_fsa_as": {OUTSIDE: (176,)},
        "s_crmd_fsa": {REPEATS: (190,), OUTSIDE: (210, 266, 288)},
        "s_crmd_fsa_actions": {FAILURE: (508,)},
        "log_fsa_input": {OUTSIDE: (521, 523, 526, 532, 533)},
        "do_state_transition": {OUTSIDE: (597,), REPEATS: (661, 666, 677, 696, 711)},
    },
}

# files of which no reducer reads a line that the catalog does not list, by reason: those of
# Pacemaker, by path, and those of libqb, by name
OTHER_FILES: dict[str, tuple[str, ...]] = {
    PLUMBING: (
        "include/crm/common/internal.h", "lib/cib/cib_client.c", "lib/cib/cib_native.c",
        "lib/cluster/cluster.c", "lib/cluster/corosync.c", "lib/common/io.c",
        "lib/common/ipc_attrd.c", "lib/common/ipc_client.c", "lib/common/ipc_common.c",
        "lib/common/ipc_server.c", "lib/common/mainloop.c", "lib/common/procfs.c",
        "daemons/controld/pacemaker-controld.c",
    ),
    OUTSIDE: (
        "daemons/controld/controld_attrd.c", "daemons/controld/controld_execd.c",
        "daemons/controld/controld_metadata.c", "daemons/controld/controld_throttle.c",
        "lib/cib/cib_attrs.c", "lib/common/watchdog.c", "lib/fencing/st_actions.c",
        "lib/fencing/st_client.c", "lib/lrmd/lrmd_client.c",
        "lib/pacemaker/pcmk_graph_logging.c",
        "lib/services/services_linux.c",
    ),
}
LIBQB = ("ipc_setup.c", "ipc_shm.c", "ipcc.c", "ipcs.c", "ringbuffer.c", "ringbuffer_helper.c",
         "unix.c")
# the kinds of lines of the catalog that no reducer reads (testbed/design_cib.py,
# testbed/design_controld.py or testbed/checks.py may), by reason
CATALOG_ONLY: dict[str, tuple[str, ...]] = {
    # how many clients wait; and of a controller, when its state machine stops with actions left, when
    # its timers start, how many nodes are in which phase then, and the quorum that a node sees that is not the DC
    GAP: ("waitlist-size", "fsa-stall", "fsa-reset", "timer-started", "timer-runs", "timer-phases",
          "quorum-changed"),
    # and what the DC orders in a transition, what a node does with that, and what the DC makes of it
    OUTSIDE: ("fsa-exit", "te-named", "te-redundant", "action-ordered", "pseudo-done", "te-aborted",
              "te-abort-suppressed", "event-invalid", "event-other", "event-confirmed", "time-up", "action-offline",
              "action-unordered", "agent-asked", "op-requested", "op-refused", "op-pending", "op-result",
              # and what they do as clients have histories erased and nodes removed
              "erase-all", "erase-executor", "erase-pending", "erase-answered", "erase-marked", "erase-complete",
              "result-unrecorded", "result-unrecordable", "op-unstarted", "node-forgotten", "node-kept",
              # and what they make of the fencing of a node
              "fence-requested", "fence-told", "fence-outdated", "fence-succeeded", "fence-failed", "fence-retried",
              "fence-limit", "fenced-recorded", "fenced-cleanup", "fenced-purged", "fenced-self", "fenced-external",
              "fenced-dc", "fenced-maybe-dc", "te-ended"),
    REPEATS: ("offer-raised", "verdict-raised", "node-state", "cib-changed", "cib-lost"),
}
# pragma: no mutate end


def _accounted() -> tuple[frozenset[str], frozenset[str]]:
    """The calls (`file.c:line`) and the files that this module or the catalog accounts for."""
    calls = {f"{logcat.basename(s.file)}:{s.line}" for s in logcat.SITES}
    calls |= {f"{logcat.basename(file)}:{line}" for file, functions in UNREAD.items()
              for reasons in functions.values() for lines in reasons.values() for line in lines}
    files = {logcat.basename(f) for group in OTHER_FILES.values() for f in group}
    return frozenset(calls), frozenset(files | set(LIBQB))


_CALLS, _FILES = _accounted()


def unlisted(events: Iterable[dict[str, Any]]) -> dict[str, int]:
    """The calls (`file.c:line`) that logged lines of the modeled daemons (DAEMONS) and that
    neither the catalog nor this module accounts for, with the number of their lines."""
    counts: Counter[str] = Counter()
    for ev in events:
        if (ev.get("type") != "log" or not ev.get("loc")
                or logcat.basename(ev.get("src", "")) not in DAEMONS):
            continue
        call = logcat.basename(ev["loc"])
        if call not in _CALLS and call.rsplit(":", 1)[0] not in _FILES:
            counts[call] += 1
    return dict(sorted(counts.items()))
