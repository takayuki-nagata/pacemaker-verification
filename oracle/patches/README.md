<!-- SPDX-License-Identifier: GPL-2.0-or-later -->
# Patches to Pacemaker

`oracle/Containerfile` applies every `*.patch` here, in name order, with `git apply` to the
fetched upstream tree before it configures and builds Pacemaker. The submodule
`upstream/pacemaker` itself is never edited.

Name patches `NNNN-short-description.patch` and start each with a comment that says why the
oracle needs it (for example, instrumentation that prints an intermediate value). Every
patch is part of the image tag and is listed in the image's `SOURCES.md`.
