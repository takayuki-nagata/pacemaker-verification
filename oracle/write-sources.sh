#!/usr/bin/env bash
# SPDX-License-Identifier: GPL-2.0-or-later
#
# Writes /usr/share/doc/pcmk-verif-ci/SOURCES.md at image build time: what the image
# redistributes, built from which sources and with which options, so that the corresponding
# source of the GPL/LGPL components can be obtained. Runs in the last stage of
# oracle/Containerfile with its build args and environment.
set -euo pipefail

out=/usr/share/doc/pcmk-verif-ci
mkdir -p "$out"
commit=$(git -C /opt/pacemaker-src rev-parse HEAD)
version=$(/opt/pacemaker/sbin/crm_simulate --version | head -n 1)
lean_version="${LEAN_TOOLCHAIN#leanprover/lean4:v}"

{
    echo "# Sources of this image"
    echo
    echo "## Pacemaker (GPL-2.0-or-later, LGPL-2.1-or-later for its libraries)"
    echo
    echo "- Version: ${version}"
    echo "- Source: https://github.com/ClusterLabs/pacemaker, commit ${commit}"
    echo "  (also in this image, with the patches below applied: /opt/pacemaker-src)"
    echo "- Configure options: ${PCMK_CONFIGURE_OPTIONS}"
    echo "- Installed in: /opt/pacemaker"
    echo "- License texts: /opt/pacemaker-src/COPYING, /opt/pacemaker-src/licenses/"
    echo "- The same source with the same patches is built a second time with sanitizers:"
    echo "  configure options ${PCMK_SAN_CONFIGURE_OPTIONS}; installed in /opt/pacemaker-san"
    echo
    echo "### Patches applied"
    echo
    found=0
    for p in /opt/oracle/patches/*.patch; do
        [ -e "$p" ] || continue
        found=1
        echo "- $(basename "$p") (sha256 $(sha256sum "$p" | cut -d' ' -f1)); in this image: $p"
    done
    [ "$found" = 1 ] || echo "- none"
    echo
    echo "## Lean ${lean_version} (Apache-2.0)"
    echo
    echo "- https://github.com/leanprover/lean4/releases/tag/v${lean_version},"
    echo "  lean-${lean_version}-linux.tar.zst, checked by sha256 (oracle/lean-toolchains.sha256)"
    echo "- elan ${ELAN_VERSION} (Apache-2.0 OR MIT): https://github.com/leanprover/elan/releases/tag/${ELAN_VERSION},"
    echo "  sha256 ${ELAN_SHA256}"
    echo
    echo "## uv ${UV_VERSION} (Apache-2.0 OR MIT)"
    echo
    echo "- https://github.com/astral-sh/uv/releases/tag/${UV_VERSION},"
    echo "  uv-x86_64-unknown-linux-gnu.tar.gz, sha256 ${UV_SHA256}; in this image: /usr/local/bin/uv"
    echo
    echo "## Ubuntu 24.04 packages"
    echo
    echo "Base image docker.io/library/ubuntu:24.04 (pinned by digest in oracle/Containerfile)."
    echo "Sources: the Ubuntu archive (apt-get source <package>=<version>); license texts in"
    echo "/usr/share/doc/<package>/copyright."
    echo
    echo '```'
    dpkg-query -W -f '${Package} ${Version}\n'
    echo '```'
} > "$out/SOURCES.md"
echo "wrote $out/SOURCES.md"
