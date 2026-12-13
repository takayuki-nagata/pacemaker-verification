#!/usr/bin/env bash
# SPDX-License-Identifier: GPL-2.0-or-later
#
# Writes /usr/share/doc/pcmk-verif-ci/SOURCES.md at image build time: what the image
# redistributes, built from which sources and with which options, so that the corresponding
# source of the GPL/LGPL components can be obtained. Runs in the last stage of
# oracle/Containerfile with its build args and environment.
#
# The license texts of elan, uv and some libraries in the Lean archive, which their archives
# leave out, are downloaded to licenses/ next to it, checked by sha256 (not those of Rust
# crates: SOURCES.md says so); a text that SOURCES.md names but the image lacks fails the build.
set -euo pipefail

out=/usr/share/doc/pcmk-verif-ci
mkdir -p "$out"
commit=$(git -C /opt/pacemaker-src rev-parse HEAD)
version=$(/opt/pacemaker/sbin/crm_simulate --version | head -n 1)
lean_version="${LEAN_TOOLCHAIN#leanprover/lean4:v}"
lean_dir="${ELAN_HOME}/toolchains/$(echo "${LEAN_TOOLCHAIN}" | sed 's|/|--|; s|:|---|')"

die() { echo "write-sources: $*" >&2; exit 1; }

# What the Lean archive bundles without naming it in its LICENSES, and the versions below, were
# read from this release (flake.nix, flake.lock, CMakeLists.txt, src/CMakeLists.txt and
# script/prepare-llvm-linux.sh of the tag, and the archive's files): review them for another.
[ "$lean_version" = 4.36.0 ] \
    || die "the list of what Lean bundles is for 4.36.0, not ${lean_version}: review it"

# fetch <sha256> <file in licenses/> <owner/repo/tag/path on GitHub>
fetch() {
    curl -fsSL -o "$out/licenses/$2" "https://raw.githubusercontent.com/$3"
    echo "$1  $out/licenses/$2" | sha256sum -c - >&2
}
mkdir -p "$out/licenses"
fetch 8173d5c29b4f956d532781d2b86e4e30f83e6b7878dce18c919451d6ba707c90 elan-LICENSE-APACHE \
    "leanprover/elan/${ELAN_VERSION}/LICENSE-APACHE"
fetch 920d8685aa3276617133e07d67502148a619eb274b3bba58c9b45d718b687831 elan-LICENSE-MIT \
    "leanprover/elan/${ELAN_VERSION}/LICENSE-MIT"
fetch c71d239df91726fc519c6eb72d318ec65820627232b2f796219e87dcf35d0ab4 uv-LICENSE-APACHE \
    "astral-sh/uv/${UV_VERSION}/LICENSE-APACHE"
fetch 860e3d7a86b84e6a7012c7a635fc64df475cebc6cce34dfeb73a5982ec58176c uv-LICENSE-MIT \
    "astral-sh/uv/${UV_VERSION}/LICENSE-MIT"
fetch 16de0c32b265cb7d46a6d3bd614f259dd4d693a5e26b3407b04aae8d73041f0c libuv-LICENSE \
    libuv/libuv/v1.48.0/LICENSE
fetch 262c44bd2cdba037e6d2a82fba15f5800d292bc993a6f5d6b6ea487744d02836 libuv-LICENSE-extra \
    libuv/libuv/v1.48.0/LICENSE-extra
fetch 7d5450cb2d142651b8afa315b5f238efc805dad827d91ba367d8516bc9d49e7a openssl-LICENSE.txt \
    openssl/openssl/openssl-3.6.0/LICENSE.txt
fetch 82ade5d7d9b029044b5fbbc326207fc47c2d44ee4dd71e8a559c36d728217de9 mimalloc-LICENSE \
    microsoft/mimalloc/v3.4.5/LICENSE

# text <path>: prints the path of a license text, which must be in the image
text() {
    [ -s "$1" ] || die "no license text $1"
    echo "  License text: $1"
}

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
    echo "  lean-${lean_version}-linux.tar.zst, checked by sha256 (oracle/lean-toolchains.sha256);"
    echo "  in this image: ${lean_dir}"
    text "${lean_dir}/LICENSE"
    echo "- The archive bundles other software. Its own list, with the license texts, covers LLVM,"
    echo "  the GNU C Library, GNU MP, CaDiCaL, leantar, lean4lean, nanoda, con-leche, con-ron and"
    echo "  lean-beam:"
    text "${lean_dir}/LICENSES"
    text "${lean_dir}/lib/lean-beam/LICENSE"
    echo
    echo "Bundled as well, but not in that list:"
    echo
    echo "- libuv 1.48.0 (MIT, with parts under BSD-2-Clause and ISC):"
    echo "  https://github.com/libuv/libuv/tree/v1.48.0"
    text "$out/licenses/libuv-LICENSE"
    text "$out/licenses/libuv-LICENSE-extra"
    echo "- OpenSSL 3.6.0 (Apache-2.0): https://github.com/openssl/openssl/tree/openssl-3.6.0"
    text "$out/licenses/openssl-LICENSE.txt"
    echo "- mimalloc 3.4.5 (MIT): https://github.com/microsoft/mimalloc/tree/v3.4.5"
    text "$out/licenses/mimalloc-LICENSE"
    echo "- libgcc_s and libatomic of GCC 7.3.0 (GPL-3.0-or-later WITH GCC-exception-3.1); the text"
    echo "  of the exception is in the copyright file of Ubuntu's libgcc-s1"
    text /usr/share/common-licenses/GPL-3
    text /usr/share/doc/libgcc-s1/copyright
    echo "- zlib 1.2.11 (Zlib): https://github.com/madler/zlib/tree/v1.2.11"
    text /usr/share/doc/zlib1g/copyright
    echo "- Batteries and lean4export (Apache-2.0), compiled into lean4lean, at the revisions in its"
    echo "  lake-manifest.json: https://github.com/leanprover-community/batteries and"
    echo "  https://github.com/leanprover/lean4export"
    text /usr/share/common-licenses/Apache-2.0
    echo
    echo "Sources of the bundled GPL and LGPL libraries:"
    echo
    echo "- GNU C Library 2.26: https://ftp.gnu.org/gnu/glibc/glibc-2.26.tar.xz"
    echo "- GNU MP 6.3.0: https://ftp.gnu.org/gnu/gmp/gmp-6.3.0.tar.xz"
    echo "- GCC 7.3.0: https://ftp.gnu.org/gnu/gcc/gcc-7.3.0/gcc-7.3.0.tar.xz"
    echo "- Lean's release takes them from nixpkgs 18.03, whose build recipes and patches are in"
    echo "  https://releases.nixos.org/nixos/18.03/nixos-18.03.133402.cb0e20d6db9/nixexprs.tar.xz"
    echo "  (GNU MP with the source of a newer nixpkgs); flake.nix and flake.lock of"
    echo "  https://github.com/leanprover/lean4/tree/v${lean_version} say how"
    echo
    echo "Sources of the other bundled programs: CMakeLists.txt and src/CMakeLists.txt of the same"
    echo "tag name the repository and revision of each; LLVM is the build"
    echo "https://github.com/leanprover/lean-llvm/releases/tag/23.1.1."
    echo
    echo "## elan ${ELAN_VERSION} (Apache-2.0 OR MIT)"
    echo
    echo "- https://github.com/leanprover/elan/releases/tag/${ELAN_VERSION},"
    echo "  elan-x86_64-unknown-linux-gnu.tar.gz, sha256 ${ELAN_SHA256};"
    echo "  in this image: ${ELAN_HOME}/bin"
    text "$out/licenses/elan-LICENSE-APACHE"
    text "$out/licenses/elan-LICENSE-MIT"
    echo
    echo "## uv ${UV_VERSION} (Apache-2.0 OR MIT)"
    echo
    echo "- https://github.com/astral-sh/uv/releases/tag/${UV_VERSION},"
    echo "  uv-x86_64-unknown-linux-gnu.tar.gz, sha256 ${UV_SHA256}; in this image: /usr/local/bin/uv"
    text "$out/licenses/uv-LICENSE-APACHE"
    text "$out/licenses/uv-LICENSE-MIT"
    echo
    echo "## Rust crates in elan, uv and Lean's tools"
    echo
    echo "elan, uv, and leantar, nanoda and con-ron in the Lean archive are Rust programs, linked"
    echo "statically with the crates they depend on, some of which contain C libraries. Their"
    echo "archives do not carry the license texts of those crates, and neither does this image."
    echo "The crates and their versions are in the Cargo.lock of each program; each crate's source,"
    echo "with its license, is at https://crates.io/crates/<name>/<version>."
    echo
    echo "- elan: https://github.com/leanprover/elan/blob/${ELAN_VERSION}/Cargo.lock"
    echo "  (C libraries among them: OpenSSL, curl, zstd)"
    echo "- uv: https://github.com/astral-sh/uv/blob/${UV_VERSION}/Cargo.lock"
    echo "  (C libraries among them: AWS-LC, jemalloc, bzip2, xz, zstd)"
    echo "- leantar, nanoda, con-ron: the repositories named by Lean's CMake files (see above)"
    echo "  (C libraries among them: zstd in leantar, mimalloc in con-ron)"
    echo
    echo "Not in any Cargo.lock: all five contain Rust's standard library (MIT OR Apache-2.0,"
    echo "https://github.com/rust-lang/rust), and elan and leantar also contain musl (MIT,"
    echo "https://musl.libc.org). Their license texts are not collected here either."
    echo
    echo "## Ubuntu 24.04 packages"
    echo
    echo "Base image docker.io/library/ubuntu:24.04 (pinned by digest in oracle/Containerfile)."
    echo "Sources: the Ubuntu archive (apt-get source <source package>=<source version>), or, for"
    echo "versions it no longer has, https://launchpad.net/ubuntu/+source/<source package>; license"
    echo "texts in /usr/share/doc/<package>/copyright. Each line is: package, version, source"
    echo "package, source version."
    echo
    echo '```'
    dpkg-query -W -f '${Package} ${Version} ${source:Package} ${source:Version}\n'
    echo '```'
} > "$out/SOURCES.md"
echo "wrote $out/SOURCES.md"
