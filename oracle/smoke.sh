#!/usr/bin/env bash
# SPDX-License-Identifier: GPL-2.0-or-later
#
# Smoke test of a built oracle image; runs inside it:
#   podman run --rm <image> bash -s -- <LEAN_TOOLCHAIN> <PCMK_COMMIT> < oracle/smoke.sh
# Checks that Lean is the toolchain lean-toolchain names, that Pacemaker was built from the
# recorded commit, that crm_simulate runs one of upstream's scheduler inputs offline, that the
# sanitizer build is the same commit, and that the test bed's tools and the license texts are
# installed.
set -euo pipefail

[ $# -eq 2 ] || { echo "usage: smoke.sh <LEAN_TOOLCHAIN> <PCMK_COMMIT>" >&2; exit 2; }
toolchain=$1 commit=$2
fail() { echo "smoke: FAIL: $*" >&2; exit 1; }

lean_version=$(lean --version)
echo "smoke: $lean_version"
grep -q "version ${toolchain#leanprover/lean4:v}[ ,]" <<<"$lean_version" || fail "Lean is not $toolchain"
lake --version >/dev/null || fail "lake does not run"

built=$(git -C /opt/pacemaker-src rev-parse HEAD)
[ "$built" = "$commit" ] || fail "Pacemaker source is $built, not $commit"
# `crm_simulate --version` prints only the release; `pacemakerd --features` prints the build
# hash, which configure took from `git log --pretty=format:%h` of the source tree.
features=$(pacemakerd --features | head -n 1)
echo "smoke: $features"
short=$(git -C /opt/pacemaker-src log --pretty=format:%h -n 1)
grep -qF "(Build: $short)" <<<"$features" || fail "pacemakerd --features does not name build $short"
crm_simulate --version | grep -q '^Pacemaker ' || fail "crm_simulate --version"

input=/opt/pacemaker-src/cts/scheduler/xml/simple1.xml
out=$(mktemp -d)
crm_simulate -x "$input" -S -s > "$out/simulate.txt" 2>&1 || { cat "$out/simulate.txt" >&2; fail "crm_simulate -x $input -S"; }
grep -q "Transition Summary" "$out/simulate.txt" || { cat "$out/simulate.txt" >&2; fail "no transition summary"; }
rm -rf "$out"

# The sanitizer build: the same build hash, the sanitizers in its features, and its own
# libraries (through RUNPATH) rather than those of /opt/pacemaker that ldconfig knows.
san=/opt/pacemaker-san
san_features=$("$san/sbin/pacemakerd" --features 2>&1)
echo "smoke: sanitizer build: $(head -n 1 <<<"$san_features")"
grep -qF "(Build: $short)" <<<"$san_features" || fail "$san/sbin/pacemakerd is not build $short"
for f in asan ubsan; do
    grep -qw "$f" <<<"$san_features" || fail "$san/sbin/pacemakerd --features lacks $f"
done
for exe in "$san/sbin/pacemakerd" "$san/libexec/pacemaker/pacemaker-attrd"; do
    libs=$(ldd "$exe")
    grep -q 'libasan' <<<"$libs" || fail "$exe is not linked with libasan"
    grep -q "libcrmcommon.so.* => $san/lib/" <<<"$libs" || fail "$exe does not load $san/lib/libcrmcommon"
done

# The test bed's tools
corosync -v | head -n 1 | sed 's/^/smoke: /'
for tool in corosync corosync-keygen corosync-cmapctl ip nft tc nsenter unshare pgrep; do
    command -v "$tool" >/dev/null || fail "$tool missing"
done

[ -s /usr/share/doc/pcmk-verif-ci/SOURCES.md ] || fail "SOURCES.md missing"
for f in elan-LICENSE-APACHE elan-LICENSE-MIT uv-LICENSE-APACHE uv-LICENSE-MIT libuv-LICENSE \
        libuv-LICENSE-extra openssl-LICENSE.txt mimalloc-LICENSE; do
    [ -s "/usr/share/doc/pcmk-verif-ci/licenses/$f" ] || fail "license text $f missing"
done
lean_prefix=$(lean --print-prefix)
for f in LICENSE LICENSES; do
    [ -s "$lean_prefix/$f" ] || fail "Lean's $f missing"
done
uv --version | grep -q "^uv ${UV_VERSION} " || fail "uv is not ${UV_VERSION}"
for tool in python3 xmllint git; do
    command -v "$tool" >/dev/null || fail "$tool missing"
done
echo "smoke: OK"
