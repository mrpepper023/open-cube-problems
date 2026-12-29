#!/usr/bin/env bash
# Prepare a fresh Ubuntu runner: the pinned Lean installer, the sandbox and the Mathlib cache.
set -euo pipefail
cd "$(dirname "$0")/.."
sudo apt-get update -qq && sudo apt-get install -y -qq bubblewrap > /dev/null
# Ubuntu 24.04 keeps ordinary programs from making the user namespaces that bubblewrap needs.
sudo sysctl -qw kernel.apparmor_restrict_unprivileged_userns=0
tmp=$(mktemp -d)
curl -sSfL -o "$tmp/elan.tar.gz" https://github.com/leanprover/elan/releases/download/v4.5.0/elan-x86_64-unknown-linux-gnu.tar.gz
echo "797beeb1244d07a6887942f85b32b5c03339c5a69adbb24ffa6ca747eb6bd5e4  $tmp/elan.tar.gz" | sha256sum -c -
tar -xzf "$tmp/elan.tar.gz" -C "$tmp"
"$tmp/elan-init" -y --default-toolchain none > /dev/null
echo "$HOME/.elan/bin" >> "$GITHUB_PATH"
export PATH="$HOME/.elan/bin:$PATH"
lake exe cache get
df -h . | tail -1
