#!/usr/bin/env bash

# SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
# SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
# SPDX-License-Identifier: MIT OR Apache-2.0

# Uploads each named build of heka-check to the release bucket and reads it back through the
# public URL hkc downloads it from. Each must hash to a build hkc/checker.txt pins. The key is
# heka/heka-check/VERSION/PLATFORM/heka-check-SHA256, VERSION being hkc's: a release's builds
# sit under its version, and the hash in the name keeps each object immutable.
set -euo pipefail

root="$(dirname "${BASH_SOURCE[0]}")/../.."
site=${HEKA_RELEASE_SITE:-https://releases.oumuamua.dev}
pins="$root/hkc/checker.txt"

usage() {
  echo "usage: bash formal/tools/publish.sh HEKA_CHECK..." >&2
  echo "  AWS_PROFILE names the AWS profile, HEKA_RELEASE_BUCKET the bucket as s3://NAME" >&2
}

if (($# == 0)); then
  usage
  exit 2
fi

if [[ -z "${HEKA_RELEASE_BUCKET:-}" ]]; then
  echo "error: HEKA_RELEASE_BUCKET names no release bucket" >&2
  usage
  exit 2
fi

bucket=$HEKA_RELEASE_BUCKET

package=$(cargo pkgid --offline --manifest-path "$root/Cargo.toml" -p hkc)
version=${package##*#}
version=${version##*@}

if [[ ! "$version" =~ ^[0-9]+\.[0-9]+\.[0-9]+ ]]; then
  echo "error: cargo names hkc's package $package, which carries no version" >&2
  exit 1
fi

for build in "$@"; do
  digest=$(shasum -a 256 "$build" | cut -d' ' -f1)
  platform=$(awk -v digest="$digest" \
    '$1 == digest && $2 != "statement" && $2 != "hekate" { print $2 }' "$pins")

  if [[ -z "$platform" ]]; then
    echo "error: hkc/checker.txt pins no build hashing to $digest, as $build does" >&2
    exit 1
  fi

  key="heka/heka-check/$version/$platform/heka-check-$digest"
  aws s3 cp --only-show-errors "$build" "$bucket/$key"

  served=$(curl --fail --silent --show-error --proto =https --tlsv1.2 "$site/$key" \
    | shasum -a 256 | cut -d' ' -f1)

  if [[ "$served" != "$digest" ]]; then
    echo "error: $site/$key serves bytes hashing to $served, not $digest" >&2
    exit 1
  fi

  echo "published: heka-check for $platform at $site/$key"
done
