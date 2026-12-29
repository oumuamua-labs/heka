#!/usr/bin/env bash

# SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
# SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
# SPDX-License-Identifier: MIT OR Apache-2.0

# Every job of the gate, or the jobs named. tools/gate.py lists them.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")"
exec python3 -I tools/gate.py "$@"
