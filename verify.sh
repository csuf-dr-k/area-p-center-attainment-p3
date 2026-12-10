#!/usr/bin/env bash

set -euo pipefail

cd "$(dirname "${BASH_SOURCE[0]}")"

export LC_ALL=C

WORK=$(mktemp -d)
trap 'rm -rf "$WORK"' EXIT

echo "=== TOOLCHAIN ==="

cat lean-toolchain
lean --version
lake --version
python3 --version

echo "=== SOURCE INTEGRITY ==="

sha256sum -c SHA256SUMS.txt

echo "=== INSTALL PINNED DEPENDENCIES ==="

lake exe cache get

echo "=== CHECK DEPENDENCY REVISIONS ==="

python3 - <<'PY'
import json
import subprocess
from pathlib import Path

manifest = json.loads(
    Path("lake-manifest.json").read_text()
)

for package in manifest["packages"]:
    directory = Path(".lake/packages") / package["name"]

    actual = subprocess.check_output(
        ["git", "-C", str(directory), "rev-parse", "HEAD"],
        text=True
    ).strip()

    if actual != package["rev"]:
        raise RuntimeError(
            f'{package["name"]}: revision mismatch'
        )

    print(f'PASS: {package["name"]} {actual}')

print("DEPENDENCY VERIFICATION: PASS")
PY

echo "=== BUILD FORMAL PROOF ==="

/usr/bin/time -v lake build

echo "=== AXIOM AUDIT ==="

/usr/bin/time -v lake env lean AxiomAudit.lean \
    2>&1 | tee "$WORK/axiom-audit.txt"

echo "=== VALIDATE AXIOM DEPENDENCIES ==="

python3 - "$WORK/axiom-audit.txt" <<'PY'
import re
import sys
from pathlib import Path

expected = {
    "square_cover",
    "exact_square_cover",
    "exact_witness_lower_bound",
    "exact_p3_attainment",
    "omitted_witness_strict_cover",
    "exact_attainment_iff_contains_witness",
    "minimum_attaining_cardinality",
    "unique_minimum_attaining_set",
    "witnessSet_attains",
    "exact_p3_global_minimality",
}

allowed = {
    "propext",
    "Classical.choice",
    "Quot.sound",
}

text = Path(sys.argv[1]).read_text()

matches = re.findall(
    r"'P3Attainment\.(\w+)'\s+depends on axioms:\s*\[([^\]]*)\]",
    text,
    flags=re.DOTALL,
)

verified = set()

for theorem, raw_axioms in matches:
    axioms = {
        x.strip()
        for x in raw_axioms.split(",")
        if x.strip()
    }

    if theorem not in expected:
        raise RuntimeError(
            f"Unexpected theorem: {theorem}"
        )

    if theorem in verified:
        raise RuntimeError(
            f"Duplicate audit: {theorem}"
        )

    if not axioms <= allowed:
        raise RuntimeError(
            f"{theorem}: unexpected axioms {axioms - allowed}"
        )

    verified.add(theorem)

    print(
        f"PASS: {theorem}: "
        f"{', '.join(sorted(axioms))}"
    )

if verified != expected:
    raise RuntimeError(
        f"Missing audit results: {expected - verified}"
    )

print(
    f"AXIOM AUDIT: PASS "
    f"({len(verified)}/{len(expected)})"
)
PY

echo "=== INDEPENDENT EXACT PYTHON VERIFICATION ==="

for name in \
    P3_Six_Point_Audit \
    P3_Independent_Set_Audit \
    P3_Global_Minimality_Exact_Audit
do
    echo
    echo "--- $name ---"

    python3 -I "scripts/${name}.py" \
        | tee "$WORK/${name}_Output.txt"

    diff -u \
        "verification/expected/${name}_Output.txt" \
        "$WORK/${name}_Output.txt"

    echo "PASS: $name"
done

echo "PYTHON VERIFICATION: PASS (3/3)"

echo "=== VERIFY ALL ARTIFACTS UNCHANGED ==="

sha256sum -c SHA256SUMS.txt

echo
echo "============================================"
echo "P3 EXACT ATTAINMENT AND MINIMALITY: PASS"
echo "============================================"
