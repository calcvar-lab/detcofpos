#!/bin/bash
# Independent check of the formalization with the external type checker nanoda.
# Usage (from lean/, after `lake build`):
#   scripts/check_nanoda.sh <lean4export binary> <nanoda_bin> [work directory]
# lean4export must be built at the tag v4.33.0 (https://github.com/leanprover/lean4export) and
# nanoda_bin from https://github.com/ammkrn/nanoda_lib. The export contains every declaration listed
# in scripts/CheckAxioms.lean and all their dependencies (Mathlib included). An axiom other than
# propext, Classical.choice and Quot.sound stops the check.
set -eo pipefail
EXPORTER="$1"; NANODA="$2"; WORK="${3:-$(mktemp -d)}"
[ -x "$EXPORTER" ] && [ -x "$NANODA" ] || { echo "usage: $0 <lean4export> <nanoda_bin> [workdir]"; exit 2; }
mkdir -p "$WORK"
names=(); while IFS= read -r l; do names+=("DetCofPos.$l"); done \
  < <(sed -n 's/^#print axioms //p' scripts/CheckAxioms.lean)
echo "Exporting ${#names[@]} declarations and their dependencies"
lake env "$EXPORTER" DetCofPos -- "${names[@]}" > "$WORK/export.ndjson"
# nanoda accepts an empty export: check that every listed declaration is really exported.
LC_ALL=C grep -oE '"str":"[^"]*"' "$WORK/export.ndjson" | LC_ALL=C sort -u > "$WORK/names.txt"
for t in "${names[@]}"; do
  grep -qxF "\"str\":\"${t##*.}\"" "$WORK/names.txt" || { echo "missing: $t"; exit 1; }
done
cat > "$WORK/config.json" <<JSON
{
  "export_file_path": "$WORK/export.ndjson",
  "num_threads": 8,
  "stack_size_bytes": 1073741824,
  "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
  "unpermitted_axiom_hard_error": true,
  "nat_extension": true,
  "string_extension": true,
  "print_axioms": true,
  "pp_to_stdout": true,
  "print_success_message": true
}
JSON
"$NANODA" "$WORK/config.json"
