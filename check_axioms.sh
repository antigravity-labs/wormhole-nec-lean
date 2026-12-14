#!/usr/bin/env bash
# Compiles Wormhole.lean with `#print axioms` for each main statement and writes axioms.log.
# Run from the repository root after `lake exe cache get`.
set -u
S=".axioms_check.lean"; cp Wormhole.lean "$S"
for th in Wormhole.nec_rho_add_pr Wormhole.nec_diag_iff Wormhole.mtNEC_throat Wormhole.mt_throat_neg Wormhole.flare_out_iff Wormhole.mt_throat_not_nec Wormhole.mt_throat_field Wormhole.static_isopotential_throat Wormhole.static_isopotential_throat_not_nec Wormhole.raychaudhuri_focus Wormhole.throat_of_focusing Wormhole.throat_nec_violated_of_focusing Wormhole.throat_nec_violated Wormhole.throat_nec_accumulates Wormhole.surface_throat_of_focusing Wormhole.surface_throat_nec_violated_of_focusing Wormhole.surface_throat_nec_violated Wormhole.surface_throat_nec_accumulates Wormhole.focusing; do echo "#print axioms $th" >> "$S"; done
lake env lean "$S" > axioms.log 2>&1; echo "EXIT $?" >> axioms.log
echo "SHA256 Wormhole.lean $(shasum -a 256 Wormhole.lean | cut -d' ' -f1)" >> axioms.log; rm -f "$S"
echo "19 statements; $(grep -c 'depends on axioms: \[propext, Classical.choice, Quot.sound\]' axioms.log) with standard axioms only; $(grep -c "declaration uses 'sorry'" axioms.log) sorry"
