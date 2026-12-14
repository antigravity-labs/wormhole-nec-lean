# Traversable wormhole throats and the null energy condition, in Lean 4

Code for the paper *Traversable wormhole throats and the null energy condition: infinitely flat throats and a machine-checked logical core* (Jose Bay, 2026).

Morris and Thorne showed that the throat of a static traversable wormhole violates the **null energy condition (NEC)**. Hochberg and Visser defined the throat of a time-dependent wormhole as a two-surface of minimal area on a null hypersurface and showed that the NEC fails at or near it under a flare-out condition of finite order. [`Wormhole.lean`](Wormhole.lean) shows that no finite order is needed, so the result also covers infinitely flat throats, and checks the logical core of these theorems in Lean 4 with Mathlib.

The physical inputs (components of the Einstein tensor, the Raychaudhuri equation, the first variation of area) enter as named, local hypotheses; Lean checks every step from them to the conclusions. All 19 main statements depend only on Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry` (see `axioms.log`).

## Main statements

- `Wormhole.mt_throat_not_nec`, `Wormhole.mt_throat_field`: the NEC fails at the throat of a Morris–Thorne wormhole (`b(r₀) = r₀`, `b'(r₀) < 1`) and on a one-sided neighbourhood of it.
- `Wormhole.surface_throat_nec_violated`: if pushing a throat along its null congruence increases its area for all small pushes in some direction, then `Tₐᵦ lᵃ lᵇ < 0` at points arbitrarily close to it. No flare-out condition of finite order is needed.
- `Wormhole.static_isopotential_throat_not_nec`: the static isopotential case of Hochberg and Visser.

## How to check

Requires [elan](https://github.com/leanprover/elan). Lean and Mathlib are pinned to `v4.36.0` (`lean-toolchain`, `lake-manifest.json`).

```bash
lake exe cache get            # downloads the compiled Mathlib
lake env lean Wormhole.lean   # exit status 0 = all proofs check
./check_axioms.sh             # prints the axioms of each main statement into axioms.log
```

## Symbolic checks (Python 3, SymPy)

- `einstein_mt.py` → `einstein_mt.json`: Einstein tensor of the Morris–Thorne metric and of a time-dependent version, from the metric.
- `garganta_plana.py` → `.json`: the infinitely flat throat `ds² = -2 du dv + R(u)² dΩ²`, `R² = r₀²{1 + e^(-1/u²)[2 + sin(u⁻⁴)]}`: strict area minimum at `u = 0`, every derivative of the expansion vanishing there, and `Tₐᵦ lᵃ lᵇ < 0` on spheres accumulating at it.
- `hv_contraejemplo.py` → `.json`: a smooth function with a strict minimum at 0 whose second derivative is negative at points accumulating at 0.
- `ejemplo_dinamico.py` → `.json`: a time-dependent example where the NEC holds on the sphere of minimal radius, which is then not a throat for light.

## Note on authorship

The author used an AI system (Claude) for much of the Lean code, the checks and the drafting, under his direction. He checked every statement and takes full responsibility for the content.

## Citing

Jose Bay, Vienna, Austria (jose.bay@antigravity.com). Until the paper is posted, please cite this repository.

## License

Code: [Apache-2.0](LICENSE), the same as Mathlib.
