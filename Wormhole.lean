import Mathlib

set_option linter.style.header false

/-!
# Traversable wormhole throats need NEC violation: machine-checked logical core

Lean `v4.36.0`, Mathlib `v4.36.0`.  Single file, no `sorry`.

Stress tensors are given by their components in an orthonormal frame (index 0 = time).
Physics that is *derived* (Einstein tensor of the metric, first variation of area,
Raychaudhuri equation) enters as explicit, named hypotheses; Lean checks the logic from those
hypotheses to the conclusion.  The Einstein-tensor formulas for the spherical cases are
re-derived from the metric in `einstein_mt.py` (results in `einstein_mt.json`).
All hypotheses of Parts B and C are local: on an interval / one-sided neighbourhood
(Part B) or on the window swept by the deformation (Part C), so caustics outside that window
are not excluded.

## Part A — algebra of the NEC
* `nec_rho_add_pr`: NEC ⇒ `ρ + p_r ≥ 0` (null vectors `(1, ±1, 0, 0)`).
* `nec_diag_iff`: for `T = diag(ρ, p₁, p₂, p₃)`, NEC ⇔ `ρ + pᵢ ≥ 0` for `i = 1, 2, 3`.

## Part B — Morris–Thorne throat
Metric `ds² = -e^{2Φ} dt² + dr²/(1 - b/r) + r² dΩ²`.  From `einstein_mt.py`:
`8π (ρ + p_r) = (b' r - b)/r³ + 2 (1 - b/r) Φ'/r`  (`mtNEC`).
* `mtNEC_throat`, `mt_throat_neg`: at a throat `b(r₀) = r₀` this is `(b'(r₀) - 1)/r₀²`,
  negative iff `b'(r₀) < 1`.
* `flare_out_iff`: `(b - b' r)/(2b²) > 0` at the throat ⇔ `b'(r₀) < 1` (the identification of
  this expression with the embedding `d²r/dz²` is done in `einstein_mt.py`, not in Lean).
* `mt_throat_not_nec`: the NEC fails at the throat.
* `mt_throat_field`: with `T₀₀ + T₁₁` continuous at `r₀` within `r ≥ r₀`, the NEC fails on
  some `[r₀, r₀ + δ)`.

## Part B' — static isopotential throat (Hochberg–Visser 1997, gr-qc/9704082)
Formalizes their inequality (l. 1310–1337 of their source): with their `G_tt`, `G_nn`,
* `static_isopotential_throat`: simple flare-out `∂ₙ tr K ≤ 0` ⇒ `ρ + p_n ≤ 0`.
* `static_isopotential_throat_not_nec`: strong flare-out (or `K ≠ 0`) ⇒ the NEC fails.

## Part C — generic throats via the Raychaudhuri equation (Hochberg–Visser 1998)
Along a null generator with affine parameter `u`, expansion `θ`, shear² `σ² ≥ 0`, zero
twist, `θ' = -θ²/2 - σ² - 8π T(l,l)` (Einstein equations).
* `raychaudhuri_focus`: NEC ⇒ `θ' ≤ -θ²/2`.
* `throat_of_focusing`, `surface_throat_of_focusing`: abstract forms, for any pointwise
  condition `P` that implies focusing; the `_nec_violated_of_focusing` versions take `P = NEC`
  (the conclusion of `MetricField.null_raychaudhuri_focusing_of_nec_4d` in
  pseudo-riemannian-lean, commit 363a8b65); the `_nec_violated` versions take
  `P = (T(l,l) ≥ 0)` with the Raychaudhuri equation and conclude `T(l,l) < 0`.
* `throat_nec_violated`: if the bundle area `A` (`A' = θ A`, `A > 0`) has a local minimum at
  `u = 0` and `A(u₁) > A(0)`, then `T(l,l) < 0` at some `u ∈ (0, u₁)`.
* `throat_nec_accumulates`: with a strict minimum on the right, such points accumulate at 0.
* `surface_throat_nec_violated`: a surface `Σ` with `θ = 0` on every generator, pushed by
  `u = ε f(x)`, first variation `A'(ε) = ∫ J ε x · f x · θ_x(ε f x) dμ`, `J ≥ 0`.  If
  `A(ε₁) > A(0)`, then `T(l,l) < 0` at some `(x, u)` with `|u| ≤ ε₁ |f x|`.  No symmetry, no
  staticity, no Taylor expansion and no finite order of flare-out: it covers infinitely flat
  throats.  `surface_throat_nec_accumulates`: the accumulation corollary.
* `focusing`: `θ' ≤ -θ²/2` with `θ(0) < 0` forces any interval `[0, L]` on which `θ` stays
  differentiable to have `L < -2/θ(0)` (caustic).
-/

open Matrix Filter Topology Set MeasureTheory

namespace Wormhole

/-! ## Part A — the null energy condition -/

/-- Null energy condition for a stress tensor given by its orthonormal components
`T : Fin 4 → Fin 4 → ℝ` (index 0 = time): `T(k,k) ≥ 0` for every null vector `k`. -/
def NEC (T : Matrix (Fin 4) (Fin 4) ℝ) : Prop :=
  ∀ k : Fin 4 → ℝ, -(k 0) ^ 2 + (k 1) ^ 2 + (k 2) ^ 2 + (k 3) ^ 2 = 0 →
    0 ≤ ∑ a, ∑ b, T a b * k a * k b

/-- `T(k,k)`. -/
def quad (T : Matrix (Fin 4) (Fin 4) ℝ) (k : Fin 4 → ℝ) : ℝ := ∑ a, ∑ b, T a b * k a * k b

/-- A null vector in the orthonormal frame. -/
def IsNull (k : Fin 4 → ℝ) : Prop := -(k 0) ^ 2 + (k 1) ^ 2 + (k 2) ^ 2 + (k 3) ^ 2 = 0

lemma nec_quad {T : Matrix (Fin 4) (Fin 4) ℝ} (h : NEC T) {k : Fin 4 → ℝ} (hk : IsNull k) :
    0 ≤ quad T k := h k hk

/-- The NEC implies `ρ + p_r ≥ 0`, i.e. `T₀₀ + T₁₁ ≥ 0` (null vectors `(1, ±1, 0, 0)`).
Only symmetry of `T` is used; no diagonality. -/
theorem nec_rho_add_pr (T : Matrix (Fin 4) (Fin 4) ℝ) (hT : Tᵀ = T) (h : NEC T) :
    0 ≤ T 0 0 + T 1 1 := by
  have hs : T 1 0 = T 0 1 := by simpa [transpose_apply] using congrFun (congrFun hT 0) 1
  have h1 := h ![1, 1, 0, 0] (by norm_num)
  have h2 := h ![1, -1, 0, 0] (by norm_num)
  simp [Fin.sum_univ_four] at h1 h2
  linarith

/-- Diagonal (anisotropic fluid) stress tensor `diag(ρ, p₁, p₂, p₃)`. -/
def diag4 (ρ p1 p2 p3 : ℝ) : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal ![ρ, p1, p2, p3]

lemma quad_diag4 (ρ p1 p2 p3 : ℝ) (k : Fin 4 → ℝ) :
    quad (diag4 ρ p1 p2 p3) k = ρ * k 0 ^ 2 + p1 * k 1 ^ 2 + p2 * k 2 ^ 2 + p3 * k 3 ^ 2 := by
  simp [quad, diag4, Fin.sum_univ_four, Matrix.diagonal_apply]
  ring

/-- For a diagonal stress tensor, NEC ⇔ `ρ + pᵢ ≥ 0` for each principal pressure. -/
theorem nec_diag_iff (ρ p1 p2 p3 : ℝ) :
    NEC (diag4 ρ p1 p2 p3) ↔ 0 ≤ ρ + p1 ∧ 0 ≤ ρ + p2 ∧ 0 ≤ ρ + p3 := by
  constructor
  · intro h
    have h1 := h ![1, 1, 0, 0] (by norm_num)
    have h2 := h ![1, 0, 1, 0] (by norm_num)
    have h3 := h ![1, 0, 0, 1] (by norm_num)
    change 0 ≤ quad _ _ at h1 h2 h3
    rw [quad_diag4] at h1 h2 h3
    simp at h1 h2 h3
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3⟩ k hk
    change 0 ≤ quad _ _
    rw [quad_diag4]
    have hk0 : k 0 ^ 2 = k 1 ^ 2 + k 2 ^ 2 + k 3 ^ 2 := by linarith
    rw [hk0]
    nlinarith [mul_nonneg h1 (sq_nonneg (k 1)), mul_nonneg h2 (sq_nonneg (k 2)),
      mul_nonneg h3 (sq_nonneg (k 3))]

/-! ## Part B — Morris–Thorne throat -/

/-- `8π (ρ + p_r)` for the Morris–Thorne metric at radius `r`, with `b = b(r)`,
`b' = b'(r)`, `Φ' = Φ'(r)` (derived from the metric in `einstein_mt.py`). -/
noncomputable def mtNEC (r b b' Φ' : ℝ) : ℝ := (b' * r - b) / r ^ 3 + 2 * (1 - b / r) * Φ' / r

/-- At a throat `b(r₀) = r₀` the redshift term drops out: `8π (ρ + p_r) = (b'(r₀) - 1)/r₀²`. -/
lemma mtNEC_throat (r0 b' Φ' : ℝ) (hr : 0 < r0) : mtNEC r0 r0 b' Φ' = (b' - 1) / r0 ^ 2 := by
  have : r0 ≠ 0 := hr.ne'
  unfold mtNEC
  rw [div_self this, sub_self, mul_zero, zero_mul, zero_div, add_zero]
  field_simp

theorem mt_throat_neg (r0 b' Φ' : ℝ) (hr : 0 < r0) (hb' : b' < 1) : mtNEC r0 r0 b' Φ' < 0 := by
  rw [mtNEC_throat _ _ _ hr]
  exact div_neg_of_neg_of_pos (by linarith) (by positivity)

/-- Flare-out of the embedding surface: `d²r/dz² = (b - b' r)/(2 b²)` (checked in
`einstein_mt.py`) is positive at the throat `b = r₀` iff `b'(r₀) < 1`. -/
theorem flare_out_iff (r0 b' : ℝ) (hr : 0 < r0) :
    0 < (r0 - b' * r0) / (2 * r0 ^ 2) ↔ b' < 1 := by
  have h2 : 0 < 2 * r0 ^ 2 := by positivity
  rw [div_pos_iff_of_pos_right h2]
  constructor
  · intro h; by_contra hc; push Not at hc; nlinarith
  · intro h; nlinarith

/-- **Morris–Thorne throat theorem.**  If the orthonormal stress tensor at the throat
satisfies the Einstein equation `8π (T₀₀ + T₁₁) = 8π(ρ + p_r) = mtNEC` with `b(r₀) = r₀`
and flare-out `b'(r₀) < 1`, the NEC fails there. -/
theorem mt_throat_not_nec (T : Matrix (Fin 4) (Fin 4) ℝ) (hT : Tᵀ = T) (r0 b' Φ' : ℝ)
    (hr : 0 < r0) (hE : 8 * Real.pi * (T 0 0 + T 1 1) = mtNEC r0 r0 b' Φ') (hb' : b' < 1) :
    ¬ NEC T := by
  intro h
  have h1 := nec_rho_add_pr T hT h
  have h2 := mt_throat_neg r0 b' Φ' hr hb'
  have : 0 ≤ 8 * Real.pi * (T 0 0 + T 1 1) := by positivity
  linarith

/-- **Near the throat (one-sided, local).**  In Morris–Thorne coordinates the chart covers
`r ≥ r₀` only, so everything is stated on the right of `r₀`.  `T r` is the orthonormal stress
tensor at radius `r`; the Einstein equation for `ρ + p_r` is used **only at `r₀`** (with
`b0 = b(r₀) = r₀`, `b'0 = b'(r₀) < 1`, `Φ'0 = Φ'(r₀)`); symmetry of `T r` is assumed only for
`r` near `r₀` on the right, and `r ↦ T₀₀ + T₁₁` only needs to be continuous at `r₀` within
`[r₀, ∞)`.  Conclusion: the NEC fails at every radius in some interval `[r₀, r₀ + δ)`. -/
theorem mt_throat_field (T : ℝ → Matrix (Fin 4) (Fin 4) ℝ) (r0 b0 b'0 Φ'0 : ℝ)
    (hr : 0 < r0) (hthroat : b0 = r0) (hflare : b'0 < 1)
    (hE : 8 * Real.pi * (T r0 0 0 + T r0 1 1) = mtNEC r0 b0 b'0 Φ'0)
    (hT : ∀ᶠ r in 𝓝[≥] r0, (T r)ᵀ = T r)
    (hcont : ContinuousWithinAt (fun r => T r 0 0 + T r 1 1) (Ici r0) r0) :
    ∀ᶠ r in 𝓝[≥] r0, ¬ NEC (T r) := by
  have hneg : T r0 0 0 + T r0 1 1 < 0 := by
    rw [hthroat] at hE
    have := mt_throat_neg r0 b'0 Φ'0 hr hflare
    by_contra hc; push Not at hc
    have : 0 ≤ 8 * Real.pi * (T r0 0 0 + T r0 1 1) := mul_nonneg (by positivity) hc
    linarith
  have hev : ∀ᶠ r in 𝓝[≥] r0, T r 0 0 + T r 1 1 < 0 := by
    have h : Tendsto (fun r => T r 0 0 + T r 1 1) (𝓝[≥] r0) (𝓝 (T r0 0 0 + T r0 1 1)) := hcont
    exact h.eventually (gt_mem_nhds hneg)
  filter_upwards [hev, hT] with r hr' hTr hnec
  have := nec_rho_add_pr (T r) hTr hnec
  linarith

/-! ## Part B' — generic static isopotential throat (Hochberg–Visser, gr-qc/9704082) -/

/-- `tr(K²)` of a symmetric `2×2` matrix is the sum of squares `K₀₀² + 2K₀₁² + K₁₁²`. -/
lemma trace_sq_two (K : Matrix (Fin 2) (Fin 2) ℝ) (hK : Kᵀ = K) :
    trace (K * K) = K 0 0 ^ 2 + 2 * K 0 1 ^ 2 + K 1 1 ^ 2 := by
  have hs : K 1 0 = K 0 1 := by simpa [transpose_apply] using congrFun (congrFun hK 0) 1
  simp [trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, hs]
  ring

/-- **Static isopotential throat** (Hochberg–Visser, gr-qc/9704082, Sec. "isopotential
throat").  `Σ` is a throat in a static slice, `K` its extrinsic curvature (symmetric `2×2`),
`dK = ∂ₙ tr K`, `R2` its Gaussian-curvature scalar, index `1` the unit normal `n`.  With the
Einstein equations `8π ρ = R2/2 + dK - tr(K²)/2` and `8π p_n = -R2/2 - tr(K²)/2` (their
`G_tt` and `G_nn`), the simple flare-out `dK ≤ 0` gives `ρ + p_n ≤ 0` (NEC on the verge),
and the strong flare-out `dK < 0`, or any `K ≠ 0`, makes the NEC fail. -/
theorem static_isopotential_throat (T : Matrix (Fin 4) (Fin 4) ℝ)
    (K : Matrix (Fin 2) (Fin 2) ℝ) (hK : Kᵀ = K) (R2 dK : ℝ)
    (htt : 8 * Real.pi * T 0 0 = R2 / 2 + dK - trace (K * K) / 2)
    (hnn : 8 * Real.pi * T 1 1 = -R2 / 2 - trace (K * K) / 2) (hflare : dK ≤ 0) :
    T 0 0 + T 1 1 ≤ 0 := by
  have hsq := trace_sq_two K hK
  have h8 : 8 * Real.pi * (T 0 0 + T 1 1) ≤ 0 := by
    nlinarith [sq_nonneg (K 0 0), sq_nonneg (K 0 1), sq_nonneg (K 1 1)]
  have hpi : 0 < 8 * Real.pi := by positivity
  by_contra h; push Not at h
  have := mul_pos hpi h
  linarith

theorem static_isopotential_throat_not_nec (T : Matrix (Fin 4) (Fin 4) ℝ) (hT : Tᵀ = T)
    (K : Matrix (Fin 2) (Fin 2) ℝ) (hK : Kᵀ = K) (R2 dK : ℝ)
    (htt : 8 * Real.pi * T 0 0 = R2 / 2 + dK - trace (K * K) / 2)
    (hnn : 8 * Real.pi * T 1 1 = -R2 / 2 - trace (K * K) / 2) (hflare : dK ≤ 0)
    (hstrong : dK < 0 ∨ K ≠ 0) : ¬ NEC T := by
  intro hnec
  have h0 := nec_rho_add_pr T hT hnec
  have hsq := trace_sq_two K hK
  have hpi : 0 < 8 * Real.pi := by positivity
  have hsum : 8 * Real.pi * (T 0 0 + T 1 1) = dK - trace (K * K) := by linarith
  have hge : 0 ≤ 8 * Real.pi * (T 0 0 + T 1 1) := mul_nonneg hpi.le h0
  rcases hstrong with h | h
  · nlinarith [sq_nonneg (K 0 0), sq_nonneg (K 0 1), sq_nonneg (K 1 1)]
  · apply h
    have hz : K 0 0 ^ 2 + 2 * K 0 1 ^ 2 + K 1 1 ^ 2 = 0 := by
      nlinarith [sq_nonneg (K 0 0), sq_nonneg (K 0 1), sq_nonneg (K 1 1)]
    have a : K 0 0 = 0 := by nlinarith [sq_nonneg (K 0 0), sq_nonneg (K 0 1), sq_nonneg (K 1 1)]
    have b : K 0 1 = 0 := by nlinarith [sq_nonneg (K 0 0), sq_nonneg (K 0 1), sq_nonneg (K 1 1)]
    have c : K 1 1 = 0 := by nlinarith [sq_nonneg (K 0 0), sq_nonneg (K 0 1), sq_nonneg (K 1 1)]
    have d : K 1 0 = 0 := by
      have hs : K 1 0 = K 0 1 := by simpa [transpose_apply] using congrFun (congrFun hK 0) 1
      rw [hs, b]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [a, b, c, d]

/-! ## Part C — generic throats: Raychaudhuri focusing -/

/-- Antitone on `[a, b]` from a pointwise derivative bound on `[a, b]`. -/
lemma antitoneOn_Icc_of_deriv {f f' : ℝ → ℝ} {a b : ℝ}
    (hd : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x) (hn : ∀ x ∈ Ioo a b, f' x ≤ 0) :
    AntitoneOn f (Icc a b) := by
  apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b)
  · exact fun x hx => (hd x hx).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact (hd x (Ioo_subset_Icc_self hx)).hasDerivWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact hn x hx

/-- Monotone on `[a, b]` from a pointwise derivative bound on `[a, b]`. -/
lemma monotoneOn_Icc_of_deriv {f f' : ℝ → ℝ} {a b : ℝ}
    (hd : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x) (hn : ∀ x ∈ Ioo a b, 0 ≤ f' x) :
    MonotoneOn f (Icc a b) := by
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
  · exact fun x hx => (hd x hx).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact (hd x (Ioo_subset_Icc_self hx)).hasDerivWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact hn x hx

/-- **Raychaudhuri + NEC.**  For a hypersurface-orthogonal null congruence (zero twist),
`θ' = -θ²/2 - σ² - 8π T(l,l)`; with `σ² ≥ 0` and the NEC (`T(l,l) ≥ 0`, `l` null),
`θ' ≤ -θ²/2 ≤ 0`. -/
theorem raychaudhuri_focus (θ θ' σ2 : ℝ) (T : Matrix (Fin 4) (Fin 4) ℝ) (l : Fin 4 → ℝ)
    (hRay : θ' = -θ ^ 2 / 2 - σ2 - 8 * Real.pi * quad T l) (hσ : 0 ≤ σ2)
    (hl : IsNull l) (hnec : NEC T) : θ' ≤ -θ ^ 2 / 2 := by
  have h := nec_quad hnec hl
  have : 0 ≤ 8 * Real.pi * quad T l := mul_nonneg (by positivity) h
  linarith

/-- The Raychaudhuri equation with `σ² ≥ 0` and `T(l,l) ≥ 0` (only along `l`) gives focusing. -/
lemma raychaudhuri_focus_ll (θ θ' σ2 q : ℝ) (hRay : θ' = -θ ^ 2 / 2 - σ2 - 8 * Real.pi * q)
    (hσ : 0 ≤ σ2) (hq : 0 ≤ q) : θ' ≤ -θ ^ 2 / 2 := by
  have : 0 ≤ 8 * Real.pi * q := mul_nonneg (by positivity) hq
  linarith

/-- **Throat theorem along one generator, abstract form.**  `u` affine parameter on `[0, u₁]`,
`A u > 0` the cross-sectional area of a thin bundle with `A' = θ A`, and `P u` any pointwise
condition that implies focusing `θ' ≤ -θ²/2`.  If `A` has a local minimum at `0` and
`A(0) < A(u₁)`, then `P` fails somewhere in `(0, u₁)`.  All hypotheses are on `[0, u₁]` only. -/
theorem throat_of_focusing (A θ θ' : ℝ → ℝ) (P : ℝ → Prop) {u1 : ℝ} (hu1 : 0 < u1)
    (hA : ∀ u ∈ Icc 0 u1, HasDerivAt A (θ u * A u) u)
    (hApos : ∀ u ∈ Icc 0 u1, 0 < A u)
    (hθ : ∀ u ∈ Icc 0 u1, HasDerivAt θ (θ' u) u)
    (hfoc : ∀ u ∈ Ioo 0 u1, P u → θ' u ≤ -(θ u) ^ 2 / 2)
    (hmin : IsLocalMin A 0) (hstrict : A 0 < A u1) :
    ∃ u ∈ Ioo 0 u1, ¬ P u := by
  by_contra hcon
  push Not at hcon
  have h0 : (0 : ℝ) ∈ Icc 0 u1 := ⟨le_rfl, hu1.le⟩
  have h1 : u1 ∈ Icc 0 u1 := ⟨hu1.le, le_rfl⟩
  -- θ(0) = 0: the area is stationary at the throat
  have hθ0 : θ 0 = 0 := by
    have := hmin.hasDerivAt_eq_zero (hA 0 h0)
    rcases mul_eq_zero.1 this with h | h
    · exact h
    · exact absurd h (hApos 0 h0).ne'
  -- θ is non-increasing on [0, u₁]
  have hθanti : AntitoneOn θ (Icc 0 u1) := by
    refine antitoneOn_Icc_of_deriv hθ fun u hu => ?_
    have := hfoc u hu (hcon u hu)
    nlinarith [sq_nonneg (θ u)]
  -- hence θ ≤ 0 on [0, u₁], so A is non-increasing there
  have hAanti : AntitoneOn A (Icc 0 u1) := by
    refine antitoneOn_Icc_of_deriv hA fun u hu => ?_
    have hu' := Ioo_subset_Icc_self hu
    have hθu : θ u ≤ 0 := by rw [← hθ0]; exact hθanti h0 hu' hu'.1
    exact mul_nonpos_of_nonpos_of_nonneg hθu (hApos u hu').le
  have := hAanti h0 h1 hu1.le
  linarith

/-- **Throat theorem along one generator, focusing interface.**  The only input from
Einstein's equations is `hfoc`: on `(0, u₁)`, wherever the NEC holds, `θ' ≤ -θ²/2`.  This is the
conclusion of `MetricField.null_raychaudhuri_focusing_of_nec_4d` in pseudo-riemannian-lean
(commit 363a8b65, `Matter/EnergyConditions/NullFocusing.lean`), read along the generator. -/
theorem throat_nec_violated_of_focusing (A θ θ' : ℝ → ℝ) (T : ℝ → Matrix (Fin 4) (Fin 4) ℝ)
    {u1 : ℝ} (hu1 : 0 < u1)
    (hA : ∀ u ∈ Icc 0 u1, HasDerivAt A (θ u * A u) u)
    (hApos : ∀ u ∈ Icc 0 u1, 0 < A u)
    (hθ : ∀ u ∈ Icc 0 u1, HasDerivAt θ (θ' u) u)
    (hfoc : ∀ u ∈ Ioo 0 u1, NEC (T u) → θ' u ≤ -(θ u) ^ 2 / 2)
    (hmin : IsLocalMin A 0) (hstrict : A 0 < A u1) :
    ∃ u ∈ Ioo 0 u1, ¬ NEC (T u) :=
  throat_of_focusing A θ θ' (fun u => NEC (T u)) hu1 hA hApos hθ hfoc hmin hstrict

/-- **Throat theorem along one generator.**  Focusing derived from the Raychaudhuri equation
`θ' = -θ²/2 - σ² - 8π T(l,l)` (zero twist), `σ² ≥ 0`, `l u` null, all on `[0, u₁]`.  The
conclusion is the strong one: `T(l,l) < 0` at some `u ∈ (0, u₁)` (hence the NEC fails there). -/
theorem throat_nec_violated (A θ θ' σ2 : ℝ → ℝ) (T : ℝ → Matrix (Fin 4) (Fin 4) ℝ)
    (l : ℝ → Fin 4 → ℝ) {u1 : ℝ} (hu1 : 0 < u1)
    (hl : ∀ u ∈ Icc 0 u1, IsNull (l u))
    (hA : ∀ u ∈ Icc 0 u1, HasDerivAt A (θ u * A u) u)
    (hApos : ∀ u ∈ Icc 0 u1, 0 < A u)
    (hθ : ∀ u ∈ Icc 0 u1, HasDerivAt θ (θ' u) u)
    (hRay : ∀ u ∈ Icc 0 u1, θ' u = -(θ u) ^ 2 / 2 - σ2 u - 8 * Real.pi * quad (T u) (l u))
    (hσ : ∀ u ∈ Icc 0 u1, 0 ≤ σ2 u)
    (hmin : IsLocalMin A 0) (hstrict : A 0 < A u1) :
    ∃ u ∈ Ioo 0 u1, quad (T u) (l u) < 0 ∧ ¬ NEC (T u) := by
  obtain ⟨u, hu, hn⟩ := throat_of_focusing A θ θ' (fun u => 0 ≤ quad (T u) (l u)) hu1 hA hApos hθ
    (fun u hu hq => raychaudhuri_focus_ll (θ u) (θ' u) (σ2 u) _ (hRay u (Ioo_subset_Icc_self hu))
      (hσ u (Ioo_subset_Icc_self hu)) hq) hmin hstrict
  have hq : quad (T u) (l u) < 0 := not_le.1 hn
  exact ⟨u, hu, hq, fun h => absurd (nec_quad h (hl u (Ioo_subset_Icc_self hu))) (not_le.2 hq)⟩

/-- **Accumulation.**  All hypotheses on `[0, δ]` only.  If the throat is a strict minimum on
the right (`A 0 < A u` for `u ∈ (0, δ)`), points with `T(l,l) < 0` exist in every `(0, ε)`. -/
theorem throat_nec_accumulates (A θ θ' σ2 : ℝ → ℝ) (T : ℝ → Matrix (Fin 4) (Fin 4) ℝ)
    (l : ℝ → Fin 4 → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hl : ∀ u ∈ Icc 0 δ, IsNull (l u))
    (hA : ∀ u ∈ Icc 0 δ, HasDerivAt A (θ u * A u) u)
    (hApos : ∀ u ∈ Icc 0 δ, 0 < A u)
    (hθ : ∀ u ∈ Icc 0 δ, HasDerivAt θ (θ' u) u)
    (hRay : ∀ u ∈ Icc 0 δ, θ' u = -(θ u) ^ 2 / 2 - σ2 u - 8 * Real.pi * quad (T u) (l u))
    (hσ : ∀ u ∈ Icc 0 δ, 0 ≤ σ2 u) (hmin : IsLocalMin A 0)
    (hstrict : ∀ u ∈ Ioo 0 δ, A 0 < A u) :
    ∀ ε > 0, ∃ u ∈ Ioo 0 ε, quad (T u) (l u) < 0 ∧ ¬ NEC (T u) := by
  intro ε hε
  set u1 := min ε δ / 2 with hu1d
  have hu1 : 0 < u1 := by positivity
  have hu1δ : u1 < δ := by have := min_le_right ε δ; linarith
  have hu1ε : u1 < ε := by have := min_le_left ε δ; linarith
  have hs : ∀ u ∈ Icc 0 u1, u ∈ Icc 0 δ := fun u hu => ⟨hu.1, hu.2.trans hu1δ.le⟩
  obtain ⟨u, hu, hn⟩ := throat_nec_violated A θ θ' σ2 T l hu1 (fun u hu => hl u (hs u hu))
    (fun u hu => hA u (hs u hu)) (fun u hu => hApos u (hs u hu)) (fun u hu => hθ u (hs u hu))
    (fun u hu => hRay u (hs u hu)) (fun u hu => hσ u (hs u hu)) hmin (hstrict u1 ⟨hu1, hu1δ⟩)
  exact ⟨u, ⟨hu.1, hu.2.trans hu1ε⟩, hn⟩

/-- **Hochberg–Visser throat, surface version, abstract form** (no symmetry, no staticity).
`Σ` is a 2-surface (a measure space `(X, μ)` of null generators `x`), extremal for the
congruence `l`: `θ_x(0) = 0` on every generator.  `Σ` is pushed to `u = ε f(x)`, `ε ∈ [0, ε₁]`;
its area `A ε` has first variation `A'(ε) = ∫ J ε x · f x · θ_x(ε f x) dμ` with Jacobian
`J ≥ 0`.  Along generator `x` everything is assumed only on the window
`|u| ≤ ε₁ |f x|` swept by the deformation; `P x u` is any pointwise condition implying
focusing there.  If `A(ε₁) > A(0)`, `P` fails at some `(x, u)` in the window.  No
integrability assumption is needed for this logic (`integral_nonpos` holds for any integrand
`≤ 0`); the first-variation formula `hA` itself presupposes the usual regularity.  For
`ε₁ < 0` apply this to `-f`. -/
theorem surface_throat_of_focusing {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (A : ℝ → ℝ) (f : X → ℝ) (J : ℝ → X → ℝ) (θ θ' : X → ℝ → ℝ) (P : X → ℝ → Prop)
    {ε1 : ℝ} (hε1 : 0 < ε1)
    (hJ : ∀ ε ∈ Icc 0 ε1, ∀ x, 0 ≤ J ε x)
    (hθ : ∀ x, ∀ u ∈ Icc (-(ε1 * |f x|)) (ε1 * |f x|), HasDerivAt (θ x) (θ' x u) u)
    (hfoc : ∀ x, ∀ u ∈ Icc (-(ε1 * |f x|)) (ε1 * |f x|), P x u → θ' x u ≤ -(θ x u) ^ 2 / 2)
    (hθ0 : ∀ x, θ x 0 = 0)
    (hA : ∀ ε ∈ Icc 0 ε1, HasDerivAt A (∫ x, J ε x * f x * θ x (ε * f x) ∂μ) ε)
    (hstrict : A 0 < A ε1) :
    ∃ x u, |u| ≤ ε1 * |f x| ∧ ¬ P x u := by
  by_contra hcon
  push Not at hcon
  -- along each generator, θ is non-increasing on [-ε₁|f x|, ε₁|f x|]
  have hanti : ∀ x, AntitoneOn (θ x) (Icc (-(ε1 * |f x|)) (ε1 * |f x|)) := by
    intro x
    refine antitoneOn_Icc_of_deriv (hθ x) fun u hu => ?_
    have hu' : |u| ≤ ε1 * |f x| := abs_le.2 ⟨hu.1.le, hu.2.le⟩
    have := hfoc x u (Ioo_subset_Icc_self hu) (hcon x u hu')
    nlinarith [sq_nonneg (θ x u)]
  -- so the integrand of the first variation is ≤ 0 for ε ∈ [0, ε₁]
  have hint : ∀ ε ∈ Icc 0 ε1, ∀ x, J ε x * f x * θ x (ε * f x) ≤ 0 := by
    intro ε hε x
    have hc : 0 ≤ ε1 * |f x| := mul_nonneg hε1.le (abs_nonneg _)
    have hmem0 : (0 : ℝ) ∈ Icc (-(ε1 * |f x|)) (ε1 * |f x|) := ⟨by linarith, hc⟩
    have hbound : |ε * f x| ≤ ε1 * |f x| := by
      rw [abs_mul, abs_of_nonneg hε.1]
      exact mul_le_mul_of_nonneg_right hε.2 (abs_nonneg _)
    have hmem : ε * f x ∈ Icc (-(ε1 * |f x|)) (ε1 * |f x|) := abs_le.1 hbound
    have hfθ : f x * θ x (ε * f x) ≤ 0 := by
      rcases le_total 0 (f x) with hf | hf
      · have hu : 0 ≤ ε * f x := mul_nonneg hε.1 hf
        have : θ x (ε * f x) ≤ θ x 0 := hanti x hmem0 hmem hu
        rw [hθ0] at this
        exact mul_nonpos_of_nonneg_of_nonpos hf this
      · have hu : ε * f x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hε.1 hf
        have : θ x 0 ≤ θ x (ε * f x) := hanti x hmem hmem0 hu
        rw [hθ0] at this
        exact mul_nonpos_of_nonpos_of_nonneg hf this
    have := mul_nonpos_of_nonneg_of_nonpos (hJ ε hε x) hfθ
    linarith [mul_assoc (J ε x) (f x) (θ x (ε * f x))]
  have hAanti : AntitoneOn A (Icc 0 ε1) := by
    refine antitoneOn_Icc_of_deriv hA fun ε hε => ?_
    exact integral_nonpos fun x => hint ε (Ioo_subset_Icc_self hε) x
  have := hAanti ⟨le_rfl, hε1.le⟩ ⟨hε1.le, le_rfl⟩ hε1.le
  linarith

/-- **Surface version, focusing interface**: `P x u := NEC (T x u)`. -/
theorem surface_throat_nec_violated_of_focusing {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (A : ℝ → ℝ) (f : X → ℝ) (J : ℝ → X → ℝ) (θ θ' : X → ℝ → ℝ)
    (T : X → ℝ → Matrix (Fin 4) (Fin 4) ℝ) {ε1 : ℝ} (hε1 : 0 < ε1)
    (hJ : ∀ ε ∈ Icc 0 ε1, ∀ x, 0 ≤ J ε x)
    (hθ : ∀ x, ∀ u ∈ Icc (-(ε1 * |f x|)) (ε1 * |f x|), HasDerivAt (θ x) (θ' x u) u)
    (hfoc : ∀ x, ∀ u ∈ Icc (-(ε1 * |f x|)) (ε1 * |f x|),
      NEC (T x u) → θ' x u ≤ -(θ x u) ^ 2 / 2)
    (hθ0 : ∀ x, θ x 0 = 0)
    (hA : ∀ ε ∈ Icc 0 ε1, HasDerivAt A (∫ x, J ε x * f x * θ x (ε * f x) ∂μ) ε)
    (hstrict : A 0 < A ε1) :
    ∃ x u, |u| ≤ ε1 * |f x| ∧ ¬ NEC (T x u) :=
  surface_throat_of_focusing μ A f J θ θ' (fun x u => NEC (T x u)) hε1 hJ hθ hfoc hθ0 hA hstrict

/-- **Hochberg–Visser throat, surface version, from Raychaudhuri**: focusing derived on the
window from `θ' = -θ²/2 - σ² - 8π T(l,l)` (zero twist), `σ² ≥ 0`, `l` null.  Strong
conclusion: `T(l,l) < 0` at some `(x, u)` with `|u| ≤ ε₁ |f x|`. -/
theorem surface_throat_nec_violated {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (A : ℝ → ℝ) (f : X → ℝ) (J : ℝ → X → ℝ) (θ θ' σ2 : X → ℝ → ℝ)
    (T : X → ℝ → Matrix (Fin 4) (Fin 4) ℝ) (l : X → ℝ → Fin 4 → ℝ) {ε1 : ℝ} (hε1 : 0 < ε1)
    (hJ : ∀ ε ∈ Icc 0 ε1, ∀ x, 0 ≤ J ε x)
    (hl : ∀ x, ∀ u ∈ Icc (-(ε1 * |f x|)) (ε1 * |f x|), IsNull (l x u))
    (hθ : ∀ x, ∀ u ∈ Icc (-(ε1 * |f x|)) (ε1 * |f x|), HasDerivAt (θ x) (θ' x u) u)
    (hRay : ∀ x, ∀ u ∈ Icc (-(ε1 * |f x|)) (ε1 * |f x|),
      θ' x u = -(θ x u) ^ 2 / 2 - σ2 x u - 8 * Real.pi * quad (T x u) (l x u))
    (hσ : ∀ x, ∀ u ∈ Icc (-(ε1 * |f x|)) (ε1 * |f x|), 0 ≤ σ2 x u)
    (hθ0 : ∀ x, θ x 0 = 0)
    (hA : ∀ ε ∈ Icc 0 ε1, HasDerivAt A (∫ x, J ε x * f x * θ x (ε * f x) ∂μ) ε)
    (hstrict : A 0 < A ε1) :
    ∃ x u, |u| ≤ ε1 * |f x| ∧ quad (T x u) (l x u) < 0 ∧ ¬ NEC (T x u) := by
  obtain ⟨x, u, hu, hn⟩ := surface_throat_of_focusing μ A f J θ θ'
    (fun x u => 0 ≤ quad (T x u) (l x u)) hε1 hJ hθ
    (fun x u hu hq => raychaudhuri_focus_ll _ _ _ _ (hRay x u hu) (hσ x u hu) hq) hθ0 hA hstrict
  have hq : quad (T x u) (l x u) < 0 := not_le.1 hn
  have hw : u ∈ Icc (-(ε1 * |f x|)) (ε1 * |f x|) := abs_le.1 hu
  exact ⟨x, u, hu, hq, fun h => absurd (nec_quad h (hl x u hw)) (not_le.2 hq)⟩

/-- **Surface accumulation.**  Hypotheses on the window `|u| ≤ δ |f x|`, `ε ∈ [0, δ]` only.  If
`A 0 < A ε` for every `ε ∈ (0, δ)`, then for every `η > 0` there is a point with `T(l,l) < 0`
and `|u| ≤ η |f x|`: violating points accumulate on `Σ` (along the generators where `f ≠ 0`). -/
theorem surface_throat_nec_accumulates {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (A : ℝ → ℝ) (f : X → ℝ) (J : ℝ → X → ℝ) (θ θ' σ2 : X → ℝ → ℝ)
    (T : X → ℝ → Matrix (Fin 4) (Fin 4) ℝ) (l : X → ℝ → Fin 4 → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hJ : ∀ ε ∈ Icc 0 δ, ∀ x, 0 ≤ J ε x)
    (hl : ∀ x, ∀ u ∈ Icc (-(δ * |f x|)) (δ * |f x|), IsNull (l x u))
    (hθ : ∀ x, ∀ u ∈ Icc (-(δ * |f x|)) (δ * |f x|), HasDerivAt (θ x) (θ' x u) u)
    (hRay : ∀ x, ∀ u ∈ Icc (-(δ * |f x|)) (δ * |f x|),
      θ' x u = -(θ x u) ^ 2 / 2 - σ2 x u - 8 * Real.pi * quad (T x u) (l x u))
    (hσ : ∀ x, ∀ u ∈ Icc (-(δ * |f x|)) (δ * |f x|), 0 ≤ σ2 x u)
    (hθ0 : ∀ x, θ x 0 = 0)
    (hA : ∀ ε ∈ Icc 0 δ, HasDerivAt A (∫ x, J ε x * f x * θ x (ε * f x) ∂μ) ε)
    (hstrict : ∀ ε ∈ Ioo 0 δ, A 0 < A ε) :
    ∀ η > 0, ∃ x u, |u| ≤ η * |f x| ∧ quad (T x u) (l x u) < 0 ∧ ¬ NEC (T x u) := by
  intro η hη
  set ε1 := min η δ / 2 with hε1d
  have hε1 : 0 < ε1 := by positivity
  have hε1δ : ε1 < δ := by have := min_le_right η δ; linarith
  have hε1η : ε1 < η := by have := min_le_left η δ; linarith
  have hsI : ∀ ε ∈ Icc 0 ε1, ε ∈ Icc 0 δ := fun ε hε => ⟨hε.1, hε.2.trans hε1δ.le⟩
  have hsW : ∀ x, ∀ u ∈ Icc (-(ε1 * |f x|)) (ε1 * |f x|), u ∈ Icc (-(δ * |f x|)) (δ * |f x|) := by
    intro x u hu
    have hm : ε1 * |f x| ≤ δ * |f x| := mul_le_mul_of_nonneg_right hε1δ.le (abs_nonneg _)
    exact ⟨by linarith [hu.1], hu.2.trans hm⟩
  obtain ⟨x, u, hu, hq, hn⟩ := surface_throat_nec_violated μ A f J θ θ' σ2 T l hε1
    (fun ε hε => hJ ε (hsI ε hε)) (fun x u hu => hl x u (hsW x u hu))
    (fun x u hu => hθ x u (hsW x u hu)) (fun x u hu => hRay x u (hsW x u hu))
    (fun x u hu => hσ x u (hsW x u hu)) hθ0 (fun ε hε => hA ε (hsI ε hε))
    (hstrict ε1 ⟨hε1, hε1δ⟩)
  have hm : ε1 * |f x| ≤ η * |f x| := mul_le_mul_of_nonneg_right hε1η.le (abs_nonneg _)
  exact ⟨x, u, hu.trans hm, hq, hn⟩

/-- **Focusing (caustic) lemma.**  If `θ' ≤ -θ²/2` on `[0, L]` (e.g. NEC + Raychaudhuri)
and `θ(0) < 0`, then `L < -2/θ(0)`: a converging null congruence reaches a caustic within
affine distance `2/|θ(0)|`. -/
theorem focusing (θ θ' : ℝ → ℝ) {L : ℝ} (hL : 0 < L)
    (hθ : ∀ u ∈ Icc 0 L, HasDerivAt θ (θ' u) u)
    (hfoc : ∀ u ∈ Icc 0 L, θ' u ≤ -(θ u) ^ 2 / 2) (h0 : θ 0 < 0) :
    L < -2 / θ 0 := by
  have hmem0 : (0 : ℝ) ∈ Icc 0 L := ⟨le_rfl, hL.le⟩
  have hmemL : L ∈ Icc 0 L := ⟨hL.le, le_rfl⟩
  have hanti : AntitoneOn θ (Icc 0 L) :=
    antitoneOn_Icc_of_deriv hθ fun u hu => by
      have := hfoc u (Ioo_subset_Icc_self hu); nlinarith [sq_nonneg (θ u)]
  have hneg : ∀ u ∈ Icc 0 L, θ u < 0 := fun u hu =>
    lt_of_le_of_lt (hanti hmem0 hu hu.1) h0
  -- g u = 1/θ u - u/2 is non-decreasing
  have hg : ∀ u ∈ Icc 0 L,
      HasDerivAt (fun s => (θ s)⁻¹ - s / 2) (-(θ' u) / (θ u) ^ 2 - 1 / 2) u := by
    intro u hu
    have h1 := (hθ u hu).inv (hneg u hu).ne
    have h2 : HasDerivAt (fun s : ℝ => s / 2) (1 / 2) u := by
      simpa using (hasDerivAt_id u).div_const 2
    exact h1.sub h2
  have hmono : MonotoneOn (fun s => (θ s)⁻¹ - s / 2) (Icc 0 L) := by
    refine monotoneOn_Icc_of_deriv hg fun u hu => ?_
    have hu' := Ioo_subset_Icc_self hu
    have hsq : 0 < (θ u) ^ 2 := by nlinarith [hneg u hu']
    have hf := hfoc u hu'
    rw [sub_nonneg, le_div_iff₀ hsq]
    linarith
  have hgL := hmono hmem0 hmemL hL.le
  simp only at hgL
  have hθL := hneg L hmemL
  have hinvL : (θ L)⁻¹ < 0 := inv_lt_zero.2 hθL
  -- 1/θ(0) + L/2 ≤ 1/θ(L) < 0
  have key : (θ 0)⁻¹ + L / 2 < 0 := by linarith
  rw [div_eq_mul_inv]
  linarith

end Wormhole
