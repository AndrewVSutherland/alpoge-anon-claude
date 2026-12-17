import Mathlib

/-!
# Bridge: the published statement `AbcInequalityRationals.Statement` implies `ABC.abc` and Erdős Problem #373 (`Erdos373.erdos_373`)

Authors: Tyler Wildberger and Anugya Sood (Hebrew University of Jerusalem)
Acknowledgements: This research was supported by the Israel Science Foundation within the MAPATZ
program (Grant No. 399/23).

Portions of the conditional derivation `NaturalInequalityAt (1 / 2) K → Erdos373.S.Finite`
(`namespace Erdos373FromAbc`) are adapted with full attribution under the MIT License from
Mark Vladimir Prizmic, `markprizmic1-source/erdos373-abc-lean` at commit
`7645045cff72e79a51639cb6081b43ac8bf2e939` (`PALOMAR-2026-12-10-000029`):

  MIT License — Copyright (c) 2026 Mark Vladimir Prizmic
  Permission is hereby granted, free of charge, to any person obtaining a copy of this software
  and associated documentation files (the "Software"), to deal in the Software without
  restriction, including without limitation the rights to use, copy, modify, merge, publish,
  distribute, sublicense, and/or sell copies of the Software, and to permit persons to whom the
  Software is furnished to do so, subject to the following conditions: The above copyright notice
  and this permission notice shall be included in all copies or substantial portions of the
  Software. THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR IMPLIED,
  INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY, FITNESS FOR A PARTICULAR PURPOSE
  AND NONINFRINGEMENT. IN NO EVENT SHALL THE AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM,
  DAMAGES OR OTHER LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
  OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE SOFTWARE.

## Overview

1. **`FC.ABC` & `FC.Erdos373`:** Verbatim copies of `ABC.radical`, `ABC.quality`, `ABC.abc`,
   `ABC.abc.variants.lt_constant_mul`, `ABC.abc.variants.quality` (`FormalConjectures/Wikipedia/ABC.lean`)
   and `Erdos373.S`, `Erdos373.erdos_373`, `Erdos373.erdos_373.variants.of_abc`
   (`FormalConjectures/ErdosProblems/373.lean`) from `google-deepmind/formal-conjectures`.
2. **`AbcInequalityRationals`:** Verbatim copy of the standalone published statement
   `statements/AbcInequalityRationals.lean` (`sha256 3272d992967acfe7799c9d401e6b77ae1fe6ff5dc43827cfd61ddfb9d7e8f1af`,
   proved in `projects/11-abc-roth-subspace-class-groups/src/Statements/AbcInequalityRationalsProved.lean`
   of `AndrewVSutherland/alpoge-anon-claude`), without its `sorry` placeholder theorem.
3. **Unconditional Bridge Theorems (`0` `sorry`s, standard axioms `[propext, Classical.choice, Quot.sound]`):**
   * `Erdos373Bridge.fc_lt_constant_mul_of_abcInequalityRationals`:
     `AbcInequalityRationals.Statement → FC.ABC.lt_constant_mul_statement`
   * `Erdos373Bridge.fc_abc_of_abcInequalityRationals`:
     `AbcInequalityRationals.Statement → FC.ABC.abc_statement`
   * `Erdos373Bridge.fc_quality_of_abcInequalityRationals`:
     `AbcInequalityRationals.Statement → FC.ABC.quality_statement`
   * `Erdos373Bridge.fc_erdos373_of_abcInequalityRationals`:
     `AbcInequalityRationals.Statement → FC.Erdos373.erdos_373_statement` (`FC.Erdos373.S.Finite`)
-/


/-!
### Backport of `SchwartzMap.dense_hasCompactSupport`, `WienerIkehara`, and `WeakPNT` prime-gap corollary
Upstreamed to Mathlib (`v4.36.0`, Apache-2.0 License; Copyright (c) 2026 Terence Tao and
The PrimeNumberTheoremAnd contributors: Jose Francisco Antonio Balderas, Vincent Beffara,
Alex Kontorovich, Terence Tao, Ruben Van de Velde, Arend Mellendijk, Alastair Irving).
Included inline so this file compiles standalone against Lean `v4.34.1` (`d13f23b7`).
-/
noncomputable section MathlibBackportWeakPNT

section CompactSupportBackport
open scoped Topology ContDiff
open Filter Metric Real Finset Function

namespace SchwartzMap

variable {E} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F} [NormedAddCommGroup F] [NormedSpace ℝ F]

variable {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) (hφ1 : φ =ᶠ[𝓝 0] 1)
  (f : 𝓢(E, F))

include hφ hφc hφ1 in
/-- Multiplying a Schwartz function `f` by the rescaled cutoff `fun x ↦ φ (ε • x)` converges to
`f` in each Schwartz seminorm as `ε → 0`, when `φ` is smooth, compactly supported, and equal to
`1` near the origin. -/
lemma tendsto_seminorm_smulLeftCLM_comp_smul_sub (k n : ℕ) :
    Tendsto
      (fun ε : ℝ ↦ (smulLeftCLM F (fun x ↦ φ (ε • x)) f - f).seminorm ℝ k n) (𝓝 0) (𝓝 0) := by
  obtain ⟨r, hr, hφr⟩ := eventually_nhds_iff_ball.mp hφ1
  obtain ⟨A, hA0, hA⟩ := hφc.exists_bound_iteratedFDeriv hφ n
  have hψ : ∀ i ≤ n, ∀ y, ‖iteratedFDeriv ℝ i (fun z ↦ φ z - 1) y‖ ≤ A + 1 := by
    rintro (- | i) hi y
    · grind [norm_iteratedFDeriv_zero, norm_sub_le, norm_one, hA 0 hi y]
    · rw [fun_iteratedFDeriv_sub_apply (hφ.contDiffAt.of_le (mod_cast le_top)) contDiffAt_const,
        iteratedFDeriv_succ_const, Pi.zero_apply, sub_zero]
      linarith [hA _ hi y]
  refine squeeze_zero' (g := fun ε ↦
      ‖ε‖ * (∑ i ∈ range (n + 1), n.choose i * (A + 1) * f.seminorm ℝ (k + 1) (n - i)) / r)
    (.of_forall fun _ ↦ apply_nonneg _ _) ?_
    (by simpa only [zero_mul, zero_div] using (tendsto_norm_zero.mul_const _).div_const r)
  filter_upwards [closedBall_mem_nhds (0 : ℝ) one_pos] with ε hε
  have hg : ∀ i ≤ n, ∀ x, ‖iteratedFDeriv ℝ i (fun y ↦ φ (ε • y) - 1) x‖ ≤ A + 1 := by
    intro i hi x
    rw [iteratedFDeriv_comp_const_smul (f := fun z ↦ φ z - 1) _
      ((hφ.sub contDiff_const).of_le (mod_cast le_top)), norm_smul, norm_pow]
    exact (mul_le_of_le_one_left (norm_nonneg _)
      (pow_le_one₀ (norm_nonneg _) (mem_closedBall_zero_iff.mp hε))).trans (hψ i hi _)
  have hsmul : ⇑(smulLeftCLM F (fun x ↦ φ (ε • x)) f - f) = fun x ↦ (φ (ε • x) - 1) • f x := by
    ext x
    simp [show (fun x ↦ φ (ε • x)).HasTemperateGrowth by fun_prop, sub_smul]
  refine seminorm_le_bound ℝ k n _ (by positivity) fun x ↦ ?_
  rw [hsmul, le_div_iff₀ hr]
  rcases lt_or_ge ‖ε • x‖ r with hx | hx
  · have : (fun y ↦ (φ (ε • y) - 1) • f y) =ᶠ[𝓝 x] 0 := by
      filter_upwards [(isOpen_ball.preimage (continuous_const_smul ε)).mem_nhds
        (mem_ball_zero_iff.mpr hx)] with y hy
      simp [hφr (ε • y) hy]
    calc
      _ = (0 : ℝ) := by simp [(this.iteratedFDeriv ℝ n).eq_of_nhds]
      _ ≤ _ := by positivity
  · rw [norm_smul] at hx
    calc
      _ ≤ ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (fun y ↦ (φ (ε • y) - 1) • f y) x‖ * (‖ε‖ * ‖x‖) := by
          gcongr
      _ ≤ ‖ε‖ * ∑ i ∈ range (n + 1), n.choose i *
            ‖iteratedFDeriv ℝ i (fun y ↦ φ (ε • y) - 1) x‖ *
            (‖x‖ ^ (k + 1) * ‖iteratedFDeriv ℝ (n - i) f x‖) := by
          grw [norm_iteratedFDeriv_smul_le (by fun_prop) (f.smooth ⊤) x (mod_cast le_top)]
          simp only [mul_sum, sum_mul]
          exact (sum_congr rfl fun _ _ ↦ by ring).le
      _ ≤ _ := by
          gcongr with i hi
          · exact hg i (by grind) x
          · exact le_seminorm ℝ _ _ f x

include hφ hφc hφ1 in
/-- As `ε → 0`, multiplying `f` by the rescaled cutoff `fun x ↦ φ (ε • x)` converges to `f` in
the Schwartz topology, for any smooth, compactly supported `φ` equal to `1` near the origin. -/
theorem tendsto_smulLeftCLM_comp_smul :
    Tendsto (fun ε : ℝ ↦ smulLeftCLM F (fun x ↦ φ (ε • x)) f) (𝓝 0) (𝓝 f) := by
  rw [(schwartz_withSeminorms ℝ E F).tendsto_nhds]
  rintro ⟨k, n⟩ δ hδ
  simpa using (tendsto_seminorm_smulLeftCLM_comp_smul_sub hφ hφc hφ1 f k n).eventually
    (isOpen_Iio.mem_nhds hδ)

/-- Compactly supported Schwartz functions are dense in `𝓢(E, F)`. -/
theorem dense_hasCompactSupport [FiniteDimensional ℝ E] :
    Dense {f : 𝓢(E, F) | HasCompactSupport (f : E → F)} := by
  intro f
  set b : ContDiffBump (0 : E) := ⟨1, 2, one_pos, one_lt_two⟩ with hb
  refine mem_closure_of_tendsto ((tendsto_smulLeftCLM_comp_smul b.contDiff b.hasCompactSupport
    b.eventuallyEq_one f).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))) ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hcs : HasCompactSupport (fun x ↦ b (ε • x)) := b.hasCompactSupport.comp_smul hε
  rw [smulLeftCLM_apply <| hcs.hasTemperateGrowth <| b.contDiff.comp <| contDiff_const_smul _]
  exact hcs.smul_right

end SchwartzMap
end CompactSupportBackport

section WienerIkeharaBackport

open Complex hiding log
open Real MeasureTheory Filter Set FourierTransform LSeries Asymptotics SchwartzMap
  Function
open scoped Topology ContDiff ComplexConjugate LSeries.notation

namespace SchwartzMap

variable (ψ : 𝓢(ℝ, ℂ)) (u : ℝ)

/-- In the arguments of this file, it is convenient to isolate a bespoke seminorm for
Schwartz functions that controls the decay of their Fourier transform. -/
private def Q : ℝ := (𝓕 ψ).seminorm ℝ 0 0 + (𝓕 ψ).seminorm ℝ 2 0

private lemma Q_nonneg : 0 ≤ ψ.Q := add_nonneg (apply_nonneg _ _) (apply_nonneg _ _)

private lemma continuous_Q : Continuous Q :=
  (((schwartz_withSeminorms ℝ ℝ ℂ).continuous_seminorm (0, 0)).comp (by fun_prop)).add
    (((schwartz_withSeminorms ℝ ℝ ℂ).continuous_seminorm (2, 0)).comp (by fun_prop))

private lemma norm_fourier_le_Q_mul : ‖𝓕 ψ u‖ ≤ ψ.Q * (1 + u ^ 2)⁻¹ := by
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity : (0 : ℝ) < 1 + u ^ 2), Q]
  have h := norm_pow_mul_le_seminorm ℝ (𝓕 ψ) 2 u
  rw [Real.norm_eq_abs, sq_abs] at h
  linarith [norm_le_seminorm ℝ (𝓕 ψ) u]

end SchwartzMap

namespace WienerIkehara

variable (f : ℕ → ℝ) (A : ℝ) (σ : ℝ) (φ : 𝓢(ℝ, ℂ)) (x : ℝ)

private abbrev c₀ := π⁻¹ * 2⁻¹

private def S₁ : ℂ := ∑' n, term ↗f σ n * φ (c₀ * log (n / x))

private def S₂ : ℂ := A * ↑(x ^ (1 - σ)) * ∫ u in Ici (-log x), rexp (-u * (σ - 1)) * φ (c₀ * u)

/-- A key statistic in the Wiener--Ikehara analysis involving an exponent `σ`, a test
function `φ`, and a scale parameter `x`. -/
private def S : ℂ := S₁ f σ φ x - S₂ A σ φ x

private lemma S₂_one : S₂ A 1 φ x = A * ∫ u in Ici (-log x), φ (c₀ * u) := by
  simp [S₂]

/- The data and hypotheses for the Wiener-Ikehara theorem, supplied as individual hypotheses:
a nonnegative function `f` (`hpos`) obeying a Chebyshev-type bound with constant `C` (`bound`),
an asymptotic constant `A`, and a continuous extension `G` of `s ↦ LSeries f s - A / (s - 1)`
to `re s ≥ 1` (`hG`, `hG'`). -/
variable {f : ℕ → ℝ} {C A : ℝ} {G : ℂ → ℂ} (bound : ∀ n, ∑ i ∈ .range n, f i ≤ C * n)
  (hG : ContinuousOn G {s | 1 ≤ s.re})
  (hG' : EqOn G (fun s ↦ LSeries ↗f s - A / (s - 1)) {s | 1 < s.re}) (hpos : 0 ≤ f)

include bound hpos in
private lemma C_nonneg : 0 ≤ C := (hpos 0).trans (by simpa using bound 1)

section FourierIdentities

variable {x σ : ℝ} (ψ : 𝓢(ℝ, ℂ)) (hx : 0 < x) (hσ : 1 < σ)

include hpos bound hσ in
private lemma lSeriesSummable : LSeriesSummable ↗f (σ : ℂ) := by
  refine LSeriesSummable_of_sum_norm_bigO_and_nonneg (r := 1) ?_ hpos zero_le_one (by simpa)
  refine isBigO_of_le' (c := 2 * C) _ fun n ↦ ?_
  rw [norm_of_nonneg (Finset.sum_nonneg fun k _ ↦ hpos k), rpow_one, Real.norm_natCast]
  calc
    _ ≤ ∑ k ∈ .range (2 * n), f k :=
      Finset.sum_le_sum_of_subset_of_nonneg (by grind) fun k _ _ ↦ hpos k
    _ ≤ _ := (bound (2 * n)).trans_eq (by push_cast; ring)

include hx in
private lemma fourierChar_neg_mul_log_div {n : ℕ} (hn : n ≠ 0) (t : ℝ) :
    (𝐞 (-(c₀ * log (n / x) * t)) : ℂ) = x ^ (t * I) / n ^ (t * I) := by
  simp [fourierChar_apply, cpow_def_of_ne_zero, hx.ne', hn, ← Complex.exp_sub, log_div,
    ofReal_log, hx.le]
  congr
  field

include bound hpos hx hσ in
private lemma sum_term_mul_fourier_eq :
    S₁ f σ (𝓕 ψ) x = ∫ t : ℝ, LSeries ↗f (σ + t * I) * ψ t * x ^ (t * I) :=
  calc
    _ = ∑' n, ∫ t, term ↗f σ n * 𝐞 (-(c₀ * log (n / x) * t)) • ψ t := by
      simp [S₁, fourier_coe, fourier_eq, integral_const_mul]
    _ = ∫ t, ∑' n, _ := by
      refine integral_tsum_of_summable_integral_norm (fun n ↦ ?_) ?_
      · exact (ψ.integrable.norm.const_mul ‖term ↗f σ n‖).mono' (by fun_prop)
          (.of_forall fun t ↦ by simp)
      · simpa [integral_const_mul] using
          (lSeriesSummable bound hpos hσ).norm.mul_right (∫ t, ‖ψ t‖)
    _ = _ := by
      congr with t
      rw [LSeries, mul_assoc, ← tsum_mul_right]
      congr with n
      by_cases hn : n = 0
      · simp [*]
      rw [Circle.smul_def, fourierChar_neg_mul_log_div hx hn]
      simp [cpow_add, field, *]

private lemma backport_integral_cexp_neg_mul_Ioi_neg_log {x : ℝ} (hx : 0 < x) {s : ℂ} (hs : 0 < s.re) :
    ∫ u in Ioi (-log x), Complex.exp (-s * u) = (x : ℂ) ^ s / s := by
  rw [integral_exp_mul_complex_Ioi (by simpa using hs), neg_div_neg_eq,
    Complex.cpow_def_of_ne_zero (mod_cast hx.ne'), Complex.ofReal_neg, neg_mul_neg,
    Complex.ofReal_log hx.le, mul_comm s]

include hx hσ in
private lemma mul_integral_exp_mul_fourierChar_eq (t : ℝ) :
    ↑(x ^ (1 - σ)) * ∫ u in Ici (-log x), (rexp (-u * (σ - 1)) : ℂ) * 𝐞 (-(t * (c₀ * u))) =
      x ^ (t * I) / (σ + t * I - 1) := by
  have : ∫ u in Ici (-log x), (rexp (-u * (σ - 1)) : ℂ) * 𝐞 (-(t * (c₀ * u))) =
      ∫ u in Ioi (-log x), cexp (-(σ - 1 + t * I) * u) := by
    rw [integral_Ici_eq_integral_Ioi]
    congr with u
    push_cast [fourierChar_apply, ← Complex.exp_add]
    congr 1
    field
  rw [this, backport_integral_cexp_neg_mul_Ioi_neg_log hx (by simpa using hσ), ofReal_cpow hx.le,
    mul_div_assoc', ← cpow_add _ _ (mod_cast hx.ne')]
  push_cast
  ring_nf

include hx hσ in
private lemma integral_exp_mul_fourier_eq :
    S₂ A σ (𝓕 ψ) x = A * ∫ t, (1 / (σ + t * I - 1)) * ψ t * x ^ (t * I) := by
  have hint : IntegrableOn (fun u ↦ rexp (-u * (σ - 1))) (Ici (-log x)) := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    convert exp_neg_integrableOn_Ioi (-log x) (sub_pos.mpr hσ) using 1
    ext u; ring_nf
  rw [S₂, mul_assoc]; congr 1
  calc
  _ = ↑(x ^ (1 - σ)) * ∫ u in Ici (-log x),
      ∫ t, (rexp (-u * (σ - 1)) : ℂ) • 𝐞 (-(t * (c₀ * u))) • ψ t := by
    simp_rw [fourier_coe, fourier_real_eq, ← smul_eq_mul, ← integral_smul]
  _ = ↑(x ^ (1 - σ)) * ∫ t, ∫ u in Ici (-log x), _ :=
    congr(_ * $(integral_integral_swap ((Integrable.mul_prod hint ψ.integrable.norm).mono'
      (by fun_prop) (.of_forall fun ⟨u, t⟩ ↦ by simp [Complex.norm_exp]))))
  _ = _ := by
    rw [← integral_const_mul]
    congr with t
    simp_rw [Circle.smul_def, smul_smul, smul_eq_mul, integral_mul_const]
    rw [← mul_assoc, mul_integral_exp_mul_fourierChar_eq hx hσ]
    ring

include hx in
private lemma continuous_cpow_mul_I : Continuous fun t : ℝ ↦ (x : ℂ) ^ (t * I) :=
  continuous_const.cpow (by fun_prop) (by simp [hx])

include bound hpos hG hG' hx in
/-- The main result of this section: an initial Fourier identity expressing a sum of
`f` as an error term of Fourier integral type. -/
private lemma sum_term_mul_sub_mul_integral_eq {ψ : 𝓢(ℝ, ℂ)} (hψ : HasCompactSupport ψ)
    {σ : ℝ} (hσ : 1 < σ) : S f A σ (𝓕 ψ) x = ∫ t : ℝ, G (σ + t * I) * ψ t * x ^ (t * I) := by
  have hσt (t : ℝ) : 1 < (σ + t * I).re := by simpa using hσ
  have (t : ℝ) : (σ : ℂ) + t * I - 1 ≠ 0 := ne_zero_of_re_pos (by simpa using hσ)
  have hcpow := continuous_cpow_mul_I hx
  have hGc : Continuous fun t : ℝ ↦ G (σ + t * I) :=
    hG.comp_continuous (by fun_prop) fun t ↦ (hσt t).le
  have hint₁ : Integrable fun t : ℝ ↦ G (σ + t * I) * ψ t * x ^ (t * I) :=
    ((hGc.mul ψ.continuous).mul hcpow).integrable_of_hasCompactSupport hψ.mul_left.mul_right
  have hint₂ : Integrable fun t : ℝ ↦ A * (1 / (σ + t * I - 1) * ψ t * x ^ (t * I)) :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop) hψ.mul_left.mul_right.mul_left
  rw [S, sum_term_mul_fourier_eq bound hpos ψ hx hσ, integral_exp_mul_fourier_eq ψ hx hσ,
    sub_eq_iff_eq_add, ← integral_const_mul, ← integral_add hint₁ hint₂]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  simp only [hG' (hσt t)]
  ring

end FourierIdentities

section Weight

variable {a c t x : ℝ} {n : ℕ}

/-- A weight function appearing in the analysis. -/
private def w (t : ℝ) : ℝ := (t * (1 + (c₀ * log t) ^ 2))⁻¹

private lemma w_nonneg (ht : 0 ≤ t) : 0 ≤ w t := by rw [w]; positivity

private lemma hasDerivAt_w (ht : t ≠ 0) : HasDerivAt w
    (- (c₀ ^ 2 * (log t + 1) ^ 2 + (1 - c₀) * (1 + c₀)) * w t ^ 2) t := by
  have : HasDerivAt (fun t ↦ t * (1 + (c₀ * log t) ^ 2))
      (1 + 2 * c₀ ^ 2 * log t + (c₀ * log t) ^ 2) t := by
    convert (hasDerivAt_id' t).mul ?_ (d' := 2 * c₀ ^ 2 * t⁻¹ * log t) using 1
    · grind
    convert (((hasDerivAt_log ht).const_mul _).pow (f' := c₀ * t⁻¹) 2).const_add _ using 1
    ring
  unfold w
  convert this.inv (by positivity) using 1
  grind

private lemma antitoneOn_w : AntitoneOn w (Ioi 0) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioi _)
    (fun _ _ ↦ (hasDerivAt_w (by grind)).continuousAt.continuousWithinAt)
    (fun _ _ ↦ (hasDerivAt_w (fun _ ↦ by simp_all)).hasDerivWithinAt)
    fun x _ ↦ ?_
  have : 0 < c₀ ^ 2 * (log x + 1) ^ 2 + (1 - c₀) * (1 + c₀) := by
    have : π⁻¹ ≤ 2⁻¹ := by simp [field, two_le_pi]
    positivity [(by nlinarith : 0 < 1 - π⁻¹ * 2⁻¹)]
  simp only [neg_mul, Left.neg_nonpos_iff]
  positivity

private lemma integrableOn_mul_w_div (hc : 0 < c) :
    IntegrableOn (fun t ↦ a * w (t / c)) (Ici 0) := by
  have (t) (ht : 0 < t) : t⁻¹ • (a * c * (1 + (c₀ * (log t - log c)) ^ 2)⁻¹) = a * w (t / c)
      := by
    have : 0 < 1 + (c₀ * (log t - log c)) ^ 2 := by positivity
    simp [w, log_div ht.ne' hc.ne', field]
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  exact ((integrableOn_comp_log_Ioi_zero _).2
    (((integrable_inv_one_add_mul_sq (by positivity)).comp_sub_right _).const_mul _)).congr_fun
    this measurableSet_Ioi

private lemma antitoneOn_inv_mul_w_div (hx : 0 < x) :
    AntitoneOn (fun t ↦ x⁻¹ * w (t / x)) (Ioc 0 n) := by
  intro u ⟨_, _⟩ v ⟨_, _⟩ huv
  apply mul_le_mul le_rfl ?_ (w_nonneg (by positivity)) (by positivity)
  exact antitoneOn_w (by rw [mem_Ioi]; positivity) (by rw [mem_Ioi]; positivity) (by grw [huv])

private lemma integrableOn_inv_mul_w_div (hx : 0 < x) :
    IntegrableOn (fun t ↦ x⁻¹ * w (t / x)) (Icc 0 n) :=
  .mono_set (integrableOn_mul_w_div (by positivity)) Icc_subset_Ici_self

private lemma inv_mul_w_div (hx : x ≠ 0) (t : ℝ) :
    x⁻¹ * w (t / x) = (t * (1 + (c₀ * log (t / x)) ^ 2))⁻¹ := by
  rw [w, ← mul_inv, ← mul_assoc, mul_div_cancel₀ t hx]

private lemma inv_mul_w_div_le_one (hx : x ≠ 0) (ht : 1 ≤ t) : x⁻¹ * w (t / x) ≤ 1 := by
  rw [inv_mul_w_div hx]
  exact inv_le_one_of_one_le₀ <| one_le_mul_of_one_le_of_one_le ht <|
    le_add_of_nonneg_right (sq_nonneg _)

private lemma antitone_ite_w (hx : 0 < x) :
    Antitone fun i : ℕ ↦ if i = 0 then (1 : ℝ) else x⁻¹ * w (i / x) := by
  intro i j hij
  rcases eq_or_ne j 0 with rfl | hj
  · simp [Nat.le_zero.mp hij]
  simp only [hj, ↓reduceIte]
  split_ifs with hi
  · exact inv_mul_w_div_le_one hx.ne' (mod_cast Nat.one_le_iff_ne_zero.mpr hj)
  · gcongr
    exact antitoneOn_w (by rw [mem_Ioi]; positivity) (by rw [mem_Ioi]; positivity) (by gcongr)

end Weight

section LimitingFourierIdentity

private lemma tendsto_integral_mul_cpow_mul_I {ψ : ℝ → ℂ} :
    Tendsto (fun x : ℝ ↦ ∫ t, ψ t * x ^ (t * I)) atTop (𝓝 0) := by
  have : ∀ᶠ x : ℝ in atTop, ∫ t, ψ t * x ^ (t * I) = ∫ t, ψ t * exp (log x * t * I) := by
    filter_upwards [eventually_ne_atTop 0, eventually_ge_atTop 0] with x hx hx'
    refine integral_congr_ae (Eventually.of_forall fun _ ↦ ?_)
    simp [cpow_def_of_ne_zero (ofReal_ne_zero.mpr hx), ofReal_log hx', mul_assoc]
  simp_rw [tendsto_congr' this]
  convert_to Tendsto (fun x ↦ 𝓕 ψ (-c₀ * log x)) atTop (𝓝 0)
  · ext; congr with _
    simp only [← ofReal_mul, mul_comm (ψ _), fourierChar, Circle.exp,
      innerₗ_apply_apply, RCLike.inner_apply, conj_trivial, AddChar.coe_mk, mul_neg]
    congr; field
  exact (zero_at_infty_fourier ψ).comp <| Tendsto.mono_right
    (tendsto_log_atTop.const_mul_atTop_of_neg (by simp [pi_pos])) atBot_le_cocompact

private abbrev C₀ := 1 + ∫ t in Ioi 0, w t

private lemma C₀_nonneg : 0 ≤ C₀ :=
  add_nonneg zero_le_one (setIntegral_nonneg measurableSet_Ioi (by grind [w_nonneg]))

variable {x : ℝ} (Ψ : 𝓢(ℝ, ℂ)) (hΨ : HasCompactSupport Ψ) (hx : 1 ≤ x) (n : ℕ)

include hx in
private lemma sum_range_ite_w_le :
    ∑ i ∈ .range n, (if i = 0 then 1 else x⁻¹ * w (i / x)) ≤ 1 + ∫ t in Ioi 0, w t := by
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  rcases n with _ | m
  · simpa using C₀_nonneg
  simp only [Finset.sum_range_succ', Nat.add_one_ne_zero, ↓reduceIte]
  rw [add_comm _ (1 : ℝ)]
  gcongr
  calc
    _ ≤ ∫ t in 0..m, x⁻¹ * w (t / x) := by
      simpa using @AntitoneOn.sum_le_integral_of_integrableOn 0 m (fun t ↦ x⁻¹ * w (t / x))
        (by simpa using antitoneOn_inv_mul_w_div hx₀)
        (by simpa using integrableOn_inv_mul_w_div hx₀)
    _ = ∫ t in 0..m / x, w t := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_div w hx₀.ne',
        zero_div, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hx₀.ne', one_mul]
    _ ≤ ∫ t in Ioi 0, w t := by
      rw [intervalIntegral.integral_of_le (by positivity)]
      exact setIntegral_mono_set
        (by simpa using (integrableOn_mul_w_div (a := 1) zero_lt_one).mono_set Ioi_subset_Ici_self)
        (eventually_of_mem (self_mem_ae_restrict measurableSet_Ioi) fun t ht ↦ w_nonneg ht.le)
        Ioc_subset_Ioi_self.eventuallySubset

private lemma backport_sum_mul_le_sum_mul_of_sum_range_le
    {f' c' g' : ℕ → ℝ} {n' : ℕ}
    (hfc : ∀ k ≤ n', ∑ i ∈ Finset.range k, f' i ≤ ∑ i ∈ Finset.range k, c' i)
    (hg₀ : 0 ≤ g') (hg : AntitoneOn g' (Set.Iio n')) :
    ∑ i ∈ Finset.range n', f' i * g' i ≤ ∑ i ∈ Finset.range n', c' i * g' i := by
  rw [← sub_nonneg, ← Finset.sum_sub_distrib]
  have hD (k) (hk : k ≤ n') : 0 ≤ ∑ i ∈ Finset.range k, (c' i - f' i) := by
    simpa [sub_nonneg] using hfc k hk
  simp_rw [← sub_mul, ← smul_eq_mul, Finset.sum_range_by_parts' (fun i ↦ c' i - f' i) g' n', smul_eq_mul]
  rw [sub_nonneg]
  refine (Finset.sum_nonpos fun i hi ↦ ?_).trans (mul_nonneg (hD n' le_rfl) (hg₀ (n' - 1)))
  have hi' : i < n' - 1 := Finset.mem_range.1 hi
  exact mul_nonpos_of_nonneg_of_nonpos (hD (i + 1) (by omega))
    (sub_nonpos.2 (hg (Set.mem_Iio.2 (by omega)) (Set.mem_Iio.2 (by omega)) (Nat.le_succ i)))

include bound hpos hx in
private lemma bound_sum_log_range :
    ∑ i ∈ .range n, ‖f i‖ / i * (1 + (c₀ * log (i / x)) ^ 2)⁻¹ ≤ C * C₀ := by
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  have := C_nonneg bound hpos
  calc
    _ ≤ ∑ i ∈ .range n, ‖f i‖ * (if i = 0 then 1 else x⁻¹ * w (i / x)) := by
      gcongr 1 with i
      by_cases i = 0 <;> simp [*, w, field]
    _ ≤ ∑ i ∈ .range n, C * (if i = 0 then 1 else x⁻¹ * w (i / x)) :=
      backport_sum_mul_le_sum_mul_of_sum_range_le
        (fun k _ ↦ by simpa [mul_comm, Real.norm_of_nonneg (hpos _)] using bound k)
        (fun i ↦ by
          simp only [Pi.zero_apply]
          split_ifs
          exacts [zero_le_one, mul_nonneg (by positivity) (w_nonneg (by positivity))])
        ((antitone_ite_w hx₀).antitoneOn _)
    _ ≤ C * C₀ := by
      rw [← Finset.mul_sum]
      gcongr
      exact sum_range_ite_w_le hx n

include bound hpos hx in
private lemma summable_sum_log_range :
    Summable fun n ↦ ‖f n‖ / n * (1 + (c₀ * log (n / x)) ^ 2)⁻¹ := summable_of_sum_range_le
  (fun _ ↦ by positivity) (fun n ↦ by simpa using bound_sum_log_range bound hpos hx n)

private lemma norm_term_mul_le (x : ℝ) (f : ℕ → ℂ) (n : ℕ) :
    ‖(term f 1 n) * 𝓕 Ψ (c₀ * log (n / x))‖ ≤
    Ψ.Q * (‖f n‖ / n * (1 + (c₀ * log (n / x)) ^ 2)⁻¹) := by
  convert mul_le_mul_of_nonneg_left (Ψ.norm_fourier_le_Q_mul (1 / (2 * π) * log (n / x)))
    (norm_nonneg (f n / n)) using 1
  · simp [term_of_ne_zero']
  · simp; grind

include bound hpos hx in
private theorem tendsto_S₁ : Tendsto (S₁ f · (𝓕 Ψ) x) (𝓝[>] 1) (𝓝 (S₁ f 1 (𝓕 Ψ) x)) := by
  simp only [S₁]
  refine tendsto_tsum_of_dominated_convergence
    ((summable_sum_log_range bound hpos hx).mul_left Ψ.Q) (fun n ↦ ?_) ?_
  · refine (Continuous.tendsto ?_ 1).mono_left nhdsWithin_le_nhds
    rcases eq_or_ne n 0 with rfl | hn
    · simpa [term] using continuous_const
    · simp only [term, hn, ↓reduceIte]
      have hne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
      have hrewrite : (fun x_1 : ℝ ↦ (f n : ℂ) / (n : ℂ) ^ (x_1 : ℂ) * (𝓕 Ψ) (c₀ * log (n / x))) =
          (fun x_1 : ℝ ↦ (f n : ℂ) / Complex.exp (Complex.log (n : ℂ) * (x_1 : ℂ)) *
            (𝓕 Ψ) (c₀ * log (n / x))) := by
        ext x_1
        rw [Complex.cpow_def_of_ne_zero hne]
      rw [hrewrite]
      exact (continuous_const.div
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
        (fun _ ↦ Complex.exp_ne_zero _)).mul continuous_const
  · refine eventually_nhdsWithin_of_forall fun σ (hσ : 1 < σ) n ↦ ?_
    refine le_trans ?_ ((norm_term_mul_le Ψ x ↗f n).trans_eq (by simp))
    simp only [norm_mul]
    gcongr
    exact norm_term_le_of_re_le_re _ (by simpa using hσ.le) n

include hx in
private theorem tendsto_S₂ : Tendsto (S₂ A · (𝓕 Ψ) x) (𝓝[>] 1) (𝓝 (S₂ A 1 (𝓕 Ψ) x)) := by
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  apply Tendsto.mul
  · exact (Continuous.tendsto (by fun_prop (disch := simp [hx₀.ne'])) 1).mono_left
      nhdsWithin_le_nhds
  refine tendsto_integral_filter_of_dominated_convergence (fun t ↦ x * ‖𝓕 Ψ (c₀ * t)‖)
    (.of_forall fun _ ↦ Continuous.aestronglyMeasurable (by fun_prop)) ?_
    (((𝓕 Ψ).integrable.comp_mul_left' (by positivity)).norm.const_mul x).restrict
    (.of_forall fun t ↦ (Continuous.tendsto (by fun_prop) 1).mono_left nhdsWithin_le_nhds)
  filter_upwards [Ioo_mem_nhdsGT one_lt_two] with σ ⟨hσ₁, hσ₂⟩
  filter_upwards [ae_restrict_mem measurableSet_Ici] with t (ht : -log x ≤ t)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (exp_nonneg _)]
  gcongr
  calc
    rexp (-t * (σ - 1)) ≤ rexp (log x) := exp_le_exp.mpr (by nlinarith [log_nonneg hx])
    _ = x := exp_log hx₀

include hG hΨ hx in
private theorem tendsto_integral_G_mul :
    Tendsto (fun σ : ℝ ↦ ∫ t : ℝ, G (σ + t * I) * Ψ t * x ^ (t * I)) (𝓝[>] 1)
      (𝓝 (∫ t : ℝ, G (1 + t * I) * Ψ t * x ^ (t * I))) := by
  have hcpow := continuous_cpow_mul_I (zero_lt_one.trans_le hx)
  have hGc : Continuous fun p : ℝ × ℝ ↦ G (max p.1 1 + p.2 * I) :=
    hG.comp_continuous (by fun_prop) fun p ↦ by simp
  have hF : Continuous (uncurry fun σ t : ℝ ↦ G (max σ 1 + t * I) * Ψ t * x ^ (t * I)) :=
    (hGc.mul (Ψ.continuous.comp continuous_snd)).mul (hcpow.comp continuous_snd)
  have hI (σ : ℝ) : ∫ (t : ℝ) in tsupport Ψ, G (max σ 1 + t * I) * Ψ t * x ^ (t * I) =
      ∫ t : ℝ, G (max σ 1 + t * I) * Ψ t * x ^ (t * I) :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ by
      simp [image_eq_zero_of_notMem_tsupport ht]
  have := (continuous_parametric_integral_of_continuous (μ := volume) hF hΨ).tendsto 1
  simp only [hI] at this
  simp only [max_self, ofReal_one] at this
  refine (this.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with σ (hσ : 1 < σ)
  simp only [max_eq_left hσ.le]

include bound hG hG' hpos hΨ in
private lemma tendsto_S_one_fourier_of_hasCompactSupport :
    Tendsto (S f A 1 (𝓕 Ψ)) atTop (𝓝 0) := by
  apply (tendsto_integral_mul_cpow_mul_I (ψ := fun t ↦ G (1 + t * I) * (Ψ t))).congr'
  filter_upwards [eventually_ge_atTop 1] with x hx
  rw [S]
  apply (tendsto_nhds_unique_of_eventuallyEq ((tendsto_S₁ bound hpos Ψ hx).sub (tendsto_S₂ Ψ hx))
    (tendsto_integral_G_mul hG Ψ hΨ hx) _).symm
  exact (eventuallyEq_nhdsWithin_iff.mpr (.of_forall fun σ hσ ↦
    sum_term_mul_sub_mul_integral_eq bound hG hG' hpos (by linarith) hΨ hσ))

end LimitingFourierIdentity

section LimitingFourierIdentitySchwartz

variable (Ψ φ φ' : 𝓢(ℝ, ℂ)) {x : ℝ} (hx : 1 ≤ x)

private lemma norm_setIntegral_fourier_le (x : ℝ) :
    ‖∫ u in Ici (-log x), 𝓕 Ψ (c₀ * u)‖ ≤ Ψ.Q * ∫ u, (1 + (c₀ * u) ^ 2)⁻¹ := by
  have hint : Integrable fun u : ℝ ↦ Ψ.Q * (1 + (c₀ * u) ^ 2)⁻¹ :=
    (integrable_inv_one_add_sq.comp_mul_left' (by positivity)).const_mul _
  rw [← integral_const_mul]
  exact (norm_integral_le_of_norm_le hint.integrableOn
    (.of_forall fun u ↦ Ψ.norm_fourier_le_Q_mul _)).trans
    (setIntegral_le_integral hint (.of_forall fun _ ↦ mul_nonneg Ψ.Q_nonneg (by positivity)))

include bound hpos hx in
private lemma summable_term_mul : Summable fun n ↦ ‖(term ↗f 1 n) * 𝓕 Ψ (c₀ * log (n / x))‖ :=
  .of_nonneg_of_le (fun _ ↦ norm_nonneg _) (norm_term_mul_le Ψ x ↗f)
    (by simpa using (summable_sum_log_range bound hpos hx).const_smul Ψ.Q)

include bound hpos hx in
/-- The map `φ ↦ S f A 1 (𝓕 φ) x` is linear in the test function. -/
private lemma S_one_sub : S f A 1 (𝓕 (φ - φ')) x = S f A 1 (𝓕 φ) x - S f A 1 (𝓕 φ') x := by
  have hs (ψ : 𝓢(ℝ, ℂ)) := (summable_term_mul bound hpos ψ hx).of_norm
  have hi (ψ : 𝓢(ℝ, ℂ)) : IntegrableOn (fun u ↦ 𝓕 ψ (c₀ * u)) (Ici (-log x)) :=
    ((𝓕 ψ).integrable.comp_mul_left' (by positivity)).integrableOn
  have hsub : 𝓕 (φ - φ') = 𝓕 φ - 𝓕 φ' :=
    ContinuousLinearMap.map_sub (SchwartzMap.fourierTransformCLM ℂ) φ φ'
  simp only [S, S₁, S₂_one, hsub, sub_apply, mul_sub, ofReal_one]
  rw [Summable.tsum_sub (hs φ) (hs φ'), integral_sub (hi φ) (hi φ')]
  ring

include bound hpos in
/-- `φ ↦ S f A 1 (𝓕 φ) x` is bounded by a multiple of the seminorm `φ.Q`, uniformly in `x ≥ 1`. -/
private lemma exists_norm_S_one_le :
    ∃ K, ∀ (φ : 𝓢(ℝ, ℂ)) {x : ℝ}, 1 ≤ x → ‖S f A 1 (𝓕 φ) x‖ ≤ φ.Q * K := by
  refine ⟨C * C₀ + |A| * ∫ u, (1 + (c₀ * u) ^ 2)⁻¹, fun φ x hx ↦ ?_⟩
  have h₁ : ‖S₁ f 1 (𝓕 φ) x‖ ≤ φ.Q * (C * C₀) := by
    rw [S₁, ofReal_one]
    refine (norm_tsum_le_tsum_norm (summable_term_mul bound hpos φ hx)).trans ?_
    calc
      _ ≤ ∑' n, φ.Q * (‖f n‖ / n * (1 + (c₀ * log (n / x)) ^ 2)⁻¹) :=
        (summable_term_mul bound hpos φ hx).tsum_mono
          ((summable_sum_log_range bound hpos hx).mul_left _)
          fun n ↦ (norm_term_mul_le φ x ↗f n).trans_eq (by simp)
      _ ≤ _ := by
        rw [tsum_mul_left]
        exact mul_le_mul_of_nonneg_left (tsum_le_of_sum_range_le (fun _ ↦ by positivity)
          (bound_sum_log_range bound hpos hx)) φ.Q_nonneg
  have h₂ : ‖S₂ A 1 (𝓕 φ) x‖ ≤ φ.Q * (|A| * ∫ u, (1 + (c₀ * u) ^ 2)⁻¹) := by
    simp only [S₂_one, norm_mul, norm_real, norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (norm_setIntegral_fourier_le φ x) (abs_nonneg A)).trans_eq
      (by ring)
  rw [S]
  exact (norm_sub_le _ _).trans ((add_le_add h₁ h₂).trans_eq (mul_add ..).symm)

include bound hG hG' hpos in
private lemma tendsto_S_one_fourier : Tendsto (S f A 1 (𝓕 Ψ)) atTop (𝓝 0) := by
  obtain ⟨K, hK⟩ := exists_norm_S_one_le (A := A) bound hpos
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  obtain ⟨φ, hφQ : _ < ε / 2, hφcs⟩ := SchwartzMap.dense_hasCompactSupport.inter_open_nonempty
    {φ | (Ψ - φ).Q * K < ε / 2}
    (isOpen_lt ((SchwartzMap.continuous_Q.comp (by fun_prop)).mul continuous_const)
      continuous_const)
    ⟨Ψ, by simpa [Q] using half_pos hε⟩
  filter_upwards [eventually_ge_atTop 1, Metric.tendsto_nhds.mp
    (tendsto_S_one_fourier_of_hasCompactSupport bound hG hG' hpos φ hφcs) (ε / 2)
    (half_pos hε)] with x hx hφ
  rw [dist_zero_right] at hφ ⊢
  calc
    _ = ‖S f A 1 (𝓕 (Ψ - φ)) x + S f A 1 (𝓕 φ) x‖ := by
      rw [S_one_sub bound hpos Ψ φ hx, sub_add_cancel]
    _ < _ := by grw [norm_add_le, hφ, hK (Ψ - φ) hx, hφQ]; grind

end LimitingFourierIdentitySchwartz

section Smooth

variable {ψ : ℝ → ℂ} (hsmooth : ContDiff ℝ ∞ ψ) (hsupp : HasCompactSupport ψ)
    (hplus : tsupport ψ ⊆ Ioi 0)

include hplus in
private lemma eventually_eq_zero_of_tsupport_subset : ∀ᶠ x in 𝓝 0, ψ x = 0 :=
  notMem_tsupport_iff_eventuallyEq.mp (fun h ↦ lt_irrefl 0 <| mem_Ioi.mp (hplus h))

include hsupp hplus in
private theorem hasCompactSupport_comp_exp : HasCompactSupport (ψ ∘ rexp) := by
  simp only [hasCompactSupport_iff_eventuallyEq, coclosedCompact_eq_cocompact,
    cocompact_eq_atBot_atTop] at hsupp ⊢
  exact ⟨tendsto_exp_atBot <| eventually_eq_zero_of_tsupport_subset hplus,
    tendsto_exp_atTop hsupp.2⟩

/-- If `ψ` vanishes near `0`, then eventually `∫ y in Ioi x⁻¹, ψ y = ∫ y in Ioi 0, ψ y`. -/
private lemma eventually_setIntegral_Ioi_inv_eq (hψ : ∀ᶠ x in 𝓝 0, ψ x = 0) :
    ∀ᶠ x : ℝ in atTop, ∫ y in Ioi x⁻¹, ψ y = ∫ y in Ioi 0, ψ y := by
  obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.mp hψ
  filter_upwards [eventually_gt_atTop ε⁻¹] with x hx
  refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    (Ioi_subset_Ioi (inv_pos.mpr ((inv_pos.mpr hε).trans hx)).le) fun y ⟨hy, hy'⟩ ↦ h ?_).symm
  rw [Real.dist_eq, sub_zero, abs_of_pos (Set.mem_Ioi.mp hy)]
  exact (not_lt.mp hy').trans_lt (inv_lt_of_inv_lt₀ hε hx)

include hsmooth hsupp hplus in
/-- `y ↦ y * ψ y`, written in the variable `c₀ * log y`, is a Fourier transform. -/
private lemma exists_fourier_eq : ∃ g : 𝓢(ℝ, ℂ), ∀ y > 0, 𝓕 g (c₀ * log y) = y * ψ y := by
  let h x := rexp (2 * π * x) * ψ (exp (2 * π * x))
  have h1 : ContDiff ℝ ∞ h := by
    have : ContDiff ℝ ∞ fun x ↦ rexp (2 * π * x) := (contDiff_const.mul contDiff_id).exp
    exact (ofRealCLM.contDiff.comp this).mul (hsmooth.comp this)
  have h2 : HasCompactSupport h := by
    simpa using! (hasCompactSupport_comp_exp hsupp hplus).comp_smul two_pi_pos.ne' |>.mul_left
  refine ⟨𝓕⁻ (h2.toSchwartzMap h1), fun y hy ↦ ?_⟩
  simp only [fourier_fourierInv_eq, HasCompactSupport.toSchwartzMap_toFun, h]
  field_simp
  rw [exp_log hy]

include bound hG hG' hpos hsmooth hsupp hplus in
/-- A smoothed *Wiener-Ikehara Tauberian Theorem*: If `f` is a nonnegative arithmetic
function with `∑ i < n, f i ≤ C * n` whose L-series has a simple pole at `s = 1` with residue `A`
and otherwise extends continuously to the closed half-plane `re s ≥ 1`, then `f` behaves like `A`
asymptotically with respect to smooth weights with compact support in `(0, ∞)`. -/
lemma tendsto_sum_div_smooth : Tendsto (fun x ↦ (∑' n, f n * ψ (n / x)) / x)
    atTop (𝓝 (A * ∫ y in Ioi 0, ψ y)) := by
  obtain ⟨g, hg⟩ := exists_fourier_eq hsmooth hsupp hplus
  have h3 : ∀ᶠ x in atTop,
      S f A 1 (𝓕 g) x = ∑' n, f n * ψ (n / x) / x - A * ∫ y in Ioi 0, ψ y := by
    filter_upwards [eventually_gt_atTop 0, eventually_setIntegral_Ioi_inv_eq
      (eventually_eq_zero_of_tsupport_subset hplus)] with x hx hint
    simp only [S, S₁, S₂_one, ← hint, ofReal_one]
    congr 1
    · refine tsum_congr fun n ↦ ?_
      rcases eq_or_ne n 0 with rfl | hn
      · simp [(eventually_eq_zero_of_tsupport_subset hplus).self_of_nhds]
      rw [hg _ (by positivity)]
      simp [term, hn, field]
    · rw [integral_Ici_eq_integral_Ioi, show x⁻¹ = rexp (-log x) by rw [Real.exp_neg, exp_log hx],
        ← integral_comp_exp_Ioi]
      exact congr(_ * $(setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by
        rw [real_smul, ← hg _ (exp_pos u), Real.log_exp]))
  simpa [tendsto_sub_nhds_zero_iff, tsum_div_const] using
    (tendsto_S_one_fourier bound hG hG' hpos g).congr' h3

include bound hG hG' hpos in
/-- A version of smoothed Wiener-Ikehara for real-valued cutoffs. -/
lemma tendsto_sum_div_smooth_real {Ψ : ℝ → ℝ} (hsmooth : ContDiff ℝ ∞ Ψ)
    (hsupp : HasCompactSupport Ψ) (hplus : tsupport Ψ ⊆ Ioi 0) :
    Tendsto (fun x ↦ (∑' n, f n * Ψ (n / x)) / x) atTop (𝓝 (A * ∫ y in Ioi 0, Ψ y)) := by
  have := (continuous_re.tendsto _).comp (tendsto_sum_div_smooth bound hG hG' hpos
      (ofRealCLM.contDiff.comp hsmooth) (hsupp.comp_left rfl)
      (by rwa [tsupport, support_comp_eq]; simp))
  simp at this; norm_cast at this

end Smooth

/-- A smooth Urysohn lemma for cutoffs supported away from the
origin, additionally controlling the integral of the cutoff from above and below by the lengths of
`Ioo a d` and `Icc b c` respectively. -/
private lemma exists_cutoff {a b c d : ℝ} (ha : 0 < a) (hab : a < b) (hbc : b ≤ c) (hcd : c < d) :
    ∃ ψ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ Ioi 0 ∧
      indicator (Icc b c) 1 ≤ ψ ∧ ψ ≤ indicator (Ioo a d) 1 ∧
      c - b ≤ ∫ y in Ioi 0, ψ y ∧ ∫ y in Ioi 0, ψ y ≤ d - a := by
  obtain ⟨ψ, h1, h2, h3, h4⟩ := exists_contDiff_support_eq_eq_one_iff
    isOpen_Ioo isClosed_Icc (Icc_subset_Ioo hab hcd)
  have h5 := HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    (h3 ▸ Ioo_subset_Icc_self)
  have h6 := indicator_le' (fun x hx ↦ ((h4 x).mp hx).ge) fun x _ ↦ (h2 (mem_range_self x)).1
  have h7 : ψ ≤ indicator (Ioo a d) 1 := fun x ↦ le_indicator_apply
    (fun _ ↦ (h2 (mem_range_self x)).2) (fun hx ↦ by
      have hns : x ∉ Function.support ψ := by rwa [h3]
      exact le_of_eq (Function.notMem_support.mp hns))
  have h8 : tsupport ψ ⊆ Ioi 0 := by grind [tsupport, closure_Ioo]
  have h9 : Integrable ψ := h1.continuous.integrable_of_hasCompactSupport h5
  have h10 : ∫ y in Ioi 0, ψ y = _ := setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦
      notMem_support.1 fun h ↦ hx (h8 (subset_tsupport _ h))
  have h11 {s} (hs : MeasurableSet s) (hs' : volume s ≠ ⊤) : Integrable (indicator s (1 : ℝ → ℝ))
    := (integrable_indicator_iff hs).2 (integrableOn_const hs' (by simp))
  refine ⟨ψ, h1, h5, h8, h6, h7, ?_, ?_⟩
  · rw [h10, ← volume_real_Icc_of_le hbc, ← integral_indicator_one measurableSet_Icc]
    exact integral_mono (h11 measurableSet_Icc (by simp)) h9 h6
  · rw [h10, ← volume_real_Ioo_of_le (by order), ← integral_indicator_one measurableSet_Ioo]
    exact integral_mono h9 (h11 measurableSet_Ioo (by simp)) h7

include hpos bound hG hG' in
private lemma A_nonneg : 0 ≤ A := by
  obtain ⟨ψ, h1, h2, h3, h4, -, h6, -⟩ :=
    exists_cutoff one_pos one_lt_two (by norm_num : (2 : ℝ) ≤ 3) (by norm_num : (3 : ℝ) < 4)
  have hψ (y : ℝ) : 0 ≤ ψ y := (indicator_nonneg (fun _ _ ↦ zero_le_one) y).trans (h4 y)
  refine nonneg_of_mul_nonneg_left (ge_of_tendsto
    (tendsto_sum_div_smooth_real bound hG hG' hpos h1 h2 h3) ?_) (by linarith)
  filter_upwards [eventually_ge_atTop 0] with x hx
  exact div_nonneg (tsum_nonneg fun n ↦ mul_nonneg (hpos n) (hψ _)) hx

private lemma summable_mul {x : ℝ} {g : ℝ → ℝ} (hg : HasCompactSupport g) (hx : 0 < x) :
    Summable fun n ↦ f n * g (n / x) := by
  obtain ⟨M, hM⟩ := hg.bddAbove.mono subset_closure
  apply summable_of_hasFiniteSupport
  simp only [HasFiniteSupport, support_mul]
  apply Finite.inter_of_right
  rw [finite_iff_bddAbove]
  exact ⟨Nat.ceil (M * x), fun i hi ↦ by simpa using Nat.ceil_mono ((div_le_iff₀ hx).mp (hM hi))⟩

private lemma hasCompactSupport_indicator_Ico (u v : ℝ) :
    HasCompactSupport (indicator (Ico u v) (1 : ℝ → ℝ)) :=
  .of_support_subset_isCompact isCompact_Icc (support_indicator_subset.trans Ico_subset_Icc_self)

private lemma tsum_mul_indicator_Ico {N : ℕ} (hN : (0 : ℝ) < N) (u : ℝ) :
    ∑' n, f n * (indicator (Ico u 1) 1 (n / N)) = ∑ i ∈ .Ico ⌈u * N⌉₊ N, f i := by
  rw [tsum_eq_sum (s := .Ico ⌈u * N⌉₊ N)]
  · apply Finset.sum_congr rfl
    simp +contextual [Nat.ceil_le, le_div_iff₀, div_lt_iff₀, hN]
  · simp +contextual [Nat.ceil_le, le_div_iff₀, div_lt_iff₀, hN]

include bound hG hG' hpos in
private lemma eventually_lt_sum_range_div {c : ℝ} (hc : c < A) :
    ∀ᶠ N : ℕ in atTop, c < (∑ i ∈ .range N, f i) / N := by
  have hg : ∀ᶠ ε in 𝓝[>] (0 : ℝ), c < _ := (by fun_prop : ContinuousWithinAt
      (fun ε ↦ A * (1 - 3 * ε)) (Ioi 0) 0) (Ioi_mem_nhds (by grind))
  obtain ⟨ε, _, hε, _⟩ := (hg.and (Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1/3))).exists
  obtain ⟨ψ, h1, h2, h3, -, h5, _, -⟩ := exists_cutoff hε (by linarith : ε < 2 * ε)
    (by linarith) (by linarith : 1 - ε < 1)
  filter_upwards [(tendsto_sum_div_smooth_real bound hG hG' hpos h1 h2 h3).comp
    tendsto_natCast_atTop_atTop (Ioi_mem_nhds (by nlinarith [A_nonneg bound hG hG' hpos])
    (a := c)), eventually_gt_atTop 0] with N hN1 _
  have : (0 : ℝ) < N := by norm_cast
  refine hN1.trans_le ?_
  simp only [comp_apply]
  grw [(h5.trans (indicator_le_indicator_of_subset (by grind : Ioo ε 1 ⊆ Ico 0 1) (by simp))) _,
    tsum_mul_indicator_Ico this, zero_mul, Nat.ceil_zero, Nat.Ico_zero_eq_range]
  exacts [hpos _, summable_mul h2 this, summable_mul (hasCompactSupport_indicator_Ico 0 1) this]

include bound hG hG' hpos in
private lemma eventually_sum_range_div_lt {c : ℝ} (hc : A < c) :
    ∀ᶠ N : ℕ in atTop, (∑ i ∈ .range N, f i) / N < c := by
  have hg : ∀ᶠ ε in 𝓝[>] (0 : ℝ), _ < c := (by fun_prop : ContinuousWithinAt
      (fun ε ↦ A + 2 * C * ε + ε) (Ioi 0) 0) (Iio_mem_nhds (by grind))
  obtain ⟨ε, _, hε, _⟩ := (hg.and (Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4))).exists
  obtain ⟨ψ, h1, h2, h3, h4, -, -, _⟩ := exists_cutoff hε (by linarith : ε < 2 * ε)
    (by linarith) (by linarith : 1 < 1 + ε)
  have hcψ : A * ∫ y in Ioi 0, ψ y < c - 2 * C * ε - ε := by
    nlinarith [A_nonneg bound hG hG' hpos]
  filter_upwards [(tendsto_sum_div_smooth_real bound hG hG' hpos h1 h2 h3).comp
    tendsto_natCast_atTop_atTop (Iio_mem_nhds hcψ), eventually_gt_atTop 0,
    (tendsto_const_div_atTop_nhds_zero_nat C).eventually (gt_mem_nhds hε)] with N hN1 _ hN3
  have hN : (0 : ℝ) < N := by norm_cast
  grw [← Finset.sum_range_add_sum_Ico _ (by rw [Nat.ceil_le]; nlinarith : ⌈2 * ε * N⌉₊ ≤ N),
    add_div, ← tsum_mul_indicator_Ico hN, ((indicator_le_indicator_of_subset Ico_subset_Icc_self
    (by simp)).trans h4) _, (by exact hN1 : (∑' n, f n * ψ (n / N)) / N < _),
    bound, Nat.ceil_lt_add_one, mul_add, add_div, mul_one, hN3]
  · field_simp; grind
  · exact C_nonneg bound hpos
  · positivity
  exacts [hpos _, summable_mul (hasCompactSupport_indicator_Ico _ _) hN, summable_mul h2 hN]

include bound hG hG' hpos in
/-- The *Wiener-Ikehara Tauberian Theorem*, summing over naturals `n < N`; see
`WienerIkehara.tendsto_sum_div` for the version summing over reals `n ≤ x`. -/
theorem tendsto_sum_range_div : Tendsto (fun N ↦ (∑ i ∈ .range N, f i) / N) atTop (𝓝 A) :=
  tendsto_order.mpr ⟨fun _ ↦ eventually_lt_sum_range_div bound hG hG' hpos,
    fun _ ↦ eventually_sum_range_div_lt bound hG hG' hpos⟩

include bound hG hG' hpos in
/-- The *Wiener-Ikehara Tauberian Theorem*, summing over naturals `n ≤ x` for real `x`; see
`WienerIkehara.tendsto_sum_range_div` for the version summing over naturals `n < N`. -/
theorem tendsto_sum_div : Tendsto (fun x ↦ (∑ n ∈ .Icc 0 ⌊x⌋₊, f n) / x) atTop (𝓝 A) := by
  have : Tendsto (fun x ↦ (∑ i ∈ .range (⌊x⌋₊ + 1), f i) / (⌊x⌋₊ + 1) * ((⌊x⌋₊ + 1) / x)) atTop
      (𝓝 A) := by
    rw [← mul_one A]
    apply Tendsto.mul
    · simpa [Function.comp_def] using (tendsto_sum_range_div bound hG hG' hpos).comp
        ((tendsto_add_atTop_nat 1).comp tendsto_nat_floor_atTop)
    · convert (tendsto_nat_floor_div_atTop (R := ℝ)).add tendsto_inv_atTop_zero <;> grind
  apply this.congr'
  filter_upwards [eventually_gt_atTop 0] with x
  have : (⌊x⌋₊ : ℝ) + 1 ≠ 0 := by positivity
  rw [Nat.range_eq_Icc_zero_sub_one _ (by lia)]
  simp [field]

end WienerIkehara
end WienerIkeharaBackport

section WeakPNTBackport
open Nat hiding log
open ArithmeticFunction.vonMangoldt Filter LSeries Chebyshev Real Finset ZMod Asymptotics
open scoped Topology

private theorem backport_sum_range_vonMangoldt_le (N : ℕ) :
    ∑ i ∈ Finset.range N, ArithmeticFunction.vonMangoldt i ≤ (Real.log 4 + 4) * N := by
  cases N with
  | zero => simp
  | succ M =>
    have h1 : Finset.range (M + 1) = Finset.Icc 0 ⌊(M : ℝ)⌋₊ := by
      rw [Nat.floor_natCast]
      ext i
      simp only [Finset.mem_range, Finset.mem_Icc, zero_le, true_and]
      omega
    rw [h1, ← Chebyshev.psi_eq_sum_Icc]
    have h2 := Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg M)
    have hlog4 : 0 ≤ Real.log 4 + 4 := by
      have : (0 : ℝ) < Real.log 4 := Real.log_pos (by norm_num)
      linarith
    push_cast
    linarith

private theorem backport_psi_sub_theta_eq_sum_not_prime (x : ℝ) :
    Chebyshev.psi x - Chebyshev.theta x =
      ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊ with ¬n.Prime, ArithmeticFunction.vonMangoldt n := by
  rw [Chebyshev.psi, Chebyshev.theta, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  split_ifs with h
  · simp [h, ArithmeticFunction.vonMangoldt_apply_prime]
  · simp

private theorem backport_isLittleO_psi_sub_theta_id :
    (Chebyshev.psi - Chebyshev.theta) =o[atTop] id := by
  refine Chebyshev.isBigO_psi_sub_theta_sqrt.trans_isLittleO ?_
  rw [Asymptotics.isLittleO_iff_tendsto'
    (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx h0; exact (hx.ne' h0).elim)]
  refine (tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  dsimp [id, Function.comp_apply]
  have hs : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx.le
  have hsp : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  field_simp [hx.ne', hsp.ne']
  linarith [hs]

private theorem backport_tendsto_sum_residueClass_div_atTop {q : ℕ} [NeZero q]
    {a : ZMod q} (ha : IsUnit a) :
    Tendsto (fun x : ℝ ↦ (∑ n ∈ Finset.Icc 0 ⌊x⌋₊, residueClass a n) / x)
      atTop (𝓝 (Nat.totient q : ℝ)⁻¹) :=
  WienerIkehara.tendsto_sum_div (C := Real.log 4 + 4) (G := LFunctionResidueClassAux a)
    (fun N ↦ (Finset.sum_le_sum fun i _ ↦ residueClass_le a i).trans (backport_sum_range_vonMangoldt_le N))
    (continuousOn_LFunctionResidueClassAux a)
    (fun s hs ↦ by rw [eqOn_LFunctionResidueClassAux ha hs]; push_cast; ring)
    (residueClass_nonneg a)

private theorem backport_tendsto_sum_modEq_div_atTop {q a : ℕ} [NeZero q]
    (ha : a.Coprime q) :
    Tendsto (fun x : ℝ ↦ (∑ n ∈ Finset.Icc 0 ⌊x⌋₊ with n ≡ a [MOD q], ArithmeticFunction.vonMangoldt n) / x)
      atTop (𝓝 (Nat.totient q : ℝ)⁻¹) := by
  apply (backport_tendsto_sum_residueClass_div_atTop ((ZMod.isUnit_iff_coprime a q).mpr ha)).congr
  simp [residueClass, Set.indicator_apply, Finset.sum_filter, ZMod.natCast_eq_natCast_iff]

private theorem backport_tendsto_psi_div_atTop :
    Tendsto (fun x ↦ Chebyshev.psi x / x) atTop (𝓝 1) := by
  simpa [Nat.modEq_one, Nat.totient_one, Chebyshev.psi_eq_sum_Icc] using
    backport_tendsto_sum_modEq_div_atTop (q := 1) (a := 0) (by simp)

private theorem backport_tendsto_theta_div_atTop :
    Tendsto (fun x ↦ Chebyshev.theta x / x) atTop (𝓝 1) := by
  simpa using (backport_tendsto_psi_div_atTop.sub
    backport_isLittleO_psi_sub_theta_id.tendsto_div_nhds_zero).congr fun x ↦ by grind [Pi.sub_apply]

private theorem backport_exists_prime_of_theta_lt {a b : ℝ} (hab : Chebyshev.theta a < Chebyshev.theta b) :
    ∃ p : ℕ, p.Prime ∧ (p : ℝ) ∈ Set.Ioc a b := by
  have hfl : ⌊a⌋₊ ≤ ⌊b⌋₊ := by
    rw [Chebyshev.theta_eq_theta_coe_floor a, Chebyshev.theta_eq_theta_coe_floor b] at hab
    contrapose! hab
    exact Chebyshev.theta_mono (mod_cast hab.le)
  have hsum : Chebyshev.theta b =
      ∑ p ∈ Nat.primesLE ⌊b⌋₊ \ Nat.primesLE ⌊a⌋₊, Real.log (p : ℝ) + Chebyshev.theta a := by
    simp_rw [Chebyshev.theta_eq_sum_primesLE, Finset.sum_sdiff (Nat.primesLE_mono hfl)]
  obtain ⟨p, hp⟩ : ∃ p, p ∈ ⌊b⌋₊.primesLE \ ⌊a⌋₊.primesLE :=
    Finset.nonempty_of_sum_ne_zero <| by simpa [hsum] using hab.ne'
  simp_rw [Finset.mem_sdiff, Nat.mem_primesLE] at hp
  obtain ⟨⟨hpb, hpp⟩, hpa⟩ := hp
  refine ⟨p, hpp, ?_, ?_⟩
  · grw [Nat.lt_floor_add_one a]
    norm_cast
    grind
  · grind [Nat.le_floor_iff, Nat.one_le_floor_iff]

private theorem backport_eventually_exists_prime_mem_Ioc {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, ∃ p : ℕ, p.Prime ∧ (p : ℝ) ∈ Set.Ioc x ((1 + ε) * x) := by
  have h1 : Tendsto (fun x ↦ Chebyshev.theta ((1 + ε) * x) / ((1 + ε) * x)) atTop (𝓝 1) :=
    backport_tendsto_theta_div_atTop.comp (tendsto_id.const_mul_atTop (by linarith))
  have h2 : Tendsto (fun x ↦ Chebyshev.theta ((1 + ε) * x) / x) atTop (𝓝 (1 + ε)) := by
    convert (h1.mul_const (1 + ε)).congr' ?_
    · simp
    · filter_upwards [eventually_gt_atTop 0] with x hx; field_simp [hx.ne']
  have h3 : Tendsto (fun x ↦ (Chebyshev.theta ((1 + ε) * x) - Chebyshev.theta x) / x) atTop (𝓝 ε) := by
    grind [h2.sub backport_tendsto_theta_div_atTop]
  filter_upwards [h3.eventually_const_lt hε, eventually_gt_atTop 0] with x _ hx
  exact backport_exists_prime_of_theta_lt (by grind [lt_div_iff₀ hx])

theorem backport_eventually_exists_prime_mem_Ioc_sub {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, ∃ p : ℕ, p.Prime ∧ (p : ℝ) ∈ Set.Ioc ((1 - ε) * x) x := by
  wlog hε1 : ε < 1
  · filter_upwards [this (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num), eventually_ge_atTop 0]
      with x ⟨p, hp, h1, h2⟩ hx
    exact ⟨p, hp, by nlinarith, h2⟩
  filter_upwards [(tendsto_id.const_mul_atTop (by linarith : 0 < 1 - ε)).eventually
    (backport_eventually_exists_prime_mem_Ioc hε), eventually_ge_atTop 0] with x ⟨p, hp, h1, h2⟩ hx
  exact ⟨p, hp, h1, h2.trans (by rw [id_eq]; nlinarith [mul_nonneg (sq_nonneg ε) hx])⟩

end WeakPNTBackport

end MathlibBackportWeakPNT

open scoped Nat

namespace FC.ABC

/-- The radical of `n` is the product of the distinct prime factors of `n`. -/
def radical (n : ℕ) : ℕ := n.primeFactors.prod id

/-- Quality `q(a, b, c) = log c / log rad(abc)`. -/
noncomputable def quality (a b c : ℕ) : ℝ := (c : ℝ).log / (radical <| a * b * c : ℝ).log

/-- `FormalConjectures/Wikipedia/ABC.lean`: `ABC.abc`. -/
def abc_statement : Prop := ∀ ε : ℝ, 0 < ε →
    {(a, b, c) : ℕ × ℕ × ℕ | 0 < a ∧ 0 < b ∧ 0 < c ∧ ({a, b, c} : Set ℕ).Pairwise Nat.Coprime ∧
    a + b = c ∧ (radical <| a * b * c : ℝ)^(1 + ε) < c}.Finite

/-- `FormalConjectures/Wikipedia/ABC.lean`: `ABC.abc.variants.lt_constant_mul`. -/
def lt_constant_mul_statement : Prop := ∀ ε : ℝ, 0 < ε → ∃ K,
    ∀ (a b c : ℕ), 0 < a → 0 < b → 0 < c → ({a, b, c} : Set ℕ).Pairwise Nat.Coprime → a + b = c →
    c < K * (radical <| a * b * c : ℝ)^(1 + ε)

/-- `FormalConjectures/Wikipedia/ABC.lean`: `ABC.abc.variants.quality`. -/
def quality_statement : Prop := ∀ ε : ℝ, 0 < ε →
    {(a, b, c) : ℕ × ℕ × ℕ | 0 < a ∧ 0 < b ∧ 0 < c ∧ ({a, b, c} : Set ℕ).Pairwise Nat.Coprime ∧
    a + b = c ∧ quality a b c > (1 + ε)}.Finite

end FC.ABC

namespace FC.Erdos373

/--
Let `S` be the set of non-trivial solutions to the equation `n! = a₁! ··· aₖ!`
such that `a₁ ≥ ... ≥ aₖ` and `n - 1 > a₁`
(`FormalConjectures/ErdosProblems/373.lean`).
-/
abbrev S : Set (ℕ × List ℕ) :=
  {(n, l) | n ! = (l.map Nat.factorial).prod ∧ l.Pairwise (· ≥ ·)
    ∧ l.headI < (n - 1 : ℕ) ∧ ∀ a ∈ l, 1 < a }

/-- `FormalConjectures/ErdosProblems/373.lean`: `Erdos373.erdos_373`. -/
def erdos_373_statement : Prop := S.Finite

/-- `FormalConjectures/ErdosProblems/373.lean`: `Erdos373.erdos_373.variants.of_abc`. -/
def of_abc_statement : Prop := FC.ABC.abc_statement → S.Finite

end FC.Erdos373

section StatementCopy

-- Copy of statements/AbcInequalityRationals.lean (sha256 3272d992967acfe7799c9d401e6b77ae1fe6ff5dc43827cfd61ddfb9d7e8f1af),
-- without its import line and without its `theorem statement : Statement := sorry` placeholder.
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace AbcInequalityRationals

section

namespace AbcStatement

open NumberField Height IsDedekindDomain Real Module

def naturalRadical (m : ℕ) : ℕ := ∏ p ∈ m.primeFactors, p

def NaturalInequalityAt (ε K : ℝ) : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c → (c : ℝ) ≤ K * (naturalRadical (a * b * c) : ℝ) ^ (1 + ε)

end AbcStatement

end

section

namespace AbcStatement

def tower : ℕ → ℕ → ℕ
  | 0, x => x
  | h + 1, x => 2 ^ tower h x

end AbcStatement

end

section

namespace AbcStatement

def AbcInequality : Prop := ∀ n : ℕ, NaturalInequalityAt (1 / (n + 1)) (tower 3 (12 * n + 90) : ℕ)

end AbcStatement

end

def Statement : Prop :=
  AbcStatement.AbcInequality

end AbcInequalityRationals

end StatementCopy

/-! ### Conditional Reduction `NaturalInequalityAt (1 / 2) K → FC.Erdos373.S.Finite`
Adapted under the MIT License from Mark Vladimir Prizmic (`PALOMAR-2026-12-10-000029`,
`markprizmic1-source/erdos373-abc-lean` @ `7645045cff72e79a51639cb6081b43ac8bf2e939`),
following Luca (2007), *Math. Proc. Cambridge Philos. Soc.* **143**, 533–542. -/
namespace Erdos373FromAbc

open Finset Filter AbcInequalityRationals.AbcStatement

lemma naturalRadical_eq_fc_radical (m : ℕ) : naturalRadical m = FC.ABC.radical m := rfl

lemma naturalRadical_pos (m : ℕ) : 0 < naturalRadical m :=
  Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos

lemma tower_succ_pos (h x : ℕ) : 0 < tower (h + 1) x :=
  pow_pos (by decide : 0 < 2) (tower h x)

lemma prod_Ioc_zero (n : ℕ) : ∏ x ∈ Ioc 0 n, x = n ! := by
  induction n with
  | zero => simp
  | succ k ih => rw [Finset.prod_Ioc_succ_top (Nat.zero_le k), ih, Nat.factorial_succ, mul_comm]

lemma factorial_eq_mul_prod {a n : ℕ} (h : a ≤ n) : n ! = a ! * ∏ x ∈ Ioc a n, x := by
  rw [← prod_Ioc_zero n, ← prod_Ioc_zero a, Finset.prod_Ioc_consecutive _ (Nat.zero_le a) h]

lemma card_filter_dvd_Ioc_le {a n q : ℕ} (han : a ≤ n) (hq : 0 < q) :
    ((Ioc a n).filter (q ∣ ·)).card ≤ (n - a) / q + 1 := by
  have hunion : Ioc 0 n = Ioc 0 a ∪ Ioc a n :=
    (Finset.Ioc_union_Ioc_eq_Ioc (Nat.zero_le a) han).symm
  have hdisj : Disjoint (Ioc 0 a) (Ioc a n) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [mem_Ioc] at hx1 hx2
    omega
  have hcard : ((Ioc 0 n).filter (q ∣ ·)).card =
      ((Ioc 0 a).filter (q ∣ ·)).card + ((Ioc a n).filter (q ∣ ·)).card := by
    rw [hunion, Finset.filter_union,
      Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj)]
  rw [Nat.Ioc_filter_dvd_card_eq_div, Nat.Ioc_filter_dvd_card_eq_div] at hcard
  have h1 : n / q ≤ a / q + (n - a) / q + 1 := by
    have := Nat.add_div (a := a) (b := n - a) hq
    rw [Nat.add_sub_cancel' han] at this
    split_ifs at this <;> omega
  omega

lemma rad_le_of_primes_dvd {m M : ℕ} (hM : 0 < M)
    (h : ∀ p, p.Prime → p ∣ m → p ∣ M) : naturalRadical m ≤ M := by
  have hsub : m.primeFactors ⊆ M.primeFactors := by
    intro p hp
    rw [Nat.mem_primeFactors] at hp ⊢
    exact ⟨hp.1, h p hp.1 hp.2.1, hM.ne'⟩
  unfold naturalRadical
  exact Nat.le_of_dvd hM
    (dvd_trans (Finset.prod_dvd_prod_of_subset _ _ _ hsub) (Nat.prod_primeFactors_dvd _))

lemma dvd_rad {p m : ℕ} (hp : p.Prime) (hm : m ≠ 0) (h : p ∣ m) : p ∣ naturalRadical m :=
  Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.mpr ⟨hp, h, hm⟩)

lemma abc_gcd {ε K : ℝ} (hε : 0 ≤ ε) (hK : 0 ≤ K) (hab : NaturalInequalityAt ε K)
    {A B C P : ℕ} (hA : 0 < A) (hB : 0 < B) (hsum : A + B = C) (hP : 0 < P)
    (hPdiv : ∀ p, p.Prime → p ∣ A * C → p ∣ P) :
    (C : ℝ) ≤ K * ((P : ℝ) * B) ^ (1 + ε) := by
  have hC : 0 < C := by omega
  set g := Nat.gcd A C with hg
  have hg0 : 0 < g := Nat.gcd_pos_of_pos_left _ hA
  have hgA : g ∣ A := Nat.gcd_dvd_left A C
  have hgC : g ∣ C := Nat.gcd_dvd_right A C
  have hgB : g ∣ B := by
    have : B = C - A := by omega
    rw [this]; exact Nat.dvd_sub hgC hgA
  obtain ⟨a, ha⟩ := hgA
  obtain ⟨b, hb⟩ := hgB
  obtain ⟨c, hc⟩ := hgC
  have ha0 : 0 < a := Nat.pos_of_ne_zero (by rintro rfl; simp at ha; omega)
  have hb0 : 0 < b := Nat.pos_of_ne_zero (by rintro rfl; simp at hb; omega)
  have habc : a + b = c := by
    have : g * (a + b) = g * c := by rw [mul_add, ← ha, ← hb, ← hc, hsum]
    exact Nat.eq_of_mul_eq_mul_left hg0 this
  have hcop : Nat.Coprime a c := by
    have := Nat.coprime_div_gcd_div_gcd (m := A) (n := C) (by rw [← hg]; exact hg0)
    rw [← hg, ha, hc, Nat.mul_div_cancel_left _ hg0, Nat.mul_div_cancel_left _ hg0] at this
    exact this
  have hcopab : Nat.Coprime a b := by
    rw [← habc] at hcop
    exact Nat.coprime_add_self_right.mp (by rwa [add_comm] at hcop)
  have key := hab a b c ha0 hb0 hcopab habc
  have hrad : naturalRadical (a * b * c) ≤ P * b := by
    apply rad_le_of_primes_dvd (Nat.mul_pos hP hb0)
    intro p hp hdvd
    rcases (Nat.Prime.dvd_mul hp).1 hdvd with h1 | h1
    · rcases (Nat.Prime.dvd_mul hp).1 h1 with h2 | h2
      · exact Dvd.dvd.mul_right (hPdiv p hp (Dvd.dvd.mul_right (ha ▸ Dvd.dvd.mul_left h2 g) C)) b
      · exact Dvd.dvd.mul_left h2 P
    · exact Dvd.dvd.mul_right (hPdiv p hp (Dvd.dvd.mul_left (hc ▸ Dvd.dvd.mul_left h1 g) A)) b
  have hradR : (naturalRadical (a * b * c) : ℝ) ≤ (P : ℝ) * b := by exact_mod_cast hrad
  have hgR : (1 : ℝ) ≤ g := by exact_mod_cast hg0
  have h1 : (c : ℝ) ≤ K * ((P : ℝ) * b) ^ (1 + ε) :=
    key.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg _) hradR (by linarith)) hK)
  have hCR : (C : ℝ) = g * c := by rw [hc]; push_cast; ring
  have hBR : (B : ℝ) = g * b := by rw [hb]; push_cast; ring
  rw [hCR, hBR]
  have hpos : (0 : ℝ) ≤ (P : ℝ) * b := by positivity
  calc (g : ℝ) * c ≤ g * (K * ((P : ℝ) * b) ^ (1 + ε)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = K * ((g : ℝ) * ((P : ℝ) * b) ^ (1 + ε)) := by ring
    _ ≤ K * ((g : ℝ) ^ (1 + ε) * ((P : ℝ) * b) ^ (1 + ε)) := by
        apply mul_le_mul_of_nonneg_left _ hK
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hpos _)
        calc (g : ℝ) = (g : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ (g : ℝ) ^ (1 + ε) := Real.rpow_le_rpow_of_exponent_le hgR (by linarith)
    _ = K * ((P : ℝ) * (g * b)) ^ (1 + ε) := by
        rw [← Real.mul_rpow (by positivity) hpos]; ring_nf

lemma prod_pow_card_filter_eq (P B : Finset ℕ) :
    ∏ q ∈ P, q ^ (B.filter (q ∣ ·)).card = ∏ x ∈ B, ∏ q ∈ P.filter (· ∣ x), q := by
  simp_rw [Finset.prod_filter]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun q _ => ?_
  rw [← Finset.prod_filter, Finset.prod_const]

lemma prod_filter_dvd_le {P : Finset ℕ} (hP : ∀ q ∈ P, q.Prime) {x : ℕ} (hx : x ≠ 0) :
    ∏ q ∈ P.filter (· ∣ x), q ≤ x := by
  have hsub : P.filter (· ∣ x) ⊆ x.primeFactors := by
    intro q hq
    rw [mem_filter] at hq
    exact Nat.mem_primeFactors.mpr ⟨hP q hq.1, hq.2, hx⟩
  exact Nat.le_of_dvd (Nat.pos_of_ne_zero hx)
    ((Finset.prod_dvd_prod_of_subset _ _ _ hsub).trans (Nat.prod_primeFactors_dvd x))

lemma prod_filter_dvd_eq_rad {P : Finset ℕ} (hP : ∀ q ∈ P, q.Prime) {x : ℕ} (hx : x ≠ 0)
    (hxP : ∀ q, q.Prime → q ∣ x → q ∈ P) :
    ∏ q ∈ P.filter (· ∣ x), q = naturalRadical x := by
  have : P.filter (· ∣ x) = x.primeFactors := by
    ext q
    rw [mem_filter, Nat.mem_primeFactors]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨hP q h1, h2, hx⟩
    · rintro ⟨h1, h2, _⟩
      exact ⟨hxP q h1 h2, h2⟩
  rw [this]
  rfl

lemma prod_rad_le {a n A : ℕ} (han : a ≤ n)
    (hprime : ∀ x ∈ Ioc a n, ∀ p, p.Prime → p ∣ x → p ≤ A) :
    ∏ x ∈ Ioc a n, naturalRadical x ≤ (n - a) ! * primorial A := by
  set P := (range (A + 1)).filter Nat.Prime with hPdef
  have hP : ∀ q ∈ P, q.Prime := fun q hq => (mem_filter.mp hq).2
  have hmemP : ∀ x ∈ Ioc a n, ∀ q, q.Prime → q ∣ x → q ∈ P := by
    intro x hx q hq hqx
    rw [hPdef, mem_filter, mem_range]
    exact ⟨Nat.lt_succ_of_le (hprime x hx q hq hqx), hq⟩
  have hx0 : ∀ x ∈ Ioc a n, x ≠ 0 := fun x hx => by rw [mem_Ioc] at hx; omega
  have h1 : ∏ x ∈ Ioc a n, naturalRadical x = ∏ q ∈ P, q ^ ((Ioc a n).filter (q ∣ ·)).card := by
    rw [prod_pow_card_filter_eq]
    exact Finset.prod_congr rfl fun x hx =>
      (prod_filter_dvd_eq_rad hP (hx0 x hx) (hmemP x hx)).symm
  have h2 : ∏ q ∈ P, q ^ ((n - a) / q) ≤ (n - a) ! := by
    have : ∏ q ∈ P, q ^ ((n - a) / q) = ∏ q ∈ P, q ^ ((Ioc 0 (n - a)).filter (q ∣ ·)).card :=
      Finset.prod_congr rfl fun q _ => by rw [Nat.Ioc_filter_dvd_card_eq_div]
    rw [this, prod_pow_card_filter_eq, ← prod_Ioc_zero]
    apply Finset.prod_le_prod
    intro x hx
    rw [mem_Ioc] at hx
    exact prod_filter_dvd_le hP (by omega)
  have h3 : ∀ q ∈ P, q ^ ((Ioc a n).filter (q ∣ ·)).card ≤ q ^ ((n - a) / q) * q := by
    intro q hq
    have hq1 : 1 ≤ q := (hP q hq).one_lt.le
    rw [← pow_succ]
    exact Nat.pow_le_pow_right hq1 (card_filter_dvd_Ioc_le han hq1)
  calc ∏ x ∈ Ioc a n, naturalRadical x = ∏ q ∈ P, q ^ ((Ioc a n).filter (q ∣ ·)).card := h1
    _ ≤ ∏ q ∈ P, (q ^ ((n - a) / q) * q) := Finset.prod_le_prod h3
    _ = (∏ q ∈ P, q ^ ((n - a) / q)) * ∏ q ∈ P, q := Finset.prod_mul_distrib
    _ ≤ (n - a) ! * primorial A := Nat.mul_le_mul h2 le_rfl

lemma exists_two_small {B : Finset ℕ} {f : ℕ → ℕ} {Q : ℕ} (hB : 2 ≤ B.card)
    (hf : ∀ x ∈ B, 1 ≤ f x) (hprod : ∏ x ∈ B, f x ≤ Q) :
    ∃ x ∈ B, ∃ y ∈ B, x < y ∧ f x ^ (B.card - 1) ≤ Q ∧ f y ^ (B.card - 1) ≤ Q := by
  set T := B.filter (fun x => f x ^ (B.card - 1) ≤ Q) with hT
  have hTcard : 1 < T.card := by
    by_contra hcon
    push Not at hcon
    have hsd : (B \ T).card = B.card - T.card := Finset.card_sdiff_of_subset (Finset.filter_subset _ _)
    have hlarge : ∀ x ∈ B \ T, Q + 1 ≤ f x ^ (B.card - 1) := by
      intro x hx
      have hx' : x ∈ B ∧ x ∉ T := Finset.mem_sdiff.mp hx
      rw [hT] at hx'
      have hnot : ¬ f x ^ (B.card - 1) ≤ Q := fun hle => hx'.2 (Finset.mem_filter.mpr ⟨hx'.1, hle⟩)
      omega
    have hA : (Q + 1) ^ (B \ T).card ≤ (∏ x ∈ B \ T, f x) ^ (B.card - 1) := by
      rw [← Finset.prod_pow]
      exact Finset.pow_card_le_prod _ _ _ hlarge
    have hB' : ∏ x ∈ B \ T, f x ≤ Q :=
      (Finset.prod_le_prod_of_subset_of_one_le Finset.sdiff_subset
        (fun x hx _ => hf x hx)).trans hprod
    have hC : (Q + 1) ^ (B.card - 1) ≤ (Q + 1) ^ (B \ T).card :=
      Nat.pow_le_pow_right (Nat.succ_pos Q) (by omega)
    have hD : (∏ x ∈ B \ T, f x) ^ (B.card - 1) ≤ Q ^ (B.card - 1) := Nat.pow_le_pow_left hB' _
    have hE : Q ^ (B.card - 1) < (Q + 1) ^ (B.card - 1) :=
      Nat.pow_lt_pow_left (Nat.lt_succ_self Q) (by omega)
    omega
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hTcard
  rw [hT, Finset.mem_filter] at hx hy
  rcases lt_or_gt_of_ne hxy with h | h
  · exact ⟨x, hx.1, y, hy.1, h, hx.2, hy.2⟩
  · exact ⟨y, hy.1, x, hx.1, h, hy.2, hx.2⟩

structure Sol (n a A : ℕ) : Prop where
  two_le : a + 2 ≤ n
  two_le_A : 2 ≤ A
  A_le : A ≤ a
  prime_le : ∀ p : ℕ, p.Prime → p ∣ ∏ x ∈ Ioc a n, x → p ≤ A
  fact_dvd : A ! ∣ ∏ x ∈ Ioc a n, x

theorem sol_of_mem {n : ℕ} {l : List ℕ} (h : (n, l) ∈ FC.Erdos373.S) : ∃ a A, Sol n a A := by
  obtain ⟨hfac, hsort, hhead, hgt⟩ := h
  cases l with
  | nil =>
    exfalso
    simp only [List.map_nil, List.prod_nil, List.headI_nil] at hfac hhead
    have := Nat.factorial_eq_one.mp hfac
    omega
  | cons a t =>
    simp only [List.headI_cons] at hhead
    have ha2 : a + 2 ≤ n := by omega
    have hΔ : ∏ x ∈ Ioc a n, x = (t.map Nat.factorial).prod := by
      rw [List.map_cons, List.prod_cons, factorial_eq_mul_prod (by omega : a ≤ n)] at hfac
      exact Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos a) hfac
    cases t with
    | nil =>
      exfalso
      simp only [List.map_nil, List.prod_nil] at hΔ
      have hn : n ∣ ∏ x ∈ Ioc a n, x := Finset.dvd_prod_of_mem _ (by rw [mem_Ioc]; omega)
      rw [hΔ] at hn
      have := Nat.le_of_dvd one_pos hn
      omega
    | cons A u =>
      have hs := List.pairwise_cons.mp hsort
      have hs2 := List.pairwise_cons.mp hs.2
      have hAa : A ≤ a := hs.1 A (by simp)
      have hA2 : 2 ≤ A := hgt A (by simp)
      have hle : ∀ b ∈ A :: u, b ≤ A := by
        intro b hb
        rcases List.mem_cons.mp hb with rfl | hb
        · exact le_rfl
        · exact hs2.1 b hb
      refine ⟨a, A, ha2, hA2, hAa, ?_, ?_⟩
      · intro p hp hpd
        rw [hΔ] at hpd
        obtain ⟨y, hy, hpy⟩ := (Prime.dvd_prod_iff hp.prime).mp hpd
        obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hy
        exact ((Nat.Prime.dvd_factorial hp).mp hpy).trans (hle b hb)
      · rw [hΔ, List.map_cons, List.prod_cons]
        exact Dvd.intro _ rfl

namespace Sol

variable {n a A : ℕ}

lemma a_le (h : Sol n a A) : a ≤ n := by have := h.two_le; omega
lemma two_le_a (h : Sol n a A) : 2 ≤ a := h.two_le_A.trans h.A_le

lemma not_prime (h : Sol n a A) {x : ℕ} (hx : x ∈ Ioc a n) : ¬ x.Prime := by
  intro hp
  have h1 := h.prime_le x hp (Finset.dvd_prod_of_mem _ hx)
  have h2 := h.A_le
  rw [mem_Ioc] at hx
  omega

lemma lt_two_mul (h : Sol n a A) : n < 2 * a := by
  have ha : a ≠ 0 := by have := h.two_le_a; omega
  obtain ⟨p, hp, hap, hp2⟩ := Nat.exists_prime_lt_and_le_two_mul a ha
  by_contra hcon
  exact h.not_prime (mem_Ioc.mpr ⟨hap, by omega⟩) hp

lemma prime_le_of_mem (h : Sol n a A) {x : ℕ} (hx : x ∈ Ioc a n) {p : ℕ} (hp : p.Prime)
    (hpx : p ∣ x) : p ≤ A :=
  h.prime_le p hp (hpx.trans (Finset.dvd_prod_of_mem _ hx))

lemma prod_pos (h : Sol n a A) : 0 < ∏ x ∈ Ioc a n, x := by
  have _ := h.a_le
  exact Finset.prod_pos fun x hx => by rw [mem_Ioc] at hx; omega

lemma factorial_le (h : Sol n a A) : A ! ≤ n ^ (n - a) := by
  calc A ! ≤ ∏ x ∈ Ioc a n, x := Nat.le_of_dvd h.prod_pos h.fact_dvd
    _ ≤ n ^ (Ioc a n).card := Finset.prod_le_pow_card _ _ _ (fun x hx => (mem_Ioc.mp hx).2)
    _ = n ^ (n - a) := by rw [Nat.card_Ioc]

lemma prod_eq_descFactorial (h : Sol n a A) : ∏ x ∈ Ioc a n, x = n.descFactorial (n - a) := by
  have h1 := Nat.factorial_mul_descFactorial (Nat.sub_le n a)
  rw [Nat.sub_sub_self h.a_le, factorial_eq_mul_prod h.a_le] at h1
  exact (Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos a) h1).symm

lemma choose_le (h : Sol n a A) : n.choose (n - a) ≤ n ^ Nat.primeCounting A := by
  set C := n.choose (n - a) with hCdef
  have hn : 0 < n := by have := h.two_le; omega
  have hC0 : C ≠ 0 := (Nat.choose_pos (Nat.sub_le n a)).ne'
  have hCdvd : C ∣ ∏ x ∈ Ioc a n, x := by
    rw [h.prod_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose]
    exact Dvd.intro_left _ rfl
  have hC : C = ∏ p ∈ C.primeFactors, p ^ C.factorization p := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hC0]
    rw [Finsupp.prod, Nat.support_factorization]
  have hsub : C.primeFactors ⊆ Nat.primesBelow (A + 1) := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    rw [Nat.mem_primesBelow]
    exact ⟨Nat.lt_succ_of_le (h.prime_le p hpp ((Nat.dvd_of_mem_primeFactors hp).trans hCdvd)),
      hpp⟩
  have hcard : C.primeFactors.card ≤ Nat.primeCounting A := by
    have := Finset.card_le_card hsub
    rwa [Nat.primesBelow_card_eq_primeCounting'] at this
  calc C = ∏ p ∈ C.primeFactors, p ^ C.factorization p := hC
    _ ≤ n ^ C.primeFactors.card :=
        Finset.prod_le_pow_card _ _ _ (fun p _ => Nat.pow_factorization_choose_le hn)
    _ ≤ n ^ Nat.primeCounting A := Nat.pow_le_pow_right hn hcard

lemma pow_le (h : Sol n a A) :
    (a + 1) ^ (n - a) ≤ (n - a) ^ (n - a) * n ^ Nat.primeCounting A := by
  have h1 := Nat.pow_sub_le_descFactorial n (n - a)
  have h2 : n + 1 - (n - a) = a + 1 := by have := h.a_le; omega
  rw [h2, Nat.descFactorial_eq_factorial_mul_choose] at h1
  exact h1.trans (Nat.mul_le_mul (Nat.factorial_le_pow _) h.choose_le)

lemma abc_first (h : Sol n a A) {ε K : ℝ} (hε : 0 ≤ ε) (hK : 0 ≤ K)
    (hab : NaturalInequalityAt ε K) :
    (n : ℝ) ≤ K * ((4 : ℝ) ^ A) ^ (1 + ε) := by
  have hn2 := h.two_le
  have key := abc_gcd hε hK hab (A := n - 1) (B := 1) (C := n) (P := primorial A)
    (by omega) one_pos (by omega) (primorial_pos A) (by
      intro p hp hpd
      have hp' : p ≤ A := by
        rcases (Nat.Prime.dvd_mul hp).1 hpd with h1 | h1
        · exact h.prime_le_of_mem (mem_Ioc.mpr ⟨by omega, by omega⟩) hp h1
        · exact h.prime_le_of_mem (mem_Ioc.mpr ⟨by omega, le_rfl⟩) hp h1
      unfold primorial
      apply Finset.dvd_prod_of_mem
      rw [mem_filter, mem_range]
      exact ⟨Nat.lt_succ_of_le hp', hp⟩)
  have hpr : ((primorial A : ℕ) : ℝ) * ((1 : ℕ) : ℝ) ≤ (4 : ℝ) ^ A := by
    have := primorial_le_four_pow A
    rw [Nat.cast_one, mul_one]
    exact_mod_cast this
  exact key.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) hpr (by linarith)) hK)

lemma abc_second (h : Sol n a A) {ε K : ℝ} (hε : 0 ≤ ε) (hK : 0 ≤ K)
    (hab : NaturalInequalityAt ε K) :
    ∃ R : ℕ, 1 ≤ R ∧ R ^ (n - a - 1) ≤ ((n - a) ! * primorial A) ^ 2 ∧
      ((a + 1 : ℕ) : ℝ) ≤ K * ((R : ℝ) * (n - a : ℕ)) ^ (1 + ε) := by
  have hn2 := h.two_le
  have hcard : (Ioc a n).card = n - a := Nat.card_Ioc a n
  obtain ⟨x, hx, y, hy, hxy, hxr, hyr⟩ := exists_two_small (f := naturalRadical)
    (Q := (n - a) ! * primorial A) (B := Ioc a n) (by omega)
    (fun x _ => naturalRadical_pos x) (prod_rad_le h.a_le fun x hx p hp hpx =>
      h.prime_le_of_mem hx hp hpx)
  rw [hcard] at hxr hyr
  rw [mem_Ioc] at hx hy
  refine ⟨naturalRadical x * naturalRadical y,
    Nat.mul_pos (naturalRadical_pos x) (naturalRadical_pos y), ?_, ?_⟩
  · rw [mul_pow, sq]
    exact Nat.mul_le_mul hxr hyr
  · have key := abc_gcd hε hK hab (A := x) (B := y - x) (C := y)
      (P := naturalRadical x * naturalRadical y) (by omega) (by omega) (by omega)
      (Nat.mul_pos (naturalRadical_pos x) (naturalRadical_pos y)) (by
        intro p hp hpd
        rcases (Nat.Prime.dvd_mul hp).1 hpd with h1 | h1
        · exact Dvd.dvd.mul_right (dvd_rad hp (by omega) h1) _
        · exact Dvd.dvd.mul_left (dvd_rad hp (by omega) h1) _)
    have hy' : ((a + 1 : ℕ) : ℝ) ≤ (y : ℝ) := by exact_mod_cast (by omega : a + 1 ≤ y)
    have hd : ((y - x : ℕ) : ℝ) ≤ ((n - a : ℕ) : ℝ) := by exact_mod_cast (by omega : y - x ≤ n - a)
    refine hy'.trans (key.trans (mul_le_mul_of_nonneg_left ?_ hK))
    apply Real.rpow_le_rpow (by positivity) _ (by linarith)
    push_cast
    exact mul_le_mul_of_nonneg_left hd (by positivity)

end Sol

lemma exists_primeCounting_le :
    ∃ X : ℝ, 1 ≤ X ∧ ∀ y : ℕ, X ≤ y → (Nat.primeCounting y : ℝ) ≤ 2 * y / Real.log y := by
  have hlog4 : Real.log 4 < 2 := by
    have : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    have := Real.log_two_lt_d9
    norm_num at this
    linarith
  have h := Chebyshev.eventually_primeCounting_le (ε := 2 - Real.log 4) (by linarith)
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.mp (h.and (Filter.eventually_ge_atTop (1 : ℝ)))
  refine ⟨max X 1, le_max_right _ _, fun y hy => ?_⟩
  have hyX : X ≤ (y : ℝ) := (le_max_left _ _).trans hy
  have h1 := (hX (y : ℝ) hyX).1
  rw [Nat.floor_natCast] at h1
  have hring : (Real.log 4 + (2 - Real.log 4)) * (y : ℝ) / Real.log (y : ℝ) =
      2 * (y : ℝ) / Real.log (y : ℝ) := by ring
  linarith

lemma small_case_real {L ℓ κ A m lA lR la c2 c4 : ℝ}
    (hκ0 : 0 ≤ κ) (hL2 : κ + 3 * Real.exp 35 ≤ L) (hL3 : 4 * κ + 4 ≤ L)
    (hcase : 20 * ℓ ≤ L) (hm : 2 ≤ m) (hA : 0 < A)
    (hc2 : c2 < 0.6932) (hc4 : 0 < c4) (hc4' : c4 < 1.3863)
    (hlA : Real.exp 35 < A → 35 < lA)
    (hF3 : A * lA - A ≤ m * L) (hF2 : L ≤ κ + 3 / 2 * (A * c4))
    (hF5a : (m - 1) * lR ≤ 2 * (m * ℓ + A * c4)) (hlR : 0 ≤ lR)
    (hF5b : la ≤ κ + 3 / 2 * (lR + ℓ)) (hlow : L - c2 ≤ la) : False := by
  have hL0 : 0 < L := by linarith
  have hAc4 : A * c4 < A * 2 := mul_lt_mul_of_pos_left (by linarith) hA
  have hAexp : Real.exp 35 < A := by linarith
  have hlA' := hlA hAexp
  have h35 : A * 35 ≤ A * lA := mul_le_mul_of_nonneg_left hlA'.le hA.le
  have hAm : A ≤ m * L / 34 := by linarith
  have hm2 : 0 ≤ (m - 2) * lR := mul_nonneg (by linarith) hlR
  have hAc : A * c4 ≤ m * L / 34 * c4 := mul_le_mul_of_nonneg_right hAm hc4.le
  have hm0 : 0 < m := by linarith
  have hlR2 : lR ≤ 4 * ℓ + 4 / 34 * (c4 * L) := by
    have : m * lR ≤ m * (4 * ℓ + 4 / 34 * (c4 * L)) := by linarith
    exact le_of_mul_le_mul_left this hm0
  have h4L : c4 * L ≤ 1.3863 * L := mul_le_mul_of_nonneg_right hc4'.le hL0.le
  linarith

lemma A_le_real {L ℓ A m lA c20 : ℝ} (hcase : L < 20 * ℓ) (hℓ0 : 0 < ℓ) (hc20 : 1 < c20)
    (hA : 0 < A) (hm : 0 < m) (hF3 : A * lA - A ≤ m * L) (hlA : 20 * m < A → c20 + ℓ < lA) :
    A ≤ 20 * m := by
  by_contra hcon
  push Not at hcon
  have hlA' := hlA hcon
  have h1 : 0 < A * (lA - 1 - ℓ) := mul_pos hA (by linarith)
  have h2 : 20 * m * ℓ < A * ℓ := mul_lt_mul_of_pos_right hcon hℓ0
  have h3 : m * L < m * (20 * ℓ) := mul_lt_mul_of_pos_left hcase hm
  linarith

lemma large_case_real {L ℓ m la P : ℝ} (hcase : L < 20 * ℓ) (hℓ0 : 0 < ℓ) (hL0 : 0 < L)
    (hm : 0 < m) (hP : P ≤ 40 * m / ℓ) (hF4 : m * la ≤ m * ℓ + P * L) : la < ℓ + 800 := by
  have h1 : P * L ≤ 40 * m / ℓ * L := mul_le_mul_of_nonneg_right hP hL0.le
  have h2 : 40 * m / ℓ * L < 800 * m := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hℓ0]
    have : 40 * m * L < 40 * m * (20 * ℓ) := mul_lt_mul_of_pos_left hcase (by linarith)
    linarith
  have : m * la < m * (ℓ + 800) := by linarith
  exact lt_of_mul_lt_mul_left this hm.le

theorem eventually_not_sol {K : ℕ} (hK : 0 < K) (hab : NaturalInequalityAt (1 / 2) (K : ℝ)) :
    ∀ᶠ n : ℕ in atTop, ∀ a A : ℕ, ¬ Sol n a A := by
  obtain ⟨X, hX1, hX⟩ := exists_primeCounting_le
  have hη : (0 : ℝ) < 1 / (1 + Real.exp 800) := by positivity
  have hpnt : ∀ᶠ n : ℕ in atTop, ∃ p : ℕ, p.Prime ∧
      (p : ℝ) ∈ Set.Ioc ((1 - 1 / (1 + Real.exp 800)) * n) n :=
    tendsto_natCast_atTop_atTop.eventually (backport_eventually_exists_prime_mem_Ioc_sub hη)
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hκ0 : 0 ≤ Real.log K := Real.log_nonneg hK1
  have hlogev : ∀ᶠ n : ℕ in atTop,
      max (20 * Real.log X) (max (Real.log K + 3 * Real.exp 35) (4 * Real.log K + 4)) ≤
        Real.log n :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  filter_upwards [hpnt, hlogev] with n hpn hL a A hsol
  have hn2 := hsol.two_le
  have hlt := hsol.lt_two_mul
  have hA2 := hsol.two_le_A
  have hL1 : 20 * Real.log X ≤ Real.log n := (le_max_left _ _).trans hL
  have hL2 : Real.log K + 3 * Real.exp 35 ≤ Real.log n :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hL
  have hL3 : 4 * Real.log K + 4 ≤ Real.log n :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hL
  clear hL
  have hnR : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hAR : (2 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA2
  have hfact := hsol.factorial_le
  have hpow := hsol.pow_le
  have habc1 := hsol.abc_first (ε := 1 / 2) (K := K) (by norm_num) (by positivity) hab
  obtain ⟨R, hR1, hRpow, hRabc⟩ :=
    hsol.abc_second (ε := 1 / 2) (K := K) (by norm_num) (by positivity) hab
  have hpa : ∀ p : ℕ, p.Prime → p ≤ n → p ≤ a := by
    intro p hp hpn
    by_contra hcon
    push Not at hcon
    exact hsol.not_prime (mem_Ioc.mpr ⟨hcon, hpn⟩) hp
  have hnam : (n : ℝ) = a + ((n - a : ℕ) : ℝ) := by
    rw [Nat.cast_sub hsol.a_le]; ring
  have hlow' : n ≤ 2 * (a + 1) := by omega
  obtain ⟨m, hm⟩ : ∃ m, m = n - a := ⟨_, rfl⟩
  rw [← hm] at hfact hpow hRpow hRabc hnam
  have hm2 : 2 ≤ m := by omega
  clear hsol hm hlt
  have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
  have hm0 : (0 : ℝ) < m := by linarith
  have hℓ0 : 0 < Real.log (m : ℝ) := Real.log_pos (by linarith)
  have hL0 : 0 < Real.log (n : ℝ) := by linarith
  have hlog2 : Real.log 2 < 0.6932 := by have := Real.log_two_lt_d9; norm_num at this ⊢; linarith
  have hlog4 : Real.log 4 < 1.3863 := by
    have : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    have := Real.log_two_lt_d9
    norm_num at this
    linarith
  have hlog4pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hF3 : (A : ℝ) * Real.log A - A ≤ m * Real.log n := by
    have h1 : ((A ! : ℕ) : ℝ) ≤ (n : ℝ) ^ m := by exact_mod_cast hfact
    have h2 : (A : ℝ) ^ A / (A ! : ℝ) ≤ Real.exp A :=
      Real.pow_div_factorial_le_exp (A : ℝ) (by positivity) A
    have hfpos : (0 : ℝ) < (A ! : ℝ) := by exact_mod_cast Nat.factorial_pos A
    have h3 : (A : ℝ) ^ A ≤ Real.exp A * (A ! : ℝ) := by
      rw [div_le_iff₀ hfpos] at h2; exact h2
    have h4 := Real.log_le_log (by positivity) h3
    rw [Real.log_mul (Real.exp_pos _).ne' hfpos.ne', Real.log_exp, Real.log_pow] at h4
    have h5 := Real.log_le_log hfpos h1
    rw [Real.log_pow] at h5
    linarith
  have hF2 : Real.log n ≤ Real.log K + 3 / 2 * (A * Real.log 4) := by
    have hpos : (0 : ℝ) < ((4 : ℝ) ^ A) ^ (1 + (1 : ℝ) / 2) := by positivity
    have h' := Real.log_le_log hnR habc1
    rw [Real.log_mul (by positivity) hpos.ne', Real.log_rpow (by positivity), Real.log_pow] at h'
    linarith
  have hF4 : (m : ℝ) * Real.log ((a : ℝ) + 1) ≤
      m * Real.log m + (Nat.primeCounting A : ℝ) * Real.log n := by
    have h' : ((a : ℝ) + 1) ^ m ≤ (m : ℝ) ^ m * (n : ℝ) ^ (Nat.primeCounting A) := by
      exact_mod_cast hpow
    have h'' := Real.log_le_log (by positivity) h'
    rw [Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow,
      Real.log_pow] at h''
    exact h''
  have hRR : (1 : ℝ) ≤ R := by exact_mod_cast hR1
  have hlR : 0 ≤ Real.log R := Real.log_nonneg hRR
  have hF5a : ((m : ℝ) - 1) * Real.log R ≤ 2 * (m * Real.log m + A * Real.log 4) := by
    have h1 : R ^ (m - 1) ≤ (m ^ m * 4 ^ A) ^ 2 :=
      hRpow.trans (Nat.pow_le_pow_left
        (Nat.mul_le_mul (Nat.factorial_le_pow m) (primorial_le_four_pow A)) 2)
    have h2 : (R : ℝ) ^ (m - 1) ≤ ((m : ℝ) ^ m * 4 ^ A) ^ 2 := by exact_mod_cast h1
    have h3 := Real.log_le_log (by positivity) h2
    rw [Real.log_pow, Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow,
      Real.log_pow] at h3
    have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    rw [hcast] at h3
    push_cast at h3
    linarith
  have hF5b : Real.log ((a : ℝ) + 1) ≤ Real.log K + 3 / 2 * (Real.log R + Real.log m) := by
    have hpos : (0 : ℝ) < ((R : ℝ) * (m : ℝ)) ^ (1 + (1 : ℝ) / 2) := by positivity
    have h := Real.log_le_log (by positivity) hRabc
    push_cast at h
    rw [Real.log_mul (by positivity) hpos.ne', Real.log_rpow (by positivity),
      Real.log_mul (by positivity) (by positivity)] at h
    linarith
  obtain ⟨p, hp, hp1, hp2⟩ := hpn
  have hF6 : (1 - 1 / (1 + Real.exp 800)) * (n : ℝ) < a :=
    hp1.trans_le (by exact_mod_cast hpa p hp (by exact_mod_cast hp2))
  by_cases hcase : 20 * Real.log m ≤ Real.log n
  · have hlow : Real.log n - Real.log 2 ≤ Real.log ((a : ℝ) + 1) := by
      have h1 : (n : ℝ) / 2 ≤ (a : ℝ) + 1 := by
        have : (n : ℝ) ≤ 2 * ((a : ℝ) + 1) := by exact_mod_cast hlow'
        linarith
      have h2 := Real.log_le_log (by positivity) h1
      rw [Real.log_div hnR.ne' (by norm_num)] at h2
      linarith
    exact small_case_real hκ0 hL2 hL3 hcase hmR (by linarith) hlog2 hlog4pos hlog4
      (fun h => (Real.lt_log_iff_exp_lt (by positivity)).mpr h) hF3 hF2 hF5a hlR hF5b hlow
  · push Not at hcase
    have hmX : X < (m : ℝ) := by
      have : Real.log X < Real.log m := by linarith
      exact (Real.log_lt_log_iff (by linarith) (by linarith)).mp this
    have hlog20 : 1 < Real.log 20 := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]
      have := Real.exp_one_lt_d9
      norm_num at this ⊢
      linarith
    have hA20 : (A : ℝ) ≤ 20 * m := A_le_real hcase hℓ0 hlog20 (by linarith) hm0 hF3 (by
      intro h
      rw [← Real.log_mul (by norm_num) (by positivity)]
      exact Real.log_lt_log (by positivity) h)
    have hA20' : A ≤ 20 * m := by exact_mod_cast hA20
    have hpiA : (Nat.primeCounting A : ℝ) ≤ 40 * m / Real.log m := by
      have h1 : Nat.primeCounting A ≤ Nat.primeCounting (20 * m) :=
        Nat.monotone_primeCounting hA20'
      have h2 := hX (20 * m) (by push_cast; linarith)
      have hlog20m : Real.log m < Real.log ((20 * m : ℕ) : ℝ) := by
        push_cast
        rw [Real.log_mul (by norm_num) (by positivity)]
        linarith
      have h3 : 2 * ((20 * m : ℕ) : ℝ) / Real.log ((20 * m : ℕ) : ℝ) ≤ 40 * m / Real.log m := by
        have hpos : (0 : ℝ) < Real.log ((20 * m : ℕ) : ℝ) := hℓ0.trans hlog20m
        rw [div_le_div_iff₀ hpos hℓ0]
        push_cast
        have h40 : (0 : ℝ) ≤ 40 * m := by positivity
        have := mul_le_mul_of_nonneg_left hlog20m.le h40
        push_cast at this
        linarith
      calc (Nat.primeCounting A : ℝ) ≤ Nat.primeCounting (20 * m) := by exact_mod_cast h1
        _ ≤ _ := h2
        _ ≤ _ := h3
    have h800 := large_case_real hcase hℓ0 hL0 hm0 hpiA hF4
    have hexp : (a : ℝ) + 1 < m * Real.exp 800 := by
      have := Real.exp_lt_exp.mpr h800
      rw [Real.exp_log (by positivity), Real.exp_add, Real.exp_log (by positivity)] at this
      exact this
    have he : 0 < Real.exp 800 := Real.exp_pos _
    have h1e : (0 : ℝ) < 1 + Real.exp 800 := by positivity
    have hkey : Real.exp 800 * m < a := by
      rw [hnam] at hF6
      have e : (1 - 1 / (1 + Real.exp 800)) = Real.exp 800 / (1 + Real.exp 800) := by
        field_simp; ring
      rw [e, div_mul_eq_mul_div, div_lt_iff₀ h1e] at hF6
      linarith
    linarith

lemma two_pow_length_le {l : List ℕ} (h : ∀ a ∈ l, 1 < a) :
    2 ^ l.length ≤ (l.map Nat.factorial).prod := by
  induction l with
  | nil => simp
  | cons b t ih =>
    rw [List.length_cons, pow_succ, List.map_cons, List.prod_cons, mul_comm (2 ^ t.length) 2]
    exact Nat.mul_le_mul ((Nat.succ_le_of_lt (h b (by simp))).trans (Nat.self_le_factorial b))
      (ih fun a ha => h a (List.mem_cons_of_mem _ ha))

theorem finite_of_naturalInequality_half {K : ℕ} (hK : 0 < K)
    (hab : NaturalInequalityAt (1 / 2) (K : ℝ)) : FC.Erdos373.S.Finite := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (eventually_not_sol hK hab)
  have hmem : ∀ n l, (n, l) ∈ FC.Erdos373.S → n < N ∧ (∀ a ∈ l, a < N) ∧ l.length ≤ N ! := by
    intro n l h
    have hn : n < N := by
      by_contra hcon
      push Not at hcon
      obtain ⟨a, A, hsol⟩ := sol_of_mem h
      exact hN n hcon a A hsol
    obtain ⟨hfac, hsort, hhead, hgt⟩ := h
    refine ⟨hn, ?_, ?_⟩
    · intro a ha
      have : a ≤ l.headI := by
        cases l with
        | nil => simp at ha
        | cons b t =>
          simp only [List.headI_cons]
          rcases List.mem_cons.mp ha with rfl | ha
          · exact le_rfl
          · exact (List.pairwise_cons.mp hsort).1 a ha
      omega
    · have h1 := two_pow_length_le hgt
      rw [← hfac] at h1
      have h2 : l.length < 2 ^ l.length := Nat.lt_two_pow_self
      have h3 : n ! ≤ N ! := Nat.factorial_le hn.le
      omega
  refine Set.Finite.subset ((Set.finite_Iio N).prod
    ((List.finite_length_le (Fin N) (N !)).image (List.map Fin.val))) ?_
  rintro ⟨n, l⟩ h
  obtain ⟨hn, hl, hlen⟩ := hmem n l h
  refine ⟨hn, ⟨l.pmap (fun a ha => (⟨a, ha⟩ : Fin N)) hl, ?_, ?_⟩⟩
  · simpa [List.length_pmap] using hlen
  · simp [List.map_pmap]

end Erdos373FromAbc

namespace Erdos373Bridge

open AbcInequalityRationals AbcInequalityRationals.AbcStatement Erdos373FromAbc

/-- Pairwise coprimality of `{a, b, c}` with `a + b = c`, `0 < a` gives `a.Coprime b`. -/
theorem coprime_of_pairwise {a b c : ℕ} (ha : 0 < a)
    (hp : ({a, b, c} : Set ℕ).Pairwise Nat.Coprime) (habc : a + b = c) : a.Coprime b := by
  by_cases hab : a = b
  · subst hab
    have hac : a ≠ c := by omega
    have h1 : a.Coprime c := hp (by simp) (by simp) hac
    have h2 : a = 1 := Nat.Coprime.eq_one_of_dvd h1 ⟨2, by omega⟩
    rw [h2]
    exact Nat.coprime_one_left _
  · exact hp (by simp) (by simp) hab

theorem one_le_radical (n : ℕ) : (1 : ℝ) ≤ (FC.ABC.radical n : ℝ) := by
  exact_mod_cast naturalRadical_pos n

private theorem lt_constant_mul_of_step {ε : ℝ} {n T : ℕ}
    (hn : 1 / ((n : ℝ) + 1) < ε)
    (hstep : NaturalInequalityAt (1 / ((n : ℝ) + 1)) (T : ℕ)) :
    ∀ (a b c : ℕ), 0 < a → 0 < b → 0 < c → ({a, b, c} : Set ℕ).Pairwise Nat.Coprime → a + b = c →
      (c : ℝ) < ((T : ℝ) + 1) * (FC.ABC.radical (a * b * c) : ℝ) ^ (1 + ε) := by
  intro a b c ha hb _ hp habc
  have hcop := coprime_of_pairwise ha hp habc
  have h1 := hstep a b c ha hb hcop habc
  rw [naturalRadical_eq_fc_radical] at h1
  have hr := one_le_radical (a * b * c)
  generalize (FC.ABC.radical (a * b * c) : ℝ) = r at *
  have hr0 : 0 < r := by linarith
  have hpos : 0 < r ^ (1 + ε) := Real.rpow_pos_of_pos hr0 _
  have hle : r ^ (1 + 1 / ((n : ℝ) + 1)) ≤ r ^ (1 + ε) :=
    Real.rpow_le_rpow_of_exponent_le hr (by linarith)
  have hK0 : (0 : ℝ) ≤ (T : ℝ) := Nat.cast_nonneg T
  calc (c : ℝ) ≤ (T : ℝ) * r ^ (1 + 1 / ((n : ℝ) + 1)) := h1
    _ ≤ (T : ℝ) * r ^ (1 + ε) := mul_le_mul_of_nonneg_left hle hK0
    _ < ((T : ℝ) + 1) * r ^ (1 + ε) := by linarith

/-- A. The published statement `AbcInequalityRationals.Statement` implies
`ABC.abc.variants.lt_constant_mul`. -/
theorem fc_lt_constant_mul_of_abcInequalityRationals (h : AbcInequalityRationals.Statement) :
    FC.ABC.lt_constant_mul_statement := by
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  exact ⟨((tower 3 (12 * n + 90) : ℕ) : ℝ) + 1,
    @lt_constant_mul_of_step ε n (tower 3 (12 * n + 90)) hn (h n)⟩

/-- B. The published statement `AbcInequalityRationals.Statement` implies `ABC.abc`. -/
theorem fc_abc_of_abcInequalityRationals (h : AbcInequalityRationals.Statement) :
    FC.ABC.abc_statement := by
  intro ε hε
  obtain ⟨K, hK⟩ := fc_lt_constant_mul_of_abcInequalityRationals h (ε / 2) (by positivity)
  refine ((Set.finite_Iio ⌈K * (K ^ (2 / ε)) ^ (1 + ε / 2)⌉₊).prod
    ((Set.finite_Iio ⌈K * (K ^ (2 / ε)) ^ (1 + ε / 2)⌉₊).prod
      (Set.finite_Iio ⌈K * (K ^ (2 / ε)) ^ (1 + ε / 2)⌉₊))).subset ?_
  rintro ⟨a, b, c⟩ ⟨ha, hb, hc, hp, habc, hlt⟩
  have h2 := hK a b c ha hb hc hp habc
  have hr := one_le_radical (a * b * c)
  generalize (FC.ABC.radical (a * b * c) : ℝ) = r at *
  have hr0 : 0 < r := by linarith
  have hsplit : r ^ (1 + ε) = r ^ (1 + ε / 2) * r ^ (ε / 2) := by
    rw [← Real.rpow_add hr0]; ring_nf
  have hx : 0 < r ^ (1 + ε / 2) := Real.rpow_pos_of_pos hr0 _
  have hy : 0 < r ^ (ε / 2) := Real.rpow_pos_of_pos hr0 _
  have hKy : r ^ (ε / 2) < K := by
    have : r ^ (1 + ε / 2) * r ^ (ε / 2) < r ^ (1 + ε / 2) * K := by
      rw [← hsplit, mul_comm _ K]; linarith
    exact lt_of_mul_lt_mul_left this hx.le
  have hK0 : 0 < K := by linarith
  have hrK : r ≤ K ^ (2 / ε) := by
    have h3 : (r ^ (ε / 2)) ^ (2 / ε) ≤ K ^ (2 / ε) :=
      Real.rpow_le_rpow hy.le hKy.le (by positivity)
    rwa [← Real.rpow_mul hr0.le, show ε / 2 * (2 / ε) = 1 by field_simp, Real.rpow_one] at h3
  have hcB : (c : ℝ) < K * (K ^ (2 / ε)) ^ (1 + ε / 2) := by
    have : r ^ (1 + ε / 2) ≤ (K ^ (2 / ε)) ^ (1 + ε / 2) :=
      Real.rpow_le_rpow hr0.le hrK (by positivity)
    calc (c : ℝ) < K * r ^ (1 + ε / 2) := h2
      _ ≤ K * (K ^ (2 / ε)) ^ (1 + ε / 2) := mul_le_mul_of_nonneg_left this hK0.le
  have hcN : c < ⌈K * (K ^ (2 / ε)) ^ (1 + ε / 2)⌉₊ := by
    have : (c : ℝ) < (⌈K * (K ^ (2 / ε)) ^ (1 + ε / 2)⌉₊ : ℝ) :=
      lt_of_lt_of_le hcB (Nat.le_ceil _)
    exact_mod_cast this
  simp only [Set.mem_prod, Set.mem_Iio]
  omega

/-- C. The published statement `AbcInequalityRationals.Statement` implies `ABC.abc.variants.quality`. -/
theorem fc_quality_of_abcInequalityRationals (h : AbcInequalityRationals.Statement) :
    FC.ABC.quality_statement := by
  intro ε hε
  refine (fc_abc_of_abcInequalityRationals h ε hε).subset ?_
  rintro ⟨a, b, c⟩ ⟨ha, hb, hc, hp, habc, hq⟩
  refine ⟨ha, hb, hc, hp, habc, ?_⟩
  have hr := one_le_radical (a * b * c)
  unfold FC.ABC.quality at hq
  generalize (FC.ABC.radical (a * b * c) : ℝ) = r at *
  have hr0 : 0 < r := by linarith
  have hc0 : (0 : ℝ) < c := by exact_mod_cast hc
  rcases (Real.log_nonneg hr).eq_or_lt with h0 | h0
  · rw [← h0, div_zero] at hq
    linarith
  · have h1 : (1 + ε) * Real.log r < Real.log c := (lt_div_iff₀ h0).mp hq
    calc r ^ (1 + ε) = Real.exp (Real.log r * (1 + ε)) := Real.rpow_def_of_pos hr0 _
      _ < Real.exp (Real.log c) := Real.exp_lt_exp.mpr (by linarith)
      _ = c := Real.exp_log hc0

private theorem erdos373_of_at {n T : ℕ} (hn_eq : n = 1) (hTpos : 0 < T)
    (h1 : NaturalInequalityAt (1 / ((n : ℝ) + 1)) (T : ℕ)) :
    FC.Erdos373.erdos_373_statement := by
  subst hn_eq
  have hhalf : (1 : ℝ) / (((1 : ℕ) : ℝ) + 1) = 1 / 2 := by norm_num
  rw [hhalf] at h1
  exact finite_of_naturalInequality_half hTpos h1

/-- D. **Erdős Problem #373 (`Erdos373.erdos_373`) from `AbcInequalityRationals.Statement`**:
The published statement `AbcInequalityRationals.Statement` (at `n = 1`, giving `ε = 1 / 2` and
`K = tower 3 102`) unconditionally implies `FC.Erdos373.erdos_373_statement` (`FC.Erdos373.S.Finite`):
there are only finitely many nontrivial factorial-product solutions `n! = a₁! a₂! ⋯ a_k!` with
`n - 1 > a₁ ≥ a₂ ≥ ⋯ ≥ a_k ≥ 2`. -/
theorem fc_erdos373_of_abcInequalityRationals (h : AbcInequalityRationals.Statement) :
    FC.Erdos373.erdos_373_statement :=
  @erdos373_of_at 1 (tower 3 (12 * 1 + 90)) rfl (tower_succ_pos 2 (12 * 1 + 90)) (h 1)

end Erdos373Bridge

#print axioms Erdos373Bridge.fc_lt_constant_mul_of_abcInequalityRationals
#print axioms Erdos373Bridge.fc_abc_of_abcInequalityRationals
#print axioms Erdos373Bridge.fc_quality_of_abcInequalityRationals
#print axioms Erdos373Bridge.fc_erdos373_of_abcInequalityRationals
