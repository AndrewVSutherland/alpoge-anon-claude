import Mathlib
import P.SiegelModularVarieties.EtaleCoordinates.SymFderiv
import P.SiegelModularVarieties.ThetaSeriesAnalysis.SummableGtExp
import P.SiegelModularVarieties.ThetaSeriesAnalysis.DotProductMulVecDotProductCommEq

set_option autoImplicit false
noncomputable section
namespace SiegelModularVarieties.SequenceOfBlowupsCondition
open Matrix Complex Filter Topology SiegelModularVarieties.SequenceOfBlowupsCondition.SummableIntIffSummableNatAndNegTheory SiegelModularVarieties.SequenceOfBlowupsCondition.DiteEqRightMulVecTransposeTheory

variable {g : ℕ}

private def indexInProof_2 (n : Fin g → ℤ) : Fin g → ℂ := fun j => (n j : ℂ)

private def dualInProof (n : Fin g → ℤ) : (submoduleInProof_9 g × (Fin g → ℂ)) →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun e => 2 * Real.pi * I * (indexInProof_2 n ⬝ᵥ sym e.1 *ᵥ indexInProof_2 n / 2 + indexInProof_2 n ⬝ᵥ e.2)
      map_add' := fun e e' => by
        simp only [Prod.fst_add, Prod.snd_add, symIdentity_22, add_mulVec, dotProduct_add]
        ring
      map_smul' := fun c e => by
        simp only [Prod.smul_fst, Prod.smul_snd, symIdentity_27, smul_mulVec, dotProduct_smul,
          smul_eq_mul, RingHom.id_apply]
        ring }

private lemma dualEqIndex (n : Fin g → ℤ) (e : submoduleInProof_9 g × (Fin g → ℂ)) :
    dualInProof n e = 2 * Real.pi * I * (indexInProof_2 n ⬝ᵥ sym e.1 *ᵥ indexInProof_2 n / 2 + indexInProof_2 n ⬝ᵥ e.2) :=
  rfl

private def inrInProof_29 (y : nonUnitalSubalgebra g → ℂ) : Fin g → ℂ := fun j => -y (.inr j)

private def inlInProof_55 (y : nonUnitalSubalgebra g → ℂ) : Fin g → ℂ := fun j => y (.inl j)

private def inrSym (v : submoduleInProof_9 g) (y : nonUnitalSubalgebra g → ℂ) : ℂ :=
  ex (inrInProof_29 y ⬝ᵥ sym v *ᵥ inrInProof_29 y / 2 + inrInProof_29 y ⬝ᵥ inlInProof_55 y / 2)

private def dualInProof_14 (v : submoduleInProof_9 g) (y : nonUnitalSubalgebra g → ℂ) : Fin g → ℂ :=
  sym v *ᵥ inrInProof_29 y + inlInProof_55 y

private lemma analyticAtInProof_73 (k : matrixInProof_34 g) (q : submoduleInProof_9 g × (nonUnitalSubalgebra g → ℂ)) :
    AnalyticAt ℂ (fun p : submoduleInProof_9 g × (nonUnitalSubalgebra g → ℂ) => p.1 k) q :=
  ((ContinuousLinearMap.proj k).comp (ContinuousLinearMap.fst ℂ (submoduleInProof_9 g) (nonUnitalSubalgebra g → ℂ))).analyticAt q

private lemma analyticAtInProof_53 (k : nonUnitalSubalgebra g) (q : submoduleInProof_9 g × (nonUnitalSubalgebra g → ℂ)) :
    AnalyticAt ℂ (fun p : submoduleInProof_9 g × (nonUnitalSubalgebra g → ℂ) => p.2 k) q :=
  ((ContinuousLinearMap.proj k).comp (ContinuousLinearMap.snd ℂ (submoduleInProof_9 g) (nonUnitalSubalgebra g → ℂ))).analyticAt q

private lemma symGt_8 (i j : Fin g) (q : submoduleInProof_9 g × (nonUnitalSubalgebra g → ℂ)) :
    AnalyticAt ℂ (fun p : submoduleInProof_9 g × (nonUnitalSubalgebra g → ℂ) => sym p.1 i j) q := by
  by_cases h : i ≤ j
  · simp only [sym, of_apply, dite_eq_left h]
    exact analyticAtInProof_73 _ q
  · simp only [sym, of_apply, dite_eq_right h]
    exact analyticAtInProof_73 _ q

private lemma dualGt_3 (q : submoduleInProof_9 g × (nonUnitalSubalgebra g → ℂ)) :
    AnalyticAt ℂ (fun p : submoduleInProof_9 g × (nonUnitalSubalgebra g → ℂ) => dualInProof_14 p.1 p.2) q := by
  show AnalyticAt ℂ (fun p : submoduleInProof_9 g × (nonUnitalSubalgebra g → ℂ) => fun i => dualInProof_14 p.1 p.2 i) q
  refine AnalyticAt.pi fun i => ?_
  have h1 := fun j => symGt_8 i j q
  have h2 := fun k => analyticAtInProof_53 (g := g) k q
  simp only [dualInProof_14, Pi.add_apply, mulVec, dotProduct, inrInProof_29, inlInProof_55]
  fun_prop

private lemma inrSymGt (q : submoduleInProof_9 g × (nonUnitalSubalgebra g → ℂ)) :
    AnalyticAt ℂ (fun p : submoduleInProof_9 g × (nonUnitalSubalgebra g → ℂ) => inrSym p.1 p.2) q := by
  have h1 := fun i j => symGt_8 (g := g) i j q
  have h2 := fun k => analyticAtInProof_53 (g := g) k q
  simp only [inrSym, ex, mulVec, dotProduct, inrInProof_29, inlInProof_55]
  fun_prop


private lemma dualLeIndex (n : Fin g → ℤ) :
    ‖dualInProof n‖ ≤ 2 * Real.pi * ((g : ℝ) ^ 2 * ‖indexInProof_2 n‖ ^ 2 + g * ‖indexInProof_2 n‖) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun e => ?_
  rw [dualEqIndex]
  have hQ := (starLeNorm (indexInProof_2 n) (sym e.1 *ᵥ indexInProof_2 n)).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (symLeNorm e.1 (indexInProof_2 n))
      (norm_nonneg _)) (Nat.cast_nonneg g))
  have hL := starLeNorm (indexInProof_2 n) e.2
  have h1 : ‖e.1‖ ≤ ‖e‖ := norm_fst_le e
  have h2 : ‖e.2‖ ≤ ‖e‖ := norm_snd_le e
  have hN := norm_nonneg (indexInProof_2 n)
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have h1Impl : (g : ℝ) ^ 2 * ‖indexInProof_2 n‖ ^ 2 * ‖e.1‖ ≤ (g : ℝ) ^ 2 * ‖indexInProof_2 n‖ ^ 2 * ‖e‖ :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  have h2' : (g : ℝ) * ‖indexInProof_2 n‖ * ‖e.2‖ ≤ (g : ℝ) * ‖indexInProof_2 n‖ * ‖e‖ :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  have haddImpl : ‖indexInProof_2 n ⬝ᵥ sym e.1 *ᵥ indexInProof_2 n / 2 + indexInProof_2 n ⬝ᵥ e.2‖ ≤
      ‖indexInProof_2 n ⬝ᵥ sym e.1 *ᵥ indexInProof_2 n‖ / 2 + ‖indexInProof_2 n ⬝ᵥ e.2‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_div, Complex.norm_ofNat]
  have hnn : 0 ≤ ‖indexInProof_2 n ⬝ᵥ sym e.1 *ᵥ indexInProof_2 n‖ := norm_nonneg _
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_I, mul_one,
    Real.norm_of_nonneg Real.pi_pos.le]
  have hpi := Real.pi_pos
  nlinarith

private lemma indexIdentity_15 (A : Pt g) (n : Fin g → ℤ) :
    (indexInProof_2 n ⬝ᵥ A *ᵥ indexInProof_2 n).im = (fun j => (n j : ℝ)) ⬝ᵥ A.map im *ᵥ fun j => (n j : ℝ) := by
  simp [dotProduct, mulVec, indexInProof_2, Complex.im_sum, Complex.mul_im, Finset.mul_sum]

private lemma normEqIndex (n : Fin g → ℤ) : ‖(fun j => (n j : ℝ))‖ = ‖indexInProof_2 n‖ := by
  have h : ∀ j, ‖(n j : ℝ)‖ = ‖indexInProof_2 n j‖ := fun j => by simp [indexInProof_2]
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => ?_)
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => ?_)
  · rw [h j]
    exact norm_le_pi_norm (indexInProof_2 n) j
  · rw [← h j]
    exact norm_le_pi_norm (fun j => (n j : ℝ)) j

private lemma dualLeIndex_2 {v : submoduleInProof_9 g} {m : ℝ}
    (hm : ∀ x : Fin g → ℝ, m * ‖x‖ ^ 2 ≤ x ⬝ᵥ (sym v).map im *ᵥ x) (n : Fin g → ℤ) (z : Fin g → ℂ) :
    (dualInProof n (v, z)).re ≤ -(Real.pi * m * ‖indexInProof_2 n‖ ^ 2) + 2 * Real.pi * g * ‖z‖ * ‖indexInProof_2 n‖ := by
  have hreImpl : (dualInProof n (v, z)).re = -(Real.pi * (indexInProof_2 n ⬝ᵥ sym v *ᵥ indexInProof_2 n).im) -
      2 * Real.pi * (indexInProof_2 n ⬝ᵥ z).im := by
    rw [dualEqIndex]
    simp [Complex.mul_re, Complex.mul_im]
    ring
  have hQ := hm (fun j => (n j : ℝ))
  rw [normEqIndex, ← indexIdentity_15] at hQ
  have hL : -(indexInProof_2 n ⬝ᵥ z).im ≤ g * (‖indexInProof_2 n‖ * ‖z‖) :=
    (neg_le_abs _).trans ((Complex.abs_im_le_norm _).trans (starLeNorm _ _))
  have hpi := Real.pi_pos
  have h1 := mul_le_mul_of_nonneg_left hQ hpi.le
  have h2 := mul_le_mul_of_nonneg_left hL (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
  rw [hreImpl]
  nlinarith

private lemma dualIdentity_5 (v : submoduleInProof_9 g) (y η : nonUnitalSubalgebra g → ℂ) (s : ℂ) :
    dualInProof_14 v (y + s • η) = dualInProof_14 v y + s • dualInProof_14 v η := by
  have h1 : inrInProof_29 (y + s • η) = inrInProof_29 y + s • inrInProof_29 η := by
    ext j; simp only [inrInProof_29, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have h2 : inlInProof_55 (y + s • η) = inlInProof_55 y + s • inlInProof_55 η := by
    ext j; simp only [inlInProof_55, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  simp only [dualInProof_14, h1, h2, mulVec_add, mulVec_smul, smul_add]
  abel

private lemma inrSymEqExp (v : submoduleInProof_9 g) (y η : nonUnitalSubalgebra g → ℂ) (s : ℂ) :
    inrSym v (y + s • η) = exp (2 * Real.pi * I *
      ((inrInProof_29 y ⬝ᵥ sym v *ᵥ inrInProof_29 y / 2 + inrInProof_29 y ⬝ᵥ inlInProof_55 y / 2) +
        s * (inrInProof_29 η ⬝ᵥ sym v *ᵥ inrInProof_29 y +
          (inrInProof_29 η ⬝ᵥ inlInProof_55 y + inrInProof_29 y ⬝ᵥ inlInProof_55 η) / 2) +
        s ^ 2 * (inrInProof_29 η ⬝ᵥ sym v *ᵥ inrInProof_29 η / 2 + inrInProof_29 η ⬝ᵥ inlInProof_55 η / 2))) := by
  have h1 : inrInProof_29 (y + s • η) = inrInProof_29 y + s • inrInProof_29 η := by
    ext j; simp only [inrInProof_29, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have h2 : inlInProof_55 (y + s • η) = inlInProof_55 y + s • inlInProof_55 η := by
    ext j; simp only [inlInProof_55, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hc := dotProductMulVecDotProductCommEq (symIsSymm_2 v) (inrInProof_29 y) (inrInProof_29 η)
  rw [inrSym, ex, h1, h2]
  congr 1
  simp only [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
    dotProduct_smul, smul_eq_mul]
  rw [hc]
  ring

private lemma matrixEqInr_7 (η X : nonUnitalSubalgebra g → ℂ) :
    η ⬝ᵥ Matrix.J (Fin g) ℂ *ᵥ X = (fun j => η (.inr j)) ⬝ᵥ (fun j => X (.inl j)) -
      (fun j => η (.inl j)) ⬝ᵥ (fun j => X (.inr j)) := by
  simp only [Matrix.J, dotProduct, Fintype.sum_sum_type, fromBlocks_mulVec, Sum.elim_inl, Sum.elim_inr,
    zero_mulVec, neg_mulVec, one_mulVec, Pi.neg_apply, zero_add, add_zero,
    Function.comp_apply, mul_neg, Finset.sum_neg_distrib]
  ring
private lemma symEqInrSym_3 (v : submoduleInProof_9 g) (y : nonUnitalSubalgebra g → ℂ) (n : Fin g → ℤ) :
    endInProof_6 (sym v) y n = inrSym v y * exp (dualInProof n (v, dualInProof_14 v y)) := by
  have hs := symIsSymm_2 v
  have e1 : inrInProof_29 y = fun j => -y (.inr j) := rfl
  have e2 : inlInProof_55 y = fun j => y (.inl j) := rfl
  have e3Impl : indexInProof_2 n = fun j => (n j : ℂ) := rfl
  simp only [endInProof_6, inrSym, dualEqIndex, dualInProof_14, ex, e1, e2, e3Impl]
  rw [← Complex.exp_add]
  congr 1
  have key : ∀ u w : Fin g → ℂ, u ⬝ᵥ sym v *ᵥ w = w ⬝ᵥ sym v *ᵥ u := fun u w => by
    rw [dotProduct_mulVec, ← mulVec_transpose, hs.eq, dotProduct_comm]
  set a : Fin g → ℂ := fun j => -y (.inr j)
  set b : Fin g → ℂ := fun j => y (.inl j)
  set m : Fin g → ℂ := fun j => (n j : ℂ)
  have hu : (fun j => (n j : ℂ) - y (.inr j)) = m + a := by
    ext j; simp [m, a, sub_eq_add_neg]
  have hy : (fun j => y (.inr j)) = -a := by ext j; simp [a]
  rw [hu, hy, key (m + a) (m + a)]
  simp only [dotProduct_add, add_dotProduct, mulVec_add, neg_dotProduct]
  rw [key a m]
  ring

private lemma symEqInrSym_2 (v : submoduleInProof_9 g) (y : nonUnitalSubalgebra g → ℂ) :
    intermediateFieldInProof_2 (sym v) y = inrSym v y * ∑' n, exp (dualInProof n (v, dualInProof_14 v y)) := by
  simp only [intermediateFieldInProof_2, symEqInrSym_3, tsum_mul_left]

private lemma indexGt {v : submoduleInProof_9 g} (hvImpl : v ∈ submoduleInProof_11 g) (z : Fin g → ℂ) :
    ∃ r > 0, Summable fun n : Fin g → ℤ =>
      (1 + ‖indexInProof_2 n‖) * Real.exp ((dualInProof n (v, z)).re + r * ‖dualInProof n‖) := by
  obtain ⟨-, hY⟩ : sym v ∈ pNeEval g := hvImpl
  obtain ⟨m, hm, hMBound_7⟩ := normBoundInProof_35 hY
  set r : ℝ := m / (4 * ((g : ℝ) ^ 2 + 1)) with hr
  have hr0 : 0 < r := by positivity
  have hrgImpl : r * (g : ℝ) ^ 2 ≤ m / 4 := by
    rw [hr, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg (g : ℝ)]
  set D : ℝ := 2 * Real.pi * g * (‖z‖ + r) with hD
  set c : ℝ := 1 / ((g : ℝ) + 1) with hc
  have hc0 : 0 < c := by positivity
  have hcg : c * g ≤ 1 := by
    rw [hc, div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]
    linarith
  set K : ℝ := (D + 2) ^ 2 / (2 * Real.pi * m) with hK
  have hpi := Real.pi_pos
  refine ⟨r, hr0, ((prodGt_26 (fun x => (Real.exp_pos _).le)
    (summableGtExp_5 hc0) g).mul_left (Real.exp K)).of_nonneg_of_le
      (fun n => by positivity) fun n => ?_⟩
  have inlInr : 0 ≤ ‖indexInProof_2 n‖ := norm_nonneg _
  have hnorm := dualLeIndex n
  have hreImpl := dualLeIndex_2 hMBound_7 n z
  have hsum : c * ∑ j, |(n j : ℝ)| ≤ ‖indexInProof_2 n‖ := by
    have hs1 : ∑ j, |(n j : ℝ)| ≤ g * ‖indexInProof_2 n‖ :=
      calc ∑ j, |(n j : ℝ)| ≤ ∑ _j : Fin g, ‖indexInProof_2 n‖ := Finset.sum_le_sum fun j _ => by
            have hj : |(n j : ℝ)| = ‖indexInProof_2 n j‖ := by simp [indexInProof_2]
            rw [hj]
            exact norm_le_pi_norm (indexInProof_2 n) j
        _ = g * ‖indexInProof_2 n‖ := by simp
    nlinarith [mul_le_mul_of_nonneg_left hs1 hc0.le, mul_le_mul_of_nonneg_right hcg inlInr]
  have hprodImpl : ∏ j, Real.exp (-(c * |(n j : ℝ)|)) = Real.exp (-(c * ∑ j, |(n j : ℝ)|)) := by
    rw [← Real.exp_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
  rw [hprodImpl, ← Real.exp_add]
  have h1 := mul_le_mul_of_nonneg_left hnorm hr0.le
  have h2 : 2 * Real.pi * (r * (g : ℝ) ^ 2) * ‖indexInProof_2 n‖ ^ 2 ≤
      2 * Real.pi * (m / 4) * ‖indexInProof_2 n‖ ^ 2 := by gcongr
  have hsq : -(Real.pi * m / 2) * ‖indexInProof_2 n‖ ^ 2 + (D + 2) * ‖indexInProof_2 n‖ ≤ K := by
    rw [← sub_nonneg]
    have h : K - (-(Real.pi * m / 2) * ‖indexInProof_2 n‖ ^ 2 + (D + 2) * ‖indexInProof_2 n‖) =
        (Real.pi * m * ‖indexInProof_2 n‖ - (D + 2)) ^ 2 / (2 * Real.pi * m) := by
      rw [hK]
      field_simp
      ring
    rw [h]
    positivity
  calc (1 + ‖indexInProof_2 n‖) * Real.exp ((dualInProof n (v, z)).re + r * ‖dualInProof n‖)
      ≤ Real.exp ‖indexInProof_2 n‖ * Real.exp ((dualInProof n (v, z)).re + r * ‖dualInProof n‖) := by
        gcongr
        linarith [Real.add_one_le_exp ‖indexInProof_2 n‖]
    _ = Real.exp (‖indexInProof_2 n‖ + ((dualInProof n (v, z)).re + r * ‖dualInProof n‖)) :=
        (Real.exp_add _ _).symm
    _ ≤ Real.exp (K + -(c * ∑ j, |(n j : ℝ)|)) := by
        refine Real.exp_le_exp.mpr ?_
        rw [hD] at hsq
        nlinarith

private lemma summableGtExp_29 {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {c : ι → ℂ} {ℓ : ι → E →L[ℂ] ℂ} {e e' : E} {r : ℝ}
    (hs : Summable fun n => ‖c n‖ * Real.exp ((ℓ n e).re + r * ‖ℓ n‖)) (he : e' ∈ Metric.ball e r) :
    Summable fun n => c n * exp (ℓ n e') := by
  refine Summable.of_norm_bounded hs fun n => ?_
  rw [norm_mul, Complex.norm_exp]
  gcongr
  have h1 : (ℓ n e').re = (ℓ n e).re + (ℓ n (e' - e)).re := by simp [map_sub]
  have h2 : (ℓ n (e' - e)).re ≤ ‖ℓ n‖ * ‖e' - e‖ :=
    (re_le_norm _).trans ((ℓ n).le_opNorm _)
  have h3 : ‖e' - e‖ < r := by rwa [← dist_eq_norm]
  nlinarith [norm_nonneg (ℓ n), norm_nonneg (e' - e)]

private lemma symEqInrSym (v : submoduleInProof_9 g) (y : nonUnitalSubalgebra g → ℂ) (j : Fin g)
    (h1 : Summable fun n => exp (dualInProof n (v, dualInProof_14 v y)))
    (h2 : Summable fun n => indexInProof_2 n j * exp (dualInProof n (v, dualInProof_14 v y))) :
    inrSubmodule (sym v) y j = inrSym v y * (∑' n, indexInProof_2 n j * exp (dualInProof n (v, dualInProof_14 v y)) +
      inrInProof_29 y j * ∑' n, exp (dualInProof n (v, dualInProof_14 v y))) := by
  have htermImpl : ∀ n : Fin g → ℤ, ((n j : ℂ) - y (.inr j)) * endInProof_6 (sym v) y n =
      inrSym v y * (indexInProof_2 n j * exp (dualInProof n (v, dualInProof_14 v y)) +
        inrInProof_29 y j * exp (dualInProof n (v, dualInProof_14 v y))) := by
    intro n
    rw [symEqInrSym_3]
    simp only [indexInProof_2, inrInProof_29]
    ring
  show ∑' n : Fin g → ℤ, ((n j : ℂ) - y (.inr j)) * endInProof_6 (sym v) y n = _
  simp_rw [htermImpl]
  rw [tsum_mul_left, h2.tsum_add (h1.mul_left _), tsum_mul_left]

private lemma inrNegDotProductGt (τ : Pt g) (y : nonUnitalSubalgebra g → ℚ) : polynomialMvPolynomial τ y = intermediateFieldInProof_2 τ fun i => (y i : ℂ) := by
  simp only [polynomialMvPolynomial, intermediateFieldInProof_2, endInProof_6]
  congr 1
  ext n
  congr 1
  have hu : (fun j => (n j : ℂ) + -((y (.inr j) : ℚ) : ℂ)) = fun j => (n j : ℂ) - ((y (.inr j) : ℚ) : ℂ) := by
    ext j; ring
  have ha : (fun j => -((y (.inr j) : ℚ) : ℂ)) = -fun j => ((y (.inr j) : ℚ) : ℂ) := rfl
  rw [hu, ha, neg_dotProduct]
  ring

private lemma symGt_3 (hM : NormedAddCommGroupNormedSpace_7) {v : submoduleInProof_9 g} (hvImpl : v ∈ submoduleInProof_11 g) (y : nonUnitalSubalgebra g → ℂ) :
    AnalyticAt ℂ (fun p : submoduleInProof_9 g × (nonUnitalSubalgebra g → ℂ) => intermediateFieldInProof_2 (sym p.1) p.2) (v, y) := by
  obtain ⟨r, hr, hs⟩ := indexGt hvImpl (dualInProof_14 v y)
  have hs1 : Summable fun n : Fin g → ℤ =>
      ‖(1 : ℂ)‖ * Real.exp ((dualInProof n (v, dualInProof_14 v y)).re + r * ‖dualInProof n‖) :=
    hs.of_nonneg_of_le (fun n => by positivity) fun n => by
      rw [norm_one]
      gcongr
      linarith [norm_nonneg (indexInProof_2 n)]
  have hG := (hM (submoduleInProof_9 g × (Fin g → ℂ)) (Fin g → ℤ) (fun _ => (1 : ℂ)) dualInProof
    (v, dualInProof_14 v y) r hr hs1).1
  have hcomp : AnalyticAt ℂ (fun p : submoduleInProof_9 g × (nonUnitalSubalgebra g → ℂ) => (p.1, dualInProof_14 p.1 p.2)) (v, y) :=
    analyticAt_fst.prod (dualGt_3 _)
  refine ((inrSymGt (v, y)).mul (hG.comp_of_eq hcomp rfl)).congr
    (Eventually.of_forall fun p => ?_)
  show inrSym p.1 p.2 * ∑' n, 1 * exp (dualInProof n (p.1, dualInProof_14 p.1 p.2)) =
    intermediateFieldInProof_2 (sym p.1) p.2
  rw [symEqInrSym_2]
  simp only [one_mul]

private lemma symGt_6 (hM : NormedAddCommGroupNormedSpace_7) {v : submoduleInProof_9 g} (hvImpl : v ∈ submoduleInProof_11 g) (y : nonUnitalSubalgebra g → ℂ) (j : Fin g) :
    AnalyticAt ℂ (fun p : submoduleInProof_9 g × (nonUnitalSubalgebra g → ℂ) => inrSubmodule (sym p.1) p.2 j) (v, y) := by
  obtain ⟨r, hr, hs⟩ := indexGt hvImpl (dualInProof_14 v y)
  have hs1 : Summable fun n : Fin g → ℤ =>
      ‖(1 : ℂ)‖ * Real.exp ((dualInProof n (v, dualInProof_14 v y)).re + r * ‖dualInProof n‖) :=
    hs.of_nonneg_of_le (fun n => by positivity) fun n => by
      rw [norm_one]
      gcongr
      linarith [norm_nonneg (indexInProof_2 n)]
  have hsj : Summable fun n : Fin g → ℤ =>
      ‖indexInProof_2 n j‖ * Real.exp ((dualInProof n (v, dualInProof_14 v y)).re + r * ‖dualInProof n‖) :=
    hs.of_nonneg_of_le (fun n => by positivity) fun n => by
      gcongr
      linarith [norm_le_pi_norm (indexInProof_2 n) j]
  have hG := (hM (submoduleInProof_9 g × (Fin g → ℂ)) (Fin g → ℤ) (fun _ => (1 : ℂ)) dualInProof
    (v, dualInProof_14 v y) r hr hs1).1
  have hH := (hM (submoduleInProof_9 g × (Fin g → ℂ)) (Fin g → ℤ) (fun n => indexInProof_2 n j) dualInProof
    (v, dualInProof_14 v y) r hr hsj).1
  have hcomp : AnalyticAt ℂ (fun p : submoduleInProof_9 g × (nonUnitalSubalgebra g → ℂ) => (p.1, dualInProof_14 p.1 p.2)) (v, y) :=
    analyticAt_fst.prod (dualGt_3 _)
  have hu : AnalyticAt ℂ (fun p : submoduleInProof_9 g × (nonUnitalSubalgebra g → ℂ) => inrInProof_29 p.2 j) (v, y) :=
    (analyticAtInProof_53 _ (v, y)).neg
  refine ((inrSymGt (v, y)).mul ((hH.comp_of_eq hcomp rfl).add
    (hu.mul (hG.comp_of_eq hcomp rfl)))).congr ?_
  have hball : ∀ᶠ p in 𝓝 (v, y), (p.1, dualInProof_14 p.1 p.2) ∈ Metric.ball (v, dualInProof_14 v y) r :=
    hcomp.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ hr)
  filter_upwards [hball] with p hp
  rw [symEqInrSym p.1 p.2 j (by simpa using summableGtExp_29 hs1 hp) (summableGtExp_29 hsj hp)]
  simp only [Pi.mul_apply, Pi.add_apply, Function.comp_apply, one_mul]

private lemma fderivEqMatrix_5 (hM : NormedAddCommGroupNormedSpace_7) {v : submoduleInProof_9 g} (hvImpl : v ∈ submoduleInProof_11 g) (y : nonUnitalSubalgebra g → ℂ) (η : nonUnitalSubalgebra g → ℂ) :
    fderiv ℂ (intermediateFieldInProof_2 (sym v)) y η = -(2 * Real.pi * I) * (η ⬝ᵥ Matrix.J (Fin g) ℂ *ᵥ
      (fromRows (sym v) (1 : Pt g) *ᵥ inrSubmodule (sym v) y + (intermediateFieldInProof_2 (sym v) y / 2) • y)) := by
  have hτ := symIsSymm_2 v
  obtain ⟨r, hr, hs⟩ := indexGt hvImpl (dualInProof_14 v y)
  set e0 : submoduleInProof_9 g × (Fin g → ℂ) := (v, dualInProof_14 v y) with he0
  have hs1 : Summable fun n : Fin g → ℤ =>
      ‖(fun _ => (1 : ℂ)) n‖ * Real.exp ((dualInProof n e0).re + r * ‖dualInProof n‖) := by
    refine hs.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
    rw [norm_one]
    gcongr
    linarith [norm_nonneg (indexInProof_2 n)]
  obtain ⟨hA, hD⟩ := hM (submoduleInProof_9 g × (Fin g → ℂ)) (Fin g → ℤ) (fun _ => 1) dualInProof e0 r hr hs1
  simp only [one_mul] at hA hD
  set G : submoduleInProof_9 g × (Fin g → ℂ) → ℂ := fun e => ∑' n, exp (dualInProof n e) with hG
  have hsj : ∀ j, Summable fun n => indexInProof_2 n j * exp (dualInProof n e0) := fun j =>
    summableGtExp_29 (c := fun n => indexInProof_2 n j) (hs.of_nonneg_of_le (fun n => by positivity)
      (fun n => by gcongr; exact (norm_le_pi_norm (indexInProof_2 n) j).trans (le_add_of_nonneg_left zero_le_one)))
      (Metric.mem_ball_self hr)
  have hs0 : Summable fun n => exp (dualInProof n e0) := by
    simpa using summableGtExp_29 hs1 (Metric.mem_ball_self hr)
  set S : Fin g → ℂ := fun j => ∑' n, indexInProof_2 n j * exp (dualInProof n e0) with hS
  set P := inrSym v y with hP
  have hW : inrSubmodule (sym v) y = P • (S + G e0 • inrInProof_29 y) := by
    ext j
    rw [symEqInrSym v y j hs0 (hsj j)]
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, hS, hG]
    ring
  have hT : intermediateFieldInProof_2 (sym v) y = P * G e0 := symEqInrSym_2 v y
  set w : submoduleInProof_9 g × (Fin g → ℂ) := (0, dualInProof_14 v η) with hw
  have hDw : fderiv ℂ G e0 w = 2 * Real.pi * I * (dualInProof_14 v η ⬝ᵥ S) := by
    refine (hD w).unique ?_
    have hsum := (hasSum_sum fun j (_ : j ∈ Finset.univ) =>
      ((hsj j).hasSum.mul_left (dualInProof_14 v η j))).mul_left (2 * Real.pi * I)
    convert hsum using 1
    swap
    · simp only [dotProduct, hS]
    funext n
    rw [dualEqIndex, hw, symEqZero_3, zero_mulVec, dotProduct_zero, zero_div, zero_add, dotProduct,
      Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [indexInProof_2]
    ring
  have hdiff : DifferentiableAt ℂ (intermediateFieldInProof_2 (sym v)) y := by
    have h := (symGt_3 hM hvImpl y).differentiableAt
    have hc : DifferentiableAt ℂ (fun y' : nonUnitalSubalgebra g → ℂ => ((v, y') : submoduleInProof_9 g × (nonUnitalSubalgebra g → ℂ))) y := by fun_prop
    exact h.comp y hc
  have hLogBound_36 : HasDerivAt (fun s : ℂ => y + s • η) η 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const η).const_add y
  have h1 : HasDerivAt (fun s : ℂ => intermediateFieldInProof_2 (sym v) (y + s • η)) (fderiv ℂ (intermediateFieldInProof_2 (sym v)) y η) 0 :=
    hdiff.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℂ) hLogBound_36 (by simp)
  set LatticeSubmoduleCondition := inrInProof_29 y ⬝ᵥ sym v *ᵥ inrInProof_29 y / 2 + inrInProof_29 y ⬝ᵥ inlInProof_55 y / 2 with hAevalGtElim
  set IsNoetherianRingIsAlgebraicCondition := inrInProof_29 η ⬝ᵥ sym v *ᵥ inrInProof_29 y +
    (inrInProof_29 η ⬝ᵥ inlInProof_55 y + inrInProof_29 y ⬝ᵥ inlInProof_55 η) / 2 with hQ1Impl
  set valuationSubringInProof_4 := inrInProof_29 η ⬝ᵥ sym v *ᵥ inrInProof_29 η / 2 + inrInProof_29 η ⬝ᵥ inlInProof_55 η / 2 with hQ2Impl
  have hfunImpl : (fun s : ℂ => intermediateFieldInProof_2 (sym v) (y + s • η)) =
      fun s => exp (2 * Real.pi * I * (LatticeSubmoduleCondition + s * IsNoetherianRingIsAlgebraicCondition + s ^ 2 * valuationSubringInProof_4)) * G (e0 + s • w) := by
    funext s
    rw [symEqInrSym_2, inrSymEqExp, dualIdentity_5]
    simp only [he0, hw, Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero, hG]
    rfl
  have hE : HasDerivAt (fun s : ℂ => exp (2 * Real.pi * I * (LatticeSubmoduleCondition + s * IsNoetherianRingIsAlgebraicCondition + s ^ 2 * valuationSubringInProof_4)))
      (exp (2 * Real.pi * I * LatticeSubmoduleCondition) * (2 * Real.pi * I * IsNoetherianRingIsAlgebraicCondition)) 0 := by
    have hq : HasDerivAt (fun s : ℂ => 2 * Real.pi * I * (LatticeSubmoduleCondition + s * IsNoetherianRingIsAlgebraicCondition + s ^ 2 * valuationSubringInProof_4))
        (2 * Real.pi * I * IsNoetherianRingIsAlgebraicCondition) 0 := by
      have := ((((hasDerivAt_id (0 : ℂ)).mul_const IsNoetherianRingIsAlgebraicCondition).add
        ((hasDerivAt_pow 2 (0 : ℂ)).mul_const valuationSubringInProof_4)).const_add LatticeSubmoduleCondition).const_mul (2 * Real.pi * I)
      convert this using 1
      · funext s; simp only [id, Pi.add_apply]; ring
      · simp
    convert hq.cexp using 1
    simp
  have hHasDerivAtEqBy_2 : HasDerivAt (fun s : ℂ => e0 + s • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const w).const_add e0
  have subgroupInProof_125 : HasDerivAt (fun s : ℂ => G (e0 + s • w)) (fderiv ℂ G e0 w) 0 :=
    hA.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℂ) hHasDerivAtEqBy_2 (by simp)
  have h2 : HasDerivAt (fun s : ℂ => exp (2 * Real.pi * I * (LatticeSubmoduleCondition + s * IsNoetherianRingIsAlgebraicCondition + s ^ 2 * valuationSubringInProof_4)) * G (e0 + s • w))
      (exp (2 * Real.pi * I * LatticeSubmoduleCondition) * (2 * Real.pi * I * IsNoetherianRingIsAlgebraicCondition) * G e0 +
        exp (2 * Real.pi * I * LatticeSubmoduleCondition) * fderiv ℂ G e0 w) 0 := by
    convert hE.mul subgroupInProof_125 using 1
    simp
  rw [← hfunImpl] at h2
  rw [h1.unique h2, hDw, hW, hT]
  have hPQ : exp (2 * Real.pi * I * LatticeSubmoduleCondition) = P := rfl
  rw [hPQ, matrixEqInr_7]
  have e1 : (fun j => η (Sum.inr j)) = -inrInProof_29 η := by ext j; simp [inrInProof_29]
  have e2 : (fun j => η (Sum.inl j)) = inlInProof_55 η := rfl
  have e3Impl : ∀ (V : Fin g → ℂ) (c : ℂ), (fun j => (fromRows (sym v) (1 : Pt g) *ᵥ V + c • y) (Sum.inl j)) =
      sym v *ᵥ V + c • inlInProof_55 y := by
    intro V c; ext j; simp [fromRows_mulVec, inlInProof_55]
  have e4 : ∀ (V : Fin g → ℂ) (c : ℂ), (fun j => (fromRows (sym v) (1 : Pt g) *ᵥ V + c • y) (Sum.inr j)) =
      V - c • inrInProof_29 y := by
    intro V c; ext j; simp [fromRows_mulVec, inrInProof_29, sub_eq_add_neg]
  rw [e1, e2, e3Impl, e4, hQ1Impl]
  have k1Impl : (sym v *ᵥ inrInProof_29 η) ⬝ᵥ S = inrInProof_29 η ⬝ᵥ sym v *ᵥ S := by
    rw [dotProduct_comm, dotProductMulVecDotProductCommEq hτ]
  have k2Impl : inrInProof_29 y ⬝ᵥ inlInProof_55 η = inlInProof_55 η ⬝ᵥ inrInProof_29 y := dotProduct_comm _ _
  simp only [dualInProof_14, add_dotProduct, dotProduct_add, dotProduct_sub, neg_dotProduct, dotProduct_smul,
    mulVec_add, mulVec_smul, smul_eq_mul, k1Impl, k2Impl]
  ring

private lemma symDistinct_4 {v : submoduleInProof_9 g} (hvImpl : v ∈ submoduleInProof_11 g) (y : nonUnitalSubalgebra g → ℂ) (t : Fin g → ℂ) :
    ∃ κ : ℂ, κ ≠ 0 ∧
      inrSubmodule (sym v) (y + fromRows (sym v) (1 : Pt g) *ᵥ t) = κ • (inrSubmodule (sym v) y - intermediateFieldInProof_2 (sym v) y • t) := by
  obtain ⟨r, hr, hS⟩ := indexGt hvImpl (dualInProof_14 v y)
  have hle : ∀ (c : (Fin g → ℤ) → ℂ), (∀ n, ‖c n‖ ≤ 1 + ‖indexInProof_2 n‖) →
      Summable fun n => c n * exp (dualInProof n (v, dualInProof_14 v y)) := fun c hc =>
    summableGtExp_29 (hS.of_nonneg_of_le (fun n => by positivity)
      (fun n => mul_le_mul_of_nonneg_right (hc n) (Real.exp_pos _).le)) (Metric.mem_ball_self hr)
  have h1 : Summable fun n => exp (dualInProof n (v, dualInProof_14 v y)) := by
    simpa using hle (fun _ => 1) (fun n => by simp)
  have h2 : ∀ j, Summable fun n => indexInProof_2 n j * exp (dualInProof n (v, dualInProof_14 v y)) := fun j =>
    hle (fun n => indexInProof_2 n j) (fun n => (norm_le_pi_norm (indexInProof_2 n) j).trans (le_add_of_nonneg_left zero_le_one))
  have s1 : Summable fun n => endInProof_6 (sym v) y n := by
    simp_rw [symEqInrSym_3]
    exact h1.mul_left _
  have s2 : ∀ j, Summable fun n : Fin g → ℤ => ((n j : ℂ) - y (.inr j)) * endInProof_6 (sym v) y n := by
    intro j
    have htermImpl : ∀ n : Fin g → ℤ, ((n j : ℂ) - y (.inr j)) * endInProof_6 (sym v) y n =
        inrSym v y * (indexInProof_2 n j * exp (dualInProof n (v, dualInProof_14 v y)) +
          inrInProof_29 y j * exp (dualInProof n (v, dualInProof_14 v y))) := by
      intro n
      rw [symEqInrSym_3]
      simp only [indexInProof_2, inrInProof_29]
      ring
    simp_rw [htermImpl]
    exact ((h2 j).add (h1.mul_left _)).mul_left _
  set τ := sym v
  set y' := y + fromRows τ (1 : Pt g) *ᵥ t with hy'
  set b : Fin g → ℂ := fun j => y (.inl j)
  set c : Fin g → ℂ := fun j => y (.inr j)
  have hsymm : ∀ p q : Fin g → ℂ, p ⬝ᵥ τ *ᵥ q = q ⬝ᵥ τ *ᵥ p := by
    intro p q
    rw [dotProduct_mulVec, dotProduct_comm, ← vecMul_transpose, (symIsSymm_2 v).eq]
  refine ⟨ex (c ⬝ᵥ τ *ᵥ t / 2 - t ⬝ᵥ b / 2), Complex.exp_ne_zero _, ?_⟩
  have hT : ∀ n : Fin g → ℤ, endInProof_6 τ y' n = ex (c ⬝ᵥ τ *ᵥ t / 2 - t ⬝ᵥ b / 2) * endInProof_6 τ y n := by
    intro n
    set u : Fin g → ℂ := fun j => (n j : ℂ) - y (.inr j)
    have hu' : (fun j => (n j : ℂ) - y' (.inr j)) = u - t := by
      funext j
      simp [hy', u, fromRows_mulVec]
      ring
    have hb' : (fun j => y' (.inl j)) = b + τ *ᵥ t := by
      funext j
      simp [hy', b, fromRows_mulVec]
    have hc' : (fun j => y' (.inr j)) = c + t := by
      funext j
      simp [hy', c, fromRows_mulVec]
    simp only [endInProof_6, ex]
    rw [hu', hb', hc', ← Complex.exp_add]
    congr 1
    have h3 := hsymm t u
    simp only [sub_dotProduct, dotProduct_sub, add_dotProduct, dotProduct_add, mulVec_sub]
    linear_combination (-(2 * Real.pi * I) / 2) * h3
  funext j
  have hw : ∀ n : Fin g → ℤ, ((n j : ℂ) - y' (.inr j)) * endInProof_6 τ y' n =
      ex (c ⬝ᵥ τ *ᵥ t / 2 - t ⬝ᵥ b / 2) *
        (((n j : ℂ) - y (.inr j)) * endInProof_6 τ y n - t j * endInProof_6 τ y n) := by
    intro n
    rw [hT]
    simp [hy', fromRows_mulVec]
    ring
  show ∑' n : Fin g → ℤ, ((n j : ℂ) - y' (.inr j)) * endInProof_6 τ y' n = _
  simp_rw [hw]
  rw [tsum_mul_left, (s2 j).tsum_sub (s1.mul_left _), tsum_mul_left]
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, inrSubmodule, intermediateFieldInProof_2]
  ring

theorem symGtSymDistinct : SubmoduleSymCondition_4 := fun hM _ =>
  ⟨fun τ y => inrNegDotProductGt τ y, fun _ hvImpl y =>
    ⟨symGt_3 hM hvImpl y, fun j => symGt_6 hM hvImpl y j, fun η => fderivEqMatrix_5 hM hvImpl y η,
      fun t => symDistinct_4 hvImpl y t⟩⟩

end SiegelModularVarieties.SequenceOfBlowupsCondition
