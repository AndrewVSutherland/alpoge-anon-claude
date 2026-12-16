module

public import P.ResidueBoxFamilies.OrderReduction.ElimBoundHRData
public import P.RationalPointApproximation.FamilyOperations.SupportMonomialLeDist2
public import P.ResidueBoxFamilies.OrderReduction.ExistsMatrixDiagonal
public import P.RationalPointApproximation.StepIntegrals.DistLeExp
public import P.ResidueBoxFamilies.OrderReduction.ExpBound
public import P.ResidueBoxProfiles.RationalPointProperty.IsRatLeDist
public import P.Framework.SubmoduleSystems.L2Filtrations.IsClosedMembership
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.LowStepFtopDataMono
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MatrixIdentity
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.LogBound

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData}

namespace FamilyOperations

variable {Γ : Type} [Fintype Γ]

private theorem expBound_179 {N : ℕ} {u : Fin N → w.A.M.F} {R D c s : ℝ} (hu : ∀ i, IsRat w.d (u i) R D)
    (hn : ∀ i, radius (u i) ≤ c)
    (expInProof_158 : ∫ t, Real.exp (s * t) ∂(boxSum Finset.univ u).rankMeasure = ∏ i, ∫ t, Real.exp (s * t) ∂(u i).rankMeasure)
    (hs : |s| * R ≤ 1) :
    ∫ t, Real.exp (s * t) ∂(boxSum Finset.univ u).rankMeasure ≤ Real.exp (N * (s ^ 2 * c ^ 2)) := by
  have hm := subEqOne w.A
  have honeImpl : ∀ i, ∫ t, Real.exp (s * t) ∂(u i).rankMeasure ≤ Real.exp (s ^ 2 * c ^ 2) := by
    intro i
    haveI := PairwiseDisjointTheory.isProbabilityMeasureInProof hm (u i)
    refine PairwiseDisjointTheory.expBound_45 (PairwiseDisjointTheory.mBound_13 hm (hu i).range)
      (by rw [PairwiseDisjointTheory.integralIdentity_28]; exact (hu i).mean) ?_ hs
    rw [← L2Filtration.powEqIntegral]
    exact pow_le_pow_left₀ (valueNonneg _) (hn i) 2
  rw [expInProof_158]
  calc ∏ i, ∫ t, Real.exp (s * t) ∂(u i).rankMeasure ≤ ∏ _i : Fin N, Real.exp (s ^ 2 * c ^ 2) :=
        Finset.prod_le_prod₀ (fun i _ => integral_nonneg fun t => (Real.exp_pos _).le) fun i _ => honeImpl i
    _ = Real.exp (N * (s ^ 2 * c ^ 2)) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]

set_option maxHeartbeats 800000 in
theorem rationalPointGtSqrt {S S₁ δ : ℝ} (hr : ElimBoundHRData S S₁ δ) {y : FamImpl w Γ} {R D o ν : ℝ} {N : ℕ}
    (hR : R ≤ S₁) (hN₁ : (N : ℝ) ≤ S₁) (hD : N * D ≤ S / 10 ^ 9) (h : RationalPointInProof y R D o) (hν : submoduleInProof_46 y ≤ ν)
    (hN : R ^ 2 ≤ N) (h1 : 1 ≤ ν + o) :
    RationalPointInProof (FamImpl.productSubmodules fun _ : Fin N => y) (10 * Real.sqrt N * (ν + o + 1) * Real.log S₁)
      (N * D + S₁ ^ 5 * Real.log S) (Real.sqrt N * o + 1 / S₁) := by
  intro X₀ hValuationIdentity_3
  obtain ⟨X, hX, u, hu, hdu, hnuImpl, hrange, spanUniv_33, hdist, expInProof_158⟩ := PairwiseDisjointTheory.existsMatrixDiagonal h N X₀ hValuationIdentity_3
  refine rationalPoint_2 _ X hX ?_ X₀ hValuationIdentity_3
  have hm := subEqOne w.A
  have hS := hr.hPowLeS
  have hS₁ := hr.hPowBound_6
  have hSBound_8 := hr.hSBound
  have hSqrt_28 := hr.hPowLeS_2
  have hMulNonnegIdentity : 0 < S₁ := by linarith
  have hLogBound_40 : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
  have hLogEqLogNonneg_37 : 1 ≤ Real.log S₁ := by
    rw [Real.le_log_iff_exp_le hMulNonnegIdentity]
    linarith [Real.exp_one_lt_d9]
  set B := boxSum Finset.univ u with hBdefImpl
  set Y := (FamImpl.productSubmodules fun _ : Fin N => y).Y X
  rcases Nat.eq_zero_or_pos N with inlInr | hNpos
  ·
    subst inlInr
    have hB0 : B = 0 := by simp [hBdefImpl, boxSum]
    refine ⟨B, ?_, ?_⟩
    · rw [hB0]
      exact (IsRat.aevalIff w.bGt).mono (by simp) (by simp; positivity)
    · have := hdist
      simp only [Nat.cast_zero, Real.sqrt_zero, zero_mul] at this ⊢
      have : (0 : ℝ) ≤ 1 / S₁ := by positivity
      linarith
  have hn1 : (1 : ℝ) ≤ N := by exact_mod_cast hNpos
  have hPowEqOneLePow_9 : 1 ≤ S₁ := by linarith
  have hNeDistinct_12 : S₁ ≠ 0 := hMulNonnegIdentity.ne'
  have hValuationDistinct_38 : (N : ℝ) ≠ 0 := by linarith
  have hsq1 : 1 ≤ Real.sqrt N := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt hn1
  have hsq2 : Real.sqrt N ^ 2 = N := Real.sq_sqrt (by linarith)
  have hR0Impl : 0 ≤ R := (hu ⟨0, hNpos⟩).range.sizeLePow hm
  have hONonneg_2 : 0 ≤ o := le_trans dist_nonneg (hdu ⟨0, hNpos⟩)
  have hRsq : R ≤ Real.sqrt N := le_trans (le_abs_self R) (Real.abs_le_sqrt hN)
  set c := ν + o with hc
  have hnc : ∀ i, radius (u i) ≤ c := fun i => by have := hnuImpl i; linarith
  have hc1 : 0 < c + 1 := by linarith
  have hpos : 0 < Real.sqrt N * (c + 1) := mul_pos (by linarith) hc1
  set s : ℝ := 1 / (Real.sqrt N * (c + 1)) with hsdef
  have hs0 : 0 < s := by rw [hsdef]; exact one_div_pos.2 hpos
  have hSMemR : s * R ≤ 1 := by
    rw [hsdef, div_mul_eq_mul_div, one_mul, div_le_one hpos]
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ Real.sqrt N by linarith) (show (0 : ℝ) ≤ c by linarith)]
  have hK : (N : ℝ) * (s ^ 2 * c ^ 2) ≤ 1 := by
    have hNsImpl : (N : ℝ) * s ^ 2 = 1 / (c + 1) ^ 2 := by
      have hAddNeNe : c + 1 ≠ 0 := hc1.ne'
      rw [hsdef, div_pow, mul_pow, hsq2]
      field_simp
    calc (N : ℝ) * (s ^ 2 * c ^ 2) = c ^ 2 * (N * s ^ 2) := by ring
      _ = c ^ 2 / (c + 1) ^ 2 := by rw [hNsImpl]; ring
      _ ≤ 1 := by
        rw [div_le_one (by positivity)]
        nlinarith
  have hp := expBound_179 hu hnc (expInProof_158 s) (by rw [abs_of_pos hs0]; exact hSMemR)
  have hq := expBound_179 hu hnc (expInProof_158 (-s)) (by rw [abs_neg, abs_of_pos hs0]; exact hSMemR)
  rw [neg_sq] at hq
  set T : ℝ := 9 * Real.sqrt N * (c + 1) * Real.log S₁ with hTdef
  have hprodImpl : 1 ≤ Real.sqrt N * (c + 1) * Real.log S₁ :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hsq1 (by linarith)) hLogEqLogNonneg_37
  have hT0Impl : 0 ≤ T := by rw [hTdef]; linarith
  have hsTImpl : s * T = 9 * Real.log S₁ := by
    rw [hsdef, hTdef, div_mul_eq_mul_div, one_mul, div_eq_iff hpos.ne']
    ring
  have hSupIdentity := PairwiseDisjointTheory.distLeExp hm hrange hs0 hp hq T.toNNReal
  rw [Real.coe_toNNReal _ hT0Impl, hsTImpl] at hSupIdentity
  have hExpEqPow_2 : Real.exp (9 * Real.log S₁) = S₁ ^ 9 := by
    rw [show (9 : ℝ) * Real.log S₁ = ((9 : ℕ) : ℝ) * Real.log S₁ by norm_num, Real.exp_nat_mul,
      Real.exp_log hMulNonnegIdentity]
  have subgroupInProof_124 : Real.exp (N * (s ^ 2 * c ^ 2)) ≤ 3 :=
    le_trans (Real.exp_le_exp.2 hK) (by linarith [Real.exp_one_lt_d9])
  have realInProof_33 : (N : ℝ) * R ≤ S₁ ^ 2 := by
    have := mul_le_mul hN₁ hR hR0Impl hMulNonnegIdentity.le
    rw [sq]
    exact this
  have hCardEqBy_42 : 0 ≤ (N : ℝ) * R := by positivity
  have hPowEqPowPos_12 : 0 < S₁ ^ 9 := pow_pos hMulNonnegIdentity 9
  set Tn := T.toNNReal with hTn
  set ε := dist B (B.truncate Tn) with univErase_21
  have hε2 : ε ^ 2 ≤ 6 / S₁ ^ 5 := by
    rw [Real.exp_neg, hExpEqPow_2] at hSupIdentity
    have hinv : 0 ≤ (S₁ ^ 9)⁻¹ := (inv_pos.2 hPowEqPowPos_12).le
    calc ε ^ 2 ≤ (N * R) ^ 2 * (2 * Real.exp (N * (s ^ 2 * c ^ 2)) * (S₁ ^ 9)⁻¹) := hSupIdentity
      _ ≤ (S₁ ^ 2) ^ 2 * (2 * 3 * (S₁ ^ 9)⁻¹) := by
          apply mul_le_mul (pow_le_pow_left₀ hCardEqBy_42 realInProof_33 2) _ (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_right (by linarith) hinv
      _ = 6 / S₁ ^ 5 := by field_simp; ring
  have hε : ε ≤ 1 / (100 * S₁) := by
    have hq0Impl : 0 ≤ 1 / (100 * S₁) := (one_div_pos.2 (by linarith)).le
    have hq2Impl : 6 / S₁ ^ 5 ≤ (1 / (100 * S₁)) ^ 2 := by
      rw [div_pow, one_pow, div_le_div_iff₀ (pow_pos hMulNonnegIdentity 5) (by positivity)]
      have h3 : (6 * 10 ^ 4 : ℝ) ≤ S₁ ^ 3 := by
        have := le_self_pow₀ hPowEqOneLePow_9 (show 3 ≠ 0 by norm_num)
        linarith
      have h5 : S₁ ^ 5 = S₁ ^ 3 * S₁ ^ 2 := by ring
      rw [h5]
      nlinarith [mul_le_mul_of_nonneg_right h3 (pow_pos hMulNonnegIdentity 2).le]
    by_contra hlt
    push_neg at hlt
    have h₁ := mul_self_lt_mul_self hq0Impl hlt
    rw [← pow_two, ← pow_two] at h₁
    linarith
  obtain ⟨ω, hω⟩ := hr.elimBound
  have hΛ : S ^ 70 ≤ ω.Λ := le_trans (pow_le_pow_right₀ (by linarith) (by norm_num)) hω
  have hDS : D ≤ S := by
    rcases le_or_gt D 0 with hd | hd
    · linarith
    · have := mul_le_mul_of_nonneg_right hn1 hd.le
      linarith
  obtain ⟨v, hvImpl, integralClosureAdjoin, -⟩ := ZeroFreeHalfPlane.isRatLeDist_2 w.bGt ω hS (le_refl (1 / S))
    (by rw [div_le_one (by linarith)]; linarith) Finset.univ (by simp; linarith)
    (R := fun _ => R) (B := fun _ => D) (fun i _ => hu i) (fun _ _ => by linarith) (fun _ _ => hDS) hΛ
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hvImpl
  have hz := IsRat.inlConditionLeDist w.bGt hvImpl Tn
  have d2 : dist (v.truncate Tn) (B.truncate Tn) ≤ 1 / S := by
    have := (L2Filtration.lipschitzWithGtLam Tn).dist_le_mul v B
    simp only [NNReal.coe_one, one_mul] at this
    linarith
  have algebraMapInProof_147 : |(v.truncate Tn).firstMoment| ≤ 1 / S + ε := by
    have h₁ := L2Filtration.subLeDist_2 hm (v.truncate Tn) B
    rw [spanUniv_33, sub_zero] at h₁
    have h₂ := dist_triangle (v.truncate Tn) (B.truncate Tn) B
    rw [dist_comm (B.truncate Tn) B] at h₂
    linarith
  have d1 : dist (v.truncate Tn).shiftByNegFirstMoment (v.truncate Tn) = |(v.truncate Tn).firstMoment| := by
    rw [dist_comm]
    exact Ultralimits.TransIsBigOCeilLtAddOneTheory.distIdentity_7 hm _
  have hSBound_3 : 100 * S₁ ≤ S := by
    have h₁ : 100 * S₁ ≤ S₁ ^ 2 := by
      rw [sq]
      exact mul_le_mul_of_nonneg_right (by linarith) hMulNonnegIdentity.le
    have h₂ : S₁ ^ 2 ≤ S₁ ^ 8 := pow_le_pow_right₀ hPowEqOneLePow_9 (by norm_num)
    linarith
  have hToSubringIdentity : 1 / S ≤ 1 / (100 * S₁) := one_div_le_one_div_of_le (by linarith) hSBound_3
  have finsuppSingle_53 : 1 / (100 * S₁) ≤ 1 / S₁ / 100 := by rw [div_div, mul_comm]
  have hinv1 : 1 / S₁ ≤ 1 := by rw [div_le_one hMulNonnegIdentity]; linarith
  refine ⟨(v.truncate Tn).shiftByNegFirstMoment, hz.mono ?_ ?_, ?_⟩
  · rw [hTn, Real.coe_toNNReal _ hT0Impl, hTdef]
    linarith
  · have hb : 2 * 10 ^ 5 * (N : ℝ) * (N * R + 1) ≤ S₁ ^ 5 := by
      have hPowEqMulLeMul_12 : (N : ℝ) * (N * R) ≤ S₁ * S₁ ^ 2 := mul_le_mul hN₁ realInProof_33 hCardEqBy_42 hMulNonnegIdentity.le
      have hPowEqLeSelfPow_10 : S₁ ≤ S₁ ^ 3 := le_self_pow₀ hPowEqOneLePow_9 (by norm_num)
      have h₀ : S₁ * S₁ ^ 2 = S₁ ^ 3 := by ring
      have h₁ : (N : ℝ) * (N * R + 1) ≤ 2 * S₁ ^ 3 := by
        have h₈ : (N : ℝ) * (N * R + 1) = N * (N * R) + N := by ring
        linarith only [h₈, hPowEqMulLeMul_12, h₀, hPowEqLeSelfPow_10, hN₁]
      have hS2 : (4 * 10 ^ 5 : ℝ) ≤ S₁ ^ 2 := by
        have h₉ := le_self_pow₀ hPowEqOneLePow_9 (show 2 ≠ 0 by norm_num)
        linarith only [h₉, hS₁]
      have h₅ : S₁ ^ 5 = S₁ ^ 2 * S₁ ^ 3 := by ring
      have h₆ := mul_le_mul_of_nonneg_right hS2 (pow_pos hMulNonnegIdentity 3).le
      have h₇ : 2 * 10 ^ 5 * (N : ℝ) * (N * R + 1) = 2 * 10 ^ 5 * (N * (N * R + 1)) := by ring
      rw [h₇, h₅]
      nlinarith only [h₁, h₆, pow_pos hMulNonnegIdentity 3]
    have h₁₀ := mul_le_mul_of_nonneg_right hb hLogBound_40
    linarith only [h₁₀]
  · have h₃ := dist_triangle4 (v.truncate Tn).shiftByNegFirstMoment (v.truncate Tn) (B.truncate Tn) B
    have h₄ := dist_triangle (v.truncate Tn).shiftByNegFirstMoment B Y
    rw [dist_comm (B.truncate Tn) B] at h₃
    linarith only [h₃, h₄, d1, d2, algebraMapInProof_147, hε, hToSubringIdentity, finsuppSingle_53, hdist, univErase_21, (one_div_pos.2 hMulNonnegIdentity).le]

end FamilyOperations

end ArtinLSeries
