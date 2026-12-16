module

public import P.ResidueBoxFamilies.GaloisShiftParameters.SubalgebraBoundGSuppLogPosStartData

@[expose] public section

namespace ArtinLSeries.SubTranscendentalCondition

open ZeroFreeHalfPlane ZeroFreeHalfPlane.Field.QuantitativeImpl

variable (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem submoduleSubmoduleLeAlgebraMap {ι β : Type} [Fintype ι] [Fintype β]
    (a toSubringInProof toAffinePoint ExpSpanBoundCondition W n e c : ι → ℝ) (pf em ms : β → ℝ)
    {subalgebraValuationSubring G T lq algebraMapInProof hx CC CardBoxCondition β₀ submoduleSubmodule_2 algebraMapSubmoduleSubmodule Mf E GaussianRealDistCondition J : ℝ}
    (hFc : 0 < subalgebraValuationSubring) (hG : 1 ≤ G) (hhx : 0 < hx) (hIntegrableGtMul : 0 ≤ CC) (hCB : 0 ≤ CardBoxCondition)
    (filterInProof_54 : 0 ≤ β₀) (hAddBound_15 : β₀ ≤ 1)
    (ha : ∀ k, 0 ≤ a k) (realInProof_40 : ∀ k, 0 ≤ toSubringInProof k) (hbc : ∀ k, 0 ≤ toAffinePoint k) (hn : ∀ k, 0 ≤ n k)
    (he : ∀ k, 0 ≤ e k) (hc : ∀ k, 0 ≤ c k)
    (hToSubringLePow : ∀ k, a k * toSubringInProof k ≤ subalgebraValuationSubring ^ 2) (hToSubringBound_2 : ∀ k, toAffinePoint k ≤ CardBoxCondition * toSubringInProof k)
    (hML : ∀ k, ExpSpanBoundCondition k ≤ hx * e k)
    (logHeightInProof_8 : ∑ b, pf b = subalgebraValuationSubring ^ 2 * submoduleSubmodule_2) (hS : ∑ k, a k * (ExpSpanBoundCondition k * W k) = hx * ∑ b, em b)
    (hSumEqPow_3 : ∑ b, em b = subalgebraValuationSubring ^ 2 * algebraMapSubmoduleSubmodule + E) (hE : E ≤ ∑ k, a k * toAffinePoint k * n k * β₀ * e k * G)
    (algebraMapInProof_155 : ∑ b, em b * ms b ≤
      subalgebraValuationSubring ^ 2 * (algebraMapSubmoduleSubmodule * Mf) + ∑ k, a k * (toSubringInProof k + G ^ 2 * toAffinePoint k) * n k ^ 2 * β₀ ^ 2 * e k)
    (hNS : GaussianRealDistCondition = ∑ k, a k * (toSubringInProof k + toAffinePoint k) * (n k ^ 2 * e k))
    (hAddLePow_3 : ∑ b, pf b ≤
      (∑ k, a k * (ExpSpanBoundCondition k * W k * lq + toSubringInProof k * ExpSpanBoundCondition k * n k ^ 2 * c k) + algebraMapInProof) / hx -
        lq * ∑ b, em b + ∑ b, (em b * ms b / G + T ^ 2 * em b) + CC * GaussianRealDistCondition + J) :
    submoduleSubmodule_2 ≤ algebraMapSubmoduleSubmodule * Mf / G + T ^ 2 * algebraMapSubmoduleSubmodule +
      ∑ k, (n k ^ 2 * e k * (c k + (1 + CardBoxCondition) * (CC + G ^ 2)) + G * CardBoxCondition * T ^ 2 * n k * e k) +
      (algebraMapInProof / hx + J) / subalgebraValuationSubring ^ 2 := by
  have hG0Impl : 0 < G := by linarith
  have hMap_2 : 0 < subalgebraValuationSubring ^ 2 := by positivity
  have hHxNeNe : hx ≠ 0 := hhx.ne'
  have hN : ∑ k, a k * (ExpSpanBoundCondition k * W k * lq + toSubringInProof k * ExpSpanBoundCondition k * n k ^ 2 * c k) =
      lq * ∑ k, a k * (ExpSpanBoundCondition k * W k) + ∑ k, a k * toSubringInProof k * ExpSpanBoundCondition k * n k ^ 2 * c k := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hcancelImpl : (∑ k, a k * (ExpSpanBoundCondition k * W k * lq + toSubringInProof k * ExpSpanBoundCondition k * n k ^ 2 * c k) + algebraMapInProof) / hx -
      lq * ∑ b, em b = (∑ k, a k * toSubringInProof k * ExpSpanBoundCondition k * n k ^ 2 * c k) / hx + algebraMapInProof / hx := by
    rw [hN, hS]
    field_simp
    ring
  have hsplit : ∑ b, (em b * ms b / G + T ^ 2 * em b) =
      (∑ b, em b * ms b) / G + T ^ 2 * ∑ b, em b := by
    rw [Finset.sum_add_distrib, Finset.sum_div, Finset.mul_sum]
  have habc : ∀ k, a k * toAffinePoint k ≤ CardBoxCondition * subalgebraValuationSubring ^ 2 := fun k => by
    linarith [mul_le_mul_of_nonneg_left (hToSubringBound_2 k) (ha k), mul_le_mul_of_nonneg_left (hToSubringLePow k) hCB]
  have hP : ∀ k, 0 ≤ n k ^ 2 * e k := fun k => mul_nonneg (pow_nonneg (hn k) 2) (he k)
  have hR : (∑ k, a k * toSubringInProof k * ExpSpanBoundCondition k * n k ^ 2 * c k) / hx ≤ subalgebraValuationSubring ^ 2 * ∑ k, n k ^ 2 * e k * c k := by
    rw [div_le_iff₀ hhx, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ => ?_
    have h1 : 0 ≤ a k * toSubringInProof k := mul_nonneg (ha k) (realInProof_40 k)
    have h2 : 0 ≤ n k ^ 2 * c k := mul_nonneg (pow_nonneg (hn k) 2) (hc k)
    have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hML k) h1) h2
    have h4 := mul_le_mul_of_nonneg_right (hToSubringLePow k) (mul_nonneg (mul_nonneg hhx.le (he k)) h2)
    linarith [h3, h4]
  have hG3 : 1 + G ^ 2 * CardBoxCondition ≤ (1 + CardBoxCondition) * G ^ 2 * G := by
    have g2 : 1 ≤ G ^ 2 := by nlinarith
    have continuousLinearMapInProof : G ^ 2 ≤ G ^ 2 * G := le_mul_of_one_le_right (by positivity) hG
    linarith [mul_le_mul_of_nonneg_left continuousLinearMapInProof hCB]
  have hToSubringBound : (∑ k, a k * (toSubringInProof k + G ^ 2 * toAffinePoint k) * n k ^ 2 * β₀ ^ 2 * e k) / G ≤
      subalgebraValuationSubring ^ 2 * ∑ k, (1 + CardBoxCondition) * G ^ 2 * (n k ^ 2 * e k) := by
    rw [div_le_iff₀ hG0Impl, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ => ?_
    have hX : a k * (toSubringInProof k + G ^ 2 * toAffinePoint k) ≤ subalgebraValuationSubring ^ 2 * (1 + G ^ 2 * CardBoxCondition) := by
      linarith [hToSubringLePow k, mul_le_mul_of_nonneg_left (habc k) (sq_nonneg G)]
    have hClosedBallMembership : 0 ≤ a k * (toSubringInProof k + G ^ 2 * toAffinePoint k) :=
      mul_nonneg (ha k) (add_nonneg (realInProof_40 k) (mul_nonneg (sq_nonneg G) (hbc k)))
    have hBBound_7 : β₀ ^ 2 ≤ 1 := by nlinarith
    have s1 := mul_le_mul_of_nonneg_left hBBound_7 (mul_nonneg hClosedBallMembership (hP k))
    have s2 := mul_le_mul_of_nonneg_right hX (hP k)
    have s3Impl := mul_le_mul_of_nonneg_left hG3 (mul_nonneg hMap_2.le (hP k))
    linarith [s1, s2, s3Impl]
  have hEImpl : T ^ 2 * E ≤ subalgebraValuationSubring ^ 2 * ∑ k, G * CardBoxCondition * T ^ 2 * n k * e k := by
    refine (mul_le_mul_of_nonneg_left hE (sq_nonneg T)).trans ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have hQ : 0 ≤ T ^ 2 * n k * e k * G :=
      mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg T) (hn k)) (he k)) hG0Impl.le
    have q := mul_le_mul_of_nonneg_right (habc k) hQ
    have r := mul_le_mul_of_nonneg_left hAddBound_15 (mul_nonneg (mul_nonneg (ha k) (hbc k)) hQ)
    linarith [q, r]
  have hSumEqBy_14 : CC * GaussianRealDistCondition ≤ subalgebraValuationSubring ^ 2 * ∑ k, CC * (1 + CardBoxCondition) * (n k ^ 2 * e k) := by
    rw [hNS, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have hY : a k * (toSubringInProof k + toAffinePoint k) ≤ subalgebraValuationSubring ^ 2 * (1 + CardBoxCondition) := by linarith [hToSubringLePow k, habc k]
    have := mul_le_mul_of_nonneg_right hY (mul_nonneg hIntegrableGtMul (hP k))
    linarith [this]
  have hSumLePow : (∑ b, em b * ms b) / G ≤ subalgebraValuationSubring ^ 2 * (algebraMapSubmoduleSubmodule * Mf / G) +
      (∑ k, a k * (toSubringInProof k + G ^ 2 * toAffinePoint k) * n k ^ 2 * β₀ ^ 2 * e k) / G := by
    calc (∑ b, em b * ms b) / G
        ≤ (subalgebraValuationSubring ^ 2 * (algebraMapSubmoduleSubmodule * Mf) + ∑ k, a k * (toSubringInProof k + G ^ 2 * toAffinePoint k) * n k ^ 2 * β₀ ^ 2 * e k) / G :=
          (div_le_div_iff_of_pos_right hG0Impl).mpr algebraMapInProof_155
      _ = _ := by ring
  have hsum : ∑ k, n k ^ 2 * e k * c k + ∑ k, (1 + CardBoxCondition) * G ^ 2 * (n k ^ 2 * e k) +
      ∑ k, G * CardBoxCondition * T ^ 2 * n k * e k + ∑ k, CC * (1 + CardBoxCondition) * (n k ^ 2 * e k) =
      ∑ k, (n k ^ 2 * e k * (c k + (1 + CardBoxCondition) * (CC + G ^ 2)) + G * CardBoxCondition * T ^ 2 * n k * e k) := by
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hsum2 := congrArg (fun s => subalgebraValuationSubring ^ 2 * s) hsum
  have hl := hAddLePow_3
  rw [hcancelImpl, hsplit, hSumEqPow_3] at hl
  have hmainImpl : subalgebraValuationSubring ^ 2 * submoduleSubmodule_2 ≤ subalgebraValuationSubring ^ 2 * (algebraMapSubmoduleSubmodule * Mf / G + T ^ 2 * algebraMapSubmoduleSubmodule +
      ∑ k, (n k ^ 2 * e k * (c k + (1 + CardBoxCondition) * (CC + G ^ 2)) + G * CardBoxCondition * T ^ 2 * n k * e k)) +
      (algebraMapInProof / hx + J) := by
    rw [← logHeightInProof_8]
    linarith [hl, hR, hSumLePow, hToSubringBound, hEImpl, hSumEqBy_14, hsum2]
  rw [← sub_le_iff_le_add', le_div_iff₀ hMap_2]
  linarith [hmainImpl]

theorem iicRexpLeRexp (D : InjectiveNumData F) (e : ι → F) (he : Function.Injective e)
    (lab : ι → (L ≃ₐ[ℚ] L)) (num start : ι → ℕ) {naturalInProof_56 K0 K : ℕ} {η β₀ x h lq IsDomainHenselianLocalRingCondition CC CardBoxCondition δ algebraMapInProof : ℝ}
    (hok : SubalgebraBoundGSuppLogPosStartData D naturalInProof_56 K0 η β₀) (hx : 1 < x) (hK : (K : ℝ) * η = Real.log x)
    (hs : ∀ k, start k + naturalInProof_56 ≤ K) (hh : 0 < h) (extInProof_5 : 0 ≤ IsDomainHenselianLocalRingCondition) (hIntegrableGtMul : 0 ≤ CC) (hCB : 0 ≤ CardBoxCondition)
    (hδ : 0 ≤ δ) (hnum : ∀ k, 1 ≤ num k)
    (hCoeffMembership : ∀ k, D.Q (num k) * D.CutOutInWeightContainsSpecial (num k) ≤ Fintype.card F)
    (hB : ∀ k, (D.Bc (num k) : ℝ) ≤ CardBoxCondition * D.CutOutInWeightContainsSpecial (num k))
    (hAddLePow_3 : ∑ b, iicRexp (frobeniusWeight L) K0 (Real.log x)
             (univFilter_15 L η (numCarrierNum_2 D e num) (fun n => start n.1) (numCarrierNum L D num lab naturalInProof_56) b) ≤
        (∑ k, (Fintype.card F * D.Q (num k) : ℕ) *
            (expInProof_57 h η K (start k) naturalInProof_56 *
                (∑ ν : Fin (D.CutOutInWeightContainsSpecial (num k)) ⊕ Fin (D.Bc (num k)), ∑ τ' : L ≃ₐ[ℚ] L,
                  MatrixInProof.wt (MatrixInProof.matrixInProof_42 (inlInr_24 L (D.g (num k)) (D.g' (num k)) (lab k) ν τ'))
                    η (num k) 0 naturalInProof_56) * lq +
              D.CutOutInWeightContainsSpecial (num k) * expInProof_57 h η K (start k) naturalInProof_56 * (num k : ℝ) ^ 2 *
                (IsDomainHenselianLocalRingCondition * Real.log (num k) + δ * Real.log x)) + algebraMapInProof) / (h * x) -
          lq * ∑ b, rexpInProof (Real.log x)
            (univFilter_15 L η (numCarrierNum_2 D e num) (fun n => start n.1) (numCarrierNum L D num lab naturalInProof_56) b) +
          ∑ b, (rexpInProof (Real.log x)
              (univFilter_15 L η (numCarrierNum_2 D e num) (fun n => start n.1) (numCarrierNum L D num lab naturalInProof_56) b) *
              eNNRealLeMetric (Real.log x)
                (univFilter_15 L η (numCarrierNum_2 D e num) (fun n => start n.1) (numCarrierNum L D num lab naturalInProof_56) b) /
                Fintype.card (L ≃ₐ[ℚ] L) +
            Real.log x ^ 2 * rexpInProof (Real.log x)
              (univFilter_15 L η (numCarrierNum_2 D e num) (fun n => start n.1) (numCarrierNum L D num lab naturalInProof_56) b)) +
          CC * ∑ n : NumCarrier D num, (num n.1 : ℝ) ^ 2 * Real.exp (-((start n.1 : ℝ) * η)) +
          Fintype.card (NumCarrier_2 D num) / Real.sqrt x) :
    iicRexp (frobeniusWeight L) K0 (Real.log x) (belowHsuppCard L D naturalInProof_56 η lab num start) ≤
      rexpInProof (Real.log x) (belowHsuppCard L D naturalInProof_56 η lab num start) *
          eNNRealLeMetric (Real.log x) (belowHsuppCard L D naturalInProof_56 η lab num start) / Fintype.card (L ≃ₐ[ℚ] L) +
        Real.log x ^ 2 * rexpInProof (Real.log x) (belowHsuppCard L D naturalInProof_56 η lab num start) +
        ∑ k, ((num k : ℝ) ^ 2 * Real.exp (-((start k : ℝ) * η)) *
            (IsDomainHenselianLocalRingCondition * Real.log (num k) + δ * Real.log x +
              (1 + CardBoxCondition) * (CC + Fintype.card (L ≃ₐ[ℚ] L) ^ 2)) +
          Fintype.card (L ≃ₐ[ℚ] L) * CardBoxCondition * Real.log x ^ 2 * num k *
            Real.exp (-((start k : ℝ) * η))) +
        (algebraMapInProof / (h * x) + Fintype.card (NumCarrier_2 D num) / Real.sqrt x) / (Fintype.card F : ℝ) ^ 2 := by
  have hxpos : 0 < x := by linarith
  have hT : 0 ≤ Real.log x := (Real.log_pos hx).le
  have filterInProof_54 : 0 ≤ β₀ := le_trans (mul_nonneg (Nat.cast_nonneg _) hok.hValuePos_2.le) hok.logPos
  have hFc : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  have hG : (1 : ℝ) ≤ Fintype.card (L ≃ₐ[ℚ] L) := Nat.one_le_cast.mpr Fintype.card_pos
  obtain ⟨E, -, hEle, hValuationCondition⟩ := cardIdentity_118 L D e he lab num start hok hT
  refine submoduleSubmoduleLeAlgebraMap
    (fun k => ((Fintype.card F * D.Q (num k) : ℕ) : ℝ)) (fun k => (D.CutOutInWeightContainsSpecial (num k) : ℝ))
    (fun k => (D.Bc (num k) : ℝ)) (fun k => expInProof_57 h η K (start k) naturalInProof_56)
    (fun k => ∑ ν : Fin (D.CutOutInWeightContainsSpecial (num k)) ⊕ Fin (D.Bc (num k)), ∑ τ' : L ≃ₐ[ℚ] L,
      MatrixInProof.wt (MatrixInProof.matrixInProof_42 (inlInr_24 L (D.g (num k)) (D.g' (num k)) (lab k) ν τ')) η (num k) 0 naturalInProof_56)
    (fun k => (num k : ℝ)) (fun k => Real.exp (-((start k : ℝ) * η)))
    (fun k => IsDomainHenselianLocalRingCondition * Real.log (num k) + δ * Real.log x)
    (fun b => iicRexp (frobeniusWeight L) K0 (Real.log x) (univFilter_15 L η (numCarrierNum_2 D e num) (fun n => start n.1) (numCarrierNum L D num lab naturalInProof_56) b))
    (fun b => rexpInProof (Real.log x) (univFilter_15 L η (numCarrierNum_2 D e num) (fun n => start n.1) (numCarrierNum L D num lab naturalInProof_56) b)) (fun b => eNNRealLeMetric (Real.log x) (univFilter_15 L η (numCarrierNum_2 D e num) (fun n => start n.1) (numCarrierNum L D num lab naturalInProof_56) b))
    (E := E) hFc hG (mul_pos hh hxpos) hIntegrableGtMul hCB filterInProof_54 hok.hOneBound_14
    (fun k => Nat.cast_nonneg _) (fun k => Nat.cast_nonneg _) (fun k => Nat.cast_nonneg _)
    (fun k => Nat.cast_nonneg _) (fun k => (Real.exp_pos _).le) ?_ ?_ hB ?_
    (iicRexpEqCard L D e he lab num start hok (frobeniusWeight L)) ?_ hValuationCondition ?_ ?_ ?_ hAddLePow_3
  · intro k
    exact add_nonneg (mul_nonneg extInProof_5 (Real.log_nonneg (Nat.one_le_cast.mpr (hnum k))))
      (mul_nonneg hδ hT)
  · intro k
    have h1 : Fintype.card F * D.Q (num k) * D.CutOutInWeightContainsSpecial (num k) ≤ Fintype.card F ^ 2 := by
      rw [mul_assoc, sq]
      exact Nat.mul_le_mul_left _ (hCoeffMembership k)
    exact_mod_cast h1
  · intro k
    unfold expInProof_57
    have hxe : x = Real.exp ((K : ℝ) * η) := by rw [hK, Real.exp_log hxpos]
    rw [hxe, mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hh.le
    push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) naturalInProof_56) hok.hValuePos_2.le]
  · rw [rexpEqNum L D e lab num start hok (T := Real.log x), Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hw := fun (a : F) (r : Fin (D.Q (num k))) =>
      startEqNum L D lab num start (h := h) hok hxpos hK hs k a r
    conv_rhs => rw [Finset.mul_sum]; enter [2, a]; rw [Finset.mul_sum]
    simp only [← hw, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  · refine hEle.trans (le_of_eq (Finset.sum_congr rfl fun k _ => ?_))
    push_cast
    ring
  · refine (rexpLeCard L D e he lab num start hok hT).trans (le_of_eq ?_)
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    push_cast
    ring
  · rw [numCarrierEqCard D num start η]
    refine Finset.sum_congr rfl fun k _ => ?_
    push_cast
    ring

end ArtinLSeries.SubTranscendentalCondition
