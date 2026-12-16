import P.CurvesOverFunctionFields.AdelicNormedSpaces.CommonInterLevelVData

namespace Arithmetic.FunctionFieldCurves

namespace ValLtCsSupOfNotBddAboveTheory

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem valuationEqWithZero (P : PlaceImpl k F) : P.valuationIdentity 0 = 0 := by
  have hs : {n : ℕ | ∃ h : (0 : F) ∈ P.R,
      (⟨0, h⟩ : P.R) ∈ (IsLocalRing.maximalIdeal P.R) ^ n} = Set.univ :=
    Set.eq_univ_of_forall fun n => ⟨P.R.zero_mem, Submodule.zero_mem _⟩
  unfold PlaceImpl.valuationIdentity
  simp only [P.R.zero_mem, ↓reduceIte]
  unfold PlaceImpl.sSupIsLocalRing
  rw [hs, csSup_of_not_bddAbove not_bddAbove_univ, csSup_empty]
  rfl

theorem valuationIdentityDistinct_4 (hc : CardInjectiveSupportMonomialPrimes) [IrreducibleSubmoduleCondition k F] [CharZero k] (P : PlaceImpl k F) (z f : F)
    (D : Derivation k F F) (hz : P.valuationIdentity z = 1) (hDz : D z = 1) (hDf : D f ≠ 0)
    (hn : P.valuationIdentity f ≠ 0) (hf : f ≠ 0) : P.valuationIdentity (D f) = P.valuationIdentity f - 1 := by
  have h1 : P.valuationIdentity (1 : F) = 0 := by simpa using hc.ratFunc k F P 1 one_ne_zero
  have hc1 : P.aevalEqZero_4 z 0 1 = 1 :=
    (hc.ratFunc_21 k F P z 1 0 0 1 (fun _ => 1) hz (Or.inl rfl) zero_le_one
      (by rw [show Finset.Ico (0 : ℤ) 1 = {0} by ext; simp; omega]; simp)).2 0 (by simp)
  have hderImpl := (hc.ratFunc_11 k F P z (D.restrictScalars ℤ) 0 hz (fun c => by simp)).2 f
  simp only [Derivation.restrictScalars_apply, hDz, h1, Derivation.zero_apply, zero_add] at hderImpl
  have hlowImpl : ∀ i < P.valuationIdentity f - 1, P.aevalEqZero_4 z i (D f) = 0 := by
    intro i hi
    rw [hderImpl i, Finset.Icc_eq_empty (by omega), Finset.sum_empty]
  have htop : P.aevalEqZero_4 z (P.valuationIdentity f - 1) (D f) ≠ 0 := by
    rw [hderImpl, show P.valuationIdentity f - 1 + 1 - P.valuationIdentity f = 0 by ring, Finset.Icc_self, Finset.sum_singleton,
      hc1, show P.valuationIdentity f - 1 - 0 + 1 = P.valuationIdentity f by ring, one_mul]
    exact mul_ne_zero (Int.cast_ne_zero.mpr hn) (hc.ratFunc_17 k F P z f hz hf).2
  obtain ⟨hlt, hNeInProof⟩ := hc.ratFunc_17 k F P z (D f) hz hDf
  rcases lt_trichotomy (P.valuationIdentity (D f)) (P.valuationIdentity f - 1) with h | h | h
  · exact absurd (hlowImpl _ h) hNeInProof
  · exact h
  · exact absurd (hlt _ h) htop

theorem valuationIdentityIdentity_82 (hc : CardInjectiveSupportMonomialPrimes) [IrreducibleSubmoduleCondition k F] [CharZero k] (X : Frame k F) (P : PlaceImpl k F) (f : F)
    (hf : X.D f = 1) (hn : P.valuationIdentity f ≠ 0) : X.K P = P.valuationIdentity f - 1 := by
  obtain ⟨z, hz⟩ := hc.ratFunc_3 k F P
  have hzcImpl : ∀ c : k, z ≠ algebraMap k F c := by
    rintro c rfl
    by_cases h0 : c = 0
    · rw [h0, map_zero, valuationEqWithZero] at hz
      exact zero_ne_one hz
    · rw [hc.ratFunc k F P c h0] at hz
      exact zero_ne_one hz
  obtain ⟨D', hD'⟩ := hc.frameCondition k F z hzcImpl
  have hprodImpl : X.D z * D' f = 1 := by
    have := congrArg (fun E : Derivation k F F => E f) (hc.derivationCondition k F D' X.D z hD')
    simpa [hf, Derivation.smul_apply] using this.symm
  have rEqZero : f ≠ 0 := by
    rintro rfl
    simp at hf
  have hmul := hc.unfoldVAdd k F P _ _ (left_ne_zero_of_mul_eq_one hprodImpl)
    (right_ne_zero_of_mul_eq_one hprodImpl)
  rw [hprodImpl, show P.valuationIdentity (1 : F) = 0 by simpa using hc.ratFunc k F P 1 one_ne_zero] at hmul
  have hd := valuationIdentityDistinct_4 hc P z f D' hz hD' (right_ne_zero_of_mul_eq_one hprodImpl) hn rEqZero
  rw [hc.ratFunc_9 k F X P z hz]
  omega

end ValLtCsSupOfNotBddAboveTheory

open IntermediateField ValLtCsSupOfNotBddAboveTheory

theorem frameInProof_18 : PlaceConditionCondition_2 := by
  intro hc hR _ L Ω _ _ _ t hb N π hπ X hX b
  have := hb.char
  have : IrreducibleSubmoduleCondition L N.1 := (hR L Ω t hb N).1
  obtain ⟨-, -, hordImpl⟩ := hπ
  have key : ∀ c : L, logLeNatAbs (b.1 (t - algebraMap L Ω c)) ≠ 0 →
      logLeNatAbs (b.1 (t - algebraMap L Ω c)) = (X.K (π b) + 1) * b.mvPolynomialIdentity N := by
    intro c hNeInProof
    have hcoe : ((X.x - algebraMap L N.1 c : N.1) : Ω) = t - algebraMap L Ω c := by
      show (X.x : Ω) - algebraMap L Ω c = t - algebraMap L Ω c
      exact congrArg (· - algebraMap L Ω c) hX
    rw [← hcoe, hordImpl b] at hNeInProof ⊢
    have hn : (π b).valuationIdentity (X.x - algebraMap L N.1 c) ≠ 0 := by
      intro h
      rw [h] at hNeInProof
      simp at hNeInProof
    rw [valuationIdentityIdentity_82 hc X (π b) _ (by simp [X.hD]) hn]
    push_cast
    ring
  rcases b.2.2 with h | ⟨c, hc'⟩
  · have := key 0 (by simp [h])
    simp only [map_zero, sub_zero, h] at this
    rw [h, min_eq_right (by norm_num : (-1 : ℝ) ≤ 0)]
    linarith
  · have := key c (by rw [hc']; norm_num)
    rw [hc'] at this
    have hle1 : b.1 (t - algebraMap L Ω c) ≤ 1 := by
      by_contra hgt
      have : 0 < Real.log (b.1 (t - algebraMap L Ω c)) :=
        Real.log_pos (by exact_mod_cast not_le.mp hgt)
      simp only [logLeNatAbs] at hc'
      linarith
    have hcle : b.1 (algebraMap L Ω c) ≤ 1 := by
      by_cases h0 : c = 0
      · simp [h0]
      · rw [b.2.1 c h0]
    have hle : b.1 t ≤ 1 := by
      exact (congrArg b.1 (sub_add_cancel t (algebraMap L Ω c)).symm).le.trans
        ((b.1.map_add _ _).trans (max_le hle1 hcle))
    have hlg : 0 ≤ logLeNatAbs (b.1 t) := by
      simp only [logLeNatAbs, neg_nonneg]
      exact Real.log_nonpos (NNReal.coe_nonneg _) (by exact_mod_cast hle)
    rw [min_eq_left hlg]
    linarith

end Arithmetic.FunctionFieldCurves
