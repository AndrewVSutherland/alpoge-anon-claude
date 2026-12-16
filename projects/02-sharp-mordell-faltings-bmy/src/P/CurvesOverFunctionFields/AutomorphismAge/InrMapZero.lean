import P.CurvesOverFunctionFields.AutomorphismAge.SchemeSetting
import P.CurvesOverFunctionFields.RepartitionDuality.ValuationIdentityDistinct
import P.CurvesOverFunctionFields.AdelicNormedSpaces.DropFinBasis

noncomputable section

namespace Arithmetic.FunctionFieldCurves.AutomorphismAge

open Module Finset IntermediateField
open scoped NNReal Classical

namespace LogLeLogIffNegLeNegIffTheory

theorem xLeY_10 {x y : ℝ≥0} (hx : 0 < x) (hy : 0 < y) (h : logLeNatAbs y ≤ logLeNatAbs x) : x ≤ y := by
  simp only [logLeNatAbs, neg_le_neg_iff] at h
  exact_mod_cast (Real.log_le_log_iff (by exact_mod_cast hx) (by exact_mod_cast hy)).1 h

end LogLeLogIffNegLeNegIffTheory

theorem inrMapZero : DerivativeConditionMatrixFderiv := by
  intro hC hA hK L Ω _ _ _ t hb N b d hd1Impl algebraMapInProof_150 w hw valuationInProof_86
  have hN : ∀ c ∈ N.1, d c ∈ N.1 :=
    ((hK L Ω t hb N).2 d (Or.inr hd1Impl) fun c => ⟨0, by rw [algebraMapInProof_150 c, map_zero]⟩).1
  obtain ⟨hPolynomialMembership, π, -, -, hValuationIdentityIdentity_5, -, hK0Membership⟩ := (hA.mean L Ω t hb).maximalIdealEqLog N
  have hu : 0 < b.mvPolynomialIdentity N := ((hA.mean L Ω t hb).valuationIdentity_2 N b).1
  have hNormEqLtOfLeOfLt : t ∈ N.1 := N.1.algebraMap_mem ⟨t, IntermediateField.mem_adjoin_simple_self L t⟩
  have hs : ∀ (c : L) (x : N.1), ((c • x : N.1) : Ω) = algebraMap L Ω c * x := fun c x => by
    rw [← Algebra.smul_def]; rfl
  let D : Derivation L N.1 N.1 := Derivation.mk' ⟨⟨fun a => ⟨d a, hN a a.2⟩, fun a a' =>
    Subtype.ext (map_add d (a : Ω) a')⟩, fun c a => Subtype.ext (by
      change d ((c • a : N.1) : Ω) = ((c • (⟨d a, hN a a.2⟩ : N.1) : N.1) : Ω)
      rw [hs, hs, d.leibniz, algebraMapInProof_150, smul_zero, add_zero, smul_eq_mul])⟩ fun a a' => Subtype.ext (by
      change d ((a : Ω) * a') = (a : Ω) * d a' + (a' : Ω) * d a
      rw [d.leibniz, smul_eq_mul, smul_eq_mul])
  let X : Frame L N.1 := ⟨⟨t, hNormEqLtOfLeOfLt⟩, D, Subtype.ext hd1Impl⟩
  have hDv : ∀ a : N.1, ((X.D a : N.1) : Ω) = d a := fun a => rfl
  obtain ⟨P, hP⟩ : ∃ P, π b = P := ⟨_, rfl⟩
  let w' : N.1 := ⟨w, hw⟩
  have hordImpl : P.valuationIdentity w' = 1 := by
    have h1 := hValuationIdentityIdentity_5 b w'
    rw [hP] at h1
    rw [show ((w' : N.1) : Ω) = w from rfl, valuationInProof_86] at h1
    have h2 : ((P.valuationIdentity w' : ℝ) - 1) * b.mvPolynomialIdentity N = 0 := by linarith
    have h3 := (mul_eq_zero.1 h2).resolve_right hu.ne'
    exact_mod_cast (sub_eq_zero.1 h3)
  obtain ⟨hK1InProof, hKP⟩ := X.valuationIdentityDistinct hC.ratFunc hC.frameCondition hC.derivationCondition hC.ratFunc_9 P hordImpl
  have hSubtypeDistinct_9 : d w ≠ 0 := fun h => hK1InProof (Subtype.ext (by rw [hDv]; exact h))
  have hpos : ∀ x : Ω, x ≠ 0 → 0 < b.1 x := fun x hx => pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 hx)
  refine ⟨hSubtypeDistinct_9, ?_, ?_⟩
  · have h1 := hValuationIdentityIdentity_5 b (X.D w')
    have h2 := hK0Membership X rfl b
    rw [hP] at h1 h2
    rw [hDv] at h1
    rw [h1, canonInProof, ← h2, hKP]
    push_cast; ring
  · intro c hc hc1
    by_cases hc0 : c = 0
    · rw [hc0, map_zero, map_zero]; exact zero_le
    let c' : N.1 := ⟨c, hc⟩
    have hnc : ∀ c0 : L, w' ≠ algebraMap L N.1 c0 := by
      intro c0 h
      by_cases h0 : c0 = 0
      · rw [h, h0, map_zero, P.valuationEqWithZero] at hordImpl
        exact absurd hordImpl (by norm_num)
      · rw [h, hC.ratFunc L N.1 P c0 h0] at hordImpl
        exact absurd hordImpl (by norm_num)
    obtain ⟨arithmeticInProof_3, hDw⟩ := hC.frameCondition L N.1 w' hnc
    have hX := DFunLike.congr_fun (hC.derivationCondition L N.1 arithmeticInProof_3 X.D w' hDw) c'
    rw [Derivation.smul_apply, smul_eq_mul] at hX
    have hValueNonneg_36 : c' ≠ 0 := fun h => hc0 (congrArg Subtype.val h)
    have hgeImpl : P.oneLeFinrank 0 c' := by
      have h1 := hValuationIdentityIdentity_5 b c'
      rw [hP] at h1
      have h2 : logLeNatAbs 1 ≤ logLeNatAbs (b.1 c) := negLeNegIffLogLeLogLe (hpos c hc0) hc1
      rw [valueEqZero_15] at h2
      change logLeNatAbs (b.1 c) = _ at h1
      rw [h1] at h2
      refine Or.inr ?_
      have : (0 : ℝ) ≤ P.valuationIdentity c' := by
        by_contra h; nlinarith [not_le.1 h]
      exact_mod_cast this
    have hmem : arithmeticInProof_3 c' ∈ P.R := by
      have := (hC.ratFunc_11 L N.1 P w' (arithmeticInProof_3.restrictScalars ℤ) 0 hordImpl fun c0 => by
        change arithmeticInProof_3 (algebraMap L N.1 c0) = _
        rw [arithmeticInProof_3.map_algebraMap, Derivation.zero_apply, map_zero]).1
      refine this.2 ?_ c' ((hC.placeCondition_2 L N.1 P c').2 hgeImpl)
      change arithmeticInProof_3 w' ∈ P.R
      rw [hDw]; exact P.R.one_mem
    by_cases hz : arithmeticInProof_3 c' = 0
    · rw [hz, mul_zero] at hX
      have : d c = 0 := by rw [← hDv c']; exact congrArg Subtype.val hX
      rw [this, map_zero]; exact zero_le
    have hFinrankEqBy_23 := (hC.placeCondition_2 L N.1 P (arithmeticInProof_3 c')).1 hmem
    rw [P.valuationIdentityIff hz] at hFinrankEqBy_23
    have hMulNonnegIdentity_16 : X.D c' ≠ 0 := by rw [hX]; exact mul_ne_zero hK1InProof hz
    have hdc : d c ≠ 0 := fun h => hMulNonnegIdentity_16 (Subtype.ext (by rw [hDv]; exact h))
    apply LogLeLogIffNegLeNegIffTheory.xLeY_10 (hpos _ hdc) (hpos _ hSubtypeDistinct_9)
    have h1 := hValuationIdentityIdentity_5 b (X.D c')
    have h2 := hValuationIdentityIdentity_5 b (X.D w')
    rw [hP] at h1 h2
    rw [hDv] at h1 h2
    rw [h1, h2, hX, hC.unfoldVAdd L N.1 P _ _ hK1InProof hz]
    push_cast
    have h3 : (0 : ℝ) ≤ (P.valuationIdentity (arithmeticInProof_3 c') : ℝ) := by exact_mod_cast hFinrankEqBy_23
    nlinarith

end Arithmetic.FunctionFieldCurves.AutomorphismAge
