import P.ArithmeticMiyaokaYau.NodalCharts.DerivationPrimeSpectrumCondition2
import P.ArithmeticMiyaokaYau.NodalCharts.NotFinNat2

noncomputable section

namespace Arithmetic.Parshin.SlopeInequality

open SmoothCurve Polynomial IntermediateField NumberField DynamicalSetting ToLinearMapSmulEqZModAddRightData MaxDepthApplyRulesTheory IsLocalRing
open ToLinearMapSmulEqZModAddRightData.valuationSubringIsUnit (valuationSubringInProof_15 isUnitInProof_5 isUnitAlgebraMap notIsUnitValuationSubring squarefreeInProof)

theorem powNeZeroMvPolynomial (g : ConeFintypeDecEqLabelData.DomIntegralIdentityFinFaceData) (derivationRatFunc_2 : FunctionFieldCurves.NodalReduction.FramePlaceCondition) (hb : IndependentGeneratorDimensionData) (hj : NodalFamilyLemmas.PresentationDerivationCondition)
    (hr : NodalFamilyLemmas.ComplexCarrier) (hc : NodalFamilyLemmas.MatrixMvPolynomialCondition_2) (hs : NodalFamilyLemmas.DerivationConditionIdealCondition) : SmoothCurveHeightOneSpectrum_4 := by
  intro m m0
  obtain ⟨c, hm⟩ : ∃ c : ℕ, c = 5 ^ m := ⟨_, rfl⟩
  have c0 : c ≠ 0 := hm ▸ pow_ne_zero m (by norm_num)
  obtain ⟨mvPolynomialInProof, k1Impl, frameInProof_7, frameInProof_21⟩ := coeffIdentity_113 (c : valuationSubringInProof_15)
  have a1 : (c : valuationSubringInProof_15) ∈ maximalIdeal valuationSubringInProof_15 ^ m := by
    rw [hm, Nat.cast_pow, Nat.cast_ofNat]
    exact Ideal.pow_mem_pow notIsUnitValuationSubring m
  have a2 := Ideal.pow_le_self m0.ne' a1
  have u : IsUnit (6 * (1 - (c : valuationSubringInProof_15) ^ 3) ^ 2) := .mul (by simpa using isUnitAlgebraMap 6 (by norm_num))
    ((isUnit_one_sub_self_of_mem_nonunits _ (Ideal.pow_mem_of_mem _ a2 3 three_pos)).pow 2)
  have q0 : valuationSubringInProof_15.subtype c ≠ 0 := by
    rw [map_natCast]
    exact Nat.cast_ne_zero.mpr c0
  have sep : Squarefree ((A (c : valuationSubringInProof_15)).map valuationSubringInProof_15.subtype) := by
    rw [valuationSubringEqPow]
    exact (separableInProof_4 (by simpa only [map_mul, map_pow, map_sub, map_one, map_ofNat] using u.map valuationSubringInProof_15.subtype)
      q0.isUnit).squarefree
  obtain ⟨K, _, _, x, y, hd, hdr, hK, hli, hreg⟩ := adjoinRoot_2 hb _ sep (by rw [valuationSubringEqPow, natDegreeIdentity_2])
  have : CharZero K := algebraRat.charZero K
  have y0Impl : y ≠ 0 := fun h => hd.2.2.2 (h ▸ zero_mem _)
  have isRelPrimeBind := isCoprimeDerivative u
  have hIsUnitEqFrame : IsUnit ((A (c : valuationSubringInProof_15)).coeff 8) := frameInProof_7 ▸ isUnit_one
  have sq := squarefreeInProof _ 8 hIsUnitEqFrame sep
  rw [reverseIdentity (f := valuationSubringInProof_15.subtype) Subtype.val_injective, reverseEqB] at hdr
  obtain ⟨C, ⟨e⟩, hT, hD⟩ := SlopeInequality.fieldEquivMatrixCondition hb (pushNotInProof hr hc hs) hc hK hd.1 (mul_ne_zero two_ne_zero y0Impl)
    (presMvPolynomial hj letIHaveI ℚ K valuationSubringInProof_15 x y _ isUnitInProof_5 hd sq ⟨8, hIsUnitEqFrame⟩ (formallyUnramifiedLocalization u))
    (presMvPolynomial hj letIHaveI ℚ K valuationSubringInProof_15 x⁻¹ (y / x ^ 4) _ isUnitInProof_5 hdr (Separable.squarefree isRelPrimeBind)
      ⟨0, frameInProof_21 ▸ isUnit_one⟩ (formallyUnramifiedIdeal_2 _ isRelPrimeBind)) isRelPrimeBind
    (SlopeInequality.presIdealIdentity (n := m) hj letIHaveI isUnitInProof_5 hd sq (formallyUnramifiedLocalization u)
      (.inr ⟨idealMembership_3 u, fun h => q0 (by rw [← mvPolynomialInProof, h, map_zero]), by rwa [mvPolynomialInProof], k1Impl⟩))
    (SlopeInequality.presIdealIdentity hj letIHaveI isUnitInProof_5 hdr (Separable.squarefree isRelPrimeBind) (formallyUnramifiedIdeal_2 _ isRelPrimeBind) (.inl rfl))
    (by rwa [mvPolynomialInProof]) k1Impl fun k _ _ => Set.encard_le_one_iff.mpr fun a d h h' =>
      (aevalIdentity_13 u k a h.1 h.2).trans (aevalIdentity_13 u k d h'.1 h'.2).symm
  obtain ⟨l, addBound_3, hl⟩ := notInPrime.maximalIdealIdentity_2 g.place
  have h3 := genusBound_2 hb C K e hK _ hli hreg
  have h0 : ¬SchemeIsIntegralCondition_2 C (l.maximalIdeal.valuation ℚ).valuationSubring 0 := fun h => by
    obtain ⟨n, z, G, hG⟩ := ConeFintypeDecEqLabelData.isAlgebraicField g.schemeInProof ℚ C
    obtain ⟨K', _, _, _, _, j, P, prodEqZero, gen, -, -, rat⟩ :=
      ConeFintypeDecEqLabelData.schemeTower g.schemeInProof g.schemeInProof_5 g.detIdentityLeM g.schemeInProof_3 g.schemeInProof_6 g.towerImpl ℚ C n z G hG
    let ι : K →+* K' := j.comp e.symm.toRingEquiv.toRingHom
    have e2 : ι y ^ 2 = ι x ^ 8 - c * ι x ^ 6 - ι x ^ 2 + c := by
      rw [← map_pow, hd.2.2.1, valuationSubringEqPow, map_natCast]
      simp [A]
    have top : adjoin AlgebraicClosureCarrier {ι x, ι y} = ⊤ := by
      refine top_le_iff.mp (prodEqZero.2.ge.trans (adjoin_le_iff.mpr ?_))
      rintro _ ⟨a, rfl⟩
      have h1 : Subfield.closure (Set.range (algebraMap ℚ K) ∪ {x, y}) ≤
          (adjoin AlgebraicClosureCarrier {ι x, ι y}).toSubfield.comap ι := Subfield.closure_le.mpr (by
        rintro _ (⟨q, rfl⟩ | rfl | rfl)
        · simp
        · exact subset_adjoin AlgebraicClosureCarrier {ι _, ι y} (by simp)
        · exact subset_adjoin AlgebraicClosureCarrier {ι x, ι _} (by simp))
      rw [show j a = ι (e a) by simp [ι]]
      exact h1 (hd.2.1.ge (IntermediateField.mem_top (x := e a)))
    obtain ⟨D, hD⟩ := g.aevalEqAlgebraMap.frameCondition AlgebraicClosureCarrier K' (ι x) fun b hc => by
      obtain ⟨c', hc'⟩ := IsAlgClosed.exists_pow_nat_eq (b ^ 8 - c * b ^ 6 - b ^ 2 + c) two_pos
      have h1 : ι y ^ 2 = algebraMap AlgebraicClosureCarrier K' c' ^ 2 := by
        rw [e2, ← map_pow _ c', hc', hc]
        simp
      obtain ⟨w, hw, -⟩ := FunctionFieldCurves.IrreducibleSubmoduleCondition.heightOneSpectrumEqAsIdeal (k := AlgebraicClosureCarrier) (F := K')
      have h2 : adjoin AlgebraicClosureCarrier {ι x, ι y} ≤ ⊥ := adjoin_le_iff.mpr (by
        rintro _ (rfl | rfl)
        · exact hc ▸ IntermediateField.algebraMap_mem _ b
        · rcases sq_eq_sq_iff_eq_or_eq_neg.mp h1 with h | h <;> rw [h]
          exacts [IntermediateField.algebraMap_mem _ c', neg_mem (IntermediateField.algebraMap_mem ⊥ c')])
      obtain ⟨a, rfl⟩ := IntermediateField.mem_bot.mp (h2 (top.ge (IntermediateField.mem_top (x := w))))
      exact hw (isAlgebraic_algebraMap a)
    have submatrixInProof : P.RationalPointInProof ℚ (ι x) := (rat _).mpr ⟨_, rfl⟩
    exact notFinNat g.aevalEqAlgebraMap derivationRatFunc_2 g.val g.place P ⟨ι x, D, hD⟩ l top
      ((map_ne_zero ι).mpr y0Impl) c0 (hm ▸ dvd_pow_self 5 m0.ne') e2 submatrixInProof addBound_3
      (ConeFintypeDecEqLabelData.fieldToAlgebra g.aevalEqAlgebraMap g.schemeInProof g.schemeInProof_5 g.valuationConditionIff g.schemeInProof_11 ℚ K' C j prodEqZero n P _ l 0 (by omega) rat submatrixInProof h)
  refine ⟨C, l.maximalIdeal, h3, Order.one_le_iff_ne_zero.mp (le_iInf₂ fun ν hν => ?_), hl ▸ hT m0, hl ▸ hD⟩
  exact Nat.one_le_cast.mpr (Nat.pos_of_ne_zero fun h => h0 (h ▸ hν))

end Arithmetic.Parshin.SlopeInequality
