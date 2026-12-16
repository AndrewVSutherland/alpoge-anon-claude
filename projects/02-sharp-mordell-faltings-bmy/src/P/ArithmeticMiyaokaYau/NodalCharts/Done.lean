import P.ArithmeticMiyaokaYau.NodalCharts.SmoothCurveHeightOneSpectrum2
import P.ArithmeticMiyaokaYau.NodalCharts.COfNatRevAtLe
import P.ArithmeticMiyaokaYau.NodalCharts.NotFinNat
import P.ArithmeticMiyaokaYau.NodalCharts.DerivationPrimeSpectrumCondition
import P.ArithmeticMiyaokaYau.NodalCharts.ReverseSquarefree

noncomputable section

namespace Arithmetic.Parshin.ValuationIdentityCondition

open SmoothCurve Polynomial IntermediateField NumberField DynamicalSetting ToLinearMapSmulEqZModAddRightData
open ToLinearMapSmulEqZModAddRightData.valuationSubringIsUnit (valuationSubringInProof_15 isUnitInProof_5 notIsUnitValuationSubring comapAtTop squarefreeInProof)

theorem done (g : ConeFintypeDecEqLabelData.DomIntegralIdentityFinFaceData) (derivationRatFunc_2 : FunctionFieldCurves.NodalReduction.FramePlaceCondition) (hb : IndependentGeneratorDimensionData) (hj : NodalFamilyLemmas.PresentationDerivationCondition)
    (hr : NodalFamilyLemmas.ComplexCarrier) (hc : NodalFamilyLemmas.MatrixMvPolynomialCondition_2) (hs : NodalFamilyLemmas.DerivationConditionIdealCondition) : SmoothCurveHeightOneSpectrum := by
  obtain ⟨K, _, _, x, y, hd, hdr, hK, hli, hreg⟩ :=
    adjoinRoot_2 hb (A.map valuationSubringInProof_15.subtype) valuationSubringSubtype.squarefree (by rw [monicInProof_8.natDegree_map, natDegreeIdentity_2])
  have isRelPrimeBind : IsCoprime A.reverse A.reverse.derivative := reverseEqB ▸ isCoprimeDerivative
  have hIsUnitEqFrame : IsUnit (A.coeff 8) := coeffEqOne_3 ▸ isUnit_one
  have sq := squarefreeInProof _ 8 hIsUnitEqFrame valuationSubringSubtype.squarefree
  have a1 : A.coeff 0 ∈ IsLocalRing.maximalIdeal valuationSubringInProof_15 ^ 2 := by
    rw [coeffIdentity_65, show (25 : valuationSubringInProof_15) = 5 ^ 2 by norm_num]
    exact Ideal.pow_mem_pow notIsUnitValuationSubring 2
  have a0 : A.coeff 0 ≠ 0 := fun h => by
    have := congrArg valuationSubringInProof_15.subtype (coeffIdentity_65 ▸ h)
    rw [map_ofNat, map_zero] at this
    norm_num at this
  obtain ⟨C, ⟨e⟩, hT⟩ := fieldEquivMatrixCondition hb (pushNotInProof hr hc hs) hc two_pos hK hd.1
    (presMvPolynomial hj letIHaveI ℚ K valuationSubringInProof_15 x y A isUnitInProof_5 hd sq ⟨8, hIsUnitEqFrame⟩ formallyUnramifiedLocalization)
    (presMvPolynomial hj letIHaveI ℚ K valuationSubringInProof_15 x⁻¹ (y / x ^ 4) A.reverse isUnitInProof_5
      (reverseIdentity (f := valuationSubringInProof_15.subtype) Subtype.val_injective A ▸ hdr) (Separable.squarefree isRelPrimeBind)
      ⟨0, by rw [reverseEqB, coeffEqOne_4]; exact isUnit_one⟩ (formallyUnramifiedIdeal_2 _ isRelPrimeBind)) isRelPrimeBind
    (presIdealIdentity hj letIHaveI isUnitInProof_5 hd sq formallyUnramifiedLocalization idealMembership_3 a0 a1 coeffEqZero_15) fun k _ _ =>
      Set.encard_le_one_iff.mpr fun c d h h' => (aevalIdentity_13 k c h.1 h.2).trans (aevalIdentity_13 k d h'.1 h'.2).symm
  obtain ⟨l, addBound_3, hl⟩ := notInPrime.maximalIdealIdentity_2 g.place
  replace addBound_3 : l 25 < 1 := by
    rw [show (25 : ℚ) = 5 ^ 2 by norm_num, map_pow]
    exact pow_lt_one₀ (apply_nonneg l 5) addBound_3 two_ne_zero
  have h3 := genusBound_2 hb C K e hK _ hli hreg
  have h0 : ¬SchemeIsIntegralCondition_2 C (l.maximalIdeal.valuation ℚ).valuationSubring 0 := fun h => by
    obtain ⟨n, z, G, hG⟩ := ConeFintypeDecEqLabelData.isAlgebraicField g.schemeInProof ℚ C
    obtain ⟨K', _, _, _, _, j, P, prodEqZero, gen, -, -, rat⟩ :=
      ConeFintypeDecEqLabelData.schemeTower g.schemeInProof g.schemeInProof_5 g.detIdentityLeM g.schemeInProof_3 g.schemeInProof_6 g.towerImpl ℚ C n z G hG
    let ι : K →+* K' := j.comp e.symm.toRingEquiv.toRingHom
    have e2 : ι y ^ 2 = ι x ^ 8 - 25 * ι x ^ 6 - ι x ^ 2 + 25 := by
      rw [← map_pow, hd.2.2.1, valuationSubringEqPow]
      simp [map_ofNat]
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
    obtain ⟨D, hD⟩ := g.aevalEqAlgebraMap.frameCondition AlgebraicClosureCarrier K' (ι x) fun c hc => by
      obtain ⟨c', hc'⟩ := IsAlgClosed.exists_pow_nat_eq (c ^ 8 - 25 * c ^ 6 - c ^ 2 + 25) two_pos
      have h1 : ι y ^ 2 = algebraMap AlgebraicClosureCarrier K' c' ^ 2 := by
        rw [e2, ← map_pow _ c', hc', hc]
        simp [map_ofNat]
      obtain ⟨w, hw, -⟩ := FunctionFieldCurves.IrreducibleSubmoduleCondition.heightOneSpectrumEqAsIdeal (k := AlgebraicClosureCarrier) (F := K')
      have h2 : adjoin AlgebraicClosureCarrier {ι x, ι y} ≤ ⊥ := adjoin_le_iff.mpr (by
        rintro _ (rfl | rfl)
        · exact hc ▸ IntermediateField.algebraMap_mem _ c
        · rcases sq_eq_sq_iff_eq_or_eq_neg.mp h1 with h | h <;> rw [h]
          exacts [IntermediateField.algebraMap_mem _ c', neg_mem (IntermediateField.algebraMap_mem ⊥ c')])
      obtain ⟨a, rfl⟩ := IntermediateField.mem_bot.mp (h2 (top.ge (IntermediateField.mem_top (x := w))))
      exact hw (isAlgebraic_algebraMap a)
    have submatrixInProof : P.RationalPointInProof ℚ (ι x) := (rat _).mpr ⟨_, rfl⟩
    exact notFinNat g.aevalEqAlgebraMap derivationRatFunc_2 g.val g.place P ⟨ι x, D, hD⟩ l top
      ((map_ne_zero ι).mpr fun h => hd.2.2.2 (h ▸ zero_mem _)) e2 submatrixInProof addBound_3
      (ConeFintypeDecEqLabelData.fieldToAlgebra g.aevalEqAlgebraMap g.schemeInProof g.schemeInProof_5 g.valuationConditionIff g.schemeInProof_11 ℚ K' C j prodEqZero n P _ l 0 (by omega) rat submatrixInProof h)
  exact ⟨C, l.maximalIdeal, h3, hl ▸ hT, h0, fun h => h0 (g.schemeInProof_7 ℚ C _ (hl ▸ comapAtTop) h)⟩

end Arithmetic.Parshin.ValuationIdentityCondition
