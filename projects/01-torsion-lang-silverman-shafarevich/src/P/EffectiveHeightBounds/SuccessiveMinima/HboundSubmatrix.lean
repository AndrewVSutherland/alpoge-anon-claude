import P.EffectiveHeightBounds.SuccessiveMinima.ArithmeticFixedDegreeCondition2

noncomputable section
namespace Arithmetic.FixedDegree
open NumberField Matrix

theorem hboundSubmatrix : ArithmeticFixedDegreeCondition_19 := by
  intro argumentInProof_33 cardFinset_2 F ι _ _ _ _ n M Φ G w o hG hinj hdetImpl hint hbound
  obtain ⟨τ, hτ, -, hsetImpl⟩ := argumentInProof_33 F ι n M Φ w hinj hdetImpl hint
  have injectiveIndex_3 := cardFinset_2 F n ((Φ w * M).submatrix τ id) w G (hG.trans hsetImpl) hτ
    (fun i k => hint (τ i) k)
  have hpos : 0 < w ((Φ w * M).submatrix τ id).det := FinitePlace.pos_iff.mpr hτ
  calc Real.exp (-o) = (Real.exp o)⁻¹ := Real.exp_neg o
    _ ≤ (w ((Φ w * M).submatrix τ id).det)⁻¹ := inv_anti₀ hpos (hbound τ)
    _ ≤ _ := injectiveIndex_3

end Arithmetic.FixedDegree
