import P.EffectiveFaltingsCosets.GroupSchemeLogForms.ProofCondition
import P.EffectiveFaltingsCosets.GroupSchemeLogForms.Preimage
import P.EffectiveFaltingsCosets.GroupSchemeLogForms.Hqhom
import P.EffectiveFaltingsCosets.GroupSchemeLogForms.ProofCondition3Size
import P.EffectiveFaltingsCosets.GroupSchemeLogForms.FEqFinrank

namespace AbelianSetting

open CategoryTheory AlgebraicGeometry MonObj NumberField Module MvPolynomial Corollaries.LogCotangent

open SubgroupOfCondition_2 SubgroupOfCondition ProofCondition_3 in
theorem cutPresentation_4 : ProofCondition_3 := by
  classical
  intro aevalAevalInProof cut presentation abelianSetting aevalAevalCut α h K _ A r c X hX
  obtain ⟨n', σ, hEqInvOfMulEqOneLeftIdentity, hσ⟩ := cut K A r c X hX
  obtain ⟨n, ρ, ω, G, f, hρ, span, closed, hΛ, hf⟩ := mvPolynomialIffEtaleCoordinates aevalAevalInProof presentation c
  obtain ⟨g, θ, hdata, hframesInProof, hMulGt_2⟩ := finrankBound_16 ω G σ
  have hirr := algebraicInProof abelianSetting hρ hΛ hf
  obtain ⟨FractionRingMvPolynomialCarrier, _, _, o, ξ, applyNonneg_2, aevalInProof_92, hadj, hξ⟩ := ncardEqAlgebraMap (E := Algebraic) hρ hirr
  have hgen := formsInProof_4 (ω := ω) hρ hΛ applyNonneg_2 aevalInProof_92 hadj fun q m hq =>
    aevalEqZero_10 hρ hirr applyNonneg_2 hξ hq
  refine ⟨g, fun d => (aevalAevalCut K r (Fin n) ρ ω G (α (g + d)) Algebraic).toFinset.image (preimageImpl f),
    fun F _ hKLeF P m z hP hm hz => ?_⟩
  let : Algebra K F := (IntermediateField.inclusion hKLeF).toRingHom.toAlgebra
  have : IsScalarTower K F Algebraic := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsAlgClosure F Algebraic := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ) F⟩
  have hMStrictBound_2 : (m • f (.ofMul P)).SrcCompatAevalIffTgtData fun l => algebraMap F Algebraic (z l) := by
    rw [← map_nsmul, ← ofMul_pow]
    exact (hf _ _).2 hz
  obtain ⟨H, Q, F', _, y, hH, hQ, hPQ, diteEqLeftOfEqTrue, hdegImpl, hFinrankIdentity⟩ := h g K θ r (Fin n) (Fin n') ρ hρ ω G span closed hΛ
    hdata hframesInProof FractionRingMvPolynomialCarrier o ξ hgen σ hEqInvOfMulEqOneLeftIdentity hMulGt_2 F Algebraic (f (.ofMul P)) m z ((subringIffEval hf hσ P).2 hP) hm hMStrictBound_2
  obtain ⟨F'', _, y'', hFY, hBaseChangeEqAdd, hrank, carrierInProof_15⟩ := fEqFinrank_2 F' y
  have hfQImpl : f (.ofMul (f.symm Q).toMul) = Q := f.apply_symm_apply Q
  refine ⟨preimageImpl f H, Finset.mem_image.2 ⟨H, by simpa using hH, rfl⟩, (f.symm Q).toMul, F'', ‹_›, y'',
    hFY, (hf _ _).1 ?_, ?_, fun b hb => ?_, ?_, ?_⟩
  · rw [hfQImpl]
    simpa only [hBaseChangeEqAdd] using hQ
  · rw [mem_preimageImpl, ofMul_mul, map_add, ofMul_inv, map_neg, hfQImpl, neg_add_eq_sub]
    exact hPQ
  · rw [← subringIffEval hf hσ, ofMul_mul, map_add, hfQImpl]
    exact diteEqLeftOfEqTrue _ ((mem_preimageImpl f H b).1 hb)
  · rw [hrank, mul_comm]
    exact Nat.mul_le_mul_right _ hdegImpl
  · rw [carrierInProof_15]
    exact hFinrankIdentity

end AbelianSetting
