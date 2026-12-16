import P.EffectiveFaltingsCosets.GroupSchemeLogForms.ProofCondition
import P.EffectiveFaltingsCosets.GroupSchemeLogForms.ProofCondition3Size
import P.EffectiveFaltingsCosets.GroupSchemeLogForms.Divisible
import P.EffectiveFaltingsCosets.GenericPointSpecialisation.ExistsIsGenericPoint
import P.EffectiveFaltingsCosets.GroupSchemeLogForms.CutPresentation

namespace AbelianSetting.GrpOverSpecDomainData

open CategoryTheory AlgebraicGeometry MonObj NumberField Module MvPolynomial Corollaries.LogCotangent

open ProofCondition_2 AbelianSetting.SubgroupOfCondition_2 SubgroupOfCondition_2 in
theorem presentationFinite : ProofCondition_2 := by
  intro listsSoundGood aevalAevalInProof presentation abelianSetting pointZeroMem embedsHchartIff finite α β h K _ G
  obtain ⟨r, n, c, ρ, ω, H, e, hρ, span, closed, hΛ, he, hCutEqMin⟩ := embedsHchartIff K G
  have hdivImpl : ∀ m : ℕ, m ≠ 0 → ∀ p : H.Point Algebraic, ∃ q, m • q = p := by
    intro m hm p
    obtain ⟨Q, hQ⟩ := divisibleImpl listsSoundGood aevalAevalInProof presentation abelianSetting pointZeroMem K G m hm (e.symm p).toMul
    exact ⟨e (.ofMul Q), by rw [← map_nsmul, ← ofMul_pow, hQ, ofMul_toMul, AddEquiv.apply_symm_apply]⟩
  obtain ⟨L, _, _, o, ζ, hgen⟩ := exists_isGenericPoint pointZeroMem hρ H span closed hdivImpl
  refine ⟨r + 1, c, fun X hX => ?_⟩
  obtain ⟨n', σ, hEqInvOfMulEqOneLeftIdentity, hσ⟩ := hCutEqMin X hX
  obtain ⟨g, θ, hdata, hframesInProof, sizedInProof_31⟩ := AbelianSetting.ProofCondition_3.finrankBound_16 ω H σ
  have hfin := finite K r (Fin n) ρ ω H (α g) Algebraic
  refine ⟨g, (hfin.image (preimageImpl e)).toFinset, fun F _ hKLeF P z hz hP => ?_⟩
  let : Algebra K F := (IntermediateField.inclusion hKLeF).toRingHom.toAlgebra
  have : IsScalarTower K F Algebraic := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsAlgClosure F Algebraic := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ) F⟩
  obtain ⟨H', Q', F', hF', y, hHImpl, hQ', hPQ, hon, hdegImpl, hFinrankIdentity⟩ := h g K θ r (Fin n) (Fin n') ρ hρ ω H span closed
    hdata hframesInProof L o ζ hgen σ hEqInvOfMulEqOneLeftIdentity sizedInProof_31 F Algebraic z (e (.ofMul P)) ((he P _).2 hz) ((hσ P).1 hP)
  have hQe : e (.ofMul (e.symm Q').toMul) = Q' := by rw [ofMul_toMul, AddEquiv.apply_symm_apply]
  refine ⟨preimageImpl e H', (Set.Finite.mem_toFinset _).2 ⟨H', hHImpl, rfl⟩, (e.symm Q').toMul, F'.restrictScalars ℚ, hF',
    fun l => y l, fun x hx => F'.algebraMap_mem ⟨x, hx⟩, (he _ _).1 (by rw [hQe]; exact hQ'), ?_, fun b hb => ?_, ?_, ?_⟩
  · rw [mem_preimageImpl, ofMul_mul, ofMul_inv, map_add, map_neg, hQe, neg_add_eq_sub]
    exact hPQ
  · rw [hσ, ofMul_mul, map_add, hQe]
    exact hon _ ((mem_preimageImpl e H' b).1 hb)
  · calc finrank ℚ (F'.restrictScalars ℚ) = finrank ℚ F * finrank F F' := (finrank_mul_finrank ℚ F F').symm
      _ ≤ α g * finrank ℚ F := by rw [mul_comm]; exact Nat.mul_le_mul_right _ hdegImpl
  · rw [← ofMulEq hΛ]
    exact hFinrankIdentity

end AbelianSetting.GrpOverSpecDomainData
