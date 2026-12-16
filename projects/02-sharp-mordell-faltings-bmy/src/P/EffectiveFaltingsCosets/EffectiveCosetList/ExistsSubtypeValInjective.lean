module
public import P.EffectiveFaltingsCosets.GenericPointSpecialisation.NNeAddSubgroup

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.GCondition_2

theorem existsSubtypeValInjective (S : UltrafilterTendstoTendstoCharZero) {Ω : Type} [Field Ω] [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω]
    {A : Subalgebra S.E Ω} (φ : A →ₐ[S.E] S.E) (hunit : ∀ a : A, φ a ≠ 0 → IsUnit a)
    {submoduleBinaryPolynomial : S.G.Point Ω} {ξ : Fin (S.r + 1) → Ω} (hAMembership_2 : ∀ l, ξ l ∈ A) (hPW : submoduleBinaryPolynomial.SrcCompatAevalIffTgtData ξ) {P : S.G.Point S.E}
    (hP : P.SrcCompatAevalIffTgtData fun l => φ ⟨ξ l, hAMembership_2 l⟩) (R : ℕ) {o' : Fin (S.r + 1)} {finiteIndexInProof : Fin (S.r + 1) → Ω}
    (hAevalIffEval : (R • submoduleBinaryPolynomial).SrcCompatAevalIffTgtData finiteIndexInProof) (ho' : finiteIndexInProof o' = 1)
    (hAevalNeZero_3 : ∀ (a : A) (l : Fin (S.r + 1)), (a : Ω) * finiteIndexInProof l = 1 → φ a ≠ 0) :
    ∃ finiteIndexInProof_80 : ∀ l, finiteIndexInProof l ∈ A, (R • P).SrcCompatAevalIffTgtData fun l => φ ⟨finiteIndexInProof l, finiteIndexInProof_80 l⟩ := by
  classical
  obtain ⟨J, hJImpl, -⟩ := S.realEqCell A.val Subtype.val_injective φ
  have hmem : (submoduleBinaryPolynomial, P) ∈ J := (hJImpl submoduleBinaryPolynomial P).2 ⟨fun l => ⟨ξ l, hAMembership_2 l⟩, hPW, hP⟩
  have hNsmulMemIdentity : (R • submoduleBinaryPolynomial, R • P) ∈ J := by simpa using J.nsmul_mem hmem R
  obtain ⟨z, hzWImpl, hzPImpl⟩ := (hJImpl _ _).1 hNsmulMemIdentity
  obtain ⟨u, -, hu⟩ := hzWImpl.existsAlgebraMapRange hAevalIffEval
  have hFromSpecIdentity_2 : ∀ l, finiteIndexInProof l = u * (z l : Ω) := fun l => by simp [hu]
  obtain ⟨hMap_291, heightOneSpectrum_6⟩ : ∃ hMap_291, φ (z hMap_291) ≠ 0 := by
    by_contra h
    push Not at h
    exact hzPImpl.lamNeZero (funext h)
  obtain ⟨v, hvImpl⟩ := hunit _ heightOneSpectrum_6
  have hzo : φ (z o') ≠ 0 := by
    have h1 : ((z o' * ↑v⁻¹ : A) : Ω) * finiteIndexInProof hMap_291 = 1 := by
      have hvv : ((v : A) : Ω) * ((↑v⁻¹ : A) : Ω) = 1 := by
        rw [← Subalgebra.coe_mul, Units.mul_inv, Subalgebra.coe_one]
      rw [hFromSpecIdentity_2, Subalgebra.coe_mul, ← hvImpl]
      calc (z o' : Ω) * ((↑v⁻¹ : A) : Ω) * (u * ((v : A) : Ω)) = u * (z o' : Ω) * (((v : A) : Ω) * ((↑v⁻¹ : A) : Ω)) := by ring
        _ = 1 := by rw [hvv, mul_one, ← hFromSpecIdentity_2, ho']
    have h2 := hAevalNeZero_3 _ hMap_291 h1
    rw [map_mul] at h2
    exact left_ne_zero_of_mul h2
  obtain ⟨w, hw⟩ := hunit _ hzo
  have hwu : (((w⁻¹ : Aˣ) : A) : Ω) = u := by
    have h1 : u * (z o' : Ω) = 1 := by rw [← hFromSpecIdentity_2, ho']
    have h2 : (((w⁻¹ : Aˣ) : A) : Ω) * (z o' : Ω) = 1 := by
      rw [← hw, ← Subalgebra.coe_mul, Units.inv_mul, Subalgebra.coe_one]
    have hz0Impl : (z o' : Ω) ≠ 0 := right_ne_zero_of_mul_eq_one h1
    exact mul_right_cancel₀ hz0Impl (h2.trans h1.symm)
  have hAevalEqBy : ∀ l, finiteIndexInProof l ∈ A := fun l => by
    rw [hFromSpecIdentity_2, ← hwu]
    exact A.mul_mem (SetLike.coe_mem _) (SetLike.coe_mem _)
  refine ⟨hAevalEqBy, ?_⟩
  have hfunImpl : (fun l => φ ⟨finiteIndexInProof l, hAevalEqBy l⟩) = φ ((w⁻¹ : Aˣ) : A) • fun l => φ (z l) := by
    funext l
    have : (⟨finiteIndexInProof l, hAevalEqBy l⟩ : A) = ((w⁻¹ : Aˣ) : A) * z l := Subtype.ext (by simp [hFromSpecIdentity_2, hwu])
    simp [this, map_mul]
  rw [hfunImpl]
  refine hzPImpl.smul ?_
  exact ((w⁻¹).isUnit.map φ).ne_zero

end Corollaries.LogCotangent.GCondition_2
