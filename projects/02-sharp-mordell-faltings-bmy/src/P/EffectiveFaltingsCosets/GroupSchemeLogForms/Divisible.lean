import P.EffectiveFaltingsCosets.GroupSchemeLogForms.PowEqP
import P.EffectiveFaltingsCosets.GroupSchemeLogForms.ToMulAdditive

namespace AbelianSetting.GrpOverSpecDomainData.ProofCondition_2

open CategoryTheory AlgebraicGeometry MonObj Corollaries.LogCotangent AbelianVariety AbelianSettingCondition_2

theorem surjectiveBasePoint {K : Ground} (G : GrpOverSpecDomainData K) :
    Function.Surjective (basePoint G Algebraic) := by
  intro P
  obtain ⟨s, hs, h⟩ := exists_liftImpl P
  obtain ⟨f, hfsImpl, hf⟩ : ∃ f ∈ s, f ≠ 0 := by
    by_contra hNeInProof
    push Not at hNeInProof
    rw [Ideal.span_eq_bot.2 hNeInProof] at hs
    exact bot_ne_top hs
  obtain ⟨Q, hQ⟩ := h f hfsImpl
  have hle : Submonoid.powers f ≤ IsUnit.submonoid Algebraic :=
    (Submonoid.powers_le (P := IsUnit.submonoid Algebraic)).2 (IsUnit.mk0 f hf)
  let e : Algebraic ≃ₐ[Algebraic] Localization.Away f := IsLocalization.atUnits _ _ hle
  let g : Localization.Away f →ₐ[K] Algebraic := (e.symm : Localization.Away f →ₐ[Algebraic] Algebraic).restrictScalars K
  have hg : g.comp (IsScalarTower.toAlgHom K Algebraic (Localization.Away f)) = AlgHom.id K Algebraic := by
    ext x
    change e.symm (algebraMap Algebraic (Localization.Away f) x) = x
    exact e.symm.commutes x
  refine ⟨specOverImpl g ≫ Q, ?_⟩
  change (specOverImpl g ≫ Q) ≫ G.proj.hom.hom = P
  have hidImpl := specOverIdentity_5 (IsScalarTower.toAlgHom K Algebraic (Localization.Away f)) g
  rw [hg, specOverIdentity_4] at hidImpl
  rw [Category.assoc, hQ, ← Category.assoc]
  exact (congrArg (· ≫ P) hidImpl).symm.trans (Category.id_comp P)

theorem powEqU_5 {t m : ℕ} (hm : m ≠ 0) (u : Fin t → Algebraicˣ) : ∃ v, v ^ m = u := by
  have key (a : Algebraicˣ) : ∃ b : Algebraicˣ, b ^ m = a := by
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (a : Algebraic) (Nat.pos_of_ne_zero hm)
    have hz0Impl : z ≠ 0 := by
      rintro rfl
      rw [zero_pow hm] at hz
      exact a.ne_zero hz.symm
    exact ⟨Units.mk0 z hz0Impl, Units.ext (by simpa using hz)⟩
  choose b hb using key
  exact ⟨fun j => b (u j), funext fun j => by simpa using hb (u j)⟩

theorem divisibleImpl (listsSoundGood : GroundNumberFieldCondition_10) (aevalAevalInProof : GroundAbelianVarietyCondition) (presentation : DependentEqnMvPolynomialDependent)
    (abelianSetting : SpaceIsOpenCondition_5) (pointZeroMem : AddSubgroupPointCondition) (K : Ground) [NumberField K] (G : GrpOverSpecDomainData K)
    (m : ℕ) (hm : m ≠ 0) (P : G.PointImpl) : ∃ Q, Q ^ m = P := by
  obtain ⟨x, hx⟩ := powEqP listsSoundGood aevalAevalInProof presentation abelianSetting pointZeroMem K G.base m hm
    (basePoint G Algebraic P)
  obtain ⟨P₀, rfl⟩ := surjectiveBasePoint G x
  obtain ⟨u, hu⟩ := (G.exact (algebraMap K Algebraic) (P * (P₀ ^ m)⁻¹)).1 (by
    change basePoint G Algebraic (P * (P₀ ^ m)⁻¹) = 1
    rw [map_mul, map_inv, map_pow, hx, mul_inv_cancel])
  obtain ⟨v, rfl⟩ := powEqU_5 hm u
  refine ⟨P₀ * G.submoduleLeSum _ v, ?_⟩
  rw [mul_pow, ← map_pow, hu, mul_comm, inv_mul_cancel_right]

end AbelianSetting.GrpOverSpecDomainData.ProofCondition_2
