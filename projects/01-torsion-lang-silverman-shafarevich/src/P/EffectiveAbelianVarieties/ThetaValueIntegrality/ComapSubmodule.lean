import P.EffectiveAbelianVarieties.ThetaValueIntegrality.IntegralAt
import P.EffectiveAbelianVarieties.ThetaValueIntegrality.IsLocalRingEqComap
import P.EffectiveAbelianVarieties.ComplexUniformization.Chart

namespace ExplicitAbelianVarieties

open GaloisIsCommMonObjOfIsProperOfTheory NumberField MvPolynomial ChartsAndUniformization TensorProduct

theorem SubringGeneratesReducedActionData.comapSubmodule {K : snocLast} {A : OverSpecGrpGaloisData K} {ι F Ω : Type} [Field F] [Field Ω] {c : MatrixLinearIndependentCondition A.X ι} {O : Subring K}
    {π : O} {i : K →+* F} (ψ : F →+* Ω) {T : Subring Ω} (law : SubringGeneratesReducedActionData c O π (ψ.comp i) T) :
    SubringGeneratesReducedActionData c O π i (T.comap ψ) := by
  let c' : OverSpecOpensData A.X ι := ⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8⟩
  have gen : ∀ {x : ι → F}, GeneratesInProof (T.comap ψ) x 1 ↔ GeneratesInProof T (fun k => ψ (x k)) 1 := by simp [GeneratesInProof]
  have co : ∀ {P : Pt A i} {x}, c.AevalIdentityCondition P.xIdentity_2 x →
      c.AevalIdentityCondition (Pt.map A ψ rfl P).xIdentity_2 fun k => ψ (x k) := fun h => OverSpecOpensData.IsHomogeneousCoordsOf.map c' ψ h
  refine ⟨fun P Q x y hx hy mvPolynomialInProof_10 gy => ?_, fun Φ Ψ n m hΦ hΨ rel P x hx mvPolynomialInProof_10 => ?_⟩
  · obtain ⟨z', hz', -, all, j, ne, inv⟩ := law.sub _ _ _ _ (co hx) (co hy) (gen.1 mvPolynomialInProof_10) (gen.1 gy)
    obtain ⟨z, hz⟩ := c'.existsRelativeInequalityAt (P - Q).xIdentity_2
    obtain ⟨a, rfl⟩ := (OverSpecOpensData.IsHomogeneousCoordsOf.smul c' (co hz)).1 (map_sub (Pt.map A ψ rfl) P Q ▸ hz')
    have z₀ : z j ≠ 0 := fun h => ne (by simp [h])
    refine ⟨(Units.mk0 _ z₀)⁻¹ • z, (OverSpecOpensData.IsHomogeneousCoordsOf.smul c' hz).2 ⟨_, rfl⟩, one_ne_zero, fun k => ?_, j,
      by simp [Units.smul_def, z₀]⟩
    refine Subring.mem_comap.2 (Set.mem_of_eq_of_mem ?_ (mul_mem (all k) inv))
    simp [Units.smul_def, field]
  · have := law.reduced Φ Ψ n m hΦ hΨ rel _ _ (co hx) (gen.1 mvPolynomialInProof_10)
    rwa [Subring.mem_comap, map_div₀, eval₂_comp_left]

theorem lawAlgebraMap : NumberFieldAlgebraicNumbersCondition_9 := by
  intro K _ A w E e ι c π law F _ _ _ _ R _ hR
  let := (e.comp (algebraMap K AlgebraicNumbers)).toAlgebra
  have : Algebra.IsAlgebraic ℚ AlgebraicNumbers := AlgebraicClosure.isAlgebraic ℚ
  have : Algebra.IsAlgebraic K AlgebraicNumbers := .tower_top (K := ℚ) K
  obtain ⟨ψ⟩ := existsIsTranscendenceBasisMap K F
  have hw : w = AlgebraicNumberSetting.PadicAlgClNormedFieldTheory.isPrimeIffEval (E.e.comp (algebraMap K AlgebraicNumbers)) := by
    ext z
    exact E.above z
  obtain ⟨T, _, rfl, hT⟩ := isLocalRingEqComap ψ ⟨e, fun _ => rfl⟩ (S := padicEmbeddingValuationSubring E.e) hR (Subring.ext fun z =>
    (AlgebraicNumberSetting.PadicAlgClNormedFieldTheory.valuationIffNorm_2 (E.e.comp (algebraMap K AlgebraicNumbers))).symm.trans (hw ▸ .rfl))
  exact .comapSubmodule _ (ψ.comp_algebraMap.symm ▸ law T hT)

end ExplicitAbelianVarieties
