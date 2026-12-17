import P.EffectiveAbelianVarieties.ComplexUniformization.ExistsFinrankBoundLaw
import P.EffectiveAbelianVarieties.RiemannForms.AlgebraMapAlgebraicNumbers
import P.EffectiveAbelianVarieties.ThetaValueIntegrality.IdealMvPolynomialCutMoveDataTor

namespace ExplicitAbelianVarieties

open GaloisIsCommMonObjOfIsProperOfTheory

theorem algebraicNumbersIff_3 (K : snocLast) [NumberField K] {e : AlgebraicNumbers →+* ℂ} {g m : ℕ} {f : (Fin g → ℂ) → Fin m → ℂ} {Λ}
    (h : AddSubgroupDifferentiableData f Λ) (alg : ∀ (n : ℕ) z, n ≠ 0 → n • z ∈ Λ → ∃ y, IdealSpanCondition e y (f z))
    (intermediateFieldAlgebraicNumbers : ∀ σ : GaloisIsCommMonObjOfIsProperOfTheory.submoduleMatrix_2 (e '' K),
      (∃ a : ℂ, σ.1 ∘ f 0 = a • f 0) ∧ ∀ z, ∃ z', ∃ a : ℂ, σ.1 ∘ f z = a • f z') :
    ∃ (A : OverSpecGrpGaloisData K) (F : AlgebraicNumbersChartOpensComplex A e g) (c : MatrixLinearIndependentCondition A.X (Fin m)) (T : (Fin g → ℂ) ≃ₗ[ℂ] (Fin g → ℂ)),
      (∀ z, F.exp (T z) = 0 ↔ z ∈ Λ) ∧ (∀ y z, IdealSpanCondition e y (f z) → ∃ P, Pt.map A e rfl P = F.exp (T z)) ∧
        (∀ (P : MatrixMvPolynomialMatrixZeroLocus A) y z, Pt.map A e rfl P = F.exp (T z) → (c.AevalIdentityCondition P.xIdentity_2 y ↔ IdealSpanCondition e y (f z))) ∧
        ∀ (P : MatrixMvPolynomialMatrixZeroLocus A) (y : Fin m → AlgebraicNumbers) (s : DualCondition K), c.AevalIdentityCondition P.xIdentity_2 y →
          (s • P = P ↔ ∀ i j, s.1 (y i / y j) = y i / y j) := by
  have tor : ChartsAndUniformization.DimFinrankCondition e Λ f := ⟨h.1, h.2, h.4, h.3, h.5, fun z n n₀ k =>
    (alg n z n₀ k).elim fun y ⟨c, _, q⟩ => ⟨c, y, q⟩⟩
  obtain ⟨B, c, u, hu⟩ := tor.rangeIdentity_10 K fun σ hσ => by
    let τ : GaloisIsCommMonObjOfIsProperOfTheory.submoduleMatrix_2 (e '' K) := ⟨σ, by rintro _ ⟨x, hx, rfl⟩; exact hσ x hx⟩
    refine existsFinrankBoundLaw tor (intermediateFieldAlgebraicNumbers τ).2 (fun w => ?_) (intermediateFieldAlgebraicNumbers τ).1
    obtain ⟨z, a, q⟩ := (intermediateFieldAlgebraicNumbers τ⁻¹).2 w
    refine ⟨z, (σ a)⁻¹, funext fun i => ?_⟩
    rw [Pi.smul_apply, smul_eq_mul, eq_inv_mul_iff_mul_eq₀ ((map_ne_zero σ).2 (ChartsAndUniformization.cNeZero_2 tor q)), ← map_mul]
    exact (congrArg σ (congrFun q i)).symm.trans (σ.apply_symm_apply _)
  obtain rfl : dim ⟨B.X, B.grp, B.proper, B.integral⟩ = g := (hu.dim tor).trans (by simp)
  obtain ⟨F⟩ := ((algebraMapAlgebraicNumbers K).2 ⟨B.X, B.grp, B.proper, B.integral⟩ e).1
  obtain ⟨T, hT⟩ := hu.exp tor (w := F.exp) ⟨F.parameterExp.1, F.parameterExp.2, F.parameterExp.3, F.parameterExp.4⟩
  have rep (z) : F.exp (T.symm.toLinearEquiv z) = u z := (hT _).trans (congrArg u (by simp))
  refine ⟨⟨B.X, B.grp, B.proper, B.integral⟩, F, ⟨c.U, c.t, c.existsDifferentiableOnMetric, c.cover, c.one, c.inf, c.mul, c.gen⟩,
    T.symm.toLinearEquiv, fun z => ?_, fun y z ⟨a, _, q⟩ => ?_, fun P y z hP => ⟨fun k => ?_, fun ⟨a, a₀, q⟩ => ?_⟩,
    fun P y s (k : c.IsHomogeneousCoordsOf P.xIdentity_2 y) => ?_⟩
  · rw [rep]
    exact SetLike.ext_iff.1 hu.ker _
  · rw [rep]
    exact (hu.aMemIntermediateField z).2 ⟨a, y, q⟩
  · obtain ⟨a, q⟩ := ((hP.trans (rep z)).symm ▸ hu.co z).smul.1 (ChartsAndUniformization.OverSpecOpensData.IsHomogeneousCoordsOf.map c e k)
    exact ⟨(a : ℂ)⁻¹, inv_ne_zero a.ne_zero, (eq_inv_smul_iff₀ a.ne_zero).2 q.symm⟩
  · obtain ⟨Q, hQ, hQ'⟩ := ChartsAndUniformization.OverSpecOpensData.IsHomogeneousCoordsOf.sizeBound c (algebraMap K AlgebraicNumbers) e (P := (u z).hom)
      ((hu.co z).smul.2 ⟨Units.mk0 a⁻¹ (inv_ne_zero a₀), (eq_inv_smul_iff₀ a₀).2 q.symm⟩)
    obtain rfl : Q = P := ChartsAndUniformization.injectiveTensorProduct B e ((AllData.Pt.ext hQ').trans (hP.trans (rep z)).symm)
    exact hQ
  · have k' : c.IsHomogeneousCoordsOf (s • P).xIdentity_2 fun i => s.1 (y i) := ChartsAndUniformization.OverSpecOpensData.IsHomogeneousCoordsOf.map c (s.1 : AlgebraicNumbers →+* AlgebraicNumbers) k
    refine ⟨fun q i j => ?_, fun q => ChartsAndUniformization.OverSpecOpensData.IsHomogeneousCoordsOf.ext c (P := (s • P).hom) (Q := P.hom) k' ?_⟩
    · obtain ⟨a, ha⟩ := k.smul.1 (q ▸ k')
      rw [map_div₀, congrFun ha i, congrFun ha j]
      exact mul_div_mul_left _ _ a.ne_zero
    · obtain ⟨j, -, u, -⟩ := id k
      refine k.smul.2 ⟨Units.mk0 _ (div_ne_zero ((map_ne_zero s.1).2 u.ne_zero) u.ne_zero), funext fun i => ?_⟩
      have := q i j
      rw [map_div₀, div_eq_iff ((map_ne_zero s.1).2 u.ne_zero)] at this
      exact this.trans (div_mul_comm ..)

end ExplicitAbelianVarieties
