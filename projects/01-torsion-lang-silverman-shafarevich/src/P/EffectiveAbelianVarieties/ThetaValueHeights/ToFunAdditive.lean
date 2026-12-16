import P.EffectiveAbelianVarieties.ThetaValueHeights.ExplicitInequalities
import P.EffectiveAbelianVarieties.ThetaValueHeights.HomComp
import P.EffectiveAbelianVarieties.RiemannForms.IffMatrix

namespace ExplicitAbelianVarieties.ThetaHeights

open ThetaCharacteristics.K ChartsAndUniformization Matrix GaloisIsCommMonObjOfIsProperOfTheory CategoryTheory AlgebraicGeometry MonObj ThetaConstants.repEqZero

namespace GrpCoverCondition

variable {K : snocLast} {A : OverSpecGrpGaloisData K} {R : Type} [CommRing R] {i : K →+* R}

noncomputable def toFunAdditive_2 (f : A.X ⟶ A.X) [IsMonHom f] : Pt A i →+ Pt A i where
  toFun P := Additive.ofMul (P.hom ≫ f)
  map_zero' := one_comp f
  map_add' P Q := mul_comp P.hom Q.hom f

theorem limitsPullback_3 (f : A.X ⟶ A.X) [IsMonHom f] :
    AllData.CommuteSubmoduleCompletionData (A := comapIffValuation A) (B := comapIffValuation A) (toFunAdditive_2 f : MatrixMvPolynomialMatrixZeroLocus A →+ MatrixMvPolynomialMatrixZeroLocus A) :=
  ⟨Limits.pullback.fst _ _ ≫ f.left, by rw [Category.assoc, Over.w, Limits.pullback.condition],
    fun P s h₁ _ => by
      rw [← Category.assoc, h₁]
      rfl⟩

theorem algebraicNumbersAlgebraMap_2 (f : A.X ⟶ A.X) [IsMonHom f]
    (h : AllData.CommuteSubmoduleCompletionData (A := comapIffValuation A) (B := comapIffValuation A) (toFunAdditive_2 f : MatrixMvPolynomialMatrixZeroLocus A →+ MatrixMvPolynomialMatrixZeroLocus A))
    (e : AlgebraicNumbers →+* ℂ) (P : AllData.Pt (comapIffValuation A) (e.comp (algebraMap K AlgebraicNumbers))) :
    (AllData.R1Impl.ext h e rfl rfl P).xIdentity_2 = P.xIdentity_2 ≫ f.left := by
  have hm : AllData.R1Impl.xIdentity_2 h = Limits.pullback.fst _ _ ≫ f.left := AllData.R1Impl.mvPolynomialIdentity_66
    ((AllData.R1Impl.xIdentityEqPullback h).trans (by
      rw [Category.assoc, Over.w]
      exact Limits.pullback.condition.symm))
    (fun P => (AllData.R1Impl.ringHomEqXIdentity h P).trans (by rw [AllData.R1Impl.pullbackEqXIdentity_assoc]; rfl))
  change AllData.R1Impl.freeAlgebraLePow e rfl P ≫ AllData.R1Impl.xIdentity_2 h = _
  rw [hm, AllData.R1Impl.pullbackEqXIdentity_assoc]

end GrpCoverCondition

open GrpCoverCondition in
theorem lawMatrix : GrpCoverCondition := by
  intro K _ A e m c U t u x k Z X f law
  obtain ⟨T, hT⟩ : ∃ T : Matrix (Fin (dim A)) (Fin (dim A)) ℂ, ∀ z,
      (u (T *ᵥ z)).xIdentity_2 = (u z).xIdentity_2 ≫ f.hom.hom.left := by
    have h := limitsPullback_3 (A := A) f.hom.hom
    obtain ⟨T, hT⟩ := matrixInProof_277 (A := comapIffValuation A) (B := comapIffValuation A) (e := e) (t := t) (t' := t)
      (u := u) (u' := u) h ⟨x.1, x.2, x.3, x.4⟩ ⟨x.1, x.2, x.3, x.4⟩
    exact ⟨T, fun z =>
      (congrArg AllData.Pt.xIdentity_2 (hT z)).symm.trans (algebraicNumbersAlgebraMap_2 f.hom.hom h e (u z))⟩
  obtain ⟨E, hE⟩ := Z.pNeEval.algebraMapEqAeval
  set M := Z.linear⁻¹ * T * Z.linear with hM
  let real : V (Fin (dim A)) →ₗ[ℝ] V (Fin (dim A)) :=
    E.symm.toLinearMap ∘ₗ (M.mulVecLin.restrictScalars ℝ) ∘ₗ E.toLinearMap
  have hRealIdentity_10 (a) : mapsToIdentity Z.Ω (real a) = M *ᵥ mapsToIdentity Z.Ω a := by
    simp [real, ← hE]
  have hmor (a) : (Z.cover (real a)).xIdentity_2 = (Z.cover a).xIdentity_2 ≫ f.hom.hom.left := by
    rw [Z.baseIdentity, Z.baseIdentity, hRealIdentity_10, mulVec_mulVec, hM, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      mul_nonsing_inv _ Z.det_ne_zero.isUnit, Matrix.one_mul, ← mulVec_mulVec, hT]
  have hcov (a) : Z.cover (real a) = toFunAdditive_2 f.hom.hom (Z.cover a) := Pt.ext (hmor a)
  have rat (l) : IsRat (real (weierstrassPIdentity l)) := by
    obtain ⟨l', hl'⟩ := Z.kernel (real (k • weierstrassPIdentity l)) (by rw [hcov, Z.exponent, map_zero])
    exact ⟨k, l', Z.ne_zero, by rw [Nat.cast_smul_eq_nsmul, ← map_nsmul, hl']⟩
  obtain ⟨p, hp⟩ := valueEqZero_117 rat
  refine ⟨⟨p, real, fun a => (hp a).symm, ⟨M, fun a => by rw [law.period, hRealIdentity_10]⟩,
    fun a ha => ?_, fun σ a a' ha => ?_⟩, fun a => ?_⟩
  · obtain ⟨b, hb, hb'⟩ := SubgroupRingAutMatrixActionData.latticeIff.1 ((law.periods (existsEncArr (p a))).2 (by
      rw [hp, hcov, (law.periods (existsEncArr a)).1 (SubgroupRingAutMatrixActionData.latticeIff.2 ⟨a, ha, rfl⟩), map_zero]))
    rwa [← PadicAlgClRingAutTheory.injectiveInProof_20 hb']
  · refine (law.action σ _ _).2 ?_
    have hm := (law.action σ a a').1 ha
    unfold MatrixLinearCoverActionData.MatrixAlgCondition at hm ⊢
    rw [hp, hp, hmor, hmor, hm, Category.assoc]
  · change (Z.cover (real a)).hom = _
    rw [hcov]
    rfl

end ExplicitAbelianVarieties.ThetaHeights
