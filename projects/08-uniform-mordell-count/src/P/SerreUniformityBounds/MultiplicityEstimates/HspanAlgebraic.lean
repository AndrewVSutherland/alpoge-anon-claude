module
public import P.SerreUniformityBounds.MultiplicityEstimates.CorollariesCondition

@[expose] public section

namespace Corollaries.EllipticTranscendence.ToAffinePointTheory

open AbcStatement Module Matrix WeierstrassCurve
open scoped Classical

variable {F : Type} [Field F]

private lemma affineIdentity {K : Type} [Field K] {C : WeierstrassCurve K} {x y x' y' : K}
    (h : C.toAffine.Nonsingular x y) (h' : C.toAffine.Nonsingular x' y') (hx : x = x') (hy : y = y') :
    Affine.Point.some x y h = Affine.Point.some x' y' h' := by
  subst hx hy
  rfl

private lemma affinePoint_7 [Algebra F AlgebraicImpl] (W : WeierstrassCurve F)
    (σ : AlgebraicImpl ≃ₐ[ℚ] AlgebraicImpl) (hAlgebraicEquiv : AlgebraicImpl ≃ₐ[F] AlgebraicImpl) (hσ : ∀ x, hAlgebraicEquiv x = σ x)
    (P : (W.baseChange AlgebraicImpl).toAffine.Point) :
    CorollariesCondition_187 σ P (Affine.Point.map (W' := W) (hAlgebraicEquiv : AlgebraicImpl →ₐ[F] AlgebraicImpl) P) := by
  rcases P with _ | ⟨x, y, hxy⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · rw [Affine.Point.map_some]
    have H := (Affine.baseChange_nonsingular (W := W.toAffine)
      (f := (hAlgebraicEquiv : AlgebraicImpl →ₐ[F] AlgebraicImpl)) hAlgebraicEquiv.injective x y).mpr hxy
    exact Or.inr ⟨x, y, hxy, by simpa [hσ] using H, rfl, affineIdentity _ _ (by simp [hσ]) (by simp [hσ])⟩

private lemma homogeneousEqP_3 {K L : Type} [Field K] [Field L] [Algebra F K] [Algebra F L]
    (W : WeierstrassCurve F) (τ : K ≃ₐ[F] L) (P : (W.baseChange K).toAffine.Point) :
    Affine.Point.map (W' := W) (τ.symm : L →ₐ[F] K) (Affine.Point.map (W' := W) (τ : K →ₐ[F] L) P) =
      P := by
  rcases P with _ | ⟨x, y, hxy⟩
  · rfl
  · exact affineIdentity _ _ (by simp) (by simp)

private lemma affinePoint_3 {K L : Type} [Field K] [Field L] [Algebra F K] [Algebra F L]
    (W : WeierstrassCurve F) (τ : K ≃ₐ[F] L) (σ₀ : K ≃ₐ[F] K) (hAlgebraicEquiv : L ≃ₐ[F] L)
    (h : ((τ : K →ₐ[F] L).comp (σ₀ : K →ₐ[F] K)).comp (τ.symm : L →ₐ[F] K) = hAlgebraicEquiv)
    (P : (W.baseChange L).toAffine.Point) :
    Affine.Point.map (W' := W) (τ : K →ₐ[F] L) (Affine.Point.map (W' := W) (σ₀ : K →ₐ[F] K)
      (Affine.Point.map (W' := W) (τ.symm : L →ₐ[F] K) P)) =
      Affine.Point.map (W' := W) (hAlgebraicEquiv : L →ₐ[F] L) P := by
  rw [Affine.Point.map_map, Affine.Point.map_map, h]

private lemma finiteDimensionalEqFinrank_6 [NumberField F] [Algebra F AlgebraicImpl]
    [IsScalarTower ℚ F AlgebraicImpl] (L : IntermediateField F AlgebraicImpl) [FiniteDimensional F L] :
    FiniteDimensional ℚ (L.restrictScalars ℚ) ∧
      finrank ℚ (L.restrictScalars ℚ) = finrank ℚ F * finrank F L := by
  let φ : L.restrictScalars ℚ ≃ₗ[ℚ] L :=
    { toFun := fun x => ⟨x.1, x.2⟩
      invFun := fun x => ⟨x.1, x.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have : FiniteDimensional ℚ L := Module.Finite.trans F L
  exact ⟨φ.symm.finiteDimensional, φ.finrank_eq.trans (Module.finrank_mul_finrank ℚ F L).symm⟩

theorem hspanAlgebraic : CorollariesCondition_238 := by
  intro argumentInProof_2 F _ _ ι W p _ e hp he hspanImpl hbig
  let _ : Algebra F AlgebraicImpl := ι.toAlgebra
  have : IsScalarTower ℚ F AlgebraicImpl := IsScalarTower.of_algebraMap_eq fun q => by simp
  have : Algebra.IsAlgebraic F AlgebraicImpl :=
    Algebra.IsAlgebraic.extendScalars (algebraMap ℚ F).injective
  have : IsAlgClosure F AlgebraicImpl := ⟨IsAlgClosure.isAlgClosed ℚ, inferInstance⟩
  let τ : AlgebraicClosure F ≃ₐ[F] AlgebraicImpl := IsAlgClosure.equiv F _ _
  let toAffinePoint_53 : (W.map ι).toAffine.Point →+ AlgebraMapCarrier W :=
    Affine.Point.map (W' := W) (τ.symm : AlgebraicImpl →ₐ[F] AlgebraicClosure F)
  let toA : AlgebraMapCarrier W →+ (W.map ι).toAffine.Point :=
    Affine.Point.map (W' := W) (τ : AlgebraicClosure F →ₐ[F] AlgebraicImpl)
  have hto : ∀ P : (W.map ι).toAffine.Point, toA (toAffinePoint_53 P) = P := homogeneousEqP_3 W τ.symm
  have hToAIdentity : ∀ P, toAffinePoint_53 (toA P) = P := homogeneousEqP_3 W τ
  let e₀ : (Fin 2 → ZMod p) →+ AlgebraMapCarrier W := toAffinePoint_53.comp e
  have htbImpl : InjectiveRangeCondition W p e₀ := by
    refine ⟨(Affine.Point.map_injective _).comp he, fun T hT => ?_⟩
    obtain ⟨a, ha⟩ := hspanImpl (toA T) (by rw [← map_nsmul, hT, map_zero])
    exact ⟨a, show toAffinePoint_53 (e a) = T by rw [ha, hToAIdentity]⟩
  obtain ⟨K₀, A, hfd, hdegImpl, hA, hact⟩ := argumentInProof_2 F W p e₀ hp htbImpl hbig
  let L : IntermediateField F AlgebraicImpl := K₀.map (τ : AlgebraicClosure F →ₐ[F] AlgebraicImpl)
  have hLK : finrank F L = finrank F K₀ :=
    (IntermediateField.equivMap K₀ (τ : AlgebraicClosure F →ₐ[F] AlgebraicImpl)).toLinearEquiv.finrank_eq.symm
  have : FiniteDimensional F L :=
    (IntermediateField.equivMap K₀ (τ : AlgebraicClosure F →ₐ[F] AlgebraicImpl)).toLinearEquiv.finiteDimensional
  obtain ⟨hFiber, hrk⟩ := finiteDimensionalEqFinrank_6 L
  have hmem : ∀ x ∈ K₀, τ x ∈ L.restrictScalars ℚ := fun x hx =>
    (IntermediateField.mem_restrictScalars ℚ).mpr ⟨x, hx, rfl⟩
  have hι : ∀ t, ι t ∈ L.restrictScalars ℚ := fun t => by
    have h := hmem _ (K₀.algebraMap_mem t)
    rwa [AlgEquiv.commutes] at h
  refine ⟨L.restrictScalars ℚ, A, hι, hFiber, ?_, hA, fun σ hσ => ?_⟩
  · rw [hrk, hLK, mul_comm]
    exact Nat.mul_le_mul_right _ hdegImpl
  rw [IntermediateField.mem_fixingSubgroup_iff] at hσ
  let hAlgebraicEquiv : AlgebraicImpl ≃ₐ[F] AlgebraicImpl :=
    AlgEquiv.ofRingEquiv (f := σ.toRingEquiv) fun t => hσ _ (hι t)
  let σ₀ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F := (τ.trans hAlgebraicEquiv).trans τ.symm
  have hValuationGt : σ₀ ∈ K₀.fixingSubgroup := by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    have : hAlgebraicEquiv (τ x) = τ x := hσ _ (hmem x hx)
    simp [σ₀, this]
  obtain ⟨g, hgA, hgu, hg⟩ := hact σ₀ hValuationGt
  refine ⟨g, hgA, hgu, fun a => ?_⟩
  have h1 : toA (pointsAlgebraicClosure W σ₀ (toAffinePoint_53 (e a))) = e (a ᵥ* g) := by
    rw [show pointsAlgebraicClosure W σ₀ (toAffinePoint_53 (e a)) = e₀ (a ᵥ* g) from hg a]
    exact hto _
  have hcomp : ((τ : AlgebraicClosure F →ₐ[F] AlgebraicImpl).comp
      (σ₀ : AlgebraicClosure F →ₐ[F] AlgebraicClosure F)).comp (τ.symm : AlgebraicImpl →ₐ[F] AlgebraicClosure F) =
        (hAlgebraicEquiv : AlgebraicImpl →ₐ[F] AlgebraicImpl) := AlgHom.ext fun x => by simp [σ₀]
  have h2 : toA (pointsAlgebraicClosure W σ₀ (toAffinePoint_53 (e a))) =
      Affine.Point.map (W' := W) (hAlgebraicEquiv : AlgebraicImpl →ₐ[F] AlgebraicImpl) (e a) :=
    affinePoint_3 W τ σ₀ hAlgebraicEquiv hcomp (e a)
  rw [← h1, h2]
  exact affinePoint_7 W σ hAlgebraicEquiv (fun _ => rfl) (e a)

end Corollaries.EllipticTranscendence.ToAffinePointTheory
