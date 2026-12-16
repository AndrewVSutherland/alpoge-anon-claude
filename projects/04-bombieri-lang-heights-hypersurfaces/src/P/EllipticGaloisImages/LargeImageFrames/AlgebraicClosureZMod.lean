module
public import P.EllipticGaloisImages.LargeImageFrames.Frame

@[expose] public section

namespace Corollaries.LargeModPImage

open Corollaries AbcStatement NumberField Module Matrix
open scoped MatrixGroups Classical

variable {F : Type} [Field F] {p : ℕ} [Fact p.Prime] {W : WeierstrassCurve F}
  {e : (Fin 2 → ZMod p) →+ AlgebraMapCarrier W}

lemma valueEqZero_822 (v : Fin 2 → ZMod p) : p • v = 0 := by
  ext i
  simp [nsmul_eq_mul]

lemma pIdentity_49 (P : AlgebraMapCarrier W) : pointsAlgebraicClosure W 1 P = P := by
  cases P <;> rfl

lemma mulIdentity_1097 (σ τ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (P : AlgebraMapCarrier W) :
    pointsAlgebraicClosure W (σ * τ) P = pointsAlgebraicClosure W σ (pointsAlgebraicClosure W τ P) := by
  cases P <;> rfl

lemma rangeMembership_13 (he : InjectiveRangeCondition W p e)
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (v : Fin 2 → ZMod p) :
    pointsAlgebraicClosure W σ (e v) ∈ e.range :=
  he.2 _ (by rw [← map_nsmul, ← map_nsmul, valueEqZero_822, map_zero, map_zero])

noncomputable def zMod_87 (he : InjectiveRangeCondition W p e)
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (v : Fin 2 → ZMod p) : Fin 2 → ZMod p :=
  (AddMonoidHom.mem_range.mp (rangeMembership_13 he σ v)).choose

lemma zModIdentity_331 (he : InjectiveRangeCondition W p e)
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (v : Fin 2 → ZMod p) :
    e (zMod_87 he σ v) = pointsAlgebraicClosure W σ (e v) :=
  (AddMonoidHom.mem_range.mp (rangeMembership_13 he σ v)).choose_spec

noncomputable def zMod_179 (he : InjectiveRangeCondition W p e)
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) : (Fin 2 → ZMod p) →+ (Fin 2 → ZMod p) where
  toFun := zMod_87 he σ
  map_zero' := he.1 (by simp [zModIdentity_331])
  map_add' v w := he.1 (by simp [zModIdentity_331])

noncomputable def matrixZMod_44 (he : InjectiveRangeCondition W p e)
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) : Matrix (Fin 2) (Fin 2) (ZMod p) :=
  LinearMap.toMatrix' ((zMod_179 he σ).toZModLinearMap p)

lemma matrixZModIdentity_59 (he : InjectiveRangeCondition W p e)
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (v : Fin 2 → ZMod p) :
    pointsAlgebraicClosure W σ (e v) = e (matrixZMod_44 he σ *ᵥ v) := by
  rw [matrixZMod_44, LinearMap.toMatrix'_mulVec]
  exact (zModIdentity_331 he σ v).symm

lemma matrixZModEqA (he : InjectiveRangeCondition W p e)
    {σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F} {A : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (h : ∀ v, pointsAlgebraicClosure W σ (e v) = e (A *ᵥ v)) : matrixZMod_44 he σ = A :=
  Matrix.toLin'.injective <| LinearMap.ext fun v => by
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply]
    exact he.1 (by rw [← matrixZModIdentity_59, h])

noncomputable def algebraicClosureMatrix (he : InjectiveRangeCondition W p e) :
    (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) →* Matrix (Fin 2) (Fin 2) (ZMod p) where
  toFun := matrixZMod_44 he
  map_one' := matrixZModEqA he fun v => by rw [pIdentity_49, Matrix.one_mulVec]
  map_mul' σ τ := matrixZModEqA he fun v => by
    rw [mulIdentity_1097, matrixZModIdentity_59 he τ, matrixZModIdentity_59 he σ, Matrix.mulVec_mulVec]

noncomputable def algebraicClosureZMod_2 (he : InjectiveRangeCondition W p e) : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) →* GL (Fin 2) (ZMod p) :=
  (algebraicClosureMatrix he).toHomUnits

theorem matrixIdentity_318 (he : InjectiveRangeCondition W p e) (σ : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F))
    (v : Fin 2 → ZMod p) :
    pointsAlgebraicClosure W σ (e v) = e ((algebraicClosureZMod_2 he σ : Matrix (Fin 2) (Fin 2) (ZMod p)) *ᵥ v) :=
  matrixZModIdentity_59 he σ v

theorem gIdentity_19 (he : InjectiveRangeCondition W p e) {σ : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)}
    {g : GL (Fin 2) (ZMod p)} (h : ∀ v, pointsAlgebraicClosure W σ (e v) = e ((g : Matrix (Fin 2) (Fin 2) (ZMod p)) *ᵥ v)) :
    algebraicClosureZMod_2 he σ = g :=
  Units.ext (matrixZModEqA he h)

theorem monoidHomMemRange (he : InjectiveRangeCondition W p e)
    (h : ∀ g : SL(2, ZMod p), (g : GL (Fin 2) (ZMod p)) ∈ (algebraicClosureZMod_2 he).range) : ZModMatrixCondition W p := by
  refine ⟨e, he, fun g => ?_⟩
  obtain ⟨σ, hσ⟩ := MonoidHom.mem_range.mp (h g)
  exact ⟨σ, fun v => by rw [matrixIdentity_318 he, hσ]; rfl⟩

end Corollaries.LargeModPImage
