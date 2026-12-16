import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.MatrixCondition
import P.EffectiveAbelianVarieties.AlgebraicNumberEmbeddings.AddMonoidHomMk2
import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.IsOpenEmbeddingAway

open Module Matrix ThetaCharacteristics.K ChartsAndUniformization subgroupInProof_3
open AlgebraicNumberSetting
open scoped InnerProductSpace
noncomputable section
namespace ThetaConstants

variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] {Ω : Matrix n n ℂ}
  {Ω' : Matrix n' n' ℂ} {M : snocLast} [NumberField M] {e : AlgebraicNumbers →+* ℂ} {ε : ℚ → AlgebraicNumbers}

theorem linearMapInProof : MatrixCondition_7 Ω Ω (LinearMap.id : ZmultiplesCarrier n →ₗ[ℚ] ZmultiplesCarrier n) := ⟨1, fun _ => (one_mulVec _).symm⟩

omit [DecidableEq n] [DecidableEq n'] in
theorem linearMapCompApply {m : Type} [Fintype m] [DecidableEq m] {W : Matrix m m ℂ} {φ : ZmultiplesCarrier n →ₗ[ℚ] ZmultiplesCarrier n'}
    {ψ : ZmultiplesCarrier n' →ₗ[ℚ] ZmultiplesCarrier m} (k : MatrixCondition_7 Ω Ω' φ) (k' : MatrixCondition_7 Ω' W ψ) : MatrixCondition_7 Ω W (ψ ∘ₗ φ) := by
  obtain ⟨A, p⟩ := k
  obtain ⟨B, q⟩ := k'
  exact ⟨B * A, fun a => by rw [LinearMap.comp_apply, q, p, mulVec_mulVec]⟩

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {m : ι → Type} [∀ i, Fintype (m i)]
  [∀ i, DecidableEq (m i)] {W : ∀ i, Matrix (m i) (m i) ℂ}

def inj (i : ι) : ZmultiplesCarrier (m i) →ₗ[ℚ] ZmultiplesCarrier (Σ i, m i) where
  toFun a := linearIndependentIdentity (Pi.single i a)
  map_add' a b := by rw [Pi.single_add]; rfl
  map_smul' c a := by rw [Pi.single_smul]; rfl

set_option linter.unusedSectionVars false

theorem injEqSingle (i j : ι) (a : ZmultiplesCarrier (m j)) : continuousLinearMapProj i (inj j a) = Pi.single (M := fun i => ZmultiplesCarrier (m i)) j a i :=
  rfl

theorem blockDiagonalInProof_2 (i : ι) : MatrixCondition_7 (blockDiagonal' W) (W i) (continuousLinearMapProj i) :=
  ⟨LinearMap.toMatrix' (LinearMap.funLeft ℂ ℂ (Sigma.mk i)), fun a => by
    rw [LinearMap.toMatrix'_mulVec]
    exact (blockDiagonalIdentity_2 (existsEncArr a) i).symm⟩

theorem blockDiagonalInj (i : ι) : MatrixCondition_7 (W i) (blockDiagonal' W) (inj i) :=
  ⟨LinearMap.toMatrix' (LinearMap.pi fun x : Σ i, m i => LinearMap.proj x.2 ∘ₗ
    LinearMap.proj (φ := fun i => m i → ℂ) x.1 ∘ₗ LinearMap.single ℂ (fun i => m i → ℂ) i), fun a => by
    rw [LinearMap.toMatrix'_mulVec]
    funext ⟨j, x⟩
    refine (congrFun (blockDiagonalIdentity_2 (Ω := W) (existsEncArr (inj i a)) j) x).trans ?_
    exact congrFun (Pi.apply_single (fun j => addMonoidHomMk_10 (W j)) (fun _ => map_zero _) i a j) x⟩

theorem blockDiagonalEq (y : ∀ i, ZmultiplesCarrier (m i) →ₗ[ℚ] ZmultiplesCarrier (m i)) (i a) : continuousLinearMapProj i (toFunMapAdd_2 y a) = y i (continuousLinearMapProj i a) := rfl

end

end ThetaConstants

end
