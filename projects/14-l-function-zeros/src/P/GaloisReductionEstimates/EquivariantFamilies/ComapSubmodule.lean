module

public import P.GaloisPrimeEstimates.ScaleParameters.TowerConstants
import P.Framework.PrimePowerFiltrations.LiftingModels.EqvPerm
import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.Setoid
import P.Framework.PrimePowerFiltrations.EquivariantRules.MatrixCondition
import P.Framework.PrimePowerFiltrations.EquivariantRules.DistMeasureIdentity
import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp
import P.Framework.PointHyperplaneModels.ModelAxioms.DistLeMeasure
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MatrixIdentity
import P.GaloisPrimeEstimates.ScaleParameters.Mono

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable (w : ZeroFreeHalfPlane.PairMemDomUpperData)

structure FamImpl (Γ : Type) [Fintype Γ] where
  Y : (MixedSampleSpace → Γ) → w.A.M.F
  eqv : Eqv Y
  mean : ∀ X, IsUniformLocal X → (Y X).firstMoment = 0
  fix : ∀ X, IsUniformLocal X → IsFixedByStabilizer X (Y X)

namespace FamImpl

variable {w}

section Aux

theorem equivPiSplitAtGt_2 {σ : Type} [Fintype σ] [DecidableEq σ] {Γ : σ → Type} [∀ α, Fintype (Γ α)]
    (α : σ) : SubmoduleCondition_3 (fun a : (∀ β, Γ β) => a α) := by
  intro c
  have e1 : {a : ∀ β, Γ β // a α = c} ≃ {q : Γ α × (∀ β : {β // β ≠ α}, Γ β) // q.1 = c} :=
    (Equiv.piSplitAt α Γ).subtypeEquiv fun a => Iff.rfl
  have e2 : {q : Γ α × (∀ β : {β // β ≠ α}, Γ β) // q.1 = c} ≃
      {x : Γ α // x = c} × (∀ β : {β // β ≠ α}, Γ β) :=
    Equiv.prodSubtypeFstEquivSubtypeProd (p := fun x : Γ α => x = c)
  rw [Nat.card_congr (e1.trans e2), Nat.card_prod, Nat.card_unique, one_mul, Nat.card_eq_fintype_card,
    Fintype.card_congr (Equiv.piSplitAt α Γ), Fintype.card_prod, mul_comm]

theorem submoduleSubmoduleHA {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {Z : MixedSampleSpace → Γ × Δ} (hZImpl : IsUniformLocal Z) :
    IsUniformLocal fun o => (Z o).1 :=
  IsUniformLocal.computableGt (E := fun o => (Z o).1) (E' := fun o => (Z o).2) hZImpl

theorem submoduleHASubmodule {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {Z : MixedSampleSpace → Γ × Δ} (hZImpl : IsUniformLocal Z) :
    IsUniformLocal fun o => (Z o).2 :=
  IsUniformLocal.snd (E := fun o => (Z o).1) (E' := fun o => (Z o).2) hZImpl

theorem submoduleMatrix_210 {Δ : Type} {Z : MixedSampleSpace → Δ} {x y : w.A.M.F} (hx : IsFixedByStabilizer Z x) (hy : IsFixedByStabilizer Z y) :
    IsFixedByStabilizer Z (x ⊞₂ y) := by
  intro g hg
  rw [isometrySmulLipschitzWithEq, hx g hg, hy g hg]

theorem submoduleMatrix_162 {Δ : Type} {Z : MixedSampleSpace → Δ} {x : w.A.M.F} (hx : IsFixedByStabilizer Z x) (c : ℝ≥0) : IsFixedByStabilizer Z (c • x) := by
  intro g hg
  rw [smul_comm, hx g hg]

theorem submoduleMatrixSpan_9 {Δ τ : Type} {Z : MixedSampleSpace → Δ} (s : Finset τ) {u : τ → w.A.M.F}
    (hu : ∀ i ∈ s, IsFixedByStabilizer Z (u i)) : IsFixedByStabilizer Z (boxSum s u) := by
  intro g hg
  rw [spanIdentity_2]
  exact spanIdentity fun i hi => hu i hi g hg

end Aux

section Pi

variable {σ : Type} [Fintype σ] [DecidableEq σ] {Γ : σ → Type} [∀ α, Fintype (Γ α)]

def spanUniv_5 (F : ∀ α, FamImpl w (Γ α)) (X : MixedSampleSpace → ∀ α, Γ α) : w.A.M.F :=
  boxSum Finset.univ fun α => (F α).Y fun o => X o α

theorem eqvSpanUniv (F : ∀ α, FamImpl w (Γ α)) : Eqv (spanUniv_5 F) := by
  intro g X hX
  simp only [spanUniv_5]
  rw [spanIdentity_2]
  exact spanIdentity fun α _ => (F α).eqv g _ (hX.comp (equivPiSplitAtGt_2 α))

theorem spanUnivEqZero_6 (F : ∀ α, FamImpl w (Γ α)) (X : MixedSampleSpace → ∀ α, Γ α) (hX : IsUniformLocal X) : (spanUniv_5 F X).firstMoment = 0 := by
  simp only [spanUniv_5]
  rw [ZeroFreeHalfPlane.spanEqZero_2]
  exact Finset.sum_eq_zero fun α _ => (F α).mean _ (hX.comp (equivPiSplitAtGt_2 α))

theorem submoduleMatrixSpanUniv (F : ∀ α, FamImpl w (Γ α)) (X : MixedSampleSpace → ∀ α, Γ α) (hX : IsUniformLocal X) : IsFixedByStabilizer X (spanUniv_5 F X) := by
  simp only [spanUniv_5]
  exact submoduleMatrixSpan_9 _ fun α _ =>
    ((F α).fix _ (hX.comp (equivPiSplitAtGt_2 α))).mono fun ω ω' h => congrFun h α

def productSubmodules (F : ∀ α, FamImpl w (Γ α)) : FamImpl w (∀ α, Γ α) where
  Y := spanUniv_5 F
  eqv := eqvSpanUniv F
  mean := spanUnivEqZero_6 F
  fix := submoduleMatrixSpanUniv F

end Pi

section Box

variable {Γ Δ : Type} [Fintype Γ] [Fintype Δ]

def famInProof_24 (ξ : FamImpl w Γ) (y : FamImpl w Δ) (Z : MixedSampleSpace → Γ × Δ) : w.A.M.F :=
  ξ.Y (fun o => (Z o).1) ⊞₂ y.Y (fun o => (Z o).2)

theorem eqvInProof_48 (ξ : FamImpl w Γ) (y : FamImpl w Δ) : Eqv (famInProof_24 ξ y) := by
  intro g Z hZImpl
  simp only [famInProof_24]
  rw [isometrySmulLipschitzWithEq, ξ.eqv g _ (submoduleSubmoduleHA hZImpl), y.eqv g _ (submoduleHASubmodule hZImpl)]
  rfl

theorem valueEqZero_871 (ξ : FamImpl w Γ) (y : FamImpl w Δ) (Z : MixedSampleSpace → Γ × Δ) (hZImpl : IsUniformLocal Z) :
    (famInProof_24 ξ y Z).firstMoment = 0 := by
  simp only [famInProof_24]
  rw [L2Filtration.addIdentity, ξ.mean _ (submoduleSubmoduleHA hZImpl), y.mean _ (submoduleHASubmodule hZImpl), add_zero]

theorem submoduleMatrix_133 (ξ : FamImpl w Γ) (y : FamImpl w Δ) (Z : MixedSampleSpace → Γ × Δ) (hZImpl : IsUniformLocal Z) : IsFixedByStabilizer Z (famInProof_24 ξ y Z) := by
  simp only [famInProof_24]
  exact submoduleMatrix_210 ((ξ.fix _ (submoduleSubmoduleHA hZImpl)).mono fun ω ω' h => congrArg Prod.fst h)
    ((y.fix _ (submoduleHASubmodule hZImpl)).mono fun ω ω' h => congrArg Prod.snd h)

def box (ξ : FamImpl w Γ) (y : FamImpl w Δ) : FamImpl w (Γ × Δ) where
  Y := famInProof_24 ξ y
  eqv := eqvInProof_48 ξ y
  mean := valueEqZero_871 ξ y
  fix := submoduleMatrix_133 ξ y

end Box

section meanInProof_10

variable {Γ : Type} [Fintype Γ]

theorem eqvGt_5 (c : ℝ≥0) (ξ : FamImpl w Γ) : Eqv fun X => c • ξ.Y X := by
  intro g X hX
  rw [smul_comm, ξ.eqv g X hX]

theorem valueEqZero_694 (c : ℝ≥0) (ξ : FamImpl w Γ) (X : MixedSampleSpace → Γ) (hX : IsUniformLocal X) : (c • ξ.Y X).firstMoment = 0 := by
  rw [L2Filtration.mulIdentity_2, ξ.mean X hX, mul_zero]

theorem submoduleMatrix_195 (c : ℝ≥0) (ξ : FamImpl w Γ) (X : MixedSampleSpace → Γ) (hX : IsUniformLocal X) : IsFixedByStabilizer X (c • ξ.Y X) := by
  exact submoduleMatrix_162 (ξ.fix X hX) c

def smul (c : ℝ≥0) (ξ : FamImpl w Γ) : FamImpl w Γ where
  Y X := c • ξ.Y X
  eqv := eqvGt_5 c ξ
  mean := valueEqZero_694 c ξ
  fix := submoduleMatrix_195 c ξ

theorem eqvSubmodule_7 (c : ℝ≥0) : Eqv fun X : MixedSampleSpace → Γ => c • entropyFiltration w.A.toGaussianGeometry X := by
  intro g X hX
  rw [smul_comm, locIdentity g hX.1]

theorem valueEqZero_61 (c : ℝ≥0) (X : MixedSampleSpace → Γ) (hX : IsUniformLocal X) : (c • entropyFiltration w.A.toGaussianGeometry X).firstMoment = 0 := by
  rw [L2Filtration.mulIdentity_2, (matrixCondition hX.1).eNNRealLeBall, mul_zero]

theorem submoduleMatrix_53 (c : ℝ≥0) (X : MixedSampleSpace → Γ) (hX : IsUniformLocal X) : IsFixedByStabilizer X (c • entropyFiltration w.A.toGaussianGeometry X) := by
  exact submoduleMatrix_162 (submoduleMatrix_3 hX.1) c

def filterLocal (c : ℝ≥0) : FamImpl w Γ where
  Y X := c • entropyFiltration w.A.toGaussianGeometry X
  eqv := eqvSubmodule_7 c
  mean := valueEqZero_61 c
  fix := submoduleMatrix_53 c

end meanInProof_10

section Comap

variable {Γ Γ' : Type} [Fintype Γ] [Fintype Γ']

theorem eqvSubmodule_10 (ξ : FamImpl w Γ) (f : Γ' → Γ) (hf : ∀ X : MixedSampleSpace → Γ', IsUniformLocal X → IsUniformLocal fun o => f (X o)) :
    Eqv fun X : MixedSampleSpace → Γ' => ξ.Y fun o => f (X o) := by
  intro g X hX
  exact ξ.eqv g _ (hf X hX)

theorem valueEqZero_820 (ξ : FamImpl w Γ) (f : Γ' → Γ) (hf : ∀ X : MixedSampleSpace → Γ', IsUniformLocal X → IsUniformLocal fun o => f (X o))
    (X : MixedSampleSpace → Γ') (hX : IsUniformLocal X) : (ξ.Y fun o => f (X o)).firstMoment = 0 :=
  ξ.mean _ (hf X hX)

theorem submoduleMatrixGt_13 (ξ : FamImpl w Γ) (f : Γ' → Γ) (hf : ∀ X : MixedSampleSpace → Γ', IsUniformLocal X → IsUniformLocal fun o => f (X o))
    (X : MixedSampleSpace → Γ') (hX : IsUniformLocal X) : IsFixedByStabilizer X (ξ.Y fun o => f (X o)) := by
  exact (ξ.fix _ (hf X hX)).mono fun ω ω' h => congrArg f h

def comapSubmodule (ξ : FamImpl w Γ) (f : Γ' → Γ) (hf : ∀ X : MixedSampleSpace → Γ', IsUniformLocal X → IsUniformLocal fun o => f (X o)) :
    FamImpl w Γ' where
  Y X := ξ.Y fun o => f (X o)
  eqv := eqvSubmodule_10 ξ f hf
  mean := valueEqZero_820 ξ f hf
  fix := submoduleMatrixGt_13 ξ f hf

end Comap

section meanInProof_9

variable {Γ : Type} [Fintype Γ]

theorem eqvGt_4 (ξ y : FamImpl w Γ) : Eqv fun X => ξ.Y X ⊞₂ y.Y X := by
  intro g X hX
  rw [isometrySmulLipschitzWithEq, ξ.eqv g X hX, y.eqv g X hX]

theorem valueEqZero_1034 (ξ y : FamImpl w Γ) (X : MixedSampleSpace → Γ) (hX : IsUniformLocal X) : (ξ.Y X ⊞₂ y.Y X).firstMoment = 0 := by
  rw [L2Filtration.addIdentity, ξ.mean X hX, y.mean X hX, add_zero]

theorem submoduleMatrix_197 (ξ y : FamImpl w Γ) (X : MixedSampleSpace → Γ) (hX : IsUniformLocal X) : IsFixedByStabilizer X (ξ.Y X ⊞₂ y.Y X) := by
  exact submoduleMatrix_210 (ξ.fix X hX) (y.fix X hX)

def famInProof_4 (ξ y : FamImpl w Γ) : FamImpl w Γ where
  Y X := ξ.Y X ⊞₂ y.Y X
  eqv := eqvGt_4 ξ y
  mean := valueEqZero_1034 ξ y
  fix := submoduleMatrix_197 ξ y

end meanInProof_9

end FamImpl

def _root_.ZeroFreeHalfPlane.PairMemDomUpperData.NeZeroSubmoduleZModDigitsData.toFamImpl {ω : TotalDegreeRegularCondition} {q : ℕ} [NeZero q] {n : ℕ} {a : ℕ → ℝ → ℝ≥0}
    {R B e τ ε : ℝ} (J : w.NeZeroSubmoduleZModDigitsData ω q n a R B e τ ε) : FamImpl w (ZMod q) where
  Y := J.Y
  eqv := J.eqv
  mean := J.mean
  fix := J.fix

end ArtinLSeries
