module

public import P.WittLinearExtension.WittFrames.ArithmeticAllDegreesFormCondition
public import P.WittLinearExtension.WittFrames.CombAddIdentityMatrixCombData
public import P.Framework.PointHyperplaneModels.ModelAxioms.MatrixBound
public import P.Framework.PrimePowerFiltrations.GoodRuleTowers.PrimePowerFiltrationSystem
public import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.WeightedProjectiveModel
public import P.CellFunctionalCalculus.CellStabilisers.CellStab
public import P.CellFunctionalCalculus.CellStabilisers.OrderIsoSymmApplyLe

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.WittLinearExtension.ModuleRealization.FramesImpl
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction ArtinLSeries.WittLinearExtension
open ArithmeticProofFramework.PrimePowerModules (CondSuccCondition subgroupSub MatrixZModCondition)

namespace SubmoduleZModCondition_6

variable {p : ℕ} [Fact p.Prime]

def matrixInProof_426 {σ : Type} [DecidableEq σ] (s : Finset σ) (t : σ → (ResidueGeometry.PrimeFieldClosure p)ˣ) : Matrix σ σ (WittVectorSubfieldCarrier p) :=
  Matrix.diagonal fun α => if α ∈ s then WittVector.teichmuller p (t α : ResidueGeometry.PrimeFieldClosure p) else 1

theorem matrixEqOne_42 {σ : Type} [DecidableEq σ] (t : σ → (ResidueGeometry.PrimeFieldClosure p)ˣ) :
    matrixInProof_426 ∅ t = 1 := by
  simp [matrixInProof_426]

theorem matrixIdentity_432 {σ : Type} [Fintype σ] [DecidableEq σ] (t : σ → (ResidueGeometry.PrimeFieldClosure p)ˣ) :
    matrixInProof_426 Finset.univ t = Matrix.diagonal fun α => WittVector.teichmuller p (t α : ResidueGeometry.PrimeFieldClosure p) := by
  simp [matrixInProof_426]

theorem matrixIdentity_444 [NeZero p] {σ : Type} [DecidableEq σ] {s : Finset σ} {β : σ} (hβ : β ∉ s)
    (t : σ → (ResidueGeometry.PrimeFieldClosure p)ˣ) : matrixInProof_426 (insert β s) t = matrixInProof_90 β (t β) (matrixInProof_426 s t) := by
  ext α k
  by_cases hk : k = β
  · subst hk
    by_cases hα : α = k
    · subst hα
      simp [matrixInProof_426, matrixInProof_90, hβ]
    · simp [matrixInProof_426, matrixInProof_90, Matrix.diagonal_apply_ne _ hα]
  · simp [matrixInProof_426, matrixInProof_90, hk, Matrix.diagonal_apply]
    split_ifs <;> simp_all

theorem matrixInProof_434 [NeZero p] {σ : Type} [Fintype σ] [DecidableEq σ] (s : Finset σ) (t : σ → (ResidueGeometry.PrimeFieldClosure p)ˣ) :
    OrthonormalCondition (matrixInProof_426 s t) := by
  let u : σ → (ResidueGeometry.PrimeFieldClosure p)ˣ := fun α => if α ∈ s then t α else 1
  have e : (fun α l => (matrixInProof_426 s t α l).coeff 0) = u • fun α => Pi.basisFun (ResidueGeometry.PrimeFieldClosure p) σ α := by
    funext α l
    by_cases hα : α = l
    · subst hα
      by_cases hs : α ∈ s <;> simp [matrixInProof_426, u, hs, Units.smul_def]
    · have hl : l ≠ α := Ne.symm hα
      simp [matrixInProof_426, u, Matrix.diagonal_apply_ne _ hα, hl]
  unfold OrthonormalCondition
  rw [e]
  exact (Pi.basisFun (ResidueGeometry.PrimeFieldClosure p) σ).linearIndependent.units_smul u

theorem yIdentity_6 (lim : PrimeSubfieldCondition_2) {M : FiniteMassSubmoduleSystem.{0} (ResidueGeometry.PrimeFieldClosure p)} (N : MatrixZModCondition M) {y z : M.F} (hy : N.DifferentiableOnIccCondition y)
    (s : ℕ → (ResidueGeometry.PrimeFieldClosure p)ˣ) (h : AtTopCondition_2 p (fun D => subgroupSub (N.tor p D (s D)) • y) z) : z = y := by
  have fix : (fun D => subgroupSub (N.tor p D (s D)) • y) = fun _ => y :=
    funext fun D => ArithmeticProofFramework.PrimePowerModules.subgroupSubEqX fun a => MatrixZModCondition.stabInProof (hy a) _
  rw [fix] at h
  have const : AtTopCondition_2 p (fun _ => y) y := ⟨0, .of_forall fun _ => CondSuccCondition.reflImpl y (by simp)⟩
  exact (lim p M fun _ => y).2.1 z y h const

end SubmoduleZModCondition_6

open SubmoduleZModCondition_6 in
theorem limKey : SubmoduleZModCondition_6 := by
  intro lim p _ _ W n ζ ξ κ _ _ _ hR _ σ _ _ E a t hE
  have key : ∀ s : Finset σ, ξ E (matrixInProof_426 s t) a = ζ E a := by
    intro s
    induction s using Finset.induction_on with
    | empty => rw [matrixEqOne_42]; exact hR.base E a hE
    | insert β s hβ ih =>
      obtain ⟨N, edgeInProof_6, hdescInProof⟩ := hR.submoduleLeSum E β hE
      have h := hdescInProof (matrixInProof_426 s t) a (t β) (matrixInProof_434 s t)
      beta_reduce at h edgeInProof_6
      rw [ih, ← matrixIdentity_444 hβ] at h
      exact yIdentity_6 lim N (edgeInProof_6 a) _ h
  simpa [matrixIdentity_432] using key Finset.univ

end ArtinLSeries.WittLinearExtension.ModuleRealization.FramesImpl
