module

public import P.ResidueBoxFamilies.FamilyOperations.ActZMod
public import P.BoxTileEstimates.ModulusFrames.HexDifNeg
public import P.RationalPointApproximation.BoxShearEstimates.SupportMonomialData
public import P.ResidueConePoints.PrimewiseSpans.SrcCompatAevalIffTgtData
public import P.Framework.PrimePowerFiltrations.EquivariantRules.ShiftProj
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.UnivFilterCondition
public import P.RationalPointApproximation.BoxShearEstimates.SupportMonomialIdentity
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MidLeDist
import P.Framework.PrimePowerFiltrations.LiftingModels.EqvPerm
import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp
import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.ICondition
import P.ResidueGeometry.UnipotentAveraging.DistBound
import P.Framework.PrimePowerFiltrations.EquivariantRules.SubmoduleMatrix
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.ExactModel
import P.Framework.GaussianModelRealization.PartitionPaths.KerFormValues
import P.Framework.PrimePowerFiltrations.EquivariantRules.MatrixCondition
import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.Setoid
import P.Framework.GaussianModelRealization.GaussianModels.GaussianGeometry
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MatrixIdentity
import P.Framework.PointHyperplaneModels.ModelAxioms.DistLeMeasure
public import P.GaloisReductionEstimates.RationalBoxSums.ComapSubmodule

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData}

namespace FamilyOperations


section MvPolynomialPolynomialConstBallData

def matrixInProof_13 (a : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![1, -a; 0, 1]

theorem onePointNeZero (a : ℤ) : (matrixInProof_13 a).det = 1 := by
  simp [matrixInProof_13, Matrix.det_fin_two]

theorem pairwiseNeOnePoint {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν) :
    Pairwise fun v v' => matrixInProof_13 (ν v) 0 0 * matrixInProof_13 (ν v') 0 1 - matrixInProof_13 (ν v) 0 1 * matrixInProof_13 (ν v') 0 0 ≠ 0 := by
  intro v v' h
  have h' := hν.ne h
  simp [matrixInProof_13]
  omega

def GcdCondition {k : ℕ} (ν : Fin k → ℤ) (pt : ℤ × ℤ) : Prop :=
  Int.gcd pt.1 pt.2 = 1 ∧ ∀ v, pt.1 - ν v * pt.2 ≠ 0

variable {Γ : Type} [Fintype Γ] {k : ℕ}

def supportMonomialData_2 {ν : Fin k → ℤ} (hν : Function.Injective ν) (t : ℝ≥0) (R : ℕ) (z : Fin k → FamImpl w Γ)
    (X : MixedSampleSpace → Γ) : BinaryForms.Data w.A.M k :=
  supportMonomialData (fun v => matrixInProof_13 (ν v)) (fun v => onePointNeZero (ν v)) (pairwiseNeOnePoint hν)
    (fun v => BinaryForms.roundedTruncation R (t • (z v).Y X)) R (fun v => BinaryForms.rangeStepIdentity R _)

def relationsInProof {ν : Fin k → ℤ} (hν : Function.Injective ν) (pt : ℤ × ℤ) (t : ℝ≥0) (R : ℕ)
    (z : Fin k → FamImpl w Γ) (X : MixedSampleSpace → Γ) : w.A.M.F :=
  ((k : ℝ≥0) * t)⁻¹ • ((supportMonomialData_2 hν t R z X).saturatedFiltration.fiber ((pt.1 : ℚ), (pt.2 : ℚ))).shiftByNegFirstMoment

theorem eqvInProof_38 {ν : Fin k → ℤ} (hν : Function.Injective ν) (pt : ℤ × ℤ) (t : ℝ≥0) (R : ℕ)
    (z : Fin k → FamImpl w Γ) : Eqv (relationsInProof hν pt t R z) := by
  intro g X hX
  have h : ∀ v, t • (z v).Y (moveVar g X) = g • (t • (z v).Y X) := fun v => by
    rw [← (z v).eqv g X hX]
    exact (smul_comm g t _).symm
  simp only [relationsInProof, supportMonomialData_2]
  rw [smul_comm g, MeasureTheoryBigOperatorsTheory.supportMonomialIdentity_19]
  simp only [h]

theorem valueEqZero_1343 {ν : Fin k → ℤ} (hν : Function.Injective ν) (pt : ℤ × ℤ) (t : ℝ≥0) (R : ℕ)
    (z : Fin k → FamImpl w Γ) (X : MixedSampleSpace → Γ) (hX : IsUniformLocal X) : (relationsInProof hν pt t R z X).firstMoment = 0 := by
  simp only [relationsInProof]
  rw [L2Filtration.mulIdentity_2, L2Filtration.valueEqZero_13 (subEqOne w.A), mul_zero]

theorem submoduleMatrix_181 {ν : Fin k → ℤ} (hν : Function.Injective ν) (pt : ℤ × ℤ) (t : ℝ≥0) (R : ℕ)
    (z : Fin k → FamImpl w Γ) (X : MixedSampleSpace → Γ) (hX : IsUniformLocal X) : IsFixedByStabilizer X (relationsInProof hν pt t R z X) :=
  (eqvInProof_38 hν pt t R z).aevalEqU hX

def aevalEqAlgebraMap {ν : Fin k → ℤ} (hν : Function.Injective ν) (pt : ℤ × ℤ) (t : ℝ≥0) (R : ℕ)
    (z : Fin k → FamImpl w Γ) : FamImpl w Γ where
  Y := relationsInProof hν pt t R z
  eqv := eqvInProof_38 hν pt t R z
  mean := valueEqZero_1343 hν pt t R z
  fix := submoduleMatrix_181 hν pt t R z

end MvPolynomialPolynomialConstBallData

section supportedInProof_5

variable {Γ Θ carrierInProof : Type} [Fintype Γ] [Fintype Θ] [Fintype carrierInProof]

def toExtLeMatrix (ρ : ℝ≥0) (φ : Γ → Θ) (ψ : Γ → carrierInProof) (y : FamImpl w Γ) : FamImpl w Γ :=
  univCard ρ (distDistBound ρ ψ (distDistBound ρ φ y))

end supportedInProof_5

section ZModCarrier

variable {σ : Type} [Fintype σ] [DecidableEq σ] {q q' : σ → ℕ} [∀ α, NeZero (q α)]
  [∀ α, NeZero (q' α)]

theorem zModGt_114 :
    SubmoduleCondition_3 fun a : (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α)) => zMod_2 a.1 a.2 := by
  intro c
  have e : {a : (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α)) // zMod_2 a.1 a.2 = c} ≃ (∀ α, ZMod (q' α)) :=
    { toFun := fun a => a.1.2
      invFun := fun d => ⟨(fun α => c α - ((d α).val : ZMod (q α)), d), by
        funext α; simp only [zMod_2]; ring⟩
      left_inv := fun a => by
        obtain ⟨⟨x, d⟩, h⟩ := a
        apply Subtype.ext
        simp only [Prod.mk.injEq, and_true]
        funext α
        have h' := congrFun h α
        simp only [zMod_2] at h'
        rw [← h']
        ring
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod, mul_comm]

theorem zModGt_41 :
    SubmoduleCondition_3 fun a : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) => zMod_2 a.2 a.1 := by
  intro c
  have e : {a : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) // zMod_2 a.2 a.1 = c} ≃ (∀ α, ZMod (q' α)) :=
    { toFun := fun a => a.1.1
      invFun := fun d => ⟨(d, fun α => c α - ((d α).val : ZMod (q α))), by
        funext α; simp only [zMod_2]; ring⟩
      left_inv := fun a => by
        obtain ⟨⟨d, x⟩, h⟩ := a
        apply Subtype.ext
        simp only [Prod.mk.injEq, true_and]
        funext α
        have h' := congrFun h α
        simp only [zMod_2] at h'
        rw [← h']
        ring
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod]

theorem zModGt_83 (θ : ℝ≥0) (y : FamImpl w (∀ α, ZMod (q α))) :
    Eqv fun V : MixedSampleSpace → (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α)) =>
      y.Y (fun o => zMod_2 (V o).1 (V o).2) ⊞₂ θ • entropyFiltration w.A.toGaussianGeometry fun o => (V o).2 := by
  intro g V hV
  have hu : IsUniformLocal fun o => zMod_2 (V o).1 (V o).2 := hV.comp zModGt_114
  have hL : Loc fun o => (V o).2 := hV.1.comp Prod.snd
  simp only
  rw [isometrySmulLipschitzWithEq, smul_comm, locIdentity g hL, y.eqv g _ hu]
  rfl

theorem valueEqZero_1067 (θ : ℝ≥0) (y : FamImpl w (∀ α, ZMod (q α)))
    (V : MixedSampleSpace → (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) (hV : IsUniformLocal V) :
    (y.Y (fun o => zMod_2 (V o).1 (V o).2) ⊞₂ θ • entropyFiltration w.A.toGaussianGeometry fun o => (V o).2).firstMoment = 0 := by
  have hu : IsUniformLocal fun o => zMod_2 (V o).1 (V o).2 := hV.comp zModGt_114
  have hL : Loc fun o => (V o).2 := hV.1.comp Prod.snd
  rw [L2Filtration.addIdentity, L2Filtration.mulIdentity_2, y.mean _ hu, valueEqZero_63 _ hL, mul_zero, add_zero]

theorem submoduleMatrixGt_10 (θ : ℝ≥0) (y : FamImpl w (∀ α, ZMod (q α)))
    (V : MixedSampleSpace → (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) (hV : IsUniformLocal V) :
    IsFixedByStabilizer V (y.Y (fun o => zMod_2 (V o).1 (V o).2) ⊞₂ θ • entropyFiltration w.A.toGaussianGeometry fun o => (V o).2) := by
  have hu : IsUniformLocal fun o => zMod_2 (V o).1 (V o).2 := hV.comp zModGt_114
  have hL : Loc fun o => (V o).2 := hV.1.comp Prod.snd
  have h₁ : IsFixedByStabilizer V (y.Y fun o => zMod_2 (V o).1 (V o).2) :=
    (y.fix _ hu).mono fun ω ω' h => by simp only [h]
  have h₂ : IsFixedByStabilizer V (entropyFiltration w.A.toGaussianGeometry fun o => (V o).2) :=
    (submoduleMatrix_3 hL).mono fun ω ω' h => congrArg Prod.snd h
  intro g hg
  rw [isometrySmulLipschitzWithEq, smul_comm, h₁ g hg, h₂ g hg]

def famZMod_7 (θ : ℝ≥0) (q' : σ → ℕ) [∀ α, NeZero (q' α)] (y : FamImpl w (∀ α, ZMod (q α))) :
    FamImpl w ((∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) where
  Y V := y.Y (fun o => zMod_2 (V o).1 (V o).2) ⊞₂ θ • entropyFiltration w.A.toGaussianGeometry fun o => (V o).2
  eqv := zModGt_83 θ y
  mean := valueEqZero_1067 θ y
  fix := submoduleMatrixGt_10 θ y

def famZMod_2 (θ : ℝ≥0) (q' : σ → ℕ) [∀ α, NeZero (q' α)] (y : FamImpl w (∀ α, ZMod (q α))) :
    FamImpl w (∀ α, ZMod (q α)) :=
  push (toExtLeMatrix 2 Prod.fst Prod.snd (famZMod_7 θ q' y))

theorem zModGt_95 (ρ : ℝ≥0) (y : FamImpl w (∀ α, ZMod (q α))) :
    Eqv fun V : MixedSampleSpace → (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) =>
      y.Y (fun o => zMod_2 (V o).2 (V o).1) ⊞₂ ρ • entropyFiltration w.A.toGaussianGeometry fun o => (V o).2 := by
  intro g V hV
  have hu : IsUniformLocal fun o => zMod_2 (V o).2 (V o).1 := hV.comp zModGt_41
  have hL : Loc fun o => (V o).2 := hV.1.comp Prod.snd
  simp only
  rw [isometrySmulLipschitzWithEq, smul_comm, locIdentity g hL, y.eqv g _ hu]
  rfl

theorem valueEqZero_1196 (ρ : ℝ≥0) (y : FamImpl w (∀ α, ZMod (q α)))
    (V : MixedSampleSpace → (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) (hV : IsUniformLocal V) :
    (y.Y (fun o => zMod_2 (V o).2 (V o).1) ⊞₂ ρ • entropyFiltration w.A.toGaussianGeometry fun o => (V o).2).firstMoment = 0 := by
  have hu : IsUniformLocal fun o => zMod_2 (V o).2 (V o).1 := hV.comp zModGt_41
  have hL : Loc fun o => (V o).2 := hV.1.comp Prod.snd
  rw [L2Filtration.addIdentity, L2Filtration.mulIdentity_2, y.mean _ hu, valueEqZero_63 _ hL, mul_zero, add_zero]

theorem submoduleMatrixGt_12 (ρ : ℝ≥0) (y : FamImpl w (∀ α, ZMod (q α)))
    (V : MixedSampleSpace → (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) (hV : IsUniformLocal V) :
    IsFixedByStabilizer V (y.Y (fun o => zMod_2 (V o).2 (V o).1) ⊞₂ ρ • entropyFiltration w.A.toGaussianGeometry fun o => (V o).2) := by
  have hu : IsUniformLocal fun o => zMod_2 (V o).2 (V o).1 := hV.comp zModGt_41
  have hL : Loc fun o => (V o).2 := hV.1.comp Prod.snd
  have h₁ : IsFixedByStabilizer V (y.Y fun o => zMod_2 (V o).2 (V o).1) :=
    (y.fix _ hu).mono fun ω ω' h => by simp only [h]
  have h₂ : IsFixedByStabilizer V (entropyFiltration w.A.toGaussianGeometry fun o => (V o).2) :=
    (submoduleMatrix_3 hL).mono fun ω ω' h => congrArg Prod.snd h
  intro g hg
  rw [isometrySmulLipschitzWithEq, smul_comm, h₁ g hg, h₂ g hg]

def famZMod_5 (ρ : ℝ≥0) (q' : σ → ℕ) [∀ α, NeZero (q' α)] (y : FamImpl w (∀ α, ZMod (q α))) :
    FamImpl w ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) where
  Y V := y.Y (fun o => zMod_2 (V o).2 (V o).1) ⊞₂ ρ • entropyFiltration w.A.toGaussianGeometry fun o => (V o).2
  eqv := zModGt_95 ρ y
  mean := valueEqZero_1196 ρ y
  fix := submoduleMatrixGt_12 ρ y

def restrictImpl (ρ : ℝ≥0) (q' : σ → ℕ) [∀ α, NeZero (q' α)] (y : FamImpl w (∀ α, ZMod (q α))) :
    FamImpl w (∀ α, ZMod (q' α)) :=
  push (famZMod_5 ρ q' y)

end ZModCarrier

section Relations

variable {Γ : Type} [Fintype Γ]

def CondSuccCondition (y y' : FamImpl w Γ) (e : ℝ) : Prop := ∀ X : MixedSampleSpace → Γ, IsUniformLocal X → dist (y.Y X) (y'.Y X) ≤ e

def RationalPointInProof (y : FamImpl w Γ) (R D o : ℝ) : Prop := ∀ X : MixedSampleSpace → Γ, IsUniformLocal X → w.IsHomogeneousSubalgebraCondition (y.Y X) R D o

def CoeffCondition_3 (y : FamImpl w Γ) (R o : ℝ) : Prop :=
  ∀ X : MixedSampleSpace → Γ, IsUniformLocal X → ∃ u : w.A.M.F, StepCondition u R ∧ dist u (y.Y X) ≤ o

def distLeAdd (y : FamImpl w Γ) (S Λ e : ℝ) : Prop :=
  ∀ X X' : MixedSampleSpace → Γ, IsUniformLocal X → IsUniformLocal X' → ∀ τ : ℝ, 0 ≤ τ → τ ≤ 1 → eventProbability (fun o => X o ≠ X' o) ≤ τ →
    dist (y.Y X) (y.Y X') ≤ e + Λ * toFunToLex τ S

end Relations


section Laws

variable {Γ Γ' Φ : Type} [Fintype Γ] [Fintype Γ'] [Fintype Φ]

theorem uniqueApplySymmApply (e : Γ' ≃ Γ) : SubmoduleCondition_3 e := by
  intro c
  have h1 : Nat.card {a // e a = c} = 1 := by
    rw [Nat.card_eq_one_iff_exists]
    exact ⟨⟨e.symm c, e.apply_symm_apply c⟩, fun x =>
      Subtype.ext ((e.symm_apply_apply x.1).symm.trans (congrArg e.symm x.2))⟩
  rw [h1, one_mul, Fintype.card_congr e]

theorem toFunInvFunMap : SubmoduleCondition_3 (Prod.snd : Φ × Γ → Γ) := by
  intro c
  have e : {a : Φ × Γ // a.2 = c} ≃ Φ :=
    { toFun := fun a => a.1.1
      invFun := fun x => ⟨(x, c), rfl⟩
      left_inv := fun a => by obtain ⟨⟨x, y⟩, h⟩ := a; simp only at h; subst h; rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod]

theorem toFunInvFunMap_2 : SubmoduleCondition_3 (Prod.fst : Γ × Φ → Γ) := by
  intro c
  have e : {a : Γ × Φ // a.1 = c} ≃ Φ :=
    { toFun := fun a => a.1.2
      invFun := fun x => ⟨(c, x), rfl⟩
      left_inv := fun a => by obtain ⟨⟨x, y⟩, h⟩ := a; simp only at h; subst h; rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod, mul_comm]

theorem pushIdentity (y : FamImpl w (Γ × Φ)) (X : MixedSampleSpace → Γ) (U : MixedSampleSpace → Φ) (h : IsUniformLocal (pairVariables X U)) :
    (push y).Y X = projFixedByStabilizer X (y.Y (pairVariables X U)) :=
  submoduleIdentity_151 y X U h

theorem hXEqvEq (y : FamImpl w Γ) (X X' : MixedSampleSpace → Γ) (hX : IsUniformLocal X) (hX' : IsUniformLocal X') :
    radius (y.Y X) = radius (y.Y X') := by
  obtain ⟨g, hg⟩ := InjInjectivePadicValNatData.mulEqFderiv hX hX'
  rw [← hg, ← y.eqv g X hX]
  have hip : conePairing (g • y.Y X) (g • y.Y X) = conePairing (y.Y X) (y.Y X) := matrixIdentity_11 g _ _
  have hsq : ∀ x : w.A.M.F, conePairing x x = radius x ^ 2 := fun x => by
    simp only [conePairing, dist_self]; ring
  rw [hsq, hsq] at hip
  exact ((pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 hip).symm

open Classical in
def submoduleInProof_46 (y : FamImpl w Γ) : ℝ := if h : ∃ X : MixedSampleSpace → Γ, IsUniformLocal X then radius (y.Y h.choose) else 0

theorem submoduleIdentity_5 (y : FamImpl w Γ) (X : MixedSampleSpace → Γ) (hX : IsUniformLocal X) : submoduleInProof_46 y = radius (y.Y X) := by
  have hex : ∃ X : MixedSampleSpace → Γ, IsUniformLocal X := ⟨X, hX⟩
  rw [submoduleInProof_46, dif_pos hex]
  exact hXEqvEq y _ _ hex.choose_spec hX

end Laws

end FamilyOperations

end ArtinLSeries
