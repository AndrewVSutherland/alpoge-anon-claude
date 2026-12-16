module

public import P.ResidueBoxFamilies.RationalPointProperty.SomeRev
public import P.ResidueBoxFamilies.FamilyOperations.ActZMod
import P.Framework.PrimePowerFiltrations.LiftingModels.EqvPerm
import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.Setoid
import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MatrixIdentity
import P.GaloisPrimeEstimates.ScaleParameters.Mono

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.ShiftedCoefficientFamilies

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.ProjectiveLineCones ArtinLSeries.Filter

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData}

section NameSpanChartKindData

variable {σ : Type}

def lift {q : σ → ℕ} (Z : ∀ α, ZMod (q α)) : σ → ℤ := fun α => ((Z α).val : ℤ)

def zMod_23 {q : σ → ℕ} (A : ∀ α, ZMod (q α)) (x : σ → ℤ) : ∀ α, ZMod (q α) :=
  fun α => A α + ((x α : ℤ) : ZMod (q α))

variable {Φ : Type} {r : ℕ}

def polynomialIdentityGt_2 (v : SpecAlgebraicClosureCarrier) (x : Φ × Fin (r + 1) → ℤ) : Φ × Fin (r + 1) → ℤ :=
  fun p => revAevalIdentity v (fun l => x (p.1, l)) p.2

def zMod_37 {q : Φ × Fin (r + 1) → ℕ} (i : ℕ) (A : ∀ α, ZMod (q α)) :
    ∀ p : Φ × {l : Fin (r + 1) // (l : ℕ) ≤ i}, ZMod (q (p.1, p.2.1)) :=
  fun p => A (p.1, p.2.1)

def artinLSeriesMatrix_3 (i : ℕ) (x : Φ × Fin (r + 1) → ℤ) : Φ × {l : Fin (r + 1) // (l : ℕ) ≤ i} → ℤ :=
  fun p => x (p.1, p.2.1)

end NameSpanChartKindData

section Entry

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {q q' : Φ × Fin (r + 1) → ℕ}
  [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]

def zModLift (v : SpecAlgebraicClosureCarrier) (ρ₀ : ℝ≥0) (Y : FamImpl w (∀ α, ZMod (q α)))
    (X : MixedSampleSpace → (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) : w.A.M.F :=
  Y.Y (fun o => zMod_23 (X o).2 (polynomialIdentityGt_2 v (lift (X o).1))) ⊞₂
    (boxSum (Finset.range r) (fun i => entropyFiltration w.A.toGaussianGeometry fun o => zMod_37 i (X o).2) ⊞₂
      ρ₀ • entropyFiltration w.A.toGaussianGeometry fun o => (X o).2)

theorem zModGt_22 (v : SpecAlgebraicClosureCarrier) :
    SubmoduleCondition_3 fun a : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) => zMod_23 a.2 (polynomialIdentityGt_2 v (lift a.1)) := by
  intro c
  have e : {a : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) // zMod_23 a.2 (polynomialIdentityGt_2 v (lift a.1)) = c} ≃
      (∀ α, ZMod (q' α)) :=
    { toFun := fun a => a.1.1
      invFun := fun d => ⟨(d, fun α => c α - ((polynomialIdentityGt_2 v (lift d) α : ℤ) : ZMod (q α))), by
        funext α; simp only [zMod_23]; ring⟩
      left_inv := fun a => by
        obtain ⟨⟨d, x⟩, h⟩ := a
        apply Subtype.ext
        simp only [Prod.mk.injEq, true_and]
        funext α
        have h' := congrFun h α
        simp only [zMod_23] at h'
        rw [← h']
        ring
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod]

theorem eqvInProof_41 (v : SpecAlgebraicClosureCarrier) (ρ₀ : ℝ≥0) (Y : FamImpl w (∀ α, ZMod (q α))) :
    Eqv (zModLift (q' := q') v ρ₀ Y) := by
  intro g X hX
  have hu : IsUniformLocal fun o => zMod_23 (X o).2 (polynomialIdentityGt_2 v (lift (X o).1)) := hX.comp (zModGt_22 v)
  have hL : ∀ i, Loc fun o => zMod_37 i (X o).2 := fun i => hX.1.comp fun x => zMod_37 i x.2
  have hL2 : Loc fun o => (X o).2 := hX.1.comp Prod.snd
  have hB : g • boxSum (Finset.range r) (fun i => entropyFiltration w.A.toGaussianGeometry fun o => zMod_37 i (X o).2) =
      boxSum (Finset.range r) (fun i => entropyFiltration w.A.toGaussianGeometry fun o => zMod_37 i (moveVar g X o).2) := by
    rw [spanIdentity_2]
    exact spanIdentity fun i _ => locIdentity g (hL i)
  simp only [zModLift]
  rw [isometrySmulLipschitzWithEq, isometrySmulLipschitzWithEq, hB, smul_comm, locIdentity g hL2, Y.eqv g _ hu]
  rfl

theorem valueEqZero_465 (v : SpecAlgebraicClosureCarrier) (ρ₀ : ℝ≥0) (Y : FamImpl w (∀ α, ZMod (q α)))
    (X : MixedSampleSpace → (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) (hX : IsUniformLocal X) :
    (zModLift v ρ₀ Y X).firstMoment = 0 := by
  have hu : IsUniformLocal fun o => zMod_23 (X o).2 (polynomialIdentityGt_2 v (lift (X o).1)) := hX.comp (zModGt_22 v)
  have hL : ∀ i, Loc fun o => zMod_37 i (X o).2 := fun i => hX.1.comp fun x => zMod_37 i x.2
  have hL2 : Loc fun o => (X o).2 := hX.1.comp Prod.snd
  simp only [zModLift]
  rw [L2Filtration.addIdentity, L2Filtration.addIdentity, L2Filtration.mulIdentity_2, Y.mean _ hu, ZeroFreeHalfPlane.spanEqZero_2, (matrixCondition hL2).eNNRealLeBall,
    Finset.sum_eq_zero fun i _ => (matrixCondition (hL i)).eNNRealLeBall]
  simp

theorem submoduleMatrix_96 (v : SpecAlgebraicClosureCarrier) (ρ₀ : ℝ≥0) (Y : FamImpl w (∀ α, ZMod (q α)))
    (X : MixedSampleSpace → (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) (hX : IsUniformLocal X) :
    IsFixedByStabilizer X (zModLift v ρ₀ Y X) := by
  have hu : IsUniformLocal fun o => zMod_23 (X o).2 (polynomialIdentityGt_2 v (lift (X o).1)) := hX.comp (zModGt_22 v)
  have hL : ∀ i, Loc fun o => zMod_37 i (X o).2 := fun i => hX.1.comp fun x => zMod_37 i x.2
  have hL2 : Loc fun o => (X o).2 := hX.1.comp Prod.snd
  have h₁ : IsFixedByStabilizer X (Y.Y fun o => zMod_23 (X o).2 (polynomialIdentityGt_2 v (lift (X o).1))) :=
    (Y.fix _ hu).mono fun ω ω' h => by simp only [h]
  have h₂ : IsFixedByStabilizer X (boxSum (Finset.range r) fun i => entropyFiltration w.A.toGaussianGeometry fun o => zMod_37 i (X o).2) := by
    intro g hg
    rw [spanIdentity_2]
    exact spanIdentity fun i _ => ((submoduleMatrix_3 (hL i)).mono fun ω ω' h => by simp only [h]) g hg
  have h₃ : IsFixedByStabilizer X (entropyFiltration w.A.toGaussianGeometry fun o => (X o).2) :=
    (submoduleMatrix_3 hL2).mono fun ω ω' h => congrArg Prod.snd h
  intro g hg
  simp only [zModLift]
  rw [isometrySmulLipschitzWithEq, isometrySmulLipschitzWithEq, smul_comm, h₁ g hg, h₂ g hg, h₃ g hg]

def famZMod_10 (v : SpecAlgebraicClosureCarrier) (ρ₀ : ℝ≥0) (Y : FamImpl w (∀ α, ZMod (q α))) :
    FamImpl w ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) where
  Y := zModLift v ρ₀ Y
  eqv := eqvInProof_41 v ρ₀ Y
  mean := valueEqZero_465 v ρ₀ Y
  fix := submoduleMatrix_96 v ρ₀ Y

variable (q') in
def evalIdentity_2 (v : SpecAlgebraicClosureCarrier) (ρ₀ : ℝ≥0) (Y : FamImpl w (∀ α, ZMod (q α))) : FamImpl w (∀ α, ZMod (q' α)) :=
  FamilyOperations.push (famZMod_10 v ρ₀ Y)

end Entry

section entryInProof_4

variable {Γ Φ : Type} [Fintype Γ] {m : ℕ}

def famInProof_26 (v : SpecAlgebraicClosureCarrier) (ρ₀ : ℝ≥0) (T : Γ → Φ × Fin (m + 1) → ℤ) (X : MixedSampleSpace → Γ) : w.A.M.F :=
  (famInProof (w := w) m v T).Y X ⊞₂ ρ₀ • entropyFiltration w.A.toGaussianGeometry fun o => T (X o)

theorem eqvInProof_47 (v : SpecAlgebraicClosureCarrier) (ρ₀ : ℝ≥0) (T : Γ → Φ × Fin (m + 1) → ℤ) :
    Eqv (famInProof_26 (w := w) v ρ₀ T) := by
  intro g X hX
  have hL : Loc fun o => T (X o) := hX.1.comp T
  simp only [famInProof_26]
  rw [isometrySmulLipschitzWithEq, smul_comm, locIdentity g hL, (famInProof (w := w) m v T).eqv g X hX]
  rfl

theorem locAddIdentity (v : SpecAlgebraicClosureCarrier) (ρ₀ : ℝ≥0) (T : Γ → Φ × Fin (m + 1) → ℤ) (X : MixedSampleSpace → Γ) (hX : IsUniformLocal X) :
    (famInProof_26 (w := w) v ρ₀ T X).firstMoment = 0 := by
  have hL : Loc fun o => T (X o) := hX.1.comp T
  simp only [famInProof_26]
  rw [L2Filtration.addIdentity, L2Filtration.mulIdentity_2, (famInProof (w := w) m v T).mean X hX, (matrixCondition hL).eNNRealLeBall, mul_zero, add_zero]

theorem submoduleMatrix_198 (v : SpecAlgebraicClosureCarrier) (ρ₀ : ℝ≥0) (T : Γ → Φ × Fin (m + 1) → ℤ) (X : MixedSampleSpace → Γ) (hX : IsUniformLocal X) :
    IsFixedByStabilizer X (famInProof_26 (w := w) v ρ₀ T X) := by
  have hL : Loc fun o => T (X o) := hX.1.comp T
  have h₁ := (famInProof (w := w) m v T).fix X hX
  have h₂ : IsFixedByStabilizer X (entropyFiltration w.A.toGaussianGeometry fun o => T (X o)) := (submoduleMatrix_3 hL).mono fun ω ω' h => congrArg T h
  intro g hg
  simp only [famInProof_26]
  rw [isometrySmulLipschitzWithEq, smul_comm, h₁ g hg, h₂ g hg]

variable (m) in
def famInProof_19 (v : SpecAlgebraicClosureCarrier) (ρ₀ : ℝ≥0) (T : Γ → Φ × Fin (m + 1) → ℤ) : FamImpl w Γ where
  Y := famInProof_26 v ρ₀ T
  eqv := eqvInProof_47 v ρ₀ T
  mean := locAddIdentity v ρ₀ T
  fix := submoduleMatrix_198 v ρ₀ T

def castLESuccLeSucc_2 {r : ℕ} (hm : m ≤ r) (T : Γ → Φ × Fin (r + 1) → ℤ) : Γ → Φ × Fin (m + 1) → ℤ :=
  fun γ p => T γ (p.1, Fin.castLE (Nat.succ_le_succ hm) p.2)

end entryInProof_4

section entryInProof_2

variable {Γ Θ : Type} [Fintype Γ]

theorem eqvSubmodule_6 (c : ℝ≥0) (T : Γ → Θ) : Eqv fun X : MixedSampleSpace → Γ => c • entropyFiltration w.A.toGaussianGeometry fun o => T (X o) := by
  intro g X hX
  have hL : Loc fun o => T (X o) := hX.1.comp T
  rw [smul_comm, locIdentity g hL]
  rfl

theorem valueEqZero_1350 (c : ℝ≥0) (T : Γ → Θ) (X : MixedSampleSpace → Γ) (hX : IsUniformLocal X) :
    (c • entropyFiltration w.A.toGaussianGeometry fun o => T (X o)).firstMoment = 0 := by
  have hL : Loc fun o => T (X o) := hX.1.comp T
  rw [L2Filtration.mulIdentity_2, (matrixCondition hL).eNNRealLeBall, mul_zero]

theorem submoduleMatrixGt_9 (c : ℝ≥0) (T : Γ → Θ) (X : MixedSampleSpace → Γ) (hX : IsUniformLocal X) :
    IsFixedByStabilizer X (c • entropyFiltration w.A.toGaussianGeometry fun o => T (X o)) := by
  have hL : Loc fun o => T (X o) := hX.1.comp T
  have h : IsFixedByStabilizer X (entropyFiltration w.A.toGaussianGeometry fun o => T (X o)) := (submoduleMatrix_3 hL).mono fun ω ω' h => congrArg T h
  intro g hg
  rw [smul_comm, h g hg]

def famInProof_14 (c : ℝ≥0) (T : Γ → Θ) : FamImpl w Γ where
  Y X := c • entropyFiltration w.A.toGaussianGeometry fun o => T (X o)
  eqv := eqvSubmodule_6 c T
  mean := valueEqZero_1350 c T
  fix := submoduleMatrixGt_9 c T

end entryInProof_2

end ArtinLSeries.ShiftedCoefficientFamilies
