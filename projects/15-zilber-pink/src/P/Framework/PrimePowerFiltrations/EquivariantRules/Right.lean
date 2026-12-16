module

public import P.Framework.PrimePowerFiltrations.EquivariantRules.MatrixCondition

@[expose] public section

open scoped NNReal

noncomputable section

namespace ArithmeticProofFramework.ResidueGeometry.DependsOnIndATheory

open RadialMetricAction IsCompleteCAT0

variable {Γ Δ Θ : Type}

theorem submoduleInjectiveSubmodule (Z : MixedSampleSpace → Γ) : IsDeterminedBy Z Z := fun _ _ h => h
theorem submoduleInjective (Z : MixedSampleSpace → Γ) (Z' : MixedSampleSpace → Δ) : IsDeterminedBy Z (pairVariables Z Z') :=
  fun _ _ h => congrArg Prod.fst h
theorem submoduleInjective_2 (Z : MixedSampleSpace → Γ) (Z' : MixedSampleSpace → Δ) : IsDeterminedBy Z' (pairVariables Z Z') :=
  fun _ _ h => congrArg Prod.snd h
theorem dependsOnGt (f : Γ → Δ) (Z : MixedSampleSpace → Γ) : IsDeterminedBy (fun ω => f (Z ω)) Z :=
  fun _ _ => congrArg f
theorem indepInProof_14 {Z : MixedSampleSpace → Γ} {Y : MixedSampleSpace → Δ} {Y' : MixedSampleSpace → Θ} (h : Indep Z (pairVariables Y Y')) :
    Indep Z Y := h.mono (submoduleInjectiveSubmodule Z) (submoduleInjective Y Y')
theorem indepInProof_13 {Z : MixedSampleSpace → Γ} {Y : MixedSampleSpace → Δ} {Y' : MixedSampleSpace → Θ} (h : Indep Z (pairVariables Y Y')) :
    Indep Z Y' := h.mono (submoduleInjectiveSubmodule Z) (submoduleInjective_2 Y Y')

theorem pairwiseGtDisjoint {Z : MixedSampleSpace → Γ} {Z' : MixedSampleSpace → Δ} (h : Indep Z Z') :
    ∃ (g : mixedRenamingGroup) (I I' : Finset MixedAlphabetIndex),
    Disjoint I I' ∧ DependsOn (moveVar g Z) (I : Set MixedAlphabetIndex) ∧ DependsOn (moveVar g Z') (I' : Set MixedAlphabetIndex) :=
  let ⟨g, I, hI, hDepPos_3⟩ := MutuallyIndependent.pairwiseGtDisjoint (Γ := fun b : Bool => cond b Γ Δ)
    (Z := fun b => match b with | true => Z | false => Z') ⟨fun b => b.rec h.2.1 h.1, fun c => by
      rw [Fintype.prod_bool, ← h.2.2 (c true) (c false)]
      exact ExportDependsOnTheory.propextSubmoduleEq fun ω => by simpa [Bool.forall_bool] using And.comm⟩
  ⟨g, I true, I false, hI (by decide), hDepPos_3 true, hDepPos_3 false⟩
theorem dependsOnInProof_6 {Z : MixedSampleSpace → Γ} {Z' : MixedSampleSpace → Δ} {I : Set MixedAlphabetIndex} (h : DependsOn Z I)
    (h' : IsDeterminedBy Z' Z) : DependsOn Z' I := fun _ _ e => h' _ _ (h e)
theorem locInProof_14 {Z : MixedSampleSpace → Γ} {Z' : MixedSampleSpace → Δ} (h : IsDeterminedBy Z' Z) (g : mixedRenamingGroup) :
    IsDeterminedBy (moveVar g Z') (moveVar g Z) := fun _ _ e => h _ _ e

variable [Fintype Γ]

theorem algebraicNumbersEqConj {E E' : MixedSampleSpace → Γ} {Z : MixedSampleSpace → Δ} (hE : IsUniformLocal E) (hEImpl : IsUniformLocal E') (h : Indep E Z)
    (h' : Indep E' Z) : ∃ g : mixedRenamingGroup, moveVar g E = E' ∧ moveVar g Z = Z := by
  obtain ⟨g, hg⟩ := conj' (Loc.evalEqZero h.1 h.2.1) (Loc.evalEqZero h'.1 h'.2.1)
    fun c => by simp only [pairVariables, Prod.ext_iff]; rw [h.2.2, h'.2.2, hE.2, hEImpl.2]
  exact ⟨g, by simpa [funext_iff, Prod.ext_iff, forall_and, pairVariables, moveVar] using hg⟩

theorem conjHEEq {K : Type} [Field K] {W : GaussianGeometry K} {x : (MixedSampleSpace → Γ) → W.M.F} (hx : Eqv x)
    {E E' : MixedSampleSpace → Γ} (hE : IsUniformLocal E) (hEImpl : IsUniformLocal E') : radius (x E) = radius (x E') := by
  obtain ⟨g, hg⟩ := conj' hE.1 hEImpl.1 fun c => by rw [hE.2, hEImpl.2]
  have distLeMul_39 : g • (0 : W.M.F) = 0 := by
    simpa only [RadialMetricAction.zero_smul'] using smul_comm g (0 : NNReal) (0 : W.M.F)
  rw [← hg, ← hx g E hE, radius, radius, ← dist_smul g (x E) 0, distLeMul_39]

variable [AddCommGroup Γ]

theorem shift {E : MixedSampleSpace → Γ} {Z : MixedSampleSpace → Δ} (hE : IsUniformLocal E) (h : Indep E Z) (κ : Δ → Γ) :
    IsUniformLocal (fun ω => E ω + κ (Z ω)) ∧ Indep (fun ω => E ω + κ (Z ω)) Z :=
  h.mvPolynomialDvdAeval hE fun z => Equiv.addRight (κ z)

structure LeadInlCarrier (A D : MixedSampleSpace → Γ) (Z : MixedSampleSpace → Δ) : Prop where
  indAInProof : IsUniformLocal A
  indAInProof_2 : IsUniformLocal D
  indA : Indep A (pairVariables D Z)
  valueEqZero_69 : Indep D Z

theorem qEqZero {A : MixedSampleSpace → Γ} {Z : MixedSampleSpace → Δ} (hA : IsUniformLocal A) (h : Indep A Z) :
    ∃ D, LeadInlCarrier A D Z := by
  obtain ⟨D, hD, ind⟩ := isRatLeSqrt Γ (Loc.evalEqZero hA.1 h.2.1)
  exact ⟨D, hA, hD, (ind.elimInProof h).2, indepInProof_13 ind⟩

namespace LeadInlCarrier

variable {A D : MixedSampleSpace → Γ} {Z : MixedSampleSpace → Δ} (h : LeadInlCarrier A D Z)

include h

omit [AddCommGroup Γ] in
theorem indepInProof_8 : Indep D (pairVariables A Z) := (h.indA.elimInProof h.valueEqZero_69).2
omit [AddCommGroup Γ] in
theorem indepInProof_21 : Indep A Z := indepInProof_13 h.indA
omit [AddCommGroup Γ] in
theorem valuationIdentity_2 : IsUniformLocal (pairVariables A D) := indepIff.2 ⟨h.indAInProof, h.indAInProof_2, indepInProof_14 h.indA⟩

theorem left (κ : Γ × Δ → Γ) : LeadInlCarrier (fun ω => A ω + κ (D ω, Z ω)) D Z :=
  have h' := shift h.indAInProof h.indA κ; ⟨h'.1, h.indAInProof_2, h'.2, h.valueEqZero_69⟩

theorem right (κ : Δ → Γ) : LeadInlCarrier A (fun ω => D ω + κ (Z ω)) Z :=
  have h' := shift h.indAInProof_2 h.valueEqZero_69 κ
  ⟨h.indAInProof, h'.1, h.indA.mono (submoduleInjectiveSubmodule A) fun _ _ e => by simp_all [pairVariables], h'.2⟩

end LeadInlCarrier

end ArithmeticProofFramework.ResidueGeometry.DependsOnIndATheory
