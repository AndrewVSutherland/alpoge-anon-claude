module

public import P.Framework.PrimePowerFiltrations.EquivariantRules.ShiftProj
public import P.Framework.PrimePowerFiltrations.EquivariantRules.TacticTraceDivisibilityY

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0 ENNRealIsDenseTheory
variable {Γ Δ Θ Λ : Type}
theorem distBound_30 {K : Type} [Field K] {W : GaussianGeometry K} (Z : MixedSampleSpace → Γ) (x : W.M.F) {δ : ℝ}
    (h : ∀ g : mixedRenamingGroup, moveVar g Z = Z → dist (g • x) x ≤ δ) :
    dist x (projFixedByStabilizer Z x) ≤ δ := by
  let S := adjoinLeSubmodule (Setoid.ker Z)
  have : IsIsometricSMul S W.M.F := ⟨fun s => isometry_smul W.M.F s.1⟩
  obtain ⟨p, hp, hd⟩ := distLeR (G := S) x δ fun g => h g.1 (setoidIff_2.2 g.2)
  have cc := (submoduleMatrixIsClosed (X := W.M.F) Z).1.projIdentitySmul (submoduleMatrixIsClosed Z).2
  exact (distBound_14 cc x fun g hg => hp ⟨g, setoidIff_2.1 hg⟩).trans (dist_comm x p ▸ hd)

namespace ShareDistSmulTheory
theorem vIdentity {g : mixedRenamingGroup} {Z : MixedSampleSpace → Γ} {V : MixedSampleSpace → Δ} (h : moveVar g Z = Z) (hV : IsDeterminedBy V Z) :
    moveVar g V = V := funext fun ω => hV _ _ (congrFun h ω)
theorem zIdentity_7 (g : mixedRenamingGroup) (Z : MixedSampleSpace → Γ) : moveVar g (moveVar g⁻¹ Z) = Z :=
  ExportDependsOnTheory.zIdentity_4 g Z
theorem zIdentity_8 (g : mixedRenamingGroup) (Z : MixedSampleSpace → Γ) : moveVar g⁻¹ (moveVar g Z) = Z := by
  simpa only [inv_inv] using zIdentity_7 g⁻¹ Z
theorem addIdentity_34 [Fintype Γ] [AddCommGroup Γ] {E f : MixedSampleSpace → Γ} {Z : MixedSampleSpace → Δ} (hE : IsUniformLocal E)
    (h : Indep E Z) (hf : IsDeterminedBy f Z) :
    ∃ g : mixedRenamingGroup, moveVar g E = (fun ω => E ω + f ω) ∧ moveVar g Z = Z := by
  obtain ⟨κ, hκ⟩ := detLogLeToSubring hf
  obtain ⟨g, hg, keep⟩ := locIdentity_5 hE h fun z => Equiv.addRight (κ z)
  exact ⟨g, hg.trans (funext fun ω => by simp [hκ]), keep⟩
theorem addIdentity_70 [Fintype Γ] [AddCommGroup Γ] {E₁ E₂ f₁ f₂ : MixedSampleSpace → Γ} {Z : MixedSampleSpace → Δ}
    (hE : IsUniformLocal (pairVariables E₁ E₂)) (h : Indep (pairVariables E₁ E₂) Z) (h₁ : IsDeterminedBy f₁ Z) (h₂ : IsDeterminedBy f₂ Z) :
    ∃ g : mixedRenamingGroup, moveVar g E₁ = (fun ω => E₁ ω + f₁ ω) ∧ moveVar g E₂ = (fun ω => E₂ ω + f₂ ω) ∧
      moveVar g Z = Z := by
  obtain ⟨g, hg, keep⟩ := addIdentity_34 hE h (zInProof h₁ h₂)
  exact ⟨g, funext fun ω => congrArg Prod.fst (congrFun hg ω),
    funext fun ω => congrArg Prod.snd (congrFun hg ω), keep⟩
theorem algebraicNumbersEqConj [Fintype Γ] {E E' : MixedSampleSpace → Γ} (h : IsUniformLocal E) (h' : IsUniformLocal E') :
    ∃ g : mixedRenamingGroup, moveVar g E = E' := conj' h.1 h'.1 (bothInProof h h')
theorem addGt_2 [Fintype Γ] [AddCommGroup Γ] {E E' : MixedSampleSpace → Γ} (h : IsUniformLocal (pairVariables E E')) :
    IsUniformLocal fun ω => E ω + E' ω := by
  obtain ⟨-, u', i⟩ := indepIff.1 h
  simpa only [add_comm] using (shift u' i.symm (submoduleInjectiveSubmodule E)).1
theorem indepGt_2 {A : MixedSampleSpace → Γ} {B : MixedSampleSpace → Δ} {Z : MixedSampleSpace → Θ} (hAB : Indep A B)
    (h : Indep (pairVariables A B) Z) : Indep A (pairVariables B Z) :=
  (h.symm.elimInProof hAB).2.mono (submoduleInjectiveSubmodule A) (zInProof (submoduleInjective_2 Z B) (submoduleInjective Z B))

variable {K : Type} [Field K] {W : GaussianGeometry K}
theorem eqvSmul [Fintype Γ] {x : (MixedSampleSpace → Γ) → W.M.F} (h : Eqv x) (c : ℝ≥0) :
    Eqv fun E => c • x E := fun g E hE => by rw [smul_comm, h g E hE]
theorem submoduleMatrixGt {Z : MixedSampleSpace → Γ} {x y : W.M.F} (hx : IsFixedByStabilizer Z x) (hy : IsFixedByStabilizer Z y) : IsFixedByStabilizer Z (x ⊞₂ y) :=
  (submoduleMatrixIsClosed Z).1.box _ hx _ hy
theorem submoduleMatrix_7 {Z : MixedSampleSpace → Γ} {x : W.M.F} (hx : IsFixedByStabilizer Z x) (c : ℝ≥0) : IsFixedByStabilizer Z (c • x) :=
  (submoduleMatrixIsClosed Z).1.smul c _ hx
theorem submoduleMatrix_11 (Z : MixedSampleSpace → Γ) (u : W.M.F) : IsFixedByStabilizer Z (projFixedByStabilizer Z u) :=
  projMembership ((submoduleMatrixIsClosed Z).1.projIdentitySmul (submoduleMatrixIsClosed Z).2) u
theorem distBound_12 (Z : MixedSampleSpace → Γ) (u u' : W.M.F) : dist (projFixedByStabilizer Z u) (projFixedByStabilizer Z u') ≤ dist u u' := by
  have := (lipschitzWithProj ((submoduleMatrixIsClosed (X := W.M.F) Z).1.projIdentitySmul (submoduleMatrixIsClosed Z).2)).dist_le_mul u u'
  rwa [NNReal.coe_one, one_mul] at this
theorem distBound_16 (u u' : W.M.F) : radius (polynomialIff u) ≤ radius (polynomialIff u') + dist u u' := by
  have evalBoundInProof := (lipschitzWithProj ((isClosedInProof_2 (X := W.M.F)).1.projIdentitySmul isClosedInProof_2.2)).dist_le_mul u u'
  rw [NNReal.coe_one, one_mul] at evalBoundInProof
  have triImpl := dist_triangle (polynomialIff u) (polynomialIff u') 0
  change radius (polynomialIff u) ≤ dist (polynomialIff u) (polynomialIff u') + radius (polynomialIff u') at triImpl
  change dist (polynomialIff u) (polynomialIff u') ≤ _ at evalBoundInProof
  linarith
theorem distBound_17 (x x' y : W.M.F) : dist (x ⊞₂ y) (x' ⊞₂ y) ≤ dist x x' := by
  simpa using distBound x y x' y
theorem distBound_18 (x y y' : W.M.F) : dist (x ⊞₂ y) (x ⊞₂ y') ≤ dist y y' := by
  simpa using distBound x y x y'
theorem spanLeCard (x y : W.M.F) : radius (x ⊞₂ y) ≤ radius x + radius y := by
  have := distBound x y 0 0
  rwa [boxEqTop] at this
theorem distBound_57 {g : mixedRenamingGroup} {Z : MixedSampleSpace → Γ} (h : IsDeterminedBy (moveVar g Z) Z) (h' : IsDeterminedBy Z (moveVar g Z))
    (u : W.M.F) : dist (g • projFixedByStabilizer Z u) (projFixedByStabilizer Z u) ≤ dist (g • u) u := by
  rw [locIdentity_3, projMonoEq h h']; exact distBound_12 Z _ _
theorem eqvEq {Z : MixedSampleSpace → Γ} {V : MixedSampleSpace → Δ} {E : MixedSampleSpace → Θ} (h : Indep V Z) (hE : IsDeterminedBy E Z)
    {u : W.M.F} (hu : IsFixedByStabilizer (pairVariables V E) u) : projFixedByStabilizer Z u = projFixedByStabilizer E u := mvPolynomialNeAeval (eqOrNeIndep h hE) hE hu

section Order
variable [Fintype Γ]
theorem distIdentity_64 {x y : (MixedSampleSpace → Γ) → W.M.F} (hx : Eqv x) (hy : Eqv y) {E E' : MixedSampleSpace → Γ}
    (hE : IsUniformLocal E) (hEImpl : IsUniformLocal E') : dist (x E') (y E') = dist (x E) (y E) := by
  obtain ⟨g, rfl⟩ := algebraicNumbersEqConj hE hEImpl
  rw [← hx g E hE, ← hy g E hE, _root_.dist_smul]
variable [AddCommGroup Γ]
theorem sumInProof_3 {δ : ℝ} {x y : (MixedSampleSpace → Γ) → W.M.F} (hx : Eqv x) (hy : Eqv y) {E E' : MixedSampleSpace → Γ}
    (hE : IsUniformLocal (pairVariables E E'))
    (h : dist (x (fun ω => E ω + E' ω) ⊞₂ y E') (x E ⊞₂ y E') ≤ δ) : DistSubmoduleCondition δ x y := by
  intro F F' hF
  obtain ⟨g, hg⟩ := algebraicNumbersEqConj hE hF
  obtain ⟨u, u', -⟩ := indepIff.1 hE
  have e₁ : F = moveVar g E := funext fun ω => (congrArg Prod.fst (congrFun hg ω)).symm
  have e₂ : F' = moveVar g E' := funext fun ω => (congrArg Prod.snd (congrFun hg ω)).symm
  subst e₁ e₂
  rwa [show (fun ω => moveVar g E ω + moveVar g E' ω) = moveVar g fun ω => E ω + E' ω from rfl,
    ← hx g _ (addGt_2 hE), ← hx g E u, ← hy g E' u', ← isometrySmulLipschitzWithEq, ← isometrySmulLipschitzWithEq, _root_.dist_smul]
theorem hEHi_2 {δ : ℝ} {x : (MixedSampleSpace → Γ) → W.M.F} (hx : Eqv x) {Z : MixedSampleSpace → Δ} {f : Δ → Γ}
    {y : W.M.F} (h : IndepDistCondition δ x Z f y) (g : mixedRenamingGroup) : IndepDistCondition δ x (moveVar g Z) f (g • y) := by
  intro E hE hi
  have u := hE.locInProof g⁻¹
  have i := hi.locInProof g⁻¹
  rw [zIdentity_8] at i
  have e : moveVar g (fun ω => moveVar g⁻¹ E ω + f (Z ω)) = fun ω => E ω + f (moveVar g Z ω) :=
    funext fun ω => congrArg (· + f (moveVar g Z ω)) (congrFun (zIdentity_7 g E) ω)
  have := h _ u i
  have s := (shift u i fun _ _ e => congrArg f e).1
  rwa [← _root_.dist_smul g, isometrySmulLipschitzWithEq, isometrySmulLipschitzWithEq, hx g _ u,
    hx g (fun ω => moveVar g⁻¹ E ω + f (Z ω)) s, e, zIdentity_7] at this
variable [W.IsDense]
theorem distLeBinEntropy_2 {δ τ : ℝ} {x : (MixedSampleSpace → Γ) → W.M.F} (hx : Eqv x) {ϱ : ℝ≥0}
    (h : DistSubmoduleCondition δ x fun E => ϱ • entropyFiltration W E) {E E' : MixedSampleSpace → Γ} (hE : IsUniformLocal E) (hEImpl : IsUniformLocal E')
    (hτ : eventProbability (fun ω => E ω ≠ E' ω) ≤ τ) (h2 : τ ≤ 1 / 2) :
    dist (x E) (x E') ≤
      2 * δ + 4 * ϱ * √(Real.binEntropy τ + τ * Real.log (Fintype.card Γ)) := by
  have binEntropyBound := binEntropyBound_2 ((hE.1.evalEqZero hEImpl.1).comp fun p : Γ × Γ => p.1 - p.2) 0
  have statement_eq_proof_type : (eventProbability fun ω => ((fun p : Γ × Γ => p.1 - p.2) ∘ pairVariables E E') ω ≠ 0) =
      eventProbability fun ω => E ω ≠ E' ω := propextSubmoduleEq fun ω => sub_ne_zero
  rw [statement_eq_proof_type] at binEntropyBound
  have p0 := ExportDependsOnTheory.valueNonneg_6 fun ω => E ω ≠ E' ω
  have mono := Real.binEntropy_strictMonoOn.monotoneOn ⟨p0, by linarith⟩
    ⟨p0.trans hτ, by linarith⟩ hτ
  have log := Real.log_natCast_nonneg (Fintype.card Γ)
  have bound : √(H fun ω => E ω - E' ω) ≤
      √(Real.binEntropy τ + τ * Real.log (Fintype.card Γ)) :=
    Real.sqrt_le_sqrt (binEntropyBound.trans (by nlinarith))
  have := distLeAdd hx h hE hEImpl
  nlinarith [ϱ.2]
theorem logBound_37 {x : (MixedSampleSpace → Γ) → W.M.F} (hx : IsCenteredEquivariant x) (h : Le x (entropyFiltration W)) {E : MixedSampleSpace → Γ}
    (hE : IsUniformLocal E) : radius (x E) ≤ √(Real.log (Fintype.card Γ)) := by
  have := polynomialIffBound hx.eqv (submoduleInProof_64 (W := W)) (valuationIffComap.1 h) hE
  rw [(matrixConditionIffPolynomialIff (x E)).1 (hx.isCentered E hE), valueEqZero_8, add_zero, add_zero] at this
  rwa [← hE.H, ← radius_sq_entropyFiltration_eq_entropy (W := W) hE.1, Real.sqrt_sq (valueNonneg _)]
end Order
def BinEntropyLogCondition (Γ : Type) [Fintype Γ] (τ κ : ℝ) : Prop :=
  τ ≤ 1 / 2 ∧ 4 * √(Real.binEntropy τ + τ * Real.log (Fintype.card Γ)) ≤ κ
variable [W.IsDense]
theorem BinEntropyLogCondition.isOpenMemTarget [Fintype Γ] [AddCommGroup Γ] {τ κ δ : ℝ} (hF : BinEntropyLogCondition Γ τ κ)
    {x : (MixedSampleSpace → Γ) → W.M.F} (hx : Eqv x) {ϱ : ℝ≥0} (h : DistSubmoduleCondition δ x fun E => ϱ • entropyFiltration W E)
    {E E' : MixedSampleSpace → Γ} (hE : IsUniformLocal E) (hEImpl : IsUniformLocal E') (hτ : eventProbability (fun ω => E ω ≠ E' ω) ≤ τ) :
    dist (x E) (x E') ≤ 2 * δ + ϱ * κ := by
  linarith [distLeBinEntropy_2 hx h hE hEImpl hτ hF.1, mul_le_mul_of_nonneg_left hF.2 ϱ.coe_nonneg]
theorem BinEntropyLogCondition.distLeMul_2 [Fintype Γ] [AddCommGroup Γ] {τ κ : ℝ} (hF : BinEntropyLogCondition Γ τ κ)
    {x : (MixedSampleSpace → Γ) → W.M.F} (hx : Eqv x) {ϱ : ℝ≥0} (h : Le x fun E => ϱ • entropyFiltration W E)
    {E E' : MixedSampleSpace → Γ} (hE : IsUniformLocal E) (hEImpl : IsUniformLocal E') (hτ : eventProbability (fun ω => E ω ≠ E' ω) ≤ τ) :
    dist (x E) (x E') ≤ ϱ * κ := by
  simpa using hF.isOpenMemTarget hx (valuationIffComap.1 h) hE hEImpl hτ

theorem indepIndepGtEq {A : MixedSampleSpace → Γ} {B : MixedSampleSpace → Δ} {Z : MixedSampleSpace → Θ} (hAB : Indep A B)
    (h : Indep (pairVariables A B) Z) {a b c d : W.M.F} (sumLeMul : IsPolarToInvariants a) (fa : IsFixedByStabilizer A a) (nb : IsPolarToInvariants b)
    (fb : IsFixedByStabilizer B b) (traceEqZero : IsFixedByStabilizer Z c) (fd : IsFixedByStabilizer Z d) :
    (a ⊞₂ b) ⊞₂ (c ⊞₂ d) = (b ⊞₂ d) ⊞₂ (a ⊞₂ c) := by
  have iA := indepGt_2 hAB h
  have gb := fb.mono (submoduleInjective B Z)
  have gc := traceEqZero.mono (submoduleInjective_2 B Z)
  have valuationLtOne := fd.mono (submoduleInjective_2 B Z)
  rw [← (distIdentity_3 iA sumLeMul fa gb (submoduleMatrixGt gc valuationLtOne)).2, boxMidIdentityEq (b ⊞₂ d),
    ← (distIdentity_3 iA sumLeMul fa gc (submoduleMatrixGt gb valuationLtOne)).2, boxMidIdentityEq c d,
    (distIdentity_3 (indepInProof_3 h (submoduleInjective_2 A B)) nb fb fd traceEqZero).2, boxMidIdentityEq _ c]
theorem indepGtMonoEq {A : MixedSampleSpace → Γ} {B : MixedSampleSpace → Δ} {Z : MixedSampleSpace → Θ} {C : MixedSampleSpace → Λ}
    (hAB : Indep A B) (h : Indep (pairVariables A B) Z) (hC : IsDeterminedBy C Z) {a b u : W.M.F} (sumLeMul : IsPolarToInvariants a)
    (fa : IsFixedByStabilizer A a) (nb : IsPolarToInvariants b) (fb : IsFixedByStabilizer B b) (hu : IsFixedByStabilizer Z u) :
    projFixedByStabilizer (pairVariables A C) ((a ⊞₂ b) ⊞₂ u) = a ⊞₂ projFixedByStabilizer C u := by
  have iA := indepGt_2 hAB h
  rw [← (distIdentity_3 iA sumLeMul fa (fb.mono (submoduleInjective B Z)) (hu.mono (submoduleInjective_2 B Z))).2]
  exact boxMonoEq iA (indepInProof_3 h (submoduleInjective_2 A B)) hC sumLeMul fa nb fb hu
end ShareDistSmulTheory
end ArithmeticProofFramework.ResidueGeometry
