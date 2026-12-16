module

public import P.Framework.PrimePowerFiltrations.EquivariantRules.IsCenteredEquivariant

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.InjInjectivePadicValNatData
open RadialMetricAction

variable {Γ Δ : Type}

theorem mulEqFderiv [Fintype Γ] {E E' : MixedSampleSpace → Γ} (h : IsUniformLocal E) (h' : IsUniformLocal E') :
    ∃ g : mixedRenamingGroup, moveVar g E = E' :=
  conj' h.1 h'.1 fun c => by rw [h.2, h'.2]

theorem locIdentity_18 [Fintype Γ] {E E' : MixedSampleSpace → Γ} {Z : MixedSampleSpace → Δ} (h : IsUniformLocal E) (h' : IsUniformLocal E')
    (i : Indep E Z) (i' : Indep E' Z) : ∃ g : mixedRenamingGroup, moveVar g E = E' ∧ moveVar g Z = Z :=
  ExportDependsOnTheory.residualByPowEqDecayLog (i.1.evalEqZero i.2.1) (i'.1.evalEqZero i'.2.1) fun c => by
    simp only [Prod.ext_iff]; rw [i.2.2, i'.2.2, h.2, h'.2]

theorem locEqZ {g : mixedRenamingGroup} {Z : MixedSampleSpace → Γ} {E : MixedSampleSpace → Δ} (h : IsDeterminedBy E Z) (hg : moveVar g Z = Z) :
    moveVar g E = E :=
  funext fun ω => h _ _ (congrFun hg ω)

theorem dependsOnSubmoduleSize (I : Finset MixedAlphabetIndex) : DependsOn (submoduleSize I) (I : Set MixedAlphabetIndex) :=
  ExportDependsOnTheory.dependsOnSubmoduleSize I

theorem existsSubmoduleDisjoint (Γ : Type) [Fintype Γ] [Nonempty Γ] (I : Finset MixedAlphabetIndex) :
    ∃ (E : MixedSampleSpace → Γ) (J : Finset MixedAlphabetIndex), Disjoint I J ∧ IsUniformLocal E ∧ DependsOn E (J : Set MixedAlphabetIndex) :=
  let ⟨E, J, hd, hE, hJImpl⟩ := finsuppIdentity Γ I
  ⟨E, J, hd, hE, ExportDependsOnTheory.dependsOnInProof_2 hJImpl⟩

theorem addGt_11 [Fintype Γ] {E : MixedSampleSpace → Γ} {Z : MixedSampleSpace → Δ} (hE : IsUniformLocal E) (hi : Indep E Z) :
    ∃ (arithmeticRoth : ℕ → MixedSampleSpace → Γ) (g : ℕ → mixedRenamingGroup), arithmeticRoth 0 = E ∧ SubmoduleKeepLocDisjointUnionRight Z arithmeticRoth g := by
  obtain ⟨A, hA⟩ := hi.2.1
  obtain ⟨B, hB⟩ := hi.1
  have : Nonempty Γ := ⟨E (Classical.arbitrary _)⟩
  choose F J hd hF hJImpl using existsSubmoduleDisjoint Γ
  let U : ℕ → Finset MixedAlphabetIndex := fun n => Nat.rec (A ∪ B) (fun _ S => S ∪ J S) n
  have mono : Monotone U := monotone_nat_of_le_succ fun _ => Finset.subset_union_left
  let arithmeticRoth : ℕ → MixedSampleSpace → Γ := fun i => Nat.casesOn i E fun k => F (U k)
  have hu : ∀ i, IsUniformLocal (arithmeticRoth i) := fun i => by cases i; exacts [hE, hF _]
  have ind : ∀ i, Indep (arithmeticRoth i) (pairVariables Z fun ω (l : Fin i) => arithmeticRoth l ω) := fun i => by
    cases i with
    | zero => exact hi.mono (fun _ _ e => e) fun _ _ e => Prod.ext e (funext fun l => l.elim0)
    | succ k =>
      have hU : A ∪ B ⊆ U k := mono (Nat.zero_le k)
      refine indepInProof (hJImpl (U k)) (fun x y hxy => Prod.ext ?_ (funext fun l => ?_))
        (hd _).symm
      · exact hA fun n hn => hxy n (hU (Finset.mem_union_left _ hn))
      · obtain ⟨_ | m, hm⟩ := l
        · exact hB fun n hn => hxy n (hU (Finset.mem_union_right _ hn))
        · exact hJImpl (U m) fun n hn =>
            hxy n (mono (show m + 1 ≤ k by omega) (Finset.mem_union_right _ hn))
  choose g hg using fun i =>
    locIdentity_18 hE (hu i) hi ((ind i).mono (fun _ _ e => e) fun _ _ e => congrArg Prod.fst e)
  exact ⟨arithmeticRoth, g, rfl, fun i => (hg i).2, fun i => (hg i).1, ind⟩

private theorem shiftGt [Fintype Γ] [Fintype Δ] [AddCommGroup Γ] {E : MixedSampleSpace → Γ} {X : MixedSampleSpace → Δ}
    (f : Δ → Γ) (h : IsUniformLocal (pairVariables E X)) : IsUniformLocal fun ω => E ω + f (X ω) :=
  ExportDependsOnTheory.submoduleSubmoduleHA (E' := X) (ExportDependsOnTheory.submoduleIndep h
    { toFun := fun p => (p.1 + f p.2, p.2), invFun := fun p => (p.1 - f p.2, p.2),
      left_inv := fun p => by simp, right_inv := fun p => by simp })

variable {K : Type} [Field K] {W : GaussianGeometry K} [Fintype Γ] [AddCommGroup Γ] {δ : ℝ}

theorem sumInProof_3 {x y : (MixedSampleSpace → Γ) → W.M.F} (hx : Eqv x) (hy : Eqv y) {E E' : MixedSampleSpace → Γ}
    (h : IsUniformLocal (pairVariables E E'))
    (hd : dist (x (fun ω => E ω + E' ω) ⊞₂ y E') (x E ⊞₂ y E') ≤ δ) : DistSubmoduleCondition δ x y := by
  intro F F' hF
  obtain ⟨g, e1, e2⟩ := ExportDependsOnTheory.residualByPowEqDecayLog h.1 hF.1 fun c => by rw [h.2, hF.2]
  have mvPolynomialSubring : moveVar g (fun ω => E ω + E' ω) = fun ω => F ω + F' ω := by rw [← e1, ← e2]; rfl
  rw [← mvPolynomialSubring, ← e1, ← e2, ← hx g (fun ω => E ω + E' ω) (shiftGt id h),
    ← hx g _ (ExportDependsOnTheory.submoduleSubmoduleHA h), ← hy g _ (ExportDependsOnTheory.submoduleHASubmodule h), ← isometrySmulLipschitzWithEq,
    ← isometrySmulLipschitzWithEq, _root_.dist_smul]
  exact hd

theorem hiHX [Fintype Δ] {x : (MixedSampleSpace → Γ) → W.M.F} {y : (MixedSampleSpace → Δ) → W.M.F} (hx : Eqv x)
    (hy : Eqv y) {f : Δ → Γ} {E : MixedSampleSpace → Γ} {X : MixedSampleSpace → Δ} (h : IsUniformLocal (pairVariables E X))
    (hd : dist (x (fun ω => E ω + f (X ω)) ⊞₂ y X) (x E ⊞₂ y X) ≤ δ) (X' : MixedSampleSpace → Δ)
    (hX' : IsUniformLocal X') : IndepDistCondition δ x X' f (y X') := by
  intro F hF hi
  have hp : IsUniformLocal (pairVariables F X') := ⟨hF.1.evalEqZero hi.2.1, fun c => by
    simp only [Prod.ext_iff]
    rw [hi.2.2, hF.2, hX'.2, Fintype.card_prod, Nat.cast_mul, one_div_mul_one_div]⟩
  obtain ⟨g, e1, e2⟩ := ExportDependsOnTheory.residualByPowEqDecayLog h.1 hp.1 fun c => by rw [h.2, hp.2]
  have mvPolynomialSubring : moveVar g (fun ω => E ω + f (X ω)) = fun ω => F ω + f (X' ω) := by rw [← e1, ← e2]; rfl
  rw [← mvPolynomialSubring, ← e1, ← e2, ← hx g _ (shiftGt f h), ← hx g _ (ExportDependsOnTheory.submoduleSubmoduleHA h),
    ← hy g _ (ExportDependsOnTheory.submoduleHASubmodule h), ← isometrySmulLipschitzWithEq, ← isometrySmulLipschitzWithEq, _root_.dist_smul]
  exact hd

theorem distBound_70 {g : mixedRenamingGroup} {Z : MixedSampleSpace → Δ} (h : IsDeterminedBy Z (moveVar g Z)) (h' : IsDeterminedBy (moveVar g Z) Z)
    (v : W.M.F) : dist (g • projFixedByStabilizer Z v) (projFixedByStabilizer Z v) ≤ dist (g • v) v := by
  rw [locIdentity_3, projMonoEq h' h]
  simpa [projFixedByStabilizer] using (IsCompleteCAT0.lipschitzWithProj ((submoduleMatrixIsClosed Z).1.projIdentitySmul (submoduleMatrixIsClosed Z).2)).dist_le_mul (g • v) v

theorem submoduleMatrix_11 (Z : MixedSampleSpace → Δ) (v : W.M.F) : IsFixedByStabilizer Z (projFixedByStabilizer Z v) :=
  IsCompleteCAT0.projMembership ((submoduleMatrixIsClosed Z).1.projIdentitySmul (submoduleMatrixIsClosed Z).2) v

theorem vIdentity_5 {Z : MixedSampleSpace → Δ} {v : W.M.F} (h : IsFixedByStabilizer Z v) : projFixedByStabilizer Z v = v :=
  IsCompleteCAT0.projEqX ((submoduleMatrixIsClosed Z).1.projIdentitySmul (submoduleMatrixIsClosed Z).2) h

theorem submoduleMatrixGt {Z : MixedSampleSpace → Δ} {x y : W.M.F} (hx : IsFixedByStabilizer Z x) (hy : IsFixedByStabilizer Z y) : IsFixedByStabilizer Z (x ⊞₂ y) :=
  fun g hg => by rw [isometrySmulLipschitzWithEq, hx g hg, hy g hg]

theorem submoduleMatrix_7 {Z : MixedSampleSpace → Δ} {x : W.M.F} (hx : IsFixedByStabilizer Z x) (c : ℝ≥0) : IsFixedByStabilizer Z (c • x) :=
  fun g hg => by rw [smul_comm, hx g hg]

end ArithmeticProofFramework.ResidueGeometry.InjInjectivePadicValNatData
