module
public import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.ICondition
@[expose] public section
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.ILeSqrtOfSqLeTheory
open ExportDependsOnTheory
variable {Γ Δ Θ : Type}
theorem disjointGt (I₁ A : Finset MixedAlphabetIndex) : ∃ (σ : ℕ → mixedRenamingGroup) (J : ℕ → Finset MixedAlphabetIndex),
    (∀ i, EquivPermCondition (σ i) I₁ (J i)) ∧ (∀ i, Disjoint (J i) (I₁ ∪ A)) ∧
      Pairwise fun i i' => Disjoint (J i) (J i') := by
  choose g J hJImpl using existsDisjoint I₁
  let R : ℕ → Finset MixedAlphabetIndex := fun n => n.rec A fun _ S => S ∪ J S
  have mono : Monotone R := monotone_nat_of_le_succ fun _ => Finset.subset_union_left
  exact ⟨_, _, fun n => (hJImpl (R n)).2, fun n => (hJImpl _).1.mono_right (Finset.union_subset_union le_rfl
    (mono n.zero_le)), (pairwise_disjoint_on _).2 fun i j hij => ((hJImpl _).1.mono_right
    Finset.subset_union_right).symm.mono_left (Finset.subset_union_right.trans (mono hij))⟩
theorem locMono {V : MixedSampleSpace → Θ} {Z : MixedSampleSpace → Γ} {W : MixedSampleSpace → Δ} (h : Indep W V) (hZImpl : IsDeterminedBy Z V) :
    ConditionallyIndependent V (pairVariables Z W) Z := by
  have hA := mulIdentity_56 (Indep.mono h.symm (fun ω ω' e => Prod.ext e (hZImpl ω ω' e))
    (submoduleInjectiveSubmodule W) : Indep (pairVariables V Z) W)
  refine ⟨h.2.1, Loc.evalEqZero (Loc.rootSharpMordellConjecture h.2.1 hZImpl) h.1, Loc.rootSharpMordellConjecture h.2.1 hZImpl, fun c ⟨z, w⟩ e => ?_⟩
  rcases eq_or_ne z e with rfl | hSubringMemDep
  · have e1 : (eventProbability fun ω => V ω = c ∧ pairVariables Z W ω = (z, w) ∧ Z ω = z) = _ := (propextSubmoduleEq fun ω => by
      simp only [pairVariables, Prod.mk.injEq]; tauto).trans (hA (fun p => p.1 = c ∧ p.2 = z) (· = w))
    have e2 : (eventProbability fun ω => pairVariables Z W ω = (z, w) ∧ Z ω = z) = _ := (propextSubmoduleEq fun ω => by
      simp only [pairVariables, Prod.mk.injEq]; tauto).trans
      (mulIdentity_56 (Indep.mono h.symm hZImpl (submoduleInjectiveSubmodule W)) (· = z) (· = w))
    rw [e1, e2]; ring
  · have h0 : ∀ {p : MixedSampleSpace → Prop}, (∀ ω, p ω → pairVariables Z W ω = (z, w) ∧ Z ω = e) → eventProbability p = 0 := fun hp =>
      valueEqZero_26 fun ω h => hSubringMemDep ((Prod.ext_iff.1 (hp ω h).1).1.symm.trans (hp ω h).2)
    rw [h0 fun _ h => h.2, h0 fun _ h => h, zero_mul, mul_zero]
theorem usedGt {Z : MixedSampleSpace → Γ} {Z' : MixedSampleSpace → Δ} (h : Indep Z Z') :
    ConditionallyIndependent Z Z' fun _ => () := by
  refine ⟨h.1, h.2.1, Loc.comp h.1 fun _ => (), fun c z e => ?_⟩
  simp only [and_true]; rw [oneIdentity_10 fun _ => trivial, mul_one]; exact h.2.2 c z
def elimInr_4 (Z : MixedSampleSpace → Γ) (W : ℕ → MixedSampleSpace → Δ) (i N : ℕ) : MixedSampleSpace → Γ × ({l // l < N ∧ l ≠ i} → Δ) :=
  pairVariables Z fun ω l => W l ω
theorem elimInr_34 {Z : MixedSampleSpace → Γ} {W : ℕ → MixedSampleSpace → Δ} {i N j : ℕ} (hj : j < N) (hi : j ≠ i) :
    IsDeterminedBy (pairVariables Z (W j)) (elimInr_4 Z W i N) := by
  exact fun ω ω' e => Prod.ext (Prod.ext_iff.1 e).1 (congrFun (Prod.ext_iff.1 e).2 ⟨j, hj, hi⟩)
theorem indepElimInr {Z : MixedSampleSpace → Γ} {W : ℕ → MixedSampleSpace → Δ}
    (h : ∀ i, Indep (W i) (pairVariables Z fun ω (l : Fin i) => W l ω)) (i N : ℕ) :
    Indep (W i) (elimInr_4 Z W i N) := by
  have base : ∀ {N}, N ≤ i + 1 → Indep (W i) (elimInr_4 Z W i N) := fun _ =>
    Indep.mono (h i) (submoduleInjectiveSubmodule _) fun _ _ e => Prod.ext (Prod.ext_iff.1 e).1 (funext fun l =>
      congrFun (Prod.ext_iff.1 e).2 ⟨l, by omega⟩)
  induction N with | zero => exact base (Nat.zero_le _) | succ N ih => ?_
  by_cases hN : N + 1 ≤ i + 1; · exact base hN
  have hf : Indep (W N) (pairVariables (W i) (elimInr_4 Z W i N)) := Indep.mono (h N) (submoduleInjectiveSubmodule _)
    fun _ _ e => Prod.ext (congrFun (Prod.ext_iff.1 e).2 ⟨i, by omega⟩)
      (Prod.ext (Prod.ext_iff.1 e).1
      (funext fun l => congrFun (Prod.ext_iff.1 e).2 ⟨l.1, by omega⟩))
  refine Indep.mono (Indep.elimInProof hf ih).2 (submoduleInjectiveSubmodule _) fun ω ω' e =>
    Prod.ext (Prod.ext_iff.1 (Prod.ext_iff.1 e).2).1 (funext fun l => ?_)
  by_cases hl : l.1 = N
  · exact show W l.1 ω = W l.1 ω' by rw [hl]; exact (Prod.ext_iff.1 e).1
  · exact congrFun (Prod.ext_iff.1 (Prod.ext_iff.1 e).2).2 ⟨l.1, by omega, l.2.2⟩
end ArithmeticProofFramework.ResidueGeometry.ILeSqrtOfSqLeTheory
