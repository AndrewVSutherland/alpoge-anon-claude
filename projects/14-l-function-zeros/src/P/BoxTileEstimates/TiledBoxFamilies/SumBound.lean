module
public import P.BoxTileEstimates.TiledBoxFamilies.BoxZMod

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.BoxTileEstimates.BoxMeasureTheoryTheory.BoxValLtTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.BoxShearEstimates ArtinLSeries.BoxTileEstimates

open ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory in
private theorem submoduleEqZero_19 {Γ : Type} (c₀ : Γ) : H (fun _ : MixedSampleSpace => c₀) = 0 := by
  unfold H
  apply finsum_eq_zero_of_forall_eq_zero
  intro c
  by_cases hc : c₀ = c
  · rw [oneIdentity_10 (fun _ => hc)]
    simp
  · rw [valueEqZero_26 (fun _ => hc)]
    simp

open ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory in
theorem sumBound_82 {ι Γ : Type} [Fintype ι] [DecidableEq ι] [Fintype Γ] (Λ : ι → MixedSampleSpace → Γ) (h : ∀ i, Loc (Λ i)) :
    H (fun o i => Λ i o) ≤ ∑ i, H (Λ i) := by
  classical
  have hF : Loc (fun o i => Λ i o) := Loc.productSubmodules h
  let M : Finset ι → MixedSampleSpace → ι → Option Γ := fun s o i => if i ∈ s then some (Λ i o) else none
  have hM : ∀ s, Loc (M s) := fun s =>
    Loc.comp hF (fun x i => if i ∈ s then some (x i) else none)
  have key : ∀ s : Finset ι, H (M s) ≤ ∑ i ∈ s, H (Λ i) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have : M ∅ = fun _ => fun _ => none := by
        funext o i; simp [M]
      rw [this, submoduleEqZero_19]
      simp
    | insert i s hi ih =>
      rw [Finset.sum_insert hi]
      have hfunImpl : IsDeterminedBy (M (insert i s)) (pairVariables (M s) (Λ i)) := by
        intro ω ω' hInProof
        simp only [pairVariables, Prod.mk.injEq] at hInProof
        obtain ⟨h1, h2⟩ := hInProof
        funext j
        by_cases hj : j = i
        · subst hj; simp [M, h2]
        · have := congrFun h1 j
          simp [M, hj] at this ⊢
          split_ifs with hjs
          · simp [hjs] at this; rw [this]
          · rfl
      calc H (M (insert i s)) ≤ H (pairVariables (M s) (Λ i)) := logIdentityCardBoundLe (Loc.evalEqZero (hM s) (h i)) hfunImpl
        _ ≤ H (M s) + H (Λ i) := addBound_24 (hM s) (h i)
        _ ≤ H (Λ i) + ∑ x ∈ s, H (Λ x) := by linarith
  have hfunImpl : IsDeterminedBy (fun o i => Λ i o) (M Finset.univ) := by
    intro ω ω' hInProof
    funext i
    have := congrFun hInProof i
    simpa [M] using this
  calc H (fun o i => Λ i o) ≤ H (M Finset.univ) := logIdentityCardBoundLe (hM _) hfunImpl
    _ ≤ ∑ i, H (Λ i) := key _

end ArtinLSeries.BoxTileEstimates.BoxMeasureTheoryTheory.BoxValLtTheory
