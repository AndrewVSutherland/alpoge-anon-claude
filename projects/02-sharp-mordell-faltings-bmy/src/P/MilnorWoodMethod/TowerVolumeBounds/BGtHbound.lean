import P.MilnorWoodMethod.TowerVolumeBounds.OrderOneCentersIsolated

open MeasureTheory Set Filter Topology

namespace Arithmetic.MilnorWood.Core

section
variable {X : Type} [TopologicalSpace X] {n : ℕ}

private lemma valueEqZero_1140 {U : SpaceMvPolynomialIsCoveringMapOnData X n} {f : X → ℂ} {x : X} {m : ℕ} (hx : x ∈ U.Ω)
    (hm : 0 < m) (h : U.IsLocalRingMaximalIdealCondition f x m) : f x = 0 := by
  obtain ⟨C, hC⟩ := h
  have hle := hC.self_of_nhdsWithin hx
  rw [sub_self, norm_zero, zero_pow hm.ne', mul_zero] at hle
  exact norm_le_zero_iff.mp hle

private lemma valueNeZero_491 (bGt : ModelCondition) {U : SpaceMvPolynomialIsCoveringMapOnData X n} (hU : U.IsConnectedCondition)
    {φ : X → ℝ} {σ : X → ℂ} (hσ : σ ∈ U.isBoundedAtImInftyGtModularForm φ) (algebraMapInProof_146 : σ ≠ 0) {S : Set X} (hS : S ⊆ U.Ω)
    (hvol : volume (U.p '' S) ≠ 0) : ∃ w ∈ S, σ w ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have hx : ∃ x ∈ U.Ω, σ x ≠ 0 := by
    by_contra h
    push Not at h
    apply algebraMapInProof_146
    funext x
    by_cases hx : x ∈ U.Ω
    · exact h x hx
    · exact hσ.2.1 x hx
  have mvPolynomialInProof_1019 := ((bGt.fderivIdentity_2 n X U hU.1).2.2.2.2.2.2.1 hU.2.isPreconnected σ hσ.1 hx).2
  exact hvol (measure_mono_null (image_mono (t := {x ∈ U.Ω | σ x = 0}) fun w hw => ⟨hS hw, hcon w hw⟩) mvPolynomialInProof_1019)

end

theorem bGtHbound : ModelConditionCondition_15 := by
  classical
  intro bGt _ hbound n c μ t X _ U Λ hU hΛ hμ ht hvol
  let Chain : ℕ → Prop := fun r => ∃ x : Fin r → X, ∀ i, x i ∈ U.Ω ∧ U.ExpSymSubmoduleValuationSubringData c (x i) (t * μ) ∧
    ∃ k : ℕ, 0 < k ∧ ∃ σ ∈ U.isBoundedAtImInftyGtModularForm ((k : ℝ) • Λ), σ (x i) ≠ 0 ∧ ∀ j < i, U.IsLocalRingMaximalIdealCondition σ (x j) (k * μ)
  set N := ⌈U.integralIdentity (Λ + (c / t : ℝ) • U.α)⌉₊
  have hle : ∀ r, Chain r → r ≤ N := by
    rintro r ⟨x, hx⟩
    have hb := hbound n c μ t r X U Λ x hU hΛ ht hx
    have hpowImpl : (1 : ℝ) ≤ (μ : ℝ) ^ (n + 1) := one_le_pow₀ (by exact_mod_cast hμ)
    have hr : (r : ℝ) ≤ N :=
      le_trans (le_mul_of_one_le_right (Nat.cast_nonneg r) hpowImpl) (hb.trans (Nat.le_ceil _))
    exact_mod_cast hr
  have h0 : Chain 0 := ⟨Fin.elim0, fun i => i.elim0⟩
  obtain ⟨r, maxInProof_116⟩ : ∃ r, r = Nat.findGreatest Chain N := ⟨_, rfl⟩
  have hr : Chain r := maxInProof_116 ▸ Nat.findGreatest_spec (Nat.zero_le N) h0
  obtain ⟨x, hx⟩ := hr
  refine ⟨r, x, ?_, fun i => (hx i).1, hbound n c μ t r X U Λ x hU hΛ ht hx, ?_⟩
  · intro i j hij
    by_contra hNeInProof
    have key : ∀ a b : Fin r, a < b → x a ≠ x b := by
      intro a b hab heq
      obtain ⟨-, -, k, hk, σ, -, hMapZeroDistinct, hvan⟩ := hx b
      have := valueEqZero_1140 (hx a).1 (Nat.mul_pos hk hμ) (hvan a hab)
      exact hMapZeroDistinct (heq ▸ this)
    rcases lt_or_gt_of_ne hNeInProof with h | h
    · exact key i j h hij
    · exact key j i h hij.symm
  · intro k hk σ hσ hallImpl
    by_contra algebraMapInProof_146
    obtain ⟨w, ⟨hConnectedComponentIn_6, hwJ⟩, hw⟩ :=
      valueNeZero_491 bGt hU hσ algebraMapInProof_146 (fun w hw => hw.1) hvol
    have hnext : Chain (r + 1) := by
      refine ⟨fun i => if h : (i : ℕ) < r then x ⟨i, h⟩ else w, fun i => ?_⟩
      by_cases hi : (i : ℕ) < r
      · obtain ⟨hm, hj, k', hk', σ', hσ', hNeInProof, hvan⟩ := hx ⟨i, hi⟩
        simp only [hi, ↓reduceDIte]
        refine ⟨hm, hj, k', hk', σ', hσ', hNeInProof, fun j hj => ?_⟩
        have hji : (j : ℕ) < i := hj
        have hJNeR : (j : ℕ) < r := hji.trans hi
        simp only [hJNeR, ↓reduceDIte]
        exact hvan ⟨j, hJNeR⟩ hji
      · simp only [hi, ↓reduceDIte]
        refine ⟨hConnectedComponentIn_6, hwJ, k, hk, σ, hσ, hw, fun j hj => ?_⟩
        have hJNeR : (j : ℕ) < r := lt_of_lt_of_le hj (Nat.lt_succ_iff.mp i.isLt)
        simp only [hJNeR, ↓reduceDIte]
        exact hallImpl ⟨j, hJNeR⟩
    exact Nat.findGreatest_is_greatest (maxInProof_116 ▸ Nat.lt_succ_self r) (hle _ hnext) hnext

end Arithmetic.MilnorWood.Core
