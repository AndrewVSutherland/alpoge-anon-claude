module

public import P.FrobeniusLocalAnalysis.LowDigitEstimates.PrimeAlgebraicNumbers

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData.IsGaloisNeZeroTheory_5
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace FinRangeSuccLastFoldlMapTheory

theorem sumIdentity_813 {α : Type*} [DecidableEq α] {s : Finset α} {a : α} (ha : a ∈ s) (u w : α → ℕ)
    (h : ∀ x ∈ s, x ≠ a → u x = w x) : ∑ x ∈ s, u x + w a = ∑ x ∈ s, w x + u a := by
  rw [← Finset.add_sum_erase s u ha, ← Finset.add_sum_erase s w ha,
    Finset.sum_congr rfl fun x hx => h x (Finset.mem_of_mem_erase hx) (Finset.ne_of_mem_erase hx)]
  ring

open Classical in
theorem disjointUnionIdentity_2 (E : LocalResolutionData L) (g : MvPolynomialSubringCondition L) (τ : L ≃ₐ[ℚ] L) (j : ℕ) (hj : j < E.intermediateFieldAlgebraicClosure) (v : ℕ) :
    E.disjointUnionImpl (Function.update g τ (Function.update (g τ) j v)) + g τ j = E.disjointUnionImpl g + v := by
  have hout := sumIdentity_813 (Finset.mem_univ τ)
    (fun τ' => ∑ j' ∈ Finset.range E.intermediateFieldAlgebraicClosure, Function.update g τ (Function.update (g τ) j v) τ' j')
    (fun τ' => ∑ j' ∈ Finset.range E.intermediateFieldAlgebraicClosure, g τ' j') (fun x _ hx => by simp only [Function.update_of_ne hx])
  have hinImpl := sumIdentity_813 (Finset.mem_range.mpr hj) (fun j' => Function.update (g τ) j v j')
    (fun j' => g τ j') (fun x _ hx => by simp only [Function.update_of_ne hx])
  simp only [Function.update_self] at hout hinImpl
  unfold ArtinLSeries.LocalResolutionData.disjointUnionImpl
  omega

open Classical in
theorem disjointUnionInProof_3 (E : LocalResolutionData L) (m : ℕ) : ∀ (n : ℕ) (f : MvPolynomialSubringCondition L), (∀ τ j, f τ j ≤ m) →
    E.disjointUnionImpl f = n → ∃ F : ℕ → MvPolynomialSubringCondition L, E.SubmoduleLenCondition m n F ∧ ∀ τ, ∀ j < E.intermediateFieldAlgebraicClosure, F n τ j = f τ j := by
  intro n
  induction n with
  | zero =>
    intro f _ coeffInProof_52
    refine ⟨fun _ => 0, ⟨rfl, fun i hi => absurd hi (Nat.not_lt_zero _), fun _ _ _ _ => Nat.zero_le _⟩, ?_⟩
    intro τ j hj
    unfold ArtinLSeries.LocalResolutionData.disjointUnionImpl at coeffInProof_52
    have h1 := (Finset.sum_eq_zero_iff.mp coeffInProof_52) τ (Finset.mem_univ _)
    have h2 := (Finset.sum_eq_zero_iff.mp h1) j (Finset.mem_range.mpr hj)
    rw [h2]
    rfl
  | succ n ih =>
    intro f hf coeffInProof_52
    obtain ⟨τ, j, hj, hpos⟩ : ∃ τ j, j < E.intermediateFieldAlgebraicClosure ∧ 0 < f τ j := by
      by_contra hNeInProof
      push_neg at hNeInProof
      have h0 : E.disjointUnionImpl f = 0 := by
        unfold ArtinLSeries.LocalResolutionData.disjointUnionImpl
        exact Finset.sum_eq_zero fun τ _ => Finset.sum_eq_zero fun j hj =>
          Nat.le_zero.mp (hNeInProof τ j (Finset.mem_range.mp hj))
      omega
    have hkeyImpl := disjointUnionIdentity_2 E f τ j hj (f τ j - 1)
    obtain ⟨f', hf'⟩ : ∃ f' : MvPolynomialSubringCondition L, f' = Function.update f τ (Function.update (f τ) j (f τ j - 1)) := ⟨_, rfl⟩
    rw [← hf'] at hkeyImpl
    have hCardIdentity_17 : E.disjointUnionImpl f' = n := by omega
    have hvalImpl : ∀ τ' j', f' τ' j' = if τ' = τ ∧ j' = j then f τ j - 1 else f τ' j' := by
      intro τ' j'
      rw [hf']
      by_cases h1 : τ' = τ
      · subst h1
        by_cases h2 : j' = j
        · subst h2; simp
        · simp [h2]
      · simp [h1]
    have hByIdentity_367 : ∀ τ' j', f' τ' j' ≤ m := by
      intro τ' j'
      rw [hvalImpl]
      split_ifs with h
      · have := hf τ j; omega
      · exact hf τ' j'
    obtain ⟨F', hC, hA⟩ := ih f' hByIdentity_367 hCardIdentity_17
    have hnext : ∀ τ' j', Function.update (F' n) τ (Function.update (F' n τ) j (F' n τ j + 1)) τ' j' =
        if τ' = τ ∧ j' = j then F' n τ j + 1 else F' n τ' j' := by
      intro τ' j'
      by_cases h1 : τ' = τ
      · subst h1
        by_cases h2 : j' = j
        · subst h2; simp
        · simp [h2]
      · simp [h1]
    refine ⟨fun i => if i ≤ n then F' i else
      Function.update (F' n) τ (Function.update (F' n τ) j (F' n τ j + 1)), ⟨?_, ?_, ?_⟩, ?_⟩
    · simp only [Nat.zero_le, if_true]
      exact hC.1
    · intro i hi
      by_cases hinImpl : i < n
      · obtain ⟨τ', j', hj', heq⟩ := hC.2.1 i hinImpl
        refine ⟨τ', j', hj', ?_⟩
        simp only [show i + 1 ≤ n from hinImpl, show i ≤ n from hinImpl.le, if_true]
        exact heq
      · obtain rfl : i = n := by omega
        refine ⟨τ, j, hj, ?_⟩
        simp only [if_neg (Nat.not_succ_le_self i), if_pos (le_refl i)]
    · intro i hi τ' j'
      by_cases hinImpl : i ≤ n
      · simp only [hinImpl, if_true]
        exact hC.2.2 i hinImpl τ' j'
      · simp only [hinImpl, if_false]
        rw [hnext]
        split_ifs with h
        · obtain ⟨rfl, rfl⟩ := h
          have h3 := hA τ' j' hj
          rw [hvalImpl, if_pos ⟨rfl, rfl⟩] at h3
          have := hf τ' j'
          omega
        · exact hC.2.2 n le_rfl τ' j'
    · intro τ' j' hj'
      simp only [if_neg (Nat.not_succ_le_self n)]
      rw [hnext]
      have h3 := hA τ' j' hj'
      rw [hvalImpl] at h3
      split_ifs at h3 ⊢ with h
      · obtain ⟨rfl, rfl⟩ := h
        omega
      · exact h3

end FinRangeSuccLastFoldlMapTheory

theorem evalEqTotalDegree (E : LocalResolutionData L) (m : ℕ) (f : MvPolynomialSubringCondition L) (hf : ∀ τ j, f τ j ≤ m) :
    ∃ F : ℕ → MvPolynomialSubringCondition L, E.SubmoduleLenCondition m (E.disjointUnionImpl f) F ∧ ∀ τ, ∀ j < E.intermediateFieldAlgebraicClosure, F (E.disjointUnionImpl f) τ j = f τ j :=
  FinRangeSuccLastFoldlMapTheory.disjointUnionInProof_3 E m _ f hf rfl

theorem clsIdentity (E : LocalResolutionData L) {f g : MvPolynomialSubringCondition L} (h : ∀ τ, ∀ j < E.intermediateFieldAlgebraicClosure, f τ j = g τ j) : E.idealInclusion f = E.idealInclusion g := by
  funext τ k μ
  unfold ArtinLSeries.LocalResolutionData.idealInclusion
  exact Finset.sum_congr rfl fun j hj => by rw [h τ j (Finset.mem_range.mp hj)]

theorem logCondition_17 (E : LocalResolutionData L) {f g f' g' : MvPolynomialSubringCondition L} (h : ∀ τ, ∀ j < E.intermediateFieldAlgebraicClosure, f τ j = g τ j)
    (h' : ∀ τ, ∀ j < E.intermediateFieldAlgebraicClosure, f' τ j = g' τ j) (hT : E.LogCondition_4 f f') : E.LogCondition_4 g g' := by
  intro x y hx hy h1 h2
  exact hT x y hx hy (by rwa [h x.1 x.2 hx]) (by rwa [h' y.1 y.2 hy])

end ArtinLSeries.LocalResolutionData.IsGaloisNeZeroTheory_5

end
