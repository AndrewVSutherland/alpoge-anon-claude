import Mathlib
import P.ClassFieldTheory.HerbrandQuotients.SubmoduleFieldCondition
import P.ClassFieldTheory.HerbrandQuotients.RangeLeKer

namespace DeductionImpl

namespace ArtinReciprocity

namespace NormIndex

namespace LocalImpl

open scoped TensorProduct

open NumberField NumberField.InfinitePlace

open DeductionImpl.ArtinReciprocity.AddMonoidEndTheory

private theorem powMemR_2 {X : Type*} [AddCommGroup X] (σ : AddMonoid.End X)
    (submoduleExpIdentity_4 : ℕ → AddSubgroup X) (hMem_33 : ∀ r x, x ∈ submoduleExpIdentity_4 r → σ x ∈ submoduleExpIdentity_4 r) (r i : ℕ) (y : X)
    (hy : y ∈ submoduleExpIdentity_4 r) : (σ ^ i) y ∈ submoduleExpIdentity_4 r := by
  induction i generalizing y with
  | zero => rw [pow_zero]; exact hy
  | succ i ih => rw [pow_succ]; exact ih (σ y) (hMem_33 r y hy)

private theorem rangeUnfoldMem {X : Type*} [AddCommGroup X] (σ : AddMonoid.End X) (n : ℕ)
    (submoduleExpIdentity_4 : ℕ → AddSubgroup X) (hMem_33 : ∀ r x, x ∈ submoduleExpIdentity_4 r → σ x ∈ submoduleExpIdentity_4 r) (r : ℕ) (y : X)
    (hy : y ∈ submoduleExpIdentity_4 r) : addMonoidEndInProof σ n y ∈ submoduleExpIdentity_4 r := by
  have e : addMonoidEndInProof σ n y = ∑ i ∈ Finset.range n, (σ ^ i) y := by
    unfold addMonoidEndInProof; exact AddMonoidHom.finsetSum_apply _ _ _
  rw [e]
  exact AddSubgroup.sum_mem _ (fun i _ => powMemR_2 σ submoduleExpIdentity_4 hMem_33 r i y hy)

private theorem xIdentity_131 {X : Type*} [AddCommGroup X] (submoduleExpIdentity_4 : ℕ → AddSubgroup X)
    (T : AddMonoid.End X) (K : AddSubgroup X) (supportInProof_11 : ∀ r y, y ∈ submoduleExpIdentity_4 r → T y ∈ submoduleExpIdentity_4 r) (hTK : ∀ y, T y ∈ K)
    (hsep : ∀ x, (∀ r, x ∈ submoduleExpIdentity_4 r) → x = 0)
    (hcomp : ∀ y : ℕ → X, (∀ r, y r ∈ submoduleExpIdentity_4 r) →
      ∃ s, ∀ r, s - ∑ i ∈ Finset.range r, y i ∈ submoduleExpIdentity_4 r)
    (step : ∀ r x, x ∈ submoduleExpIdentity_4 r → x ∈ K → ∃ y ∈ submoduleExpIdentity_4 r, x - T y ∈ submoduleExpIdentity_4 (r + 1))
    (htop : submoduleExpIdentity_4 0 = ⊤) (x : X) (hx : x ∈ K) : ∃ s, T s = x := by
  classical
  let f : ℕ → X → X := fun r z =>
    if h : z ∈ submoduleExpIdentity_4 r ∧ z ∈ K then Classical.choose (step r z h.1 h.2) else 0
  let xs : ℕ → X := fun r => Nat.rec (motive := fun _ => X) x (fun r z => z - T (f r z)) r
  let spanUniv_3 : ℕ → X := fun r => f r (xs r)
  have hAevalNeMapMul : xs 0 = x := rfl
  have hAddEqSpanUniv : ∀ r, xs (r + 1) = xs r - T (spanUniv_3 r) := fun r => rfl
  have hf : ∀ r (h : xs r ∈ submoduleExpIdentity_4 r ∧ xs r ∈ K),
      spanUniv_3 r = Classical.choose (step r (xs r) h.1 h.2) := fun r h => dif_pos h
  have hmem : ∀ r, xs r ∈ submoduleExpIdentity_4 r ∧ xs r ∈ K := by
    intro r
    induction r with
    | zero => exact ⟨by rw [htop]; exact AddSubgroup.mem_top _, hx⟩
    | succ r ih =>
      have hspec := Classical.choose_spec (step r (xs r) ih.1 ih.2)
      rw [hAddEqSpanUniv, hf r ih]
      exact ⟨hspec.2, K.sub_mem ih.2 (hTK _)⟩
  have hy : ∀ r, spanUniv_3 r ∈ submoduleExpIdentity_4 r := by
    intro r
    rw [hf r (hmem r)]
    exact (Classical.choose_spec (step r (xs r) (hmem r).1 (hmem r).2)).1
  have hsum : ∀ r, xs r = x - T (∑ i ∈ Finset.range r, spanUniv_3 i) := by
    intro r
    induction r with
    | zero => rw [hAevalNeMapMul, Finset.sum_range_zero, map_zero, sub_zero]
    | succ r ih => rw [hAddEqSpanUniv, ih, Finset.sum_range_succ, map_add]; abel
  obtain ⟨s, hs⟩ := hcomp spanUniv_3 hy
  refine ⟨s, ?_⟩
  have h0 : x - T s = 0 := by
    apply hsep
    intro r
    have e : x - T s = xs r - T (s - ∑ i ∈ Finset.range r, spanUniv_3 i) := by
      rw [hsum r, map_sub]; abel
    rw [e]
    exact (submoduleExpIdentity_4 r).sub_mem (hmem r).1 (supportInProof_11 r _ (hs r))
  exact (sub_eq_zero.mp h0).symm

theorem cardIdentity_77 {X : Type*} [AddCommGroup X] (σ : AddMonoid.End X)
    (n : ℕ) (hσ : σ ^ n = 1) (submoduleExpIdentity_4 : ℕ → AddSubgroup X) (hanti : ∀ r, submoduleExpIdentity_4 (r + 1) ≤ submoduleExpIdentity_4 r)
    (htop : submoduleExpIdentity_4 0 = ⊤) (hMem_33 : ∀ r x, x ∈ submoduleExpIdentity_4 r → σ x ∈ submoduleExpIdentity_4 r)
    (hsep : ∀ x, (∀ r, x ∈ submoduleExpIdentity_4 r) → x = 0)
    (hcomp : ∀ y : ℕ → X, (∀ r, y r ∈ submoduleExpIdentity_4 r) →
      ∃ s, ∀ r, s - ∑ i ∈ Finset.range r, y i ∈ submoduleExpIdentity_4 r)
    (g0Impl : ∀ r x, x ∈ submoduleExpIdentity_4 r → σ x - x ∈ submoduleExpIdentity_4 (r + 1) → ∃ y ∈ submoduleExpIdentity_4 r, x - addMonoidEndInProof σ n y ∈ submoduleExpIdentity_4 (r + 1))
    (g1 : ∀ r x, x ∈ submoduleExpIdentity_4 r → addMonoidEndInProof σ n x ∈ submoduleExpIdentity_4 (r + 1) →
      ∃ y ∈ submoduleExpIdentity_4 r, x - (y - σ y) ∈ submoduleExpIdentity_4 (r + 1)) :
    Nat.card (submoduleField σ n) = 1 ∧ Nat.card (KerRangeCarrier σ n) = 1 := by
  have hEvalEqNorm : ∀ r y, y ∈ submoduleExpIdentity_4 r → addMonoidEndInProof σ n y ∈ submoduleExpIdentity_4 r := rangeUnfoldMem σ n submoduleExpIdentity_4 hMem_33
  constructor
  · have key : ∀ z : (1 - σ).ker, (z : X) ∈ (addMonoidEndInProof σ n).range := by
      intro z
      obtain ⟨s, hs⟩ := xIdentity_131 submoduleExpIdentity_4 (addMonoidEndInProof σ n) (1 - σ).ker hEvalEqNorm
        (fun y => rangeLeKer σ n hσ (AddMonoidHom.mem_range.mpr ⟨y, rfl⟩)) hsep hcomp
        (fun r w hw hwK => g0Impl r w hw (by
          have h1 : w - σ w = 0 := AddMonoidHom.mem_ker.mp hwK
          have h2 : σ w - w = 0 := by rw [← neg_sub, h1, neg_zero]
          rw [h2]; exact zero_mem _)) htop z z.2
      exact AddMonoidHom.mem_range.mpr ⟨s, hs⟩
    have hz : ∀ q : submoduleField σ n, q = 0 := by
      intro q
      refine QuotientAddGroup.induction_on (C := fun q => q = (0 : submoduleField σ n)) q ?_
      intro z
      exact (QuotientAddGroup.eq_zero_iff z).mpr (AddSubgroup.mem_addSubgroupOf.mpr (key z))
    have : Subsingleton (submoduleField σ n) := ⟨fun a b => (hz a).trans (hz b).symm⟩
    exact Nat.card_of_subsingleton (0 : submoduleField σ n)
  · have hDf : ∀ r y, y ∈ submoduleExpIdentity_4 r → (1 - σ) y ∈ submoduleExpIdentity_4 r := by
      intro r y hy
      show y - σ y ∈ submoduleExpIdentity_4 r
      exact (submoduleExpIdentity_4 r).sub_mem hy (hMem_33 r y hy)
    have key : ∀ z : (addMonoidEndInProof σ n).ker, (z : X) ∈ (1 - σ).range := by
      intro z
      obtain ⟨s, hs⟩ := xIdentity_131 submoduleExpIdentity_4 (1 - σ) (addMonoidEndInProof σ n).ker hDf
        (fun y => rangeLeKer_2 σ n hσ (AddMonoidHom.mem_range.mpr ⟨y, rfl⟩)) hsep hcomp
        (fun r w hw hwK => g1 r w hw (by
          have h1 : addMonoidEndInProof σ n w = 0 := AddMonoidHom.mem_ker.mp hwK
          rw [h1]; exact zero_mem _))
        htop z z.2
      exact AddMonoidHom.mem_range.mpr ⟨s, hs⟩
    have hz : ∀ q : KerRangeCarrier σ n, q = 0 := by
      intro q
      refine QuotientAddGroup.induction_on (C := fun q => q = (0 : KerRangeCarrier σ n)) q ?_
      intro z
      exact (QuotientAddGroup.eq_zero_iff z).mpr (AddSubgroup.mem_addSubgroupOf.mpr (key z))
    have : Subsingleton (KerRangeCarrier σ n) := ⟨fun a b => (hz a).trans (hz b).symm⟩
    exact Nat.card_of_subsingleton (0 : KerRangeCarrier σ n)

end LocalImpl

end NormIndex

end ArtinReciprocity

end DeductionImpl
