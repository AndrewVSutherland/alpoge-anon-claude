import P.CurvesOverFunctionFields.LieDerivativeTraces.ArithmeticCondition

noncomputable section

namespace Arithmetic.FunctionFieldCurves.LieDerivativeTraces

open Module
open scoped Classical

namespace FilterAddLhomExtTheory

variable {k A B : Type} [Field k] [AddCommGroup A] [Module k A] (Y : EvenAevalIdentityValuationData k A B)

theorem biSupMonoComapLe {β : B} {i i' : ℤ} {f : A} (h : Y.G β i f) (hi : i' ≤ i) : Y.G β i' f :=
  fun l hl => h l (lt_of_lt_of_le hl hi)

theorem hlInProof_2 {β : B} {i : ℤ} {f g : A} (hf : Y.G β i f) (hg : Y.G β i g) : Y.G β i (f - g) :=
  fun l hl => by simp [hf l hl, hg l hl]

theorem iEqJ_15 {i j : ℕ} (h : valuationSubringInProof_2 i = valuationSubringInProof_2 j) : i = j := by
  unfold valuationSubringInProof_2 at h; omega

theorem existsFinToFinset (β : B) (f : A) : ∃ i, Y.G β i f := by
  let S := (Y.fin f).toFinset
  let M := S.sup (fun x => x.2)
  refine ⟨-(M : ℤ) - 1, fun l hl => ?_⟩
  by_contra hNeInProof
  have hmem : (β, (-l - 1).toNat) ∈ S := by
    rw [Set.Finite.mem_toFinset]
    simp only [Function.mem_support]
    have : valuationSubringInProof_2 (-l - 1).toNat = l := by unfold valuationSubringInProof_2; omega
    rw [this]; exact hNeInProof
  have := Finset.le_sup (f := fun x : B × ℕ => x.2) hmem
  simp only at this
  omega

theorem powerSeriesExpand {β : B} {lo hi : ℤ} {f : A} (h : Y.G β lo f) :
    Y.G β hi (f - ∑ l ∈ Finset.Ico lo hi, Y.c β l f • Y.t β l) := by
  intro l' hl'
  simp only [map_sub, map_sum, map_smul, Y.dual, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  by_cases hm : l' ∈ Finset.Ico lo hi
  · simp [hm]
  · have : l' < lo := by
      by_contra h2; exact hm (Finset.mem_Ico.2 ⟨by omega, hl'⟩)
    simp [hm, h l' this]

theorem sumMemSupport (β : B) (f : A) :
    Y.G β 0 (f - ∑ x ∈ (Y.mNePolynomial f).support.filter (fun x => x.1 = β), Y.mNePolynomial f x • Y.t x.1 (valuationSubringInProof_2 x.2)) := by
  intro l hl
  have hl' : valuationSubringInProof_2 (-l - 1).toNat = l := by unfold valuationSubringInProof_2; omega
  rw [← hl']
  set j := (-l - 1).toNat
  rw [map_sub, map_sum, sub_eq_zero]
  simp only [map_smul, smul_eq_mul]
  rw [Finset.sum_eq_single (β, j)]
  · simp [Y.dual, EvenAevalIdentityValuationData.valuationSubringIdentity]
  · intro x hx hNeInProof
    have h1 : x.1 = β := (Finset.mem_filter.1 hx).2
    have h2 : x.2 ≠ j := fun h => hNeInProof (Prod.ext h1 h)
    have : Y.c β (valuationSubringInProof_2 j) (Y.t x.1 (valuationSubringInProof_2 x.2)) = 0 := by
      rw [h1, Y.dual]
      simp only [ite_eq_right_iff, one_ne_zero, imp_false]
      exact fun h => h2 (iEqJ_15 h).symm
    rw [this, mul_zero]
  · intro hn
    have : Y.mNePolynomial f (β, j) = 0 := by
      by_contra h0
      exact hn (Finset.mem_filter.2 ⟨Finsupp.mem_support_iff.2 h0, rfl⟩)
    rw [this, zero_mul]

end FilterAddLhomExtTheory

open FilterAddLhomExtTheory in
theorem finsuppLhomExt : EndConditionCondition_6 := by
  intro k A B _ _ _ Y
  refine ⟨existsFinToFinset Y, ?_, ?_⟩
  · intro T T'
    apply Finsupp.lhom_ext
    intro x a
    simp [EvenAevalIdentityValuationData.detEqFromCols, Finsupp.filter_add]
  intro T D N b
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro D' N' hD hN
    refine ⟨fun β i f hf => biSupMonoComapLe Y (b.1 β i f hf) (by omega), fun β hβ f hf => b.2 β ?_ f hf⟩
    exact fun h => hβ (hD h)
  · intro T' b'
    refine ⟨fun β i f hf => ?_, fun β hβ f hf => ?_⟩
    · have h1 := b.1 β _ _ (b'.1 β i f hf)
      have h2 := b'.1 β _ _ (b.1 β i f hf)
      have := hlInProof_2 Y h1 h2
      refine biSupMonoComapLe Y this (le_of_eq (by push_cast; ring))
    · exact hlInProof_2 Y (b.2 β hβ _ (b'.2 β hβ f hf)) (b'.2 β hβ _ (b.2 β hβ f hf))
  · intro β j lo hi f hf hj
    have hg := b.1 β hi _ (powerSeriesExpand Y (hi := hi) hf)
    have h0 := hg j (by omega)
    rw [map_sub, map_sub, sub_eq_zero] at h0
    rw [h0, map_sum, map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_smul, map_smul, smul_eq_mul, EvenAevalIdentityValuationData.m, mul_comm]
  · intro f β i hi
    have h0 := hi _ (sumMemSupport Y β f)
    rw [map_sub, map_sub, sub_eq_zero] at h0
    rw [EvenAevalIdentityValuationData.valuationSubringIdentity]
    simp only
    rw [h0, map_sum, map_sum, EvenAevalIdentityValuationData.detEqFromCols, Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.finsetSum_apply,
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [map_smul, smul_eq_mul, Finsupp.smul_apply, Finsupp.filter_apply, EvenAevalIdentityValuationData.valuationSubringIdentity]
    by_cases hx : x.1 = β
    · subst hx; simp
    · simp [hx, Ne.symm hx]

end Arithmetic.FunctionFieldCurves.LieDerivativeTraces
