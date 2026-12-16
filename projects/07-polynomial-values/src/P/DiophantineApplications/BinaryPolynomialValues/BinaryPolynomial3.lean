module
public import P.DiophantineApplications.BinaryPolynomialValues.Quantitative

@[expose] public section

namespace Arithmetic.Deduction.BinaryValues

open MvPolynomial

namespace NotEvenOneImageSwapEqPreimageSwapTheory

noncomputable def binaryPolynomial_39 : BinaryPolynomial ≃ₐ[ℚ] BinaryPolynomial := renameEquiv ℚ (Equiv.swap (0 : Fin 2) 1)

theorem binaryPolynomialEqSwap : finsuppEqAdd binaryPolynomial_39 = Prod.swap := by
  funext z
  simp [finsuppEqAdd, binaryPolynomial_39, ev]
  rfl

theorem renameEqTotalDegree_4 (f : BinaryPolynomial) :
    (rename (Equiv.swap (0 : Fin 2) 1) f).totalDegree = f.totalDegree := by
  refine le_antisymm (totalDegree_rename_le _ _) ?_
  have h : rename (Equiv.swap (0 : Fin 2) 1) (rename (Equiv.swap (0 : Fin 2) 1) f) = f := by
    rw [rename_rename]
    convert rename_id_apply f using 3
    funext i
    simp
  calc f.totalDegree = _ := by rw [h]
    _ ≤ _ := totalDegree_rename_le _ _

theorem renameEqDegreeOf_2 (f : BinaryPolynomial) :
    (rename (Equiv.swap (0 : Fin 2) 1) f).degreeOf 0 = f.degreeOf 1 := by
  have h := degreeOf_rename_of_injective (p := f) (Equiv.swap (0 : Fin 2) 1).injective 1
  rwa [Equiv.swap_apply_right] at h

theorem belowInProof_28 {f : BinaryPolynomial} {S T : Set (ℚ × ℚ)} (h : S ⊆ T) : BelowInProof f T → BelowInProof f S := by
  rintro ⟨M, b, hM, hb⟩
  exact ⟨M, b, hM, fun z hz => hb z (h hz)⟩

theorem notBelow (hEven : BinaryPolynomialLamCondition_6) {f : BinaryPolynomial} {lam μ : ℚ} {a : ℝ}
    {S : Set (ℚ × ℚ)} (hf : PosTopCardEventuallyCurryIffData f lam μ) (hlam : 0 < lam) (ha : 0 < a) (hk : finInf f lam μ a = 1)
    (hS : AtTopHQCondition (TopIdentitySignIdentityCondition lam a) (· ⊆ S)) : ¬ BelowInProof f S := by
  obtain ⟨κ, c, hκ, hc, hsub⟩ := hS
  intro hB
  have h := hEven f lam μ a κ c hf hlam ha hκ hc (belowInProof_28 hsub hB)
  rw [hk] at h
  exact Nat.not_even_one h

theorem binaryPolynomial_17 (hT : MatrixCondition_5) {f : BinaryPolynomial} {S : Set (ℚ × ℚ)}
    (h : ArithmeticActionCondition (rename (Equiv.swap (0 : Fin 2) 1) f) (Prod.swap ⁻¹' S)) : ArithmeticActionCondition f S := by
  have hp := binaryPolynomialEqSwap
  have h' := (hT binaryPolynomial_39 f S (by rw [hp]; rfl)).2.2.2.2.2.1
  rw [hp] at h'
  exact h' h

theorem swapInProof_5 (hT : MatrixCondition_5) {f : BinaryPolynomial} {T : Set (ℚ × ℚ)}
    (h : IsHomogeneousEvalCondition_2 (rename (Equiv.swap (0 : Fin 2) 1) f) T) : IsHomogeneousEvalCondition_2 f (Prod.swap ⁻¹' T) := by
  have hp := binaryPolynomialEqSwap
  have h' := (hT binaryPolynomial_39 f T (by rw [hp]; rfl)).2.2.2.2.2.2
  rw [hp, Set.image_swap_eq_preimage_swap] at h'
  exact h' (fun z => ⟨z.swap, rfl⟩) h

theorem castPosInl (dualInProof_77 : BinaryPolynomialTotalDegreeCondition_7) {f : BinaryPolynomial} {n : ℕ} {μ r : ℚ} {S : Set (ℚ × ℚ)}
    (hf : PosTopCardEventuallyCurryIffData f n μ) (hn : (0 : ℚ) < n) (hS : AtTopHQCondition (TopIdentitySignIdentityCondition n (r : ℝ)) (· ⊆ S))
    (h3 : 3 ≤ f.totalDegree) (hlam : (n : ℚ) ≤ 1 ∨ 2 ≤ f.degreeOf 0)
    (IH : ∀ g : BinaryPolynomial, PosTopCardEventuallyCurryIffData g n μ → (cardGt_3 g n μ).natTrailingDegree = finInf f n μ r → LamTotalDegreeCondition g n) :
    AtTopHQCondition (TopIdentitySignIdentityCondition n (r : ℝ)) (IsHomogeneousEvalCondition_2 f) ∨ ArithmeticActionCondition f S := by
  have hn1 : 1 ≤ n := Nat.cast_pos.mp hn
  refine dualInProof_77 f n μ r S hf hn1 hS h3 ?_ IH
  rcases hlam with h | h
  · exact Or.inl (le_antisymm (by exact_mod_cast h) hn1)
  · exact Or.inr h

theorem oneDivOneDiv (logHeightInProof_12 : BinaryPolynomialCondition) (hT : MatrixCondition_5) (dualInProof_77 : BinaryPolynomialTotalDegreeCondition_7) (hSM : BinaryPolynomialLamCondition_3)
    (hST : LamSwapCondition) (hRS : BinaryPolynomialFinInfCondition) {f : BinaryPolynomial} {q : ℕ} {μ r : ℚ} {a : ℝ} {S : Set (ℚ × ℚ)}
    (hq : 2 ≤ q) (hr : a ^ q = r) (hf : PosTopCardEventuallyCurryIffData f (1 / q) μ) (ha : 0 < a)
    (hk : 1 ≤ finInf f (1 / q) μ a) (hS : AtTopHQCondition (TopIdentitySignIdentityCondition (1 / q) a) (· ⊆ S)) (h3 : 3 ≤ f.totalDegree)
    (h2 : 2 ≤ f.degreeOf 1)
    (IH : ∀ (g : BinaryPolynomial) (n : ℕ) (ν : ℚ), PosTopCardEventuallyCurryIffData g n ν → 1 ≤ n →
      (cardGt_3 g n ν).natTrailingDegree = finInf f (1 / q) μ a →
      ((n : ℚ) = 1 / q ∨ finInf f (1 / q) μ a < (cardGt_3 f (1 / q) μ).natDegree) → LamTotalDegreeCondition g n) :
    AtTopHQCondition (TopIdentitySignIdentityCondition (1 / q) a) (IsHomogeneousEvalCondition_2 f) ∨ ArithmeticActionCondition f S := by
  have hq0Impl : (0 : ℚ) < q := by exact_mod_cast (by omega : 0 < q)
  have hlam : (0 : ℚ) < 1 / q := by positivity
  have hinv : (1 : ℚ) / (1 / q) = q := one_div_one_div _
  have hexpImpl : (1 / (((1 : ℚ) / q : ℚ) : ℝ)) = q := by push_cast; exact one_div_one_div _
  have oneLeExpExp : a ^ (-(q : ℝ)) = ((r⁻¹ : ℚ) : ℝ) := by
    rw [Real.rpow_neg ha.le, Real.rpow_natCast, hr, Rat.cast_inv]
  have hCompletionIdentityEqUnfold : (0 : ℝ) < ((r⁻¹ : ℚ) : ℝ) := by rw [← oneLeExpExp]; positivity
  have hback : ((r⁻¹ : ℚ) : ℝ) ^ (-(1 / ((q : ℚ) : ℝ))) = a := by
    rw [← oneLeExpExp, ← Real.rpow_mul ha.le, Rat.cast_natCast]
    have hq' : (q : ℝ) ≠ 0 := by positivity
    rw [show -(q : ℝ) * -(1 / (q : ℝ)) = 1 by field_simp, Real.rpow_one]
  obtain ⟨htop', hmult'⟩ := hSM f (1 / q) μ a hf hlam ha
  rw [hinv] at htop' hmult'
  rw [hexpImpl, oneLeExpExp] at hmult'
  have hlt : finInf f (1 / q) μ a < (cardGt_3 f (1 / q) μ).natDegree := by
    have h := hRS f q μ a hf (by omega) ha
    calc finInf f (1 / q) μ a < 2 * finInf f (1 / q) μ a := by omega
      _ ≤ q * finInf f (1 / q) μ a := Nat.mul_le_mul_right _ hq
      _ ≤ _ := h
  have hS' : AtTopHQCondition (TopIdentitySignIdentityCondition q ((r⁻¹ : ℚ) : ℝ)) (· ⊆ Prod.swap ⁻¹' S) := by
    obtain ⟨κ, c, hκ, hc, hsub⟩ := hS
    obtain ⟨κ', c', hκ', hc', hsubImpl⟩ := hST q _ κ c hq0Impl hCompletionIdentityEqUnfold hκ
    rw [hback] at hsubImpl
    exact ⟨κ', c', hκ', hc', hsubImpl.trans (Set.preimage_mono hsub)⟩
  have h3Impl : 3 ≤ (rename (Equiv.swap (0 : Fin 2) 1) f).totalDegree := by
    rw [renameEqTotalDegree_4]; exact h3
  have h2' : 2 ≤ (rename (Equiv.swap (0 : Fin 2) 1) f).degreeOf 0 := by
    rw [renameEqDegreeOf_2]; exact h2
  rcases dualInProof_77 _ q _ r⁻¹ (Prod.swap ⁻¹' S) htop' (by omega) hS' h3Impl (Or.inr h2')
      (fun g hg ht => IH g q _ hg (by omega) (ht.trans hmult') (Or.inr hlt)) with h | h
  · left
    obtain ⟨κ, c, hκ, hc, hspImpl⟩ := h
    obtain ⟨κ', c', hκ', hc', hsub⟩ := hST (1 / q) a κ c hlam ha hκ
    rw [hinv, hexpImpl, oneLeExpExp] at hsub
    exact ⟨κ', c', hκ', hc', (logHeightInProof_12 f).1 _ _ hsub (swapInProof_5 hT hspImpl)⟩
  · exact Or.inr (binaryPolynomial_17 hT h)

end NotEvenOneImageSwapEqPreimageSwapTheory

open NotEvenOneImageSwapEqPreimageSwapTheory in
theorem hEvenLam : MatrixConditionCondition_19 := by
  intro logHeightInProof_12 hT hEven hCoeffInProof_20 dualInProof_77 hSM hST hRS f lam μ a S hf hlam ha hk hS h3 h2 hLamLeOne IH
  by_cases hA : lam.den = 1 ∧ ∃ r : ℚ, a = r
  · obtain ⟨hden, r, rfl⟩ := hA
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, lam = n := by
      refine ⟨lam.num.toNat, ?_⟩
      have h1 := (Rat.den_eq_one_iff lam).mp hden
      have h2 : (lam.num.toNat : ℤ) = lam.num := Int.toNat_of_nonneg (Rat.num_pos.mpr hlam).le
      rw [← Int.cast_natCast, h2, h1]
    exact castPosInl dualInProof_77 hf hlam hS h3 hLamLeOne
      (fun g hg ht => IH g n μ hg (Nat.cast_pos.mp hlam) ht (Or.inl rfl))
  by_cases hB : lam.num = 1 ∧ ∃ r : ℚ, a ^ lam.den = r
  · obtain ⟨hnum, r, hr⟩ := hB
    have hq2Impl : 2 ≤ lam.den := by
      by_contra hlt
      have h1 : lam.den = 1 := by have := lam.den_pos; omega
      exact hA ⟨h1, r, by rw [h1, pow_one] at hr; exact hr⟩
    have hlq : lam = 1 / (lam.den : ℚ) := by
      conv_lhs => rw [← Rat.num_div_den lam]
      rw [hnum, Int.cast_one]
    generalize lam.den = q at hq2Impl hr hlq
    subst hlq
    exact oneDivOneDiv logHeightInProof_12 hT dualInProof_77 hSM hST hRS hq2Impl hr hf ha hk hS h3 h2 IH
  rcases hCoeffInProof_20 f lam μ a hf hlam ha hk hA hB with h | h | ⟨hq, h1⟩
  · exact Or.inl h
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr ⟨hq, notBelow hEven hf hlam ha h1 hS⟩))

end Arithmetic.Deduction.BinaryValues
