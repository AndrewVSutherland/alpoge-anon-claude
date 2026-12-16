module
public import P.EffectiveHeightBounds.FormHeights.ArithmeticRoth

@[expose] public section

noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField

def NumberFieldAffineHeightCondition_8 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (a x : Fin (n + 1) → K), (∀ i, a i ≠ 0) →
    0 ≤ affineHeight a ∧ affineHeight x ≤ affineHeight (fun i => a i * x i) + n * affineHeight a

def arithmeticRoth_68 (A : ℕ → ℕ → ℕ → ℕ) (n d t : ℕ) : ℕ := A n d t + n

theorem keyLog {A : ℕ → ℕ → ℕ → ℕ} (hN : ManyTermAbcWith A) (hC : NumberFieldAffineHeightCondition_8) (hB : NumberFieldFormHeightCondition) :
    ComputableCondition_45 (arithmeticRoth_68 A) := by
  intro n d t hn K _ _ hd a x ha hsum hValuationLeOne
  obtain ⟨ha0, hx⟩ := hC K n a x ha
  have key := hN n d t hn K hd (fun i => a i * x i) hsum hValuationLeOne
  obtain ⟨_, hAD⟩ := hB.1 K 0 (fun _ => 0)
  have hD0 : 0 ≤ Real.log |(discr K : ℝ)| := by simp only [formHeightLog] at hAD; linarith
  have hcast : (arithmeticRoth_68 A n d t : ℝ) = (A n d t : ℝ) + n := by simp only [arithmeticRoth_68]; push_cast; ring
  rw [hcast]
  have hA0Impl : (0 : ℝ) ≤ A n d t := Nat.cast_nonneg _
  have hn0Impl : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h1 : (A n d t : ℝ) * (1 + Real.log |(discr K : ℝ)|) ≤
      (A n d t : ℝ) * (1 + Real.log |(discr K : ℝ)| + affineHeight a) := mul_le_mul_of_nonneg_left (by linarith) hA0Impl
  have h2 : (n : ℝ) * affineHeight a ≤ (n : ℝ) * (1 + Real.log |(discr K : ℝ)| + affineHeight a) :=
    mul_le_mul_of_nonneg_left (by linarith) hn0Impl
  have e1 : ((A n d t : ℝ) + n) * (1 + Real.log |(discr K : ℝ)| + affineHeight a) =
      (A n d t : ℝ) * (1 + Real.log |(discr K : ℝ)| + affineHeight a) + (n : ℝ) * (1 + Real.log |(discr K : ℝ)| + affineHeight a) := by
    ring
  rw [e1]
  linarith

theorem primrecNatAdd_3 (h : ManyTermAbcComputable) (hC : NumberFieldAffineHeightCondition_8) (hB : NumberFieldFormHeightCondition) : ComputableComputableCondition_8 := by
  obtain ⟨A, hA, hW⟩ := h
  exact ⟨fun p => A p + p.1, Primrec.nat_add.to_comp.comp hA Computable.fst,
    keyLog hW hC hB⟩

end Arithmetic.Roth.Subspace
