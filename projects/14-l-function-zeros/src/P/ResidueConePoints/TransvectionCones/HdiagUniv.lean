module

public import Mathlib.LinearAlgebra.Matrix.Transvection
public import Mathlib.RingTheory.LocalRing.Basic

@[expose] public section

namespace ArtinLSeries.GaloisConjugateShifts.TransvectionMulApplyOfNeTheory_2

variable {R Δ : Type} [CommRing R] [Fintype Δ] [DecidableEq Δ]

private theorem matrixMulAssoc (P : Matrix Δ Δ R → Prop)
    (htrImpl : ∀ (g : Matrix Δ Δ R) (α γ : Δ) (c : R), α ≠ γ → P g → P (Matrix.transvection α γ c * g))
    {g : Matrix Δ Δ R} {α γ : Δ} (c : R) (h : α ≠ γ)
    (hg : P (Matrix.transvection α γ c * g)) : P g := by
  have := htrImpl _ α γ (-c) h hg
  rwa [← Matrix.mul_assoc, Matrix.transvection_mul_transvection_same _ _ h, neg_add_cancel,
    Matrix.transvection_zero, Matrix.one_mul] at this

private theorem isUnitMatrix_21 {g : Matrix Δ Δ R} (hg : IsUnit g) {α γ : Δ} (c : R)
    (h : α ≠ γ) : IsUnit (Matrix.transvection α γ c * g) := by
  refine IsUnit.mul ⟨⟨Matrix.transvection α γ c, Matrix.transvection α γ (-c), ?_, ?_⟩, rfl⟩ hg
  · rw [Matrix.transvection_mul_transvection_same _ _ h, add_neg_cancel, Matrix.transvection_zero]
  · rw [Matrix.transvection_mul_transvection_same _ _ h, neg_add_cancel, Matrix.transvection_zero]

private theorem wEqSpan [IsLocalRing R] {g h : Matrix Δ Δ R} (hMulEqOne_3 : h * g = 1) {s : Finset Δ} {a : Δ}
    (ha : a ∈ s) (hinv : ∀ j ∉ s, IsUnit (g j j) ∧ ∀ i, i ≠ j → g i j = 0) :
    ∃ i ∈ s, IsUnit (g i a) := by
  by_contra hNeInProof
  simp only [not_exists, not_and] at hNeInProof
  have hzeroImpl : ∀ k ∉ s, h a k = 0 := by
    intro k hk
    have hk' : (h * g) a k = 0 := by
      rw [hMulEqOne_3, Matrix.one_apply_ne (by rintro rfl; exact hk ha)]
    rw [Matrix.mul_apply, Finset.sum_eq_single k
      (fun b _ hb => by rw [(hinv k hk).2 b hb, mul_zero]) (by simp)] at hk'
    exact ((hinv k hk).1.mul_left_eq_zero).mp hk'
  have h1 : (h * g) a a ∈ nonunits R := by
    rw [Matrix.mul_apply]
    refine Finset.sum_induction _ (· ∈ nonunits R) (fun _ _ hx hy => IsLocalRing.nonunits_add hx hy)
      (zero_mem_nonunits.mpr zero_ne_one) fun k _ => ?_
    by_cases hk : k ∈ s
    · exact mul_mem_nonunits_right (mem_nonunits_iff.mpr (hNeInProof k hk))
    · rw [hzeroImpl k hk, zero_mul]
      exact zero_mem_nonunits.mpr zero_ne_one
  rw [hMulEqOne_3, Matrix.one_apply_eq] at h1
  exact mem_nonunits_iff.mp h1 isUnit_one

private theorem matrixIsUnit_2 (P : Matrix Δ Δ R → Prop)
    (htrImpl : ∀ (g : Matrix Δ Δ R) (α γ : Δ) (c : R), α ≠ γ → P g → P (Matrix.transvection α γ c * g))
    {s : Finset Δ} {a : Δ}
    (ih : ∀ g : Matrix Δ Δ R, IsUnit g → (∀ j ∉ s, IsUnit (g j j) ∧ ∀ i, i ≠ j → g i j = 0) → P g)
    (t : Finset Δ) : ∀ g : Matrix Δ Δ R, IsUnit g →
      (∀ j ∉ insert a s, IsUnit (g j j) ∧ ∀ i, i ≠ j → g i j = 0) →
      IsUnit (g a a) → (∀ x ∉ t, x ≠ a → g x a = 0) → P g := by
  induction t using Finset.induction_on with
  | empty =>
    intro g hg hinv sumApply hclImpl
    refine ih g hg fun j hj => ?_
    by_cases hjaImpl : j = a
    · subst hjaImpl
      exact ⟨sumApply, fun i hi => hclImpl i (Finset.notMem_empty i) hi⟩
    · exact hinv j (by simp [hjaImpl, hj])
  | insert x t hx hSum =>
    intro g hg hinv sumApply hclImpl
    by_cases hxa : x = a
    · refine hSum g hg hinv sumApply fun y hy hya => hclImpl y ?_ hya
      simp only [Finset.mem_insert, not_or]
      exact ⟨fun hyx => hya (hyx.trans hxa), hy⟩
    · apply matrixMulAssoc P htrImpl (-(g x a * ↑(sumApply.unit⁻¹))) hxa
      have mulLeAdd : ∀ y, y ≠ x → ∀ b,
          (Matrix.transvection x a (-(g x a * ↑(sumApply.unit⁻¹))) * g) y b = g y b :=
        fun y hy b => Matrix.transvection_mul_apply_of_ne _ _ _ _ hy _ _
      have hMatrixIdentity_92 : ∀ j ∉ insert a s, ∀ y,
          (Matrix.transvection x a (-(g x a * ↑(sumApply.unit⁻¹))) * g) y j = g y j := by
        intro j hj y
        by_cases hyx : y = x
        · subst hyx
          have haj : a ≠ j := by rintro rfl; exact hj (Finset.mem_insert_self _ _)
          rw [Matrix.transvection_mul_apply_same, (hinv j hj).2 a haj, mul_zero, add_zero]
        · exact mulLeAdd y hyx j
      refine hSum _ (isUnitMatrix_21 hg _ hxa) (fun j hj => ?_) ?_ ?_
      · refine ⟨by rw [hMatrixIdentity_92 j hj]; exact (hinv j hj).1, fun i hi => ?_⟩
        rw [hMatrixIdentity_92 j hj]
        exact (hinv j hj).2 i hi
      · rw [mulLeAdd a (Ne.symm hxa)]
        exact sumApply
      · intro y hy hya
        by_cases hyx : y = x
        · subst hyx
          rw [Matrix.transvection_mul_apply_same, neg_mul, mul_assoc, IsUnit.val_inv_mul,
            mul_one, add_neg_cancel]
        · rw [mulLeAdd y hyx]
          refine hclImpl y ?_ hya
          simp only [Finset.mem_insert, not_or]
          exact ⟨hyx, hy⟩

private theorem matrixIsUnit_4 [IsLocalRing R] (P : Matrix Δ Δ R → Prop)
    (hdiag : ∀ d : Δ → Rˣ, P (Matrix.diagonal fun i => (d i : R)))
    (htrImpl : ∀ (g : Matrix Δ Δ R) (α γ : Δ) (c : R), α ≠ γ → P g → P (Matrix.transvection α γ c * g))
    (s : Finset Δ) : ∀ g : Matrix Δ Δ R, IsUnit g →
      (∀ j ∉ s, IsUnit (g j j) ∧ ∀ i, i ≠ j → g i j = 0) → P g := by
  induction s using Finset.induction_on with
  | empty =>
    intro g _ hinv
    have hg : g = Matrix.diagonal fun j => ((hinv j (Finset.notMem_empty j)).1.unit : R) := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp
      · rw [Matrix.diagonal_apply_ne _ hij, (hinv j (Finset.notMem_empty j)).2 i hij]
    rw [hg]
    exact hdiag _
  | insert a s hasImpl ih =>
    intro g hg hinv
    obtain ⟨u, hu⟩ := hg
    obtain ⟨i, his, hi⟩ := wEqSpan (h := ((u⁻¹ : (Matrix Δ Δ R)ˣ) : Matrix Δ Δ R))
      (by rw [← hu]; exact u.inv_mul) (Finset.mem_insert_self a s) hinv
    have hg : IsUnit g := ⟨u, hu⟩
    have key : ∀ g : Matrix Δ Δ R, IsUnit g →
        (∀ j ∉ insert a s, IsUnit (g j j) ∧ ∀ i, i ≠ j → g i j = 0) → IsUnit (g a a) → P g :=
      fun g hg hinv hp => matrixIsUnit_2 P htrImpl ih Finset.univ g hg hinv hp
        (fun x hx => absurd (Finset.mem_univ x) hx)
    by_cases hp : IsUnit (g a a)
    · exact key g hg hinv hp
    · have hia : a ≠ i := by rintro rfl; exact hp hi
      apply matrixMulAssoc           P htrImpl 1 hia
      have mulLeAdd : ∀ y, y ≠ a → ∀ b, (Matrix.transvection a i (1 : R) * g) y b = g y b :=
        fun y hy b => Matrix.transvection_mul_apply_of_ne _ _ _ _ hy _ _
      have hMatrixIdentity_92 : ∀ j ∉ insert a s, ∀ y, (Matrix.transvection a i (1 : R) * g) y j = g y j := by
        intro j hj y
        by_cases hya : y = a
        · subst hya
          have hij : i ≠ j := by rintro rfl; exact hj his
          rw [Matrix.transvection_mul_apply_same, (hinv j hj).2 i hij, mul_zero, add_zero]
        · exact mulLeAdd y hya j
      refine key _ (isUnitMatrix_21 hg _ hia) (fun j hj => ?_) ?_
      · refine ⟨by rw [hMatrixIdentity_92 j hj]; exact (hinv j hj).1, fun y hy => ?_⟩
        rw [hMatrixIdentity_92 j hj]
        exact (hinv j hj).2 y hy
      · rw [Matrix.transvection_mul_apply_same, one_mul]
        by_contra H
        have hm := IsLocalRing.nonunits_add (a := g a a + g i a) (b := -g a a)
          (mem_nonunits_iff.mpr H) (mem_nonunits_iff.mpr (by rwa [IsUnit.neg_iff]))
        have hsum : g a a + g i a + -g a a = g i a := by ring
        rw [hsum] at hm
        exact mem_nonunits_iff.mp hm hi

theorem hdiagUniv {R Δ : Type} [CommRing R] [IsLocalRing R] [Fintype Δ] [DecidableEq Δ]
    (P : Matrix Δ Δ R → Prop) (hdiag : ∀ d : Δ → Rˣ, P (Matrix.diagonal fun i => (d i : R)))
    (htrImpl : ∀ (g : Matrix Δ Δ R) (α γ : Δ) (c : R), α ≠ γ → P g → P (Matrix.transvection α γ c * g))
    (g : (Matrix Δ Δ R)ˣ) : P g :=
  matrixIsUnit_4 P hdiag htrImpl Finset.univ g g.isUnit fun j hj => absurd (Finset.mem_univ j) hj

end ArtinLSeries.GaloisConjugateShifts.TransvectionMulApplyOfNeTheory_2
