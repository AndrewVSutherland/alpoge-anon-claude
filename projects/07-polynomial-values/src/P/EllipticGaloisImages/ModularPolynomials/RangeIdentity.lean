module
public import P.EllipticGaloisImages.ModularPolynomials.ModularFormEqRange
public import P.EllipticGaloisImages.ModularPolynomials.ModularFormEqRange2

@[expose] public section

namespace ModularForm

open UpperHalfPlane Function.Periodic
open scoped MatrixGroups

private lemma rangeIdentity_210 {a k : ℕ} (hk : k ≤ a) (u c : ℕ → ℂ) :
    ∑ l ∈ Finset.range (k + 1), u l * c (k - l) =
      ∑ r ∈ Finset.range (a + 1), (if r ≤ k then u (k - r) else 0) * c r := by
  have h1 : ∑ r ∈ Finset.range (a + 1), (if r ≤ k then u (k - r) else 0) * c r =
      ∑ r ∈ Finset.range (k + 1), u (k - r) * c r := by
    rw [← Finset.sum_range_add_sum_Ico _ (show k + 1 ≤ a + 1 by omega)]
    rw [Finset.sum_eq_zero (s := Finset.Ico (k + 1) (a + 1)) fun r hr ↦ by
      simp [show ¬r ≤ k by simp at hr; omega], add_zero]
    exact Finset.sum_congr rfl fun r hr ↦ by
      simp [show r ≤ k by simp at hr; omega]
  rw [h1, ← Finset.sum_range_reflect]
  exact Finset.sum_congr rfl fun l hl ↦ by
    simp at hl
    rw [show k + 1 - 1 - l = k - l by omega, Nat.sub_sub_self (by omega)]

theorem rangeIdentity_78 (a : ℕ) : ∃ M : ℕ → ℕ → ℤ,
    ∀ (f : ℍ → ℂ) (c : ℕ → ℂ), (∀ (γ : SL(2, ℤ)) (τ : ℍ), f (γ • τ) = f τ) →
      HasSumAlgebraMapCondition 1 a c f → ∀ τ, f τ = ∑ m ∈ Finset.range (a + 1),
        (∑ k ∈ Finset.range (a + 1), (M m k : ℂ) * c k) * discriminantInProof_2 τ ^ m := by
  classical
  obtain ⟨M', hM'⟩ := modularFormEqRange_2 a
  obtain ⟨B, hB, hBint, -, -⟩ := modularFormEqOne (le_refl a)
  choose d hd using hBint
  have hQExpansionIdentity : qExpansion 1 (fun τ ↦ ModularForm.discriminant τ ^ a) = qExpansion 1 B := by
    congr 1
    funext τ
    simp [hB τ]
  refine ⟨fun m r ↦ ∑ k ∈ Finset.range (a + 1),
    if r ≤ k then M' (a - m) k * d (k - r + a) else 0, ?_⟩
  intro f c hf hc τ
  obtain ⟨g, hg, hgq⟩ := modularFormEqRange hf hc
  have hΔ : ModularForm.discriminant τ ≠ 0 := discriminant_ne_zero τ
  have hcoefImpl : ∀ k ≤ a, (qExpansion 1 g).coeff k =
      ∑ r ∈ Finset.range (a + 1), (if r ≤ k then (d (k - r + a) : ℂ) else 0) * c r := by
    intro k hk
    rw [hgq, hQExpansionIdentity, rangeIdentity_210 hk (fun l ↦ (qExpansion 1 B).coeff (l + a)) c]
    simp [hd]
  have hf' : f τ = g τ / ModularForm.discriminant τ ^ a := by
    rw [hg τ]
    field_simp
  rw [hf', hM' g τ, Finset.sum_div, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi' : i ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [show a + 1 - 1 - i = a - i by omega, Nat.sub_sub_self hi']
  have hsum : ∑ k ∈ Finset.range (a + 1), (M' (a - i) k : ℂ) * (qExpansion 1 g).coeff k =
      ∑ r ∈ Finset.range (a + 1), ((∑ k ∈ Finset.range (a + 1),
        if r ≤ k then M' (a - i) k * d (k - r + a) else 0 : ℤ) : ℂ) * c r := by
    rw [Finset.sum_congr rfl fun k hk ↦ by
      rw [hcoefImpl k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]]
    simp_rw [Finset.mul_sum, Int.cast_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs <;> push_cast <;> ring
  rw [hsum]
  have hpowImpl : ModularForm.discriminant τ ^ a =
      ModularForm.discriminant τ ^ (a - i) * ModularForm.discriminant τ ^ i := by
    rw [← pow_add, Nat.sub_add_cancel hi']
  rw [hpowImpl, discriminantInProof_2, div_pow, ← pow_mul]
  field_simp

end ModularForm
