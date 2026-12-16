module
public import P.FixedDegreeWittMethod.BlowupSubstitution.Frame

@[expose] public section

namespace Arithmetic.WittVectorMethod.NumberFieldSide

theorem factorialEqOne_13 {d : ℕ} (π : Equiv.Perm (Fin d)) : π ^ d.factorial = 1 := by
  have h := pow_card_eq_one (G := Equiv.Perm (Fin d)) (x := π)
  rwa [Fintype.card_perm, Fintype.card_fin] at h

theorem finCasesEq_3 {L : Type} [Field L] [NumberField L] (γ : L ≃ₐ[ℚ] L) (c : Fin 3) (z : L) :
    γ (arithmeticSubmoduleMatrix_2 c z) = arithmeticSubmoduleMatrix_2 c (γ z) := by
  fin_cases c <;> simp [arithmeticSubmoduleMatrix_2, map_sub, map_one, map_inv₀]

theorem rangeIdentity_175 {L : Type} [Field L] [NumberField L] {d : ℕ} (ζ : L) (x : Fin d → L)
    (γ : L ≃ₐ[ℚ] L) (π : Equiv.Perm (Fin d)) (c : Fin 3) (i₀ : Fin d) (k : ℕ)
    (hζ : IsPrimitiveRoot ζ d.factorial) (hγ : SubmoduleCondition_5 ζ x γ π) :
    ζ ^ k * γ (∑ j ∈ Finset.range d.factorial, ζ ^ (j * k) * arithmeticSubmoduleMatrix_2 c (x ((π ^ j) i₀))) =
      ∑ j ∈ Finset.range d.factorial, ζ ^ (j * k) * arithmeticSubmoduleMatrix_2 c (x ((π ^ j) i₀)) := by
  set f : ℕ → L := fun j => ζ ^ (j * k) * arithmeticSubmoduleMatrix_2 c (x ((π ^ j) i₀)) with hf
  have hp : ∀ j : ℕ, (π ^ (j + 1)) i₀ = π ((π ^ j) i₀) := fun j => by
    rw [pow_succ', Equiv.Perm.mul_apply]
  have hPowEqAdd : ∀ j, ζ ^ k * γ (f j) = f (j + 1) := by
    intro j
    simp only [hf, map_mul, map_pow, hγ.1, finCasesEq_3, hγ.2, hp]
    ring
  have hfN : f d.factorial = f 0 := by
    simp only [hf, factorialEqOne_13, pow_mul, hζ.pow_eq_one, one_pow, zero_mul, pow_zero,
      Equiv.Perm.one_apply]
  have h1 := Finset.sum_range_succ' f d.factorial
  have h2 := Finset.sum_range_succ f d.factorial
  calc ζ ^ k * γ (∑ j ∈ Finset.range d.factorial, f j)
      = ∑ j ∈ Finset.range d.factorial, ζ ^ k * γ (f j) := by rw [map_sum, Finset.mul_sum]
    _ = ∑ j ∈ Finset.range d.factorial, f (j + 1) := Finset.sum_congr rfl fun j _ => hPowEqAdd j
    _ = ∑ j ∈ Finset.range d.factorial, f j := by linear_combination -h1 + h2 + hfN

theorem rangeIdentityPerm : NumberFieldIsPrimitiveRootCondition := by
  intro L _ _ d ζ x γ b hζ hValueNeZero_21 hγ
  have hsum := rangeIdentity_175 ζ x γ b.perm b.coord b.start (b.algebraMapIdentity_17 : ℕ) hζ hγ
  have hb : b.algebraMapIdentity ζ x = (∑ j ∈ Finset.range d.factorial,
      ζ ^ (j * (b.algebraMapIdentity_17 : ℕ)) * arithmeticSubmoduleMatrix_2 b.coord (x ((b.perm ^ j) b.start))) +
      (if b.shift then 1 else 0) := rfl
  cases hs : b.shift
  · simp only [PermEquivPermData.val, hb, hs, Bool.false_eq_true, if_false, add_zero, map_pow]
    conv_rhs => rw [← hsum, mul_pow, ← pow_mul, mul_comm (b.algebraMapIdentity_17 : ℕ), pow_mul, hζ.pow_eq_one, one_pow,
      one_mul]
  · have hk : (b.algebraMapIdentity_17 : ℕ) = 0 := hValueNeZero_21 hs
    rw [hk, pow_zero, one_mul] at hsum
    simp only [PermEquivPermData.val, hb, hs, if_true, map_pow, map_add, map_one, hk, hsum]
end Arithmetic.WittVectorMethod.NumberFieldSide
