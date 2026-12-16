module
public import P.EffectiveFaltingsCosets.SubvarietyHeightBounds.LogForms

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open MvPolynomial

variable {k : Type} [Field k] {r : ℕ} {L : Type} [Field L] [Algebra k L] {M : ℕ}
  {Λ : Finset (Fin (r + 1))} {b : Fin (r + 1)} {x y : Fin (r + 1) → L}

theorem logValueIdentity_2 (c c' : Fin (r + 1) → MvPolynomial (Fin (r + 1)) k) :
    logValue M (c + c') Λ b x y = logValue M c Λ b x y + logValue M c' Λ b x y := by
  simp only [logValue, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib, add_div]

theorem logValueIdentity_4 (c c' : Fin (r + 1) → MvPolynomial (Fin (r + 1)) k) :
    logValue M (c - c') Λ b x y = logValue M c Λ b x y - logValue M c' Λ b x y := by
  simp only [logValue, Pi.sub_apply, map_sub, sub_mul, Finset.sum_sub_distrib, sub_div]

theorem logValueIdentity {α : Type} (s : Finset α) (c : α → Fin (r + 1) → MvPolynomial (Fin (r + 1)) k) :
    logValue M (∑ i ∈ s, c i) Λ b x y = ∑ i ∈ s, logValue M (c i) Λ b x y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [logValue]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, logValueIdentity_2, ih]

theorem logValueEqAeval (a : Fin (r + 1)) (p : MvPolynomial (Fin (r + 1)) k) :
    logValue M (Pi.single a p) Λ b x y = aeval x p * (if a ∈ Λ then x b / x a else 1) * y a / x b ^ (M + 1) := by
  classical
  simp only [logValue]
  congr 1
  rw [Finset.sum_eq_single a (fun l _ hl => by simp [Pi.single_apply, hl]) (by simp)]
  simp

theorem logValueIdentity_3 (c : Fin (r + 1) → MvPolynomial (Fin (r + 1)) k) (j : ℕ) (hb : x b ≠ 0) :
    logValue (M + j) (fun l => c l * X b ^ j) Λ b x y = logValue M c Λ b x y := by
  simp only [logValue, map_mul, map_pow, aeval_X]
  have h : ∀ l, aeval x (c l) * x b ^ j * (if l ∈ Λ then x b / x l else 1) * y l =
      x b ^ j * (aeval x (c l) * (if l ∈ Λ then x b / x l else 1) * y l) := fun l => by ring
  simp only [h, ← Finset.mul_sum]
  rw [show M + j + 1 = (M + 1) + j by omega, pow_add]
  field_simp

end Corollaries.LogCotangent
