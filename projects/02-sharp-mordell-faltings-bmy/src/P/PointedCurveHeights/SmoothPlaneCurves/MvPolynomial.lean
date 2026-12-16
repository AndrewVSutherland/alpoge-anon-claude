import Mathlib

noncomputable section

open MvPolynomial Matrix

namespace Arithmetic.MilnorWood.PlaneCurves.StepProofs.NumberFieldFinrankCondition_15.CardFinsuppAntidiagNatEqChooseCastTheory

abbrev univImage_5 (n : ℕ) : Finset (Fin 3 →₀ ℕ) := Finset.univ.finsuppAntidiag n

def univImage_6 (δ : ℕ) : Finset (Fin 3 →₀ ℕ) := if 3 ≤ δ then univImage_5 (δ - 3) else ∅

abbrev UnivImageCarrier (δ : ℕ) : Type := (Fin 3 × univImage_6 δ) ⊕ univImage_5 (δ - 2)

abbrev UnivImageCarrier_2 (δ : ℕ) : Type := univImage_5 (2 * δ - 4)

def arithmeticInProof_139 (α μ : Fin 3 →₀ ℕ) : Fin 3 := if α 0 < μ 0 then 0 else if α 1 < μ 1 then 1 else 2

variable {R : Type*} [CommRing R]

def mvPolynomialInProof_280 (n : ℕ) (α : Fin 3 →₀ ℕ) (F : MvPolynomial (Fin 3) R) (j : Fin 3) :
    MvPolynomial (Fin 3) R :=
  ∑ μ ∈ univImage_5 n,
    if arithmeticInProof_139 α μ = j then monomial (μ - Finsupp.single j (α j + 1)) (F.coeff μ) else 0

def matrixMvPolynomial_12 (n : ℕ) (α : Fin 3 →₀ ℕ) (F : Fin 3 → MvPolynomial (Fin 3) R) :
    Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3) R) :=
  Matrix.of fun i j => mvPolynomialInProof_280 n α (F i) j

def mvPolynomialInProof_347 (δ : ℕ) (G : MvPolynomial (Fin 3) R) : UnivImageCarrier δ → MvPolynomial (Fin 3) R
  | .inl (i, β) => monomial β.1 1 * pderiv i G
  | .inr α => (matrixMvPolynomial_12 (δ - 1) α.1 fun i => pderiv i G).det

def matrixInProof_245 (δ : ℕ) (G : MvPolynomial (Fin 3) R) : Matrix (UnivImageCarrier δ) (UnivImageCarrier_2 δ) R :=
  Matrix.of fun r γ => (mvPolynomialInProof_347 δ G r).coeff γ.1

theorem univImageEqAdd (n : ℕ) : (univImage_5 n).card = (n + 2).choose 2 := by
  rw [Finset.card_finsuppAntidiag_nat_eq_choose, Finset.card_univ, Fintype.card_fin,
    show 3 + n - 1 = n + 2 by omega, Nat.choose_symm_add]

theorem univImageEqRange (δ : ℕ) :
    (univImage_6 δ).card = if 3 ≤ δ then (δ - 1).choose 2 else 0 := by
  unfold univImage_6
  split_ifs with h
  · rw [univImageEqAdd, show δ - 3 + 2 = δ - 1 by omega]
  · rfl

theorem cardIdentity_183 (δ : ℕ) : Fintype.card (UnivImageCarrier δ) = Fintype.card (UnivImageCarrier_2 δ) := by
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, Fintype.card_coe,
    Fintype.card_coe, univImageEqRange, univImageEqAdd, univImageEqAdd]
  rcases Nat.lt_or_ge δ 3 with h | h
  · simp only [show ¬ 3 ≤ δ by omega, ↓reduceIte, show δ - 2 = 0 by omega,
      show 2 * δ - 4 = 0 by omega, mul_zero, zero_add]
  · obtain ⟨k, rfl⟩ : ∃ k, δ = k + 3 := ⟨δ - 3, by omega⟩
    simp only [h, ↓reduceIte]
    rw [show k + 3 - 1 = k + 2 by omega, show k + 3 - 2 + 2 = k + 3 by omega,
      show 2 * (k + 3) - 4 + 2 = 2 * k + 4 by omega]
    have key : ∀ a : ℕ, ((a.choose 2 : ℕ) : ℚ) = a * (a - 1) / 2 := fun a => Nat.cast_choose_two ℚ a
    have : ((3 * (k + 2).choose 2 + (k + 3).choose 2 : ℕ) : ℚ) = ((2 * k + 4).choose 2 : ℕ) := by
      push_cast; rw [key, key, key]; push_cast; ring
    exact_mod_cast this

def equivOfCardEqCardIdentity (δ : ℕ) : UnivImageCarrier_2 δ ≃ UnivImageCarrier δ := (Fintype.equivOfCardEq (cardIdentity_183 δ)).symm

def matrixInProof_463 (δ : ℕ) (G : MvPolynomial (Fin 3) R) : Matrix (UnivImageCarrier_2 δ) (UnivImageCarrier_2 δ) R :=
  (matrixInProof_245 δ G).submatrix (equivOfCardEqCardIdentity δ) id

def mvPolynomialInProof_287 (δ : ℕ) : MvPolynomial (Fin 3) (MvPolynomial (Fin 3 →₀ ℕ) ℤ) :=
  ∑ μ ∈ univImage_5 δ, monomial μ (X μ)

def mvPolynomialInProof_323 (δ : ℕ) : MvPolynomial (Fin 3 →₀ ℕ) ℤ :=
  (matrixInProof_463 δ (mvPolynomialInProof_287 δ)).det

end Arithmetic.MilnorWood.PlaneCurves.StepProofs.NumberFieldFinrankCondition_15.CardFinsuppAntidiagNatEqChooseCastTheory
