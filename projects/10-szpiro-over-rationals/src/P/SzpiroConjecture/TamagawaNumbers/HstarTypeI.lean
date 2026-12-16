module
public import P.SzpiroConjecture.TamagawaNumbers.CorollariesCondition2

@[expose] public section

namespace Corollaries

open Corollaries.ConductorCount WeierstrassCurve

section Divisibility

variable {R : Type*} [CommRing R] (q : R)

private lemma powDvdMul {x y : R} {a b m : ℕ} (hx : q ^ a ∣ x) (hy : q ^ b ∣ y)
    (h : m ≤ a + b) : q ^ m ∣ x * y :=
  (pow_dvd_pow q h).trans <| by rw [pow_add]; exact mul_dvd_mul hx hy

private lemma powDivisibility_21 {x : R} {a k m : ℕ} (hx : q ^ a ∣ x) (h : m ≤ a * k) :
    q ^ m ∣ x ^ k :=
  (pow_dvd_pow q h).trans <| by rw [pow_mul]; exact pow_dvd_pow_of_dvd hx k

private lemma powDvdX {x : R} {a m : ℕ} (hx : q ^ a ∣ x) (h : m ≤ a) : q ^ m ∣ x :=
  (pow_dvd_pow q h).trans hx

private lemma qDivisibility_5 {W : WeierstrassCurve R} (h₂ : q ∣ W.b₂) (h₄ : q ∣ W.b₄) :
    q ∣ W.c₄ :=
  dvd_sub (dvd_pow h₂ two_ne_zero) (h₄.mul_left 24)

private lemma powDivisibility_16 {W : WeierstrassCurve R} (k₂ k₄ hJumpEqJumpLift hDerivative_5 : ℕ) {m : ℕ}
    (h₂ : q ^ k₂ ∣ W.b₂) (h₄ : q ^ k₄ ∣ W.b₄) (h₆ : q ^ hJumpEqJumpLift ∣ W.b₆) (h₈ : q ^ hDerivative_5 ∣ W.b₈)
    (hm : m ≤ k₂ * 2 + hDerivative_5 ∧ m ≤ k₄ * 3 ∧ m ≤ hJumpEqJumpLift * 2 ∧ m ≤ k₂ + k₄ + hJumpEqJumpLift) : q ^ m ∣ W.Δ := by
  obtain ⟨hMLeAdd_2, hMLeMul, hMLeMul_2, hMLeAdd⟩ := hm
  have hAddBound_39 : q ^ m ∣ W.b₂ ^ 2 * W.b₈ := powDvdMul q (powDivisibility_21 q h₂ le_rfl) h₈ hMLeAdd_2
  have hPowIdentity_278 : q ^ m ∣ W.b₂ * W.b₄ * W.b₆ :=
    powDvdMul q (powDvdMul q h₂ h₄ le_rfl) h₆ hMLeAdd
  rw [Δ, neg_mul, mul_assoc 9, mul_assoc 9]
  exact dvd_add (dvd_sub (dvd_sub (dvd_neg.2 hAddBound_39) ((powDivisibility_21 q h₄ hMLeMul).mul_left 8))
    ((powDivisibility_21 q h₆ hMLeMul_2).mul_left 27)) (hPowIdentity_278.mul_left 9)

end Divisibility

namespace ConductorCount

variable {p : ℕ} [Fact p.Prime]

private lemma powDvdX_8 {x : ℤ_[p]} (h : (p : ℤ_[p]) ^ 3 ∣ x ^ 2) :
    (p : ℤ_[p]) ^ 2 ∣ x := by
  rcases eq_or_ne x 0 with rfl | hx
  · exact dvd_zero _
  have hvImpl := (PadicInt.mem_span_pow_iff_le_valuation _ (pow_ne_zero 2 hx) 3).1
    (Ideal.mem_span_singleton.2 h)
  rw [PadicInt.valuation_pow] at hvImpl
  exact Ideal.mem_span_singleton.1 ((PadicInt.mem_span_pow_iff_le_valuation x hx 2).2 (by omega))

private lemma HasCuspAtOrigin.dvdAddMulLeftDvd {W : WeierstrassCurve ℤ_[p]} (h : HasCuspAtOrigin W) :
    (p : ℤ_[p]) ∣ W.b₄ ∧ (p : ℤ_[p]) ∣ W.b₆ :=
  ⟨dvd_add (h.2.1.mul_left 2) (h.1.mul_left _),
    dvd_add (dvd_pow h.1 two_ne_zero) (h.2.2.1.mul_left 4)⟩

private lemma HasCuspAtOrigin.dvdSubDvdAddDvd {W : WeierstrassCurve ℤ_[p]} (h : HasCuspAtOrigin W) :
    (p : ℤ_[p]) ∣ W.b₈ := by
  obtain ⟨h₃, h₄, h₆, -⟩ := h
  exact dvd_sub (dvd_add (dvd_sub (dvd_add (h₆.mul_left _) (h₆.mul_left _)) (h₄.mul_left _))
    ((dvd_pow h₃ two_ne_zero).mul_left _)) (dvd_pow h₄ two_ne_zero)

private lemma powDivisibility_84 {W : WeierstrassCurve ℤ_[p]} (h₃ : (p : ℤ_[p]) ∣ W.a₃)
    (h₆ : (p : ℤ_[p]) ^ 2 ∣ W.a₆) : (p : ℤ_[p]) ^ 2 ∣ W.b₆ :=
  dvd_add (pow_dvd_pow_of_dvd h₃ 2) (h₆.mul_left 4)

private lemma HasCoefficientOrders.powOneQDivisibilityDvd {W : WeierstrassCurve ℤ_[p]} {i₂ i₃ i₄ i₆ : ℕ}
    (h : HasCoefficientOrders W 1 i₂ i₃ i₄ i₆) (hi₂ : i₂ ≠ 0) (hi₄ : i₄ ≠ 0) :
    (p : ℤ_[p]) ∣ W.c₄ := by
  obtain ⟨h₁, h₂, -, h₄, -⟩ := h
  rw [pow_one] at h₁
  exact qDivisibility_5 _
    (dvd_add (dvd_pow h₁ two_ne_zero) (((dvd_pow_self _ hi₂).trans h₂).mul_left 4))
    (dvd_add (((dvd_pow_self _ hi₄).trans h₄).mul_left 2) (h₁.mul_right _))

private lemma HasCoefficientOrders.powDivisibility_48 {W : WeierstrassCurve ℤ_[p]} {i₁ i₂ i₃ i₄ i₆ m : ℕ}
    (h : HasCoefficientOrders W i₁ i₂ i₃ i₄ i₆) (k₂ k₄ hJumpEqJumpLift hDerivative_5 : ℕ)
    (hk : (k₂ ≤ i₁ * 2 ∧ k₂ ≤ i₂) ∧ (k₄ ≤ i₄ ∧ k₄ ≤ i₁ + i₃) ∧ (hJumpEqJumpLift ≤ i₃ * 2 ∧ hJumpEqJumpLift ≤ i₆) ∧
      hDerivative_5 ≤ i₁ * 2 + i₆ ∧ hDerivative_5 ≤ i₂ + i₆ ∧ hDerivative_5 ≤ i₁ + i₃ + i₄ ∧ hDerivative_5 ≤ i₂ + i₃ * 2 ∧ hDerivative_5 ≤ i₄ * 2)
    (hm : m ≤ k₂ * 2 + hDerivative_5 ∧ m ≤ k₄ * 3 ∧ m ≤ hJumpEqJumpLift * 2 ∧ m ≤ k₂ + k₄ + hJumpEqJumpLift) :
    (p : ℤ_[p]) ^ m ∣ W.Δ := by
  obtain ⟨h₁, h₂, h₃, h₄, h₆⟩ := h
  obtain ⟨⟨e₁, e₂⟩, ⟨e₃, e₄⟩, ⟨e₅, e₆⟩, e₇, e₈, hSubIdentity_6, hRenameIdentityIdentity, hToBlocks_8⟩ := hk
  refine powDivisibility_16 _ k₂ k₄ hJumpEqJumpLift hDerivative_5 ?_ ?_ ?_ ?_ hm
  · exact dvd_add (powDivisibility_21 _ h₁ e₁) ((powDvdX _ h₂ e₂).mul_left 4)
  · exact dvd_add ((powDvdX _ h₄ e₃).mul_left 2) (powDvdMul _ h₁ h₃ e₄)
  · exact dvd_add (powDivisibility_21 _ h₃ e₅) ((powDvdX _ h₆ e₆).mul_left 4)
  · rw [b₈, mul_assoc 4]
    refine dvd_sub (dvd_add (dvd_sub (dvd_add ?_ ?_) ?_) ?_) ?_
    · exact powDvdMul _ (powDivisibility_21 _ h₁ le_rfl) h₆ e₇
    · exact (powDvdMul _ h₂ h₆ e₈).mul_left 4
    · exact powDvdMul _ (powDvdMul _ h₁ h₃ le_rfl) h₄ hSubIdentity_6
    · exact powDvdMul _ h₂ (powDivisibility_21 _ h₃ le_rfl) hRenameIdentityIdentity
    · exact powDivisibility_21 _ h₄ hToBlocks_8

end ConductorCount

variable {p : ℕ} [Fact p.Prime]

theorem hstarTypeI : CorollariesCondition_361 := by
  intro hstar p _ W κ hκ haddImpl
  cases κ with
  | typeI n => exact absurd rfl (haddImpl n)
  | typeII =>
    obtain ⟨hc, -⟩ := hκ
    obtain ⟨h₄, h₆⟩ := hc.dvdAddMulLeftDvd
    refine ⟨qDivisibility_5 _ hc.2.2.2 h₄, powDivisibility_16 _ 1 1 1 0
      (by simpa using hc.2.2.2) (by simpa using h₄) (by simpa using h₆)
      (by rw [pow_zero]; exact one_dvd _) (by decide)⟩
  | typeIII =>
    obtain ⟨hc, h₆, -⟩ := hκ
    refine ⟨qDivisibility_5 _ hc.2.2.2 hc.dvdAddMulLeftDvd.1, powDivisibility_16 _ 1 1 2 1
      (by simpa using hc.2.2.2) (by simpa using hc.dvdAddMulLeftDvd.1) (powDivisibility_84 hc.1 h₆)
      (by simpa using hc.dvdSubDvdAddDvd) (by decide)⟩
  | typeIV =>
    obtain ⟨hc, h₆, h₈, -⟩ := hκ
    have hNormLtOne_2 := powDivisibility_84 hc.1 h₆
    have hNormLtOne : (p : ℤ_[p]) ^ 2 ∣ W.b₄ := by
      refine powDvdX_8 ?_
      rw [show W.b₄ ^ 2 = W.b₂ * W.b₆ - 4 * W.b₈ by linear_combination W.b_relation]
      exact dvd_sub (powDvdMul _ (by simpa using hc.2.2.2) hNormLtOne_2 le_rfl) (h₈.mul_left 4)
    refine ⟨qDivisibility_5 _ hc.2.2.2 hc.dvdAddMulLeftDvd.1,
      powDivisibility_16 _ 1 2 2 3 (by simpa using hc.2.2.2) hNormLtOne hNormLtOne_2 h₈ (by decide)⟩
  | typeIStar n =>
    cases n with
    | zero => exact ⟨hκ.1.powOneQDivisibilityDvd one_ne_zero two_ne_zero, hκ.1.powDivisibility_48 1 2 3 4 (by decide)
        (by decide)⟩
    | succ n => exact ⟨hκ.1.1.powOneQDivisibilityDvd one_ne_zero (by omega),
        (hstar p W (n + 1) (Nat.le_add_left 1 n) hκ.1).1⟩
  | typeIVStar => exact ⟨hκ.1.powOneQDivisibilityDvd two_ne_zero three_ne_zero, hκ.1.powDivisibility_48 2 3 4 6
      (by decide) (by decide)⟩
  | typeIIIStar => exact ⟨hκ.1.powOneQDivisibilityDvd two_ne_zero three_ne_zero, hκ.1.powDivisibility_48 2 3 5 6
      (by decide) (by decide)⟩
  | typeIIStar => exact ⟨hκ.1.powOneQDivisibilityDvd two_ne_zero four_ne_zero, hκ.1.powDivisibility_48 2 4 5 7
      (by decide) (by decide)⟩

end Corollaries
