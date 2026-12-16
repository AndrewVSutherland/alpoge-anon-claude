module
public import P.SzpiroConjecture.ConductorCounting.CorollariesConductorCountCondition

@[expose] public section

namespace Corollaries.ConductorCount

open WeierstrassCurve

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

private lemma powDivisibility_16 {W : WeierstrassCurve R} {k₂ k₄ hJumpEqJumpLift hDerivative_5 m : ℕ}
    (h₂ : q ^ k₂ ∣ W.b₂) (h₄ : q ^ k₄ ∣ W.b₄) (h₆ : q ^ hJumpEqJumpLift ∣ W.b₆) (h₈ : q ^ hDerivative_5 ∣ W.b₈)
    (hMLeAdd_2 : m ≤ k₂ * 2 + hDerivative_5) (hMLeMul : m ≤ k₄ * 3) (hMLeMul_2 : m ≤ hJumpEqJumpLift * 2) (hMLeAdd : m ≤ k₂ + k₄ + hJumpEqJumpLift) :
    q ^ m ∣ W.Δ := by
  have hAddBound_39 : q ^ m ∣ W.b₂ ^ 2 * W.b₈ := powDvdMul q (powDivisibility_21 q h₂ le_rfl) h₈ hMLeAdd_2
  have hPowEqPowDivisibility : q ^ m ∣ W.b₄ ^ 3 := powDivisibility_21 q h₄ hMLeMul
  have hAddLeMul_2 : q ^ m ∣ W.b₆ ^ 2 := powDivisibility_21 q h₆ hMLeMul_2
  have hPowIdentity_278 : q ^ m ∣ W.b₂ * W.b₄ * W.b₆ :=
    powDvdMul q (powDvdMul q h₂ h₄ le_rfl) h₆ hMLeAdd
  rw [Δ, neg_mul, mul_assoc 9, mul_assoc 9]
  exact dvd_add (dvd_sub (dvd_sub (dvd_neg.2 hAddBound_39) (hPowEqPowDivisibility.mul_left 8)) (hAddLeMul_2.mul_left 27))
    (hPowIdentity_278.mul_left 9)

private lemma powDivisibility_104 {W : WeierstrassCurve R} (h₁ : q ^ 1 ∣ W.a₁)
    (h₂ : q ^ 1 ∣ W.a₂) (h₃ : q ^ 2 ∣ W.a₃) (h₄ : q ^ 2 ∣ W.a₄) (h₆ : q ^ 3 ∣ W.a₆) :
    q ^ 6 ∣ W.Δ := by
  refine powDivisibility_16 q (k₂ := 1) (k₄ := 2) (hJumpEqJumpLift := 3) (hDerivative_5 := 4) ?_ ?_ ?_ ?_
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact dvd_add (powDivisibility_21 q h₁ (by norm_num)) (h₂.mul_left 4)
  · exact dvd_add (h₄.mul_left 2) (powDvdMul q h₁ h₃ (by norm_num))
  · exact dvd_add (powDivisibility_21 q h₃ (by norm_num)) (h₆.mul_left 4)
  · rw [b₈, mul_assoc 4]
    refine dvd_sub (dvd_add (dvd_sub (dvd_add ?_ ?_) ?_) ?_) ?_
    · exact powDvdMul q (powDivisibility_21 q h₁ le_rfl) h₆ (by norm_num)
    · exact (powDvdMul q h₂ h₆ (by norm_num)).mul_left 4
    · exact powDvdMul q (powDvdMul q h₁ h₃ le_rfl) h₄ (by norm_num)
    · exact powDvdMul q h₂ (powDivisibility_21 q h₃ le_rfl) (by norm_num)
    · exact powDivisibility_21 q h₄ (by norm_num)

private lemma powDivisibility_103 {W : WeierstrassCurve R} (h₁ : q ^ 1 ∣ W.a₁)
    (h₂ : q ^ 2 ∣ W.a₂) (h₃ : q ^ 3 ∣ W.a₃) (h₄ : q ^ 3 ∣ W.a₄) (h₆ : q ^ 5 ∣ W.a₆) :
    q ^ 9 ∣ W.Δ := by
  refine powDivisibility_16 q (k₂ := 2) (k₄ := 3) (hJumpEqJumpLift := 5) (hDerivative_5 := 6) ?_ ?_ ?_ ?_
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact dvd_add (powDivisibility_21 q h₁ (by norm_num)) (h₂.mul_left 4)
  · exact dvd_add (h₄.mul_left 2) (powDvdMul q h₁ h₃ (by norm_num))
  · exact dvd_add (powDivisibility_21 q h₃ (by norm_num)) (h₆.mul_left 4)
  · rw [b₈, mul_assoc 4]
    refine dvd_sub (dvd_add (dvd_sub (dvd_add ?_ ?_) ?_) ?_) ?_
    · exact powDvdMul q (powDivisibility_21 q h₁ le_rfl) h₆ (by norm_num)
    · exact (powDvdMul q h₂ h₆ (by norm_num)).mul_left 4
    · exact powDvdMul q (powDvdMul q h₁ h₃ le_rfl) h₄ (by norm_num)
    · exact powDvdMul q h₂ (powDivisibility_21 q h₃ le_rfl) (by norm_num)
    · exact powDivisibility_21 q h₄ (by norm_num)

end Divisibility

variable {p : ℕ} [Fact p.Prime]

private lemma HasCuspAtOrigin.dvdAddMulLeftDvd {W : WeierstrassCurve ℤ_[p]} (h : HasCuspAtOrigin W) :
    (p : ℤ_[p]) ∣ W.b₄ ∧ (p : ℤ_[p]) ∣ W.b₆ :=
  ⟨dvd_add (h.2.1.mul_left 2) (h.1.mul_left _),
    dvd_add (dvd_pow h.1 two_ne_zero) (h.2.2.1.mul_left 4)⟩

private lemma HasCoefficientOrders.mono {W : WeierstrassCurve ℤ_[p]}
    {i₁ i₂ i₃ i₄ i₆ j₁ j₂ j₃ j₄ hJumpEqJumpLift_2 : ℕ}
    (h : HasCoefficientOrders W i₁ i₂ i₃ i₄ i₆) (h₁ : j₁ ≤ i₁) (h₂ : j₂ ≤ i₂) (h₃ : j₃ ≤ i₃)
    (h₄ : j₄ ≤ i₄) (h₆ : hJumpEqJumpLift_2 ≤ i₆) : HasCoefficientOrders W j₁ j₂ j₃ j₄ hJumpEqJumpLift_2 :=
  ⟨powDvdX _ h.1 h₁, powDvdX _ h.2.1 h₂, powDvdX _ h.2.2.1 h₃,
    powDvdX _ h.2.2.2.1 h₄, powDvdX _ h.2.2.2.2 h₆⟩

private lemma HasCoefficientOrders.powDivisibility_109 {W : WeierstrassCurve ℤ_[p]}
    (h : HasCoefficientOrders W 1 1 2 2 3) : (p : ℤ_[p]) ^ 6 ∣ W.Δ := by
  obtain ⟨h₁, h₂, h₃, h₄, h₆⟩ := h
  exact powDivisibility_104 _ h₁ h₂ h₃ h₄ h₆

private lemma HasCoefficientOrders.powDivisibility_96 {W : WeierstrassCurve ℤ_[p]}
    (h : HasCoefficientOrders W 1 2 3 3 5) : (p : ℤ_[p]) ^ 9 ∣ W.Δ := by
  obtain ⟨h₁, h₂, h₃, h₄, h₆⟩ := h
  exact powDivisibility_103 _ h₁ h₂ h₃ h₄ h₆

private lemma nLeValuation {x : ℤ_[p]} {n : ℕ} (hx : x ≠ 0)
    (h : (p : ℤ_[p]) ^ n ∣ x) : n ≤ x.valuation :=
  (PadicInt.mem_span_pow_iff_le_valuation x hx n).1 (Ideal.mem_span_singleton.2 h)

theorem hstarValuation : CorollariesConductorCountCondition_19 := by
  intro hstar p _ W κ hΔ hκ
  have hvImpl {n : ℕ} (h : (p : ℤ_[p]) ^ n ∣ W.Δ) : n ≤ W.Δ.valuation := nLeValuation hΔ h
  cases κ with
  | typeI n => exact max_le ((hvImpl hκ.1).trans (Nat.le_succ _)) (Nat.le_add_left 1 _)
  | typeII => exact Nat.le_add_left 1 _
  | typeIII =>
    obtain ⟨hc, -, -⟩ := hκ
    obtain ⟨h₄, h₆⟩ := hc.dvdAddMulLeftDvd
    refine Nat.succ_le_succ (hvImpl (powDivisibility_16 _ (k₂ := 1) (k₄ := 1) (hJumpEqJumpLift := 1) (hDerivative_5 := 0)
      (by simpa using hc.2.2.2) (by simpa using h₄) (by simpa using h₆) (by simp)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)))
  | typeIV =>
    obtain ⟨hc, -, h₈, -⟩ := hκ
    obtain ⟨h₄, h₆⟩ := hc.dvdAddMulLeftDvd
    refine Nat.succ_le_succ (hvImpl (powDivisibility_16 _ (k₂ := 1) (k₄ := 1) (hJumpEqJumpLift := 1) (hDerivative_5 := 3)
      (by simpa using hc.2.2.2) (by simpa using h₄) (by simpa using h₆) h₈
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)))
  | typeIStar n =>
    cases n with
    | zero =>
      have := hvImpl hκ.1.powDivisibility_109
      change 5 ≤ W.Δ.valuation + 1
      omega
    | succ n =>
      have := hvImpl (hstar p W (n + 1) (Nat.le_add_left 1 n) hκ.1).1
      change n + 1 + 5 ≤ W.Δ.valuation + 1
      omega
  | typeIVStar =>
    have h : HasCoefficientOrders W 1 1 2 2 3 :=
      hκ.1.mono le_rfl (by norm_num) le_rfl (by norm_num) (by norm_num)
    have := hvImpl h.powDivisibility_109
    change 7 ≤ W.Δ.valuation + 1
    omega
  | typeIIIStar =>
    have := hvImpl hκ.1.powDivisibility_96
    change 8 ≤ W.Δ.valuation + 1
    omega
  | typeIIStar =>
    have h : HasCoefficientOrders W 1 2 3 3 5 := hκ.1.mono le_rfl le_rfl le_rfl (by norm_num) le_rfl
    have := hvImpl h.powDivisibility_96
    change 9 ≤ W.Δ.valuation + 1
    omega

end Corollaries.ConductorCount
