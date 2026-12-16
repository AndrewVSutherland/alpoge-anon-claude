import P.ArithmeticHyperbolicity.BirationalValuations.BirationalData

open KaehlerDifferential

namespace Arithmetic.BombieriLang.KaehlerDifferentialValuationLeOneTheory

variable {k E : Type} [Field k] [Field E] [Algebra k E]

theorem smulMemMem {O : ValuationSubring E} {S : Set E} {x : E} (hx : x ∈ O) {ω : Ω[E⁄k]}
    (h : ω ∈ iffLinearIndependentSubmodule k O S) : x • ω ∈ iffLinearIndependentSubmodule k O S :=
  (iffLinearIndependentSubmodule k O S).smul_mem ⟨x, hx⟩ h

theorem finrankEqCoeffIdentity {O : ValuationSubring E} {S : Set E} {y : E} (hy : y ∈ S) : coeffIdentity_2 k y ∈ iffLinearIndependentSubmodule k O S :=
  Submodule.subset_span ⟨y, hy, rfl⟩

theorem mulEqAdd_11 {x y : E} (hx : x ≠ 0) (hy : y ≠ 0) : coeffIdentity_2 k (x * y) = coeffIdentity_2 k x + coeffIdentity_2 k y := by
  have h1 : (x * y)⁻¹ * x = y⁻¹ := by field_simp
  have h2 : (x * y)⁻¹ * y = x⁻¹ := by field_simp
  simp only [coeffIdentity_2, Derivation.leibniz, smul_add, smul_smul, h1, h2, add_comm]

theorem coeffIdentityEqZero : coeffIdentity_2 k (1 : E) = 0 := by simp [coeffIdentity_2]

theorem powEqMul_15 {x : E} (hx : x ≠ 0) (n : ℕ) : coeffIdentity_2 k (x ^ n) = n • coeffIdentity_2 k x := by
  induction n with
  | zero => simp [coeffIdentityEqZero]
  | succ n ih => rw [pow_succ, mulEqAdd_11 (pow_ne_zero n hx) hx, ih, succ_nsmul]

theorem valuationEqOne_10 {O : ValuationSubring E} {x : E} (hx0 : x ≠ 0) (hx : x ∈ O) (hx' : x⁻¹ ∈ O) :
    O.valuation x = 1 := by
  have h1 := (O.valuation_le_one_iff x).2 hx
  have h2 := (O.valuation_le_one_iff x⁻¹).2 hx'
  rw [map_inv₀] at h2
  have h0 : 0 < O.valuation x := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hx0)
  exact le_antisymm h1 ((inv_le_one₀ h0).1 h2)

theorem valuationIdentity_25 [CharZero k] {O : ValuationSubring E} (hk : ∀ a : k, algebraMap k E a ∈ O) {n : ℕ}
    (hn : n ≠ 0) : O.valuation (n : E) = 1 := by
  have e1 : (n : E) = algebraMap k E n := (map_natCast _ n).symm
  have e2 : (n : E)⁻¹ = algebraMap k E (n : k)⁻¹ := by rw [map_inv₀, map_natCast]
  have h0 : (n : E) ≠ 0 := e1 ▸ (map_ne_zero (algebraMap k E)).2 (Nat.cast_ne_zero.2 hn)
  exact valuationEqOne_10 h0 (e1 ▸ hk _) (e2 ▸ hk _)

theorem algebraMapMemRange {K : Type} [Field K] [Algebra K E] {O : ValuationSubring E} {a : K}
    (ha : algebraMap K E a ∈ O) : D k E (algebraMap K E a) ∈ iffLinearIndependentSubmodule k O (Set.range (algebraMap K E)) := by
  have key : ∀ b : K, O.valuation (algebraMap K E b) = 1 →
      D k E (algebraMap K E b) ∈ iffLinearIndependentSubmodule k O (Set.range (algebraMap K E)) := by
    intro b hb
    have hb0Impl : algebraMap K E b ≠ 0 := by
      intro h
      rw [h, map_zero] at hb
      exact zero_ne_one hb
    have e : D k E (algebraMap K E b) = algebraMap K E b • coeffIdentity_2 k (algebraMap K E b) := by
      simp [coeffIdentity_2, smul_smul, mul_inv_cancel₀ hb0Impl]
    rw [e]
    exact smulMemMem ((O.valuation_le_one_iff _).1 hb.le) (finrankEqCoeffIdentity ⟨b, rfl⟩)
  rcases ((O.valuation_le_one_iff _).2 ha).lt_or_eq with h | h
  · have h1 : O.valuation (algebraMap K E (1 + a)) = 1 := by
      rw [map_add, map_one]
      rw [← map_one O.valuation] at h
      rw [Valuation.map_add_eq_of_lt_left _ h, map_one]
    have h2 := key _ h1
    simpa [map_add] using h2
  · exact key a h

end Arithmetic.BombieriLang.KaehlerDifferentialValuationLeOneTheory
