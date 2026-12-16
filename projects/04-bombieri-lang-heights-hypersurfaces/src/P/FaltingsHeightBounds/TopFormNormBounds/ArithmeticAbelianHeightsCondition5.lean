module
public import P.FaltingsHeightBounds.TopFormNormBounds.ArithmeticAbelianHeightsCondition2

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open Polynomial

def rangeComap {L' K : Type} [Field L'] [Field K] [Algebra L' K]
    (F : IntermediateField L' K) (O : ValuationSubring K) : Set K :=
  Set.range fun a : O.comap (algebraMap F K) => ((a : F) : K)

def CharZeroPrimeCondition_12 : Prop :=
  ∀ (L' K : Type) [Field L'] [Field K] [Algebra L' K] [CharZero L'] (l : ℕ), l.Prime →
    ∀ (F M : IntermediateField L' K) (O : ValuationSubring K), F ≤ M →
    IsDiscreteValuationRing (O.comap (algebraMap F K)) →
    HenselianLocalRing (O.comap (algebraMap F K)) → ¬ l ∣ IntermediateField.relfinrank F M →
    (l : K) ∈ O → (l : K)⁻¹ ∉ O →
    ∃ (h : F[X]) (ω ϖ w : K) (π : F) (e : ℕ), h.Monic ∧ (∀ i, ((h.coeff i : F) : K) ∈ O) ∧
      ω ∈ O ∧ aeval ω h = 0 ∧ aeval ω (derivative h) ≠ 0 ∧ (aeval ω (derivative h))⁻¹ ∈ O ∧
      (π : K) ∈ O ∧ π ≠ 0 ∧ ϖ ∈ O ∧ ¬ l ∣ e ∧ ϖ ^ e = π * w ∧ w⁻¹ ∈ O ∧
      w ∈ Subring.closure (rangeComap F O ∪ {ω}) ∧
      ∀ u ∈ M, u ∈ O → u ∈ Subring.closure (rangeComap F O ∪ {ω, ϖ})

def ArithmeticAbelianHeightsCondition_96 : Prop :=
  IsAlgebraicValuationSubringCondition → CharZeroIntermediateFieldCondition_24 → CharZeroIntermediateFieldCondition_37 →
    CharZeroPrimeCondition_12

def ArithmeticAbelianHeightsCondition_429 : Prop := CharZeroPrimeCondition_12 → CharZeroPrimeCondition_9

section Helpers

variable {L' K : Type} [Field L'] [Field K] [Algebra L' K]

private theorem mulEqAdd_160 (D : Derivation L' K K) {x z : K} (hx : x ≠ 0)
    (hz : z ≠ 0) : (x * z)⁻¹ * D (x * z) = x⁻¹ * D x + z⁻¹ * D z := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_inv]
  field_simp
  ring

private theorem powEqMul_113 (D : Derivation L' K K) {x : K} (hx : x ≠ 0) (n : ℕ) :
    (x ^ n)⁻¹ * D (x ^ n) = n * (x⁻¹ * D x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, mulEqAdd_160 D (pow_ne_zero n hx) hx, ih]
    push_cast
    ring

private theorem valuationLtOne_196 (O : ValuationSubring K) {x : K} (hx : x ≠ 0)
    (h : x⁻¹ ∉ O) : O.valuation x < 1 := by
  rw [← O.valuation_le_one_iff, map_inv₀, not_le] at h
  have hpos : 0 < O.valuation x := by
    rw [zero_lt_iff]
    exact (Valuation.ne_zero_iff _).2 hx
  exact (one_lt_inv₀ hpos).1 h

private theorem oMembership_41 (O : ValuationSubring K) {l k : ℕ} (hl : l.Prime)
    (relfinrankInProof_2 : (l : K)⁻¹ ∉ O) (hk : ¬ l ∣ k) : (k : K)⁻¹ ∈ O := by
  have hAlgebraMapNeZero : (l : K) ≠ 0 := by
    rintro h
    rw [h, inv_zero] at relfinrankInProof_2
    exact relfinrankInProof_2 O.zero_mem
  by_contra hValuationIdentity_9
  have hk0Impl : (k : K) ≠ 0 := by
    rintro h
    rw [h, inv_zero] at hValuationIdentity_9
    exact hValuationIdentity_9 O.zero_mem
  have hvl := valuationLtOne_196 O hAlgebraMapNeZero relfinrankInProof_2
  have zMod_270 := valuationLtOne_196 O hk0Impl hValuationIdentity_9
  have hcop : IsCoprime (k : ℤ) (l : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_natCast_natCast]
    exact Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hl).2 hk)
  obtain ⟨a, b, hab⟩ := hcop
  have hK : (a : K) * k + (b : K) * l = 1 := by
    exact_mod_cast congrArg (fun z : ℤ => (z : K)) hab
  have hva : O.valuation (a : K) ≤ 1 := (O.valuation_le_one_iff _).2 (intCast_mem O a)
  have hvb : O.valuation (b : K) ≤ 1 := (O.valuation_le_one_iff _).2 (intCast_mem O b)
  have h1 : O.valuation ((a : K) * k) < 1 := by
    rw [map_mul]
    calc O.valuation (a : K) * O.valuation (k : K) ≤ 1 * O.valuation (k : K) :=
          mul_le_mul' hva le_rfl
      _ < 1 := by rwa [one_mul]
  have h2 : O.valuation ((b : K) * l) < 1 := by
    rw [map_mul]
    calc O.valuation (b : K) * O.valuation (l : K) ≤ 1 * O.valuation (l : K) :=
          mul_le_mul' hvb le_rfl
      _ < 1 := by rwa [one_mul]
  have h3 := Valuation.map_add_lt O.valuation h1 h2
  rw [hK, map_one] at h3
  exact lt_irrefl _ h3

private theorem evalEqDerivative_3 (D : Derivation L' K K) (x : K) (p : K[X]) :
    D (p.eval x) = (p.sum fun n a => D a * x ^ n) + (derivative p).eval x * D x := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [eval_add, map_add, hp, hq, derivative_add, eval_add,
      Polynomial.sum_add_index _ _ _ (fun n => by simp) (fun n a b => by rw [map_add, add_mul])]
    ring
  | monomial n a =>
    rw [eval_monomial, derivative_monomial, eval_monomial,
      Polynomial.sum_monomial_index _ _ (by simp), Derivation.leibniz, Derivation.leibniz_pow,
      smul_eq_mul, smul_eq_mul, nsmul_eq_mul, smul_eq_mul]
    ring

private theorem xMemMul_2 (O : ValuationSubring K) (D : Derivation L' K K)
    (t : K) {G : Set K} (hG : ∀ g ∈ G, g ∈ O ∧ t * D g ∈ O) {x : K}
    (hx : x ∈ Subring.closure G) : x ∈ O ∧ t * D x ∈ O := by
  induction hx using Subring.closure_induction with
  | mem x hx => exact hG x hx
  | zero => exact ⟨O.zero_mem, by rw [map_zero, mul_zero]; exact O.zero_mem⟩
  | one => exact ⟨O.one_mem, by rw [Derivation.map_one_eq_zero, mul_zero]; exact O.zero_mem⟩
  | add x y _ _ hx hy =>
    refine ⟨O.add_mem _ _ hx.1 hy.1, ?_⟩
    rw [map_add, mul_add]
    exact O.add_mem _ _ hx.2 hy.2
  | neg x _ hx =>
    refine ⟨O.neg_mem _ hx.1, ?_⟩
    rw [map_neg, mul_neg]
    exact O.neg_mem _ hx.2
  | mul x y _ _ hx hy =>
    refine ⟨O.mul_mem _ _ hx.1 hy.1, ?_⟩
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      show t * (x * D y + y * D x) = x * (t * D y) + y * (t * D x) by ring]
    exact O.add_mem _ _ (O.mul_mem _ _ hx.1 hy.2) (O.mul_mem _ _ hy.1 hx.2)

private theorem aMemMul_2 (F : IntermediateField L' K) (O : ValuationSubring K)
    (D : Derivation L' K K) (t : K) (hF : ArithmeticAbelianHeightsCondition_106 O D F t) {a : K}
    (ha : a ∈ rangeComap F O) : a ∈ O ∧ t * D a ∈ O := by
  obtain ⟨b, rfl⟩ := ha
  dsimp only
  have hbO : ((b : F) : K) ∈ O := b.2
  refine ⟨hbO, ?_⟩
  by_cases hb0Impl : ((b : F) : K) = 0
  · rw [hb0Impl, map_zero, mul_zero]
    exact O.zero_mem
  · have h := hF _ (b : F).2 hb0Impl
    rw [show t * D ((b : F) : K) = ((b : F) : K) * (t * (((b : F) : K)⁻¹ * D ((b : F) : K))) by
      field_simp]
    exact O.mul_mem _ _ hbO h

private theorem mulMemO_5 (F : IntermediateField L' K) (O : ValuationSubring K)
    (D : Derivation L' K K) (t : K) (hF : ArithmeticAbelianHeightsCondition_106 O D F t) (h : F[X])
    (hh : ∀ i, ((h.coeff i : F) : K) ∈ O) {ω : K} (hω : ω ∈ O) (oneLeExpExp : aeval ω h = 0)
    (hd0Impl : aeval ω (derivative h) ≠ 0) (aevalDerivative_7 : (aeval ω (derivative h))⁻¹ ∈ O) :
    t * D ω ∈ O := by
  set p : K[X] := h.map (algebraMap F K) with hp
  have logHeightLeFinrank : ∀ q : F[X], aeval ω q = (q.map (algebraMap F K)).eval ω := fun q => by
    rw [aeval_def, eval₂_eq_eval_map]
  have hcoeff : ∀ i, t * D (p.coeff i) ∈ O := fun i => by
    rw [hp, coeff_map]
    exact (aMemMul_2 F O D t hF ⟨⟨h.coeff i, hh i⟩, rfl⟩).2
  have hD := evalEqDerivative_3 D ω p
  rw [← logHeightLeFinrank, oneLeExpExp, map_zero, hp, derivative_map, ← logHeightLeFinrank] at hD
  have hsum : t * (p.sum fun n a => D a * ω ^ n) ∈ O := by
    rw [Polynomial.sum, Finset.mul_sum]
    exact O.sum_mem fun i _ => by
      rw [← mul_assoc]
      exact O.mul_mem _ _ (hcoeff i) (O.pow_mem hω i)
  rw [hp] at hsum
  set d := aeval ω (derivative h) with hd
  set S := (h.map (algebraMap F K)).sum fun n a => D a * ω ^ n with hS
  have hdω : d * D ω = -S := by linear_combination -hD
  have key : t * D ω = -(d⁻¹ * (t * S)) := by
    calc t * D ω = d⁻¹ * (t * (d * D ω)) := by
          rw [mul_left_comm t d, ← mul_assoc, inv_mul_cancel₀ hd0Impl, one_mul]
      _ = -(d⁻¹ * (t * S)) := by rw [hdω]; ring
  rw [key]
  exact O.neg_mem _ (O.mul_mem _ _ aevalDerivative_7 hsum)

end Helpers

theorem hOMembership_2 : ArithmeticAbelianHeightsCondition_429 := by
  intro hP L' K _ _ _ _ l c hl F M O hFLeM_2 isDiscreteValuationRingComap_4 henselianLocalRingComap hdegImpl hValuationEqBy_7 relfinrankInProof_2 D hDF hclosedInProof_2 hF u huM hUMemO _
  obtain ⟨h, ω, ϖ, w, π, e, _, hh, hAddIdentity_23, oneLeExpExp, hd0Impl, aevalDerivative_7, hOMembership, hValueNeZero, hWithZeroIdentity_5, he, hϖ, hwO, hw, hM⟩ :=
    hP L' K l hl F M O hFLeM_2 isDiscreteValuationRingComap_4 henselianLocalRingComap hdegImpl hValuationEqBy_7 relfinrankInProof_2
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap L' K).injective
  set t : K := (l : K) ^ c
  have hA : ∀ a ∈ rangeComap F O, a ∈ O ∧ t * D a ∈ O :=
    fun a ha => aMemMul_2 F O D t hF ha
  have hAlgebraMapIdentity_84 := mulMemO_5 F O D t hF h hh hAddIdentity_23 oneLeExpExp hd0Impl aevalDerivative_7
  have hG1Impl : ∀ g ∈ rangeComap F O ∪ {ω}, g ∈ O ∧ t * D g ∈ O := by
    rintro g (hg | hg)
    · exact hA _ hg
    · rw [Set.mem_singleton_iff.1 hg]
      exact ⟨hAddIdentity_23, hAlgebraMapIdentity_84⟩
  have hDerivativeEqPos := xMemMul_2 O D t hG1Impl hw
  have hMulEqBy_212 : t * D ϖ ∈ O := by
    by_cases hValueNeZero_16 : ϖ = 0
    · rw [hValueNeZero_16, map_zero, mul_zero]
      exact O.zero_mem
    have he0 : e ≠ 0 := by
      rintro rfl
      exact he (dvd_zero l)
    have hK0Membership : (π : K) ≠ 0 := fun h0 => hValueNeZero (Subtype.val_injective h0)
    have hw0 : w ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hϖ
      exact pow_ne_zero e hValueNeZero_16 hϖ
    have hsum : (e : K) * (ϖ⁻¹ * D ϖ) = (π : K)⁻¹ * D π + w⁻¹ * D w := by
      rw [← powEqMul_113 D hValueNeZero_16, hϖ, mulEqAdd_160 D hK0Membership hw0]
    have hOMembership_5 : (e : K)⁻¹ ∈ O := oMembership_41 O hl relfinrankInProof_2 he
    have hELeK : (e : K) ≠ 0 := Nat.cast_ne_zero.2 he0
    have key : t * D ϖ = ϖ * ((e : K)⁻¹ * (t * ((π : K)⁻¹ * D π) + w⁻¹ * (t * D w))) := by
      rw [mul_left_comm w⁻¹, ← mul_add, ← hsum]
      field_simp
    rw [key]
    exact O.mul_mem _ _ hWithZeroIdentity_5 (O.mul_mem _ _ hOMembership_5 (O.add_mem _ _ (hF _ π.2 hK0Membership)
      (O.mul_mem _ _ hwO hDerivativeEqPos.2)))
  have hG2Impl : ∀ g ∈ rangeComap F O ∪ {ω, ϖ}, g ∈ O ∧ t * D g ∈ O := by
    rintro g (hg | hg | hg)
    · exact hA _ hg
    · rw [hg]
      exact ⟨hAddIdentity_23, hAlgebraMapIdentity_84⟩
    · rw [Set.mem_singleton_iff.1 hg]
      exact ⟨hWithZeroIdentity_5, hMulEqBy_212⟩
  exact (xMemMul_2 O D t hG2Impl (hM u huM hUMemO)).2

end Arithmetic.AbelianHeights
