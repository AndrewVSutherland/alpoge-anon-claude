module
public import P.SmallPlaneModels.DifferentialsAndResidues.Submodule
public import P.SmallPlaneModels.ChartEquations.MulLeftWithZero

@[expose] public section

noncomputable section

namespace Arithmetic.CurveReduction

open AlgebraicFunctionFields.V FunctionFieldDifferentials IntermediateField Module Polynomial

variable {k L : Type} [Field k] [Field L] [Algebra k L]

variable (k) in
def subalgebraInProof_27 (t : L) : Subalgebra k L where
  carrier := {f | ∀ P : valuationSubringInProof k L, P.1 t ≤ 1 → P.1 f ≤ 1}
  add_mem' hf hg P hP := Valuation.map_add_le _ (hf P hP) (hg P hP)
  mul_mem' hf hg P hP := by rw [map_mul]; exact mul_le_one' (hf P hP) (hg P hP)
  algebraMap_mem' a P _ := by
    rcases eq_or_ne a 0 with rfl | h
    · simp
    · exact (P.2.2 a h).le

theorem redBound_3 {t f : L} : f ∈ subalgebraInProof_27 k t ↔ ∀ P : valuationSubringInProof k L, P.1 t ≤ 1 → P.1 f ≤ 1 := Iff.rfl

variable [IsAlgClosed k] [submoduleInProof_4 k L]

theorem maxIdentity_58 (t : L) (P : valuationSubringInProof k L) : (natDegreeBound k t)⁻ P = max (-P.valuationIdentity t) 0 := by
  rw [negPart_def, Finsupp.sup_apply, Finsupp.neg_apply, valuationIdentityIdentity_3]
  rfl

omit [IsAlgClosed k] [submoduleInProof_4 k L] in
private theorem orderIdentity {t : L} (P : valuationSubringInProof k L) : P.valuationIdentity t⁻¹ = -P.valuationIdentity t := by
  rw [← zpow_neg_one, P.valuationIdentityIdentity]
  ring

private theorem mulNonneg_17 (m : ℕ) (a b : ℤ) :
    -(m * max (-a) 0) ≤ b ↔ (0 ≤ a → 0 ≤ b) ∧ (0 ≤ -a → 0 ≤ b - m * a) := by
  have hm : (0 : ℤ) ≤ m := Nat.cast_nonneg m
  rcases le_or_gt 0 a with h | h
  · rw [max_eq_right (by omega)]
    constructor
    · intro H
      refine ⟨fun _ => by linarith, fun h' => ?_⟩
      obtain rfl : a = 0 := by omega
      linarith
    · intro H
      have := H.1 h
      linarith
  · rw [max_eq_left (by omega)]
    constructor
    · intro H
      exact ⟨fun h' => absurd h' (by omega), fun _ => by linarith⟩
    · intro H
      have := H.2 (by omega)
      linarith

theorem fNeValuationIdentity {D : Dv k L} (hD : 2 * (genusImpl k L : ℤ) ≤ D.degree) (S : Finset (valuationSubringInProof k L)) :
    ∃ f ∈ pImpl D, f ≠ 0 ∧ ∀ P ∈ S, P.valuationIdentity f = -D P := by
  classical
  obtain ⟨P₀⟩ := (inferInstance : Nonempty (valuationSubringInProof k L))
  have hdrop (P : valuationSubringInProof k L) : ¬pImpl D ≤ pImpl (D - mvPolynomialEqAeval P) := fun hle => by
    have e := canonicalHeightsEqDegree (D := D) (by omega)
    have e' := canonicalHeightsEqDegree (D := D - mvPolynomialEqAeval P) (by rw [map_sub, Finsupp.degree_single]; omega)
    have hm : canonicalHeights_2 D ≤ canonicalHeights_2 (D - mvPolynomialEqAeval P) := Submodule.finrank_mono hle
    rw [map_sub, Finsupp.degree_single] at e'
    omega
  obtain ⟨f, hf, hS⟩ := withZeroIdentity_4 le_rfl (insert P₀ S) fun P _ => hdrop P
  refine ⟨f, hf, fun h => ?_, fun P hP => valuationIdentityIdentity_10 (hS P (Finset.mem_insert_of_mem hP))⟩
  have := hS P₀ (Finset.mem_insert_self _ _)
  rw [h, map_zero] at this
  exact WithZero.exp_ne_zero this.symm

theorem degreePos {t : L} (ht : Transcendental k t) : 0 < (natDegreeBound k t)⁻.degree := by
  have := finiteDimensionalInProof ht
  rw [degreeEqFinrank ht]
  exact_mod_cast Module.finrank_pos

theorem iffMaxIdentityMaxEqRightIff {t : L} {P : valuationSubringInProof k L} : (natDegreeBound k t)⁻ P = 0 ↔ P.1 t ≤ 1 := by
  rw [maxIdentity_58, max_eq_right_iff, neg_nonpos, P.vAddIffValuation]

theorem tMembership_11 (t : L) : t ∈ pImpl (natDegreeBound k t)⁻ := by
  rcases eq_or_ne t 0 with rfl | t0
  · exact zero_mem _
  refine (addIff_4 t0).2 ?_
  rw [← eq_add_of_sub_eq (posPart_sub_negPart (natDegreeBound k t))]
  exact posPart_nonneg _

theorem subalgebraIff_5 {t f : L} :
    f ∈ subalgebraInProof_27 k t ↔ ∃ m₀ : ℕ, ∀ m ≥ m₀, f ∈ pImpl (m • (natDegreeBound k t)⁻) := by
  constructor
  · intro hf
    rcases eq_or_ne f 0 with rfl | pairIdentity
    · exact ⟨0, fun _ _ => zero_mem _⟩
    refine ⟨∑ P ∈ (natDegreeBound k t)⁻.support, (-P.valuationIdentity f).toNat, fun m hm => (valuationIdentityIff_3 pairIdentity).2 fun P => ?_⟩
    rw [Finsupp.smul_apply, nsmul_eq_mul, maxIdentity_58]
    by_cases hP : P.1 t ≤ 1
    · have h1 := (P.vAddIffValuation f).2 (hf P hP)
      have h2 := (P.vAddIffValuation t).2 hP
      rw [max_eq_right (by omega), mul_zero, neg_zero]
      exact h1
    · have hs : P ∈ (natDegreeBound k t)⁻.support := by
        rw [Finsupp.mem_support_iff, Ne, iffMaxIdentityMaxEqRightIff]
        exact hP
      have h1 := Finset.single_le_sum (f := fun P : valuationSubringInProof k L => (-P.valuationIdentity f).toNat)
        (fun _ _ => Nat.zero_le _) hs
      have h2 : P.valuationIdentity t < 0 := not_le.1 fun h => hP ((P.vAddIffValuation t).1 h)
      have h3 : ((-P.valuationIdentity f).toNat : ℤ) ≤ m := by exact_mod_cast h1.trans hm
      have h4 := Int.self_le_toNat (-P.valuationIdentity f)
      rw [max_eq_left (by omega)]
      nlinarith
  · rintro ⟨m₀, h⟩ P hP
    have := withZeroIff.1 (h m₀ le_rfl) P
    rwa [Finsupp.smul_apply, iffMaxIdentityMaxEqRightIff.2 hP, smul_zero, WithZero.exp_zero] at this

theorem subalgebraIff_2 {t f : L} (ht : t ≠ 0) (m : ℕ) :
    f ∈ pImpl (m • (natDegreeBound k t)⁻) ↔ f ∈ subalgebraInProof_27 k t ∧ f * t⁻¹ ^ m ∈ subalgebraInProof_27 k t⁻¹ := by
  rcases eq_or_ne f 0 with rfl | pairIdentity
  · simp only [zero_mem, zero_mul, and_self]
  have hu : t⁻¹ ^ m ≠ 0 := pow_ne_zero _ (inv_ne_zero ht)
  have hordImpl (P : valuationSubringInProof k L) : P.valuationIdentity (f * t⁻¹ ^ m) = P.valuationIdentity f - m * P.valuationIdentity t := by
    rw [P.orderIdentity_2 pairIdentity hu, inv_pow, ← zpow_natCast, ← zpow_neg, P.valuationIdentityIdentity]
    ring
  simp only [valuationIdentityIff_3 pairIdentity, redBound_3, ← valuationSubringInProof.vAddIffValuation, orderIdentity, hordImpl, Finsupp.smul_apply,
    nsmul_eq_mul, maxIdentity_58, ← forall_and]
  exact forall_congr' fun P => mulNonneg_17 m _ _

theorem valuationIdentityIdentity_16 {t : L} (ht : Transcendental k t) {Q : valuationSubringInProof k L} (hQ : Q.1 t ≤ 1) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ S : Finset (valuationSubringInProof k L), ∃ b ∈ pImpl (m • (natDegreeBound k t)⁻), b ≠ 0 ∧ Q.valuationIdentity b = 1 ∧
      ∀ Q' ∈ S, Q' ≠ Q → Q'.valuationIdentity b = -(m • (natDegreeBound k t)⁻) Q' := by
  classical
  refine ⟨2 * genusImpl k L + 1, fun m hm S => ?_⟩
  have hH : 0 < (natDegreeBound k t)⁻.degree := degreePos ht
  have hAevalGtElim : (natDegreeBound k t)⁻ Q = 0 := iffMaxIdentityMaxEqRightIff.2 hQ
  have hm' : 2 * (genusImpl k L : ℤ) + 1 ≤ m := by exact_mod_cast hm
  obtain ⟨f, hf, pairIdentity, hS⟩ := fNeValuationIdentity (D := m • (natDegreeBound k t)⁻ - mvPolynomialEqAeval Q)
    (by rw [map_sub, map_nsmul, Finsupp.degree_single, nsmul_eq_mul]; nlinarith) (insert Q S)
  refine ⟨f, withZeroExpLeExpLe (sub_le_self _ (Finsupp.single_nonneg.2 zero_le_one)) hf, pairIdentity, ?_,
    fun Q' hQ' hNeInProof => ?_⟩
  · rw [hS Q (Finset.mem_insert_self _ _), Finsupp.sub_apply, Finsupp.smul_apply, hAevalGtElim, smul_zero,
      Finsupp.single_eq_same]
    norm_num
  · rw [hS Q' (Finset.mem_insert_of_mem hQ'), Finsupp.sub_apply, Finsupp.single_eq_of_ne hNeInProof,
      sub_zero]

end Arithmetic.CurveReduction
