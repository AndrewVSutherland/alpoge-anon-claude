import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply
import P.EffectiveFunctionFields.DivisorialForms.BoundedDegree
import P.EffectiveFunctionFields.DivisorialForms.DegreeOfLeE
import P.EffectiveFunctionFields.DivisorialForms.TraceMemAdjoin
import P.EffectiveFunctionFields.DivisorialForms.IntermediateFieldIdentity
import P.EffectiveFunctionFields.DivisorialForms.SystemValuation

noncomputable section

namespace Arithmetic.MilnorWood.Cone

open MvPolynomial Module Arithmetic.V Arithmetic.V.EffectiveForm TupleHeightInequality
open MvPolynomial Module Arithmetic.V Arithmetic.V.EffectiveForm TupleHeightInequality

namespace unfoldENNReal_5

variable {K : Type} [Field K] [CharZero K]

theorem mvPolynomialEqPolynomial {R : Type} [CommRing R] {m : ℕ} (c : MvPolynomial (Fin m) R) :
    finSuccEquiv R m (rename Fin.succ c) = Polynomial.C c := by
  induction c using MvPolynomial.induction_on with
  | C a =>
    rw [rename_C, ← MvPolynomial.algebraMap_eq, AlgEquiv.commutes, Polynomial.algebraMap_apply]
    rfl
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | mul_X p i hp => rw [map_mul, map_mul, hp, rename_X, finSuccEquiv_X_succ, map_mul]

theorem mvPowerSeriesIdentity {R : Type} [CommRing R] {m : ℕ} (P : MvPolynomial (Fin (m + 1)) R) :
    ∃ r, P = rename Fin.succ ((finSuccEquiv R m P).coeff 0) + X 0 * r := by
  obtain ⟨q, hq⟩ := Polynomial.X_dvd_sub_C (p := finSuccEquiv R m P)
  refine ⟨(finSuccEquiv R m).symm q, ?_⟩
  apply (finSuccEquiv R m).injective
  rw [map_add, map_mul, finSuccEquiv_X_zero, AlgEquiv.apply_symm_apply, mvPolynomialEqPolynomial]
  linear_combination hq

theorem aevalNeZero_5 {R : Type} [CommRing R] {m : ℕ} (c : MvPolynomial (Fin (m + 1)) R)
    (h : ¬ X 0 ∣ c) : (finSuccEquiv R m c).coeff 0 ≠ 0 := by
  intro h0
  obtain ⟨q, hq⟩ := Polynomial.X_dvd_iff.mpr h0
  apply h
  refine ⟨(finSuccEquiv R m).symm q, (finSuccEquiv R m).injective ?_⟩
  rw [map_mul, finSuccEquiv_X_zero, AlgEquiv.apply_symm_apply, hq]

omit [CharZero K] in
theorem aevalMemAdjoin {R : Type} [CommRing R] [Algebra R K] (O : ValuationSubring K) {ι : Type}
    (z : ι → K) (hR : ∀ a : R, algebraMap R K a ∈ O) (hz : ∀ i, z i ∈ O)
    (r : MvPolynomial ι R) : aeval z r ∈ O := by
  induction r using MvPolynomial.induction_on with
  | C a => rw [aeval_C]; exact hR a
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp => rw [map_mul, aeval_X]; exact mul_mem hp (hz i)

omit [CharZero K] in
theorem oneIdentity_162 {R : Type} [CommRing R] [Algebra R K] (O : ValuationSubring K) {m : ℕ}
    (π : K) (w : Fin m → K) (hR : ∀ a : R, algebraMap R K a ∈ O) (hπ : O.valuation π < 1)
    (hOMembership : π ∈ O) (hwO : ∀ i, w i ∈ O)
    (hw : ∀ c : MvPolynomial (Fin m) R, c ≠ 0 → O.valuation (aeval w c) = 1)
    (P : MvPolynomial (Fin (m + 1)) R) (hP : (finSuccEquiv R m P).coeff 0 ≠ 0) :
    O.valuation (aeval (Fin.cons π w : Fin (m + 1) → K) P) = 1 := by
  have hzO : ∀ i, (Fin.cons π w : Fin (m + 1) → K) i ∈ O := fun i =>
    Fin.cases (motive := fun i => (Fin.cons π w : Fin (m + 1) → K) i ∈ O)
      (by simpa using hOMembership) (fun j => by simpa using hwO j) i
  obtain ⟨r, hr⟩ := mvPowerSeriesIdentity P
  have hIsIntegralEqPolynomial := aevalMemAdjoin O _ hR hzO r
  have hcomp : (Fin.cons π w : Fin (m + 1) → K) ∘ Fin.succ = w :=
    funext fun i => Fin.cons_succ _ _ _
  have h1 := hw _ hP
  rw [hr, map_add, map_mul, aeval_rename, hcomp, aeval_X, Fin.cons_zero,
    Valuation.map_add_eq_of_lt_left, h1]
  rw [h1, map_mul]
  calc O.valuation π * O.valuation (aeval (Fin.cons π w : Fin (m + 1) → K) r)
      ≤ O.valuation π := mul_le_of_le_one_right' ((O.valuation_le_one_iff _).mpr hIsIntegralEqPolynomial)
    _ < 1 := hπ

theorem pEqZero (O : ValuationSubring K) {m : ℕ} (π : K) (w : Fin m → K)
    (hq : ∀ a : ℚ, algebraMap ℚ K a ∈ O) (hValueNeZero : π ≠ 0) (hπ : O.valuation π < 1) (hOMembership : π ∈ O)
    (hwO : ∀ i, w i ∈ O)
    (hw : ∀ P : MvPolynomial (Fin m) ℚ, P ≠ 0 → O.valuation (aeval w P) = 1) :
    AlgebraicIndependent ℚ (Fin.cons π w : Fin (m + 1) → K) := by
  rw [algebraicIndependent_iff]
  intro P hP
  by_contra hNeInProof
  have hp : finSuccEquiv ℚ m P ≠ 0 := fun h => hNeInProof ((finSuccEquiv ℚ m).injective (by
    rw [h, map_zero]))
  obtain ⟨q, hpq, hq'⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd _ hp 0
  simp only [map_zero, sub_zero] at hpq hq'
  have hP' : P = X 0 ^ Polynomial.rootMultiplicity 0 (finSuccEquiv ℚ m P) *
      (finSuccEquiv ℚ m).symm q := by
    apply (finSuccEquiv ℚ m).injective
    rw [map_mul, map_pow, finSuccEquiv_X_zero, AlgEquiv.apply_symm_apply]
    exact hpq
  have hu := oneIdentity_162 (R := ℚ) O π w hq hπ hOMembership hwO hw ((finSuccEquiv ℚ m).symm q)
    (by rw [AlgEquiv.apply_symm_apply]; exact fun h => hq' (Polynomial.X_dvd_iff.mpr h))
  rw [hP', map_mul, map_pow, aeval_X, Fin.cons_zero] at hP
  rcases mul_eq_zero.mp hP with h | h
  · exact hValueNeZero (pow_eq_zero_iff'.mp h).1
  · rw [h, map_zero] at hu
    exact zero_ne_one hu

theorem rangeEqIdeal (finSuccEquivInProof : CharZeroValuationSubringCondition_10) (hDD : DerivationCharZeroTheory.CharZeroIntermediateFieldCondition_5) {m : ℕ}
    (τ : Fin (m + 1) → K) (hb : IsTranscendenceBasis ℚ τ) (O : ValuationSubring K)
    (hdivImpl : IsDivisorialImpl (m + 1) O) (π : K) (hValueNeZero : π ≠ 0) (hπ : O.valuation π < 1)
    (hOMembership_9 : ∀ x, O.valuation x < 1 → x / π ∈ O) :
    (∃ (E : Fin (m + 1) → Derivation ℚ K K) (u : Fin (m + 1) → K), eNNReal_2 E u = 1 ∧
      ∀ j x, E j x / x ∈ O) ∧
    ∃ (E : Fin (m + 1) → Derivation ℚ K K) (u : Fin (m + 1) → K), eNNReal_2 E u = 1 ∧
      (∀ i, O.valuation (u i) = 1) ∧ ∀ j, ∀ x ∈ O, E j x ∈ O := by
  obtain ⟨hq, -, w, hwO, hw⟩ := hdivImpl
  have hOMembership : π ∈ O := (O.valuation_le_one_iff π).mp hπ.le
  set z : Fin (m + 1) → K := Fin.cons π w with hz
  have hzO : ∀ i, z i ∈ O := fun i =>
    Fin.cases (motive := fun i => z i ∈ O) (by simpa [hz] using hOMembership)
      (fun j => by simpa [hz] using hwO j) i
  have hind : AlgebraicIndependent ℚ z := pEqZero O π w hq hValueNeZero hπ hOMembership hwO hw
  have hbasis : IsTranscendenceBasis ℚ z :=
    hind.isTranscendenceBasis_of_lift_trdeg_le_of_finite hb.lift_cardinalMk_eq_trdeg.symm.le
  have : Algebra.IsIntegral ℚ (⊥ : IntermediateField ℚ K) := Algebra.IsIntegral.of_finite ℚ _
  have hIsTranscendenceBasisEqBy : IsTranscendenceBasis (⊥ : IntermediateField ℚ K) z :=
    (Algebra.IsIntegral.isTranscendenceBasis_iff ℚ _).mp hbasis
  obtain ⟨D', -, hSpanGtWithLp⟩ := hDD K ⊥ (Fin (m + 1)) z hIsTranscendenceBasisEqBy
  have hZImpl : ∀ a : ℤ, algebraMap ℤ K a ∈ O := fun a => by
    rw [eq_intCast]; exact intCast_mem O a
  have complexInProof_13 : ∀ c : MvPolynomial (Fin m) ℤ, c ≠ 0 → O.valuation (aeval w c) = 1 := fun c hc => by
    have h := hw (map (algebraMap ℤ ℚ) c) (fun h => hc (map_injective _
      (algebraMap ℤ ℚ).injective_int (by rw [h, map_zero])))
    rwa [aeval_map_algebraMap] at h
  have ltIffLeAndNe : ArithmeticCondition_46 O z 0 := fun h =>
    ⟨⟨fun a => by have h' := hq a; rwa [eq_ratCast] at h', hzO⟩, by simpa [hz] using hπ,
      fun c _ hc => oneIdentity_162 (R := ℤ) O π w hZImpl hπ hOMembership hwO complexInProof_13 c (aevalNeZero_5 c hc)⟩
  have differentiableOnEqExp := finSuccEquivInProof K O (m + 1) z D' 0 hbasis hSpanGtWithLp ltIffLeAndNe
  have hz0Impl : ∀ i, z i ≠ 0 := by
    intro i
    refine Fin.cases (motive := fun i => z i ≠ 0) ?_ (fun j => ?_) i
    · simpa [hz] using hValueNeZero
    · have hNeInProof : (X j : MvPolynomial (Fin m) ℚ) ≠ 0 := X_ne_zero j
      have h := hw _ hNeInProof
      rw [aeval_X] at h
      intro h0
      rw [hz, Fin.cons_succ] at h0
      rw [h0, map_zero] at h
      exact zero_ne_one h
  have minimalPeriodInProof : ∀ i, O.valuation (1 + z i) = 1 := by
    intro i
    refine Fin.cases (motive := fun i => O.valuation (1 + z i) = 1) ?_ (fun j => ?_) i
    · rw [hz, Fin.cons_zero, Valuation.map_add_eq_of_lt_left _ (by rwa [map_one]), map_one]
    · have hNeInProof : (X j + 1 : MvPolynomial (Fin m) ℚ) ≠ 0 := fun h => by
        simpa using congrArg (MvPolynomial.eval (0 : Fin m → ℚ)) h
      have h := hw _ hNeInProof
      rw [map_add, aeval_X, map_one] at h
      rw [hz, Fin.cons_succ, add_comm]
      exact h
  have hD0 : ∀ y, O.valuation y = 1 → D' 0 y ∈ O := by
    intro y hy
    have hy0 : y ≠ 0 := fun h => by rw [h, map_zero] at hy; exact zero_ne_one hy
    have h2 := hOMembership_9 _ ((differentiableOnEqExp y).1.2 trivial hy)
    have e : (z 0 • D' 0) y / y / π * y = D' 0 y := by
      rw [Derivation.smul_apply, smul_eq_mul]
      simp only [hz, Fin.cons_zero]
      field_simp
    rw [← e]
    exact mul_mem h2 ((O.valuation_le_one_iff y).mp hy.le)
  have hDmem : ∀ j, ∀ x ∈ O, D' j x ∈ O := by
    intro j x hx
    by_cases hj : j = 0
    · subst hj
      by_cases hxu : O.valuation x = 1
      · exact hD0 x hxu
      · have hlt : O.valuation x < 1 := lt_of_le_of_ne ((O.valuation_le_one_iff x).mpr hx) hxu
        have h1 : O.valuation (1 + x) = 1 := by
          rw [Valuation.map_add_eq_of_lt_left _ (by rwa [map_one]), map_one]
        have h2 := hD0 _ h1
        rwa [map_add, Derivation.map_one_eq_zero, zero_add] at h2
    · by_cases hx0 : x = 0
      · rw [hx0, map_zero]; exact zero_mem O
      · have h := ((differentiableOnEqExp x).2 j hj).1
        rw [O.valuation_le_one_iff] at h
        rw [← div_mul_cancel₀ (D' j x) hx0]
        exact mul_mem h hx
  refine ⟨⟨fun j => z j • D' j, z, ?_, fun j x => ?_⟩,
    ⟨fun j => (1 + z j) • D' j, fun i => 1 + z i, ?_, minimalPeriodInProof, fun j x hx => ?_⟩⟩
  · unfold eNNReal_2
    have e : (Matrix.of fun a i => (z a • D' a) (z i) / z i) = 1 := by
      ext a i
      simp only [Matrix.of_apply, Derivation.smul_apply, smul_eq_mul, hSpanGtWithLp, Matrix.one_apply]
      split_ifs with h
      · subst h; rw [mul_one, div_self (hz0Impl a)]
      · rw [mul_zero, zero_div]
    rw [e, Matrix.det_one]
  · by_cases hj : j = 0
    · subst hj
      exact (O.valuation_le_one_iff _).mp (differentiableOnEqExp x).1.1
    · have h := (O.valuation_le_one_iff _).mp ((differentiableOnEqExp x).2 j hj).1
      simp only [Derivation.smul_apply, smul_eq_mul, mul_div_assoc]
      exact mul_mem (hzO j) h
  · unfold eNNReal_2
    have e : (Matrix.of fun a i => ((1 + z a) • D' a) (1 + z i) / (1 + z i)) = 1 := by
      ext a i
      simp only [Matrix.of_apply, Derivation.smul_apply, smul_eq_mul, map_add,
        Derivation.map_one_eq_zero, zero_add, hSpanGtWithLp, Matrix.one_apply]
      split_ifs with h
      · subst h
        have h0 : (1 + z a) ≠ 0 := fun h0 => by
          have := minimalPeriodInProof a; rw [h0, map_zero] at this; exact zero_ne_one this
        rw [mul_one, div_self h0]
      · rw [mul_zero, zero_div]
    rw [e, Matrix.det_one]
  · simp only [Derivation.smul_apply, smul_eq_mul]
    exact mul_mem (add_mem (one_mem O) (hzO j)) (hDmem j x hx)

end unfoldENNReal_5

theorem unfoldENNReal_5 : SubmoduleConditionConeCondition_3 := by
  intro finSuccEquivInProof hDD hU n
  cases n with
  | zero =>
    intro X O _
    refine ⟨⟨fun i => i.elim0, fun i => i.elim0, ?_, fun j => j.elim0⟩,
      ⟨fun i => i.elim0, fun i => i.elim0, ?_, fun i => i.elim0, fun j => j.elim0⟩⟩ <;>
    · unfold eNNReal_2; exact Matrix.det_isEmpty
  | succ m =>
    intro X O hdivImpl
    obtain ⟨π, hValueNeZero, hπ, hOMembership_9⟩ := hU (m + 1) X O hdivImpl
    exact unfoldENNReal_5.rangeEqIdeal finSuccEquivInProof hDD X.τ X.basis O hdivImpl π hValueNeZero hπ hOMembership_9

end Arithmetic.MilnorWood.Cone
