import P.EffectiveAbelianVarieties.HermiteReduction.Factorial3
import P.EffectiveAbelianVarieties.ComputableUniformBounds.UnivIdentity
import P.EffectiveAbelianVarieties.ThetaNullHeights.ExponentIdentity

namespace ExplicitAbelianVarieties

open ThetaCharacteristics.K Matrix Complex Arithmetic.AbelianHeights Module

variable {g M : ℕ}

open Submodule in
private theorem finiteDimensionalLeProd {K ι : Type} [Field K] [Algebra K ℂ] [Fintype ι] {y : ι → ℂ} {n : ι → ℕ}
    (hn : ∀ i, 2 ≤ n i) (h : ∀ i, y i ^ n i ∈ span K (insert 1 (Set.range y))) :
    FiniteDimensional K (IntermediateField.adjoin K (Set.range y)) ∧
      finrank K (IntermediateField.adjoin K (Set.range y)) ≤ ∏ i, n i := by
  classical
  let W := span K (Set.range fun e : ∀ i, Fin (n i) => ∏ i, y i ^ (e i : ℕ))
  have mono : ∀ d (e : ι → ℕ), ∑ i, e i < d → ∏ i, y i ^ e i ∈ W := fun d => by
    induction d with
    | zero => simp
    | succ d ih =>
      intro e he
      by_cases! k : ∀ i, e i < n i
      · exact subset_span ⟨fun i => ⟨e i, k i⟩, rfl⟩
      obtain ⟨i, hi⟩ := k
      obtain ⟨e, rfl⟩ := exists_add_of_le (show Pi.single i (n i) ≤ e from fun j => by
        by_cases c : j = i <;> simp [c, hi])
      have single : ∀ j m, ∏ l, y l ^ (Pi.single j m + e : ι → ℕ) l = y j ^ m * ∏ l, y l ^ e l := fun j m => by
        simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib]
        simp [Pi.single_apply]
      have := hn i
      simp only [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single', Finset.mem_univ, ite_true] at he
      rw [single]
      refine (span_le (p := W.comap (LinearMap.mulRight K _))).2 ?_ (h i)
      rintro _ (rfl | ⟨j, rfl⟩)
      · simpa using ih e (by omega)
      · have := ih (Pi.single j 1 + e) (by simp [Finset.sum_add_distrib]; omega)
        rwa [single, pow_one] at this
  have le : (Algebra.adjoin K (Set.range y)).toSubmodule ≤ W := by
    rw [Algebra.adjoin_eq_span, span_le]
    intro x hx
    obtain ⟨e, rfl⟩ := Submonoid.mem_closure_range_iff_of_fintype.1 hx
    exact mono _ e (Nat.lt_succ_self _)
  have : FiniteDimensional K W := FiniteDimensional.span_of_finite K (Set.finite_range _)
  have fin := Submodule.finiteDimensional_of_le le
  rw [← IntermediateField.adjoin_toSubalgebra_of_isAlgebraic fun x hx => (IsIntegral.of_mem_of_fg _
    (Module.Finite.iff_fg.1 fin) x (Algebra.subset_adjoin hx)).isAlgebraic] at le fin
  exact ⟨fin, (finrank_mono le).trans ((finrank_range_le_card _).trans (by simp))⟩

private theorem intermediateFieldIdentity_70 {Ω : Matrix (Fin g) (Fin g) ℂ} (h : subringMvPolynomial Ω) (M₀ : M ≠ 0)
    (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    ∃ (n : ℤ) (r : toLexInProof (Fin g) M), intermediateFieldInProof Ω (nNeValuation M l) = ex (1 / M ^ 2) ^ n * intermediateFieldInProof_3 M Ω r := by
  have e : mvPolynomialEqAeval (0 : toLexInProof (Fin g) 1) = 0 := by ext <;> simp [mvPolynomialEqAeval]
  simpa [valuationIdentityEqIntermediate h, algebraicIndependentEqZero, e, sym, SpanBoundArithmeticActionCondition.oneIdentity] using valuationIdentityEqPow h M₀ (one_dvd M) l 0

private theorem powIdentity_1054 {k : ℕ} (N₀ : M * k ≠ 0) :
    ex (1 / M ^ 2) = ex (1 / (M * k : ℕ) ^ 2) ^ ((k : ℤ) ^ 2) := by
  have : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (left_ne_zero_of_mul N₀)
  have : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (right_ne_zero_of_mul N₀)
  rw [← mulEqPow_3]
  congr 1
  push_cast
  field_simp

private theorem sumIdentity_88 (b : toLexInProof (Fin g) M) :
    phaseInProof_2 b = ex (1 / M ^ 2) ^ (∑ i, (b.1 i : ℕ) * (b.2 i : ℕ)) := by
  rw [← zpow_natCast, ← mulEqPow_3, phaseInProof_2]
  congr 1
  simp only [ofRealIdentity, mvPolynomialEqAeval, dotProduct]
  push_cast
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

open SpanBoundArithmeticActionCondition in
private theorem cardEqSym_2 {Ω : Matrix (Fin g) (Fin g) ℂ} (h : subringMvPolynomial Ω) : ∃ c : toLexInProof (Fin g) 2 → ℂ,
    (∀ x, Fintype.card (toLexInProof (Fin g) 2) * intermediateFieldInProof Ω ((1 / 2 : ℝ) • x) ^ 4 = ∑ b, c b * valuationIdentity_4 2 Ω x b) ∧
      ∀ b x, c b * valuationIdentity_4 2 Ω x b = ∑ d : toLexInProof (Fin g) 2, ex (-2 * sym (mvPolynomialEqAeval b) (weierstrassPIdentity (up d))) *
        (ex ((up d).1 ⬝ᵥ (up d).2 : ℤ) * (ex (sym (weierstrassPIdentity (up d)) x) * intermediateFieldInProof Ω ((1 / 2 : ℝ) • (x + weierstrassPIdentity (up d))) ^ 4)) := by
  have differentiableAtGtTop : OpensDifferentiableAtToMulData Ω 1 fun x => intermediateFieldInProof Ω ((1 / 2 : ℝ) • x) ^ 4 := by
    simpa only [add_zero, pow_succ, pow_zero, one_mul] using addGt_49 h (a := 0) (b := 0) (c := 0) (d := 0) (by simp)
  choose c hc using intermediateFieldIdentity_5 (m := 2) h even_two differentiableAtGtTop fun l => funext fun x => by
    rw [algebraicIndependentEqZero, smul_add, smul_smul, Nat.cast_ofNat, one_div_mul_cancel two_ne_zero, one_smul, addEqSym_2 h, ← mulEqPow,
      ← addEqMul, mul_pow, ← mul_assoc, ← zpow_natCast (ex _), ← mulEqPow_3, ← addEqMul,
      mulOneMulRightCancelEq (t := 0) (2 * (l.1 ⬝ᵥ l.2)), oneIdentity, one_mul]
    rw [symIdentity, symIdentity_3]
    push_cast
    ring
  refine ⟨c, fun x => ?_, fun b x => ?_⟩
  · exact (congrFun (sumEqCard_2 (m := 2) (F := fun x => intermediateFieldInProof Ω ((1 / 2 : ℝ) • x) ^ 4)) x).symm.trans
      ((Finset.sum_apply _ _ _).trans (Finset.sum_congr rfl fun b _ => valuationIdentityEqIntermediate h x b ▸ congrFun (hc b) x))
  · rw [valuationIdentityEqIntermediate h]
    refine (congrFun (hc b) x).symm.trans ?_
    simp only [P, S, algebraicIndependentEqZero, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ofReal_one, one_mul]

theorem intermediateFieldMemSubmodule {Ω : Matrix (Fin g) (Fin g) ℂ} (h : subringMvPolynomial Ω) {κ : ℂ} (infinitePlaceInProof : κ ≠ 0) {K : Subfield ℂ}
    (four : ∀ d : toLexInProof (Fin g) 4, intermediateFieldInProof Ω (mvPolynomialEqAeval d) / κ ∈ K) (M₀ : M ≠ 0) (hM : 4 ∣ M) (root : ex (1 / M ^ 2) ∈ K)
    (r : toLexInProof (Fin g) M) : (intermediateFieldInProof_3 M Ω r / κ) ^ 4 ∈ Submodule.span K (Set.range fun r => intermediateFieldInProof_3 M Ω r / κ) := by
  obtain ⟨c, hc, hc'⟩ := cardEqSym_2 h
  have card : (Fintype.card (toLexInProof (Fin g) 2) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have small : ex (1 / (4 : ℕ) ^ 2) ∈ K := by
    obtain ⟨j, rfl⟩ := hM
    exact powIdentity_1054 M₀ ▸ zpow_mem root _
  have phase : ∀ (n : ℤ) l l', ex (n * sym (nNeValuation 4 l) (nNeValuation (ν := Fin g) 4 l')) ∈ K := fun n l l' => by
    convert zpow_mem small (n * (l.1 ⬝ᵥ l'.2 - l.2 ⬝ᵥ l'.1)) using 1
    rw [← mulEqPow_3, nNeValuation, nNeValuation, SpanBoundArithmeticActionCondition.symIdentity, SpanBoundArithmeticActionCondition.symIdentity_3, SpanBoundArithmeticActionCondition.symEqSub]
    congr 1
    push_cast
    ring
  have xLeAdd_2 : ∀ l, weierstrassPIdentity l = nNeValuation (ν := Fin g) 4 ((4 : ℤ) • l) := fun l => by
    rw [nNeValuation, SpanBoundArithmeticActionCondition.symEq, smul_smul]
    norm_num
  have mulMemOfReal : ∀ l, nNeValuation 2 l = nNeValuation (ν := Fin g) 4 ((2 : ℤ) • l) := fun l => by
    rw [nNeValuation, nNeValuation, SpanBoundArithmeticActionCondition.symEq, smul_smul]
    norm_num
  have coeff : ∀ b, c b / κ ^ 3 ∈ K := fun b => by
    obtain ⟨b', hb⟩ := Function.ne_iff.1 (valuationIdentityNeZero h even_two two_ne_zero 0)
    rw [valuationIdentityEqIntermediate h, algebraicIndependentEqZero, zero_add] at hb
    have ne : valuationIdentity_4 2 Ω (nNeValuation 2 (SpanBoundArithmeticActionCondition.up b' - SpanBoundArithmeticActionCondition.up b)) b ≠ 0 := by
      have e : nNeValuation 2 (SpanBoundArithmeticActionCondition.up b' - SpanBoundArithmeticActionCondition.up b) + mvPolynomialEqAeval b = mvPolynomialEqAeval b' := by
        rw [SpanBoundArithmeticActionCondition.wittVectorIdentity, SpanBoundArithmeticActionCondition.wittVectorIdentity, nNeValuation, ← smul_add, ← SpanBoundArithmeticActionCondition.addIdentity_8, sub_add_cancel]
      rw [valuationIdentityEqIntermediate h, algebraicIndependentEqZero, e]
      exact mul_ne_zero (SpanBoundArithmeticActionCondition.valueNeZero _) (right_ne_zero_of_mul hb)
    have e := hc' b (nNeValuation 2 (SpanBoundArithmeticActionCondition.up b' - SpanBoundArithmeticActionCondition.up b))
    generalize SpanBoundArithmeticActionCondition.up b' - SpanBoundArithmeticActionCondition.up b = l at ne e
    have value : valuationIdentity_4 2 Ω (nNeValuation 2 l) b / κ ∈ K := by
      obtain ⟨n, r, e⟩ := valuationIdentityEqPow h four_ne_zero (by norm_num : 2 ∣ 4) ((2 : ℤ) • l) b
      rw [mulMemOfReal, e, mul_div_assoc]
      exact mul_mem (zpow_mem small n) (four r)
    have sum : c b * valuationIdentity_4 2 Ω (nNeValuation 2 l) b / κ ^ 4 ∈ K := by
      rw [e, Finset.sum_div]
      refine sum_mem fun d _ => ?_
      have e' : (1 / 2 : ℝ) • (nNeValuation 2 l + weierstrassPIdentity (SpanBoundArithmeticActionCondition.up d)) = nNeValuation 4 (l + (2 : ℤ) • SpanBoundArithmeticActionCondition.up d) := by
        rw [nNeValuation, nNeValuation, SpanBoundArithmeticActionCondition.addIdentity_8, SpanBoundArithmeticActionCondition.symEq]
        push_cast
        module
      obtain ⟨n, r, e''⟩ := intermediateFieldIdentity_70 h four_ne_zero (l + (2 : ℤ) • SpanBoundArithmeticActionCondition.up d)
      rw [mul_div_assoc, mul_div_assoc, mul_div_assoc, ← div_pow, e', e'', mul_div_assoc]
      refine mul_mem ?_ (mul_mem (SpanBoundArithmeticActionCondition.mulEqPow _ ▸ zpow_mem (neg_mem (one_mem _)) _) (mul_mem ?_
        (pow_mem (mul_mem (zpow_mem small n) (four r)) 4)))
      · have := phase (-2) ((2 : ℤ) • SpanBoundArithmeticActionCondition.up b) ((4 : ℤ) • SpanBoundArithmeticActionCondition.up d)
        rwa [← xLeAdd_2, ← mulMemOfReal, nNeValuation, ← SpanBoundArithmeticActionCondition.wittVectorIdentity, Int.cast_neg, Int.cast_ofNat] at this
      · simpa only [← xLeAdd_2, ← mulMemOfReal, Int.cast_one, one_mul] using phase 1 ((4 : ℤ) • SpanBoundArithmeticActionCondition.up d) ((2 : ℤ) • l)
    convert div_mem sum value using 1
    field_simp
  have mem : ∀ b, valuationIdentity_4 2 Ω (nNeValuation M ((2 : ℤ) • SpanBoundArithmeticActionCondition.up r)) b / κ ∈
      Submodule.span K (Set.range fun r => intermediateFieldInProof_3 M Ω r / κ) := fun b => by
    obtain ⟨n, r, e⟩ := valuationIdentityEqPow h M₀ (dvd_trans (by norm_num : 2 ∣ 4) hM) ((2 : ℤ) • SpanBoundArithmeticActionCondition.up r) b
    rw [e, mul_div_assoc]
    exact Submodule.smul_mem _ (⟨_, zpow_mem root n⟩ : K) (Submodule.subset_span ⟨r, rfl⟩)
  rw [nNeValuation, SpanBoundArithmeticActionCondition.symEq, smul_comm, ← SpanBoundArithmeticActionCondition.wittVectorIdentity] at mem
  have e₁ := hc (((2 : ℤ) : ℝ) • mvPolynomialEqAeval r)
  rw [smul_smul, show (1 / 2 : ℝ) * (2 : ℤ) = 1 by norm_num, one_smul] at e₁
  have e : (intermediateFieldInProof_3 M Ω r / κ) ^ 4 = Fintype.card (toLexInProof (Fin g) 2) * intermediateFieldInProof Ω (mvPolynomialEqAeval r) ^ 4 /
      (κ ^ 4 * Fintype.card (toLexInProof (Fin g) 2)) := by
    rw [intermediateFieldInProof_3]
    field_simp
  rw [e, e₁, Finset.sum_div]
  refine sum_mem fun b _ => ?_
  convert Submodule.smul_mem _ (⟨_, div_mem (coeff b) (natCast_mem K (Fintype.card (toLexInProof (Fin g) 2)))⟩ : K)
    (mem b) using 1
  simp only [Subfield.smul_def, smul_eq_mul]
  field_simp

theorem algebraMapIdentity_134 (M₀ : M ≠ 0) (h₄ : 4 ∣ M) {k : ℕ} (hk : k ≠ 0) (Ω : Matrix (Fin g) (Fin g) ℂ)
    (h : SiegelImpl Ω) (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : CharZeroDerivationRankGermData g M → L)
    (hy : ArithmeticAbelianHeightsCondition i (expInProof M Ω) y) :
    ∃ (L' : Type) (_ : Field L') (_ : NumberField L') (_ : Algebra L L') (z : MatrixRootIntermediateFieldData g (M * k) L'),
      z.Ω = Ω ∧ z.i.comp (algebraMap L L') = i ∧ finrank L L' ≤ factorialInProof_122 g (M * k) := by
  obtain ⟨κ, hκ⟩ := hy
  have N₀ : M * k ≠ 0 := mul_ne_zero M₀ hk
  have value : ∀ b : toLexInProof (Fin g) M,
      ex (1 / M ^ 2) ^ (∑ i, (b.1 i : ℕ) * (b.2 i : ℕ)) * intermediateFieldInProof_3 M Ω b = κ * i (y b) := fun b =>
    sumIdentity_88 b ▸ (mulIdentity_20 h.1 b).symm.trans (congrFun hκ b)
  have infinitePlaceInProof : κ ≠ 0 := by
    rintro rfl
    refine valuationIdentityNeZero (Ω := Ω) h (even_iff_two_dvd.2 (dvd_trans (by norm_num) h₄)) M₀ 0 (funext fun b => ?_)
    have e : intermediateFieldInProof Ω (mvPolynomialEqAeval b) = 0 :=
      (mul_eq_zero.1 ((value b).trans (zero_mul _))).resolve_left (pow_ne_zero _ (SpanBoundArithmeticActionCondition.valueNeZero _))
    rw [valuationIdentityEqIntermediate h, algebraicIndependentEqZero, zero_add, e, mul_zero, Pi.zero_apply]
  let := i.toAlgebra
  let u : Unit → ℂ := fun _ => ex (1 / (M * k : ℕ) ^ 2)
  obtain ⟨hIntegrableOnGtRel_2, le₁⟩ := finiteDimensionalLeProd (K := L) (y := u) (n := fun _ => 2 * (M * k) ^ 2)
    (fun _ => Nat.le_mul_of_pos_right 2 (by positivity)) fun _ => by
      have : ((M * k : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 N₀
      rw [← zpow_natCast, ← mulEqPow_3, SpanBoundArithmeticActionCondition.mulOneMulRightCancelEq (t := 0) 1 (by
        rw [Int.cast_natCast, Nat.cast_mul 2, Nat.cast_pow]
        field_simp
        norm_num), SpanBoundArithmeticActionCondition.oneIdentity]
      exact Submodule.subset_span (Set.mem_insert _ _)
  set E := IntermediateField.adjoin L (Set.range u)
  have root : ex (1 / (M * k : ℕ) ^ 2) ∈ E := IntermediateField.subset_adjoin _ _ ⟨(), rfl⟩
  have algebraMapEqZero_3 : ex (1 / M ^ 2) ∈ E := powIdentity_1054 N₀ ▸ zpow_mem root _
  have four : ∀ d : toLexInProof (Fin g) 4, intermediateFieldInProof Ω (mvPolynomialEqAeval d) / κ ∈ E := fun d => by
    obtain ⟨j, hj⟩ := h₄
    have e : mvPolynomialEqAeval d = nNeValuation M ((j : ℤ) • SpanBoundArithmeticActionCondition.up d) := by
      have : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (right_ne_zero_of_mul (hj ▸ M₀))
      rw [SpanBoundArithmeticActionCondition.wittVectorIdentity, nNeValuation, SpanBoundArithmeticActionCondition.symEq, smul_smul, hj]
      congr 1
      push_cast
      field_simp
    obtain ⟨n, r, e'⟩ := intermediateFieldIdentity_70 h M₀ ((j : ℤ) • SpanBoundArithmeticActionCondition.up d)
    rw [e, e', mul_div_assoc]
    refine mul_mem (zpow_mem algebraMapEqZero_3 n) ?_
    convert div_mem (E.algebraMap_mem (y r)) (pow_mem algebraMapEqZero_3 (∑ i, (r.1 i : ℕ) * (r.2 i : ℕ))) using 1
    rw [div_eq_div_iff infinitePlaceInProof (pow_ne_zero _ (SpanBoundArithmeticActionCondition.valueNeZero _)), mul_comm, value, mul_comm]
    rfl
  let x : toLexInProof (Fin g) (M * k) → ℂ := fun r => intermediateFieldInProof_3 (M * k) Ω r / κ
  obtain ⟨hIntegrableOnGtRel, le₂⟩ := finiteDimensionalLeProd (K := E) (y := x) (n := fun _ => 4) (fun _ => by norm_num) fun r =>
    Submodule.span_mono (Set.subset_insert _ _)
      (intermediateFieldMemSubmodule h infinitePlaceInProof (K := E.toSubfield) four N₀ (h₄.mul_right k) root r)
  set F := IntermediateField.adjoin E (Set.range x)
  have : FiniteDimensional L F := FiniteDimensional.trans L E F
  refine ⟨F, inferInstance, NumberField.of_module_finite L F, inferInstance,
    ⟨Ω, algebraMap F ℂ, fun r => ⟨x r, IntermediateField.subset_adjoin _ _ ⟨r, rfl⟩⟩, h,
      ⟨algebraMap E F ⟨_, root⟩, rfl⟩, κ, infinitePlaceInProof, funext fun r => (mul_div_cancel₀ _ infinitePlaceInProof).symm⟩, rfl, rfl, ?_⟩
  have := Module.Free.of_divisionRing E F
  rw [← finrank_mul_finrank L E F]
  exact Nat.mul_le_mul (le₁.trans_eq (by simp)) (le₂.trans_eq (by simp [two_mul, pow_add]))

end ExplicitAbelianVarieties
