module
public import P.Framework.DyadicCycleBound.SumProductFormulas.AddMonoidAlgebraSignType

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.AbsProdMapDomainRingHomTheory
open Finset hPowIdentity_7 Classical
open Fintype (card)
noncomputable section

section
variable {k k' : ℤ} {a b : ℚ} {ι : Type}

lemma destZpowAdd (h : AddMonoidAlgebraCondition_2 k a) (hk : k' ≤ k) : AddMonoidAlgebraCondition_2 k' a := by
  obtain ⟨z, rfl⟩ := h
  obtain ⟨n, rfl⟩ := Int.le.dest hk
  exact ⟨2 ^ n * z, by rw [zpow_add₀ two_ne_zero, zpow_natCast]; push_cast; ring⟩

lemma someInProof : AddMonoidAlgebraCondition_2 k 0 := ⟨0, by simp⟩

lemma someInProof_3 (h : AddMonoidAlgebraCondition_2 k a) (h' : AddMonoidAlgebraCondition_2 k b) : AddMonoidAlgebraCondition_2 k (a + b) := by
  obtain ⟨z, rfl⟩ := h
  obtain ⟨z', rfl⟩ := h'
  exact ⟨z + z', by push_cast; ring⟩

lemma someInProof_2 (h : AddMonoidAlgebraCondition_2 k a) (h' : AddMonoidAlgebraCondition_2 k b) : AddMonoidAlgebraCondition_2 k (a - b) := by
  obtain ⟨z, rfl⟩ := h
  obtain ⟨z', rfl⟩ := h'
  exact ⟨z - z', by push_cast; ring⟩

lemma zpowAddTwoNeZero (h : AddMonoidAlgebraCondition_2 k a) (h' : AddMonoidAlgebraCondition_2 k' b) : AddMonoidAlgebraCondition_2 (k + k') (a * b) := by
  obtain ⟨z, rfl⟩ := h
  obtain ⟨z', rfl⟩ := h'
  exact ⟨z * z', by rw [zpow_add₀ two_ne_zero]; push_cast; ring⟩

lemma exactsInProof (p : Prop) : AddMonoidAlgebraCondition_2 0 (adjoinEqTop p) := by
  by_cases hp : p
  · exact ⟨1, by simp [oneIdentity_2 hp]⟩
  · exact ⟨0, by simp [valueEqZero_9 hp]⟩

lemma sumMembership_7 {s : Finset ι} {f : ι → ℚ} (h : ∀ j ∈ s, AddMonoidAlgebraCondition_2 k (f j)) : AddMonoidAlgebraCondition_2 k (∑ j ∈ s, f j) :=
  sum_induction f (AddMonoidAlgebraCondition_2 k) (fun _ _ => someInProof_3) someInProof h

lemma sumMemProd_2 (s : Finset ι) {k : ι → ℤ} {f : ι → ℚ} (h : ∀ j, AddMonoidAlgebraCondition_2 (k j) (f j)) :
    AddMonoidAlgebraCondition_2 (∑ j ∈ s, k j) (∏ j ∈ s, f j) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by simp⟩
  | insert j s hj ih => rw [prod_insert hj, sum_insert hj]; exact zpowAddTwoNeZero (h j) ih
end

private lemma vMemLinearMap : ev 1 = 1 := by exact_mod_cast submoduleEqZ_3 1

private lemma depEqConstantCoeff : ev 0 = 0 := by exact_mod_cast submoduleEqZ_3 0

lemma someEq (p : Prop) : ev (adjoinEqTop p) = adjoinEqTop p := by
  by_cases hp : p
  · rw [oneIdentity_2 hp, oneIdentity_2 hp, vMemLinearMap]
  · rw [valueEqZero_9 hp, valueEqZero_9 hp, depEqConstantCoeff]

lemma coeffIdentity_16 {ι : Type} (s : Finset ι) (f : ι → submoduleInProof_3) : ev (∏ j ∈ s, f j) = ∏ j ∈ s, ev (f j) := by
  induction s using Finset.induction_on with
  | empty => simp [vMemLinearMap]
  | insert j s hj ih => rw [prod_insert hj, prod_insert hj, searchProcedureMvPolynomial, ih]

variable {U : Type} [Fintype U] {σ : ℕ}

lemma sumEqAdd {K : Type} [AddCommMonoid K] (f : addMonoidAlgebra → K) :
    ∑ t, f t = f none + (f (some true) + f (some false)) := by
  rw [Fintype.sum_option, Fintype.sum_bool]

lemma condInProof_3 (w : (U → Bool) → ℚ) (g : U → addMonoidAlgebra → ℚ) :
    ∑ st : U → addMonoidAlgebra, w (fun u => decide (st u = some false)) * ∏ u, g u (st u) =
      ∑ S : U → Bool, w S * ∏ u, cond (S u) (g u (some false)) (∑ t, g u t - g u (some false)) := by
  have key : ∀ S : U → Bool, ∏ u, cond (S u) (g u (some false)) (∑ t, g u t - g u (some false)) =
      ∑ st : U → addMonoidAlgebra, adjoinEqTop (S = fun u => decide (st u = some false)) * ∏ u, g u (st u) := by
    intro S
    have hf : ∀ u, cond (S u) (g u (some false)) (∑ t, g u t - g u (some false)) =
        ∑ t, adjoinEqTop (S u = decide (t = some false)) * g u t := by
      intro u
      rw [sumEqAdd, sumEqAdd (fun t => adjoinEqTop (S u = decide (t = some false)) * g u t)]
      cases S u <;> simp; ring
    simp_rw [hf]
    rw [← sumIdentity_8]
    refine sum_congr rfl fun st _ => ?_
    rw [prod_mul_distrib, prodIdentity]
    congr 1
    exact propextExactsEq funext_iff.symm
  symm
  simp_rw [key, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun st _ => ?_
  simp_rw [mul_left_comm (w _)]
  exact sumIdentity_4 _ (fun S => w S * ∏ u, g u (st u))

lemma cardDivLeOne {e : ℕ} (g : U → addMonoidAlgebra → ℚ) (hI : ∀ u, |∑ t, g u t| ≤ 1)
    (hE : ∀ u, |g u (some false)| ≤ 1 / 2 ^ e) :
    |∑ st : U → addMonoidAlgebra, adjoinEqTop (σ < #{u | st u = some false}) * ∏ u, g u (st u)| ≤ 2 ^ (2 * card U) / 2 ^ (e * σ) := by
  have hw := condInProof_3 (fun S : U → Bool => (adjoinEqTop (σ < #{u | S u = true}) : ℚ)) g
  simp only [decide_eq_true_eq] at hw
  rw [hw]
  set ε : ℚ := 1 / 2 ^ e with hε
  have hε0 : 0 ≤ ε := by positivity
  have hSubMemPow : ε ≤ 1 := by rw [hε]; exact div_le_one_of_le₀ (one_le_pow₀ one_le_two) (by positivity)
  have hfac : ∀ (S : U → Bool) u,
      |cond (S u) (g u (some false)) (∑ t, g u t - g u (some false))| ≤ 2 * cond (S u) ε 1 := by
    intro S u
    cases S u
    · simp only [cond_false, mul_one]
      linarith [abs_sub (∑ t, g u t) (g u (some false)), hI u, hE u]
    · simp only [cond_true]
      linarith [hE u]
  have htermImpl : ∀ S : U → Bool,
      |(adjoinEqTop (σ < #{u | S u = true}) : ℚ) * ∏ u, cond (S u) (g u (some false)) (∑ t, g u t - g u (some false))|
        ≤ 2 ^ card U * ε ^ σ := by
    intro S
    by_cases h : σ < #{u | S u = true}
    · rw [oneIdentity_2 h, one_mul, abs_prod]
      calc ∏ u, |cond (S u) (g u (some false)) (∑ t, g u t - g u (some false))|
          ≤ ∏ u, 2 * cond (S u) ε 1 := by gcongr with u; exact hfac S u
        _ = 2 ^ card U * ε ^ #{u | S u = true} := by
          rw [prod_mul_distrib, prod_const, card_univ]
          congr 1
          simp [cond_eq_ite, prod_ite, prod_const]
        _ ≤ 2 ^ card U * ε ^ σ :=
          mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hε0 hSubMemPow h.le) (by positivity)
    · rw [valueEqZero_9 h, zero_mul, abs_zero]
      positivity
  calc _ ≤ ∑ S : U → Bool,
        |(adjoinEqTop (σ < #{u | S u = true}) : ℚ) * ∏ u, cond (S u) (g u (some false)) (∑ t, g u t - g u (some false))| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ _S : U → Bool, 2 ^ card U * ε ^ σ := sum_le_sum fun S _ => htermImpl S
    _ = 2 ^ (2 * card U) / 2 ^ (e * σ) := by
      rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, nsmul_eq_mul, hε,
        show 2 * card U = card U + card U by ring, pow_add, pow_mul]
      push_cast
      ring

lemma cardInProof_51 {b ζ : ℕ} (g : U → addMonoidAlgebra → ℚ) (hI : ∀ u, AddMonoidAlgebraCondition_2 0 (∑ t, g u t))
    (hE : ∀ u, AddMonoidAlgebraCondition_2 (-b) (g u (some false))) (hZImpl : ∀ u, AddMonoidAlgebraCondition_2 ζ (g u (some true))) (st : U → addMonoidAlgebra)
    (hσ : σ < #{u | st u = some true}) : AddMonoidAlgebraCondition_2 (ζ * σ - b * card U) (∏ u, g u (st u)) := by
  have hk : ∀ u, AddMonoidAlgebraCondition_2 ((if st u = some true then (ζ : ℤ) else 0) - b) (g u (st u)) := by
    intro u
    have hZ' : AddMonoidAlgebraCondition_2 (-b) (g u (some true)) := destZpowAdd (hZImpl u) (by omega)
    have hI' : AddMonoidAlgebraCondition_2 (-b) (∑ t, g u t) := destZpowAdd (hI u) (by omega)
    match h : st u with
    | none =>
      rw [if_neg (by simp), zero_sub]
      have hn : g u none = ∑ t, g u t - (g u (some true) + g u (some false)) := by
        rw [sumEqAdd]; ring
      rw [hn]
      exact someInProof_2 hI' (someInProof_3 hZ' (hE u))
    | some false =>
      rw [if_neg (by simp), zero_sub]
      exact hE u
    | some true =>
      rw [if_pos rfl]
      exact destZpowAdd (hZImpl u) (by omega)
  refine destZpowAdd (sumMemProd_2 univ hk) ?_
  rw [sum_sub_distrib, sum_const, card_univ, ← sum_filter, sum_const]
  have : (σ : ℤ) ≤ #{u | st u = some true} := by exact_mod_cast hσ.le
  simp only [nsmul_eq_mul]
  nlinarith

lemma addIdentity_249 (n : Bool → ℕ) :
    (1 : ℚ) = adjoinEqTop (∀ b, n b ≤ σ) + adjoinEqTop (σ < n false) + adjoinEqTop (n false ≤ σ ∧ σ < n true) := by
  rw [Bool.forall_bool]
  unfold adjoinEqTop
  split_ifs <;> first | (exfalso; omega) | norm_num

end
end ArithmeticProofFramework.DyadicCycleBound.AbsProdMapDomainRingHomTheory
