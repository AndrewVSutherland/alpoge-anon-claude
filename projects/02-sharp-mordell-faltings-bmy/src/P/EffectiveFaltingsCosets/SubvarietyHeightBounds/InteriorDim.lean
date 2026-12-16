module
public import P.EffectiveFaltingsCosets.SubvarietyHeightBounds.Coeff

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.CorollariesLogCotangentCondition_5
open MvPolynomial Arithmetic.AmpleCotangent
variable {S : Type} [Fintype S] [DecidableEq S] {r : ℕ} {k : Type} [Field k] {ι : Type}
  {ρ : ι → MvPolynomial (Fin (r + 1)) k}

private theorem aevalIdentity_478 {R A σ : Type} [CommSemiring R] [CommSemiring A] [Algebra R A]
    [Fintype σ] {p : MvPolynomial σ R} {e : ℕ} (hp : p.IsHomogeneous e) (u : A) (x : σ → A) :
    aeval (u • x) p = u ^ e * aeval x p := by
  classical
  simp only [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdegImpl : ∑ i, d i = e := by
    have := hp (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdegImpl]
  ring

private def endMvPolynomial_2 {σ : Type} [Fintype σ] {L : Type} [Field L] [Algebra k L] (x y : σ → L)
    (P : MvPolynomial σ k) : L :=
  ∑ j, y j * aeval x (pderiv j P)

section endMvPolynomial_2
variable {σ τ : Type} [Fintype σ] [Fintype τ] {L : Type} [Field L] [Algebra k L]

private theorem addIdentity_149 (x y : σ → L) (P Q : MvPolynomial σ k) :
    endMvPolynomial_2 x y (P + Q) = endMvPolynomial_2 x y P + endMvPolynomial_2 x y Q := by
  simp [endMvPolynomial_2, mul_add, Finset.sum_add_distrib]

private theorem subIdentity_34 (x y : σ → L) (P Q : MvPolynomial σ k) :
    endMvPolynomial_2 x y (P - Q) = endMvPolynomial_2 x y P - endMvPolynomial_2 x y Q := by
  simp [endMvPolynomial_2, mul_sub, Finset.sum_sub_distrib]

private theorem mulEqAeval (x y : σ → L) (P Q : MvPolynomial σ k) :
    endMvPolynomial_2 x y (P * Q) = aeval x P * endMvPolynomial_2 x y Q + aeval x Q * endMvPolynomial_2 x y P := by
  simp only [endMvPolynomial_2, Derivation.leibniz, smul_eq_mul, map_add, map_mul, Finset.mul_sum, mul_add,
    Finset.sum_add_distrib]
  congr 1 <;> exact Finset.sum_congr rfl fun j _ => by ring

private theorem mvPolynomialIdentity_77 [DecidableEq σ] (x y : σ → L) (i : σ) :
    endMvPolynomial_2 x y (X i : MvPolynomial σ k) = y i := by
  simp only [endMvPolynomial_2, pderiv_X]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.single_apply, Ne.symm hj]
  · simp

private theorem mvPolynomialEqZero_13 (x y : σ → L) (c : k) : endMvPolynomial_2 x y (C c : MvPolynomial σ k) = 0 := by
  simp [endMvPolynomial_2]

private theorem renameIdentity_31 [DecidableEq σ] [DecidableEq τ] (f : σ → τ) (x y : τ → L)
    (P : MvPolynomial σ k) : endMvPolynomial_2 x y (rename f P) = endMvPolynomial_2 (x ∘ f) (y ∘ f) P := by
  induction P using MvPolynomial.induction_on with
  | C c => rw [rename_C, mvPolynomialEqZero_13, mvPolynomialEqZero_13]
  | add p q hp hq => rw [map_add, addIdentity_149, addIdentity_149, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, rename_X, mulEqAeval, mulEqAeval, mvPolynomialIdentity_77, mvPolynomialIdentity_77, hp, aeval_rename]
    simp

end endMvPolynomial_2

section Point
variable {L : Type} [Field L] [Algebra k L] {x : Fin (dim S r + 1) → L}

private theorem iccEqOne {M : Type} [AddCommMonoid M] (F : Fin (dim S r + 1) → M) :
    ∑ j, F j = ∑ l, ∑ κ, F (oneLeValuation S r (l, κ)) := by
  rw [← (oneLeValuation S r).sum_comp, Fintype.sum_prod_type]

private theorem dimIff_2 {Λ : Fin (r + 1) → Finset (Fin (r + 1))} {l b : Fin (r + 1)} {κ κ' : CorollariesLogCotangentCarrier S} :
    oneLeValuation S r (l, κ') ∈ dimInProof_10 Λ (oneLeValuation S r (b, κ)) ↔ (l ∈ Λ b ∧ κ' = κ) ∨ (κ ≠ none ∧ l = b) := by
  simp only [dimInProof_10, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply]

private theorem surjectiveDim {Λ : Fin (r + 1) → Finset (Fin (r + 1))} (h : Interior (dimInProof_10 (S := S) Λ) x) :
    ∃ o, Λ o = ∅ ∧ x (oneLeValuation S r (o, none)) ≠ 0 := by
  obtain ⟨j, hj, hx⟩ := h
  obtain ⟨⟨o, κ⟩, rfl⟩ := (oneLeValuation S r).surjective j
  have hκ : κ = none := by
    by_contra hκ
    have : oneLeValuation S r (o, κ) ∈ dimInProof_10 (S := S) Λ (oneLeValuation S r (o, κ)) := dimIff_2.2 (Or.inr ⟨hκ, rfl⟩)
    simp [hj] at this
  subst hκ
  refine ⟨o, ?_, hx⟩
  by_contra hNeInProof
  obtain ⟨l, hl⟩ := Finset.nonempty_iff_ne_empty.2 hNeInProof
  have : oneLeValuation S r (l, none) ∈ dimInProof_10 (S := S) Λ (oneLeValuation S r (o, none)) := dimIff_2.2 (Or.inl ⟨hl, rfl⟩)
  simp [hj] at this

variable (hx : ∀ i, aeval x (eqns (S := S) ρ i) = 0)
include hx

private theorem adjugateEqPerm (l : Fin (r + 1)) (κ : CorollariesLogCotangentCarrier S) (l' : Fin (r + 1)) (κ' : CorollariesLogCotangentCarrier S) :
    x (oneLeValuation S r (l, κ)) * x (oneLeValuation S r (l', κ')) = x (oneLeValuation S r (l, κ')) * x (oneLeValuation S r (l', κ)) := by
  have := hx (.inl ((l, κ), (l', κ')))
  simp only [eqns, Y, map_sub, map_mul, aeval_X] at this
  exact sub_eq_zero.1 this

private theorem aevalEqZero_136 (i : ι) (κ : CorollariesLogCotangentCarrier S) : aeval (fun m => x (oneLeValuation S r (m, κ))) (ρ i) = 0 := by
  have := hx (.inr (.inl (i, κ)))
  simpa [eqns, aeval_rename, Function.comp_def] using this

private theorem ackBoundEqPow_2 (b : Fin (r + 1)) (s : S) (t : Fin 2) :
    x (oneLeValuation S r (b, ackBound s t)) * x (oneLeValuation S r (b, den s t)) = x (oneLeValuation S r (b, none)) ^ 2 := by
  fin_cases t
  · simpa [eqns, hNeBoundedDegree, Y, ackBound, den, sub_eq_zero] using hx (.inr (.inr (b, s, 0)))
  · simpa [eqns, hNeBoundedDegree, Y, ackBound, den, sub_eq_zero] using hx (.inr (.inr (b, s, 2)))

private theorem valueNeZero_82 {b : Fin (r + 1)} (hb : x (oneLeValuation S r (b, none)) ≠ 0) (κ : CorollariesLogCotangentCarrier S) :
    x (oneLeValuation S r (b, κ)) ≠ 0 := by
  rcases κ with _ | ⟨s, t⟩
  · exact hb
  · have h0 : x (oneLeValuation S r (b, some (s, 0))) * x (oneLeValuation S r (b, some (s, 1))) ≠ 0 := by
      have := ackBoundEqPow_2 hx b s 0
      simp only [ackBound, den, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at this
      rw [this]; exact pow_ne_zero 2 hb
    have h2 : x (oneLeValuation S r (b, some (s, 2))) * x (oneLeValuation S r (b, some (s, 3))) ≠ 0 := by
      have := ackBoundEqPow_2 hx b s 1
      simp only [ackBound, den, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at this
      rw [this]; exact pow_ne_zero 2 hb
    fin_cases t
    · exact left_ne_zero_of_mul h0
    · exact right_ne_zero_of_mul h0
    · exact left_ne_zero_of_mul h2
    · exact right_ne_zero_of_mul h2

private theorem valueNeZero_308 {o : Fin (r + 1)} (ho : x (oneLeValuation S r (o, none)) ≠ 0) {b : Fin (r + 1)} {κ : CorollariesLogCotangentCarrier S}
    (hb : x (oneLeValuation S r (b, κ)) ≠ 0) : x (oneLeValuation S r (b, none)) ≠ 0 := by
  intro h
  have := adjugateEqPerm hx b κ o none
  rw [h, zero_mul] at this
  exact mul_ne_zero hb ho this

end Point

section Values
variable {L : Type} [Field L] [Algebra k L] {x : Fin (dim S r + 1) → L}

private theorem corollariesLogCotangent_5 {y : Fin (dim S r + 1) → L} (hxy : Tangent (eqns (S := S) ρ) x y) (l : Fin (r + 1))
    (κ : CorollariesLogCotangentCarrier S) (l' : Fin (r + 1)) (κ' : CorollariesLogCotangentCarrier S) :
    y (oneLeValuation S r (l, κ)) * x (oneLeValuation S r (l', κ')) + x (oneLeValuation S r (l, κ)) * y (oneLeValuation S r (l', κ')) -
      y (oneLeValuation S r (l, κ')) * x (oneLeValuation S r (l', κ)) - x (oneLeValuation S r (l, κ')) * y (oneLeValuation S r (l', κ)) = 0 := by
  have := (hxy.2 (.inl ((l, κ), (l', κ')))).2
  change endMvPolynomial_2 x y _ = 0 at this
  simp only [eqns, Y, subIdentity_34, mulEqAeval, mvPolynomialIdentity_77, aeval_X] at this
  linear_combination this

private theorem tangentInr {y : Fin (dim S r + 1) → L} (hxy : Tangent (eqns (S := S) ρ) x y) {o : Fin (r + 1)}
    (ho : x (oneLeValuation S r (o, none)) ≠ 0) :
    Tangent ρ (fun m => x (oneLeValuation S r (m, none))) (fun m => y (oneLeValuation S r (m, none))) := by
  refine ⟨fun h => ho (congrFun h o), fun i => ⟨aevalEqZero_136 (fun i => (hxy.2 i).1) i none, ?_⟩⟩
  have := (hxy.2 (.inr (.inl (i, none)))).2
  change endMvPolynomial_2 x y _ = 0 at this
  simp only [eqns] at this
  rw [renameIdentity_31] at this
  exact this

private theorem logValueIdentity_5 (M : ℕ) (c : Fin (r + 1) → MvPolynomial (Fin (r + 1)) k)
    (Λ : Finset (Fin (r + 1))) (b : Fin (r + 1)) (X W : Fin (r + 1) → L) (t : L) :
    logValue M c Λ b X (fun m => W m + t * X m) = logValue M c Λ b X W + t * logValue M c Λ b X X := by
  simp only [logValue]
  rw [mul_div_assoc', ← add_div, Finset.mul_sum, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun l _ => by ring

private theorem dimLogValue (hx : ∀ i, aeval x (eqns (S := S) ρ i) = 0) (ω : LogForms ρ) {o : Fin (r + 1)}
    (hEmptyIdentity : ω.Λ o = ∅) (ho : x (oneLeValuation S r (o, none)) ≠ 0) (a : Fin ω.g) {b : Fin (r + 1)} {κ : CorollariesLogCotangentCarrier S}
    (hj : x (oneLeValuation S r (b, κ)) ≠ 0) (y : Fin (dim S r + 1) → L) :
    logValue (ω.M + 1) (coeff ω (cardInProof_48 S ω.g (.inl a)) (oneLeValuation S r (b, κ))) (dimInProof_10 ω.Λ (oneLeValuation S r (b, κ)))
      (oneLeValuation S r (b, κ)) x y =
    logValue ω.M (ω.c a b) (ω.Λ b) b (fun m => x (oneLeValuation S r (m, none)))
      (fun m => y (oneLeValuation S r (m, κ)) * x (oneLeValuation S r (b, none)) / x (oneLeValuation S r (b, κ))) := by
  have eqnsInProof_3 := valueNeZero_308 hx ho hj
  have hunit : ∀ l ∈ ω.Λ b, x (oneLeValuation S r (l, none)) ≠ 0 :=
    ω.unit L _ (fun i => aevalEqZero_136 hx i none) ⟨o, hEmptyIdentity, ho⟩ b eqnsInProof_3
  have hcol : (x ∘ fun m => oneLeValuation S r (m, κ)) =
      (x (oneLeValuation S r (b, κ)) / x (oneLeValuation S r (b, none))) • fun m => x (oneLeValuation S r (m, none)) := by
    funext m
    have := adjugateEqPerm hx m κ b none
    simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
    linear_combination this
  have hf : ∀ l, (if oneLeValuation S r (l, κ) ∈ dimInProof_10 ω.Λ (oneLeValuation S r (b, κ)) then
      x (oneLeValuation S r (b, κ)) / x (oneLeValuation S r (l, κ)) else 1) =
      (if l ∈ ω.Λ b then x (oneLeValuation S r (b, none)) / x (oneLeValuation S r (l, none)) else 1) := by
    intro l
    by_cases hl : l ∈ ω.Λ b
    · rw [if_pos (dimIff_2.2 (Or.inl ⟨hl, rfl⟩)), if_pos hl]
      have := adjugateEqPerm hx l κ b none
      have hAlgebraMapNeZero := hunit l hl
      have hEqns := valueNeZero_82 hx hAlgebraMapNeZero κ
      rw [div_eq_div_iff hEqns hAlgebraMapNeZero]
      linear_combination -this
    · rw [if_neg hl]
      split_ifs with h
      · rcases dimIff_2.1 h with ⟨h', -⟩ | ⟨-, rfl⟩
        · exact absurd h' hl
        · exact div_self hj
      · rfl
  have key : ∀ l, ∑ κ', aeval x (coeff ω (cardInProof_48 S ω.g (.inl a)) (oneLeValuation S r (b, κ)) (oneLeValuation S r (l, κ'))) *
      (if oneLeValuation S r (l, κ') ∈ dimInProof_10 ω.Λ (oneLeValuation S r (b, κ)) then x (oneLeValuation S r (b, κ)) / x (oneLeValuation S r (l, κ')) else 1) *
      y (oneLeValuation S r (l, κ')) = x (oneLeValuation S r (b, κ)) ^ (ω.M + 2) / x (oneLeValuation S r (b, none)) ^ (ω.M + 1) *
      (aeval (fun m => x (oneLeValuation S r (m, none))) (ω.c a b l) *
        (if l ∈ ω.Λ b then x (oneLeValuation S r (b, none)) / x (oneLeValuation S r (l, none)) else 1) *
        (y (oneLeValuation S r (l, κ)) * x (oneLeValuation S r (b, none)) / x (oneLeValuation S r (b, κ)))) := by
    intro l
    rw [Finset.sum_eq_single κ (fun κ' _ h => by simp [coeff, mvPolynomialDim_3, h]) (by simp), hf l]
    simp only [coeff, Equiv.symm_apply_apply, mvPolynomialDim_3, if_true, map_mul, Y, aeval_X, aeval_rename, hcol,
      aevalIdentity_478 (ω.homogeneous a b l), div_pow]
    field_simp
    ring
  simp only [logValue]
  rw [iccEqOne, Finset.sum_congr rfl fun l _ => key l, ← Finset.mul_sum,
    div_eq_div_iff (pow_ne_zero _ hj) (pow_ne_zero _ eqnsInProof_3), div_mul_eq_mul_div, div_mul_eq_mul_div,
    div_eq_iff (pow_ne_zero _ eqnsInProof_3)]
  ring

private theorem dimLogValue_2 (hx : ∀ i, aeval x (eqns (S := S) ρ i) = 0) (ω : LogForms ρ) (s : S) (t : Fin 2)
    {b : Fin (r + 1)} (mulLeAdd : ∀ κ, x (oneLeValuation S r (b, κ)) ≠ 0) (κ : CorollariesLogCotangentCarrier S) (y : Fin (dim S r + 1) → L) :
    logValue (ω.M + 1) (coeff ω (cardInProof_48 S ω.g (.inr (s, t))) (oneLeValuation S r (b, κ))) (dimInProof_10 ω.Λ (oneLeValuation S r (b, κ)))
      (oneLeValuation S r (b, κ)) x y =
    y (oneLeValuation S r (b, ackBound s t)) / x (oneLeValuation S r (b, ackBound s t)) - y (oneLeValuation S r (b, none)) / x (oneLeValuation S r (b, none)) := by
  have hNeInProof : (b, (none : CorollariesLogCotangentCarrier S)) ≠ (b, ackBound s t) := by simp [ackBound]
  simp only [logValue]
  rw [Fintype.sum_eq_add (oneLeValuation S r (b, none)) (oneLeValuation S r (b, ackBound s t)) ((oneLeValuation S r).injective.ne hNeInProof) ?_]
  · have hnd := ackBoundEqPow_2 hx b s t
    have h0 := mulLeAdd none
    have hn := mulLeAdd (ackBound s t)
    have hj := mulLeAdd κ
    rcases κ with _ | padicAlgCl_21
    · have e1 : (if oneLeValuation S r (b, none) ∈ dimInProof_10 ω.Λ (oneLeValuation S r (b, none)) then
          x (oneLeValuation S r (b, none)) / x (oneLeValuation S r (b, none)) else 1) = 1 := by
        split_ifs <;> simp [h0]
      have e2 : oneLeValuation S r (b, ackBound s t) ∉ dimInProof_10 ω.Λ (oneLeValuation S r (b, none)) := by
        rw [dimIff_2]; simp [ackBound]
      have hd : x (oneLeValuation S r (b, den s t)) = x (oneLeValuation S r (b, none)) ^ 2 / x (oneLeValuation S r (b, ackBound s t)) := by
        rw [eq_div_iff hn, ← hnd, mul_comm]
      rw [e1, if_neg e2]
      simp only [coeff, Equiv.symm_apply_apply, mvPolynomialDim_2, if_true, Ne.symm hNeInProof, if_false, map_neg, map_pow,
        map_mul, Y, aeval_X, hd]
      field_simp
      ring
    · have e1 : oneLeValuation S r (b, none) ∈ dimInProof_10 ω.Λ (oneLeValuation S r (b, some padicAlgCl_21)) := dimIff_2.2 (Or.inr ⟨by simp, rfl⟩)
      have e2 : oneLeValuation S r (b, ackBound s t) ∈ dimInProof_10 ω.Λ (oneLeValuation S r (b, some padicAlgCl_21)) := dimIff_2.2 (Or.inr ⟨by simp, rfl⟩)
      rw [if_pos e1, if_pos e2]
      simp only [coeff, Equiv.symm_apply_apply, mvPolynomialDim_2, if_true, Ne.symm hNeInProof, if_false, map_neg, map_pow,
        map_mul, Y, aeval_X, reduceCtorEq]
      field_simp
      ring
  · intro j ⟨h1, h2⟩
    obtain ⟨q, rfl⟩ := (oneLeValuation S r).surjective j
    have h1Impl : q ≠ (b, none) := fun h => h1 (by rw [h])
    have h2' : q ≠ (b, ackBound s t) := fun h => h2 (by rw [h])
    simp [coeff, mvPolynomialDim_2, h1Impl, h2']

private theorem corollariesLogCotangent_9 {y : Fin (dim S r + 1) → L} (hxy : Tangent (eqns (S := S) ρ) x y) {b : Fin (r + 1)}
    {κ : CorollariesLogCotangentCarrier S} (eqnsInProof_3 : x (oneLeValuation S r (b, none)) ≠ 0) (hj : x (oneLeValuation S r (b, κ)) ≠ 0) :
    (fun m => y (oneLeValuation S r (m, κ)) * x (oneLeValuation S r (b, none)) / x (oneLeValuation S r (b, κ))) =
      fun m => y (oneLeValuation S r (m, none)) + (y (oneLeValuation S r (b, κ)) / x (oneLeValuation S r (b, κ)) -
        y (oneLeValuation S r (b, none)) / x (oneLeValuation S r (b, none))) * x (oneLeValuation S r (m, none)) := by
  funext m
  have Mi := adjugateEqPerm (fun i => (hxy.2 i).1) m κ b none
  have D := corollariesLogCotangent_5 hxy m κ b none
  have key : y (oneLeValuation S r (m, κ)) * x (oneLeValuation S r (b, none)) * x (oneLeValuation S r (b, none)) =
      y (oneLeValuation S r (m, none)) * x (oneLeValuation S r (b, none)) * x (oneLeValuation S r (b, κ)) +
      (y (oneLeValuation S r (b, κ)) * x (oneLeValuation S r (b, none)) - x (oneLeValuation S r (b, κ)) * y (oneLeValuation S r (b, none))) *
        x (oneLeValuation S r (m, none)) := by
    linear_combination x (oneLeValuation S r (b, none)) * D - y (oneLeValuation S r (b, none)) * Mi
  rw [← mul_div_mul_right _ _ eqnsInProof_3, key]
  field_simp

end Values

theorem finSuccEquivCoeff (ω : LogForms ρ) (a : Fin (ω.g + Fintype.card (S × Fin 2)))
    (j j' : Fin (dim S r + 1)) : (coeff ω a j j').IsHomogeneous (ω.M + 1) := by
  have hp : ∀ (i : Fin (dim S r + 1)) (n : ℕ), ((X i : MvPolynomial _ k) ^ n).IsHomogeneous n :=
    fun i n => by simpa using (isHomogeneous_X k i).pow n
  obtain ⟨a, rfl⟩ := (cardInProof_48 S ω.g).surjective a
  rcases a with a | ⟨s, t⟩
  · simp only [coeff, Equiv.symm_apply_apply, mvPolynomialDim_3]
    split_ifs
    · have h := (isHomogeneous_X k (oneLeValuation S r (((oneLeValuation S r).symm j).1, ((oneLeValuation S r).symm j).2))).mul
        ((ω.homogeneous a ((oneLeValuation S r).symm j).1 ((oneLeValuation S r).symm j').1).rename_isHomogeneous
          (f := fun m => oneLeValuation S r (m, ((oneLeValuation S r).symm j).2)))
      rw [show 1 + ω.M = ω.M + 1 from Nat.add_comm _ _] at h
      exact h
    · exact isHomogeneous_zero _ _ _
  · simp only [coeff, Equiv.symm_apply_apply, mvPolynomialDim_2]
    split_ifs
    · exact (hp _ _).neg
    · exact (hp _ _).mul (isHomogeneous_X _ _)
    · exact hp _ _
    · exact isHomogeneous_zero _ _ _

theorem valueNeZero_232 (ω : LogForms ρ) (L : Type) [Field L] [Algebra k L] (x : Fin (dim S r + 1) → L)
    (hx : ∀ i, aeval x (eqns ρ i) = 0) (hint : Interior (dimInProof_10 ω.Λ) x) (b : Fin (dim S r + 1)) (hb : x b ≠ 0) :
    ∀ l ∈ dimInProof_10 ω.Λ b, x l ≠ 0 := by
  obtain ⟨o, hEmptyIdentity, ho⟩ := surjectiveDim hint
  obtain ⟨⟨b, κ⟩, rfl⟩ := (oneLeValuation S r).surjective b
  have eqnsInProof_3 := valueNeZero_308 hx ho hb
  intro l hl
  obtain ⟨⟨l, κ'⟩, rfl⟩ := (oneLeValuation S r).surjective l
  rcases dimIff_2.1 hl with ⟨hl, -⟩ | ⟨-, rfl⟩
  · exact valueNeZero_82 hx (ω.unit L _ (fun i => aevalEqZero_136 hx i none) ⟨o, hEmptyIdentity, ho⟩ b eqnsInProof_3 l hl) κ'
  · exact valueNeZero_82 hx eqnsInProof_3 κ'

theorem logValueEqZero (ω : LogForms ρ) (L : Type) [Field L] [Algebra k L] (x : Fin (dim S r + 1) → L)
    (hx : ∀ i, aeval x (eqns ρ i) = 0) (hint : Interior (dimInProof_10 ω.Λ) x) (a : Fin (ω.g + Fintype.card (S × Fin 2)))
    (b : Fin (dim S r + 1)) (hb : x b ≠ 0) :
    logValue (ω.M + 1) (coeff ω a b) (dimInProof_10 ω.Λ b) b x x = 0 := by
  obtain ⟨o, hEmptyIdentity, ho⟩ := surjectiveDim hint
  obtain ⟨⟨b, κ⟩, rfl⟩ := (oneLeValuation S r).surjective b
  obtain ⟨a, rfl⟩ := (cardInProof_48 S ω.g).surjective a
  have eqnsInProof_3 := valueNeZero_308 hx ho hb
  rcases a with a | ⟨s, t⟩
  · rw [dimLogValue hx ω hEmptyIdentity ho a hb]
    have : (fun m => x (oneLeValuation S r (m, κ)) * x (oneLeValuation S r (b, none)) / x (oneLeValuation S r (b, κ))) =
        fun m => x (oneLeValuation S r (m, none)) := by
      funext m
      rw [div_eq_iff hb]
      exact adjugateEqPerm hx m κ b none
    rw [this]
    exact ω.radial L _ (fun i => aevalEqZero_136 hx i none) ⟨o, hEmptyIdentity, ho⟩ a b eqnsInProof_3
  · rw [dimLogValue_2 hx ω s t (valueNeZero_82 hx eqnsInProof_3), div_self (valueNeZero_82 hx eqnsInProof_3 _), div_self eqnsInProof_3, sub_self]

theorem interiorDim (ω : LogForms ρ) (L : Type) [Field L] [Algebra k L] (x y : Fin (dim S r + 1) → L)
    (hxy : Tangent (eqns (S := S) ρ) x y) (hint : Interior (dimInProof_10 ω.Λ) x) (a : Fin (ω.g + Fintype.card (S × Fin 2)))
    (b b' : Fin (dim S r + 1)) (hb : x b ≠ 0) (hb' : x b' ≠ 0) :
    logValue (ω.M + 1) (coeff ω a b) (dimInProof_10 ω.Λ b) b x y = logValue (ω.M + 1) (coeff ω a b') (dimInProof_10 ω.Λ b') b' x y := by
  have hx : ∀ i, aeval x (eqns (S := S) ρ i) = 0 := fun i => (hxy.2 i).1
  obtain ⟨o, hEmptyIdentity, ho⟩ := surjectiveDim hint
  obtain ⟨⟨b, κ⟩, rfl⟩ := (oneLeValuation S r).surjective b
  obtain ⟨⟨b', κ'⟩, rfl⟩ := (oneLeValuation S r).surjective b'
  obtain ⟨a, rfl⟩ := (cardInProof_48 S ω.g).surjective a
  have eqnsInProof_3 := valueNeZero_308 hx ho hb
  have hHbIdentity_3 := valueNeZero_308 hx ho hb'
  have hX : ∀ i, aeval (fun m => x (oneLeValuation S r (m, none))) (ρ i) = 0 := fun i => aevalEqZero_136 hx i none
  rcases a with a | ⟨s, t⟩
  · rw [dimLogValue hx ω hEmptyIdentity ho a hb, dimLogValue hx ω hEmptyIdentity ho a hb', corollariesLogCotangent_9 hxy eqnsInProof_3 hb, corollariesLogCotangent_9 hxy hHbIdentity_3 hb',
      logValueIdentity_5, logValueIdentity_5, ω.radial L _ hX ⟨o, hEmptyIdentity, ho⟩ a b eqnsInProof_3,
      ω.radial L _ hX ⟨o, hEmptyIdentity, ho⟩ a b' hHbIdentity_3, mul_zero, mul_zero, add_zero, add_zero]
    exact ω.glue L _ _ (tangentInr hxy ho) ⟨o, hEmptyIdentity, ho⟩ a b b' eqnsInProof_3 hHbIdentity_3
  · rw [dimLogValue_2 hx ω s t (valueNeZero_82 hx eqnsInProof_3), dimLogValue_2 hx ω s t (valueNeZero_82 hx hHbIdentity_3)]
    have Mi := adjugateEqPerm hx b (ackBound s t) b' none
    have D := corollariesLogCotangent_5 hxy b (ackBound s t) b' none
    rw [div_sub_div _ _ (valueNeZero_82 hx eqnsInProof_3 _) eqnsInProof_3, div_sub_div _ _ (valueNeZero_82 hx hHbIdentity_3 _) hHbIdentity_3,
      div_eq_div_iff (mul_ne_zero (valueNeZero_82 hx eqnsInProof_3 _) eqnsInProof_3) (mul_ne_zero (valueNeZero_82 hx hHbIdentity_3 _) hHbIdentity_3)]
    linear_combination x (oneLeValuation S r (b, none)) * x (oneLeValuation S r (b', ackBound s t)) * D -
      (y (oneLeValuation S r (b, none)) * x (oneLeValuation S r (b', ackBound s t)) + y (oneLeValuation S r (b', ackBound s t)) * x (oneLeValuation S r (b, none))) * Mi

end Corollaries.LogCotangent.CorollariesLogCotangentCondition_5
