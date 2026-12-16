module
public import P.EffectiveFaltingsCosets.EffectiveSpecialisation.Bounded
public import P.EffectiveFunctionFields.DivisorialForms.BoundedDegree

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.GCondition_9
open MvPolynomial Arithmetic.V.EffectiveForm

section Laws

variable {σ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ}

private theorem boundedDegree_8 (h : g ≤ g') (hP : Bounded g P) : Bounded g' P :=
  (boundedDegree_2 σ σ g g' P P).1 h hP

private theorem boundedDegreeMvPolynomial_3 : Bounded g (0 : MvPolynomial σ ℤ) :=
  (boundedDegree_2 σ σ g g 0 0).2.1

private theorem boundedDegreeMvPolynomial_4 (m : ℤ) (hm : m.natAbs ≤ 2 ^ g) : Bounded g (C m : MvPolynomial σ ℤ) :=
  (boundedDegree_2 σ σ g g 0 0).2.2.2.1 m hm

private theorem boundedDegreeMvPolynomial_2 : Bounded g (1 : MvPolynomial σ ℤ) := by
  simpa using boundedDegreeMvPolynomial_4 (σ := σ) (g := g) 1 Nat.one_le_two_pow

private theorem boundedDegree_5 (hP : Bounded g P) : Bounded g (-P) :=
  (boundedDegree_2 σ σ g g P P).2.2.2.2.1 hP

private theorem boundedDegree_6 (hP : Bounded g P) (hQ : Bounded g Q) : Bounded (g + 1) (P + Q) :=
  (boundedDegree_2 σ σ g g P Q).2.2.2.2.2.1 hP hQ

private theorem boundedDegree_3 (hP : Bounded g P) (hQ : Bounded g' Q) : Bounded (g + g') (P * Q) :=
  (boundedDegree_2 σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

private theorem supportLeTotalDegree (hP : Bounded g P) : P.support.card ≤ 2 ^ g :=
  (boundedDegree_2 σ σ g g P P).2.2.2.2.2.2.2.2.2.2.1 hP

end Laws

variable {ι K : Type} [Field K] {w : ι → K} {N N' : ℕ} {x y : K}

theorem quotOfSize (h : QuotOfSize N w x) (hN : N ≤ N') : QuotOfSize N' w x := by
  obtain ⟨a, b, ha, hb, hb0Impl, hx⟩ := h
  exact ⟨a, b, boundedDegree_8 hN ha, boundedDegree_8 hN hb, hb0Impl, hx⟩

theorem quotOfSizeAeval {P : MvPolynomial ι ℤ} (hP : Bounded N P) : QuotOfSize N w (aeval w P) :=
  ⟨P, 1, hP, boundedDegreeMvPolynomial_2, by simp, by simp⟩

private theorem quotOfSize_5 : QuotOfSize 0 w (0 : K) :=
  ⟨0, 1, boundedDegreeMvPolynomial_3, boundedDegreeMvPolynomial_2, by simp, by simp⟩

private theorem quotOfSize_20 : QuotOfSize 0 w (1 : K) :=
  ⟨1, 1, boundedDegreeMvPolynomial_2, boundedDegreeMvPolynomial_2, by simp, by simp⟩

theorem quotOfSize_17 (hx : QuotOfSize N w x) (hy : QuotOfSize N' w y) : QuotOfSize (N + N' + 1) w (x + y) := by
  obtain ⟨a, b, ha, hb, hb0Impl, hx⟩ := hx
  obtain ⟨a', b', ha', hb', hAlgebraMapNeMapNeZero, hy⟩ := hy
  refine ⟨a * b' + b * a', b * b', boundedDegree_6 (boundedDegree_3 ha hb')
    (by simpa [Nat.add_comm] using boundedDegree_3 hb ha'), boundedDegree_8 (by omega) (boundedDegree_3 hb hb'),
    by rw [map_mul]; exact mul_ne_zero hb0Impl hAlgebraMapNeMapNeZero, ?_⟩
  simp only [map_add, map_mul]
  rw [← hx, ← hy]
  ring

theorem quotOfSize_18 (hx : QuotOfSize N w x) : QuotOfSize N w (-x) := by
  obtain ⟨a, b, ha, hb, hb0Impl, hx⟩ := hx
  exact ⟨-a, b, boundedDegree_5 ha, hb, hb0Impl, by rw [map_neg, ← hx]; ring⟩

theorem quotOfSize_3 (hx : QuotOfSize N w x) (hy : QuotOfSize N' w y) : QuotOfSize (N + N' + 1) w (x - y) := by
  rw [sub_eq_add_neg]
  exact quotOfSize_17 hx (quotOfSize_18 hy)

theorem quotOfSize_4 (hx : QuotOfSize N w x) (hy : QuotOfSize N' w y) : QuotOfSize (N + N') w (x * y) := by
  obtain ⟨a, b, ha, hb, hb0Impl, hx⟩ := hx
  obtain ⟨a', b', ha', hb', hAlgebraMapNeMapNeZero, hy⟩ := hy
  refine ⟨a * a', b * b', boundedDegree_3 ha ha', boundedDegree_3 hb hb',
    by rw [map_mul]; exact mul_ne_zero hb0Impl hAlgebraMapNeMapNeZero, ?_⟩
  simp only [map_mul]
  rw [← hx, ← hy]
  ring

theorem quotOfSize_2 (hx : QuotOfSize N w x) (hy : QuotOfSize N' w y) (h0 : y ≠ 0) :
    QuotOfSize (N + N') w (x / y) := by
  obtain ⟨a, b, ha, hb, hb0Impl, hx⟩ := hx
  obtain ⟨a', b', ha', hb', hAlgebraMapNeMapNeZero, hy⟩ := hy
  have ha0 : aeval w a' ≠ 0 := by rw [← hy]; exact mul_ne_zero hAlgebraMapNeMapNeZero h0
  refine ⟨a * b', b * a', boundedDegree_3 ha hb', boundedDegree_3 hb ha',
    by rw [map_mul]; exact mul_ne_zero hb0Impl ha0, ?_⟩
  simp only [map_mul]
  rw [← hx, ← hy, div_eq_mul_inv]
  linear_combination (aeval w b * aeval w b' * x) * mul_inv_cancel₀ h0

theorem quotOfSizeCard_2 {β : Type} (s : Finset β) (f : β → K) (h : ∀ j ∈ s, QuotOfSize N w (f j)) :
    QuotOfSize (s.card * (N + 1)) w (∑ j ∈ s, f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (quotOfSize_5 : QuotOfSize 0 w (0 : K))
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.card_insert_of_notMem hj]
    have hs := quotOfSize_17 (h j (Finset.mem_insert_self j s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
    exact quotOfSize hs (le_of_eq (by ring))

private theorem quotOfSize_12 (hx : QuotOfSize N w x) (k : ℕ) : QuotOfSize (k * N) w (x ^ k) := by
  induction k with
  | zero => simpa using (quotOfSize_20 : QuotOfSize 0 w (1 : K))
  | succ k ih =>
    rw [pow_succ, Nat.succ_mul]
    exact quotOfSize_4 ih hx

private theorem quotOfSizeMemProd {β : Type} (s : Finset β) (f : β → K) (g : β → ℕ)
    (h : ∀ j ∈ s, QuotOfSize (g j) w (f j)) : QuotOfSize (∑ j ∈ s, g j) w (∏ j ∈ s, f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (quotOfSize_20 : QuotOfSize 0 w (1 : K))
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.prod_insert hj]
    exact quotOfSize_4 (h j (Finset.mem_insert_self j s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem quotOfSizeAeval_3 {σ : Type} {M : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded M P) (u : σ → K)
    (hu : ∀ j, QuotOfSize N w (u j)) : QuotOfSize (2 ^ M * (M * N + M + 1)) w (aeval u P) := by
  classical
  have htermImpl : ∀ α ∈ P.support, QuotOfSize (M * N + M) w (aeval u (monomial α (P.coeff α))) := by
    intro α hα
    rw [aeval_monomial]
    have hc : QuotOfSize M w (algebraMap ℤ K (P.coeff α)) := by
      have hC : Bounded M (C (P.coeff α) : MvPolynomial ι ℤ) :=
        boundedDegreeMvPolynomial_4 _ ((Finset.single_le_sum (f := fun a => (P.coeff a).natAbs)
          (fun a _ => Nat.zero_le _) hα).trans hP.2)
      simpa [aeval_C] using quotOfSizeAeval (w := w) hC
    have hprodImpl : QuotOfSize ((∑ j ∈ α.support, α j) * N) w (α.prod fun j e => u j ^ e) := by
      rw [Finset.sum_mul]
      exact quotOfSizeMemProd _ _ _ fun j _ => quotOfSize_12 (hu j) (α j)
    have hdegImpl : (∑ j ∈ α.support, α j) ≤ M := (le_totalDegree hα).trans hP.1
    have hle := Nat.mul_le_mul_right N hdegImpl
    exact quotOfSize (quotOfSize_4 hc hprodImpl) (by omega)
  rw [P.as_sum, map_sum]
  exact quotOfSize (quotOfSizeCard_2 _ _ htermImpl) (Nat.mul_le_mul_right _ (supportLeTotalDegree hP))

end Corollaries.LogCotangent.GCondition_9
