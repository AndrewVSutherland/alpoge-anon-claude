module
public import P.EffectiveHeightBounds.EffectiveElimination.ArithmeticAbelianHeightsCondition

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open MvPolynomial

variable {ι : Type} {R : Type} [CommRing R] {X' : Finset ι}
  {δ : MvPolynomial ι R} {h : ι → MvPolynomial ι R} {s : ℕ}

private def TotalDegreeMvPolynomialCondition (X' : Finset ι) (δ : MvPolynomial ι R) (h : ι → MvPolynomial ι R)
    (s k : ℕ) (p : MvPolynomial ι R) : Prop :=
  p.totalDegree ≤ k ∧ ∃ (q₁ : MvPolynomial ι R) (e : ι → MvPolynomial ι R),
    (∀ v ∈ q₁.vars, v ∉ X') ∧ q₁.totalDegree ≤ k * (s + 1) ∧
      (∀ x, (e x).totalDegree ≤ k * (s + 1)) ∧
      δ ^ k * p - q₁ = ∑ x ∈ X', e x * (δ * X x - h x)

private lemma mvPolynomialLeOne_2 (i : ι) : (X i : MvPolynomial ι R).totalDegree ≤ 1 :=
  calc (X i : MvPolynomial ι R).totalDegree
      = (monomial (Finsupp.single i 1) (1 : R)).totalDegree := rfl
    _ ≤ (Finsupp.single i 1).sum fun _ e => e := totalDegree_monomial_le _ _
    _ = 1 := by simp [Finsupp.sum_single_index]

private lemma vEqI {i v : ι} (hvImpl : v ∈ (X i : MvPolynomial ι R).vars) : v = i := by
  classical
  rw [vars_def, Multiset.mem_toFinset] at hvImpl
  exact Multiset.mem_singleton.mp (Multiset.mem_of_le (degrees_X' i) hvImpl)

private lemma totalDegreeCHv (hδ : ∀ v ∈ δ.vars, v ∉ X') (hTotalDegreeLeS : δ.totalDegree ≤ s) (c : R)
    (k : ℕ) : TotalDegreeMvPolynomialCondition X' δ h s k (C c) := by
  classical
  refine ⟨by simp [totalDegree_C], δ ^ k * C c, 0, ?_, ?_, fun x => by simp, by simp⟩
  · intro v hvImpl
    have hv' := vars_mul (δ ^ k) (C c) hvImpl
    rw [vars_C, Finset.union_empty] at hv'
    exact hδ v (vars_pow δ k hv')
  · calc (δ ^ k * C c).totalDegree ≤ (δ ^ k).totalDegree + (C c).totalDegree :=
          totalDegree_mul _ _
      _ ≤ k * s + 0 := by
          rw [totalDegree_C]
          exact Nat.add_le_add_right ((totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ hTotalDegreeLeS)) _
      _ ≤ k * (s + 1) := by nlinarith

private lemma betaReduceSumIteEq (hδ : ∀ v ∈ δ.vars, v ∉ X')
    (hh : ∀ x ∈ X', ∀ v ∈ (h x).vars, v ∉ X') (hhs : ∀ x ∈ X', (h x).totalDegree ≤ s)
    (hTotalDegreeLeS : δ.totalDegree ≤ s) (i : ι) : TotalDegreeMvPolynomialCondition X' δ h s 1 (X i) := by
  classical
  refine ⟨mvPolynomialLeOne_2 i, ?_⟩
  by_cases hi : i ∈ X'
  · refine ⟨h i, fun x => if x = i then 1 else 0, hh i hi, by linarith [hhs i hi], ?_, ?_⟩
    · intro x
      beta_reduce
      split_ifs <;> simp
    · simp [Finset.sum_ite_eq', hi]
  · refine ⟨δ * X i, 0, ?_, ?_, fun x => by simp, by simp⟩
    · intro v hvImpl
      rcases Finset.mem_union.mp (vars_mul _ _ hvImpl) with hvImpl | hvImpl
      · exact hδ v hvImpl
      · rw [vEqI hvImpl]
        exact hi
    · calc (δ * X i).totalDegree ≤ δ.totalDegree + (X i).totalDegree := totalDegree_mul _ _
        _ ≤ 1 * (s + 1) := by linarith [mvPolynomialLeOne_2 (R := R) i]

private lemma arithmeticAbelianHeights_267 (k : ℕ) : TotalDegreeMvPolynomialCondition X' δ h s k 0 :=
  ⟨by simp, 0, 0, by simp, by simp, fun x => by simp, by simp⟩

private lemma hvHq_2 {k : ℕ} {p p' : MvPolynomial ι R}
    (hp : TotalDegreeMvPolynomialCondition X' δ h s k p) (hp' : TotalDegreeMvPolynomialCondition X' δ h s k p') :
    TotalDegreeMvPolynomialCondition X' δ h s k (p + p') := by
  classical
  obtain ⟨hpk, q₁, e, hvImpl, hq, he, heq⟩ := hp
  obtain ⟨hMulEqLeOfDvd, q₁', e', hv', hq', heImpl, heq'⟩ := hp'
  refine ⟨(totalDegree_add p p').trans (max_le hpk hMulEqLeOfDvd), q₁ + q₁', fun x => e x + e' x, ?_,
    (totalDegree_add _ _).trans (max_le hq hq'),
    fun x => (totalDegree_add _ _).trans (max_le (he x) (heImpl x)), ?_⟩
  · intro v hv''
    rcases Finset.mem_union.mp (vars_add_subset _ _ hv'') with hv'' | hv''
    exacts [hvImpl v hv'', hv' v hv'']
  · beta_reduce
    simp only [add_mul, Finset.sum_add_distrib, ← heq, ← heq']
    ring

private lemma hvHq (hTotalDegreeLeS : δ.totalDegree ≤ s) {k l : ℕ} {p p' : MvPolynomial ι R}
    (hp : TotalDegreeMvPolynomialCondition X' δ h s k p) (hp' : TotalDegreeMvPolynomialCondition X' δ h s l p') :
    TotalDegreeMvPolynomialCondition X' δ h s (k + l) (p * p') := by
  classical
  obtain ⟨hpk, q₁, e, hvImpl, hq, he, heq⟩ := hp
  obtain ⟨hplImpl, q₁', e', hv', hq', heImpl, heq'⟩ := hp'
  have hB : (δ ^ l * p').totalDegree ≤ l * s + l :=
    (totalDegree_mul _ _).trans
      (add_le_add ((totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ hTotalDegreeLeS)) hplImpl)
  refine ⟨(totalDegree_mul p p').trans (add_le_add hpk hplImpl), q₁ * q₁',
    fun x => e x * (δ ^ l * p') + q₁ * e' x, ?_, ?_, ?_, ?_⟩
  · intro v hv''
    rcases Finset.mem_union.mp (vars_mul _ _ hv'') with hv'' | hv''
    exacts [hvImpl v hv'', hv' v hv'']
  · calc (q₁ * q₁').totalDegree ≤ q₁.totalDegree + q₁'.totalDegree := totalDegree_mul _ _
      _ ≤ (k + l) * (s + 1) := by nlinarith
  · intro x
    beta_reduce
    refine (totalDegree_add _ _).trans (max_le ?_ ?_)
    · calc (e x * (δ ^ l * p')).totalDegree
          ≤ (e x).totalDegree + (δ ^ l * p').totalDegree := totalDegree_mul _ _
        _ ≤ (k + l) * (s + 1) := by nlinarith [he x]
    · calc (q₁ * e' x).totalDegree ≤ q₁.totalDegree + (e' x).totalDegree := totalDegree_mul _ _
        _ ≤ (k + l) * (s + 1) := by nlinarith [heImpl x]
  · beta_reduce
    have hsplit : ∑ x ∈ X', (e x * (δ ^ l * p') + q₁ * e' x) * (δ * X x - h x) =
        (∑ x ∈ X', e x * (δ * X x - h x)) * (δ ^ l * p') +
          q₁ * ∑ x ∈ X', e' x * (δ * X x - h x) := by
      rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ => by ring
    rw [hsplit, ← heq, ← heq']
    ring

private lemma succPowSucc_25 (hδ : ∀ v ∈ δ.vars, v ∉ X')
    (hh : ∀ x ∈ X', ∀ v ∈ (h x).vars, v ∉ X') (hhs : ∀ x ∈ X', (h x).totalDegree ≤ s)
    (hTotalDegreeLeS : δ.totalDegree ≤ s) (i : ι) (n : ℕ) : TotalDegreeMvPolynomialCondition X' δ h s n (X i ^ n) := by
  induction n with
  | zero => simpa using totalDegreeCHv (h := h) hδ hTotalDegreeLeS (1 : R) 0
  | succ n ih =>
    rw [pow_succ]
    exact hvHq hTotalDegreeLeS ih (betaReduceSumIteEq hδ hh hhs hTotalDegreeLeS i)

private lemma sumMemProd_13 (hδ : ∀ v ∈ δ.vars, v ∉ X')
    (hh : ∀ x ∈ X', ∀ v ∈ (h x).vars, v ∉ X') (hhs : ∀ x ∈ X', (h x).totalDegree ≤ s)
    (hTotalDegreeLeS : δ.totalDegree ≤ s) (n : ι → ℕ) (S : Finset ι) :
    TotalDegreeMvPolynomialCondition X' δ h s (∑ i ∈ S, n i) (∏ i ∈ S, X i ^ n i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using totalDegreeCHv (h := h) hδ hTotalDegreeLeS (1 : R) 0
  | insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    exact hvHq hTotalDegreeLeS (succPowSucc_25 hδ hh hhs hTotalDegreeLeS i (n i)) ih

private lemma monomialInProof_15 (hδ : ∀ v ∈ δ.vars, v ∉ X')
    (hh : ∀ x ∈ X', ∀ v ∈ (h x).vars, v ∉ X') (hhs : ∀ x ∈ X', (h x).totalDegree ≤ s)
    (hTotalDegreeLeS : δ.totalDegree ≤ s) {m : ℕ} (a : ι →₀ ℕ) (c : R)
    (ha : (a.sum fun _ e => e) ≤ m) : TotalDegreeMvPolynomialCondition X' δ h s m (monomial a c) := by
  have hD : ∑ i ∈ a.support, a i ≤ m := ha
  have hmul := hvHq hTotalDegreeLeS (totalDegreeCHv hδ hTotalDegreeLeS c (m - ∑ i ∈ a.support, a i))
    (sumMemProd_13 hδ hh hhs hTotalDegreeLeS a a.support)
  rw [Nat.sub_add_cancel hD] at hmul
  rw [monomial_eq]
  exact hmul

theorem keyTotalDegree : MvPolynomialVarsCondition_2 := by
  intro ι _ R _ X' δ h s hδ hh hTotalDegreeLeS hhs q
  have key : TotalDegreeMvPolynomialCondition X' δ h s q.totalDegree (∑ v ∈ q.support, monomial v (q.coeff v)) :=
    Finset.sum_induction _ (TotalDegreeMvPolynomialCondition X' δ h s q.totalDegree)
      (fun _ _ => hvHq_2) (arithmeticAbelianHeights_267 _)
      fun v hvImpl => monomialInProof_15 hδ hh hhs hTotalDegreeLeS v _ (le_totalDegree hvImpl)
  rw [← q.as_sum] at key
  obtain ⟨-, q₁, e, hvImpl, hq, he, heq⟩ := key
  exact ⟨q₁, e, hvImpl, hq, fun x => (he x).trans (Nat.mul_le_mul_right _ (Nat.le_succ _)), heq⟩

end Arithmetic.AbelianHeights
