import Mathlib
set_option autoImplicit false

noncomputable section
namespace GrpLeadingCoeffNeZeroTheory.matrixInProof_38
open Height Height.AdmissibleAbsValues MvPolynomial
variable {K κ : Type} [Field K] [Fintype κ] (w : κ → K) (v : AbsoluteValue K ℝ)
def valuationBound : ℝ := ∏ l, max (v (w l)) 1
theorem oneLeValuationBound : 1 ≤ valuationBound w v :=
  Finset.prod_induction _ (fun x => 1 ≤ x) (fun _ _ => one_le_mul_of_one_le_of_one_le) le_rfl fun _ _ => le_max_right _ _
theorem optionEquivLeftEqZero {P : MvPolynomial κ ℤ} {α : κ →₀ ℕ} (h : α ∈ P.support) : v (∏ l, w l ^ α l) ≤ valuationBound w v ^ P.totalDegree := by
  rw [map_prod, valuationBound, ← Finset.prod_pow]
  refine Finset.prod_le_prod₀ (fun _ _ => v.nonneg _) fun l _ => ?_
  rw [map_pow]
  exact (pow_le_pow_left₀ (v.nonneg _) (le_max_left _ _) _).trans (pow_le_pow_right₀ (le_max_right _ _)
    ((monomial_le_degreeOf l h).trans (degreeOf_le_totalDegree P l)))
theorem sumLeCard_6 {ι : Type} (s : Finset ι) (f : ι → K) {C : ℝ} (h : ∀ i ∈ s, v (f i) ≤ C) : v (∑ i ∈ s, f i) ≤ s.card * C :=
  (v.sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ h).trans_eq (nsmul_eq_mul _ _))
theorem sumIdentityLog (n : IsNonarchimedean v) {ι : Type} (s : Finset ι) (f : ι → K) {C : ℝ} (c : 0 ≤ C) (h : ∀ i ∈ s, v (f i) ≤ C) :
    v (∑ i ∈ s, f i) ≤ C :=
  Finset.sum_induction f (fun x => v x ≤ C) (fun a b ha hb => (n a b).trans (max_le ha hb)) (by simpa using c) h
theorem monicEqZero_2 (m : ℤ) : v (Int.castRingHom K m) = v (∑ _i ∈ Finset.range m.natAbs, 1) := by
  obtain ⟨m, rfl | rfl⟩ := m.eq_nat_or_neg <;> simp
theorem aevalEqOptionEquivLeft (P : MvPolynomial κ ℤ) :
    v (eval₂ (Int.castRingHom K) w P) ≤ (∑ a ∈ P.support, (P.coeff a).natAbs : ℕ) * valuationBound w v ^ P.totalDegree := by
  rw [eval₂_eq', Nat.cast_sum, Finset.sum_mul]
  refine (v.sum_le _ _).trans (Finset.sum_le_sum fun α hα => ?_)
  rw [map_mul, monicEqZero_2]
  exact mul_le_mul ((sumLeCard_6 v _ _ fun _ _ => (map_one v).le).trans_eq (by simp)) (optionEquivLeftEqZero w v hα) (v.nonneg _) (Nat.cast_nonneg _)
theorem optionEquivLeftEqAeval_2 (n : IsNonarchimedean v) (P : MvPolynomial κ ℤ) : v (eval₂ (Int.castRingHom K) w P) ≤ valuationBound w v ^ P.totalDegree := by
  rw [eval₂_eq']
  refine sumIdentityLog v n _ _ (pow_nonneg (zero_le_one.trans (oneLeValuationBound w v)) _) fun α hα => ?_
  rw [map_mul, monicEqZero_2]
  exact (mul_le_of_le_one_left (v.nonneg _) (sumIdentityLog v n _ _ zero_le_one fun _ _ => (map_one v).le)).trans (optionEquivLeftEqZero w v hα)
theorem pNeNatDegree {p : Polynomial K} {a : K} {N B : ℝ} (ha : p.eval a = 0) (hN : 1 ≤ N) (hB : ∀ i, v (p.coeff i) ≤ B)
    (hs : ∀ (f : ℕ → K) (C : ℝ), 0 ≤ C → (∀ i ∈ Finset.range p.natDegree, v (f i) ≤ C) →
      v (∑ i ∈ Finset.range p.natDegree, f i) ≤ N * C) : v p.leadingCoeff * max (v a) 1 ≤ N * B := by
  have constantZeroImpl : 0 ≤ B := (v.nonneg _).trans (hB 0)
  rcases le_total (v a) 1 with h | h
  · rw [max_eq_right h, mul_one]
    exact (hB _).trans (le_mul_of_one_le_left constantZeroImpl hN)
  rw [max_eq_left h]
  have a0 : 0 < v a := one_pos.trans_le h
  rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ] at ha
  have := hs (fun i => p.coeff i * a ^ i * a) (B * v a ^ p.natDegree) (by positivity) fun i hi => by
    rw [mul_assoc, ← pow_succ, map_mul, map_pow]
    exact mul_le_mul (hB i) (pow_le_pow_right₀ h (Finset.mem_range.1 hi)) (by positivity) constantZeroImpl
  rw [← Finset.sum_mul, eq_neg_of_add_eq_zero_left ha, map_mul, v.map_neg, map_mul, map_pow] at this
  refine le_of_mul_le_mul_right ?_ (pow_pos a0 p.natDegree)
  rw [Polynomial.leadingCoeff]
  linarith
variable [AdmissibleAbsValues K]
variable (K) in
def submonoidAbsoluteValue : Submonoid (AbsoluteValue K ℝ → ℝ) where
  carrier := {f | (Function.mulSupport fun v : nonarchAbsVal (K := K) => f v.1).Finite}
  one_mem' := by simp
  mul_mem' a b := (a.union b).subset (Function.mulSupport_mul _ _)
def degreeOfEqMinpoly : submonoidAbsoluteValue K →* ℝ where
  toFun f := (archAbsVal.map fun v => f.1 v).prod * ∏ᶠ v : nonarchAbsVal (K := K), f.1 v.1
  map_one' := by simp
  map_mul' a b := by
    simp only [Submonoid.coe_mul, Pi.mul_apply]
    rw [finprod_mul_distrib a.2 b.2, Multiset.prod_map_mul]
    ring
theorem totalWeightBound (f g : submonoidAbsoluteValue K) (C : ℝ) (h0 : ∀ v, 0 ≤ f.1 v) (h1 : ∀ v, f.1 v ≤ C * g.1 v) 
    (h2 : ∀ v : AbsoluteValue K ℝ, IsNonarchimedean v → f.1 v ≤ g.1 v) :
    degreeOfEqMinpoly f ≤ C ^ totalWeight K * degreeOfEqMinpoly g := by
  have a := Multiset.prod_map_le_prod_map₀ (s := archAbsVal (K := K)) (fun v => f.1 v) (fun v => C * g.1 v) (fun v _ => h0 v) fun v _ => h1 v
  have b : ∏ᶠ v : nonarchAbsVal (K := K), f.1 v.1 ≤ ∏ᶠ v : nonarchAbsVal (K := K), g.1 v.1 :=
    finprod_le_finprod₀ f.2 (fun v => h0 v.1) g.2 fun v => h2 v.1 (isNonarchimedean v.1 v.2)
  have c := mul_le_mul a b (finprod_nonneg fun v => h0 v.1) ((Multiset.prod_map_nonneg fun v _ => h0 v).trans a)
  rw [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, mul_assoc] at c
  exact c
def avImpl {c : K} (h : c ≠ 0) : submonoidAbsoluteValue K := ⟨fun v => v c, hasFiniteMulSupport h⟩
def matrixEqOne_4 (x : K) : submonoidAbsoluteValue K := ⟨fun v => max (v x) 1, by
  rcases eq_or_ne x 0 with rfl | h
  · simp [submonoidAbsoluteValue]
  · exact (avImpl h).2.subset fun v a b => a (by simp only [avImpl] at b; simp [b])⟩
theorem centerInvariant {c : K} (hc : c ≠ 0) (a : K) (e k : ℕ) (h1 : ∀ v : AbsoluteValue K ℝ, v c * max (v a) 1 ≤ 2 ^ k * valuationBound w v ^ e)
    (h2 : ∀ v : AbsoluteValue K ℝ, IsNonarchimedean v → v c * max (v a) 1 ≤ valuationBound w v ^ e) :
    logHeight₁ a ≤ k * totalWeight K + e * ∑ l, logHeight₁ (w l) := by
  have q : ∀ v, ((∏ l, matrixEqOne_4 (w l)) ^ e : submonoidAbsoluteValue K).1 v = valuationBound w v ^ e := fun v => by simp [valuationBound, matrixEqOne_4]
  have p : ∀ x : K, degreeOfEqMinpoly (matrixEqOne_4 x) = mulHeight₁ x := fun x => (mulHeight₁_eq x).symm
  have := totalWeightBound (avImpl hc * matrixEqOne_4 a) ((∏ l, matrixEqOne_4 (w l)) ^ e) (2 ^ k) (fun v => mul_nonneg (v.nonneg c) (zero_le_one.trans (le_max_right _ _)))
    (fun v => q v ▸ h1 v) fun v n => q v ▸ h2 v n
  rw [map_mul, map_pow, map_prod, show degreeOfEqMinpoly (avImpl hc) = 1 from product_formula hc, one_mul] at this
  simp only [p] at this
  have z : ∀ l ∈ Finset.univ, mulHeight₁ (w l) ≠ 0 := fun l _ => (mulHeight₁_pos _).ne'
  have := Real.log_le_log (mulHeight₁_pos a) this
  rw [Real.log_mul (by positivity) (pow_ne_zero _ (Finset.prod_ne_zero_iff.2 z)), Real.log_pow, Real.log_pow, Real.log_pow,
    Real.log_prod z] at this
  have l2Impl : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos two_pos).trans (by norm_num)
  simp only [logHeight₁_eq_log_mulHeight₁]
  have : (totalWeight K : ℝ) * (k * Real.log 2) ≤ totalWeight K * (k * 1) := by gcongr
  linarith
end GrpLeadingCoeffNeZeroTheory.matrixInProof_38
