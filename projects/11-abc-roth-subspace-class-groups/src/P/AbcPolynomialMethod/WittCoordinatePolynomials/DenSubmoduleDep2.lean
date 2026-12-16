import P.AbcPolynomialMethod.WittCoordinatePolynomials.DenSubmoduleDep
import P.AbcPolynomialMethod.WittCoordinatePolynomials.MvPolynomialMemSubmodule

open scoped BigOperators
noncomputable section

namespace ExplicitBounds.WittVectorCharPTheory

open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

section idealInProof_16

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ}

private theorem submoduleBound_84 {ι κ : Type} (r : Pt p κ (SharpInequalityReduction.ExplicitBoundsCarrier_2 K n ι)) (w w' :
    ℝ) :
    submoduleInProof_200 p K n w r * submoduleInProof_200 p K n w' r ≤ submoduleInProof_200 p K n (w + w') r := by
  refine Submodule.mul_le.2 fun x hx y hy => ?_
  obtain ⟨X, hX, rfl⟩ := Submodule.mem_map.1 hx
  obtain ⟨Y, hY, rfl⟩ := Submodule.mem_map.1 hy
  exact Submodule.mem_map.2 ⟨X * Y, mulMemDep_3 hX hY, (ev K _ r).map_mul X Y⟩

private theorem submoduleMembership_170 {ι κ : Type} (r : Pt p κ (SharpInequalityReduction.ExplicitBoundsCarrier_2 K n ι)) :
    (1 : SharpInequalityReduction.ExplicitBoundsCarrier_2 K n ι) ∈ submoduleInProof_200 p K n 0 r := by
  refine Submodule.mem_map.2 ⟨1, depIffSupport_2.2 fun a ha => ?_, (ev K _ r).map_one⟩
  rw [support_one, Finset.mem_singleton] at ha
  rw [ha, depEqZero_4]

private theorem mulMemSubmodule_49 {ι κ : Type} (r : Pt p κ (SharpInequalityReduction.ExplicitBoundsCarrier_2 K n
    ι)) (a : ℝ)
    {w w' : ℝ} {x y : SharpInequalityReduction.ExplicitBoundsCarrier_2 K n ι} (hx : x ∈ submoduleInProof_200 p K n w r * submoduleDep p _ K 1
        (a * w))
    (hy : y ∈ submoduleInProof_200 p K n w' r * submoduleDep p _ K 1 (a * w')) :
    x * y ∈ submoduleInProof_200 p K n (w + w') r * submoduleDep p _ K 1 (a * (w + w')) := by
  have h := Submodule.mul_mem_mul hx hy
  rw [mul_mul_mul_comm] at h
  rw [mul_add]
  exact mul_le_mul' (submoduleBound_84 r w w')
    (Submodule.mul_le.2 fun _ hx _ hy => mulMemDep hx hy) h

private theorem monomialMemSubmodule_3 {ι κ σ : Type} (r : Pt p κ
    (SharpInequalityReduction.ExplicitBoundsCarrier_2 K n ι))
    (z : Pt p σ (SharpInequalityReduction.ExplicitBoundsCarrier_2 K n ι)) (a : ℝ)
    (hz : ∀ v : elimInr fun _ : σ => n,
      (z v.1.1).coeff v.1.2 ∈ submoduleInProof_200 p K n (natDegreeBound p v) r * submoduleDep p _ K 1 (a * natDegreeBound p v))
    (I : ProjectiveVarietiesCondition fun _ : σ => n) :
    ev K _ z (monomial I 1) ∈ submoduleInProof_200 p K n (asIdealEqP p 1 I) r * submoduleDep p _ K 1 (a * asIdealEqP p 1 I) := by
  classical
  have h1 : (1 : SharpInequalityReduction.ExplicitBoundsCarrier_2 K n ι) ∈ submoduleInProof_200 p K n 0 r * submoduleDep p _ K 1 (a * 0) := by
    rw [← mul_one (1 : SharpInequalityReduction.ExplicitBoundsCarrier_2 K n ι), mul_zero]
    exact Submodule.mul_mem_mul (submoduleMembership_170 r) (depMembership_2 le_rfl)
  have hpowImpl (v : elimInr fun _ : σ => n) (k : ℕ) : (z v.1.1).coeff v.1.2 ^ k ∈
      submoduleInProof_200 p K n (k * natDegreeBound p v) r * submoduleDep p _ K 1 (a * (k * natDegreeBound p v)) := by
    induction k with
    | zero => simpa using h1
    | succ k ih =>
      rw [pow_succ, Nat.cast_succ, add_one_mul]
      exact mulMemSubmodule_49 r a ih (hz v)
  have key (s : Finset (elimInr fun _ : σ => n)) : (∏ v ∈ s, (z v.1.1).coeff v.1.2 ^ I v) ∈
      submoduleInProof_200 p K n (∑ v ∈ s, (I v : ℝ) * natDegreeBound p v) r *
        submoduleDep p _ K 1 (a * ∑ v ∈ s, (I v : ℝ) * natDegreeBound p v) := by
    induction s using Finset.induction_on with
    | empty => simpa using h1
    | insert v s hvImpl ih =>
      rw [Finset.prod_insert hvImpl, Finset.sum_insert hvImpl]
      exact mulMemSubmodule_49 r a (hpowImpl v (I v)) ih
  have e : asIdealEqP p 1 I = ∑ v ∈ I.support, (I v : ℝ) * natDegreeBound p v := by
    simp [asIdealEqP, Finsupp.weight_apply, Finsupp.sum]
  rw [e, ev, aeval_monomial, map_one, one_mul, Finsupp.prod]
  exact key _

private theorem powBoundInProof_511 {ι κ : Type} {a : ℝ} {Q : SharpInequalityReduction.ExplicitBoundsCarrier_2 K n ι}
    (hn : 0 < n)
    {I : ProjectiveVarietiesCondition fun _ : κ => n} {x : ℕ} (hI : asIdealEqP p 1 I ≤ x)
    (hQ : Q ∈ submoduleDep p _ K 1 (a * ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ n))) :
    Q ^ (n * (p ^ (n - 1) * x - depInProof_2 p I)) ∈ submoduleDep p _ K 1 (n * a * (x - asIdealEqP p 1 I)) := by
  have hL := depLePow_2 hn hI
  have hp : (p : ℝ) ^ (n - 1) * ((p : ℝ) / (p : ℝ) ^ n) = 1 := by
    rw [← mul_div_assoc, ← pow_succ, Nat.sub_add_cancel hn,
      div_self (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero))]
  refine depBound (le_of_eq ?_) (powMemDep hQ _)
  push_cast [hL, powIdentity_39, zero_add, pow_one]
  linear_combination (n * a * x : ℝ) * hp

end idealInProof_16

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ} {α β : Type}
  [Finite α] [Finite β] (den : MvPolynomial α (WittVector p K))
  (num : β → MvPolynomial α (WittVector p K))

theorem denSubmoduleDep_2 {c t : ℕ} (hn : 0 < n) (ht : 0 < t)
    (hden : den.totalDegree ≤ c) (hnum : ∀ l, (num l).totalDegree ≤ c)
    (hEqInProof_34 : SharpInequalityReduction.aevalIdentityInl_4 p K n (β := β) den ≠ 0) {b : ℕ} {A : SharpInequalityReduction.ExplicitBoundsCarrier_2 K n
        (α ⊕ β)} (htbImpl : t ≤ b)
    (hA : A ∈ submoduleDep p _ K 1 b) (hV : SharpInequalityReduction.InlDenCondition p K n den num A) :
    SharpInequalityReduction.aevalIdentityInl_4 p K n (β := β) den ^ (n * (b - t)) * depLinearMap p K n den num
        t A ∈
      SharpInequalityReduction.submoduleInProof_255 p K n t b (SharpInequalityReduction.aevalIdentityInl_5 p K n den num) * submoduleDep p _ K 1 (b + n *
          c * b : ℕ) := by
  classical
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  have hd₀ : (wittVector_43 p K n (β := β) den).coeff 0 ∈
      submoduleDep p _ K 1 (c * ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ n)) := by
    simpa only [one_mul] using denCoeff (τ := 1) (t₀ := 1) den hden
      zero_le_one (fun _ => ⟨zero_le_one, le_rfl⟩) hn
  set f : ProjectiveVarietiesCondition (fun _ : α ⊕ β => n) → SharpInequalityReduction.ExplicitBoundsCarrier_2 K n (α ⊕ β) := fun I => D p K I A *
    ((wittVector_43 p K n (β := β) den).coeff 0 ^ (n * (p ^ (n - 1) * b - depInProof_2 p I)) *
      ev K _ (mvPolynomialInProof_89 p K n den num) (monomial I 1)) with hf
  have hlowImpl : SharpInequalityReduction.aevalIdentityInl_4 p K n (β := β) den ^ (n * (b - t)) * depLinearMap p K
      n den num t A =
      ∑ I ∈ depInProof_81 p (fun _ : α ⊕ β => n) t, f I := by
    rw [denEqDep, Finset.mul_sum]
    refine Finset.sum_congr rfl fun I hI => ?_
    have hL := depLePow_2 hn (depIff_5.1 hI).le
    have hLbImpl := hL.trans (Nat.mul_le_mul_left (p ^ (n - 1)) htbImpl)
    have e : p ^ (n - 1) * (n * (b - t)) + n * (p ^ (n - 1) * t - depInProof_2 p I) =
        n * (p ^ (n - 1) * b - depInProof_2 p I) := by
      zify [htbImpl, hL, hLbImpl]
      ring
    simp only [hf, SharpInequalityReduction.aevalIdentityInl_4, wittVector_43]
    rw [← e, pow_add, pow_mul]
    ring
  have hsplit := Finset.sum_filter_add_sum_filter_not (depInProof_67 p (fun _ : α ⊕ β => n) b)
    (fun I => asIdealEqP p 1 I < t) f
  have hRangeIdentity_5 : (depInProof_67 p (fun _ : α ⊕ β => n) b).filter (fun I => asIdealEqP p 1 I < t) =
      depInProof_81 p _ t := by
    ext I
    rw [Finset.mem_filter, depIff_4, depIff_5]
    exact ⟨And.right, fun h => ⟨h.le.trans (by exact_mod_cast htbImpl), h⟩⟩
  rw [hRangeIdentity_5, denSubmoduleDep_4 den num hn hEqInProof_34 hA hV] at hsplit
  rw [hlowImpl, eq_neg_of_add_eq_zero_left hsplit]
  refine Submodule.neg_mem _ (Submodule.sum_mem _ fun I hI => ?_)
  rw [Finset.mem_filter, depIff_4, not_lt] at hI
  obtain ⟨hIntegrableGt_2, hCardBound_14⟩ := hI
  have hm := monomialMemSubmodule_3 (SharpInequalityReduction.aevalIdentityInl_5 p K n den num)
      (mvPolynomialInProof_89 p K n den num)
    (((n : ℝ) - 1) * c) (fun v => by
      rcases h : v.1.1 with a | l
      · simp [mvPolynomialInProof_89]
      · simpa [natDegreeBound, h, mul_assoc] using
          mvPolynomialMemSubmodule_5 den num hden hnum l v.2) I
  have hRelIdentity_5 : submoduleInProof_200 p K n (asIdealEqP p 1 I) (SharpInequalityReduction.aevalIdentityInl_5 p K n den num) ≤
      SharpInequalityReduction.submoduleInProof_255 p K n t b (SharpInequalityReduction.aevalIdentityInl_5 p K n den num) :=
    Submodule.map_mono fun Q hQ => ⟨depIffSupport_3.2 fun a ha => (depIffSupport_2.1 hQ a ha).symm ▸ hCardBound_14,
      depIffSupport.2 fun a ha => (depIffSupport_2.1 hQ a ha).symm ▸ hIntegrableGt_2⟩
  have hy := mulMemDep (depMembership I hA) (powBoundInProof_511 hn hIntegrableGt_2 hd₀)
  have hx := Submodule.mul_mem_mul (mul_le_mul' hRelIdentity_5 le_rfl hm) hy
  rw [mul_assoc] at hx
  have hd := degreeNonneg (p := p) (fun _ => zero_le_one) I
  have hle : ((n : ℝ) - 1) * c * asIdealEqP p 1 I + ((b : ℝ) - asIdealEqP p 1 I + n * c * (b - asIdealEqP p 1 I)) ≤
      ((b + n * c * b : ℕ) : ℝ) := by
    push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg c : (0 : ℝ) ≤ c) hd]
  have hfI : f I = ev K _ (mvPolynomialInProof_89 p K n den num) (monomial I 1) * (D p K I A *
      (wittVector_43 p K n (β := β) den).coeff 0 ^
        (n * (p ^ (n - 1) * b - depInProof_2 p I))) := by
    simp only [hf]
    ring
  rw [hfI]
  exact mul_le_mul' le_rfl
    (Submodule.mul_le.2 fun _ hx _ hy => depBound hle (mulMemDep hx hy)) hx

end ExplicitBounds.WittVectorCharPTheory
