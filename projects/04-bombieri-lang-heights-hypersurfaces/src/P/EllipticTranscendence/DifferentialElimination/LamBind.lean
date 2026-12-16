import Mathlib
import P.EllipticTranscendence.IsogenyEstimates.AddValuationWithTop

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimates.G

namespace MaxSynthPendingDepthMemZmultiplesTheory

open MvPolynomial

variable {σ τ : Type}

theorem coeffIdentity_248 (f : MvPolynomial σ ℤ) (S : Finset (σ →₀ ℕ))
    (h : f.support ⊆ S) : l1InProof_2 f = ∑ m ∈ S, (f.coeff m).natAbs := by
  unfold l1InProof_2
  refine Finset.sum_subset h ?_
  intro m _ hm
  rw [notMem_support_iff.mp hm]
  rfl

theorem addBound_72 (f g : MvPolynomial σ ℤ) : l1InProof_2 (f + g) ≤ l1InProof_2 f + l1InProof_2 g := by
  classical
  rw [coeffIdentity_248 (f + g) (f.support ∪ g.support) support_add,
    coeffIdentity_248 f (f.support ∪ g.support) Finset.subset_union_left,
    coeffIdentity_248 g (f.support ∪ g.support) Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun m _ => ?_
  rw [MvPolynomial.coeff_add]
  exact Int.natAbs_add_le _ _

theorem sumBound_61 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    l1InProof_2 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, l1InProof_2 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [l1InProof_2]
  | insert a s hasImpl ih =>
    rw [Finset.sum_insert hasImpl, Finset.sum_insert hasImpl]
    exact (addBound_72 _ _).trans (Nat.add_le_add_left ih _)

theorem monomialEqNatAbs_2 (m : σ →₀ ℕ) (c : ℤ) : l1InProof_2 (monomial m c) = c.natAbs := by
  classical
  rw [coeffIdentity_248 _ {m} support_monomial_subset, Finset.sum_singleton,
    coeff_monomial, if_pos rfl]

theorem mulBoundInProof_22 (f g : MvPolynomial σ ℤ) : l1InProof_2 (f * g) ≤ l1InProof_2 f * l1InProof_2 g := by
  have e : f * g = ∑ a ∈ f.support, ∑ b ∈ g.support,
      monomial (a + b) (f.coeff a * g.coeff b) := by
    conv_lhs => rw [as_sum f, as_sum g]
    rw [Finset.sum_mul_sum]
    simp only [monomial_mul]
  rw [e]
  refine (sumBound_61 _ _).trans ?_
  unfold l1InProof_2
  rw [Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun a _ => (sumBound_61 _ _).trans ?_
  refine le_of_eq (Finset.sum_congr rfl fun b _ => ?_)
  rw [monomialEqNatAbs_2, Int.natAbs_mul]

theorem mvPolynomialLeOne_6 : l1InProof_2 (1 : MvPolynomial σ ℤ) ≤ 1 := by
  rw [one_def, monomialEqNatAbs_2]
  rfl

theorem mvPolynomialEqNatAbs (c : ℤ) : l1InProof_2 (C c : MvPolynomial σ ℤ) = c.natAbs := by
  rw [C_apply, monomialEqNatAbs_2]

theorem powBoundInProof_328 (f : MvPolynomial σ ℤ) (n : ℕ) : l1InProof_2 (f ^ n) ≤ l1InProof_2 f ^ n := by
  induction n with
  | zero => simpa using (mvPolynomialLeOne_6 (σ := σ))
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (mulBoundInProof_22 _ _).trans (Nat.mul_le_mul_right _ ih)

theorem prodBound_34 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    l1InProof_2 (∏ i ∈ s, f i) ≤ ∏ i ∈ s, l1InProof_2 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (mvPolynomialLeOne_6 (σ := σ))
  | insert a s hasImpl ih =>
    rw [Finset.prod_insert hasImpl, Finset.prod_insert hasImpl]
    exact (mulBoundInProof_22 _ _).trans (Nat.mul_le_mul_left _ ih)

theorem sumBound_19 (m : σ →₀ ℕ) (i : σ) : m i ≤ m.sum fun _ e => e := by
  by_cases hi : i ∈ m.support
  · exact Finset.single_le_sum (f := fun j => m j) (fun _ _ => Nat.zero_le _) hi
  · rw [Finsupp.notMem_support_iff.mp hi]
    exact Nat.zero_le _

theorem sumBound_108 (m n : σ →₀ ℕ) :
    ((m - n : σ →₀ ℕ).sum fun _ e => e) ≤ m.sum fun _ e => e := by
  classical
  show ∑ j ∈ (m - n : σ →₀ ℕ).support, (m - n : σ →₀ ℕ) j ≤ ∑ j ∈ m.support, m j
  calc ∑ j ∈ (m - n : σ →₀ ℕ).support, (m - n : σ →₀ ℕ) j
      ≤ ∑ j ∈ m.support, (m - n : σ →₀ ℕ) j :=
        Finset.sum_le_sum_of_subset Finsupp.support_tsub
    _ ≤ ∑ j ∈ m.support, m j :=
        Finset.sum_le_sum fun j _ => by
          rw [Finsupp.tsub_apply]
          exact Nat.sub_le _ _

end MaxSynthPendingDepthMemZmultiplesTheory

open MvPolynomial MaxSynthPendingDepthMemZmultiplesTheory

theorem sumBoundTotalDegreeFinsetSum : MvPolynomialTotalDegreeCondition_48 := by
  intro σ ι s f
  exact ⟨sumBound_61 s f, totalDegree_finsetSum s f⟩

theorem totalDegreeMul_2 : MvPolynomialTotalDegreeCondition_51 := by
  intro σ f g
  exact ⟨mulBoundInProof_22 f g, totalDegree_mul f g⟩

theorem pderivSupport : MvPolynomialPderivCondition := by
  intro σ i f
  have e : pderiv i f = ∑ m ∈ f.support,
      monomial (m - Finsupp.single i 1) (f.coeff m * (m i : ℤ)) := by
    conv_lhs => rw [as_sum f]
    rw [map_sum]
    simp only [pderiv_monomial]
  rw [e]
  refine ⟨(sumBound_61 _ _).trans ?_, ?_⟩
  · rw [show l1InProof_2 f = ∑ m ∈ f.support, (f.coeff m).natAbs from rfl, Finset.mul_sum]
    refine Finset.sum_le_sum fun m hm => ?_
    rw [monomialEqNatAbs_2, Int.natAbs_mul, Int.natAbs_natCast, Nat.mul_comm]
    exact Nat.mul_le_mul_right _ ((sumBound_19 m i).trans (le_totalDegree hm))
  · refine totalDegree_finsetSum_le fun m hm => ?_
    exact (totalDegree_monomial_le _ _).trans ((sumBound_108 m (Finsupp.single i 1)).trans (le_totalDegree hm))

theorem lamBind : MvPolynomialLamCondition := by
  intro σ τ f lam
  have e : bind₁ lam f = ∑ m ∈ f.support, C (f.coeff m) * ∏ i ∈ m.support, lam i ^ m i := by
    conv_lhs => rw [as_sum f]
    rw [map_sum]
    simp only [bind₁_monomial]
  rw [e]
  refine ⟨fun M hM hlam => (sumBound_61 _ _).trans ?_, fun hdegImpl => ?_⟩
  · rw [show l1InProof_2 f = ∑ m ∈ f.support, (f.coeff m).natAbs from rfl, Finset.sum_mul]
    refine Finset.sum_le_sum fun m hm => ?_
    refine (mulBoundInProof_22 _ _).trans ?_
    rw [mvPolynomialEqNatAbs]
    refine Nat.mul_le_mul_left _ ?_
    calc l1InProof_2 (∏ i ∈ m.support, lam i ^ m i)
        ≤ ∏ i ∈ m.support, l1InProof_2 (lam i ^ m i) := prodBound_34 _ _
      _ ≤ ∏ i ∈ m.support, M ^ m i :=
          Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _)
            (fun i _ => (powBoundInProof_328 _ _).trans (Nat.pow_le_pow_left (hlam i) _))
      _ = M ^ (∑ i ∈ m.support, m i) := Finset.prod_pow_eq_pow_sum _ _ _
      _ ≤ M ^ f.totalDegree := Nat.pow_le_pow_right hM (le_totalDegree hm)
  · refine totalDegree_finsetSum_le fun m hm => ?_
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, Nat.zero_add]
    refine (totalDegree_finsetProd _ _).trans ?_
    calc ∑ i ∈ m.support, (lam i ^ m i).totalDegree
        ≤ ∑ i ∈ m.support, m i :=
          Finset.sum_le_sum fun i _ =>
            (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (m i) (hdegImpl i))
      _ ≤ f.totalDegree := le_totalDegree hm

end IsogenyEstimates.G
