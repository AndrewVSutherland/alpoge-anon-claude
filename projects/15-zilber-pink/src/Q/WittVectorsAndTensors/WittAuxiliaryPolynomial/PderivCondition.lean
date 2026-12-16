module
public import Q.WittVectorsAndTensors.FilteredWittVectors.SupportedTheta

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section
namespace WittVectorDegrees
open MvPolynomial
open scoped Polynomial

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {k : Type*} [Field k] [CharP k p]

namespace XMemSupportedSupportedEqAdjoinXTheory

theorem supportedMembership_2 {σ : Type*} {δ : Derivation k (MvPolynomial σ k) (MvPolynomial σ k)}
    {s : Set σ} (h : ∀ u ∈ s, δ (X u) ∈ supported k s) {f : MvPolynomial σ k}
    (hf : f ∈ supported k s) : δ f ∈ supported k s := by
  rw [supported_eq_adjoin_X] at hf
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨u, hu, rfl⟩ := hx
    exact h u hu
  | algebraMap r => rw [Derivation.map_algebraMap]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | mul x y hx' hy' hx hy =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem hx' hy) (mul_mem hy' hx)
def subMembership (i : Fin n) (j : ℕ) : Set (V n) := {v | v.1 ≠ i ∨ v.2 < j}

def PderivCondition_2 (i : Fin n) (f : MvPolynomial (V n) k) : Prop := ∀ l, pderiv (i, l) f = 0

theorem supportedBound {i : Fin n} {j j' : ℕ} (h : j ≤ j') :
    supported k (subMembership i j) ≤ supported k (subMembership i j') := by
  exact supported_mono fun v (hvImpl : v.1 ≠ i ∨ v.2 < j) =>
    (hvImpl.imp id fun h' => lt_of_lt_of_le h' h : v.1 ≠ i ∨ v.2 < j')
theorem mvPolynomialMemSupported_3 {i : Fin n} {l j : ℕ} (h : l < j) :
    (X (i, l) : MvPolynomial (V n) k) ∈ supported k (subMembership i j) := by
  exact X_mem_supported.mpr (Or.inr h)
theorem jNotMemVars {i : Fin n} {j l : ℕ} {f : MvPolynomial (V n) k} (hf : f ∈ supported k (subMembership i j))
    (hl : j ≤ l) : pderiv (i, l) f = 0 := by
  refine pderiv_eq_zero_of_notMem_vars fun hvImpl => ?_
  rcases (mem_supported.mp hf) (Finset.mem_coe.mpr hvImpl) with h1 | h1
  · exact h1 rfl
  · exact absurd h1 (not_lt.mpr hl)
theorem pderivMemSupported {i : Fin n} {j : ℕ} (l : ℕ) {f : MvPolynomial (V n) k}
    (hf : f ∈ supported k (subMembership i j)) : pderiv (i, l) f ∈ supported k (subMembership i j) := by
  refine supportedMembership_2 (fun u _ => ?_) hf
  rcases eq_or_ne u (i, l) with rfl | hu
  · rw [pderiv_X_self]; exact one_mem _
  · rw [pderiv_X_of_ne hu]; exact zero_mem _

private theorem subMembershipIdentity_38 (i : Fin n) (j : ℕ) : subMembership i (j + 1) \ {(i, j)} = subMembership i j := by
  ext ⟨a, b⟩
  simp only [subMembership, Set.mem_diff, Set.mem_setOf_eq, Set.mem_singleton_iff, Prod.mk.injEq]
  by_cases ha : a = i <;> simp [ha] <;> omega

private theorem valueEqZero_957 (δ : Derivation k (MvPolynomial (V n) k) (MvPolynomial (V n) k))
    (P : (MvPolynomial (V n) k)[X]) (h : ∀ r, δ (P.coeff r) = 0) : supportEqUpdate δ P = 0 :=
  Polynomial.ext fun r => by rw [coeffIdentity_59, h, Polynomial.coeff_zero]

section Main
variable (i : Fin n) (D : Derivation k (MvPolynomial (V n) k) (MvPolynomial (V n) k))

theorem rangeIdentity_9 (hrec : ∀ j, 1 ≤ j → ∑ l ∈ Finset.range (j + 1),
      (X (i, l) : MvPolynomial (V n) k) ^ (p ^ (j - l) - 1) * D (X (i, l)) = 0)
    (j : ℕ) (hj : 1 ≤ j) : D (X (i, j)) =
      -∑ l ∈ Finset.range j,
        (X (i, l) : MvPolynomial (V n) k) ^ (p ^ (j - l) - 1) * D (X (i, l)) := by
  have h := hrec j hj
  simp only [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul] at h
  exact eq_neg_of_add_eq_zero_right h
theorem supportedMembership (h0 : D (X (i, 0)) = 1)
    (hrec : ∀ j, 1 ≤ j → ∑ l ∈ Finset.range (j + 1),
      (X (i, l) : MvPolynomial (V n) k) ^ (p ^ (j - l) - 1) * D (X (i, l)) = 0)
    (j : ℕ) : D (X (i, j)) ∈ supported k (subMembership i j) := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · rw [h0]; exact one_mem _
    · rw [rangeIdentity_9 i D hrec j hj]
      refine neg_mem (sum_mem fun l hl => mul_mem (pow_mem (mvPolynomialMemSupported_3
        (Finset.mem_range.mp hl)) _) ?_)
      exact supportedBound (Finset.mem_range.mp hl).le (ih l (Finset.mem_range.mp hl))
theorem addEqMvPolynomial (h0 : D (X (i, 0)) = 1)
    (hrec : ∀ j, 1 ≤ j → ∑ l ∈ Finset.range (j + 1),
      (X (i, l) : MvPolynomial (V n) k) ^ (p ^ (j - l) - 1) * D (X (i, l)) = 0)
    (j : ℕ) : ∃ tendstoGtAtTop ∈ supported k (subMembership i j),
      D (X (i, j + 1)) = -((X (i, j) : MvPolynomial (V n) k) ^ (p - 1) * D (X (i, j))) + tendstoGtAtTop := by
  refine ⟨-∑ l ∈ Finset.range j,
    (X (i, l) : MvPolynomial (V n) k) ^ (p ^ (j + 1 - l) - 1) * D (X (i, l)), ?_, ?_⟩
  · refine neg_mem (sum_mem fun l hl => mul_mem (pow_mem (mvPolynomialMemSupported_3
      (Finset.mem_range.mp hl)) _) ?_)
    exact supportedBound (Finset.mem_range.mp hl).le (supportedMembership i D h0 hrec l)
  · rw [rangeIdentity_9 i D hrec (j + 1) (by omega), Finset.sum_range_succ, Nat.add_sub_cancel_left,
      pow_one]
    ring
theorem supportedMembership_3 (hNeInProof : ∀ v : V n, v.1 ≠ i → D (X v) = 0) (h0 : D (X (i, 0)) = 1)
    (hrec : ∀ j, 1 ≤ j → ∑ l ∈ Finset.range (j + 1),
      (X (i, l) : MvPolynomial (V n) k) ^ (p ^ (j - l) - 1) * D (X (i, l)) = 0)
    {j : ℕ} {f : MvPolynomial (V n) k} (hf : f ∈ supported k (subMembership i j)) :
    D f ∈ supported k (subMembership i j) := by
  refine supportedMembership_2 (fun u hu => ?_) hf
  obtain ⟨a, b⟩ := u
  by_cases ha : a = i
  · rcases (hu : a ≠ i ∨ b < j) with hu | hu
    · exact absurd ha hu
    · rw [ha]; exact supportedBound hu.le (supportedMembership i D h0 hrec b)
  · rw [hNeInProof _ ha]; exact zero_mem _
theorem xEqZero_36 {x : MvPolynomial (V n) k} {m : ℕ} (hm : ¬ p ∣ m)
    (h : x * (m : MvPolynomial (V n) k) = 0) : x = 0 := by
  rcases mul_eq_zero.mp h with h | h
  · exact h
  · exact absurd ((CharP.cast_eq_zero_iff (MvPolynomial (V n) k) p m).mp h) hm
theorem binaryPolynomialLam (hNeInProof : ∀ v : V n, v.1 ≠ i → D (X v) = 0) (h0 : D (X (i, 0)) = 1)
    (hrec : ∀ j, 1 ≤ j → ∑ l ∈ Finset.range (j + 1),
      (X (i, l) : MvPolynomial (V n) k) ^ (p ^ (j - l) - 1) * D (X (i, l)) = 0) :
    ∀ j, ∀ f b : MvPolynomial (V n) k, f ∈ supported k (subMembership i j) → b ∈ supported k (subMembership i j) →
      PderivCondition_2 i b → D f = b * D (X (i, j)) → b = 0 ∧ PderivCondition_2 i f := by
  intro j
  induction j with
  | zero =>
    intro f b hf _ _ hfb
    have h1 : Set.EqOn D (0 : Derivation k _ _) (X '' subMembership i 0) := by
      rintro _ ⟨u, hu, rfl⟩
      rcases (hu : u.1 ≠ i ∨ u.2 < 0) with hu | hu
      · simpa using hNeInProof u hu
      · exact absurd hu (Nat.not_lt_zero _)
    have hD : D f = 0 := by simpa using Derivation.eqOn_adjoin h1 hf
    rw [h0, mul_one] at hfb
    exact ⟨hfb.symm.trans hD, fun l => jNotMemVars hf (Nat.zero_le l)⟩
  | succ j ih =>
    have hvImpl : ((i, j) : V n) ∉ subMembership i j := fun h => h.elim (fun h => h rfl) (lt_irrefl j)
    have hcoefImpl : ∀ g ∈ supported k (subMembership i (j + 1)),
        CoeffCondition_15 (supported k (subMembership i j)) (aevalIdentity_4 (i, j) g) := by
      intro g hg
      have := coeffConditionSupported (v := ((i, j) : V n)) hg
      rwa [subMembershipIdentity_38] at this
    have hpd : ∀ g : MvPolynomial (V n) k, ∀ l, pderiv (i, l) g =
        (supportEqUpdate (pderiv (i, l)) (aevalIdentity_4 (i, j) g)).eval (X (i, j)) +
          (Polynomial.derivative (aevalIdentity_4 (i, j) g)).eval (X (i, j)) * pderiv (i, l) (X (i, j)) := by
      intro g l
      conv_lhs => rw [← aevalIdentityEqF ((i, j) : V n) g]
      exact evalIdentity_126 _ _ _
    have hE : ∀ g ∈ supported k (subMembership i (j + 1)), PderivCondition_2 i g → ∀ r,
        PderivCondition_2 i ((aevalIdentity_4 (i, j) g).coeff r) ∧
          (aevalIdentity_4 (i, j) g).coeff (r + 1) * ((r + 1 : ℕ) : MvPolynomial (V n) k) = 0 := by
      intro g hg hc
      have hG := hcoefImpl g hg
      have hderImpl : Polynomial.derivative (aevalIdentity_4 (i, j) g) = 0 := by
        apply pEqZero_4 hvImpl hG.derivPowerSeries
        have h1 := hpd g j
        rw [hc j, valueEqZero_957 _ _ (fun r => jNotMemVars (hG r) le_rfl), pderiv_X_self,
          Polynomial.eval_zero, zero_add, mul_one] at h1
        exact h1.symm
      intro r
      refine ⟨fun l => ?_, ?_⟩
      · rcases lt_or_ge l j with hl | hl
        · have h1 := hpd g l
          rw [hc l, pderiv_X_of_ne (by simp; omega), mul_zero, add_zero] at h1
          have h2 := pEqZero_4 hvImpl (fun r => by rw [coeffIdentity_59]; exact pderivMemSupported l (hG r))
            h1.symm
          simpa [coeffIdentity_59] using congrArg (Polynomial.coeff · r) h2
        · exact jNotMemVars (hG r) hl
      · simpa [Polynomial.coeff_derivative] using congrArg (Polynomial.coeff · r) hderImpl
    have hF : ∀ g : MvPolynomial (V n) k, (∀ r, PderivCondition_2 i ((aevalIdentity_4 (i, j) g).coeff r)) →
        Polynomial.derivative (aevalIdentity_4 (i, j) g) = 0 → PderivCondition_2 i g := by
      intro g hc hd l
      rw [hpd g l, valueEqZero_957 _ _ (fun r => hc r l), hd]
      simp
    intro f b hf hb hbc hfb
    have hS := hcoefImpl f hf
    have hB := hcoefImpl b hb
    have hc : D (X (i, j)) ∈ supported k (subMembership i j) := supportedMembership i D h0 hrec j
    obtain ⟨tendstoGtAtTop, hr0, hc1⟩ := addEqMvPolynomial i D h0 hrec j
    have polynomialInProof_117 : CoeffCondition_15 (supported k (subMembership i j)) (supportEqUpdate D (aevalIdentity_4 (i, j) f)) := fun r => by
      rw [coeffIdentity_59]; exact supportedMembership_3 i D hNeInProof h0 hrec (hS r)
    have efImpl := evalIdentity_126 D (aevalIdentity_4 (i, j) f) (X (i, j))
    rw [aevalIdentityEqF] at efImpl
    have hEMembership := hE b hb hbc
    have hp2 := (Fact.out : p.Prime).two_le
    have hb0Impl : b = 0 := by
      have hQ := pEqZero_4 hvImpl (((polynomialInProof_117.add (hS.derivPowerSeries.mul (CoeffCondition_15.C hc))).intermediateFieldGt
        (hB.mul (CoeffCondition_15.C hr0))).add ((hB.mul (CoeffCondition_15.polynomialMvPolynomial_16 (p - 1))).mul (CoeffCondition_15.C hc))) (by
          simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
            Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, aevalIdentityEqF]
          rw [hfb, hc1] at efImpl
          linear_combination -efImpl)
      have hunitInProof_5 : aevalIdentity_4 (i, j) b = 0 := by
        refine Polynomial.ext fun r => ?_
        rw [Polynomial.coeff_zero]
        by_cases hr : p ∣ r
        · have hm : ¬ p ∣ r + (p - 1) := fun h => by
            have := Nat.le_of_dvd (by omega) ((Nat.dvd_add_right hr).mp h)
            omega
          have hMatrixBound_2 : (aevalIdentity_4 (i, j) b).coeff (r + (p - 1)) = 0 := by
            obtain ⟨m', hm'⟩ : ∃ m', r + (p - 1) = m' + 1 := ⟨r + (p - 2), by omega⟩
            have := (hEMembership m').2
            rw [← hm'] at this
            exact xEqZero_36 hm this
          have hcast : ((r + (p - 1) + 1 : ℕ) : MvPolynomial (V n) k) = 0 := by
            rw [CharP.cast_eq_zero_iff _ p, add_assoc, Nat.sub_add_cancel (by omega)]
            exact dvd_add hr dvd_rfl
          have h1 := congrArg (Polynomial.coeff · (r + (p - 1))) hQ
          simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_mul_C, coeffIdentity_59,
            Polynomial.coeff_derivative, Polynomial.coeff_mul_X_pow, Polynomial.coeff_zero,
            hMatrixBound_2] at h1
          rw [← Nat.cast_succ, hcast] at h1
          have := ih _ _ (hS _) (neg_mem (hB r))
            (fun l => by rw [map_neg, (hEMembership r).1 l, neg_zero]) (by linear_combination h1)
          exact neg_eq_zero.mp this.1
        · obtain ⟨m', rfl⟩ : ∃ m', r = m' + 1 :=
            ⟨r - 1, by have : r ≠ 0 := fun h => hr (h ▸ dvd_zero p); omega⟩
          exact xEqZero_36 hr (hEMembership m').2
      rw [← aevalIdentityEqF ((i, j) : V n) b, hunitInProof_5, Polynomial.eval_zero]
    subst hb0Impl
    rw [zero_mul] at hfb
    rw [hfb] at efImpl
    have hQ2Impl := pEqZero_4 hvImpl (polynomialInProof_117.add (hS.derivPowerSeries.mul (CoeffCondition_15.C hc))) (by
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
      exact efImpl.symm)
    have key : ∀ m, PderivCondition_2 i ((aevalIdentity_4 (i, j) f).coeff (m + 1)) →
        PderivCondition_2 i ((aevalIdentity_4 (i, j) f).coeff m) ∧
          (aevalIdentity_4 (i, j) f).coeff (m + 1) * ((m + 1 : ℕ) : MvPolynomial (V n) k) = 0 := by
      intro m hm
      have h1 := congrArg (Polynomial.coeff · m) hQ2Impl
      simp only [Polynomial.coeff_add, Polynomial.coeff_mul_C, coeffIdentity_59,
        Polynomial.coeff_derivative, Polynomial.coeff_zero] at h1
      rw [← Nat.cast_succ] at h1
      have := ih _ (-((aevalIdentity_4 (i, j) f).coeff (m + 1) * ((m + 1 : ℕ) : MvPolynomial (V n) k)))
        (hS m) (neg_mem (mul_mem (hS _) (natCast_mem _ _)))
        (fun l => by rw [map_neg, Derivation.leibniz, Derivation.map_natCast, hm l]; simp)
        (by linear_combination h1)
      exact ⟨this.2, neg_eq_zero.mp this.1⟩
    have hallImpl : ∀ t m, (aevalIdentity_4 (i, j) f).natDegree < m + t →
        PderivCondition_2 i ((aevalIdentity_4 (i, j) f).coeff m) := by
      intro t
      induction t with
      | zero =>
        intro m hm
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
        exact fun l => map_zero _
      | succ t hSum => intro m hm; exact (key m (hSum (m + 1) (by omega))).1
    have hAlgebraMapIdentity_65 : ∀ m, PderivCondition_2 i ((aevalIdentity_4 (i, j) f).coeff m) := fun m =>
      hallImpl ((aevalIdentity_4 (i, j) f).natDegree + 1) m (by omega)
    refine ⟨rfl, hF f hAlgebraMapIdentity_65 ?_⟩
    refine Polynomial.ext fun m => ?_
    rw [Polynomial.coeff_derivative, Polynomial.coeff_zero, ← Nat.cast_succ]
    exact (key m (hAlgebraMapIdentity_65 (m + 1))).2
end Main
end XMemSupportedSupportedEqAdjoinXTheory

open XMemSupportedSupportedEqAdjoinXTheory in
theorem pderivEqZero_7 (i : Fin n)
    (D : Derivation k (MvPolynomial (V n) k) (MvPolynomial (V n) k))
    (hNeInProof : ∀ v : V n, v.1 ≠ i → D (X v) = 0) (h0 : D (X (i, 0)) = 1)
    (hrec : ∀ j, 1 ≤ j → ∑ l ∈ Finset.range (j + 1),
      (X (i, l) : MvPolynomial (V n) k) ^ (p ^ (j - l) - 1) * D (X (i, l)) = 0)
    {F : MvPolynomial (V n) k} (hF : D F = 0) (j : ℕ) : pderiv (i, j) F = 0 := by
  have hmem : F ∈ supported k (subMembership i (F.vars.sup (fun v => v.2) + 1)) := by
    rw [mem_supported]
    intro v hvImpl
    show v.1 ≠ i ∨ v.2 < _
    exact Or.inr (Nat.lt_succ_of_le (Finset.le_sup (f := fun v : V n => v.2)
      (Finset.mem_coe.mp hvImpl)))
  exact (binaryPolynomialLam i D hNeInProof h0 hrec _ F 0 hmem (zero_mem _) (fun l => map_zero _)
    (by rw [hF, zero_mul])).2 j
theorem notIrreducible {σ : Type*} [PerfectRing k p] {F : MvPolynomial σ k}
    (h : ∀ v, pderiv v F = 0) : ¬ Irreducible F := by
  classical
  have hdvd : ∀ m ∈ F.support, ∀ v, p ∣ m v := by
    intro m hm v
    rcases Nat.eq_zero_or_pos (m v) with h0 | hpos
    · rw [h0]; exact dvd_zero p
    · have h1 := coeff_pderiv (i := v) F (m - Finsupp.single v 1)
      rw [h v, hahnSeriesEqPowerSeries, Finsupp.sub_add_single_one_cancel hpos.ne', Finsupp.tsub_apply,
        Finsupp.single_eq_same, ← Nat.cast_add_one, Nat.sub_add_cancel hpos] at h1
      exact (CharP.cast_eq_zero_iff k p _).mp
        ((mul_eq_zero.mp h1.symm).resolve_left (mem_support_iff.mp hm))
  have hG : (∑ m ∈ F.support, monomial (Finsupp.mapRange (· / p) (Nat.zero_div p) m)
      ((frobeniusEquiv k p).symm (F.coeff m))) ^ p = F := by
    rw [sum_pow_char]
    conv_rhs => rw [F.as_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hs : p • Finsupp.mapRange (· / p) (Nat.zero_div p) m = m :=
      Finsupp.ext fun v => by simp [Nat.mul_div_cancel' (hdvd m hm v)]
    rw [monomial_pow, frobeniusEquiv_symm_pow_p, hs]
  rw [← hG]
  exact not_irreducible_pow (Fact.out : p.Prime).one_lt.ne'
end WittVectorDegrees
