module
public import P.EffectiveHeightBounds.WittMinpolySplitting.NatAbsZeroSupport

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open Polynomial

section asSumSupportCMulXPow

variable {σ : Type*}

def supportCoeff_26 (P : (MvPolynomial σ ℤ)[X]) : ℕ := ∑ n ∈ P.support, supportCoeff_16 (P.coeff n)

def NatDegreeCoeffCondition_18 (D B : ℕ) (P : (MvPolynomial σ ℤ)[X]) : Prop :=
  P.natDegree ≤ D ∧ (∀ n, (P.coeff n).totalDegree ≤ D) ∧ supportCoeff_26 P ≤ B

private theorem supportCoeffEqCoeff_18 {P : (MvPolynomial σ ℤ)[X]} {s : Finset ℕ}
    (h : P.support ⊆ s) : supportCoeff_26 P = ∑ n ∈ s, supportCoeff_16 (P.coeff n) := by
  unfold supportCoeff_26
  refine Finset.sum_subset h fun n _ hn => ?_
  rw [notMem_support_iff.mp hn, supportCoeffEqZero_3]

theorem coeffLeSupportCoeff_5 (P : (MvPolynomial σ ℤ)[X]) (n : ℕ) :
    supportCoeff_16 (P.coeff n) ≤ supportCoeff_26 P := by
  by_cases hn : n ∈ P.support
  · exact Finset.single_le_sum (f := fun n => supportCoeff_16 (P.coeff n)) (fun _ _ => Nat.zero_le _) hn
  · rw [notMem_support_iff.mp hn, supportCoeffEqZero_3]
    exact Nat.zero_le _

theorem supportCoeffBound_48 (P Q : (MvPolynomial σ ℤ)[X]) :
    supportCoeff_26 (P + Q) ≤ supportCoeff_26 P + supportCoeff_26 Q := by
  classical
  rw [supportCoeffEqCoeff_18 (s := P.support ∪ Q.support) support_add,
    supportCoeffEqCoeff_18 (s := P.support ∪ Q.support) Finset.subset_union_left,
    supportCoeffEqCoeff_18 (s := P.support ∪ Q.support) Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun n _ => by rw [coeff_add]; exact supportCoeffBound_23 _ _

@[simp] theorem supportCoeffIdentity_14 (P : (MvPolynomial σ ℤ)[X]) : supportCoeff_26 (-P) = supportCoeff_26 P := by
  simp [supportCoeff_26, support_neg]

theorem supportCoeffBound_66 {ι : Type*} (s : Finset ι) (f : ι → (MvPolynomial σ ℤ)[X]) :
    supportCoeff_26 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, supportCoeff_26 (f i) := by
  classical
  refine Finset.induction_on s (by simp [supportCoeff_26]) fun a s ha ih => ?_
  rw [Finset.sum_insert ha, Finset.sum_insert ha]
  exact (supportCoeffBound_48 _ _).trans (Nat.add_le_add_left ih _)

theorem supportCoeffIdentity_22 (p : MvPolynomial σ ℤ) (n : ℕ) :
    supportCoeff_26 (C p * X ^ n) = supportCoeff_16 p := by
  rw [supportCoeffEqCoeff_18 (support_C_mul_X_pow_subset n p), Finset.sum_singleton,
    coeff_C_mul_X_pow]
  simp

theorem supportCoeffBound_64 (P Q : (MvPolynomial σ ℤ)[X]) :
    supportCoeff_26 (P * Q) ≤ supportCoeff_26 P * supportCoeff_26 Q := by
  classical
  have hP := P.as_sum_support_C_mul_X_pow
  have hQ := Q.as_sum_support_C_mul_X_pow
  calc supportCoeff_26 (P * Q)
      = supportCoeff_26 ((∑ i ∈ P.support, C (P.coeff i) * X ^ i) *
          ∑ j ∈ Q.support, C (Q.coeff j) * X ^ j) := by rw [← hP, ← hQ]
    _ ≤ ∑ i ∈ P.support, ∑ j ∈ Q.support,
          supportCoeff_26 (C (P.coeff i) * X ^ i * (C (Q.coeff j) * X ^ j)) := by
        rw [Finset.sum_mul_sum]
        exact (supportCoeffBound_66 _ _).trans (Finset.sum_le_sum fun i _ => supportCoeffBound_66 _ _)
    _ = ∑ i ∈ P.support, ∑ j ∈ Q.support, supportCoeff_16 (P.coeff i * Q.coeff j) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [show C (P.coeff i) * X ^ i * (C (Q.coeff j) * X ^ j) =
          C (P.coeff i * Q.coeff j) * X ^ (i + j) by rw [C_mul, pow_add]; ring,
          supportCoeffIdentity_22]
    _ ≤ ∑ i ∈ P.support, ∑ j ∈ Q.support, supportCoeff_16 (P.coeff i) * supportCoeff_16 (Q.coeff j) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => supportCoeffBound_28 _ _
    _ = supportCoeff_26 P * supportCoeff_26 Q := by rw [supportCoeff_26, supportCoeff_26, Finset.sum_mul_sum]

end asSumSupportCMulXPow

namespace NatDegreeCoeffCondition_18

variable {σ : Type*} {D D' B B' : ℕ} {P Q : (MvPolynomial σ ℤ)[X]}

theorem mono (h : NatDegreeCoeffCondition_18 D B P) (hD : D ≤ D') (hB : B ≤ B') : NatDegreeCoeffCondition_18 D' B' P :=
  ⟨h.1.trans hD, fun n => (h.2.1 n).trans hD, h.2.2.trans hB⟩

theorem coeff (h : NatDegreeCoeffCondition_18 D B P) (n : ℕ) : TotalDegreeSupportCoeffCondition D B (P.coeff n) := by
  exact ⟨h.2.1 n, (coeffLeSupportCoeff_5 P n).trans h.2.2⟩

private theorem maxPolynomial_2 {p : MvPolynomial σ ℤ} (h : TotalDegreeSupportCoeffCondition D B p) (n : ℕ) :
    NatDegreeCoeffCondition_18 (max D n) B (Polynomial.C p * Polynomial.X ^ n) := by
  refine ⟨(natDegree_C_mul_X_pow_le p n).trans (le_max_right _ _), fun m => ?_, ?_⟩
  · rw [coeff_C_mul_X_pow]
    split_ifs
    · exact h.1.trans (le_max_left _ _)
    · simp
  · rw [supportCoeffIdentity_22]
    exact h.2

theorem aevalIff (D B : ℕ) : NatDegreeCoeffCondition_18 D B (0 : (MvPolynomial σ ℤ)[X]) := by
  exact ⟨by simp, fun n => by simp, by simp [supportCoeff_26]⟩

theorem ackMembership (D : ℕ) : NatDegreeCoeffCondition_18 D 1 (1 : (MvPolynomial σ ℤ)[X]) := by
  simpa using maxPolynomial_2 (TotalDegreeSupportCoeffCondition.ackMembership (σ := σ) D) 0

theorem C {p : MvPolynomial σ ℤ} (h : TotalDegreeSupportCoeffCondition D B p) : NatDegreeCoeffCondition_18 D B (Polynomial.C p) := by
  simpa using maxPolynomial_2 h 0

theorem natAbsMvPolynomial (D : ℕ) (c : ℤ) : NatDegreeCoeffCondition_18 D c.natAbs (c : (MvPolynomial σ ℤ)[X]) := by
  rw [← map_intCast (Polynomial.C (R := MvPolynomial σ ℤ)) c]
  simpa using maxPolynomial_2 (TotalDegreeSupportCoeffCondition.natAbsMvPolynomial (σ := σ) D c) 0

theorem X : NatDegreeCoeffCondition_18 1 1 (Polynomial.X : (MvPolynomial σ ℤ)[X]) := by
  simpa using maxPolynomial_2 (TotalDegreeSupportCoeffCondition.ackMembership (σ := σ) 1) 1

theorem maxPolynomial {p : MvPolynomial σ ℤ} (h : TotalDegreeSupportCoeffCondition D B p) (n : ℕ) :
    NatDegreeCoeffCondition_18 (max D n) B (Polynomial.C p * Polynomial.X ^ n) := by
  exact maxPolynomial_2 h n

theorem add (hP : NatDegreeCoeffCondition_18 D B P) (hQ : NatDegreeCoeffCondition_18 D' B' Q) :
    NatDegreeCoeffCondition_18 (max D D') (B + B') (P + Q) := by
  refine ⟨(natDegree_add_le _ _).trans (max_le_max hP.1 hQ.1), fun n => ?_,
    (supportCoeffBound_48 _ _).trans (Nat.add_le_add hP.2.2 hQ.2.2)⟩
  rw [coeff_add]
  exact (MvPolynomial.totalDegree_add _ _).trans (max_le_max (hP.2.1 n) (hQ.2.1 n))

theorem existsCharZeroIsAlgClosed (hP : NatDegreeCoeffCondition_18 D B P) : NatDegreeCoeffCondition_18 D B (-P) := by
  refine ⟨by rw [natDegree_neg]; exact hP.1, fun n => ?_, by rw [supportCoeffIdentity_14]; exact hP.2.2⟩
  rw [coeff_neg, MvPolynomial.totalDegree_neg]
  exact hP.2.1 n

theorem intermediateFieldGt (hP : NatDegreeCoeffCondition_18 D B P) (hQ : NatDegreeCoeffCondition_18 D' B' Q) :
    NatDegreeCoeffCondition_18 (max D D') (B + B') (P - Q) := by
  rw [sub_eq_add_neg]
  exact hP.add hQ.existsCharZeroIsAlgClosed

theorem mul (hP : NatDegreeCoeffCondition_18 D B P) (hQ : NatDegreeCoeffCondition_18 D' B' Q) :
    NatDegreeCoeffCondition_18 (D + D') (B * B') (P * Q) := by
  refine ⟨natDegree_mul_le.trans (Nat.add_le_add hP.1 hQ.1), fun n => ?_,
    (supportCoeffBound_64 _ _).trans (Nat.mul_le_mul hP.2.2 hQ.2.2)⟩
  rw [coeff_mul]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun x _ => ?_)
  exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add (hP.2.1 _) (hQ.2.1 _))

theorem pow (hP : NatDegreeCoeffCondition_18 D B P) (n : ℕ) : NatDegreeCoeffCondition_18 (n * D) (B ^ n) (P ^ n) := by
  induction n with
  | zero => simpa using ackMembership (σ := σ) 0
  | succ n ih =>
    rw [pow_succ, pow_succ, add_mul, one_mul]
    exact ih.mul hP

theorem mprInProof {ι : Type*} (s : Finset ι) (f : ι → (MvPolynomial σ ℤ)[X])
    (h : ∀ i ∈ s, NatDegreeCoeffCondition_18 D B (f i)) : NatDegreeCoeffCondition_18 D (s.card * B) (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using aevalIff (σ := σ) D 0
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    have h' := (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
    exact h'.mono (by simp) (by rw [add_mul, one_mul, add_comm])

theorem inlMemInr {ι : Type*} (s : Finset ι) (f : ι → (MvPolynomial σ ℤ)[X])
    (h : ∀ i ∈ s, NatDegreeCoeffCondition_18 D B (f i)) :
    NatDegreeCoeffCondition_18 (s.card * D) (B ^ s.card) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using ackMembership (σ := σ) 0
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    have h' := (h a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
    exact h'.mono (by rw [add_mul, one_mul, add_comm]) (by rw [pow_succ, mul_comm])

private theorem sumMembership_80 {ι : Type*} (s : Finset ι) (f : ι → (MvPolynomial σ ℤ)[X]) (b : ι → ℕ)
    (h : ∀ i ∈ s, NatDegreeCoeffCondition_18 D (b i) (f i)) : NatDegreeCoeffCondition_18 D (∑ i ∈ s, b i) (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using aevalIff (σ := σ) D 0
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    exact (h1.add h2).mono (by simp) le_rfl

private theorem sumMemProd_17 {ι : Type*} (s : Finset ι) (f : ι → (MvPolynomial σ ℤ)[X])
    (d b : ι → ℕ) (h : ∀ i ∈ s, NatDegreeCoeffCondition_18 (d i) (b i) (f i)) :
    NatDegreeCoeffCondition_18 (∑ i ∈ s, d i) (∏ i ∈ s, b i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using ackMembership (σ := σ) 0
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private theorem coeffInProof_40 (hP : NatDegreeCoeffCondition_18 D B P) (n : ℕ) :
    TotalDegreeSupportCoeffCondition D (supportCoeff_16 (P.coeff n)) (P.coeff n) :=
  ⟨hP.2.1 n, le_rfl⟩

theorem derivPowerSeries (hP : NatDegreeCoeffCondition_18 D B P) : NatDegreeCoeffCondition_18 D (D * B) (Polynomial.derivative P) := by
  have htermImpl : ∀ n ∈ P.support, NatDegreeCoeffCondition_18 D (D * supportCoeff_16 (P.coeff n))
      (Polynomial.C (P.coeff n * (n : MvPolynomial σ ℤ)) * Polynomial.X ^ (n - 1)) := by
    intro n hn
    have hnDImpl : n ≤ D := (le_natDegree_of_mem_supp n hn).trans hP.1
    have hcast : TotalDegreeSupportCoeffCondition 0 n ((n : ℤ) : MvPolynomial σ ℤ) := by
      simpa using TotalDegreeSupportCoeffCondition.natAbsMvPolynomial (σ := σ) 0 (n : ℤ)
    have hm : TotalDegreeSupportCoeffCondition D (supportCoeff_16 (P.coeff n) * n) (P.coeff n * (n : MvPolynomial σ ℤ)) := by
      have := (coeffInProof_40 hP n).mul hcast
      simpa using this
    refine (maxPolynomial hm (n - 1)).mono (by omega) ?_
    rw [mul_comm]
    exact Nat.mul_le_mul_right _ hnDImpl
  have hs := sumMembership_80 _ _ _ htermImpl
  rw [Polynomial.derivative_apply, Polynomial.sum_def]
  refine hs.mono le_rfl ?_
  rw [← Finset.mul_sum]
  exact Nat.mul_le_mul_left _ hP.2.2

theorem comp (hP : NatDegreeCoeffCondition_18 D B P) (hQ : NatDegreeCoeffCondition_18 D' B' Q) :
    NatDegreeCoeffCondition_18 (D + D * D') (B * (B' + 1) ^ D) (P.comp Q) := by
  have htermImpl : ∀ e ∈ P.support, NatDegreeCoeffCondition_18 (D + D * D') (supportCoeff_16 (P.coeff e) * (B' + 1) ^ D)
      (Polynomial.C (P.coeff e) * Q ^ e) := by
    intro e he
    have hLeNatDegreeOfMemSuppIdentity : e ≤ D := (le_natDegree_of_mem_supp e he).trans hP.1
    refine ((C (coeffInProof_40 hP e)).mul (hQ.pow e)).mono ?_ ?_
    · exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hLeNatDegreeOfMemSuppIdentity) _
    · exact Nat.mul_le_mul_left _
        ((Nat.pow_le_pow_left (Nat.le_succ B') e).trans
          (Nat.pow_le_pow_right (Nat.succ_pos B') hLeNatDegreeOfMemSuppIdentity))
  have hs := sumMembership_80 _ _ _ htermImpl
  rw [Polynomial.comp_eq_sum_left, Polynomial.sum_def]
  refine hs.mono le_rfl ?_
  rw [← Finset.sum_mul]
  exact Nat.mul_le_mul_right _ hP.2.2

private theorem polynomialIdentity_108 {c q : (MvPolynomial σ ℤ)[X]} (hc : c.Monic)
    (hq : q.natDegree ≤ c.natDegree) :
    q %ₘ c = q - Polynomial.C (q.coeff c.natDegree) * c := by
  refine (Polynomial.div_modByMonic_unique (Polynomial.C (q.coeff c.natDegree)) _ hc
    ⟨by ring, ?_⟩).2
  rw [Polynomial.degree_eq_natDegree hc.ne_zero, Polynomial.degree_lt_iff_coeff_zero]
  intro m hm
  rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul]
  rcases hm.eq_or_lt with h | h
  · subst h; rw [hc.coeff_natDegree, mul_one, sub_self]
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hq.trans_lt h),
      Polynomial.coeff_eq_zero_of_natDegree_lt h, mul_zero, sub_zero]

private theorem polynomialBound_66 {c : (MvPolynomial σ ℤ)[X]} (hc : c.Monic) (hc1 : c ≠ 1)
    (hcs : NatDegreeCoeffCondition_18 D' B' c) (n : ℕ) :
    (Polynomial.X ^ n %ₘ c).natDegree ≤ D' ∧
      (∀ k, ((Polynomial.X ^ n %ₘ c).coeff k).totalDegree ≤ n * D') ∧
      supportCoeff_26 (Polynomial.X ^ n %ₘ c) ≤ (B' + 1) ^ n := by
  have hdegImpl : ∀ p : (MvPolynomial σ ℤ)[X], (p %ₘ c).natDegree ≤ D' :=
    fun p => (Polynomial.natDegree_modByMonic_le p hc).trans hcs.1
  induction n with
  | zero =>
    have hpos : 0 < c.natDegree := by
      rcases Nat.eq_zero_or_pos c.natDegree with h | h
      · exact absurd (Polynomial.eq_one_of_monic_natDegree_zero hc h) hc1
      · exact h
    have h1 : (1 : (MvPolynomial σ ℤ)[X]) %ₘ c = 1 := by
      rw [Polynomial.modByMonic_eq_self_iff hc, Polynomial.degree_one,
        Polynomial.degree_eq_natDegree hc.ne_zero]
      exact_mod_cast hpos
    rw [pow_zero, h1]
    refine ⟨by simp, fun k => ?_, by simpa using (ackMembership (σ := σ) 0).2.2⟩
    rw [Polynomial.coeff_one]
    split_ifs <;> simp
  | succ n ih =>
    obtain ⟨_, ihc, hIhc⟩ := ih
    set r := Polynomial.X ^ n %ₘ c with hr
    have hlt : r.natDegree < c.natDegree := Polynomial.natDegree_modByMonic_lt _ hc hc1
    have hxr : (Polynomial.X * r).natDegree ≤ c.natDegree := by
      refine (Polynomial.natDegree_mul_le).trans ?_
      have : (Polynomial.X : (MvPolynomial σ ℤ)[X]).natDegree ≤ 1 := Polynomial.natDegree_X_le
      omega
    have hstepImpl : Polynomial.X ^ (n + 1) %ₘ c = (Polynomial.X * r) %ₘ c := by
      have hdivImpl := Polynomial.modByMonic_add_div (Polynomial.X ^ n) c
      rw [← hr] at hdivImpl
      have hx : Polynomial.X ^ (n + 1) =
          Polynomial.X * r + c * (Polynomial.X * (Polynomial.X ^ n /ₘ c)) := by
        linear_combination (-Polynomial.X : (MvPolynomial σ ℤ)[X]) * hdivImpl
      rw [hx, Polynomial.add_modByMonic,
        (Polynomial.modByMonic_eq_zero_iff_dvd hc).2 (dvd_mul_right _ _), add_zero]
    have hxc : ∀ k, ((Polynomial.X * r).coeff k).totalDegree ≤ n * D' := by
      intro k
      rcases k with _ | k
      · simp
      · rw [Polynomial.coeff_X_mul]; exact ihc k
    have hxs : supportCoeff_26 (Polynomial.X * r) ≤ (B' + 1) ^ n := by
      refine (supportCoeffBound_64 _ _).trans ?_
      have := (X (σ := σ)).2.2
      calc supportCoeff_26 Polynomial.X * supportCoeff_26 r ≤ 1 * supportCoeff_26 r := Nat.mul_le_mul_right _ this
        _ ≤ (B' + 1) ^ n := by rw [one_mul]; exact hIhc
    have hq := polynomialIdentity_108 hc hxr
    set q := Polynomial.X * r
    set a := q.coeff c.natDegree
    have ha : supportCoeff_16 a ≤ (B' + 1) ^ n := (coeffLeSupportCoeff_5 q _).trans hxs
    refine ⟨hdegImpl _, fun k => ?_, ?_⟩
    · rw [hstepImpl, hq, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
      · exact (hxc k).trans (Nat.mul_le_mul_right _ (Nat.le_succ n))
      · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        have h1 := hcs.2.1 k
        have h2 : a.totalDegree ≤ n * D' := hxc _
        rw [Nat.succ_mul]; omega
    · rw [hstepImpl, hq]
      refine (supportCoeffBound_48 _ _).trans ?_
      rw [sub_eq_add_neg] at *
      rw [supportCoeffIdentity_14]
      have arithmeticSubmoduleMatrix_87 : supportCoeff_26 (Polynomial.C a) ≤ supportCoeff_16 a :=
        (C (σ := σ) (D := a.totalDegree) ⟨le_rfl, le_rfl⟩).2.2
      have hmul := (supportCoeffBound_64 (Polynomial.C a) c).trans
        (Nat.mul_le_mul (arithmeticSubmoduleMatrix_87.trans ha) hcs.2.2)
      calc supportCoeff_26 q + supportCoeff_26 (Polynomial.C a * c)
          ≤ (B' + 1) ^ n + (B' + 1) ^ n * B' := Nat.add_le_add hxs hmul
        _ = (B' + 1) ^ (n + 1) := by ring

theorem divModByMonicUnique {c : (MvPolynomial σ ℤ)[X]} (hc : c.Monic) (hcs : NatDegreeCoeffCondition_18 D' B' c)
    (hP : NatDegreeCoeffCondition_18 D B P) :
    NatDegreeCoeffCondition_18 ((D + 1) * (D' + 1)) (B * (B' + 1) ^ D) (P %ₘ c) := by
  by_cases hc1 : c = 1
  · subst hc1; rw [Polynomial.modByMonic_one]; exact aevalIff _ _
  have htermImpl : ∀ n ∈ P.support, NatDegreeCoeffCondition_18 ((D + 1) * (D' + 1))
      (supportCoeff_16 (P.coeff n) * (B' + 1) ^ D)
      (Polynomial.C (P.coeff n) * (Polynomial.X ^ n %ₘ c)) := by
    intro n hn
    have hnDImpl : n ≤ D := (le_natDegree_of_mem_supp n hn).trans hP.1
    obtain ⟨h1, h2, h3⟩ := polynomialBound_66 hc hc1 hcs n
    have hr : NatDegreeCoeffCondition_18 (max D' (n * D')) ((B' + 1) ^ n) (Polynomial.X ^ n %ₘ c) :=
      ⟨h1.trans (le_max_left _ _), fun k => (h2 k).trans (le_max_right _ _), h3⟩
    refine ((C (coeffInProof_40 hP n)).mul hr).mono ?_ ?_
    · have : n * D' ≤ D * D' := Nat.mul_le_mul_right _ hnDImpl
      have : max D' (n * D') ≤ D * D' + D' := max_le (by omega) (by omega)
      nlinarith
    · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos B') hnDImpl)
  have hs := sumMembership_80 _ _ _ htermImpl
  have hsum : P %ₘ c = ∑ n ∈ P.support, Polynomial.C (P.coeff n) * (Polynomial.X ^ n %ₘ c) := by
    conv_lhs => rw [Polynomial.as_sum_support_C_mul_X_pow P]
    induction P.support using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.add_modByMonic, ih,
        Polynomial.C_mul', Polynomial.C_mul', Polynomial.smul_modByMonic]
  rw [hsum]
  refine hs.mono le_rfl ?_
  rw [← Finset.sum_mul]
  exact Nat.mul_le_mul_right _ hP.2.2

theorem aeval {τ : Type*} [Finite τ] (G : MvPolynomial τ ℤ) (x : τ → (MvPolynomial σ ℤ)[X])
    (hx : ∀ v, NatDegreeCoeffCondition_18 D B (x v)) :
    NatDegreeCoeffCondition_18 (G.totalDegree * D) (supportCoeff_16 G * (B + 1) ^ G.totalDegree)
      (MvPolynomial.aeval x G) := by
  classical
  have := Fintype.ofFinite τ
  have htermImpl : ∀ m ∈ G.support, NatDegreeCoeffCondition_18 (G.totalDegree * D)
      ((G.coeff m).natAbs * (B + 1) ^ G.totalDegree)
      (algebraMap ℤ (MvPolynomial σ ℤ)[X] (G.coeff m) * ∏ v, x v ^ m v) := by
    intro m hm
    have hdegImpl : (∑ v, m v) ≤ G.totalDegree := by
      have := MvPolynomial.le_totalDegree hm
      rwa [Finsupp.sum_fintype _ _ (by simp)] at this
    have hprodImpl := sumMemProd_17 Finset.univ (fun v => x v ^ m v) (fun v => m v * D)
      (fun v => B ^ m v) (fun v _ => (hx v).pow (m v))
    rw [← Finset.sum_mul, Finset.prod_pow_eq_pow_sum] at hprodImpl
    have hc : NatDegreeCoeffCondition_18 0 (G.coeff m).natAbs
        (algebraMap ℤ (MvPolynomial σ ℤ)[X] (G.coeff m)) := by
      rw [eq_intCast]; exact natAbsMvPolynomial 0 _
    refine (hc.mul hprodImpl).mono ?_ ?_
    · simpa using Nat.mul_le_mul_right D hdegImpl
    · exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (Nat.le_succ B) _).trans
        (Nat.pow_le_pow_right (Nat.succ_pos B) hdegImpl))
  have hs := sumMembership_80 _ _ _ htermImpl
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine hs.mono le_rfl ?_
  rw [← Finset.sum_mul]
  exact le_rfl

end NatDegreeCoeffCondition_18

end Arithmetic.AbelianHeights
