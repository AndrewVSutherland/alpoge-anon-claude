module
public import P.EffectiveHeightBounds.WittMinpolySplitting.DepthSplitting

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open MvPolynomial

section natAbsZero

variable {σ : Type*}

def supportCoeff_16 (p : MvPolynomial σ ℤ) : ℕ := ∑ m ∈ p.support, (p.coeff m).natAbs

def TotalDegreeSupportCoeffCondition (D B : ℕ) (p : MvPolynomial σ ℤ) : Prop := p.totalDegree ≤ D ∧ supportCoeff_16 p ≤ B

theorem supportCoeffEqCoeff_15 {p : MvPolynomial σ ℤ} {s : Finset (σ →₀ ℕ)}
    (h : p.support ⊆ s) : supportCoeff_16 p = ∑ m ∈ s, (p.coeff m).natAbs := by
  unfold supportCoeff_16
  refine Finset.sum_subset h fun m _ hm => ?_
  rw [notMem_support_iff.mp hm, Int.natAbs_zero]

theorem coeffLeSupportCoeff_8 (p : MvPolynomial σ ℤ) (m : σ →₀ ℕ) :
    (p.coeff m).natAbs ≤ supportCoeff_16 p := by
  by_cases hm : m ∈ p.support
  · exact Finset.single_le_sum (f := fun m => (p.coeff m).natAbs) (fun _ _ => Nat.zero_le _) hm
  · rw [notMem_support_iff.mp hm, Int.natAbs_zero]
    exact Nat.zero_le _

@[simp] theorem supportCoeffEqZero_3 : supportCoeff_16 (0 : MvPolynomial σ ℤ) = 0 := by
  simp [supportCoeff_16]

theorem supportCoeffEqNatAbs_6 (m : σ →₀ ℕ) (c : ℤ) :
    supportCoeff_16 (monomial m c : MvPolynomial σ ℤ) = c.natAbs := by
  classical
  by_cases hc : c = 0
  · simp [hc, supportCoeff_16]
  · simp [supportCoeff_16, support_monomial, hc]

theorem supportCoeffBound_23 (p q : MvPolynomial σ ℤ) :
    supportCoeff_16 (p + q) ≤ supportCoeff_16 p + supportCoeff_16 q := by
  classical
  rw [supportCoeffEqCoeff_15 (s := p.support ∪ q.support) support_add,
    supportCoeffEqCoeff_15 (s := p.support ∪ q.support) Finset.subset_union_left,
    supportCoeffEqCoeff_15 (s := p.support ∪ q.support) Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => by simpa using Int.natAbs_add_le (p.coeff m) (q.coeff m)

@[simp] theorem supportCoeffIdentity_17 (p : MvPolynomial σ ℤ) : supportCoeff_16 (-p) = supportCoeff_16 p := by
  simp [supportCoeff_16, support_neg]

theorem supportCoeffBound_25 {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    supportCoeff_16 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, supportCoeff_16 (f i) := by
  classical
  refine Finset.induction_on s (by simp) fun a s ha ih => ?_
  rw [Finset.sum_insert ha, Finset.sum_insert ha]
  exact (supportCoeffBound_23 _ _).trans (Nat.add_le_add_left ih _)

theorem supportCoeffBound_28 (p q : MvPolynomial σ ℤ) :
    supportCoeff_16 (p * q) ≤ supportCoeff_16 p * supportCoeff_16 q := by
  classical
  have hp := p.as_sum
  have hq := q.as_sum
  calc supportCoeff_16 (p * q)
      = supportCoeff_16 ((∑ i ∈ p.support, monomial i (p.coeff i)) *
          ∑ j ∈ q.support, monomial j (q.coeff j)) := by rw [← hp, ← hq]
    _ ≤ ∑ i ∈ p.support, ∑ j ∈ q.support,
          supportCoeff_16 (monomial i (p.coeff i) * monomial j (q.coeff j)) := by
        rw [Finset.sum_mul_sum]
        exact (supportCoeffBound_25 _ _).trans (Finset.sum_le_sum fun i _ => supportCoeffBound_25 _ _)
    _ = ∑ i ∈ p.support, ∑ j ∈ q.support, (p.coeff i).natAbs * (q.coeff j).natAbs := by
        simp [supportCoeffEqNatAbs_6, Int.natAbs_mul]
    _ = supportCoeff_16 p * supportCoeff_16 q := by rw [supportCoeff_16, supportCoeff_16, Finset.sum_mul_sum]

theorem supportLeTotalDegree [Fintype σ] (p : MvPolynomial σ ℤ) :
    p.support.card ≤ (p.totalDegree + 1) ^ Fintype.card σ := by
  classical
  calc p.support.card
      ≤ (Fintype.piFinset fun _ : σ => Finset.range (p.totalDegree + 1)).card := by
        refine Finset.card_le_card_of_injOn (fun m => ⇑m) (fun m hm => ?_)
          (fun m _ m' _ h => DFunLike.coe_injective h)
        rw [Finset.mem_coe, Fintype.mem_piFinset]
        intro i
        rw [Finset.mem_range]
        dsimp only
        have h2 := le_totalDegree (Finset.mem_coe.mp hm)
        have h1 : m i ≤ m.sum fun _ e => e := by
          by_cases hi : i ∈ m.support
          · exact Finset.single_le_sum (f := fun i => m i) (fun _ _ => Nat.zero_le _) hi
          · rw [Finsupp.notMem_support_iff.mp hi]
            exact Nat.zero_le _
        omega
    _ = (p.totalDegree + 1) ^ Fintype.card σ := by simp [Fintype.card_piFinset]

end natAbsZero

namespace TotalDegreeSupportCoeffCondition

variable {σ : Type*} {D D' B B' : ℕ} {p q : MvPolynomial σ ℤ}

theorem mono (h : TotalDegreeSupportCoeffCondition D B p) (hD : D ≤ D') (hB : B ≤ B') : TotalDegreeSupportCoeffCondition D' B' p :=
  ⟨h.1.trans hD, h.2.trans hB⟩

theorem coeffLeB (h : TotalDegreeSupportCoeffCondition D B p) (m : σ →₀ ℕ) : |p.coeff m| ≤ B := by
  rw [Int.abs_eq_natAbs]
  exact_mod_cast (coeffLeSupportCoeff_8 p m).trans h.2

theorem aevalIff (D B : ℕ) : TotalDegreeSupportCoeffCondition D B (0 : MvPolynomial σ ℤ) := by
  exact ⟨by simp, by simp⟩

theorem ackMembership (D : ℕ) : TotalDegreeSupportCoeffCondition D 1 (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  rw [← C_1, C_apply, supportCoeffEqNatAbs_6]
  rfl

theorem natAbsMvPolynomial (D : ℕ) (c : ℤ) : TotalDegreeSupportCoeffCondition D c.natAbs (c : MvPolynomial σ ℤ) := by
  rw [← eq_intCast (C : ℤ →+* MvPolynomial σ ℤ) c]
  refine ⟨by rw [totalDegree_C]; exact Nat.zero_le _, ?_⟩
  rw [C_apply, supportCoeffEqNatAbs_6]

theorem X (i : σ) : TotalDegreeSupportCoeffCondition 1 1 (MvPolynomial.X i : MvPolynomial σ ℤ) := by
  refine ⟨by rw [totalDegree_X], ?_⟩
  have : (MvPolynomial.X i : MvPolynomial σ ℤ) = monomial (Finsupp.single i 1) 1 := rfl
  rw [this, supportCoeffEqNatAbs_6]
  rfl

theorem add (hp : TotalDegreeSupportCoeffCondition D B p) (hq : TotalDegreeSupportCoeffCondition D' B' q) :
    TotalDegreeSupportCoeffCondition (max D D') (B + B') (p + q) := by
  exact ⟨(totalDegree_add _ _).trans (max_le_max hp.1 hq.1),
    (supportCoeffBound_23 _ _).trans (Nat.add_le_add hp.2 hq.2)⟩

theorem existsCharZeroIsAlgClosed (hp : TotalDegreeSupportCoeffCondition D B p) : TotalDegreeSupportCoeffCondition D B (-p) := by
  exact ⟨by rw [totalDegree_neg]; exact hp.1, by rw [supportCoeffIdentity_17]; exact hp.2⟩

theorem intermediateFieldGt (hp : TotalDegreeSupportCoeffCondition D B p) (hq : TotalDegreeSupportCoeffCondition D' B' q) :
    TotalDegreeSupportCoeffCondition (max D D') (B + B') (p - q) := by
  rw [sub_eq_add_neg]
  exact hp.add hq.existsCharZeroIsAlgClosed

theorem mul (hp : TotalDegreeSupportCoeffCondition D B p) (hq : TotalDegreeSupportCoeffCondition D' B' q) :
    TotalDegreeSupportCoeffCondition (D + D') (B * B') (p * q) := by
  exact ⟨(totalDegree_mul _ _).trans (Nat.add_le_add hp.1 hq.1),
    (supportCoeffBound_28 _ _).trans (Nat.mul_le_mul hp.2 hq.2)⟩

theorem pow (hp : TotalDegreeSupportCoeffCondition D B p) (n : ℕ) : TotalDegreeSupportCoeffCondition (n * D) (B ^ n) (p ^ n) := by
  induction n with
  | zero => simpa using ackMembership (σ := σ) 0
  | succ n ih =>
    rw [pow_succ, pow_succ, add_mul, one_mul]
    exact ih.mul hp

theorem mprInProof {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ ℤ)
    (h : ∀ i ∈ s, TotalDegreeSupportCoeffCondition D B (f i)) : TotalDegreeSupportCoeffCondition D (s.card * B) (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using aevalIff (σ := σ) D 0
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    have h' := (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
    exact h'.mono (by simp) (by rw [add_mul, one_mul, add_comm])

theorem inlMemInr {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ ℤ)
    (h : ∀ i ∈ s, TotalDegreeSupportCoeffCondition D B (f i)) :
    TotalDegreeSupportCoeffCondition (s.card * D) (B ^ s.card) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using ackMembership (σ := σ) 0
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    have h' := (h a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
    exact h'.mono (by rw [add_mul, one_mul, add_comm]) (by rw [pow_succ, mul_comm])

theorem det {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n (MvPolynomial σ ℤ))
    (h : ∀ i j, TotalDegreeSupportCoeffCondition D B (M i j)) :
    TotalDegreeSupportCoeffCondition (Fintype.card n * D) ((Fintype.card n).factorial * B ^ Fintype.card n) M.det := by
  rw [Matrix.det_apply']
  have htermImpl : ∀ s : Equiv.Perm n, TotalDegreeSupportCoeffCondition (Fintype.card n * D) (B ^ Fintype.card n)
      (((Equiv.Perm.sign s : ℤ) : MvPolynomial σ ℤ) * ∏ i, M (s i) i) := by
    intro s
    have h1 := (natAbsMvPolynomial (σ := σ) 0 (Equiv.Perm.sign s : ℤ)).mul
      (inlMemInr Finset.univ (fun i => M (s i) i) fun i _ => h (s i) i)
    simpa [Int.units_natAbs] using h1
  have h2 := mprInProof Finset.univ _ fun s _ => htermImpl s
  simpa [Fintype.card_perm] using h2

theorem cardInProof_81 [Fintype σ] (hD : p.totalDegree ≤ D) (hB : ∀ m, |p.coeff m| ≤ B) :
    TotalDegreeSupportCoeffCondition D ((D + 1) ^ Fintype.card σ * B) p := by
  refine ⟨hD, ?_⟩
  calc supportCoeff_16 p ≤ ∑ _m ∈ p.support, B := Finset.sum_le_sum fun m _ => by
          have := hB m
          rw [Int.abs_eq_natAbs] at this
          exact_mod_cast this
    _ = p.support.card * B := by simp
    _ ≤ (p.totalDegree + 1) ^ Fintype.card σ * B := Nat.mul_le_mul_right _ (supportLeTotalDegree p)
    _ ≤ (D + 1) ^ Fintype.card σ * B :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)

end TotalDegreeSupportCoeffCondition

section mulInverseCancel

variable {ι : Type} (T : ι → Prop) [DecidablePred T]

theorem sumBound_161 (m : ι →₀ ℕ) : sumInProof_6 T m ≤ m.sum fun _ e => e := by
  unfold sumInProof_6 Finsupp.sum
  exact Finset.sum_le_sum fun i _ => by dsimp only; split_ifs <;> omega

theorem totalDegreeBound_28 (E : MvPolynomial ι ℤ) :
    supportSup_5 T E ≤ E.totalDegree := by
  unfold supportSup_5
  exact Finset.sup_le fun m hm => (sumBound_161 T m).trans (le_totalDegree hm)

theorem TotalDegreeSupportCoeffCondition.mvPolynomialInProof_294 {D B : ℕ} {E : MvPolynomial ι ℤ} (h : TotalDegreeSupportCoeffCondition D B E) (n : ι) (K : ℕ) :
    TotalDegreeSupportCoeffCondition (D + K) B (mvPolynomialInProof_294 T n K E) := by
  refine ⟨?_, ?_⟩
  · unfold Arithmetic.AbelianHeights.mvPolynomialInProof_294
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
    refine (totalDegree_monomial_le _ _).trans ?_
    rw [Finsupp.sum_add_index' (by simp) (by intros; rfl), Finsupp.sum_single_index rfl]
    have h1 := le_totalDegree hm
    have h2 := h.1
    have h3 : (m.sum fun _ => id) = m.sum fun _ e => e := rfl
    have h4 : id (K - sumInProof_6 T m) = K - sumInProof_6 T m := rfl
    omega
  · unfold Arithmetic.AbelianHeights.mvPolynomialInProof_294
    refine (supportCoeffBound_25 _ _).trans ?_
    simp only [supportCoeffEqNatAbs_6]
    exact h.2

theorem TotalDegreeSupportCoeffCondition.mvPolynomialInProof_109 {D B : ℕ} {E : MvPolynomial ι ℤ} (h : TotalDegreeSupportCoeffCondition D B E) (n : ι) :
    TotalDegreeSupportCoeffCondition (2 * D) B (mvPolynomialInProof_109 T n E) := by
  have h1 := h.mvPolynomialInProof_294 T n (supportSup_5 T E)
  have h2 := totalDegreeBound_28 T E
  have h3 := h.1
  exact h1.mono (by omega) le_rfl

end mulInverseCancel

end Arithmetic.AbelianHeights

