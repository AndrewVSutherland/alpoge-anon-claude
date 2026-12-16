import Mathlib

set_option autoImplicit false
namespace SiegelOptimalBounds.GaussianRealDistCondition
open MvPolynomial Finset
variable {σ τ : Type}

def lengthInProof (p : MvPolynomial σ ℤ) : ℕ := ∑ m ∈ p.support, (p.coeff m).natAbs

def TotalDegreeCondition (d L : ℕ) (p : MvPolynomial σ ℤ) : Prop := p.totalDegree ≤ d ∧ lengthInProof p ≤ L

theorem len_eqImpl {p : MvPolynomial σ ℤ} {S : Finset (σ →₀ ℕ)} (h : p.support ⊆ S) :
    lengthInProof p = ∑ m ∈ S, (p.coeff m).natAbs :=
  sum_subset h fun m _ hm => by simp [notMem_support_iff.1 hm]

theorem TotalDegreeCondition.mono {d L d' L' : ℕ} {p : MvPolynomial σ ℤ} (h : TotalDegreeCondition d L p) (hd : d ≤ d') (hL : L ≤ L') : TotalDegreeCondition d' L' p :=
  ⟨h.1.trans hd, h.2.trans hL⟩

theorem TotalDegreeCondition.aevalIff (d L : ℕ) : TotalDegreeCondition d L (0 : MvPolynomial σ ℤ) := ⟨by simp, by simp [lengthInProof]⟩

theorem TotalDegreeCondition.add {d L L' : ℕ} {p q : MvPolynomial σ ℤ} (hp : TotalDegreeCondition d L p) (hq : TotalDegreeCondition d L' q) : TotalDegreeCondition d (L + L') (p + q) := by
  classical
  refine ⟨(totalDegree_add p q).trans (max_le hp.1 hq.1), le_trans ?_ (add_le_add hp.2 hq.2)⟩
  rw [len_eqImpl (support_add (p := p) (q := q)), len_eqImpl (p := p) (subset_union_left (s₂ := q.support)),
    len_eqImpl (p := q) (subset_union_right (s₁ := p.support)), ← sum_add_distrib]
  exact sum_le_sum fun m _ => by simpa using Int.natAbs_add_le (p.coeff m) (q.coeff m)

theorem TotalDegreeCondition.smul {d L : ℕ} {p : MvPolynomial σ ℤ} (hp : TotalDegreeCondition d L p) (a : ℤ) : TotalDegreeCondition d (a.natAbs * L) (a • p) := by
  refine ⟨(totalDegree_smul_le a p).trans hp.1, le_trans ?_ (Nat.mul_le_mul_left _ hp.2)⟩
  rw [len_eqImpl (support_smul (a := a) (f := p)), lengthInProof, mul_sum]
  exact sum_le_sum fun m _ => by rw [coeff_smul, smul_eq_mul, Int.natAbs_mul]

theorem TotalDegreeCondition.mprInProof {ι : Type} {d : ℕ} {L : ι → ℕ} {p : ι → MvPolynomial σ ℤ} (S : Finset ι)
    (h : ∀ i ∈ S, TotalDegreeCondition d (L i) (p i)) : TotalDegreeCondition d (∑ i ∈ S, L i) (∑ i ∈ S, p i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using TotalDegreeCondition.aevalIff d 0
  | insert a S ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (h a (mem_insert_self _ _)).add (ih fun i hi => h i (mem_insert_of_mem hi))

theorem TotalDegreeCondition.monomialMemFinsupp (m : σ →₀ ℕ) : TotalDegreeCondition (m.sum fun _ e => e) 1 (monomial m (1 : ℤ)) := by
  classical
  refine ⟨(totalDegree_monomial m one_ne_zero).le, ?_⟩
  rw [len_eqImpl (support_monomial_subset)]; simp

theorem TotalDegreeCondition.natDegreeNeEval {d L d' M : ℕ} {p : MvPolynomial σ ℤ} (hp : TotalDegreeCondition d L p) (ψ : MvPolynomial σ ℤ →+ MvPolynomial τ ℤ)
    (h : ∀ m : σ →₀ ℕ, (m.sum fun _ e => e) ≤ d → TotalDegreeCondition d' M (ψ (MvPolynomial.monomial m 1))) : TotalDegreeCondition d' (L * M) (ψ p) := by
  have e : ψ p = ∑ m ∈ p.support, p.coeff m • ψ (MvPolynomial.monomial m 1) := by
    conv_lhs => rw [p.as_sum, map_sum]
    refine sum_congr rfl fun m _ => ?_
    rw [← map_zsmul, smul_monomial, smul_eq_mul, mul_one]
  rw [e]
  refine (TotalDegreeCondition.mprInProof _ fun m hm => (h m ((le_totalDegree hm).trans hp.1)).smul _).mono le_rfl ?_
  rw [← sum_mul]; exact Nat.mul_le_mul_right _ hp.2

theorem TotalDegreeCondition.mul {d L d' L' : ℕ} {p q : MvPolynomial σ ℤ} (hp : TotalDegreeCondition d L p) (hq : TotalDegreeCondition d' L' q) :
    TotalDegreeCondition (d + d') (L * L') (p * q) := by
  refine hp.natDegreeNeEval (AddMonoidHom.mulRight q) fun m hm => ?_
  have := hq.natDegreeNeEval (d' := d + d') (M := 1) (AddMonoidHom.mulLeft (MvPolynomial.monomial m 1)) fun m' hm' => by
    have h := TotalDegreeCondition.monomialMemFinsupp (m + m')
    rw [Finsupp.sum_add_index' (by simp) (by simp)] at h
    simpa [monomial_mul] using h.mono (add_le_add hm hm') le_rfl
  simpa using this

theorem TotalDegreeCondition.ackMembership : TotalDegreeCondition 0 1 (1 : MvPolynomial σ ℤ) := by simpa using TotalDegreeCondition.monomialMemFinsupp (0 : σ →₀ ℕ)

theorem TotalDegreeCondition.X (i : σ) : TotalDegreeCondition 1 1 (X i : MvPolynomial σ ℤ) := by
  simpa [MvPolynomial.X] using TotalDegreeCondition.monomialMemFinsupp (Finsupp.single i 1)

theorem TotalDegreeCondition.existsCharZeroIsAlgClosed {d L : ℕ} {p : MvPolynomial σ ℤ} (hp : TotalDegreeCondition d L p) : TotalDegreeCondition d L (-p) := by simpa using hp.smul (-1)

theorem TotalDegreeCondition.intermediateFieldGt {d L L' : ℕ} {p q : MvPolynomial σ ℤ} (hp : TotalDegreeCondition d L p) (hq : TotalDegreeCondition d L' q) : TotalDegreeCondition d (L + L') (p - q) := by
  rw [sub_eq_add_neg]; exact hp.add hq.existsCharZeroIsAlgClosed

theorem TotalDegreeCondition.pow {d L : ℕ} {p : MvPolynomial σ ℤ} (hp : TotalDegreeCondition d L p) (n : ℕ) : TotalDegreeCondition (n * d) (L ^ n) (p ^ n) := by
  induction n with
  | zero => simpa using TotalDegreeCondition.ackMembership
  | succ n ih => rw [pow_succ, pow_succ, add_mul, one_mul]; exact ih.mul hp

theorem TotalDegreeCondition.inlMemInr {ι : Type} {d L : ι → ℕ} {p : ι → MvPolynomial σ ℤ} (S : Finset ι)
    (h : ∀ i ∈ S, TotalDegreeCondition (d i) (L i) (p i)) : TotalDegreeCondition (∑ i ∈ S, d i) (∏ i ∈ S, L i) (∏ i ∈ S, p i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using TotalDegreeCondition.ackMembership
  | insert a S ha ih =>
    rw [sum_insert ha, prod_insert ha, prod_insert ha]
    exact (h a (mem_insert_self _ _)).mul (ih fun i hi => h i (mem_insert_of_mem hi))

theorem TotalDegreeCondition.aeval {d L M : ℕ} {p : MvPolynomial σ ℤ} (hp : TotalDegreeCondition d L p) {g : σ → MvPolynomial τ ℤ} (hM : 1 ≤ M)
    (hg : ∀ i, TotalDegreeCondition 1 M (g i)) : TotalDegreeCondition d (L * M ^ d) (aeval g p) := by
  refine hp.natDegreeNeEval (MvPolynomial.aeval g).toRingHom.toAddMonoidHom fun m hm => ?_
  have := TotalDegreeCondition.inlMemInr m.support fun i _ => (hg i).pow (m i)
  rw [prod_pow_eq_pow_sum] at this
  show TotalDegreeCondition d (M ^ d) (MvPolynomial.aeval g (MvPolynomial.monomial m 1))
  rw [aeval_monomial, map_one, one_mul]
  exact this.mono (by simpa [Finsupp.sum] using hm) (Nat.pow_le_pow_right hM hm)

theorem TotalDegreeCondition.det {n : Type} [Fintype n] [DecidableEq n] {d L : ℕ} {A : Matrix n n (MvPolynomial σ ℤ)}
    (h : ∀ i j, TotalDegreeCondition d L (A i j)) :
    TotalDegreeCondition (Fintype.card n * d) ((Fintype.card n).factorial * L ^ Fintype.card n) A.det := by
  rw [Matrix.det_apply]
  have := TotalDegreeCondition.mprInProof (univ : Finset (Equiv.Perm n)) fun π _ =>
    (TotalDegreeCondition.inlMemInr (univ : Finset n) fun i _ => h (π i) i).smul ((Equiv.Perm.sign π : ℤˣ) : ℤ)
  simpa [Fintype.card_perm, Units.smul_def] using this

theorem TotalDegreeCondition.coeff {r d L : ℕ} {p : MvPolynomial (Fin (r + 1)) ℤ} (hp : TotalDegreeCondition d L p) (i : ℕ) :
    TotalDegreeCondition d L ((finSuccEquiv ℤ r p).coeff i) := by
  classical
  constructor
  · by_cases h : (finSuccEquiv ℤ r p).coeff i = 0
    · simp [h]
    · exact le_trans (Nat.le_add_right _ _) ((totalDegree_coeff_finSuccEquiv_add_le p i h).trans hp.1)
  · refine le_trans ?_ hp.2
    have hinj : Function.Injective fun m : Fin r →₀ ℕ => m.cons i := Finsupp.cons_right_injective i
    simp only [lengthInProof, finSuccEquiv_coeff_coeff]
    rw [← sum_image (f := fun m => (p.coeff m).natAbs) (hinj.injOn)]
    refine sum_le_sum_of_subset fun m hm => ?_
    obtain ⟨m', hm', rfl⟩ := mem_image.1 hm
    exact mem_support_coeff_finSuccEquiv.1 hm'

theorem aevalMembership_2 {K : Type} [Field K] (A : Subring K) {π : K} (hπ : π ∈ A) {x : σ → K}
    (hx : ∀ i, π * x i ∈ A) {p : MvPolynomial σ ℤ} {d : ℕ} (hp : p.totalDegree ≤ d) : π ^ d * aeval x p ∈ A := by
  rw [p.as_sum, map_sum, mul_sum]
  refine A.sum_mem fun m hm => ?_
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ((le_totalDegree hm).trans hp)
  have : π ^ ((m.sum fun _ e => e) + k) * MvPolynomial.aeval x (MvPolynomial.monomial m (p.coeff m)) =
      ((p.coeff m : ℤ) : K) * π ^ k * ∏ i ∈ m.support, (π * x i) ^ m i := by
    simp only [aeval_monomial, Finsupp.prod, Finsupp.sum, mul_pow, prod_mul_distrib, prod_pow_eq_pow_sum, pow_add,
      eq_intCast]
    ring
  rw [this]
  exact A.mul_mem (A.mul_mem (intCast_mem A _) (A.pow_mem hπ _)) (A.prod_mem fun i _ => A.pow_mem (hx i) _)

end SiegelOptimalBounds.GaussianRealDistCondition
