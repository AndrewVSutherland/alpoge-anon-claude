import P.AbcPolynomialMethod.Specialization.ArithmeticCondition
import P.AbcPolynomialMethod.Specialization.NatDegree

section

noncomputable section
namespace ExplicitBounds.NumberFieldAbc.GrowthSteps
open Arithmetic Arithmetic.V MvPolynomial Arithmetic.V.EffectiveForm
open Fintype (card)

section Size
variable {ι : Type}

private def supportCoeff_2 (P : MvPolynomial ι ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

private theorem supportCoeffEqCoeff_5 {P : MvPolynomial ι ℤ} {s : Finset (ι →₀ ℕ)}
    (h : P.support ⊆ s) : supportCoeff_2 P = ∑ a ∈ s, (P.coeff a).natAbs :=
  Finset.sum_subset h fun a _ ha => by rw [notMem_support_iff.mp ha, Int.natAbs_zero]

private theorem supportCoeffBound_6 (P Q : MvPolynomial ι ℤ) :
    supportCoeff_2 (P + Q) ≤ supportCoeff_2 P + supportCoeff_2 Q := by
  classical
  rw [supportCoeffEqCoeff_5 support_add,
    supportCoeffEqCoeff_5 (show P.support ⊆ P.support ∪ Q.support from Finset.subset_union_left),
    supportCoeffEqCoeff_5 (show Q.support ⊆ P.support ∪ Q.support from Finset.subset_union_right),
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by simpa using Int.natAbs_add_le (P.coeff a) (Q.coeff a)

private theorem supportCoeffBound_4 {κ : Type*} (s : Finset κ) (f : κ → MvPolynomial ι ℤ) :
    supportCoeff_2 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, supportCoeff_2 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [supportCoeff_2]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (supportCoeffBound_6 _ _).trans (by omega)

private theorem supportCoeffLeNatAbs_2 (a : ι →₀ ℕ) (c : ℤ) : supportCoeff_2 (monomial a c) ≤ c.natAbs := by
  classical
  rw [supportCoeffEqCoeff_5 support_monomial_subset, Finset.sum_singleton, coeff_monomial]
  simp

private theorem supportCoeffBound_8 (P Q : MvPolynomial ι ℤ) :
    supportCoeff_2 (P * Q) ≤ supportCoeff_2 P * supportCoeff_2 Q := by
  have h : P * Q = ∑ a ∈ P.support, ∑ b ∈ Q.support, monomial (a + b) (P.coeff a * Q.coeff b) := by
    conv_lhs => rw [P.as_sum, Q.as_sum]
    simp only [Finset.sum_mul_sum, monomial_mul_monomial]
  rw [h]
  refine (supportCoeffBound_4 _ _).trans ?_
  refine (Finset.sum_le_sum fun a _ => (supportCoeffBound_4 _ _).trans
    (Finset.sum_le_sum fun b _ => (supportCoeffLeNatAbs_2 _ _).trans (Int.natAbs_mul _ _).le)).trans ?_
  rw [supportCoeff_2, supportCoeff_2, Finset.sum_mul_sum]

private theorem boundedDegree {a b : ℕ} {P : MvPolynomial ι ℤ} (hP : Bounded a P) (h : a ≤ b) :
    Bounded b P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private theorem boundedDegreeMvPolynomial_3 (a : ℕ) : Bounded a (0 : MvPolynomial ι ℤ) := by
  simp [Bounded]

private theorem boundedDegreeMvPolynomial_4 {a : ℕ} {n : ℤ} (h : n.natAbs ≤ 2 ^ a) :
    Bounded a (C n : MvPolynomial ι ℤ) := by
  refine ⟨by rw [totalDegree_C]; exact Nat.zero_le _, ?_⟩
  have := (supportCoeffLeNatAbs_2 (0 : ι →₀ ℕ) n).trans h
  rwa [← C_apply] at this

private theorem boundedDegreeMvPolynomial_2 : Bounded 0 (1 : MvPolynomial ι ℤ) := by
  simpa using boundedDegreeMvPolynomial_4 (ι := ι) (a := 0) (n := 1) (by norm_num)

private theorem boundedDegreeMvPolynomial (i : ι) : Bounded 1 (X i : MvPolynomial ι ℤ) := by
  refine ⟨(totalDegree_X i).le, ?_⟩
  have := supportCoeffLeNatAbs_2 (Finsupp.single i 1) (1 : ℤ)
  rw [← X_pow_eq_monomial, pow_one] at this
  exact this.trans (by norm_num)

private theorem boundedDegree_5 {a : ℕ} {P : MvPolynomial ι ℤ} (hP : Bounded a P) : Bounded a (-P) := by
  simpa [Bounded, support_neg, totalDegree_neg] using hP

private theorem boundedDegree_3 {a b : ℕ} {P Q : MvPolynomial ι ℤ} (hP : Bounded a P)
    (hQ : Bounded b Q) : Bounded (a + b) (P * Q) :=
  ⟨(totalDegree_mul P Q).trans (Nat.add_le_add hP.1 hQ.1),
    (supportCoeffBound_8 P Q).trans (by rw [pow_add]; exact Nat.mul_le_mul hP.2 hQ.2)⟩

private theorem boundedDegree_4 {a : ℕ} {P : MvPolynomial ι ℤ} (hP : Bounded a P) (k : ℕ) :
    Bounded (k * a) (P ^ k) := by
  induction k with
  | zero => simpa using boundedDegreeMvPolynomial_2
  | succ k ih => rw [pow_succ, Nat.succ_mul]; exact boundedDegree_3 ih hP

private theorem boundedDegreeMembership_3 {κ : Type*} (s : Finset κ) {b : κ → ℕ} {f : κ → MvPolynomial ι ℤ}
    (h : ∀ i ∈ s, Bounded (b i) (f i)) : Bounded (∑ i ∈ s, b i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using boundedDegreeMvPolynomial_2
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    exact boundedDegree_3 (h i (Finset.mem_insert_self i s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private theorem boundedDegreeMembership_2 {κ : Type*} (s : Finset κ) {a c : ℕ} {f : κ → MvPolynomial ι ℤ}
    (h : ∀ i ∈ s, Bounded a (f i)) (hs : s.card ≤ 2 ^ c) : Bounded (a + c) (∑ i ∈ s, f i) := by
  refine ⟨(totalDegree_finsetSum _ _).trans
    (Finset.sup_le fun i hi => (h i hi).1.trans le_self_add), ?_⟩
  calc supportCoeff_2 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, supportCoeff_2 (f i) := supportCoeffBound_4 _ _
    _ ≤ s.card • 2 ^ a := Finset.sum_le_card_nsmul _ _ _ fun i hi => (h i hi).2
    _ ≤ 2 ^ (a + c) := by
      rw [smul_eq_mul, pow_add, mul_comm]
      exact Nat.mul_le_mul_left _ hs

private theorem boundedDegreeRename {κ : Type} {a : ℕ} {P : MvPolynomial ι ℤ} {f : ι → κ}
    (hf : Function.Injective f) (hP : Bounded a P) : Bounded a (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans hP.1, Eq.trans_le ?_ hP.2⟩
  rw [support_rename_of_injective hf,
    Finset.sum_image fun x _ y _ h => Finsupp.mapDomain_injective hf h]
  exact Finset.sum_congr rfl fun a _ => by rw [coeff_rename_mapDomain f hf]

private theorem supportLeTotalDegree {a : ℕ} {P : MvPolynomial ι ℤ} (hP : Bounded a P) :
    P.support.card ≤ 2 ^ a := by
  refine le_trans ?_ hP.2
  simpa using Finset.card_nsmul_le_sum P.support (fun s => (P.coeff s).natAbs) 1
    fun s hs => Int.natAbs_pos.mpr (mem_support_iff.mp hs)

private theorem coeffLeSupport {a : ℕ} {P : MvPolynomial ι ℤ} (hP : Bounded a P)
    {s : ι →₀ ℕ} (hs : s ∈ P.support) : (P.coeff s).natAbs ≤ 2 ^ a :=
  (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hs).trans hP.2

end Size

section cardinalInProof_3
variable {ι : Type}

private theorem boundedDegree_7 {a b : ℕ} {q : Polynomial (MvPolynomial ι ℤ)}
    (hq : NatDegreeBoundedDegreeCondition a q) (h : a ≤ b) : NatDegreeBoundedDegreeCondition b q :=
  ⟨hq.1.trans h, fun k => boundedDegree (hq.2 k) h⟩

private theorem polynomialInProof_9 {a : ℕ} {P : MvPolynomial ι ℤ} (hP : Bounded a P) :
    NatDegreeBoundedDegreeCondition a (Polynomial.C P) := by
  refine ⟨by rw [Polynomial.natDegree_C]; exact Nat.zero_le _, fun k => ?_⟩
  rw [Polynomial.coeff_C]
  split_ifs
  exacts [hP, boundedDegreeMvPolynomial_3 _]

private theorem effectiveFormPolynomial {a : ℕ} (h : 1 ≤ a) :
    NatDegreeBoundedDegreeCondition a (Polynomial.X : Polynomial (MvPolynomial ι ℤ)) := by
  refine ⟨by rw [Polynomial.natDegree_X]; exact h, fun k => ?_⟩
  rw [Polynomial.coeff_X]
  split_ifs
  exacts [boundedDegree boundedDegreeMvPolynomial_2 (Nat.zero_le _), boundedDegreeMvPolynomial_3 _]

private theorem polynomialHasseDeriv_2 {a : ℕ} {q : Polynomial (MvPolynomial ι ℤ)}
    (hq : NatDegreeBoundedDegreeCondition a q) (j : ℕ) : NatDegreeBoundedDegreeCondition (2 * a) (Polynomial.hasseDeriv j q) := by
  refine ⟨(Polynomial.natDegree_hasseDeriv_le q j).trans (by have := hq.1; omega), fun k => ?_⟩
  rw [Polynomial.hasseDeriv_coeff]
  by_cases hk : k + j ≤ q.natDegree
  · rw [← map_natCast (C : ℤ →+* MvPolynomial ι ℤ), two_mul]
    refine boundedDegree_3 (boundedDegreeMvPolynomial_4 ?_) (hq.2 _)
    simpa using (Nat.choose_le_two_pow _ _).trans
      (Nat.pow_le_pow_right (by norm_num) (hk.trans hq.1))
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
    exact boundedDegreeMvPolynomial_3 _

private theorem mvPolynomialEqProd {R : Type} [CommRing R] {N : ℕ} (τ : MvPolynomial (Fin N) ℤ)
    (c : Fin N → R) (k : ℕ) :
    (aeval (fun j => Polynomial.C (c j) * Polynomial.X) τ).coeff k =
      ∑ s ∈ τ.support with k = ∑ j, s j, (τ.coeff s : R) * ∏ j, c j ^ s j := by
  rw [aeval_def, eval₂_eq', Polynomial.finsetSum_coeff, Finset.sum_filter]
  refine Finset.sum_congr rfl fun s _ => ?_
  have h : algebraMap ℤ (Polynomial R) (τ.coeff s) *
      ∏ j, (Polynomial.C (c j) * Polynomial.X) ^ s j =
      Polynomial.C ((τ.coeff s : R) * ∏ j, c j ^ s j) * Polynomial.X ^ ∑ j, s j := by
    simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, map_mul, map_prod,
      map_pow, map_intCast, eq_intCast, mul_assoc]
  rw [h, Polynomial.coeff_C_mul_X_pow]

private theorem sumLeTotalDegree {N : ℕ} {τ : MvPolynomial (Fin N) ℤ} {s : Fin N →₀ ℕ}
    (hs : s ∈ τ.support) : ∑ j, s j ≤ τ.totalDegree := by
  rw [← Finsupp.sum_fintype s (fun _ e => e) fun _ => rfl]
  exact le_totalDegree hs

private theorem aevalLeTotalDegree_4 {R : Type} [CommRing R] {N : ℕ}
    (τ : MvPolynomial (Fin N) ℤ) (c : Fin N → R) :
    (aeval (fun j => Polynomial.C (c j) * Polynomial.X) τ).natDegree ≤ τ.totalDegree := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
  rw [mvPolynomialEqProd]
  refine Finset.sum_eq_zero fun s hs => ?_
  rw [Finset.mem_filter] at hs
  have := sumLeTotalDegree hs.1
  omega

private theorem boundedDegreeMemRange {N g b e : ℕ} {τ : MvPolynomial (Fin N) ℤ}
    {c : Fin N → MvPolynomial ι ℤ} {w : MvPolynomial ι ℤ} {q : Polynomial (MvPolynomial ι ℤ)}
    (hq : q = aeval (fun j => Polynomial.C (c j) * Polynomial.X) τ) (hτ : Bounded g τ)
    (hc : ∀ j, Bounded b (c j)) (hw : Bounded e w) :
    Bounded (g + g * b + g + g * e + g)
      (∑ k ∈ Finset.range (q.natDegree + 1), q.coeff k * w ^ (q.natDegree - k)) := by
  have hm : q.natDegree ≤ g := hq ▸ (aevalLeTotalDegree_4 τ c).trans hτ.1
  have hcoeff : ∀ k,
      q.coeff k = ∑ s ∈ τ.support with k = ∑ j, s j, (τ.coeff s : _) * ∏ j, c j ^ s j :=
    fun k => by subst hq; exact mvPolynomialEqProd τ c k
  refine boundedDegreeMembership_2 _ (fun k _ => boundedDegree_3 ?_ (boundedDegree (boundedDegree_4 hw _)
    (Nat.mul_le_mul_right _ (by omega)))) ((Finset.card_range _).trans_le
      ((Nat.add_le_add_right hm 1).trans (Nat.succ_le_of_lt Nat.lt_two_pow_self)))
  rw [hcoeff]
  refine boundedDegreeMembership_2 _ (fun s hs => ?_)
    ((Finset.card_filter_le _ _).trans (supportLeTotalDegree hτ))
  have hs' := (Finset.mem_filter.mp hs).1
  rw [← map_intCast (C : ℤ →+* MvPolynomial ι ℤ)]
  refine boundedDegree_3 (boundedDegreeMvPolynomial_4 (coeffLeSupport hτ hs')) (boundedDegree
    (boundedDegreeMembership_3 _ fun j _ => boundedDegree_4 (hc j) (s j)) ?_)
  rw [← Finset.sum_mul]
  exact Nat.mul_le_mul_right _ ((sumLeTotalDegree hs').trans hτ.1)

end cardinalInProof_3

section Cover
variable {γ σ ν ζ φ : Type}

private theorem injectiveInProof_61 :
    Function.Injective (Sum.map id (Sum.map id some) : γ ⊕ (σ ⊕ ν) → γ ⊕ (σ ⊕ Option ν)) :=
  Function.injective_id.sumMap (Function.injective_id.sumMap (Option.some_injective _))

private theorem boundedDegree_32 {a : ℕ} {P : MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ} (hP : Bounded a P) :
    Bounded a (elimIdentity_128.mvPolynomialInProof_634 γ σ ν P) :=
  boundedDegreeRename injectiveInProof_61 hP

private theorem boundedDegreeMvPolynomial_18 {a : ℕ} {q : Polynomial (MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ)}
    (hq : NatDegreeBoundedDegreeCondition a q) : Bounded (3 * a) (elimIdentity_128.mvPolynomialInProof_466 q) := by
  rw [elimIdentity_128.mvPolynomialInProof_466, q.as_sum_range' (a + 1)
      (by have := hq.1; omega), Polynomial.eval₂_finsetSum]
  refine boundedDegree (boundedDegreeMembership_2 _ (a := 2 * a) (c := a) (fun k hk => ?_)
    ((Finset.card_range _).trans_le (Nat.succ_le_of_lt Nat.lt_two_pow_self))) (by omega)
  rw [Polynomial.eval₂_monomial]
  have := Finset.mem_range.mp hk
  exact boundedDegree (boundedDegree_3 (boundedDegree_32 (hq.2 k)) (boundedDegree_4 (boundedDegreeMvPolynomial _) k)) (by omega)

variable [Fintype φ] [DecidableEq φ]

private theorem natDegreeZeroLe (𝒜 : MvPolynomialPolynomialMonicRootData γ (σ ⊕ ν) ζ φ) (M : ℕ)
    (τ : MvPolynomial (Fin 𝒜.W.natDegree) ℤ) {g : ℕ} (hg : M + card φ ≤ g)
    (h𝒜 : EffectiveFormSteps.ArithmeticEffectiveFormCondition_5 g 𝒜) (hτ : Bounded g τ) :
        EffectiveFormSteps.ArithmeticEffectiveFormCondition_5 (40 * (g + 1) ^ 3)
            (elimIdentity_128.natDegreeInProof_11 𝒜 M τ) := by
  obtain ⟨hD, hW, hz, hβ⟩ := h𝒜
  have hN : 𝒜.W.natDegree ≤ g := hW.1
  have hg2 := Nat.zero_le (g ^ 2)
  have hg3 := Nat.zero_le (g ^ 3)
  have hH : ∀ q : Polynomial (MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ), NatDegreeBoundedDegreeCondition g q →
      ∀ j, Bounded (6 * g) (elimIdentity_128.mvPolynomialInProof_466 (Polynomial.hasseDeriv j q)) :=
    fun q hq j => boundedDegree (boundedDegreeMvPolynomial_18 (polynomialHasseDeriv_2 hq j)) (by omega)
  have hd : Bounded (6 * g) (elimIdentity_128.mvPolynomialInProof_566 𝒜) := by
    rw [elimIdentity_128.mvPolynomialInProof_566, ← Polynomial.hasseDeriv_one]
    exact hH _ hW 1
  have hAlgebraMapCoeff : Bounded (6 * g) (elimIdentity_128.mvPolynomialInProof_466 𝒜.W) := boundedDegree (boundedDegreeMvPolynomial_18 hW)
      (by omega)
  have hpowImpl : ∀ {P : MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ} {k : ℕ}, Bounded (6 * g) P → k ≤ g →
      Bounded (6 * g * g) (P ^ k) := fun hP hk =>
    boundedDegree (boundedDegree_4 hP _) (by nlinarith [Nat.mul_le_mul_right (6 * g) hk])
  have hnum : ∀ j, Bounded (6 * g + 6 * g * g) (elimIdentity_128.mvPolynomialInProof_551 𝒜 j) := fun j => by
    have h1 : Bounded 0 ((-1 : MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ) ^ (𝒜.W.natDegree - j)) :=
      boundedDegree (boundedDegree_4 (boundedDegree_5 boundedDegreeMvPolynomial_2) _) (by simp)
    unfold elimIdentity_128.mvPolynomialInProof_551
    exact boundedDegree (boundedDegree_3 (boundedDegree_3 h1 (hH _ hW _)) (hpowImpl hAlgebraMapCoeff (by omega)))
      (by nlinarith)
  have hc : ∀ j : Fin 𝒜.W.natDegree,
      Bounded (12 * g * (g + 1)) (elimIdentity_128.mvPolynomialInProof_551 𝒜 j * elimIdentity_128.mvPolynomialInProof_566 𝒜 ^ (j
          : ℕ)) := fun j =>
    boundedDegree (boundedDegree_3 (hnum j) (hpowImpl hd (by have := j.isLt; omega))) (by nlinarith)
  have hw : Bounded (6 * g * g) (elimIdentity_128.mvPolynomialInProof_566 𝒜 ^ 𝒜.W.natDegree) := hpowImpl hd hN
  have hUnfoldIdentity : Bounded (18 * (g + 1) ^ 3) (elimIdentity_128.mvPolynomialInProof_494 𝒜 τ) := by
    rw [elimIdentity_128.mvPolynomialInProof_494]
    exact boundedDegree (boundedDegreeMemRange rfl hτ hc hw) (by nlinarith)
  have hm : (elimIdentity_128.mvPolynomialInProof_453 𝒜 τ).natDegree ≤ g :=
    (aevalLeTotalDegree_4 τ
        fun j => elimIdentity_128.mvPolynomialInProof_551 𝒜 j * elimIdentity_128.mvPolynomialInProof_566 𝒜 ^ (j : ℕ)).trans hτ.1
  have hprodImpl : ∀ s : Finset φ, Bounded (6 * g * g) (∏ f ∈ s, elimIdentity_128.mvPolynomialInProof_466 (𝒜.β f)) :=
      fun s => by
    refine boundedDegree (boundedDegreeMembership_3 s fun f _ => boundedDegreeMvPolynomial_18 (hβ f)) ?_
    have : s.card ≤ g := (Finset.card_le_univ s).trans (by omega)
    rw [Finset.sum_const, smul_eq_mul]
    nlinarith [Nat.mul_le_mul_right (3 * g) this]
  have hbeta : Bounded (6 * g * g) (elimIdentity_128.mvPolynomialInProof_557 𝒜) := hprodImpl _
  have hK : elimIdentity_128.natDegreeInProof_18 𝒜 M ≤ 2 * g + 1 :=
      by unfold elimIdentity_128.natDegreeInProof_18; omega
  have hFinrankLeFactorial : ∀ k ≤ elimIdentity_128.natDegreeInProof_18 𝒜 M, Bounded (6 * g * (2 * g + 1))
      (elimIdentity_128.mvPolynomialInProof_566 𝒜 ^ k) := fun k hk =>
    boundedDegree (boundedDegree_4 hd k) (by nlinarith [Nat.mul_le_mul_right (6 * g) (hk.trans hK)])
  have hDi : Bounded g (elimIdentity_128.mvPolynomialInProof_634 γ σ ν 𝒜.D) := boundedDegree_32 hD
  refine ⟨?_, effectiveFormPolynomial (by nlinarith), fun f w => polynomialInProof_9 ?_, fun f => polynomialInProof_9 ?_⟩
  · exact boundedDegree (boundedDegree_3 (boundedDegree_3 (boundedDegree_3 hDi (hFinrankLeFactorial _ le_rfl)) hbeta) hUnfoldIdentity)
      (by nlinarith)
  · rcases w with j | ⟨_ | i, j⟩ | ⟨⟩ <;> simp only [elimIdentity_128.natDegreeMvPolynomial_2]
    · exact boundedDegree (boundedDegree_3 (boundedDegree_3 (boundedDegree_3 (boundedDegree_3 hDi
        (hFinrankLeFactorial _ (Nat.sub_le _ _))) hbeta) hUnfoldIdentity) (hnum j)) (by nlinarith)
    · exact boundedDegree (boundedDegree_3 (boundedDegree_3 (boundedDegree_3 (boundedDegree_3 (boundedDegree_3 hDi
        (hFinrankLeFactorial _ (Nat.sub_le _ _))) (hprodImpl _)) hUnfoldIdentity) (hH _ (hβ f) j))
        (hpowImpl (boundedDegree_5 hAlgebraMapCoeff) (by have := j.isLt; omega))) (by nlinarith)
    · exact boundedDegree (boundedDegree_3 (boundedDegree_3 (boundedDegree_3 (boundedDegree_3
        (hFinrankLeFactorial _ (Nat.sub_le _ _)) hbeta) hUnfoldIdentity) (hH _ (hz f i) j))
        (hpowImpl (boundedDegree_5 hAlgebraMapCoeff) (by have := j.isLt; omega))) (by nlinarith)
    · exact boundedDegree (boundedDegree_3 (boundedDegree_3 (boundedDegree_3 hDi (hFinrankLeFactorial _ le_rfl)) hbeta)
        (boundedDegree_4 hw _)) (by nlinarith [Nat.mul_le_mul_right (6 * g * g) hm])
  · exact boundedDegree (boundedDegree_3 (boundedDegree_3 (boundedDegree_3 (hFinrankLeFactorial _ le_rfl) hbeta) hUnfoldIdentity)
      (boundedDegreeMvPolynomial_18 (hβ f))) (by nlinarith)

end Cover

private theorem powBoundInProof_367 {a : ℕ} {G G' : ℕ → ℕ} (h : MatrixTranslateIsSymmPhaseCases a G G') (g : ℕ) :
    40 * (g + 1) ^ 3 ≤ G' g := by
  have hidImpl : id ≤ G := fun b =>
    calc b ≤ a + b + 2 := by omega
      _ ≤ (a + b + 2) ^ (a + 10) ^ 2 := Nat.le_self_pow (by positivity) _
      _ ≤ G b := h.1.2 b
  have h9Impl : G g ≤ G^[9] g := by
    rw [Function.iterate_succ_apply]
    exact Function.id_le_iterate_of_id_le hidImpl 8 (G g)
  have hk : 9 ≤ (a + 10) ^ 2 := (Nat.pow_le_pow_left (show 3 ≤ a + 10 by omega) 2).trans' le_rfl
  calc 40 * (g + 1) ^ 3 ≤ 2 ^ 6 * (g + 2) ^ 3 := by gcongr <;> omega
    _ ≤ (g + 2) ^ 6 * (g + 2) ^ 3 := by gcongr; omega
    _ = (g + 2) ^ 9 := by ring
    _ ≤ (a + g + 2) ^ 9 := by gcongr; omega
    _ ≤ (a + g + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) hk
    _ ≤ G g := h.1.2 g
    _ ≤ G^[9] g := h9Impl
    _ ≤ G' g := h.2 g

theorem HeightResidueShortCoversData.baseInProof_3 : IntermediateFieldSubmoduleMatrixData EffectiveFormSteps.MvPolynomialNatDegreeCondition := by
  intro a G G' hG γ σ ν ζ φ _ _ 𝒜 M g τ hg h𝒜 hτ
  classical
  obtain ⟨hD, hW, hz, hβ⟩ := natDegreeZeroLe 𝒜 M τ (by omega) h𝒜 hτ
  have hE := powBoundInProof_367 hG g
  exact ⟨elimIdentity_128.natDegreeInProof_11 𝒜 M τ, ⟨boundedDegree hD hE, boundedDegree_7 hW hE,
    fun f i => boundedDegree_7 (hz f i) hE, fun f => boundedDegree_7 (hβ f) hE⟩,
    elimIdentity_128.natDegreeInProof_8 𝒜 M τ⟩

end ExplicitBounds.NumberFieldAbc.GrowthSteps
