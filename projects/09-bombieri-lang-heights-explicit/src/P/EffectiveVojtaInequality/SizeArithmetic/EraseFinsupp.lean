module
public import P.EffectiveVojtaInequality.SizeArithmetic.ArithmeticEffectiveFormCondition

@[expose] public section

noncomputable section
namespace Arithmetic.V.EffectiveForm.SizeCalculus
open MvPolynomial

namespace AlgOfSizeNatAbsCondition_2

def supportCoeff_2 {σ : Type} (P : MvPolynomial σ ℤ) : ℕ := ∑ u ∈ P.support, (P.coeff u).natAbs

theorem supportCoeffBound_6 {σ : Type} (P Q : MvPolynomial σ ℤ) :
    supportCoeff_2 (P + Q) ≤ supportCoeff_2 P + supportCoeff_2 Q := by
  classical
  unfold supportCoeff_2
  have hP : ∑ u ∈ P.support, (P.coeff u).natAbs = ∑ u ∈ P.support ∪ Q.support, (P.coeff u).natAbs :=
    Finset.sum_subset Finset.subset_union_left fun u _ hu => by
      rw [mem_support_iff, not_not] at hu; simp [hu]
  have hQ : ∑ u ∈ Q.support, (Q.coeff u).natAbs = ∑ u ∈ P.support ∪ Q.support, (Q.coeff u).natAbs :=
    Finset.sum_subset Finset.subset_union_right fun u _ hu => by
      rw [mem_support_iff, not_not] at hu; simp [hu]
  rw [hP, hQ, ← Finset.sum_add_distrib]
  calc ∑ u ∈ (P + Q).support, ((P + Q).coeff u).natAbs
      ≤ ∑ u ∈ P.support ∪ Q.support, ((P + Q).coeff u).natAbs :=
        Finset.sum_le_sum_of_subset support_add
    _ ≤ _ := Finset.sum_le_sum fun u _ => Int.natAbs_add_le (P.coeff u) (Q.coeff u)

theorem supportCoeffLeNatAbs_2 {σ : Type} (u : σ →₀ ℕ) (c : ℤ) : supportCoeff_2 (monomial u c) = c.natAbs := by
  classical
  by_cases hc : c = 0
  · simp [supportCoeff_2, hc]
  · simp [supportCoeff_2, support_monomial, hc]

theorem supportCoeffBound_4 {σ ι : Type} (S : Finset ι) (F : ι → MvPolynomial σ ℤ) :
    supportCoeff_2 (∑ i ∈ S, F i) ≤ ∑ i ∈ S, supportCoeff_2 (F i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [supportCoeff_2]
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (supportCoeffBound_6 _ _).trans (Nat.add_le_add_left ih _)

theorem boundedDegreeMemSupport_2 {σ : Type} {g g' : ℕ} {H : MvPolynomial σ ℤ} (f : (σ →₀ ℕ) → σ →₀ ℕ)
    (c : (σ →₀ ℕ) → ℤ) (hH : Bounded g H) (hg : g ≤ g') (hc : ∀ s, (c s).natAbs = (H.coeff s).natAbs)
    (hf : ∀ s ∈ H.support, Finsupp.degree (f s) ≤ g') :
    Bounded g' (∑ s ∈ H.support, monomial (f s) (c s)) := by
  refine ⟨(totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs => ?_), ?_⟩
  · exact (totalDegree_monomial_le _ _).trans (hf s hs)
  · calc _ = supportCoeff_2 (∑ s ∈ H.support, monomial (f s) (c s)) := rfl
      _ ≤ ∑ s ∈ H.support, supportCoeff_2 (monomial (f s) (c s)) := supportCoeffBound_4 _ _
      _ = ∑ s ∈ H.support, (H.coeff s).natAbs := by simp only [supportCoeffLeNatAbs_2, hc]
      _ ≤ 2 ^ g := hH.2
      _ ≤ 2 ^ g' := Nat.pow_le_pow_right (by norm_num) hg

theorem supportNeZero_2 {σ : Type} {H : MvPolynomial σ ℤ} (f : (σ →₀ ℕ) → σ →₀ ℕ) (c : (σ →₀ ℕ) → ℤ)
    (hH : H ≠ 0) (hc : ∀ s, (c s).natAbs = (H.coeff s).natAbs) (hf : Set.InjOn f H.support) :
    ∑ s ∈ H.support, monomial (f s) (c s) ≠ 0 := by
  classical
  obtain ⟨t, ht⟩ := ne_zero_iff.mp hH
  intro hP
  have hcoeff : (∑ s ∈ H.support, monomial (f s) (c s)).coeff (f t) = c t := by
    rw [coeff_sum, Finset.sum_eq_single t]
    · simp [coeff_monomial]
    · intro s hs hst
      rw [coeff_monomial, ite_eq_right_iff]
      intro h
      exact absurd (hf hs (mem_support_iff.mpr ht) h) hst
    · exact fun h => absurd (mem_support_iff.mpr ht) h
  have hct : c t = 0 := by rw [hP] at hcoeff; simpa using hcoeff.symm
  have := hc t
  rw [hct, Int.natAbs_zero] at this
  exact ht (Int.natAbs_eq_zero.mp this.symm)

theorem aevalEqSupport_2 {σ K : Type} [CommRing K] (x : σ → K) (P : MvPolynomial σ ℤ) :
    aeval x P = ∑ s ∈ P.support, (P.coeff s : K) * s.prod fun i k => x i ^ k := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [aeval_monomial, algebraMap_int_eq, eq_intCast]

theorem eraseEqS {τ : Type} (s : Option τ →₀ ℕ) :
    s.erase none + Finsupp.single none (s none) = s := by
  ext i
  cases i <;> simp [Finsupp.erase_ne]

theorem finsuppEqProd_6 {τ K : Type} [CommRing K] (x : Option τ → K) (u : Option τ →₀ ℕ) (k : ℕ) :
    ((u + Finsupp.single none k).prod fun i n => x i ^ n) = (u.prod fun i n => x i ^ n) * x none ^ k := by
  rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  congr 1
  exact Finsupp.prod_single_index (pow_zero _)

theorem supportEqFinsupp {τ K : Type} [CommRing K] (x : Option τ → K) (s : Option τ →₀ ℕ) :
    (s.prod fun i n => x i ^ n) = ((s.erase none).prod fun i n => x i ^ n) * x none ^ s none := by
  rw [← finsuppEqProd_6, eraseEqS]

theorem eraseIdentity_9 {τ K : Type} [CommRing K] (x x' : Option τ → K) (h : ∀ i, x (some i) = x' (some i))
    (s : Option τ →₀ ℕ) :
    ((s.erase none).prod fun i n => x i ^ n) = (s.erase none).prod fun i n => x' i ^ n := by
  classical
  refine Finsupp.prod_congr fun i hi => ?_
  cases i with
  | none => simp at hi
  | some j => rw [h]

theorem finsuppIdentity_79 {τ : Type} (s : Option τ →₀ ℕ) :
    Finsupp.degree s = Finsupp.degree (s.erase none) + s none := by
  conv_lhs => rw [← eraseEqS s]
  rw [map_add, Finsupp.degree_single]

def eraseFinsupp {τ : Type} (g : ℕ) (s : Option τ →₀ ℕ) : Option τ →₀ ℕ :=
  s.erase none + Finsupp.single none (g - s none)

theorem eraseFinsuppEqS {τ : Type} {g : ℕ} {s : Option τ →₀ ℕ} (hs : s none ≤ g) :
    eraseFinsupp g (eraseFinsupp g s) = s := by
  ext i
  cases i <;> simp [eraseFinsupp, Finsupp.erase_ne, Nat.sub_sub_self hs]

theorem degreeLeTotalDegree_3 {σ : Type} {g : ℕ} {H : MvPolynomial σ ℤ} (hH : Bounded g H) {s : σ →₀ ℕ}
    (hs : s ∈ H.support) : Finsupp.degree s ≤ g :=
  (le_totalDegree hs).trans hH.1

theorem oneLeG_2 {τ K : Type} [Field K] {y : τ → K} {g : ℕ} {a : K} (h : AlgOfSize g y a) : 1 ≤ g := by
  obtain ⟨H, hH0, hH, hAnalyticOnNhdEqIsOpenBall⟩ := h
  by_contra hg
  have hdegImpl : H.totalDegree = 0 := by have := hH.1; omega
  rw [totalDegree_eq_zero_iff_eq_C] at hdegImpl
  set c := H.coeff 0
  have hc0 : c ≠ 0 := fun hc => hH0 (by rw [hdegImpl, hc, map_zero])
  have hnorm : c.natAbs ≤ 1 := by
    have := hH.2
    rw [show (∑ u ∈ H.support, (H.coeff u).natAbs) = supportCoeff_2 H from rfl, hdegImpl, C_apply,
      supportCoeffLeNatAbs_2] at this
    simpa [show g = 0 by omega] using this
  have h1 : c.natAbs = 1 := by have := Int.natAbs_ne_zero.mpr hc0; omega
  have hcKImpl : (c : K) = 0 := by rw [hdegImpl, aeval_C] at hAnalyticOnNhdEqIsOpenBall; simpa using hAnalyticOnNhdEqIsOpenBall
  rcases Int.natAbs_eq c with hc | hc <;> rw [hc, h1] at hcKImpl <;> simp at hcKImpl

theorem algOfSize_64 {τ K : Type} [Field K] (y : τ → K) (g : ℕ) (a : K) (h : AlgOfSize g y a) :
    AlgOfSize g y (-a) := by
  classical
  obtain ⟨H, hH0, hH, hAnalyticOnNhdEqIsOpenBall⟩ := h
  have hc : ∀ s, ((-1) ^ s none * H.coeff s).natAbs = (H.coeff s).natAbs := fun s => by
    simp [Int.natAbs_mul, Int.natAbs_pow]
  refine ⟨∑ s ∈ H.support, monomial (id s) ((-1) ^ s none * H.coeff s),
    supportNeZero_2 id _ hH0 hc (Set.injOn_id _),
    boundedDegreeMemSupport_2 id _ hH le_rfl hc fun s hs => degreeLeTotalDegree_3 hH hs, ?_⟩
  refine Eq.trans ?_ hAnalyticOnNhdEqIsOpenBall
  rw [aevalEqSupport_2 _ H]
  simp only [map_sum, aeval_monomial, algebraMap_int_eq, eq_intCast, id]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [supportEqFinsupp (fun o : Option τ => o.elim (-a) y) s, supportEqFinsupp (fun o : Option τ => o.elim a y) s,
    eraseIdentity_9 (fun o : Option τ => o.elim (-a) y) (fun o : Option τ => o.elim a y) (fun _ => rfl) s]
  simp only [Option.elim_none, neg_pow a, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
  have hLtInProof_10 : (-1 : K) ^ s none * (-1) ^ s none = 1 := by rw [← mul_pow]; norm_num
  linear_combination ((H.coeff s : K) * ((s.erase none).prod fun i n => Option.elim i a y ^ n) * a ^ s none) * hLtInProof_10

theorem algOfSize_7 {τ K : Type} [Field K] (y : τ → K) (g : ℕ) (a : K) (h : AlgOfSize g y a) :
    AlgOfSize (2 * g) y a⁻¹ := by
  classical
  have hg1 := oneLeG_2 h
  by_cases ha : a = 0
  · subst ha
    refine ⟨X none, X_ne_zero _, ⟨(totalDegree_X _).trans_le (by omega), ?_⟩, by simp⟩
    rw [show (∑ u ∈ (X none : MvPolynomial (Option τ) ℤ).support, ((X none : MvPolynomial (Option τ) ℤ).coeff u).natAbs)
      = supportCoeff_2 (monomial (Finsupp.single none 1) (1 : ℤ)) from rfl, supportCoeffLeNatAbs_2]
    exact Nat.one_le_two_pow
  obtain ⟨H, hH0, hH, hAnalyticOnNhdEqIsOpenBall⟩ := h
  have hnone : ∀ s ∈ H.support, Finsupp.degree (s.erase none) + s none ≤ g := fun s hs => by
    rw [← finsuppIdentity_79]; exact degreeLeTotalDegree_3 hH hs
  have hinj : Set.InjOn (eraseFinsupp g) (H.support : Set (Option τ →₀ ℕ)) := by
    intro s hs t ht hst
    rw [← eraseFinsuppEqS (by have := hnone s (Finset.mem_coe.mp hs); omega : s none ≤ g),
      ← eraseFinsuppEqS (by have := hnone t (Finset.mem_coe.mp ht); omega : t none ≤ g), hst]
  have hc : ∀ s, (H.coeff s).natAbs = (H.coeff s).natAbs := fun _ => rfl
  refine ⟨∑ s ∈ H.support, monomial (eraseFinsupp g s) (H.coeff s), supportNeZero_2 _ _ hH0 hc hinj,
    boundedDegreeMemSupport_2 _ _ hH (by omega) hc fun s hs => ?_, ?_⟩
  · have := hnone s hs
    rw [eraseFinsupp, map_add, Finsupp.degree_single]
    omega
  have key : aeval (fun o : Option τ => o.elim a⁻¹ y) (∑ s ∈ H.support, monomial (eraseFinsupp g s) (H.coeff s)) *
      a ^ g = aeval (fun o : Option τ => o.elim a y) H := by
    rw [aevalEqSupport_2 _ H]
    simp only [map_sum, aeval_monomial, algebraMap_int_eq, eq_intCast, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hk : s none ≤ g := by have := hnone s hs; omega
    rw [eraseFinsupp, finsuppEqProd_6, supportEqFinsupp (fun o : Option τ => o.elim a y) s,
      eraseIdentity_9 (fun o : Option τ => o.elim a⁻¹ y) (fun o : Option τ => o.elim a y) (fun _ => rfl) s]
    have hpowImpl : a ^ g = a ^ (g - s none) * a ^ s none := by rw [← pow_add, Nat.sub_add_cancel hk]
    have hcancelImpl : (a ^ (g - s none))⁻¹ * a ^ (g - s none) = 1 := inv_mul_cancel₀ (pow_ne_zero _ ha)
    simp only [Option.elim_none]
    rw [hpowImpl, inv_pow]
    linear_combination ((H.coeff s : K) * ((s.erase none).prod fun i n => (fun o : Option τ => o.elim a y) i ^ n) *
      a ^ s none) * hcancelImpl
  rw [hAnalyticOnNhdEqIsOpenBall] at key
  exact (mul_eq_zero.mp key).resolve_right (pow_ne_zero _ ha)

theorem algOfSize_10 {τ K : Type} [Field K] (y : τ → K) (i : τ) : AlgOfSize 1 y (y i) := by
  classical
  have hsplit : (X none - X (some i) : MvPolynomial (Option τ) ℤ) =
      monomial (Finsupp.single none 1) 1 + monomial (Finsupp.single (some i) 1) (-1) := by
    show monomial _ 1 - monomial _ 1 = _
    rw [sub_eq_add_neg, ← map_neg]
  refine ⟨X none - X (some i), fun h => ?_, ⟨?_, ?_⟩, by simp⟩
  · have := congrArg (aeval fun o : Option τ => o.elim (1 : ℤ) fun _ => 0) h
    simp at this
  · rw [hsplit]
    refine (totalDegree_add _ _).trans (max_le ?_ ?_) <;>
      exact (totalDegree_monomial_le _ _).trans (by simp)
  · rw [show (∑ u ∈ (X none - X (some i) : MvPolynomial (Option τ) ℤ).support,
        ((X none - X (some i) : MvPolynomial (Option τ) ℤ).coeff u).natAbs) = supportCoeff_2 (X none - X (some i)) from rfl,
      hsplit]
    refine (supportCoeffBound_6 _ _).trans ?_
    rw [supportCoeffLeNatAbs_2, supportCoeffLeNatAbs_2]
    norm_num

theorem algOfSize_9 {τ K : Type} [Field K] (y : τ → K) (g : ℕ) (m : ℤ) (hm : m.natAbs ≤ 2 ^ g) :
    AlgOfSize (g + 1) y (m : K) := by
  classical
  have hsplit : (X none - C m : MvPolynomial (Option τ) ℤ) =
      monomial (Finsupp.single none 1) 1 + monomial 0 (-m) := by
    show monomial _ 1 - monomial _ m = _
    rw [sub_eq_add_neg, ← map_neg]
  refine ⟨X none - C m, fun h => ?_, ⟨?_, ?_⟩, by simp⟩
  · have := congrArg (aeval fun o : Option τ => o.elim (m + 1) fun _ => 0) h
    simp at this
  · rw [hsplit]
    refine (totalDegree_add _ _).trans (max_le ?_ ?_) <;>
      exact (totalDegree_monomial_le _ _).trans (by simp)
  · rw [show (∑ u ∈ (X none - C m : MvPolynomial (Option τ) ℤ).support,
        ((X none - C m : MvPolynomial (Option τ) ℤ).coeff u).natAbs) = supportCoeff_2 (X none - C m) from rfl, hsplit]
    refine (supportCoeffBound_6 _ _).trans ?_
    rw [supportCoeffLeNatAbs_2, supportCoeffLeNatAbs_2, Int.natAbs_neg, pow_succ]
    have := Nat.one_le_two_pow (n := g)
    simp only [Int.natAbs_one]
    omega

end AlgOfSizeNatAbsCondition_2

theorem hnoneInProof : AlgOfSizeNatAbsCondition_2 := fun y g a =>
  ⟨fun h => ⟨AlgOfSizeNatAbsCondition_2.algOfSize_64 y g a h, AlgOfSizeNatAbsCondition_2.algOfSize_7 y g a h⟩,
    AlgOfSizeNatAbsCondition_2.algOfSize_10 y, fun m hm => AlgOfSizeNatAbsCondition_2.algOfSize_9 y g m hm⟩

end Arithmetic.V.EffectiveForm.SizeCalculus
