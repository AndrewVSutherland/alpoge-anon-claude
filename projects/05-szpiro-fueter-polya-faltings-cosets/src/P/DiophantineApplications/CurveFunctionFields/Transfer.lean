module
public import P.DiophantineApplications.CurveFunctionFields.CharZeroTranscendentalCondition
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty

@[expose] public section

noncomputable section
namespace Arithmetic.CurveFunctionFields
open Polynomial IntermediateField

namespace CharZeroTranscendentalCondition_10

section IsOpenValuationConditionCondition
variable (k : Type) {K : Type} [Field k] [Field K] [Algebra k K]

def AevalCondition_16 (t r : K) : Prop := ∃ p : k[X], r = aeval t p

def AddSubmonoidTotalDegreeCondition (t r : K) : Prop :=
  ∃ a b : k[X], b ≠ 0 ∧ a.natDegree ≤ b.natDegree ∧ r = aeval t a / aeval t b

variable {k}

theorem sumMembership_97 {ι : Type} (P : K → Prop) (h0 : P 0) (haddImpl : ∀ x y, P x → P y → P (x + y))
    (s : Finset ι) (f : ι → K) (hf : ∀ i, P (f i)) : P (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using h0
  | insert a s ha ih => rw [Finset.sum_insert ha]; exact haddImpl _ _ (hf a) ih

theorem mvPolynomialMemIntermediateField (t : K) (p : k[X]) : aeval t p ∈ k⟮t⟯ := by
  rw [← AdjoinSimple.coe_aeval_gen_apply]; exact SetLike.coe_mem _

theorem powMembership_39 (t : K) (z : ℤ) : t ^ z ∈ k⟮t⟯ := by
  have := (AdjoinSimple.gen k t ^ z).2
  rwa [← IntermediateField.algebraMap_apply, map_zpow₀, IntermediateField.algebraMap_apply,
    AdjoinSimple.coe_gen] at this

theorem mvPolynomialNeZero {t : K} (ht : Transcendental k t) {b : k[X]} (hb : b ≠ 0) : aeval t b ≠ 0 :=
  fun h => hb (transcendental_iff.mp ht b h)

theorem valueNeZero_28 {t : K} (ht : Transcendental k t) : t ≠ 0 := by
  simpa using mvPolynomialNeZero ht (X_ne_zero (R := k))

theorem injectiveAeval_2 {t : K} (ht : Transcendental k t) {f g : k[X]} (h : aeval t f = aeval t g) : f = g :=
  sub_eq_zero.mp (transcendental_iff.mp ht _ (by rw [map_sub, h, sub_self]))

theorem AevalCondition_16.zModIff {t r : K} (h : AevalCondition_16 k t r) : r ∈ k⟮t⟯ := by
  obtain ⟨p, rfl⟩ := h; exact mvPolynomialMemIntermediateField t p

theorem AddSubmonoidTotalDegreeCondition.zModIff {t r : K} (h : AddSubmonoidTotalDegreeCondition k t r) : r ∈ k⟮t⟯ := by
  obtain ⟨a, b, -, -, rfl⟩ := h; exact div_mem (mvPolynomialMemIntermediateField t a) (mvPolynomialMemIntermediateField t b)

theorem AevalCondition_16.aevalIff (t : K) : AevalCondition_16 k t 0 := ⟨0, by simp⟩

theorem AevalCondition_16.add {t x y : K} (hx : AevalCondition_16 k t x) (hy : AevalCondition_16 k t y) : AevalCondition_16 k t (x + y) := by
  obtain ⟨p, rfl⟩ := hx; obtain ⟨q, rfl⟩ := hy; exact ⟨p + q, by rw [map_add]⟩

theorem AevalCondition_16.mul {t x y : K} (hx : AevalCondition_16 k t x) (hy : AevalCondition_16 k t y) : AevalCondition_16 k t (x * y) := by
  obtain ⟨p, rfl⟩ := hx; obtain ⟨q, rfl⟩ := hy; exact ⟨p * q, by rw [map_mul]⟩

theorem AddSubmonoidTotalDegreeCondition.aevalIff (t : K) : AddSubmonoidTotalDegreeCondition k t 0 := ⟨0, 1, one_ne_zero, by simp, by simp⟩

theorem AddSubmonoidTotalDegreeCondition.add {t : K} (ht : Transcendental k t) {x y : K} (hx : AddSubmonoidTotalDegreeCondition k t x)
    (hy : AddSubmonoidTotalDegreeCondition k t y) : AddSubmonoidTotalDegreeCondition k t (x + y) := by
  obtain ⟨a, b, hb, hab, rfl⟩ := hx
  obtain ⟨a', b', hb', hab', rfl⟩ := hy
  refine ⟨a * b' + a' * b, b * b', mul_ne_zero hb hb', ?_, ?_⟩
  · rw [natDegree_mul hb hb']
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact natDegree_mul_le.trans (by omega)
    · exact natDegree_mul_le.trans (by omega)
  · rw [div_add_div _ _ (mvPolynomialNeZero ht hb) (mvPolynomialNeZero ht hb')]
    simp only [map_add, map_mul]; ring

theorem AddSubmonoidTotalDegreeCondition.mul {t x y : K} (hx : AddSubmonoidTotalDegreeCondition k t x) (hy : AddSubmonoidTotalDegreeCondition k t y) : AddSubmonoidTotalDegreeCondition k t (x * y) := by
  obtain ⟨a, b, hb, hab, rfl⟩ := hx
  obtain ⟨a', b', hb', hab', rfl⟩ := hy
  refine ⟨a * a', b * b', mul_ne_zero hb hb', ?_, by rw [map_mul, map_mul, div_mul_div_comm]⟩
  rw [natDegree_mul hb hb']; exact natDegree_mul_le.trans (by omega)

theorem aevalInProof_55 (t : K) {p : k[X]} {e : ℤ} (h : (p.natDegree : ℤ) ≤ e) :
    AddSubmonoidTotalDegreeCondition k t (aeval t p * t ^ (-e)) := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ e)
  refine ⟨p, X ^ n, pow_ne_zero _ X_ne_zero, by rw [natDegree_X_pow]; omega, ?_⟩
  rw [zpow_neg, zpow_natCast, map_pow, aeval_X, div_eq_mul_inv]

theorem aevalNatDegreeOne (t : K) {e : ℤ} (h : e ≤ 0) : AddSubmonoidTotalDegreeCondition k t (t ^ e) := by
  simpa using aevalInProof_55 (k := k) t (p := 1) (e := -e)
    (by simp only [natDegree_one, Nat.cast_zero]; omega)

theorem natDegreeLeD_3 {t : K} (ht : Transcendental k t) {p : k[X]} (hp : p ≠ 0) {e : ℤ}
    (h : AddSubmonoidTotalDegreeCondition k t (aeval t p * t ^ (-e))) : (p.natDegree : ℤ) ≤ e := by
  obtain ⟨a, b, hb, hab, he⟩ := h
  have hb' := mvPolynomialNeZero ht hb
  have ht0Impl := valueNeZero_28 ht
  have key : ∀ n₁ n₂ : ℕ, p * X ^ n₂ * b = a * X ^ n₁ → (p.natDegree : ℤ) ≤ n₁ - n₂ := by
    intro n₁ n₂ hpa
    have h1 := congrArg natDegree hpa
    rw [natDegree_mul (mul_ne_zero hp (pow_ne_zero _ X_ne_zero)) hb,
      natDegree_mul hp (pow_ne_zero _ X_ne_zero), natDegree_X_pow] at h1
    have h2 : (a * X ^ n₁).natDegree ≤ a.natDegree + n₁ :=
      natDegree_mul_le.trans (by rw [natDegree_X_pow])
    omega
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg e
  · have := key n 0 (injectiveAeval_2 ht ?_)
    · simpa using this
    rw [zpow_neg, zpow_natCast] at he
    simp only [map_mul, map_pow, aeval_X, pow_zero, mul_one]
    field_simp at he
    linear_combination he
  · have := key 0 n (injectiveAeval_2 ht ?_)
    · simpa using this
    rw [neg_neg, zpow_natCast] at he
    simp only [map_mul, map_pow, aeval_X, pow_zero, mul_one]
    field_simp at he
    linear_combination he

end IsOpenValuationConditionCondition

section Basis
variable {k K : Type} [Field k] [Field K] [Algebra k K] {ι : Type} [Fintype ι] [DecidableEq ι] {t : K}

theorem mulMemValuationSubring_2 {x y : K} (hx : x ∈ valuationSubringInProof_23 k K t) (hy : y ∈ valuationSubringInProof_23 k K t) : x * y ∈ valuationSubringInProof_23 k K t :=
  fun O hO ht => mul_mem (hx O hO ht) (hy O hO ht)

theorem mulMemValuationSubring {x y : K} (hx : x ∈ valuationSubringInProof_26 k K t) (hy : y ∈ valuationSubringInProof_26 k K t) : x * y ∈ valuationSubringInProof_26 k K t :=
  fun O hO ht => mul_mem (hx O hO ht) (hy O hO ht)

theorem valuationSubringMembership_8 : (1 : K) ∈ valuationSubringInProof_23 k K t := fun O _ _ => one_mem O

theorem valuationSubringMembership_12 : (1 : K) ∈ valuationSubringInProof_26 k K t := fun O _ _ => one_mem O

theorem tMemValuationSubring : t ∈ valuationSubringInProof_23 k K t := fun _ _ ht => ht

theorem xMemRange_5 (hC : ValuationSubringRangeCondition) (hK : IntermediateFieldTrdegClosedTrdeg k K) {x : K} (hf : x ∈ valuationSubringInProof_23 k K t)
    (hi : x ∈ valuationSubringInProof_26 k K t) : x ∈ Set.range (algebraMap k K) :=
  hC k K hK x fun O hO => by
    by_cases ht : t ∈ O
    exacts [hf O hO ht, hi O hO ht]

omit [DecidableEq ι] in
theorem aevalConditionEqSum (v : ι → K) (x : K) :
    (∃ p : ι → k[X], x = ∑ l, aeval t (p l) * v l) ↔
      ∃ r : ι → K, (∀ l, AevalCondition_16 k t (r l)) ∧ x = ∑ l, r l * v l := by
  constructor
  · rintro ⟨p, rfl⟩; exact ⟨fun l => aeval t (p l), fun l => ⟨p l, rfl⟩, rfl⟩
  · rintro ⟨r, hr, rfl⟩
    choose p hp using hr
    exact ⟨p, Finset.sum_congr rfl fun l _ => by rw [hp l]⟩

omit [DecidableEq ι] in
theorem sumIdentity_505 (v : ι → K) (x : K) :
    (∃ a b : ι → k[X], (∀ l, b l ≠ 0) ∧ (∀ l, (a l).natDegree ≤ (b l).natDegree) ∧
      x = ∑ l, aeval t (a l) / aeval t (b l) * v l) ↔
    ∃ r : ι → K, (∀ l, AddSubmonoidTotalDegreeCondition k t (r l)) ∧ x = ∑ l, r l * v l := by
  constructor
  · rintro ⟨a, b, hb, hab, rfl⟩; exact ⟨_, fun l => ⟨a l, b l, hb l, hab l, rfl⟩, rfl⟩
  · rintro ⟨r, hr, rfl⟩
    choose a b hb hab hr using hr
    exact ⟨a, b, hb, hab, Finset.sum_congr rfl fun l _ => by rw [hr l]⟩

theorem transfer (P : K → Prop) (h0 : P 0) (haddImpl : ∀ x y, P x → P y → P (x + y))
    (hmul : ∀ x y, P x → P y → P (x * y)) {v v' w : ι → K} (l₀ : ι) (hw : ∀ l, P (w l))
    (hvImpl : ∀ l, v l = v' l + w l * v' l₀) {x : K} (hx : ∃ r : ι → K, (∀ l, P (r l)) ∧ x = ∑ l, r l * v l) :
    ∃ r : ι → K, (∀ l, P (r l)) ∧ x = ∑ l, r l * v' l := by
  obtain ⟨r, hr, rfl⟩ := hx
  refine ⟨fun l => r l + if l = l₀ then ∑ j, r j * w j else 0, fun l => haddImpl _ _ (hr l) ?_, ?_⟩
  · split_ifs
    exacts [sumMembership_97 P h0 haddImpl _ _ fun j => hmul _ _ (hr j) (hw j), h0]
  · simp only [hvImpl, mul_add, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, Finset.sum_mul, mul_assoc]

omit [DecidableEq ι] in
theorem coeffEqZero_2 {ω : ι → K} (hω : LinearIndependent k⟮t⟯ ω) (g : ι → K) (hg : ∀ l, g l ∈ k⟮t⟯)
    (h : ∑ l, g l * ω l = 0) (l : ι) : g l = 0 := by
  have := Fintype.linearIndependent_iff.mp hω (fun l => ⟨g l, hg l⟩) (by simpa [smul_def] using h) l
  simpa using congrArg (fun x : k⟮t⟯ => (x : K)) this

theorem traceInProof_4 (P : K → Prop) (h0 : P 0) (haddImpl : ∀ x y, P x → P y → P (x + y))
    (hmem : ∀ r, P r → r ∈ k⟮t⟯) (b : Module.Basis ι k⟮t⟯ K) {e : ι → K} (he : ∀ i, e i ≠ 0)
    (hem : ∀ i, e i ∈ k⟮t⟯) {x : K}
    (hx : ∀ i, ∃ r : ι → K, (∀ j, P (r j)) ∧ x * (b i * e i) = ∑ j, r j * (b j * e j)) :
    P (Algebra.trace k⟮t⟯ K x) := by
  rw [Algebra.trace_eq_matrix_trace b x, Matrix.trace, coe_sum]
  refine sumMembership_97 P h0 haddImpl _ _ fun i => ?_
  obtain ⟨r, hr, hxr⟩ := hx i
  have heiImpl := he i
  let g : ι → k⟮t⟯ := fun j => ⟨r j * e j / e i, div_mem (mul_mem (hmem _ (hr j)) (hem j)) (hem i)⟩
  have hsum : x * b i = b.equivFun.symm g := by
    rw [Module.Basis.equivFun_symm_apply]
    apply mul_right_cancel₀ heiImpl
    rw [mul_assoc, hxr, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_def, smul_eq_mul]
    simp only [g]
    field_simp
  have hrepr : b.repr (x * b i) i = g i := by
    rw [← Module.Basis.equivFun_apply, hsum, LinearEquiv.apply_symm_apply]
  simp only [Matrix.diag, Algebra.leftMulMatrix_eq_repr_mul, hrepr, g]
  rw [mul_div_cancel_right₀ _ heiImpl]; exact hr i

variable {ω : ι → K} {d : ι → ℤ}

omit [DecidableEq ι] in
theorem ratFuncEqSum_2 (hω : SubmoduleInfinitePlaceLamNormLeData k K t ω d) (x : K) :
    x ∈ valuationSubringInProof_23 k K t ↔ ∃ r : ι → K, (∀ l, AevalCondition_16 k t (r l)) ∧ x = ∑ l, r l * ω l := by
  rw [hω.fin, aevalConditionEqSum]

omit [DecidableEq ι] in
theorem ratFuncEqSum (hω : SubmoduleInfinitePlaceLamNormLeData k K t ω d) (x : K) :
    x ∈ valuationSubringInProof_26 k K t ↔ ∃ r : ι → K, (∀ l, AddSubmonoidTotalDegreeCondition k t (r l)) ∧ x = ∑ l, r l * (ω l * t ^ (-d l)) := by
  rw [hω.inf, sumIdentity_505]

theorem valuationSubringMembership_5 (hω : SubmoduleInfinitePlaceLamNormLeData k K t ω d) (l : ι) : ω l ∈ valuationSubringInProof_23 k K t :=
  (ratFuncEqSum_2 hω _).2 ⟨fun j => if j = l then 1 else 0,
    fun j => by dsimp only; split_ifs; exacts [⟨1, by simp⟩, ⟨0, by simp⟩], by simp [ite_mul]⟩

theorem powMemValuationSubring (hω : SubmoduleInfinitePlaceLamNormLeData k K t ω d) (l : ι) : ω l * t ^ (-d l) ∈ valuationSubringInProof_26 k K t :=
  (ratFuncEqSum hω _).2 ⟨fun j => if j = l then 1 else 0,
    fun j => by dsimp only; split_ifs; exacts [⟨1, 1, one_ne_zero, le_rfl, by simp⟩, AddSubmonoidTotalDegreeCondition.aevalIff t], by simp [ite_mul]⟩

theorem rMemValuationSubring (hω : SubmoduleInfinitePlaceLamNormLeData k K t ω d) {r : K} (hr : AddSubmonoidTotalDegreeCondition k t r) :
    r ∈ valuationSubringInProof_26 k K t := by
  obtain ⟨s, hs, h1⟩ := (ratFuncEqSum hω 1).1 valuationSubringMembership_12
  refine (ratFuncEqSum hω r).2 ⟨fun l => r * s l, fun l => hr.mul (hs l), ?_⟩
  calc r = r * 1 := (mul_one r).symm
    _ = _ := by rw [h1, Finset.mul_sum]; simp only [mul_assoc]

theorem algebraMapIdentity_354 (hC : ValuationSubringRangeCondition) (hK : IntermediateFieldTrdegClosedTrdeg k K) (ht : Transcendental k t)
    (hω : SubmoduleInfinitePlaceLamNormLeData k K t ω d) {l : ι} (hl : d l ≤ 0) :
    d l = 0 ∧ ∃ c : k, c ≠ 0 ∧ ω l = algebraMap k K c := by
  have ht0Impl := valueNeZero_28 ht
  have shift : ∀ e : ℤ, e ≤ 0 → t ^ e * (ω l * t ^ (-d l)) ∈ valuationSubringInProof_26 k K t := fun e he =>
    mulMemValuationSubring (rMemValuationSubring hω (aevalNatDegreeOne t he)) (powMemValuationSubring hω l)
  have hmem := shift (d l) hl
  rw [mul_left_comm, ← zpow_add₀ ht0Impl, add_neg_cancel, zpow_zero, mul_one] at hmem
  obtain ⟨c, hc⟩ := xMemRange_5 hC hK (valuationSubringMembership_5 hω l) hmem
  have hNeInProof := hω.indep.ne_zero l
  have hc0 : c ≠ 0 := by rintro rfl; exact hNeInProof (by rw [← hc, map_zero])
  refine ⟨?_, c, hc0, hc.symm⟩
  by_contra hd
  have hmemImpl := shift (d l + 1) (by omega)
  rw [mul_left_comm, ← zpow_add₀ ht0Impl, show d l + 1 + -d l = 1 by ring, zpow_one] at hmemImpl
  obtain ⟨e, he⟩ := xMemRange_5 hC hK (mulMemValuationSubring_2 (valuationSubringMembership_5 hω l) tMemValuationSubring) hmemImpl
  have : t = algebraMap k K (e / c) := by
    rw [map_div₀, he, hc]; field_simp
  exact ht (by rw [this]; exact isAlgebraic_algebraMap _)

theorem indepAlgebraMapEq (hC : ValuationSubringRangeCondition) (hK : IntermediateFieldTrdegClosedTrdeg k K) (ht : Transcendental k t)
    (hω : SubmoduleInfinitePlaceLamNormLeData k K t ω d) {l₁ l₂ : ι} (h₁ : d l₁ ≤ 0) (h₂ : d l₂ ≤ 0) : l₁ = l₂ := by
  by_contra hNeInProof
  obtain ⟨-, c₁, hc₁, e₁⟩ := algebraMapIdentity_354 hC hK ht hω h₁
  obtain ⟨-, c₂, hc₂, e₂⟩ := algebraMapIdentity_354 hC hK ht hω h₂
  have := coeffEqZero_2 hω.indep
    (fun l => (if l = l₁ then algebraMap k K c₂ else 0) + (if l = l₂ then -algebraMap k K c₁ else 0))
    (fun l => add_mem (by split_ifs; exacts [IntermediateField.algebraMap_mem _ _, zero_mem _])
      (by split_ifs; exacts [neg_mem (IntermediateField.algebraMap_mem _ _), zero_mem _]))
    (by simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, e₁, e₂]; ring) l₁
  simp [hNeInProof] at this
  exact hc₂ this

theorem valueNonpos_32 (ht : Transcendental k t) (hω : SubmoduleInfinitePlaceLamNormLeData k K t ω d) : ∃ l, d l ≤ 0 := by
  by_contra hneg
  simp only [not_exists, not_le] at hneg
  obtain ⟨r, hr, h1⟩ := (ratFuncEqSum_2 hω 1).1 valuationSubringMembership_8
  obtain ⟨s, hs, h1Impl⟩ := (ratFuncEqSum hω 1).1 valuationSubringMembership_12
  have hg := coeffEqZero_2 hω.indep (fun l => r l - s l * t ^ (-d l))
    (fun l => sub_mem (hr l).zModIff (mul_mem (hs l).zModIff (powMembership_39 t _))) (by
      show ∑ l, (r l - s l * t ^ (-d l)) * ω l = 0
      have : ∑ l, (r l - s l * t ^ (-d l)) * ω l = (∑ l, r l * ω l) - ∑ l, s l * (ω l * t ^ (-d l)) := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun l _ => by ring
      rw [this, ← h1, ← h1Impl, sub_self])
  have hr0 : ∀ l, r l = 0 := by
    intro l
    obtain ⟨p, hp⟩ := hr l
    by_contra hNeInProof
    have hp0 : p ≠ 0 := by rintro rfl; exact hNeInProof (by simp [hp])
    have hb : AddSubmonoidTotalDegreeCondition k t (aeval t p * t ^ (-(-d l))) := by
      rw [neg_neg, ← hp, sub_eq_zero.mp (hg l), mul_assoc, ← zpow_add₀ (valueNeZero_28 ht),
        neg_add_cancel, zpow_zero, mul_one]
      exact hs l
    have := natDegreeLeD_3 ht hp0 hb
    have := hneg l
    omega
  exact one_ne_zero (h1.trans (by simp [hr0]))

theorem actionEqY_2 [CharZero k] (hC : ValuationSubringRangeCondition) (hK : IntermediateFieldTrdegClosedTrdeg k K) (ht : Transcendental k t)
    (hω : SubmoduleInfinitePlaceLamNormLeData k K t ω d) : ∃ (ω' : ι → K) (l₀ : ι), PosTraceZeroTraceReducedData k K t ω' d l₀ := by
  have ht0Impl := valueNeZero_28 ht
  obtain ⟨l₀, hl₀⟩ := valueNonpos_32 ht hω
  obtain ⟨hd₀, c, hc, hωc⟩ := algebraMapIdentity_354 hC hK ht hω hl₀
  have hpos : ∀ l, l ≠ l₀ → 0 < d l := fun l hl => by
    by_contra h; exact hl (indepAlgebraMapEq hC hK ht hω (by omega) hl₀)
  have houseNonneg : ∀ l, 0 ≤ d l := fun l => by
    by_cases hl : l = l₀
    · rw [hl, hd₀]
    · exact (hpos l hl).le
  let b := Module.Basis.mk hω.indep hω.span.ge
  have := Module.Free.of_basis b
  have htrImpl : ∀ l, ∃ q : k[X], (Algebra.trace k⟮t⟯ K (ω l) : K) = aeval t q ∧ (q.natDegree : ℤ) ≤ d l := by
    intro l
    obtain ⟨q, hq⟩ : AevalCondition_16 k t (Algebra.trace k⟮t⟯ K (ω l)) := by
      refine traceInProof_4 (AevalCondition_16 k t) (AevalCondition_16.aevalIff t) (fun _ _ => AevalCondition_16.add) (fun _ h => h.zModIff) b
        (e := fun _ => 1) (fun _ => one_ne_zero) (fun _ => one_mem _) fun i => ?_
      obtain ⟨r, hr, hx⟩ := (ratFuncEqSum_2 hω _).1 (mulMemValuationSubring_2 (valuationSubringMembership_5 hω l) (valuationSubringMembership_5 hω i))
      exact ⟨r, hr, by simpa [b] using hx⟩
    refine ⟨q, hq, ?_⟩
    by_cases hq0Impl : q = 0
    · simp [hq0Impl, houseNonneg l]
    refine natDegreeLeD_3 ht hq0Impl ?_
    have hT : ω l * t ^ (-d l) = (⟨t ^ (-d l), powMembership_39 t _⟩ : k⟮t⟯) • ω l := by
      rw [smul_def, smul_eq_mul, mul_comm]
    have := traceInProof_4 (AddSubmonoidTotalDegreeCondition k t) (AddSubmonoidTotalDegreeCondition.aevalIff t) (fun _ _ => AddSubmonoidTotalDegreeCondition.add ht)
      (fun _ h => h.zModIff) b (e := fun j => t ^ (-d j)) (fun _ => zpow_ne_zero _ ht0Impl)
      (fun _ => powMembership_39 t _) (x := ω l * t ^ (-d l)) fun i => by
        obtain ⟨r, hr, hx⟩ := (ratFuncEqSum hω _).1 (mulMemValuationSubring (powMemValuationSubring hω l) (powMemValuationSubring hω i))
        exact ⟨r, hr, by simpa [b] using hx⟩
    rw [hT, map_smul, smul_eq_mul] at this
    have e : ((⟨t ^ (-d l), powMembership_39 t _⟩ * Algebra.trace k⟮t⟯ K (ω l) : k⟮t⟯) : K) =
        t ^ (-d l) * aeval t q := by rw [← hq]; rfl
    rw [e, mul_comm] at this; exact this
  choose q hq hNatDegreeStrictBound using htrImpl
  have : Nonempty ι := ⟨l₀⟩
  let u : ι → k[X] := fun l => if l = l₀ then C (c - 1) else C ((Fintype.card ι : k)⁻¹) * q l
  have hud : ∀ l, ((u l).natDegree : ℤ) ≤ d l := by
    intro l
    by_cases hl : l = l₀
    · simp only [u, hl, ↓reduceIte, natDegree_C, Nat.cast_zero, hd₀, le_refl]
    · simp only [u, hl, ↓reduceIte]; exact (Int.ofNat_le.mpr (natDegree_C_mul_le _ _)).trans (hNatDegreeStrictBound l)
  let ω' : ι → K := fun l => ω l - aeval t (u l)
  have hc' : algebraMap k K c ≠ 0 := (map_ne_zero (algebraMap k K)).mpr hc
  have hTransfer_11 : ω' l₀ = 1 := by simp [ω', u, hωc]
  have hrel : ∀ l, ω l = ω' l + aeval t (u l) * ω' l₀ := by
    intro l; rw [hTransfer_11, mul_one]; simp [ω']
  have hEvalIdentity_2 : ∀ l, ω' l = ω l + aeval t (C (-c⁻¹) * u l) * ω l₀ := by
    intro l; simp only [ω', hωc, map_mul, aeval_C, map_neg, map_inv₀]; field_simp; ring
  have hspanImpl : ⊤ ≤ Submodule.span k⟮t⟯ (Set.range ω') := by
    rw [← hω.span, Submodule.span_le]
    rintro _ ⟨l, rfl⟩
    rw [hrel l]
    refine add_mem (Submodule.subset_span ⟨l, rfl⟩) ?_
    have : aeval t (u l) * ω' l₀ = (⟨aeval t (u l), mvPolynomialMemIntermediateField t _⟩ : k⟮t⟯) • ω' l₀ := by
      rw [smul_def, smul_eq_mul]
    rw [this]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨l₀, rfl⟩)
  have hindep : LinearIndependent k⟮t⟯ ω' :=
    linearIndependent_of_top_le_span_of_card_eq_finrank hspanImpl (Module.finrank_eq_card_basis b).symm
  have hfin : ∀ x, x ∈ valuationSubringInProof_23 k K t ↔ ∃ p : ι → k[X], x = ∑ l, aeval t (p l) * ω' l := by
    intro x
    rw [aevalConditionEqSum, ratFuncEqSum_2 hω]
    exact ⟨transfer (AevalCondition_16 k t) (AevalCondition_16.aevalIff t) (fun _ _ => AevalCondition_16.add) (fun _ _ => AevalCondition_16.mul) l₀
        (fun l => ⟨u l, rfl⟩) hrel,
      transfer (AevalCondition_16 k t) (AevalCondition_16.aevalIff t) (fun _ _ => AevalCondition_16.add) (fun _ _ => AevalCondition_16.mul) l₀
        (fun l => ⟨_, rfl⟩) hEvalIdentity_2⟩
  have hinf : ∀ x, x ∈ valuationSubringInProof_26 k K t ↔ ∃ a b : ι → k[X], (∀ l, b l ≠ 0) ∧
      (∀ l, (a l).natDegree ≤ (b l).natDegree) ∧ x = ∑ l, aeval t (a l) / aeval t (b l) * (ω' l * t ^ (-d l)) := by
    intro x
    rw [sumIdentity_505, ratFuncEqSum hω]
    constructor
    · refine transfer (AddSubmonoidTotalDegreeCondition k t) (AddSubmonoidTotalDegreeCondition.aevalIff t) (fun _ _ => AddSubmonoidTotalDegreeCondition.add ht) (fun _ _ => AddSubmonoidTotalDegreeCondition.mul)
        l₀ (w := fun l => aeval t (u l) * t ^ (-d l)) (fun l => aevalInProof_55 t (hud l)) fun l => ?_
      rw [hrel l, hd₀, hTransfer_11, neg_zero, zpow_zero]; ring
    · refine transfer (AddSubmonoidTotalDegreeCondition k t) (AddSubmonoidTotalDegreeCondition.aevalIff t) (fun _ _ => AddSubmonoidTotalDegreeCondition.add ht) (fun _ _ => AddSubmonoidTotalDegreeCondition.mul)
        l₀ (w := fun l => aeval t (C (-c⁻¹) * u l) * t ^ (-d l))
        (fun l => aevalInProof_55 t ((Int.ofNat_le.mpr (natDegree_C_mul_le _ _)).trans (hud l)))
        fun l => ?_
      rw [hEvalIdentity_2 l, hd₀, neg_zero, zpow_zero]; ring
  refine ⟨ω', l₀, ⟨⟨hindep, top_le_iff.mp hspanImpl, hfin, hinf⟩, hTransfer_11, hd₀, hpos, fun l hl => ?_⟩⟩
  have hn : ((Fintype.card ι : ℕ) : k⟮t⟯) ≠ 0 := by
    intro h
    have h' := congrArg (algebraMap k⟮t⟯ K) h
    rw [map_natCast, map_zero] at h'
    have : ((Fintype.card ι : ℕ) : k) = 0 := (algebraMap k K).injective (by rw [map_natCast, map_zero]; exact h')
    exact Fintype.card_ne_zero (Nat.cast_eq_zero.mp this)
  have hu : aeval t (u l) = algebraMap k⟮t⟯ K (Algebra.trace k⟮t⟯ K (ω l) / (Fintype.card ι : k⟮t⟯)) := by
    rw [map_div₀, map_natCast, IntermediateField.algebraMap_apply, hq l]
    simp only [u, hl, ↓reduceIte, map_mul, aeval_C, map_inv₀, map_natCast]
    ring
  show Algebra.trace k⟮t⟯ K (ω l - aeval t (u l)) = 0
  rw [hu, map_sub, Algebra.trace_algebraMap, Module.finrank_eq_card_basis b, nsmul_eq_mul,
    mul_div_cancel₀ _ hn, sub_self]

end Basis

end CharZeroTranscendentalCondition_10

open CharZeroTranscendentalCondition_10 in
theorem transferInProof_2 : CharZeroTranscendentalCondition_10 := by
  intro hC k K _ _ _ _ hK t ht m ω d hω
  obtain ⟨ω', l₀, h⟩ := actionEqY_2 hC hK ht hω
  exact ⟨ω', d, l₀, h⟩

end Arithmetic.CurveFunctionFields
