import Mathlib
import P.SpecialClosureComplexity.AuxiliaryModularForms.IsIntegralElemCondition
set_option autoImplicit false
noncomputable section
namespace PureShimura.AuxiliaryModularForms
open MvPolynomial

section
variable {σ : Type} [DecidableEq σ]

def supportCoeff_25 (τ : ℂ ≃+* ℂ) (p : MvPolynomial σ ℂ) : ℝ := ∑ μ ∈ p.support, ‖τ (p.coeff μ)‖

theorem supportCoeffEqCoeff_13 (τ : ℂ ≃+* ℂ) (p : MvPolynomial σ ℂ) (S : Finset (σ →₀ ℕ)) (h : p.support ⊆ S) :
    supportCoeff_25 τ p = ∑ μ ∈ S, ‖τ (p.coeff μ)‖ :=
  Finset.sum_subset h fun μ _ hμ => by rw [MvPolynomial.notMem_support_iff.mp hμ, map_zero, norm_zero]

theorem supportCoeffNonneg_6 (τ : ℂ ≃+* ℂ) (p : MvPolynomial σ ℂ) : 0 ≤ supportCoeff_25 τ p :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem supportCoeffEqZero_2 (τ : ℂ ≃+* ℂ) : supportCoeff_25 τ (0 : MvPolynomial σ ℂ) = 0 := by
  simp [supportCoeff_25]

theorem supportCoeffBound_67 (τ : ℂ ≃+* ℂ) (p q : MvPolynomial σ ℂ) : supportCoeff_25 τ (p + q) ≤ supportCoeff_25 τ p + supportCoeff_25 τ q := by
  rw [supportCoeffEqCoeff_13 τ (p + q) _ MvPolynomial.support_add, supportCoeffEqCoeff_13 τ p _ Finset.subset_union_left,
    supportCoeffEqCoeff_13 τ q _ Finset.subset_union_right, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun μ _ => ?_
  rw [MvPolynomial.coeff_add, map_add]
  exact norm_add_le _ _

theorem supportCoeffIdentity_13 (τ : ℂ ≃+* ℂ) (p : MvPolynomial σ ℂ) : supportCoeff_25 τ (-p) = supportCoeff_25 τ p := by
  simp [supportCoeff_25, MvPolynomial.support_neg]

theorem supportCoeffBound_63 (τ : ℂ ≃+* ℂ) (p q : MvPolynomial σ ℂ) : supportCoeff_25 τ (p - q) ≤ supportCoeff_25 τ p + supportCoeff_25 τ q := by
  rw [sub_eq_add_neg, ← supportCoeffIdentity_13 τ q]; exact supportCoeffBound_67 τ p (-q)

theorem supportCoeffBound_65 {ι : Type} (τ : ℂ ≃+* ℂ) (s : Finset ι) (f : ι → MvPolynomial σ ℂ) :
    supportCoeff_25 τ (∑ j ∈ s, f j) ≤ ∑ j ∈ s, supportCoeff_25 τ (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [supportCoeffEqZero_2]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (supportCoeffBound_67 τ _ _).trans (add_le_add le_rfl ih)

theorem supportCoeffBound_43 (τ : ℂ ≃+* ℂ) (c : ℂ) (p : MvPolynomial σ ℂ) : supportCoeff_25 τ (c • p) ≤ ‖τ c‖ * supportCoeff_25 τ p := by
  rw [supportCoeffEqCoeff_13 τ (c • p) p.support MvPolynomial.support_smul, supportCoeff_25, Finset.mul_sum]
  refine le_of_eq (Finset.sum_congr rfl fun μ _ => ?_)
  rw [MvPolynomial.coeff_smul, smul_eq_mul, map_mul, norm_mul]

theorem supportCoeffBound_49 (τ : ℂ ≃+* ℂ) (n : ℕ) (p : MvPolynomial σ ℂ) : supportCoeff_25 τ (n • p) ≤ n * supportCoeff_25 τ p := by
  rw [← Nat.cast_smul_eq_nsmul ℂ]
  refine (supportCoeffBound_43 τ _ p).trans (le_of_eq ?_)
  rw [map_natCast, Complex.norm_natCast]

theorem supportCoeffLeNorm (τ : ℂ ≃+* ℂ) (μ : σ →₀ ℕ) (c : ℂ) : supportCoeff_25 τ (monomial μ c) ≤ ‖τ c‖ := by
  rw [supportCoeffEqCoeff_13 τ _ {μ} MvPolynomial.support_monomial_subset, Finset.sum_singleton, MvPolynomial.coeff_monomial, if_pos rfl]

theorem supportCoeffBound_46 (τ : ℂ ≃+* ℂ) (p q : MvPolynomial σ ℂ) : supportCoeff_25 τ (p * q) ≤ supportCoeff_25 τ p * supportCoeff_25 τ q := by
  have h : p * q = ∑ α ∈ p.support, ∑ β ∈ q.support, monomial (α + β) (p.coeff α * q.coeff β) := by
    conv_lhs => rw [p.as_sum, q.as_sum]
    rw [Finset.sum_mul_sum]
    simp only [MvPolynomial.monomial_mul]
  have e : supportCoeff_25 τ p * supportCoeff_25 τ q = ∑ α ∈ p.support, ∑ β ∈ q.support, ‖τ (p.coeff α)‖ * ‖τ (q.coeff β)‖ := by
    unfold supportCoeff_25; rw [Finset.sum_mul_sum]
  rw [h, e]
  refine (supportCoeffBound_65 τ _ _).trans (Finset.sum_le_sum fun α _ => (supportCoeffBound_65 τ _ _).trans (Finset.sum_le_sum fun β _ => ?_))
  refine (supportCoeffLeNorm τ _ _).trans (le_of_eq ?_)
  rw [map_mul, norm_mul]

theorem pderivEqSupport_2 (i : σ) (p : MvPolynomial σ ℂ) :
    pderiv i p = ∑ α ∈ p.support, monomial (α - Finsupp.single i 1) (p.coeff α * α i) := by
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  simp only [MvPolynomial.pderiv_monomial]

theorem supportCoeffBound_53 (τ : ℂ ≃+* ℂ) (i : σ) (p : MvPolynomial σ ℂ) (D : ℕ) (hD : ∀ μ ∈ p.support, μ.degree ≤ D) :
    supportCoeff_25 τ (pderiv i p) ≤ D * supportCoeff_25 τ p := by
  have e : (D : ℝ) * supportCoeff_25 τ p = ∑ α ∈ p.support, D * ‖τ (p.coeff α)‖ := by unfold supportCoeff_25; rw [Finset.mul_sum]
  rw [pderivEqSupport_2, e]
  refine (supportCoeffBound_65 τ _ _).trans (Finset.sum_le_sum fun α hα => (supportCoeffLeNorm τ _ _).trans ?_)
  rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast, mul_comm]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (Finsupp.le_degree i α).trans (hD α hα)) (norm_nonneg _)

def SupportDegreeCondition (p : MvPolynomial σ ℂ) (t N : ℕ) : Prop := ∀ μ ∈ p.support, μ.degree + t = N

theorem mvPolynomialInProof_632 (t N : ℕ) : SupportDegreeCondition (0 : MvPolynomial σ ℂ) t N := by
  intro μ h; simp at h

theorem memUnionMvPolynomial_2 {p q : MvPolynomial σ ℂ} {t N : ℕ} (hp : SupportDegreeCondition p t N) (hq : SupportDegreeCondition q t N) :
    SupportDegreeCondition (p + q) t N := fun μ h => by
  rcases Finset.mem_union.mp (MvPolynomial.support_add h) with h | h
  exacts [hp μ h, hq μ h]

theorem mvPolynomialSupportNeg_2 {p : MvPolynomial σ ℂ} {t N : ℕ} (hp : SupportDegreeCondition p t N) : SupportDegreeCondition (-p) t N := fun μ h =>
  hp μ (by rwa [MvPolynomial.support_neg] at h)

theorem subEqAddNeg_8 {p q : MvPolynomial σ ℂ} {t N : ℕ} (hp : SupportDegreeCondition p t N) (hq : SupportDegreeCondition q t N) :
    SupportDegreeCondition (p - q) t N := by
  rw [sub_eq_add_neg]; exact memUnionMvPolynomial_2 hp (mvPolynomialSupportNeg_2 hq)

theorem sumMembership_82 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℂ) {t N : ℕ} (h : ∀ j ∈ s, SupportDegreeCondition (f j) t N) :
    SupportDegreeCondition (∑ j ∈ s, f j) t N := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using mvPolynomialInProof_632 (σ := σ) t N
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact memUnionMvPolynomial_2 (h a (Finset.mem_insert_self a s)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem castSmulEqNsmulMvPolynomial (n : ℕ) {p : MvPolynomial σ ℂ} {t N : ℕ} (hp : SupportDegreeCondition p t N) : SupportDegreeCondition (n • p) t N := by
  rw [← Nat.cast_smul_eq_nsmul ℂ]; exact fun μ h => hp μ (MvPolynomial.support_smul h)

theorem memAddMvPolynomial_3 {p q : MvPolynomial σ ℂ} {t₁ N₁ t₂ N₂ : ℕ} (hp : SupportDegreeCondition p t₁ N₁) (hq : SupportDegreeCondition q t₂ N₂) :
    SupportDegreeCondition (p * q) (t₁ + t₂) (N₁ + N₂) := fun μ h => by
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul p q h)
  have h1 := hp a ha; have h2 := hq b hb; rw [map_add]; omega

theorem multinomialInProof {p : MvPolynomial σ ℂ} {t N t' N' : ℕ} (hp : SupportDegreeCondition p t N) (h : ∀ s, s + t = N → s + t' = N') :
    SupportDegreeCondition p t' N' := fun μ hμ => h _ (hp μ hμ)

theorem finsuppMemSupport_5 (i : σ) (p : MvPolynomial σ ℂ) (ν : σ →₀ ℕ) (h : ν ∈ (pderiv i p).support) :
    ν + Finsupp.single i 1 ∈ p.support := by
  rw [MvPolynomial.mem_support_iff, pderivEqSupport_2, MvPolynomial.coeff_sum] at h
  obtain ⟨α, hα, hNeInProof⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [MvPolynomial.coeff_monomial] at hNeInProof
  split_ifs at hNeInProof with he
  · have h1 : α i ≠ 0 := by intro h0; apply hNeInProof; simp [h0]
    have h2 : Finsupp.single i 1 ≤ α := Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr h1)
    rw [← he, tsub_add_cancel_of_le h2]; exact hα
  · exact absurd rfl hNeInProof

theorem pderivInProof_10 (i : σ) {p : MvPolynomial σ ℂ} {t N : ℕ} (hp : SupportDegreeCondition p t N) : SupportDegreeCondition (pderiv i p) (t + 1) N :=
  fun ν h => by
  have := hp _ (finsuppMemSupport_5 i p ν h); rw [map_add, Finsupp.degree_single] at this; omega

theorem mvPolynomialMemSupportIff_2 (p : MvPolynomial σ ℂ) (D : ℕ) (h : p.IsHomogeneous D) : SupportDegreeCondition p 0 D := by
  intro μ hμ
  have := h (MvPolynomial.mem_support_iff.mp hμ)
  rw [add_zero, Finsupp.degree_eq_weight_one]; exact this

def CoeffCondition_19 (S : Subring ℂ) (p : MvPolynomial σ ℂ) : Prop := ∀ μ, p.coeff μ ∈ S

theorem coeffCondition_92 {S : Subring ℂ} {p q : MvPolynomial σ ℂ} (hp : CoeffCondition_19 S p) (hq : CoeffCondition_19 S q) : CoeffCondition_19 S (p + q) :=
  fun μ => by rw [MvPolynomial.coeff_add]; exact add_mem (hp μ) (hq μ)

theorem coeffCondition_79 {S : Subring ℂ} {p q : MvPolynomial σ ℂ} (hp : CoeffCondition_19 S p) (hq : CoeffCondition_19 S q) : CoeffCondition_19 S (p - q) :=
  fun μ => by rw [coeff_sub]; exact sub_mem (hp μ) (hq μ)

theorem coeffCondition_67 {S : Subring ℂ} {p q : MvPolynomial σ ℂ} (hp : CoeffCondition_19 S p) (hq : CoeffCondition_19 S q) : CoeffCondition_19 S (p * q) :=
  fun μ => by rw [coeff_mul]; exact sum_mem fun x _ => mul_mem (hp _) (hq _)

theorem coeffConditionMembership_2 {S : Subring ℂ} {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℂ) (h : ∀ j ∈ s, CoeffCondition_19 S (f j)) :
    CoeffCondition_19 S (∑ j ∈ s, f j) := fun μ => by
  rw [coeff_sum]; exact sum_mem fun j hj => h j hj μ

theorem coeffCondition_84 {S : Subring ℂ} (n : ℕ) {p : MvPolynomial σ ℂ} (hp : CoeffCondition_19 S p) : CoeffCondition_19 S (n • p) := fun μ => by
  rw [← Nat.cast_smul_eq_nsmul ℂ, coeff_smul, smul_eq_mul]; exact mul_mem (natCast_mem S n) (hp μ)

theorem coeffConditionPderiv {S : Subring ℂ} (i : σ) {p : MvPolynomial σ ℂ} (hp : CoeffCondition_19 S p) : CoeffCondition_19 S (pderiv i p) :=
  fun μ => by
  rw [pderivEqSupport_2, coeff_sum]
  refine sum_mem fun α _ => ?_
  rw [coeff_monomial]
  split_ifs
  · exact mul_mem (hp α) (natCast_mem S _)
  · exact zero_mem S

theorem aevalIdentity_540 {R : Type} [CommRing R] [Algebra ℂ R] (x : σ → R) (D : Derivation ℂ R R) (i : σ) (u : R)
    (hD : ∀ j, D (x j) = if j = i then u else 0) (p : MvPolynomial σ ℂ) :
    D (aeval x p) = aeval x (pderiv i p) * u := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add, add_mul]
  | mul_X p j hp =>
    have e1 : D (aeval x (p * X j)) = aeval x p * D (x j) + x j * D (aeval x p) := by
      rw [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    have e2 : pderiv i (p * X j) = p * pderiv i (X j) + X j * pderiv i p := by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    rw [e1, e2, hp, hD, pderiv_X]
    by_cases h : j = i
    · subst h; rw [if_pos rfl]; simp only [Pi.single_eq_same, map_add, map_mul, map_one, aeval_X]; ring
    · rw [if_neg h]; simp only [Pi.single_eq_of_ne h, map_add, map_mul, map_zero, aeval_X]; ring

theorem supportLeDegree [Fintype σ] (z : σ → ℂ) (α : σ →₀ ℕ) : ‖∏ i ∈ α.support, z i ^ α i‖ ≤ ‖z‖ ^ α.degree := by
  rw [norm_prod, Finsupp.degree_apply, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
  rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm z i) _

theorem aevalLeSupportCoeff_5 [Fintype σ] {R : Type} [CommRing R] [Algebra ℂ R] (x : σ → R) (τ : ℂ ≃+* ℂ) (χ : R →+* ℂ)
    (hχ : ∀ c, χ (algebraMap ℂ R c) = τ c) (p : MvPolynomial σ ℂ) (t N : ℕ) (hp : SupportDegreeCondition p t N) :
    ‖χ (aeval x p)‖ * ‖χ ∘ x‖ ^ t ≤ supportCoeff_25 τ p * ‖χ ∘ x‖ ^ N := by
  have e : supportCoeff_25 τ p * ‖χ ∘ x‖ ^ N = ∑ μ ∈ p.support, ‖τ (p.coeff μ)‖ * ‖χ ∘ x‖ ^ N := by
    unfold supportCoeff_25; rw [Finset.sum_mul]
  rw [e]
  conv_lhs => rw [p.as_sum]
  rw [map_sum, map_sum]
  refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (pow_nonneg (norm_nonneg _) _)).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun μ hμ => ?_
  rw [aeval_monomial, map_mul, hχ, Finsupp.prod, map_prod, norm_mul, mul_assoc, ← hp μ hμ, pow_add]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (pow_nonneg (norm_nonneg _) _)) (norm_nonneg _)
  simp only [map_pow]
  exact supportLeDegree (χ ∘ x) μ

theorem countIdentity_4 [Fintype σ] (l : List σ) : ∑ i, l.count i = l.length := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.count_cons, Finset.sum_add_distrib, ih]

theorem factorialLeCard [Fintype σ] (l : List σ) :
    l.length.factorial ≤ Fintype.card σ ^ l.length * ∏ i, (l.count i).factorial := by
  have h1 := Nat.multinomial_spec (Finset.univ : Finset σ) (fun i => l.count i)
  rw [countIdentity_4] at h1
  have h2 : Nat.multinomial Finset.univ (fun i => l.count i) ≤ Fintype.card σ ^ l.length := by
    have h3 := Finset.sum_pow_eq_sum_piAntidiag (R := ℕ) (Finset.univ : Finset σ) (fun _ => 1) l.length
    simp only [one_pow, Finset.prod_const_one, mul_one, Finset.sum_const, Finset.card_univ, smul_eq_mul] at h3
    rw [h3]
    exact Finset.single_le_sum (f := fun k => Nat.multinomial Finset.univ k) (fun _ _ => Nat.zero_le _)
      (Finset.mem_piAntidiag.mpr ⟨countIdentity_4 l, fun i _ => Finset.mem_univ i⟩)
  rw [← h1, mul_comm]; exact Nat.mul_le_mul_right _ h2

theorem supportLeCard_4 [Fintype σ] (p : MvPolynomial σ ℂ) (D : ℕ) (hp : SupportDegreeCondition p 0 D) :
    p.support.card ≤ (D + 1) ^ Fintype.card σ := by
  have : p.support.card ≤ (Finset.univ : Finset (σ → Fin (D + 1))).card := by
    refine Finset.card_le_card_of_injOn (fun μ i => ⟨min (μ i) D, Nat.lt_succ_of_le (min_le_right _ _)⟩)
      (by intro a _; simp) ?_
    intro μ hμ ν hν h
    ext i
    have h1 : min (μ i) D = min (ν i) D := congrArg Fin.val (congrFun h i)
    have hValuePos_29 : μ i ≤ D := (Finsupp.le_degree i μ).trans (by have := hp μ hμ; omega)
    have hMapNeZeroDistinct_2 : ν i ≤ D := (Finsupp.le_degree i ν).trans (by have := hp ν hν; omega)
    rwa [min_eq_left hValuePos_29, min_eq_left hMapNeZeroDistinct_2] at h1
  simpa [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] using this

end

theorem powLeExp_25 (n k F e : ℕ) (β L T : ℝ) (hF : 0 < F) (hfactImpl : (n.factorial : ℝ) ≤ (e + 1 : ℝ) ^ n * F)
    (hβ : 0 ≤ β) (hL : 0 ≤ L) (hT : 1 ≤ T) (hq : β * (e + 1) * Real.exp 1 ≤ Real.exp T) :
    (β * (k + n + L)) ^ n / F ≤ Real.exp (L + (k + n) * T) := by
  have hx : 0 ≤ (k + n + L : ℝ) := by positivity
  have h1 : (k + n + L : ℝ) ^ n ≤ Real.exp (k + n + L) * n.factorial := by
    have := Real.pow_div_factorial_le_exp _ hx n
    rwa [div_le_iff₀ (by positivity)] at this
  rw [div_le_iff₀ (by exact_mod_cast hF)]
  calc (β * (k + n + L)) ^ n = β ^ n * (k + n + L) ^ n := mul_pow _ _ _
    _ ≤ β ^ n * (Real.exp (k + n + L) * n.factorial) := mul_le_mul_of_nonneg_left h1 (pow_nonneg hβ n)
    _ ≤ β ^ n * (Real.exp (k + n + L) * ((e + 1) ^ n * F)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfactImpl (Real.exp_pos _).le) (pow_nonneg hβ n)
    _ = (β * (e + 1) * Real.exp 1) ^ n * Real.exp (k + L) * F := by
        rw [mul_pow, mul_pow, show (k + n + L : ℝ) = n * 1 + (k + L) by ring, Real.exp_add, Real.exp_nat_mul]; ring
    _ ≤ Real.exp T ^ n * Real.exp (k + L) * F := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le) (by positivity)
        exact pow_le_pow_left₀ (by positivity) hq n
    _ = Real.exp (n * T + (k + L)) * F := by rw [Real.exp_add (n * T) (k + L), Real.exp_nat_mul]
    _ ≤ Real.exp (L + (k + n) * T) * F := by
        refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (by positivity)
        nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (sub_nonneg.mpr hT)]

theorem castLeExp (e d : ℕ) (Y castInProof_2 : ℝ) (hY : (d + 2 : ℝ) ≤ Y) (hA0Impl : 0 ≤ castInProof_2) (hA : castInProof_2 ≤ (d + 2 : ℝ) ^ (e + 1)) :
    ((2 * d + 1) * (castInProof_2 * Real.exp Y) + 1) * (e + 1) * Real.exp 1 ≤ Real.exp (Y ^ (2 * e + 5)) := by
  set E := Real.exp Y with hE
  have hOneIdentity_12 : (2 : ℝ) ≤ Y := by have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith
  have hYE : Y + 1 ≤ E := Real.add_one_le_exp Y
  have hE2Impl : (2 : ℝ) ≤ E := by linarith
  have hE0 : 0 ≤ E := by linarith
  have he1 : Real.exp 1 ≤ E := Real.exp_le_exp.mpr (by linarith)
  have hPowEqBy_490 : (e + 1 : ℝ) ≤ E ^ e := by
    have h1 : e + 1 ≤ 2 ^ e := Nat.lt_two_pow_self
    have h2 : ((e + 1 : ℕ) : ℝ) ≤ ((2 ^ e : ℕ) : ℝ) := by exact_mod_cast h1
    push_cast at h2
    exact h2.trans (pow_le_pow_left₀ (by norm_num) hE2Impl e)
  have hPolynomialGtAlgebraMap : 0 ≤ Y ^ (e + 1) * E := by positivity
  have hB : (2 * d + 1) * (castInProof_2 * E) + 1 ≤ 2 * Y ^ (e + 2) * E := by
    have h1 : castInProof_2 * E ≤ Y ^ (e + 1) * E :=
      mul_le_mul_of_nonneg_right (hA.trans (pow_le_pow_left₀ (by positivity) hY _)) hE0
    have h2 : 1 ≤ Y ^ (e + 1) * E := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) (by linarith)
    have h3 : (2 * d + 2 : ℝ) ≤ 2 * Y := by linarith
    calc (2 * d + 1) * (castInProof_2 * E) + 1 ≤ (2 * d + 1) * (Y ^ (e + 1) * E) + Y ^ (e + 1) * E :=
          add_le_add (mul_le_mul_of_nonneg_left h1 (by positivity)) h2
      _ = (2 * d + 2) * (Y ^ (e + 1) * E) := by ring
      _ ≤ 2 * Y * (Y ^ (e + 1) * E) := mul_le_mul_of_nonneg_right h3 hPolynomialGtAlgebraMap
      _ = 2 * Y ^ (e + 2) * E := by ring
  have hYLeP : Y ^ (e + 2) ≤ E ^ (e + 2) := pow_le_pow_left₀ (by linarith) (by linarith) _
  have hlinImpl : ((2 * e + 5 : ℕ) : ℝ) * Y ≤ Y ^ (2 * e + 5) := by
    have h1 : 2 * e + 5 ≤ 2 ^ (2 * e + 4) := Nat.lt_two_pow_self
    have h2 : ((2 * e + 5 : ℕ) : ℝ) ≤ ((2 ^ (2 * e + 4) : ℕ) : ℝ) := by exact_mod_cast h1
    push_cast at h2 ⊢
    have h3 : (2 : ℝ) ^ (2 * e + 4) ≤ Y ^ (2 * e + 4) := pow_le_pow_left₀ (by norm_num) hOneIdentity_12 _
    rw [pow_succ]
    nlinarith
  calc ((2 * d + 1) * (castInProof_2 * E) + 1) * (e + 1) * Real.exp 1 ≤ (2 * Y ^ (e + 2) * E) * E ^ e * E := by
        refine mul_le_mul (mul_le_mul hB hPowEqBy_490 (by positivity) (by positivity)) he1 (Real.exp_pos _).le (by positivity)
    _ ≤ (E * E ^ (e + 2) * E) * E ^ e * E := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) hE0
        exact mul_le_mul_of_nonneg_right (mul_le_mul hE2Impl hYLeP (by positivity) hE0) hE0
    _ = E ^ (2 * e + 5) := by ring
    _ = Real.exp (((2 * e + 5 : ℕ) : ℝ) * Y) := by rw [hE, ← Real.exp_nat_mul]
    _ ≤ Real.exp (Y ^ (2 * e + 5)) := Real.exp_le_exp.mpr hlinImpl

theorem normNonneg_5 (z : ℂ) (hz : IsIntegral ℚ z) : ∃ B : ℝ, 0 ≤ B ∧ ∀ τ : ℂ ≃+* ℂ, ‖τ z‖ ≤ B := by
  have hn : ∀ a ∈ ((minpoly ℚ z).aroots ℂ).map (‖·‖), (0 : ℝ) ≤ a := by
    intro a ha; obtain ⟨b, _, rfl⟩ := Multiset.mem_map.mp ha; exact norm_nonneg _
  refine ⟨(((minpoly ℚ z).aroots ℂ).map (‖·‖)).sum, Multiset.sum_nonneg hn, fun τ => ?_⟩
  have hr : τ z ∈ (minpoly ℚ z).aroots ℂ := by
    rw [Polynomial.mem_aroots]
    refine ⟨minpoly.ne_zero hz, ?_⟩
    have := Polynomial.aeval_algHom_apply (τ.toRingHom.toRatAlgHom) z (minpoly ℚ z)
    rw [minpoly.aeval, map_zero] at this
    exact this
  exact Multiset.single_le_sum hn _ (Multiset.mem_map_of_mem _ hr)

theorem supportCoeffNonneg_3 {σ : Type} [DecidableEq σ] (q : MvPolynomial σ ℂ) (hq : ∀ μ, IsIntegral ℚ (q.coeff μ)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ τ : ℂ ≃+* ℂ, supportCoeff_25 τ q ≤ M := by
  choose B hB0 hB using fun μ => normNonneg_5 (q.coeff μ) (hq μ)
  exact ⟨∑ μ ∈ q.support, B μ, Finset.sum_nonneg fun μ _ => hB0 μ,
    fun τ => by unfold supportCoeff_25; exact Finset.sum_le_sum fun μ _ => hB μ τ⟩

section
variable {σ : Type} [Fintype σ] [DecidableEq σ] {R : Type} [CommRing R] [Algebra ℂ R] {m : ℕ}

def aevalInProof_23 (x : σ → R) (φ : Fin m → R) (P : Fin m → MvPolynomial σ ℂ) : R := ∑ b, aeval x (P b) * φ b

def mvPolynomialInProof_949 (𝔇 : MvPolynomial σ ℂ) (Q : σ → Fin m → Fin m → MvPolynomial σ ℂ) (i : σ) (n : ℕ)
    (P : Fin m → MvPolynomial σ ℂ) : Fin m → MvPolynomial σ ℂ :=
  fun b => pderiv i (P b) * 𝔇 + ∑ a, P a * Q i a b - n • (pderiv i 𝔇 * P b)

def mvPolynomialInProof_532 (𝔇 : MvPolynomial σ ℂ) (Q : σ → Fin m → Fin m → MvPolynomial σ ℂ) (P₀ : Fin m → MvPolynomial σ ℂ) :
    List σ → Fin m → MvPolynomial σ ℂ
  | [] => P₀
  | i :: l => mvPolynomialInProof_949 𝔇 Q i l.length (mvPolynomialInProof_532 𝔇 Q P₀ l)

def supportCoeff_22 (τ : ℂ ≃+* ℂ) (P : Fin m → MvPolynomial σ ℂ) : ℝ := ∑ b, supportCoeff_25 τ (P b)

theorem aevalIdentity_620 (x : σ → R) (δ : σ → Derivation ℂ R R) (𝔇 : MvPolynomial σ ℂ) (φ : Fin m → R)
    (Q : σ → Fin m → Fin m → MvPolynomial σ ℂ)
    (hxi : ∀ i, δ i (x i) = aeval x 𝔇) (hxl : ∀ i l, l ≠ i → δ i (x l) = 0)
    (hQ : ∀ i a, δ i (φ a) = aevalInProof_23 x φ (Q i a)) (i : σ) (n : ℕ) (P : Fin m → MvPolynomial σ ℂ) :
    aevalInProof_23 x φ (mvPolynomialInProof_949 𝔇 Q i n P) = δ i (aevalInProof_23 x φ P) - ((n : R) * aeval x (pderiv i 𝔇)) * aevalInProof_23 x φ P := by
  have hD : ∀ j, δ i (x j) = if j = i then aeval x 𝔇 else 0 := by
    intro j; split_ifs with h
    · subst h; exact hxi j
    · exact hxl i j h
  have hc := aevalIdentity_540 x (δ i) i (aeval x 𝔇) hD
  have h1 : δ i (aevalInProof_23 x φ P) = ∑ b, aeval x (pderiv i (P b) * 𝔇) * φ b + ∑ b, aeval x (∑ a, P a * Q i a b) * φ b := by
    have e1 : δ i (aevalInProof_23 x φ P) = ∑ b, (aeval x (P b) * aevalInProof_23 x φ (Q i b) + φ b * (aeval x (pderiv i (P b)) * aeval x 𝔇)) := by
      unfold aevalInProof_23
      rw [map_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hc, hQ]
      rfl
    rw [e1, Finset.sum_add_distrib, add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun b _ => ?_
      rw [map_mul]; ring
    · unfold aevalInProof_23
      simp only [map_sum, map_mul, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      ring
  have h2 : ((n : R) * aeval x (pderiv i 𝔇)) * aevalInProof_23 x φ P = ∑ b, aeval x (n • (pderiv i 𝔇 * P b)) * φ b := by
    unfold aevalInProof_23
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_nsmul, map_mul, nsmul_eq_mul]; ring
  rw [h1, h2]
  unfold aevalInProof_23 mvPolynomialInProof_949
  simp only [map_add, map_sub, add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]

theorem aevalEqRangeFilter (x : σ → R) (δ : σ → Derivation ℂ R R) (𝔇 : MvPolynomial σ ℂ) (φ : Fin m → R)
    (Q : σ → Fin m → Fin m → MvPolynomial σ ℂ)
    (hxi : ∀ i, δ i (x i) = aeval x 𝔇) (hxl : ∀ i l, l ≠ i → δ i (x l) = 0)
    (hQ : ∀ i a, δ i (φ a) = aevalInProof_23 x φ (Q i a)) (P₀ : Fin m → MvPolynomial σ ℂ) (l : List σ) :
    aevalInProof_23 x φ (mvPolynomialInProof_532 𝔇 Q P₀ l) = rangeFilter x δ 𝔇 l (aevalInProof_23 x φ P₀) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [mvPolynomialInProof_532, aevalIdentity_620 x δ 𝔇 φ Q hxi hxl hQ, ih]
    simp only [rangeFilter, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, smul_eq_mul]
    rfl

theorem mvPolynomialInProof_770 (𝔇 : MvPolynomial σ ℂ) (Q : σ → Fin m → Fin m → MvPolynomial σ ℂ) (κ : Fin m → ℕ) (d : ℕ)
    (multinomialInProof_3 : SupportDegreeCondition 𝔇 0 (d + 1)) (multinomialInProof_2 : ∀ i a b, SupportDegreeCondition (Q i a b) (κ b) (κ a + d)) (i : σ) (n N : ℕ)
    (P : Fin m → MvPolynomial σ ℂ) (hP : ∀ b, SupportDegreeCondition (P b) (κ b) N) (b : Fin m) :
    SupportDegreeCondition (mvPolynomialInProof_949 𝔇 Q i n P b) (κ b) (N + d) := by
  unfold mvPolynomialInProof_949
  refine subEqAddNeg_8 (memUnionMvPolynomial_2 ?_ ?_) ?_
  · exact multinomialInProof (memAddMvPolynomial_3 (pderivInProof_10 i (hP b)) multinomialInProof_3) (fun s hs => by omega)
  · exact sumMembership_82 _ _ fun a _ => multinomialInProof (memAddMvPolynomial_3 (hP a) (multinomialInProof_2 i a b)) (fun s hs => by omega)
  · exact castSmulEqNsmulMvPolynomial n (multinomialInProof (memAddMvPolynomial_3 (pderivInProof_10 i multinomialInProof_3) (hP b)) (fun s hs => by omega))

theorem mvPolynomialInProof_639 (𝔇 : MvPolynomial σ ℂ) (Q : σ → Fin m → Fin m → MvPolynomial σ ℂ) (κ : Fin m → ℕ) (d : ℕ)
    (multinomialInProof_3 : SupportDegreeCondition 𝔇 0 (d + 1)) (multinomialInProof_2 : ∀ i a b, SupportDegreeCondition (Q i a b) (κ b) (κ a + d)) (k : ℕ)
    (P₀ : Fin m → MvPolynomial σ ℂ) (h0 : ∀ b, SupportDegreeCondition (P₀ b) (κ b) k) (l : List σ) (b : Fin m) :
    SupportDegreeCondition (mvPolynomialInProof_532 𝔇 Q P₀ l b) (κ b) (k + l.length * d) := by
  induction l generalizing b with
  | nil => simpa [mvPolynomialInProof_532] using h0 b
  | cons i l ih =>
    have e : k + (i :: l).length * d = k + l.length * d + d := by rw [List.length_cons]; ring
    rw [e]
    exact mvPolynomialInProof_770 𝔇 Q κ d multinomialInProof_3 multinomialInProof_2 i _ _ _ ih b

theorem coeffConditionMvPolynomial_5 (S : Subring ℂ) (𝔇 : MvPolynomial σ ℂ) (Q : σ → Fin m → Fin m → MvPolynomial σ ℂ)
    (multinomialInProof_3 : CoeffCondition_19 S 𝔇) (hQ : ∀ i a b, CoeffCondition_19 S (Q i a b)) (P₀ : Fin m → MvPolynomial σ ℂ)
    (h0 : ∀ b, CoeffCondition_19 S (P₀ b)) (l : List σ) (b : Fin m) : CoeffCondition_19 S (mvPolynomialInProof_532 𝔇 Q P₀ l b) := by
  induction l generalizing b with
  | nil => exact h0 b
  | cons i l ih =>
    exact coeffCondition_79 (coeffCondition_92 (coeffCondition_67 (coeffConditionPderiv i (ih b)) multinomialInProof_3)
      (coeffConditionMembership_2 _ _ fun a _ => coeffCondition_67 (ih a) (hQ i a b))) (coeffCondition_84 _ (coeffCondition_67 (coeffConditionPderiv i multinomialInProof_3) (ih b)))

theorem supportCoeffBound_42 (τ : ℂ ≃+* ℂ) (𝔇 : MvPolynomial σ ℂ) (Q : σ → Fin m → Fin m → MvPolynomial σ ℂ) (κ : Fin m → ℕ)
    (d : ℕ) (A L : ℝ) (multinomialInProof_3 : SupportDegreeCondition 𝔇 0 (d + 1)) (hA : supportCoeff_25 τ 𝔇 ≤ A) (i : σ) (hL : ∀ a, ∑ b, supportCoeff_25 τ (Q i a b) ≤ L)
    (n N : ℕ) (P : Fin m → MvPolynomial σ ℂ) (hP : ∀ b, SupportDegreeCondition (P b) (κ b) N) :
    supportCoeff_22 τ (mvPolynomialInProof_949 𝔇 Q i n P) ≤ (N * A + L + n * ((d + 1) * A)) * supportCoeff_22 τ P := by
  have hdegImpl : ∀ b, ∀ μ ∈ (P b).support, μ.degree ≤ N := fun b μ hμ => by have := hP b μ hμ; omega
  have hDegreeIdentity_4 : ∀ μ ∈ 𝔇.support, μ.degree ≤ d + 1 := fun μ hμ => by have := multinomialInProof_3 μ hμ; omega
  have hA0Impl : 0 ≤ A := (supportCoeffNonneg_6 τ 𝔇).trans hA
  have hpd : supportCoeff_25 τ (pderiv i 𝔇) ≤ (d + 1) * A := by
    refine (supportCoeffBound_53 τ i 𝔇 (d + 1) hDegreeIdentity_4).trans ?_
    push_cast; exact mul_le_mul_of_nonneg_left hA (by positivity)
  have hb : ∀ b, supportCoeff_25 τ (mvPolynomialInProof_949 𝔇 Q i n P b) ≤
      (N * A + n * ((d + 1) * A)) * supportCoeff_25 τ (P b) + ∑ a, supportCoeff_25 τ (P a) * supportCoeff_25 τ (Q i a b) := by
    intro b
    unfold mvPolynomialInProof_949
    have t1 : supportCoeff_25 τ (pderiv i (P b) * 𝔇) ≤ N * supportCoeff_25 τ (P b) * A :=
      (supportCoeffBound_46 τ _ _).trans (mul_le_mul (supportCoeffBound_53 τ i (P b) N (hdegImpl b)) hA (supportCoeffNonneg_6 τ 𝔇)
        (mul_nonneg (Nat.cast_nonneg _) (supportCoeffNonneg_6 τ _)))
    have t2 : supportCoeff_25 τ (∑ a, P a * Q i a b) ≤ ∑ a, supportCoeff_25 τ (P a) * supportCoeff_25 τ (Q i a b) :=
      (supportCoeffBound_65 τ _ _).trans (Finset.sum_le_sum fun a _ => supportCoeffBound_46 τ _ _)
    have t3Impl : supportCoeff_25 τ (n • (pderiv i 𝔇 * P b)) ≤ n * ((d + 1) * A * supportCoeff_25 τ (P b)) :=
      (supportCoeffBound_49 τ n _).trans (mul_le_mul_of_nonneg_left ((supportCoeffBound_46 τ _ _).trans
        (mul_le_mul_of_nonneg_right hpd (supportCoeffNonneg_6 τ _))) (Nat.cast_nonneg n))
    have univPiFinset := supportCoeffBound_63 τ (pderiv i (P b) * 𝔇 + ∑ a, P a * Q i a b) (n • (pderiv i 𝔇 * P b))
    have ltOfLeOfNeSubAddCancel := supportCoeffBound_67 τ (pderiv i (P b) * 𝔇) (∑ a, P a * Q i a b)
    calc _ ≤ N * supportCoeff_25 τ (P b) * A + ∑ a, supportCoeff_25 τ (P a) * supportCoeff_25 τ (Q i a b) + n * ((d + 1) * A * supportCoeff_25 τ (P b)) := by
          linarith
      _ = _ := by ring
  unfold supportCoeff_22
  refine (Finset.sum_le_sum fun b _ => hb b).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm]
  have : ∑ a, ∑ b, supportCoeff_25 τ (P a) * supportCoeff_25 τ (Q i a b) ≤ L * ∑ a, supportCoeff_25 τ (P a) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [← Finset.mul_sum, mul_comm]
    exact mul_le_mul_of_nonneg_right (hL a) (supportCoeffNonneg_6 τ _)
  nlinarith [this]

theorem supportCoeffBound_33 (τ : ℂ ≃+* ℂ) (𝔇 : MvPolynomial σ ℂ) (Q : σ → Fin m → Fin m → MvPolynomial σ ℂ) (κ : Fin m → ℕ)
    (d : ℕ) (A L : ℝ) (multinomialInProof_3 : SupportDegreeCondition 𝔇 0 (d + 1)) (multinomialInProof_2 : ∀ i a b, SupportDegreeCondition (Q i a b) (κ b) (κ a + d))
    (hA : supportCoeff_25 τ 𝔇 ≤ A) (hL : ∀ i a, ∑ b, supportCoeff_25 τ (Q i a b) ≤ L) (hL0Impl : 0 ≤ L) (k : ℕ)
    (P₀ : Fin m → MvPolynomial σ ℂ) (h0 : ∀ b, SupportDegreeCondition (P₀ b) (κ b) k) (l : List σ) :
    supportCoeff_22 τ (mvPolynomialInProof_532 𝔇 Q P₀ l) ≤ (((2 * d + 1) * A + 1) * (k + l.length + L)) ^ l.length * supportCoeff_22 τ P₀ := by
  have hA0Impl : 0 ≤ A := (supportCoeffNonneg_6 τ 𝔇).trans hA
  have filterInProof_54 : 0 ≤ (2 * d + 1) * A + 1 := by positivity
  induction l with
  | nil => simp [mvPolynomialInProof_532]
  | cons i l ih =>
    have hs := supportCoeffBound_42 τ 𝔇 Q κ d A L multinomialInProof_3 hA i (hL i) l.length (k + l.length * d) (mvPolynomialInProof_532 𝔇 Q P₀ l)
      (mvPolynomialInProof_639 𝔇 Q κ d multinomialInProof_3 multinomialInProof_2 k P₀ h0 l)
    have hn0Impl : 0 ≤ supportCoeff_22 τ (mvPolynomialInProof_532 𝔇 Q P₀ l) := Finset.sum_nonneg fun _ _ => supportCoeffNonneg_6 τ _
    have hr0 : 0 ≤ supportCoeff_22 τ P₀ := Finset.sum_nonneg fun _ _ => supportCoeffNonneg_6 τ _
    have hf : ((k + l.length * d : ℕ) : ℝ) * A + L + l.length * ((d + 1) * A) ≤
        ((2 * d + 1) * A + 1) * (k + (l.length + 1) + L) := by
      have key : ((2 * d + 1) * A + 1) * (k + (l.length + 1) + L) - (((k + l.length * d : ℕ) : ℝ) * A + L + l.length * ((d + 1) * A))
          = 2 * d * A * k + (2 * d + 1) * A + (2 * d + 1) * A * L + k + l.length + 1 := by push_cast; ring
      have : 0 ≤ 2 * d * A * k + (2 * d + 1) * A + (2 * d + 1) * A * L + k + l.length + 1 := by positivity
      linarith
    have hpowImpl : (((2 * d + 1) * A + 1) * (k + l.length + L)) ^ l.length ≤
        (((2 * d + 1) * A + 1) * (k + (l.length + 1) + L)) ^ l.length :=
      pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (by linarith) filterInProof_54) _
    simp only [mvPolynomialInProof_532, List.length_cons]
    push_cast
    calc supportCoeff_22 τ (mvPolynomialInProof_949 𝔇 Q i l.length (mvPolynomialInProof_532 𝔇 Q P₀ l))
        ≤ (((k + l.length * d : ℕ) : ℝ) * A + L + l.length * ((d + 1) * A)) * supportCoeff_22 τ (mvPolynomialInProof_532 𝔇 Q P₀ l) := hs
      _ ≤ (((2 * d + 1) * A + 1) * (k + (l.length + 1) + L)) *
          ((((2 * d + 1) * A + 1) * (k + l.length + L)) ^ l.length * supportCoeff_22 τ P₀) :=
          mul_le_mul hf ih hn0Impl (by positivity)
      _ ≤ (((2 * d + 1) * A + 1) * (k + (l.length + 1) + L)) *
          ((((2 * d + 1) * A + 1) * (k + (l.length + 1) + L)) ^ l.length * supportCoeff_22 τ P₀) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpowImpl hr0) (by positivity)
      _ = _ := by ring

theorem aevalIdentity_506 (x : σ → R) (μ : σ →₀ ℕ) (c : ℂ) (r : R) :
    aeval x (monomial μ c) * r = c • (aeval x (monomial μ (1 : ℂ)) * r) := by
  rw [aeval_monomial, aeval_monomial, map_one, one_mul, Algebra.smul_def, mul_assoc]

theorem subgroupAeval (x : σ → R) (φ : Fin m → R) (κ : Fin m → ℕ) (S : Subring ℂ) (K : Set ℂ) (hSK : ∀ c ∈ S, c ∈ K)
    (N : ℕ) (P : Fin m → MvPolynomial σ ℂ) (hP : ∀ b, SupportDegreeCondition (P b) (κ b) N) (hS : ∀ b, CoeffCondition_19 S (P b)) :
    subgroupInProof_3 x φ κ K N (aevalInProof_23 x φ P) := by
  unfold subgroupInProof_3 aevalInProof_23
  refine AddSubmonoid.sum_mem _ fun b _ => ?_
  rw [(P b).as_sum, map_sum, Finset.sum_mul]
  refine AddSubmonoid.sum_mem _ fun μ hμ => AddSubmonoid.subset_closure
    ⟨(P b).coeff μ, hSK _ (hS b μ), aeval x (monomial μ (1 : ℂ)) * φ b, ⟨b, μ, hP b μ hμ, rfl⟩, aevalIdentity_506 x μ _ _⟩

theorem mvPolynomialEqAeval_24 (x : σ → R) (φ : Fin m → R) (κ : Fin m → ℕ) (S : Subring ℂ) (N : ℕ) (r : R)
    (h : subgroupInProof_3 x φ κ (S : Set ℂ) N r) :
    ∃ P : Fin m → MvPolynomial σ ℂ, r = aevalInProof_23 x φ P ∧ (∀ b, SupportDegreeCondition (P b) (κ b) N) ∧ ∀ b, CoeffCondition_19 S (P b) := by
  unfold subgroupInProof_3 at h
  induction h using AddSubmonoid.closure_induction with
  | mem u hu =>
    obtain ⟨c, hc, g, ⟨a, μ, hμ, rfl⟩, rfl⟩ := hu
    refine ⟨Pi.single a (monomial μ c), ?_, ?_, ?_⟩
    · unfold aevalInProof_23
      rw [Finset.sum_eq_single a (fun b _ hb => by rw [Pi.single_eq_of_ne hb, map_zero, zero_mul])
        (fun h => absurd (Finset.mem_univ a) h), Pi.single_eq_same]
      exact (aevalIdentity_506 x μ c (φ a)).symm
    · intro b
      by_cases hb : b = a
      · subst hb
        intro ν hν
        rw [Pi.single_eq_same] at hν
        rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hν)]
        exact hμ
      · rw [Pi.single_eq_of_ne hb]; exact mvPolynomialInProof_632 _ _
    · intro b ν
      by_cases hb : b = a
      · subst hb
        rw [Pi.single_eq_same, coeff_monomial]
        split_ifs
        · exact hc
        · exact zero_mem S
      · rw [Pi.single_eq_of_ne hb, MvPolynomial.coeff_zero]; exact zero_mem S
  | zero =>
    exact ⟨0, by simp [aevalInProof_23], fun b => mvPolynomialInProof_632 _ _, fun b μ => by simp [zero_mem]⟩
  | add u v _ _ hu hvImpl =>
    obtain ⟨P, rfl, hP1, hP2⟩ := hu
    obtain ⟨P', rfl, hAevalDistinct_15, hGoodIdentity⟩ := hvImpl
    refine ⟨P + P', ?_, fun b => memUnionMvPolynomial_2 (hP1 b) (hAevalDistinct_15 b), fun b => coeffCondition_92 (hP2 b) (hGoodIdentity b)⟩
    simp only [aevalInProof_23, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]

theorem aevalLeExp_2 (x : σ → R) (φ : Fin m → R) (κ : Fin m → ℕ) (τ : ℂ ≃+* ℂ) (χ : R →+* ℂ)
    (hχ : ∀ c, χ (algebraMap ℂ R c) = τ c) (C₀ : ℝ) (hφ : ∀ b, ‖χ (φ b)‖ ≤ Real.exp C₀ * ‖χ ∘ x‖ ^ κ b)
    (N : ℕ) (P : Fin m → MvPolynomial σ ℂ) (hP : ∀ b, SupportDegreeCondition (P b) (κ b) N) :
    ‖χ (aevalInProof_23 x φ P)‖ ≤ Real.exp C₀ * supportCoeff_22 τ P * ‖χ ∘ x‖ ^ N := by
  unfold aevalInProof_23 supportCoeff_22
  rw [map_sum, Finset.mul_sum, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  rw [map_mul, norm_mul]
  calc ‖χ (aeval x (P b))‖ * ‖χ (φ b)‖ ≤ ‖χ (aeval x (P b))‖ * (Real.exp C₀ * ‖χ ∘ x‖ ^ κ b) :=
        mul_le_mul_of_nonneg_left (hφ b) (norm_nonneg _)
    _ = Real.exp C₀ * (‖χ (aeval x (P b))‖ * ‖χ ∘ x‖ ^ κ b) := by ring
    _ ≤ Real.exp C₀ * (supportCoeff_25 τ (P b) * ‖χ ∘ x‖ ^ N) :=
        mul_le_mul_of_nonneg_left (aevalLeSupportCoeff_5 x τ χ hχ (P b) (κ b) N (hP b)) (Real.exp_pos _).le
    _ = _ := by ring

end

theorem aevalMvPolynomial_2 : UltrafilterDerivationCondition_2 := by
  intro e
  refine ⟨2 * e + 5, ?_⟩
  intro R _ _ V x δ 𝔇 d hR m φ κ Y C₀ hφ cardFinset hY
  obtain ⟨-, -, -, hderImpl, hh, -, -⟩ := hR
  have hxi : ∀ i, δ i (x i) = aeval x 𝔇 := fun i => (hderImpl i).2.1
  have hxl : ∀ i l, l ≠ i → δ i (x l) = 0 := fun i l h => (hderImpl i).2.2 l h
  have hG : ∀ i a, ∃ P : Fin m → MvPolynomial (Fin (e + 1)) ℂ, δ i (φ a) = aevalInProof_23 x φ P ∧
      (∀ b, SupportDegreeCondition (P b) (κ b) (κ a + d)) ∧ ∀ b, CoeffCondition_19 subringInProof_41 (P b) :=
    fun i a => mvPolynomialEqAeval_24 x φ κ subringInProof_41 (κ a + d) _ ((hφ a).2 i)
  choose Q hQ multinomialInProof_2 hQs using hG
  have hQi : ∀ i a b μ, IsIntegral ℚ ((Q i a b).coeff μ) := fun i a b μ => hQs i a b μ
  choose M hM0Impl hM using fun i a b => supportCoeffNonneg_3 (Q i a b) (hQi i a b)
  let L : ℝ := ∑ i, ∑ a, ∑ b, M i a b
  have hL0Impl : 0 ≤ L := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => hM0Impl i a b
  have hL : ∀ τ i a, ∑ b, supportCoeff_25 τ (Q i a b) ≤ L := fun τ i a =>
    (Finset.sum_le_sum fun b _ => hM i a b τ).trans
      ((Finset.single_le_sum (f := fun a' => ∑ b, M i a' b)
        (fun a' _ => Finset.sum_nonneg fun b _ => hM0Impl i a' b) (Finset.mem_univ a)).trans
        (Finset.single_le_sum (f := fun i' => ∑ a', ∑ b, M i' a' b)
          (fun i' _ => Finset.sum_nonneg fun a' _ => Finset.sum_nonneg fun b _ => hM0Impl i' a' b) (Finset.mem_univ i)))
  have hAddIdentity_170 : SupportDegreeCondition 𝔇 0 (d + 1) := mvPolynomialMemSupportIff_2 𝔇 (d + 1) hh
  have hMulEqMulNonneg_8 : (0 : ℝ) ≤ (𝔇.support.card : ℝ) := Nat.cast_nonneg _
  have hA : ∀ τ : ℂ ≃+* ℂ, supportCoeff_25 τ 𝔇 ≤ (𝔇.support.card : ℝ) * Real.exp Y := fun τ => by
    unfold supportCoeff_25
    calc ∑ μ ∈ 𝔇.support, ‖τ (𝔇.coeff μ)‖ ≤ ∑ μ ∈ 𝔇.support, Real.exp Y :=
          Finset.sum_le_sum fun μ _ => (cardFinset μ).2 τ
      _ = (𝔇.support.card : ℝ) * Real.exp Y := by rw [Finset.sum_const, nsmul_eq_mul]
  have hasCompactSupportInProof_5 : (𝔇.support.card : ℝ) ≤ (d + 2 : ℝ) ^ (e + 1) := by
    have h1 := supportLeCard_4 𝔇 (d + 1) hAddIdentity_170
    rw [Fintype.card_fin] at h1
    have h2 : (𝔇.support.card : ℝ) ≤ ((d + 1 + 1) ^ (e + 1) : ℕ) := by exact_mod_cast h1
    refine h2.trans (le_of_eq ?_); push_cast; ring
  let Sf : Finset ℂ := 𝔇.support.image (fun μ => 𝔇.coeff μ) ∪ Finset.univ.biUnion
    (fun t : Fin (e + 1) × Fin m × Fin m => (Q t.1 t.2.1 t.2.2).support.image (fun μ => (Q t.1 t.2.1 t.2.2).coeff μ))
  have hSfLeMul : ∀ z ∈ Sf, IsIntegral ℚ z := by
    intro z hz
    rcases Finset.mem_union.mp hz with h | h
    · obtain ⟨μ, _, rfl⟩ := Finset.mem_image.mp h
      exact (cardFinset μ).1.tower_top
    · obtain ⟨t, _, h⟩ := Finset.mem_biUnion.mp h
      obtain ⟨μ, _, rfl⟩ := Finset.mem_image.mp h
      exact hQi _ _ _ μ
  let K : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ (Sf : Set ℂ)
  have hfin : FiniteDimensional ℚ K := by
    have : Finite (Sf : Set ℂ) := Sf.finite_toSet.to_subtype
    exact IntermediateField.finiteDimensional_adjoin fun z hz => hSfLeMul z hz
  let artinLSeries : Subring ℂ := K.toSubalgebra.toSubring
  have hCoeffConditionIdentity_5 : CoeffCondition_19 artinLSeries 𝔇 := fun μ => by
    by_cases hμ : μ ∈ 𝔇.support
    · exact IntermediateField.subset_adjoin ℚ (Sf : Set ℂ) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hμ))
    · rw [MvPolynomial.notMem_support_iff.mp hμ]; exact zero_mem artinLSeries
  have hKQ : ∀ i a b, CoeffCondition_19 artinLSeries (Q i a b) := fun i a b μ => by
    by_cases hμ : μ ∈ (Q i a b).support
    · exact IntermediateField.subset_adjoin ℚ (Sf : Set ℂ) (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨(i, a, b), Finset.mem_univ _, Finset.mem_image_of_mem (fun μ => (Q i a b).coeff μ) hμ⟩))
    · rw [MvPolynomial.notMem_support_iff.mp hμ]; exact zero_mem artinLSeries
  refine ⟨C₀ + L, K, hfin, ?_⟩
  intro k g hg l
  obtain ⟨a, μ, hμ, rfl⟩ := hg
  let P₀ : Fin m → MvPolynomial (Fin (e + 1)) ℂ := Pi.single a (monomial μ 1)
  have hMvPolynomialIdentity_10 : aevalInProof_23 x φ P₀ = aeval x (monomial μ (1 : ℂ)) * φ a := by
    unfold aevalInProof_23
    rw [Finset.sum_eq_single a (fun b _ hb => by simp [P₀, Pi.single_eq_of_ne hb])
      (fun h => absurd (Finset.mem_univ a) h)]
    simp [P₀]
  have h0 : ∀ b, SupportDegreeCondition (P₀ b) (κ b) k := by
    intro b
    by_cases hb : b = a
    · subst hb
      intro ν hν
      simp only [P₀, Pi.single_eq_same] at hν
      rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hν)]
      exact hμ
    · simp only [P₀, Pi.single_eq_of_ne hb]; exact mvPolynomialInProof_632 _ _
  have h0S : ∀ b, CoeffCondition_19 artinLSeries (P₀ b) := by
    intro b ν
    by_cases hb : b = a
    · subst hb
      simp only [P₀, Pi.single_eq_same, coeff_monomial]
      split_ifs
      · exact one_mem artinLSeries
      · exact zero_mem artinLSeries
    · simp only [P₀, Pi.single_eq_of_ne hb, MvPolynomial.coeff_zero]; exact zero_mem artinLSeries
  have complexInProof_7 := aevalEqRangeFilter x δ 𝔇 φ Q hxi hxl hQ P₀ l
  rw [hMvPolynomialIdentity_10] at complexInProof_7
  have measurableInProof_44 := mvPolynomialInProof_639 𝔇 Q κ d hAddIdentity_170 multinomialInProof_2 k P₀ h0 l
  refine ⟨?_, ?_⟩
  · rw [← complexInProof_7]
    exact subgroupAeval x φ κ artinLSeries K (fun c hc => hc) _ _ measurableInProof_44 (coeffConditionMvPolynomial_5 artinLSeries 𝔇 Q hCoeffConditionIdentity_5 hKQ P₀ h0S l)
  · intro τ χ hχ
    have hr0 : supportCoeff_22 τ P₀ ≤ 1 := by
      unfold supportCoeff_22
      rw [Finset.sum_eq_single a (fun b _ hb => by simp [P₀, Pi.single_eq_of_ne hb, supportCoeffEqZero_2])
        (fun h => absurd (Finset.mem_univ a) h)]
      simp only [P₀, Pi.single_eq_same]
      exact (supportCoeffLeNorm τ μ 1).trans (by simp)
    have hitImpl := supportCoeffBound_33 τ 𝔇 Q κ d ((𝔇.support.card : ℝ) * Real.exp Y) L hAddIdentity_170 multinomialInProof_2 (hA τ) (hL τ) hL0Impl k P₀ h0 l
    have hb := aevalLeExp_2 x φ κ τ χ hχ C₀ (fun b => (hφ b).1 τ χ hχ) _ _ measurableInProof_44
    have filterInProof_54 : (0 : ℝ) ≤ (2 * d + 1) * ((𝔇.support.card : ℝ) * Real.exp Y) + 1 :=
      add_nonneg (mul_nonneg (by positivity) (mul_nonneg hMulEqMulNonneg_8 (Real.exp_pos _).le)) zero_le_one
    have hF : 0 < maxFactorial l := Finset.prod_pos fun i _ => Nat.factorial_pos _
    have hfactImpl : (l.length.factorial : ℝ) ≤ (e + 1 : ℝ) ^ l.length * (maxFactorial l : ℕ) := by
      have := factorialLeCard l
      rw [Fintype.card_fin] at this
      exact_mod_cast this
    have hT : (1 : ℝ) ≤ Y ^ (2 * e + 5) :=
      one_le_pow₀ (by have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith)
    have hq := castLeExp e d Y _ hY hMulEqMulNonneg_8 hasCompactSupportInProof_5
    have hreImpl := powLeExp_25 l.length k (maxFactorial l) e _ L (Y ^ (2 * e + 5)) hF hfactImpl filterInProof_54 hL0Impl hT hq
    have hc : ‖τ (((1 : ℕ) : ℂ) ^ (2 * l.length) / (maxFactorial l : ℂ))‖ = 1 / (maxFactorial l : ℝ) := by
      rw [map_div₀, map_pow, map_natCast, map_natCast]; simp
    unfold optionEquivLeftEqAeval_3
    rw [Algebra.smul_def, map_mul, hχ, ← complexInProof_7, norm_mul, hc]
    have hB0 : 0 ≤ ‖χ ∘ x‖ ^ (k + l.length * d) := by positivity
    calc 1 / (maxFactorial l : ℝ) * ‖χ (aevalInProof_23 x φ (mvPolynomialInProof_532 𝔇 Q P₀ l))‖
        ≤ 1 / (maxFactorial l : ℝ) * (Real.exp C₀ * ((((2 * d + 1) * ((𝔇.support.card : ℝ) * Real.exp Y) + 1) *
            (k + l.length + L)) ^ l.length * 1) * ‖χ ∘ x‖ ^ (k + l.length * d)) := by
          refine mul_le_mul_of_nonneg_left (hb.trans ?_) (by positivity)
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hitImpl.trans ?_) (Real.exp_pos _).le) hB0
          exact mul_le_mul_of_nonneg_left hr0 (by positivity)
      _ = Real.exp C₀ * ((((2 * d + 1) * ((𝔇.support.card : ℝ) * Real.exp Y) + 1) *
            (k + l.length + L)) ^ l.length / maxFactorial l) * ‖χ ∘ x‖ ^ (k + l.length * d) := by ring
      _ ≤ Real.exp C₀ * Real.exp (L + (k + l.length) * Y ^ (2 * e + 5)) * ‖χ ∘ x‖ ^ (k + l.length * d) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hreImpl (Real.exp_pos _).le) hB0
      _ = Real.exp (C₀ + L + (k + l.length) * Y ^ (2 * e + 5)) * ‖χ ∘ x‖ ^ (k + l.length * d) := by
          rw [← Real.exp_add]; congr 2; ring

end PureShimura.AuxiliaryModularForms
