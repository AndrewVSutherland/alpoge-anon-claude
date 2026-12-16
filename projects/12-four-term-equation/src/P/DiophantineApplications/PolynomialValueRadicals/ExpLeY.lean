import P.DiophantineApplications.PolynomialValueRadicals.Count

noncomputable section

namespace Arithmetic.LevelSeven.Field

open Classical MvPolynomial Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs Arithmetic.LevelSeven.ExplicitInequalitiesImpl IntermediateField NumberField Height Module
open IsDedekindDomain TwoAdicEighthPowers

namespace hcountCountable

def polynomialInProof_6 (Ψ : MvPolynomial (Fin 2) ℤ) : Polynomial (Polynomial ℤ) :=
  MvPolynomial.aeval ![Polynomial.C Polynomial.X, Polynomial.X] Ψ

def polynomialInProof_113 (Ψ : MvPolynomial (Fin 2) ℤ) : Polynomial ℤ :=
  (polynomialInProof_6 Ψ).resultant (Polynomial.derivative (polynomialInProof_6 Ψ))

def polynomialInProof_101 (Ψ : MvPolynomial (Fin 2) ℤ) (c : Fin 4 → Fin 3 → ℤ) (i : Fin 4) : Polynomial ℤ :=
  if c i 2 = 0 then Polynomial.C (c i 0) + Polynomial.C (c i 1) * Polynomial.X
  else ∑ m ∈ Ψ.support, Polynomial.C (Ψ.coeff m) * Polynomial.X ^ (m 0) *
    (-(Polynomial.C (c i 0) + Polynomial.C (c i 1) * Polynomial.X)) ^ (m 1) *
    Polynomial.C (c i 2) ^ (Ψ.totalDegree - m 1)

def polynomialInProof_46 (Ψ : MvPolynomial (Fin 2) ℤ) (c : Fin 4 → Fin 3 → ℤ) : Polynomial ℤ :=
  polynomialInProof_113 Ψ * ∏ i, polynomialInProof_101 Ψ c i

def expLeY (p : Polynomial ℤ) : ℤ := ∑ i ∈ p.support, |p.coeff i|

theorem valueNonneg_35 (p : Polynomial ℤ) : 0 ≤ expLeY p :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem coeffIdentity_269 (p : Polynomial ℤ) (s : Finset ℕ) (h : p.support ⊆ s) :
    expLeY p = ∑ i ∈ s, |p.coeff i| :=
  Finset.sum_subset h fun i _ hi => by rw [Polynomial.notMem_support_iff.mp hi, abs_zero]

theorem addBound_514 (p q : Polynomial ℤ) : expLeY (p + q) ≤ expLeY p + expLeY q := by
  rw [coeffIdentity_269 (p + q) _ Polynomial.support_add,
    coeffIdentity_269 p (p.support ∪ q.support) Finset.subset_union_left,
    coeffIdentity_269 q (p.support ∪ q.support) Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by rw [Polynomial.coeff_add]; exact abs_add_le _ _

theorem polynomialIdentity_154 (n : ℕ) (a : ℤ) : expLeY (Polynomial.monomial n a) = |a| := by
  by_cases ha : a = 0
  · subst ha; simp [expLeY]
  · simp [expLeY, Polynomial.support_monomial n ha]

theorem sumBound_133 {ι : Type*} (s : Finset ι) (g : ι → Polynomial ℤ) :
    expLeY (∑ i ∈ s, g i) ≤ ∑ i ∈ s, expLeY (g i) :=
  Finset.le_sum_of_subadditive expLeY (by simp [expLeY]) addBound_514 s g

theorem addIdentity_1262 (p q : Polynomial ℤ) :
    expLeY (p + q) ≤ expLeY p + expLeY q ∧ expLeY (p * q) ≤ expLeY p * expLeY q ∧ expLeY (-p) = expLeY p := by
  refine ⟨addBound_514 p q, ?_, ?_⟩
  · rw [Polynomial.mul_eq_sum_sum]
    refine (sumBound_133 _ _).trans ?_
    simp_rw [Polynomial.sum_def]
    refine (Finset.sum_le_sum fun i _ => sumBound_133 _ _).trans ?_
    simp_rw [polynomialIdentity_154, abs_mul]
    rw [expLeY, expLeY, Finset.sum_mul_sum]
  · simp [expLeY, Polynomial.support_neg, Polynomial.coeff_neg, abs_neg]

theorem sumBound_140 {ι : Type} (s : Finset ι) (f : ι → Polynomial ℤ) :
    expLeY (∑ i ∈ s, f i) ≤ ∑ i ∈ s, expLeY (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [expLeY]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have := (addIdentity_1262 (f a) (∑ i ∈ s, f i)).1
    linarith

theorem prodLeCard_13 {ι : Type} (s : Finset ι) (f : ι → Polynomial ℤ) (B : ℤ)
    (h : ∀ i ∈ s, expLeY (f i) ≤ B) : expLeY (∏ i ∈ s, f i) ≤ B ^ s.card := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.card_empty, pow_zero]
    rw [expLeY, ← Polynomial.C_1, Polynomial.support_C one_ne_zero]
    simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ]
    have h1 := (addIdentity_1262 (f a) (∏ i ∈ s, f i)).2.1
    have ha' := h a (Finset.mem_insert_self a s)
    have ih' := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have h0 := valueNonneg_35 (f a)
    have h2 := valueNonneg_35 (∏ i ∈ s, f i)
    have hB : 0 ≤ B := h0.trans ha'
    calc expLeY (f a * ∏ i ∈ s, f i) ≤ expLeY (f a) * expLeY (∏ i ∈ s, f i) := h1
      _ ≤ B * B ^ s.card := mul_le_mul ha' ih' h2 hB
      _ = B ^ s.card * B := mul_comm _ _

theorem unitsEqOneOrUnitsEq (u : ℤˣ) (p : Polynomial ℤ) : expLeY (u • p) = expLeY p := by
  rcases Int.units_eq_one_or u with hu | hu <;> subst hu
  · simp
  · rw [Units.neg_smul, one_smul]
    exact (addIdentity_1262 p p).2.2

theorem detLeFactorial_8 (k B e : ℕ) (M : Matrix (Fin k) (Fin k) (Polynomial ℤ))
    (h : ∀ i j, expLeY (M i j) ≤ B ∧ (M i j).natDegree ≤ e) :
    expLeY M.det ≤ ((k.factorial * B ^ k : ℕ) : ℤ) ∧ M.det.natDegree ≤ k * e := by
  constructor
  · rw [Matrix.det_apply]
    refine (sumBound_140 _ _).trans ?_
    have htermImpl : ∀ σ : Equiv.Perm (Fin k),
        expLeY (Equiv.Perm.sign σ • ∏ i, M (σ i) i) ≤ (B : ℤ) ^ k := by
      intro σ
      rw [unitsEqOneOrUnitsEq]
      have := prodLeCard_13 Finset.univ (fun i => M (σ i) i) (B : ℤ)
        (fun i _ => (h (σ i) i).1)
      simpa using this
    refine (Finset.sum_le_sum fun σ _ => htermImpl σ).trans ?_
    simp [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  · rw [Matrix.det_apply]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
    refine (Polynomial.natDegree_smul_le _ _).trans ?_
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    refine (Finset.sum_le_sum fun i _ => (h (σ i) i).2).trans ?_
    simp

theorem coeffNatDegree_4 (f H : Polynomial ℤ) (hd : f ∣ H) (hH : H ≠ 0) (i : ℕ) :
    |f.coeff i| ≤ 2 ^ f.natDegree * expLeY H := by
  obtain ⟨q, rfl⟩ := hd
  have hq : q ≠ 0 := right_ne_zero_of_mul hH
  have hinj : Function.Injective (Int.castRingHom ℂ) := RingHom.injective_int _
  have h1 := Polynomial.norm_coeff_le_choose_mul_mahlerMeasure_of_one_le_mahlerMeasure i
    (f.map (Int.castRingHom ℂ)) (q.map (Int.castRingHom ℂ))
    (Polynomial.one_le_mahlerMeasure_of_ne_zero hq)
  rw [← Polynomial.map_mul, Polynomial.natDegree_map_eq_of_injective hinj,
    Polynomial.coeff_map] at h1
  have h2 := Polynomial.mahlerMeasure_le_sum_norm_coeff ((f * q).map (Int.castRingHom ℂ))
  have h3 : ((f * q).map (Int.castRingHom ℂ)).sum (fun _ a => ‖a‖) =
      ((expLeY (f * q) : ℤ) : ℝ) := by
    rw [Polynomial.sum_def, Polynomial.support_map_of_injective _ hinj, expLeY]
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Polynomial.coeff_map, eq_intCast, Complex.norm_intCast]
  have hch : ((f.natDegree.choose i : ℕ) : ℝ) ≤ 2 ^ f.natDegree := by
    exact_mod_cast Nat.choose_le_two_pow _ _
  have hM0Impl := Polynomial.mahlerMeasure_nonneg ((f * q).map (Int.castRingHom ℂ))
  have hc : ‖(Int.castRingHom ℂ) (f.coeff i)‖ = ((|f.coeff i| : ℤ) : ℝ) := by
    rw [eq_intCast, Complex.norm_intCast, Int.cast_abs]
  have key : ((|f.coeff i| : ℤ) : ℝ) ≤ ((2 ^ f.natDegree * expLeY (f * q) : ℤ) : ℝ) := by
    calc ((|f.coeff i| : ℤ) : ℝ) = ‖(Int.castRingHom ℂ) (f.coeff i)‖ := hc.symm
      _ ≤ _ := h1
      _ ≤ 2 ^ f.natDegree * ((f * q).map (Int.castRingHom ℂ)).mahlerMeasure :=
        mul_le_mul_of_nonneg_right hch hM0Impl
      _ ≤ 2 ^ f.natDegree * ((expLeY (f * q) : ℤ) : ℝ) :=
        mul_le_mul_of_nonneg_left (h2.trans h3.le) (by positivity)
      _ = ((2 ^ f.natDegree * expLeY (f * q) : ℤ) : ℝ) := by push_cast; ring
  exact_mod_cast key

theorem polynomialEqZero_37 (H : Polynomial ℤ) (hH : H ≠ 0) : ∃ f : Polynomial ℤ,
    (f.map (Int.castRingHom ℚ)).Separable ∧ f ∣ H ∧
      ∀ x : ℂ, Polynomial.aeval x H = 0 → Polynomial.aeval x f = 0 := by
  have e : algebraMap ℤ ℚ = Int.castRingHom ℚ := RingHom.ext_int _ _
  have mvPolynomialEval_43 : H.map (Int.castRingHom ℚ) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (RingHom.injective_int (Int.castRingHom ℚ))).mpr hH
  have hrs : (UniqueFactorizationMonoid.radical (H.map (Int.castRingHom ℚ))).Separable :=
    PerfectField.separable_iff_squarefree.mpr UniqueFactorizationMonoid.squarefree_radical
  have hUniqueFactorizationMonoid : UniqueFactorizationMonoid.radical (H.map (Int.castRingHom ℚ)) ∣
      H.map (Int.castRingHom ℚ) := UniqueFactorizationMonoid.radical_dvd_self
  obtain ⟨b, hb, hg⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ)
    (UniqueFactorizationMonoid.radical (H.map (Int.castRingHom ℚ)))
  have hb0Impl : (b : ℚ) ≠ 0 := by exact_mod_cast nonZeroDivisors.ne_zero hb
  have hMaxEqAdd : (IsLocalization.integerNormalization (nonZeroDivisors ℤ)
      (UniqueFactorizationMonoid.radical (H.map (Int.castRingHom ℚ)))).map (Int.castRingHom ℚ) =
      Polynomial.C (b : ℚ) * UniqueFactorizationMonoid.radical (H.map (Int.castRingHom ℚ)) := by
    rw [e] at hg
    rw [hg, Algebra.smul_def, Polynomial.algebraMap_apply, e]
    rfl
  have hr0 : UniqueFactorizationMonoid.radical (H.map (Int.castRingHom ℚ)) ≠ 0 := by
    intro h0
    rw [h0, zero_dvd_iff] at hUniqueFactorizationMonoid
    exact mvPolynomialEval_43 hUniqueFactorizationMonoid
  have hg0 : IsLocalization.integerNormalization (nonZeroDivisors ℤ)
      (UniqueFactorizationMonoid.radical (H.map (Int.castRingHom ℚ))) ≠ 0 := by
    intro h0
    rw [h0, Polynomial.map_zero] at hMaxEqAdd
    exact mul_ne_zero (Polynomial.C_ne_zero.mpr hb0Impl) hr0 hMaxEqAdd.symm
  refine ⟨(IsLocalization.integerNormalization (nonZeroDivisors ℤ)
    (UniqueFactorizationMonoid.radical (H.map (Int.castRingHom ℚ)))).primPart, ?_, ?_, ?_⟩
  · refine Polynomial.Separable.of_dvd ?_ (Polynomial.map_dvd _ (Polynomial.primPart_dvd _))
    rw [hMaxEqAdd]
    exact Polynomial.Separable.unit_mul (Polynomial.isUnit_C.mpr (IsUnit.mk0 _ hb0Impl)) hrs
  · refine (Polynomial.IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast _ _
      (Polynomial.isPrimitive_primPart _)).mpr ?_
    have hu : Polynomial.C (b : ℚ) * H.map (Int.castRingHom ℚ) ∣ H.map (Int.castRingHom ℚ) :=
      ⟨Polynomial.C (b : ℚ)⁻¹, by
        rw [mul_right_comm, ← Polynomial.C_mul, mul_inv_cancel₀ hb0Impl, Polynomial.C_1, one_mul]⟩
    refine ((Polynomial.map_dvd _ (Polynomial.primPart_dvd _)).trans ?_).trans hu
    rw [hMaxEqAdd]
    exact mul_dvd_mul_left _ hUniqueFactorizationMonoid
  · intro x hx
    have hxq : Polynomial.aeval x (H.map (Int.castRingHom ℚ)) = 0 := by
      rw [← e, Polynomial.aeval_map_algebraMap]
      exact hx
    have hint : IsIntegral ℚ x := (show IsAlgebraic ℚ x from ⟨_, mvPolynomialEval_43, hxq⟩).isIntegral
    have hm : minpoly ℚ x ∣ UniqueFactorizationMonoid.radical (H.map (Int.castRingHom ℚ)) :=
      (UniqueFactorizationMonoid.dvd_radical_iff_of_irreducible (minpoly.irreducible hint)
        mvPolynomialEval_43).mpr (minpoly.dvd ℚ x hxq)
    have hrx : Polynomial.aeval x
        (UniqueFactorizationMonoid.radical (H.map (Int.castRingHom ℚ))) = 0 := by
      obtain ⟨q, hq⟩ := hm
      rw [hq, map_mul, minpoly.aeval, zero_mul]
    have hgx := IsLocalization.integerNormalization_aeval_eq_zero (nonZeroDivisors ℤ) _ hrx
    rw [Polynomial.eq_C_content_mul_primPart (IsLocalization.integerNormalization
      (nonZeroDivisors ℤ) (UniqueFactorizationMonoid.radical (H.map (Int.castRingHom ℚ)))),
      map_mul, Polynomial.aeval_C] at hgx
    have hc0 := (Polynomial.content_eq_zero_iff).not.mpr hg0
    rcases mul_eq_zero.mp hgx with h | h
    · exact absurd (by simpa using h) hc0
    · exact h

theorem mvPolynomialEqPolynomial_15 (K : Type) [CommRing K] (Φ : MvPolynomial (Fin 2) ℤ) (x y : K) :
    MvPolynomial.aeval ![x, y] Φ =
        (polynomialInProof_6 Φ).eval₂ (Polynomial.eval₂RingHom (Int.castRingHom K) x) y ∧
      polynomialInProof_6 (pderiv 1 Φ) = Polynomial.derivative (polynomialInProof_6 Φ) := by
  refine ⟨?_, ?_⟩
  · induction Φ using MvPolynomial.induction_on with
    | C a =>
      simp only [polynomialInProof_6, eq_intCast]
      rw [map_intCast, map_intCast]
      exact (map_intCast
        (Polynomial.eval₂RingHom (Polynomial.eval₂RingHom (Int.castRingHom K) x) y) a).symm
    | add p q hp hq => simp only [map_add, polynomialInProof_6, Polynomial.eval₂_add] at *; rw [hp, hq]
    | mul_X p i hp =>
      simp only [map_mul, polynomialInProof_6, Polynomial.eval₂_mul] at *
      rw [hp]
      fin_cases i <;> simp
  · induction Φ using MvPolynomial.induction_on with
    | C a => simp [polynomialInProof_6]
    | add p q hp hq => simp only [map_add, polynomialInProof_6] at *; rw [hp, hq]
    | mul_X p i hp =>
      rw [Derivation.leibniz]
      simp only [map_add, map_mul, smul_eq_mul, polynomialInProof_6, Polynomial.derivative_mul] at *
      rw [hp]
      fin_cases i <;> simp [pderiv_X] <;> ring

theorem polynomialEqSupport_4 (P : MvPolynomial (Fin 2) ℤ) (k : ℕ) :
    (polynomialInProof_6 P).coeff k = ∑ m ∈ P.support,
      if m 1 = k then Polynomial.monomial (m 0) (P.coeff m) else 0 := by
  conv_lhs => rw [polynomialInProof_6, P.as_sum, map_sum, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, eq_intCast]
  rw [← Polynomial.C_eq_intCast, ← Polynomial.C_pow, ← mul_assoc, ← Polynomial.C_mul,
    Polynomial.coeff_C_mul_X_pow, ← Polynomial.C_eq_intCast, Int.cast_id,
    Polynomial.C_mul_X_pow_eq_monomial]
  simp only [eq_comm]

theorem mvPolynomialEqSupport_17 (P : MvPolynomial (Fin 2) ℤ) (k : ℕ) :
    (MvPolynomial.aeval ![(1 : Polynomial ℚ), Polynomial.X] P).coeff k =
      ∑ m ∈ P.support, if m 1 = k then (P.coeff m : ℚ) else 0 := by
  conv_lhs => rw [P.as_sum, map_sum, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, one_mul, eq_intCast]
  rw [← Polynomial.C_eq_intCast, Polynomial.coeff_C_mul_X_pow]
  simp only [eq_comm]

theorem addLeTotalDegree_6 (P : MvPolynomial (Fin 2) ℤ) (m : Fin 2 →₀ ℕ) (hm : m ∈ P.support) :
    m 0 + m 1 ≤ P.totalDegree := by
  have := MvPolynomial.le_totalDegree hm
  rwa [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at this

theorem mEqFinsupp_3 (m : Fin 2 →₀ ℕ) (D : ℕ) (h1 : m 1 = D) (h : m 0 + m 1 ≤ D) :
    m = Finsupp.single 1 D := by
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, Finsupp.single_apply, Fin.one_eq_zero_iff]
    simp
    omega
  · simp [h1]

theorem totalDegreeIdentity_12 (n : ℕ) (Ψ : MvPolynomial (Fin 2) ℤ) (c : Fin 4 → Fin 3 → ℤ) {κ : Type} [Field κ]
    (s : Fin 4 → κ) (b x₀ y₀ : κ) (h : Arithmetic.LevelSeven.Field.Frame n Ψ c s b x₀ y₀) :
    1 ≤ Ψ.totalDegree ∧ Ψ.totalDegree ≤ n ∧ (polynomialInProof_6 Ψ).natDegree = Ψ.totalDegree ∧
      Ψ.coeff (Finsupp.single 1 Ψ.totalDegree) ≠ 0 ∧
      (polynomialInProof_6 Ψ).leadingCoeff = Polynomial.C (Ψ.coeff (Finsupp.single 1 Ψ.totalDegree)) := by
  have hirr := h.vanishingIdealEqIdeal
  have hinf := h.inf.1
  have hD1 : 1 ≤ Ψ.totalDegree := by
    rcases Nat.eq_zero_or_pos Ψ.totalDegree with h0 | h0
    · exfalso
      have hC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h0
      rw [hC, MvPolynomial.map_C] at hirr
      by_cases hq : (Int.castRingHom ℚ) (Ψ.coeff 0) = 0
      · rw [hq, map_zero] at hirr
        exact hirr.ne_zero rfl
      · exact hirr.not_isUnit ((Ne.isUnit hq).map MvPolynomial.C)
    · exact h0
  have htop : (top Ψ).coeff Ψ.totalDegree = (Ψ.coeff (Finsupp.single 1 Ψ.totalDegree) : ℚ) := by
    unfold top
    rw [mvPolynomialEqSupport_17, Finset.sum_eq_single (Finsupp.single 1 Ψ.totalDegree)]
    · rw [if_pos (by simp), MvPolynomial.coeff_homogeneousComponent, if_pos (by simp)]
    · intro m hm hNeInProof
      rw [if_neg]
      intro h1
      apply hNeInProof
      apply mEqFinsupp_3 m _ h1
      apply addLeTotalDegree_6
      rw [MvPolynomial.mem_support_iff] at hm ⊢
      rw [MvPolynomial.coeff_homogeneousComponent] at hm
      intro h0
      apply hm
      simp [h0]
    · intro hnot
      rw [MvPolynomial.notMem_support_iff.mp hnot]
      simp
  have hcqImpl : (Ψ.coeff (Finsupp.single 1 Ψ.totalDegree) : ℚ) ≠ 0 := by
    rw [← htop]
    have hNeInProof : top Ψ ≠ 0 := by
      intro h0
      rw [h0, Polynomial.natDegree_zero] at hinf
      omega
    have := Polynomial.leadingCoeff_ne_zero.mpr hNeInProof
    rwa [Polynomial.leadingCoeff, hinf] at this
  have hc : Ψ.coeff (Finsupp.single 1 Ψ.totalDegree) ≠ 0 := by exact_mod_cast hcqImpl
  have hyDImpl : (polynomialInProof_6 Ψ).coeff Ψ.totalDegree =
      Polynomial.C (Ψ.coeff (Finsupp.single 1 Ψ.totalDegree)) := by
    rw [polynomialEqSupport_4, Finset.sum_eq_single (Finsupp.single 1 Ψ.totalDegree)]
    · rw [if_pos (by simp)]
      simp
    · intro m hm hNeInProof
      rw [if_neg]
      intro h1
      exact hNeInProof (mEqFinsupp_3 m _ h1 (addLeTotalDegree_6 Ψ m hm))
    · intro hnot
      rw [MvPolynomial.notMem_support_iff.mp hnot]
      simp
  have hyk : ∀ k, Ψ.totalDegree < k → (polynomialInProof_6 Ψ).coeff k = 0 := by
    intro k hk
    rw [polynomialEqSupport_4]
    refine Finset.sum_eq_zero fun m hm => ?_
    rw [if_neg]
    have := addLeTotalDegree_6 Ψ m hm
    omega
  have hnatImpl : (polynomialInProof_6 Ψ).natDegree = Ψ.totalDegree := by
    apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
    · exact Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hyk
    · rw [hyDImpl]
      exact Polynomial.C_ne_zero.mpr hc
  refine ⟨hD1, h.size.1.1, hnatImpl, hc, ?_⟩
  rw [Polynomial.leadingCoeff, hnatImpl, hyDImpl]

theorem polynomialEqZero_40 (Ψ : MvPolynomial (Fin 2) ℤ) (c : Fin 4 → Fin 3 → ℤ) (i : Fin 4)
    (x y : ℂ) (hΨ : MvPolynomial.aeval ![x, y] Ψ = 0) (hl : natDegreeNeEval c 1 x y i = 0) :
    Polynomial.aeval x (polynomialInProof_101 Ψ c i) = 0 := by
  have hl' : ((c i 0 : ℤ) : ℂ) + (c i 1 : ℂ) * x +
      (c i 2 : ℂ) * y = 0 := by
    simpa [natDegreeNeEval] using hl
  unfold polynomialInProof_101
  split_ifs with h2
  · simp only [map_add, map_mul, Polynomial.aeval_X, eq_intCast, map_intCast]
    simpa [h2] using hl'
  · have hy : -((c i 0 : ℂ) + (c i 1 : ℂ) * x) =
        (c i 2 : ℂ) * y := by linear_combination -hl'
    rw [map_sum]
    have key : ∀ m ∈ Ψ.support, Polynomial.aeval x (Polynomial.C (Ψ.coeff m) *
        Polynomial.X ^ (m 0) * (-(Polynomial.C (c i 0) + Polynomial.C (c i 1) * Polynomial.X)) ^
          (m 1) * Polynomial.C (c i 2) ^ (Ψ.totalDegree - m 1)) =
        (c i 2 : ℂ) ^ Ψ.totalDegree *
          ((Ψ.coeff m : ℂ) * (x ^ (m 0) * y ^ (m 1))) := by
      intro m hm
      have hle : m 1 ≤ Ψ.totalDegree := by
        have := MvPolynomial.le_totalDegree hm
        rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at this
        omega
      simp only [map_mul, map_pow, map_neg, map_add, Polynomial.aeval_X, eq_intCast,
        map_intCast]
      rw [hy, mul_pow]
      conv_rhs => rw [← Nat.sub_add_cancel hle, pow_add]
      ring
    rw [Finset.sum_congr rfl key, ← Finset.mul_sum]
    have he : MvPolynomial.aeval ![x, y] Ψ = ∑ m ∈ Ψ.support,
        (Ψ.coeff m : ℂ) * (x ^ (m 0) * y ^ (m 1)) := by
      rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
      simp [Fin.prod_univ_two]
    rw [← he, hΨ, mul_zero]

theorem mvPolynomialIdentity_369 : ∃ e : MvPolynomial (Fin 2) ℚ ≃+* Polynomial (Polynomial ℚ),
    ∀ p, e p = (MvPolynomial.aeval ![Polynomial.C Polynomial.X, Polynomial.X] :
      MvPolynomial (Fin 2) ℚ →ₐ[ℚ] Polynomial (Polynomial ℚ)) p := by
  let f : MvPolynomial (Fin 2) ℚ →+* Polynomial (Polynomial ℚ) :=
    (MvPolynomial.aeval ![Polynomial.C Polynomial.X, Polynomial.X] :
      MvPolynomial (Fin 2) ℚ →ₐ[ℚ] Polynomial (Polynomial ℚ)).toRingHom
  let g : Polynomial (Polynomial ℚ) →+* MvPolynomial (Fin 2) ℚ :=
    Polynomial.eval₂RingHom (Polynomial.eval₂RingHom MvPolynomial.C (X 0)) (X 1)
  have hgf : g.comp f = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [f, g, Polynomial.eval₂_C]
    · intro i; fin_cases i <;> simp [f, g]
  have hfg : f.comp g = RingHom.id _ := by
    apply Polynomial.ringHom_ext'
    · apply Polynomial.ringHom_ext'
      · exact RingHom.ext_rat _ _
      · simp [f, g]
    · simp [f, g]
  exact ⟨RingEquiv.ofRingHom f g hfg hgf, fun p => rfl⟩

theorem polynomialNeZero_16 (n : ℕ) (Ψ : MvPolynomial (Fin 2) ℤ) (c : Fin 4 → Fin 3 → ℤ) {κ : Type} [Field κ]
    (s : Fin 4 → κ) (b x₀ y₀ : κ) (h : Arithmetic.LevelSeven.Field.Frame n Ψ c s b x₀ y₀) : polynomialInProof_113 Ψ ≠ 0 := by
  obtain ⟨-, -, -, hc0, hlc⟩ := totalDegreeIdentity_12 n Ψ c s b x₀ y₀ h
  obtain ⟨e, he⟩ := mvPolynomialIdentity_369
  let φ : Polynomial ℤ →+* Polynomial ℚ := Polynomial.mapRingHom (Int.castRingHom ℚ)
  have hφ : Function.Injective φ := Polynomial.map_injective _ Int.cast_injective
  have hPQ : (polynomialInProof_6 Ψ).map φ = e (MvPolynomial.map (Int.castRingHom ℚ) Ψ) := by
    rw [he]
    have key : (Polynomial.mapRingHom φ).comp
        (MvPolynomial.aeval ![Polynomial.C Polynomial.X, Polynomial.X] :
          MvPolynomial (Fin 2) ℤ →ₐ[ℤ] Polynomial (Polynomial ℤ)).toRingHom =
        (MvPolynomial.aeval ![Polynomial.C Polynomial.X, Polynomial.X] :
          MvPolynomial (Fin 2) ℚ →ₐ[ℚ] Polynomial (Polynomial ℚ)).toRingHom.comp
          (MvPolynomial.map (Int.castRingHom ℚ)) := by
      apply MvPolynomial.ringHom_ext
      · intro r; simp [φ]
      · intro i; fin_cases i <;> simp [φ]
    exact congrArg (fun F => F Ψ) key
  have hirr : Irreducible ((polynomialInProof_6 Ψ).map φ) := by
    rw [hPQ]; exact (MulEquiv.irreducible_iff e).2 h.vanishingIdealEqIdeal
  have hprim : ((polynomialInProof_6 Ψ).map φ).IsPrimitive := by
    rw [Polynomial.isPrimitive_iff_isUnit_of_C_dvd]
    intro r hr
    have h1 := (Polynomial.C_dvd_iff_dvd_coeff r _).1 hr ((polynomialInProof_6 Ψ).map φ).natDegree
    rw [Polynomial.coeff_natDegree, Polynomial.leadingCoeff_map_of_injective hφ, hlc] at h1
    refine isUnit_of_dvd_unit h1 ?_
    simp only [φ, Polynomial.coe_mapRingHom, Polynomial.map_C]
    have hq : ((Ψ.coeff (Finsupp.single 1 Ψ.totalDegree) : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.2 hc0
    exact Polynomial.isUnit_C.2 hq.isUnit
  have hIrreducibleIdentity_2 := (hprim.irreducible_iff_irreducible_map_fraction_map (K := RatFunc ℚ)).1 hirr
  let ι : Polynomial ℤ →+* RatFunc ℚ := (algebraMap (Polynomial ℚ) (RatFunc ℚ)).comp φ
  have hι : Function.Injective ι :=
    (IsFractionRing.injective (Polynomial ℚ) (RatFunc ℚ)).comp hφ
  rw [Polynomial.map_map] at hIrreducibleIdentity_2
  have hsep : ((polynomialInProof_6 Ψ).map ι).Separable := hIrreducibleIdentity_2.separable
  have hNeInProof := Polynomial.resultant_ne_zero _ _ hsep
  rw [Polynomial.derivative_map, Polynomial.natDegree_map_eq_of_injective hι,
    Polynomial.natDegree_map_eq_of_injective hι, Polynomial.resultant_map_map] at hNeInProof
  intro h0
  apply hNeInProof
  unfold polynomialInProof_113 at h0
  rw [h0, map_zero]

theorem polynomialEqPow_8 (u v : ℤ) (a b k : ℕ) (hk : a + b ≤ k) :
    (Polynomial.X ^ a * (Polynomial.C u * Polynomial.X + Polynomial.C v) ^ b).coeff k =
      if a + b = k then u ^ b else 0 := by
  rw [Polynomial.coeff_X_pow_mul', if_pos (by omega)]
  have hd : (Polynomial.C u * Polynomial.X + Polynomial.C v).natDegree ≤ 1 :=
    Polynomial.natDegree_linear_le
  split_ifs with h
  · have e : k - a = b * 1 := by omega
    rw [e, Polynomial.coeff_pow_of_natDegree_le hd, Polynomial.coeff_add,
      Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
    simp
  · apply Polynomial.coeff_eq_zero_of_natDegree_lt
    calc _ ≤ b * 1 := Polynomial.natDegree_pow_le_of_le b hd
      _ < k - a := by omega

theorem addLeTotalDegree_11 (Ψ : MvPolynomial (Fin 2) ℤ) (m : Fin 2 →₀ ℕ) (hm : m ∈ Ψ.support) :
    m 0 + m 1 ≤ Ψ.totalDegree := by
  have := MvPolynomial.le_totalDegree hm
  simpa [Finsupp.sum_fintype, Fin.sum_univ_two] using this

theorem polynomialEqSupport_6 (Ψ : MvPolynomial (Fin 2) ℤ) (c : Fin 4 → Fin 3 → ℤ) (i : Fin 4)
    (hc2Impl : c i 2 ≠ 0) :
    (polynomialInProof_101 Ψ c i).coeff Ψ.totalDegree = ∑ m ∈ Ψ.support,
      Ψ.coeff m * c i 2 ^ (Ψ.totalDegree - m 1) *
        (if m 0 + m 1 = Ψ.totalDegree then (-c i 1) ^ m 1 else 0) := by
  unfold polynomialInProof_101
  rw [if_neg hc2Impl, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun m hm => ?_
  have e : Polynomial.C (Ψ.coeff m) * Polynomial.X ^ (m 0) *
      (-(Polynomial.C (c i 0) + Polynomial.C (c i 1) * Polynomial.X)) ^ (m 1) *
      Polynomial.C (c i 2) ^ (Ψ.totalDegree - m 1) =
      Polynomial.C (Ψ.coeff m * c i 2 ^ (Ψ.totalDegree - m 1)) *
        (Polynomial.X ^ (m 0) *
          (Polynomial.C (-c i 1) * Polynomial.X + Polynomial.C (-c i 0)) ^ (m 1)) := by
    simp only [map_mul, map_pow, map_neg]; ring
  rw [e, Polynomial.coeff_C_mul, polynomialEqPow_8 _ _ _ _ _ (addLeTotalDegree_11 Ψ m hm)]

theorem polynomialEqTotalDegree (Ψ : MvPolynomial (Fin 2) ℤ) (c : Fin 4 → Fin 3 → ℤ) (i : Fin 4)
    (hc2Impl : c i 2 ≠ 0) :
    (((polynomialInProof_101 Ψ c i).coeff Ψ.totalDegree : ℤ) : ℚ) =
      (c i 2 : ℚ) ^ Ψ.totalDegree * (top Ψ).eval (-(c i 1 : ℚ) / c i 2) := by
  have hSylvester : (c i 2 : ℚ) ≠ 0 := by exact_mod_cast hc2Impl
  rw [polynomialEqSupport_6 Ψ c i hc2Impl]
  unfold top
  rw [homogeneousComponent_apply, map_sum, Polynomial.eval_finsetSum, Finset.sum_filter,
    Finset.mul_sum, Int.cast_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hle := addLeTotalDegree_11 Ψ m hm
  have hdegImpl : m.degree = m 0 + m 1 := by rw [Finsupp.degree_eq_sum, Fin.sum_univ_two]
  rw [hdegImpl, aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
  split_ifs with hMLeD
  · obtain ⟨k, hk⟩ : ∃ k, Ψ.totalDegree = k + m 1 := ⟨Ψ.totalDegree - m 1, by omega⟩
    simp
    rw [hk, Nat.add_sub_cancel, pow_add, div_pow]
    field_simp
  · simp

theorem polynomialNeZero_18 (n : ℕ) (Ψ : MvPolynomial (Fin 2) ℤ) (c : Fin 4 → Fin 3 → ℤ) {κ : Type} [Field κ]
    (s : Fin 4 → κ) (b x₀ y₀ : κ) (h : Arithmetic.LevelSeven.Field.Frame n Ψ c s b x₀ y₀) (i : Fin 4) :
    polynomialInProof_101 Ψ c i ≠ 0 := by
  obtain ⟨hD1, -, -, -, -⟩ := totalDegreeIdentity_12 n Ψ c s b x₀ y₀ h
  have hcop := h.inf.2.2 i
  have htop := h.inf.1
  by_cases hc2Impl : c i 2 = 0
  · have hc1 : c i 1 ≠ 0 := by
      intro hc1
      have h0 : natDegreeNeEval c (0 : Polynomial ℚ) 1 Polynomial.X i = 0 := by
        simp [natDegreeNeEval, hc1, hc2Impl]
      rw [h0, isCoprime_zero_right] at hcop
      have := Polynomial.natDegree_eq_zero_of_isUnit hcop
      omega
    unfold polynomialInProof_101
    rw [if_pos hc2Impl]
    intro h0
    have := congrArg (fun p => Polynomial.coeff p 1) h0
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X, Polynomial.coeff_C] at this
    simp at this
    exact hc1 this
  · have hSylvester : (c i 2 : ℚ) ≠ 0 := by exact_mod_cast hc2Impl
    have hlinImpl : (natDegreeNeEval c (0 : Polynomial ℚ) 1 Polynomial.X i).eval (-(c i 1 : ℚ) / c i 2) = 0 := by
      simp [natDegreeNeEval]
      field_simp
      ring
    have htrImpl : (top Ψ).eval (-(c i 1 : ℚ) / c i 2) ≠ 0 := by
      obtain ⟨u, v, huv⟩ := hcop
      intro h0
      have := congrArg (Polynomial.eval   (-(c i 1 : ℚ) / c i 2)) huv
      simp only [Polynomial.eval_add, Polynomial.eval_mul, h0, hlinImpl, mul_zero, add_zero,
        Polynomial.eval_one] at this
      exact zero_ne_one this
    have hcoefImpl := polynomialEqTotalDegree Ψ c i         hc2Impl
    intro h0
    rw [h0, Polynomial.coeff_zero, Int.cast_zero] at hcoefImpl
    exact (mul_ne_zero (pow_ne_zero _ hSylvester) htrImpl) hcoefImpl.symm

theorem coeffIdentity_368 (p : Polynomial ℤ) (S : Finset ℕ) (hS : p.support ⊆ S) :
    expLeY p = ∑ i ∈ S, |p.coeff i| := by
  unfold expLeY
  refine Finset.sum_subset hS fun i _ hi => ?_
  rw [Polynomial.notMem_support_iff.mp hi, abs_zero]

theorem polynomialIdentity_107 (k : ℕ) (a : ℤ) : expLeY (Polynomial.monomial k a) = |a| := by
  rw [coeffIdentity_368 _ {k} (Polynomial.support_monomial_subset k a)]
  simp

theorem polynomialEqSupport_8 (Ψ : MvPolynomial (Fin 2) ℤ) :
    polynomialInProof_6 Ψ = ∑ m ∈ Ψ.support,
      Polynomial.C (Polynomial.monomial (m 0) (Ψ.coeff m)) * Polynomial.X ^ (m 1) := by
  unfold polynomialInProof_6
  conv_lhs => rw [Ψ.as_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _),
    Fin.prod_univ_two, ← Polynomial.C_mul_X_pow_eq_monomial]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_mul, map_pow]
  rw [← mul_assoc]
  congr 2

theorem polynomialEqSupport_5 (Ψ : MvPolynomial (Fin 2) ℤ) (j : ℕ) :
    (polynomialInProof_6 Ψ).coeff j = ∑ m ∈ Ψ.support,
      if j = m 1 then Polynomial.monomial (m 0) (Ψ.coeff m) else 0 := by
  rw [polynomialEqSupport_8, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]

theorem polynomialBound_58 (n : ℕ) (Ψ : MvPolynomial (Fin 2) ℤ) (hb : Bounded n Ψ)
    (j : ℕ) : expLeY ((polynomialInProof_6 Ψ).coeff j) ≤ 2 ^ n ∧ ((polynomialInProof_6 Ψ).coeff j).natDegree ≤ n := by
  rw [polynomialEqSupport_5]
  constructor
  · refine (Finset.le_sum_of_subadditive expLeY (by simp [expLeY]) (fun p q => (addIdentity_1262 p q).1)
      _ _).trans ?_
    calc ∑ m ∈ Ψ.support,
          expLeY (if j = m 1 then Polynomial.monomial (m 0) (Ψ.coeff m) else 0)
        ≤ ∑ m ∈ Ψ.support, ((Ψ.coeff m).natAbs : ℤ) := Finset.sum_le_sum fun m _ => by
          split_ifs
          · rw [polynomialIdentity_107, Int.abs_eq_natAbs]
          · simp [expLeY]
      _ ≤ 2 ^ n := by exact_mod_cast hb.2
  · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
    split_ifs
    · refine (Polynomial.natDegree_monomial_le _).trans (le_trans ?_ hb.1)
      have := MvPolynomial.le_totalDegree hm
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at this
      omega
    · simp

theorem polynomialBound_59 (n : ℕ) (Ψ : MvPolynomial (Fin 2) ℤ) (hb : Bounded n Ψ)
    (hd : (polynomialInProof_6 Ψ).natDegree ≤ n) (j : ℕ) :
    expLeY ((Polynomial.derivative (polynomialInProof_6 Ψ)).coeff j) ≤ ((n * 2 ^ n : ℕ) : ℤ) ∧
      ((Polynomial.derivative (polynomialInProof_6 Ψ)).coeff j).natDegree ≤ n := by
  rw [Polynomial.coeff_derivative]
  obtain ⟨h1, h2⟩ := polynomialBound_58 n Ψ hb (j + 1)
  by_cases hj : j + 1 ≤ n
  · have e : ((j : Polynomial ℤ) + 1) = Polynomial.monomial 0 ((j + 1 : ℕ) : ℤ) := by
      rw [Polynomial.monomial_zero_left]; simp
    rw [e]
    constructor
    · refine ((addIdentity_1262 _ _).2.1).trans ?_
      rw [polynomialIdentity_107, abs_of_nonneg (by positivity)]
      have : ((j + 1 : ℕ) : ℤ) ≤ n := by exact_mod_cast hj
      push_cast
      nlinarith [valueNonneg_35 ((polynomialInProof_6 Ψ).coeff (j + 1))]
    · rw [Polynomial.monomial_zero_left]
      exact (Polynomial.natDegree_mul_C_le _ _).trans h2
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
    simp [expLeY]

theorem polynomialIdentity_144 (f g : Polynomial (Polynomial ℤ)) (m k : ℕ)
    (i j : Fin (m + k)) :
    Polynomial.sylvester f g m k i j = 0 ∨ (∃ t, Polynomial.sylvester f g m k i j = f.coeff t) ∨
      ∃ t, Polynomial.sylvester f g m k i j = g.coeff t := by
  unfold Polynomial.sylvester
  rw [Matrix.of_apply]
  induction j using Fin.addCases with
  | left j₁ =>
    rw [Fin.addCases_left]
    split_ifs
    · exact Or.inr (Or.inr ⟨_, rfl⟩)
    · exact Or.inl rfl
  | right j₁ =>
    rw [Fin.addCases_right]
    split_ifs
    · exact Or.inr (Or.inl ⟨_, rfl⟩)
    · exact Or.inl rfl

theorem factorialLePow_30 (n k : ℕ) (hn : 1 ≤ n) (hk : k ≤ 2 * n) :
    k.factorial * (n * 2 ^ n) ^ k ≤ 2 ^ (6 * n ^ 2 + 2 * n) := by
  have hn2 : n ≤ 2 ^ n := (Nat.lt_pow_self (by norm_num)).le
  have h1 : k.factorial ≤ (2 * n) ^ (2 * n) :=
    (Nat.factorial_le_pow k).trans
      ((Nat.pow_le_pow_left hk k).trans (Nat.pow_le_pow_right (by omega) hk))
  have h2 : (n * 2 ^ n) ^ k ≤ (n * 2 ^ n) ^ (2 * n) :=
    Nat.pow_le_pow_right (by positivity) hk
  have h3 : (2 * n) ^ (2 * n) ≤ (2 ^ (n + 1)) ^ (2 * n) :=
    Nat.pow_le_pow_left (by rw [pow_succ]; omega) _
  have h4 : (n * 2 ^ n) ^ (2 * n) ≤ (2 ^ n * 2 ^ n) ^ (2 * n) :=
    Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hn2) _
  calc k.factorial * (n * 2 ^ n) ^ k
      ≤ (2 ^ (n + 1)) ^ (2 * n) * (2 ^ n * 2 ^ n) ^ (2 * n) :=
        Nat.mul_le_mul (h1.trans h3) (h2.trans h4)
    _ = 2 ^ (6 * n ^ 2 + 2 * n) := by
        rw [← pow_add, ← pow_mul, ← pow_mul, ← pow_add]
        congr 1
        ring

theorem polynomialBound_69 (n : ℕ) (Ψ : MvPolynomial (Fin 2) ℤ) (c : Fin 4 → Fin 3 → ℤ) {κ : Type} [Field κ]
    (s : Fin 4 → κ) (b x₀ y₀ : κ) (h : Arithmetic.LevelSeven.Field.Frame n Ψ c s b x₀ y₀) :
    (polynomialInProof_113 Ψ).natDegree ≤ 2 * n ^ 2 ∧ expLeY (polynomialInProof_113 Ψ) ≤ 2 ^ (6 * n ^ 2 + 2 * n) := by
  obtain ⟨hD1, hDn, hdegImpl, -, -⟩ := totalDegreeIdentity_12 n Ψ c s b x₀ y₀ h
  have hb := h.size.1
  have hn : 1 ≤ n := hD1.trans hDn
  have hNatDegreeLeN : (polynomialInProof_6 Ψ).natDegree ≤ n := hdegImpl ▸ hDn
  have hNatDegreeLeN_2 := Polynomial.natDegree_derivative_le (polynomialInProof_6 Ψ)
  have hNormLeX : ∀ i j, expLeY (Polynomial.sylvester (polynomialInProof_6 Ψ) (Polynomial.derivative (polynomialInProof_6 Ψ))
      (polynomialInProof_6 Ψ).natDegree (Polynomial.derivative (polynomialInProof_6 Ψ)).natDegree i j) ≤ n * 2 ^ n ∧
      (Polynomial.sylvester (polynomialInProof_6 Ψ) (Polynomial.derivative (polynomialInProof_6 Ψ))
      (polynomialInProof_6 Ψ).natDegree (Polynomial.derivative (polynomialInProof_6 Ψ)).natDegree i j).natDegree ≤ n := by
    intro i j
    rcases polynomialIdentity_144 (polynomialInProof_6 Ψ) (Polynomial.derivative (polynomialInProof_6 Ψ)) _ _ i j
      with e | ⟨t, e⟩ | ⟨t, e⟩ <;> rw [e]
    · simp [expLeY]
    · obtain ⟨h1, h2⟩ := polynomialBound_58 n Ψ hb t
      refine ⟨h1.trans ?_, h2⟩
      exact_mod_cast Nat.le_mul_of_pos_left _ hn
    · exact_mod_cast polynomialBound_59 n Ψ hb hNatDegreeLeN t
  obtain ⟨hdet1, hZModEqDet⟩ := detLeFactorial_8 _ (n * 2 ^ n) n _ hNormLeX
  have hk : (polynomialInProof_6 Ψ).natDegree + (Polynomial.derivative (polynomialInProof_6 Ψ)).natDegree ≤ 2 * n := by
    omega
  unfold polynomialInProof_113 Polynomial.resultant
  constructor
  · refine hZModEqDet.trans ?_
    calc _ ≤ 2 * n * n := Nat.mul_le_mul_right _ hk
      _ = 2 * n ^ 2 := by ring
  · refine hdet1.trans ?_
    exact_mod_cast factorialLePow_30 n _ hn hk

theorem coeffIdentity_391 (p : Polynomial ℤ) (t : Finset ℕ) (ht : p.support ⊆ t) :
    expLeY p = ∑ j ∈ t, |p.coeff j| := by
  unfold expLeY
  refine Finset.sum_subset ht fun x _ hx => ?_
  rw [Polynomial.notMem_support_iff.mp hx, abs_zero]

theorem polynomialIdentity_147 (a : ℤ) : expLeY (Polynomial.C a) = |a| := by
  rw [coeffIdentity_391 _ {0} (Polynomial.support_C_subset a)]
  simp

theorem polynomialEqOne_5 (k : ℕ) : expLeY ((Polynomial.X : Polynomial ℤ) ^ k) = 1 := by
  rw [coeffIdentity_391 _ {k} (Polynomial.support_X_pow k).le]
  simp

theorem mulBoundInProof_353 (p q : Polynomial ℤ) (B C : ℤ) (hp : expLeY p ≤ B) (hq : expLeY q ≤ C) :
    expLeY (p * q) ≤ B * C :=
  (addIdentity_1262 p q).2.1.trans (mul_le_mul hp hq (valueNonneg_35 q) ((valueNonneg_35 p).trans hp))

theorem powBoundInProof_1725 (p : Polynomial ℤ) (k : ℕ) : expLeY (p ^ k) ≤ expLeY p ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero, ← Polynomial.C_1, polynomialIdentity_147, abs_one]
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact mulBoundInProof_353 _ _ _ _ ih le_rfl

theorem addLePow_145 (n D m : ℕ) (hm : m ≤ D) (hD : D ≤ n) :
    (n + 1) * m + n * (D - m) ≤ n ^ 2 + n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  have : n * (m + k) ≤ n * n := Nat.mul_le_mul_left n hD
  rw [Nat.add_sub_cancel_left]
  nlinarith

theorem polynomialBound_63 (n : ℕ) (Ψ : MvPolynomial (Fin 2) ℤ) (c : Fin 4 → Fin 3 → ℤ) {κ : Type} [Field κ]
    (s : Fin 4 → κ) (b x₀ y₀ : κ) (h : Arithmetic.LevelSeven.Field.Frame n Ψ c s b x₀ y₀) (i : Fin 4) :
    (polynomialInProof_101 Ψ c i).natDegree ≤ n ∧ expLeY (polynomialInProof_101 Ψ c i) ≤ 2 ^ (n ^ 2 + 2 * n) := by
  obtain ⟨hD1, hDn, -, -, -⟩ := totalDegreeIdentity_12 n Ψ c s b x₀ y₀ h
  have hc : ∀ j, |c i j| ≤ 2 ^ n := fun j => by
    have := h.size.2 i j
    rw [Int.abs_eq_natAbs]
    exact_mod_cast this
  have hlinImpl : expLeY (Polynomial.C (c i 0) + Polynomial.C (c i 1) * Polynomial.X) ≤ 2 ^ (n + 1) := by
    calc _ ≤ expLeY (Polynomial.C (c i 0)) + expLeY (Polynomial.C (c i 1) * Polynomial.X) :=
          (addIdentity_1262 _ _).1
      _ ≤ 2 ^ n + 2 ^ n * 1 := by
          refine add_le_add ((polynomialIdentity_147 _).le.trans (hc 0)) (mulBoundInProof_353 _ _ _ _
            ((polynomialIdentity_147 _).le.trans (hc 1)) ?_)
          rw [← pow_one (Polynomial.X : Polynomial ℤ), polynomialEqOne_5]
      _ = 2 ^ (n + 1) := by ring
  have hdl : (Polynomial.C (c i 0) + Polynomial.C (c i 1) * Polynomial.X).natDegree ≤ 1 := by
    rw [add_comm]
    exact Polynomial.natDegree_linear_le
  unfold polynomialInProof_101
  split_ifs with h2
  · refine ⟨hdl.trans hD1 |>.trans hDn, hlinImpl.trans ?_⟩
    exact pow_le_pow_right₀ (by norm_num) (by nlinarith)
  · refine ⟨Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_, ?_⟩
    · have hm' := MvPolynomial.le_totalDegree hm
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at hm'
      refine Polynomial.natDegree_mul_le.trans ?_
      rw [← Polynomial.C_pow, Polynomial.natDegree_C, add_zero]
      refine Polynomial.natDegree_mul_le.trans ?_
      refine (add_le_add (Polynomial.natDegree_mul_le.trans (add_le_add
        (Polynomial.natDegree_C _).le (Polynomial.natDegree_X_pow_le _)))
        (Polynomial.natDegree_pow_le)).trans ?_
      rw [Polynomial.natDegree_neg]
      have := Nat.mul_le_mul_left (m 1) hdl
      omega
    · have heightLeFinrank : ∑ m ∈ Ψ.support, |Ψ.coeff m| ≤ 2 ^ n := by
        have := h.size.1.2
        simp only [Int.abs_eq_natAbs]
        exact_mod_cast this
      calc _ ≤ ∑ m ∈ Ψ.support, expLeY (Polynomial.C (Ψ.coeff m) * Polynomial.X ^ (m 0) *
              (-(Polynomial.C (c i 0) + Polynomial.C (c i 1) * Polynomial.X)) ^ (m 1) *
              Polynomial.C (c i 2) ^ (Ψ.totalDegree - m 1)) :=
            Finset.le_sum_of_subadditive expLeY (by simp [expLeY]) (fun p q => (addIdentity_1262 p q).1) _ _
        _ ≤ ∑ m ∈ Ψ.support, |Ψ.coeff m| * 2 ^ (n ^ 2 + n) := Finset.sum_le_sum fun m hm => ?_
        _ = (∑ m ∈ Ψ.support, |Ψ.coeff m|) * 2 ^ (n ^ 2 + n) := (Finset.sum_mul _ _ _).symm
        _ ≤ 2 ^ n * 2 ^ (n ^ 2 + n) := mul_le_mul_of_nonneg_right heightLeFinrank (by positivity)
        _ = 2 ^ (n ^ 2 + 2 * n) := by rw [← pow_add]; ring_nf
      have hm' := MvPolynomial.le_totalDegree hm
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at hm'
      have hL : expLeY (-(Polynomial.C (c i 0) + Polynomial.C (c i 1) * Polynomial.X)) ≤
          2 ^ (n + 1) := by
        rw [(addIdentity_1262 _ 0).2.2]
        exact hlinImpl
      have ht := mulBoundInProof_353 _ _ _ _ (mulBoundInProof_353 _ _ _ _
        (mulBoundInProof_353 _ _ _ _ (polynomialIdentity_147 (Ψ.coeff m)).le (polynomialEqOne_5 (m 0)).le)
        ((powBoundInProof_1725 _ (m 1)).trans (pow_le_pow_left₀ (valueNonneg_35 _) hL (m 1))))
        ((powBoundInProof_1725 _ (Ψ.totalDegree - m 1)).trans
          (pow_le_pow_left₀ (valueNonneg_35 _) ((polynomialIdentity_147 _).le.trans (hc 2)) _))
      refine ht.trans ?_
      rw [mul_one, mul_assoc, ← pow_mul, ← pow_mul, ← pow_add]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num)
        (by have := addLePow_145 n Ψ.totalDegree (m 1) (by omega) hDn; linarith))
        (abs_nonneg _)

theorem resultantEqZero_2 {K : Type} [CommRing K] (φ : Polynomial ℤ →+* K) (y : K)
    (P Q : Polynomial (Polynomial ℤ)) (hP0 : P.natDegree ≠ 0) (hP : P.eval₂ φ y = 0)
    (hQ : Q.eval₂ φ y = 0) : φ (P.resultant Q) = 0 := by
  obtain ⟨p, q, -, -, hpq⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant
    (m := P.natDegree) (n := Q.natDegree) P Q le_rfl le_rfl (Or.inl hP0)
  have := congrArg (Polynomial.eval₂ φ y) hpq
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, hP, hQ, zero_mul, add_zero,
    Polynomial.eval₂_C] at this
  exact this.symm

theorem polynomialEqZero_23 (n : ℕ) (Ψ : MvPolynomial (Fin 2) ℤ) (c : Fin 4 → Fin 3 → ℤ)
    {κ : Type} [Field κ] (s : Fin 4 → κ) (b x₀ y₀ : κ)
    (h : Arithmetic.LevelSeven.Field.Frame n Ψ c s b x₀ y₀) (x y : ℂ)
    (hΨ : MvPolynomial.aeval ![x, y] Ψ = 0)
    (hc : MvPolynomial.aeval ![x, y] (pderiv 1 Ψ) = 0 ∨ ∃ i, natDegreeNeEval c 1 x y i = 0) :
    Polynomial.aeval x (polynomialInProof_46 Ψ c) = 0 := by
  obtain ⟨hD1, -, hdegImpl, -, -⟩ := totalDegreeIdentity_12 n Ψ c s b x₀ y₀ h
  unfold polynomialInProof_46
  rw [map_mul]
  rcases hc with hc | ⟨i, hi⟩
  · have e1 := (mvPolynomialEqPolynomial_15 _ Ψ x y).1
    have e2 := (mvPolynomialEqPolynomial_15 _ (pderiv 1 Ψ) x y).1
    rw [(mvPolynomialEqPolynomial_15 _ Ψ x y).2] at e2
    have h1 := resultantEqZero_2 (Polynomial.eval₂RingHom (Int.castRingHom (ℂ)) x) y
      (polynomialInProof_6 Ψ) (Polynomial.derivative (polynomialInProof_6 Ψ)) (by rw [hdegImpl]; omega) (by rw [← e1]; exact hΨ)
      (by rw [← e2]; exact hc)
    have h2 : Polynomial.aeval x (polynomialInProof_113 Ψ) = 0 := by
      have e : algebraMap ℤ (ℂ) = Int.castRingHom _ := RingHom.ext_int _ _
      rw [Polynomial.aeval_def, e]; exact h1
    rw [h2, zero_mul]
  · rw [map_prod, Finset.prod_eq_zero (Finset.mem_univ i) (polynomialEqZero_40 Ψ c i x y hΨ hi), mul_zero]

theorem polynomialBound_57 (n : ℕ) (Ψ : MvPolynomial (Fin 2) ℤ) (c : Fin 4 → Fin 3 → ℤ) {κ : Type} [Field κ]
    (s : Fin 4 → κ) (b x₀ y₀ : κ) (h : Arithmetic.LevelSeven.Field.Frame n Ψ c s b x₀ y₀) :
    (polynomialInProof_46 Ψ c).natDegree ≤ 2 * n ^ 2 + 4 * n ∧ expLeY (polynomialInProof_46 Ψ c) ≤ 2 ^ (10 * n ^ 2 + 10 * n) := by
  obtain ⟨hd, hl⟩ := polynomialBound_69 n Ψ c s b x₀ y₀ h
  have hk := fun i => polynomialBound_63 n Ψ c s b x₀ y₀ h i
  have m := fun p q => (addIdentity_1262 p q).2.1
  unfold polynomialInProof_46
  rw [Fin.prod_univ_four]
  constructor
  · have e0 := Polynomial.natDegree_mul_le (p := polynomialInProof_113 Ψ)
      (q := polynomialInProof_101 Ψ c 0 * polynomialInProof_101 Ψ c 1 * polynomialInProof_101 Ψ c 2 * polynomialInProof_101 Ψ c 3)
    have e1 := Polynomial.natDegree_mul_le
      (p := polynomialInProof_101 Ψ c 0 * polynomialInProof_101 Ψ c 1 * polynomialInProof_101 Ψ c 2) (q := polynomialInProof_101 Ψ c 3)
    have e2 := Polynomial.natDegree_mul_le
      (p := polynomialInProof_101 Ψ c 0 * polynomialInProof_101 Ψ c 1) (q := polynomialInProof_101 Ψ c 2)
    have e3Impl := Polynomial.natDegree_mul_le (p := polynomialInProof_101 Ψ c 0) (q := polynomialInProof_101 Ψ c 1)
    have := (hk 0).1; have := (hk 1).1; have := (hk 2).1; have := (hk 3).1
    omega
  · have mulVecMulVecMulVecSmulMem := (m _ _).trans (mul_le_mul (hk 0).2 (hk 1).2 (valueNonneg_35 _) (by positivity))
    have hMulLeMulIdentity_9 := (m _ _).trans (mul_le_mul mulVecMulVecMulVecSmulMem (hk 2).2 (valueNonneg_35 _) (by positivity))
    have hMulLeMulIdentity_16 := (m _ _).trans (mul_le_mul hMulLeMulIdentity_9 (hk 3).2 (valueNonneg_35 _) (by positivity))
    refine ((m _ _).trans (mul_le_mul hl hMulLeMulIdentity_16 (valueNonneg_35 _) (by positivity))).trans (le_of_eq ?_)
    simp only [← pow_add]
    ring_nf

end hcountCountable
theorem hcountCountable : AnalyticOnNhdSubfieldCondition := by
  intro F _ _ n Ψ c s b x₀ y₀ h
  obtain ⟨hD1, hDn, -, -, -⟩ := hcountCountable.totalDegreeIdentity_12 n Ψ c s b x₀ y₀ h
  have hH0 : hcountCountable.polynomialInProof_46 Ψ c ≠ 0 := by
    unfold hcountCountable.polynomialInProof_46
    refine mul_ne_zero (hcountCountable.polynomialNeZero_16 n Ψ c s b x₀ y₀ h) ?_
    exact Finset.prod_ne_zero_iff.mpr fun i _ => hcountCountable.polynomialNeZero_18 n Ψ c s b x₀ y₀ h i
  obtain ⟨hdegImpl, hl1Impl⟩ := hcountCountable.polynomialBound_57 n Ψ c s b x₀ y₀ h
  obtain ⟨f, hsep, hdvd, oneLeExpExp⟩ := hcountCountable.polynomialEqZero_37 _ hH0
  have hfdegImpl : f.natDegree ≤ 2 * n ^ 2 + 4 * n :=
    (Polynomial.natDegree_le_of_dvd hdvd hH0).trans hdegImpl
  have hn : 1 ≤ n := hD1.trans hDn
  refine ⟨f, ⟨hsep, ?_, ?_⟩, ?_⟩
  · nlinarith
  · intro i
    have h1 := hcountCountable.coeffNatDegree_4 f _ hdvd hH0 i
    have h2 : (2 : ℤ) ^ f.natDegree ≤ 2 ^ (2 * n ^ 2 + 4 * n) :=
      pow_le_pow_right₀ (by norm_num) hfdegImpl
    calc |f.coeff i| ≤ 2 ^ f.natDegree * hcountCountable.expLeY (hcountCountable.polynomialInProof_46 Ψ c) := h1
      _ ≤ 2 ^ (2 * n ^ 2 + 4 * n) * 2 ^ (10 * n ^ 2 + 10 * n) :=
        mul_le_mul h2 hl1Impl (hcountCountable.valueNonneg_35 _) (by positivity)
      _ = 2 ^ (12 * n ^ 2 + 14 * n) := by rw [← pow_add]; ring_nf
      _ ≤ 2 ^ ((5 * n + 5) ^ 2) := pow_le_pow_right₀ (by norm_num) (by nlinarith)
      _ = ((oneLeMulOfOneLeOfOneLe_3 n : ℕ) : ℤ) := by simp [oneLeMulOfOneLeOfOneLe_3]
  · intro x y hΨ hc
    have e : algebraMap ℤ ℂ = Int.castRingHom ℂ := RingHom.ext_int _ _
    have hMulLeLam : MvPolynomial.aeval ![x, y] Ψ = 0 := by
      rw [MvPolynomial.aeval_def, e, ← MvPolynomial.eval_map]; exact hΨ
    have hc' : MvPolynomial.aeval ![x, y] (pderiv 1 Ψ) = 0 ∨ ∃ i, natDegreeNeEval c 1 x y i = 0 := by
      rcases hc with hc | hc
      · left
        rw [MvPolynomial.aeval_def, e, ← MvPolynomial.eval_map, ← MvPolynomial.pderiv_map]
        exact hc
      · exact Or.inr hc
    exact oneLeExpExp x (hcountCountable.polynomialEqZero_23 n Ψ c s b x₀ y₀ h x y hMulLeLam hc')

end Arithmetic.LevelSeven.Field
