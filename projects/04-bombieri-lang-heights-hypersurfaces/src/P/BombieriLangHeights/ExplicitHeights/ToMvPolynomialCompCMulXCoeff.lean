import Mathlib
import P.BombieriLangHeights.ExplicitHeights.PiFinsetIcc

namespace Arithmetic.ToMvPolynomialCToMvPolynomialXTheory

open MvPolynomial Module Arithmetic.ExplicitHeights.ModelConditionCondition_2

def CardNatAbsCondition {σ : Type} (g : ℕ) (P : MvPolynomial σ ℤ) : Prop :=
  P.totalDegree ≤ g ∧ ∑ a ∈ P.support, (P.coeff a).natAbs ≤ 2 ^ g

def supportCoeff_6 {σ : Type} (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

section Sum
variable {σ : Type}

theorem supportCoeffEqCoeff_4 {P : MvPolynomial σ ℤ} {s : Finset (σ →₀ ℕ)} (h : P.support ⊆ s) :
    supportCoeff_6 P = ∑ a ∈ s, (P.coeff a).natAbs :=
  Finset.sum_subset h fun a _ ha => by rw [MvPolynomial.notMem_support_iff.1 ha, Int.natAbs_zero]

theorem supportCoeffBound_12 (P Q : MvPolynomial σ ℤ) : supportCoeff_6 (P + Q) ≤ supportCoeff_6 P + supportCoeff_6 Q := by
  classical
  rw [supportCoeffEqCoeff_4 (support_add (p := P) (q := Q)),
    supportCoeffEqCoeff_4 (P := P) (Finset.subset_union_left (s₂ := Q.support)),
    supportCoeffEqCoeff_4 (P := Q) (Finset.subset_union_right (s₁ := P.support)), ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by simpa using Int.natAbs_add_le _ _

theorem supportCoeffBound_19 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    supportCoeff_6 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, supportCoeff_6 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [supportCoeff_6]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (supportCoeffBound_12 _ _).trans (Nat.add_le_add_left ih _)

theorem supportCoeffEqNatAbs (a : σ →₀ ℕ) (c : ℤ) : supportCoeff_6 (monomial a c : MvPolynomial σ ℤ) = c.natAbs := by
  classical
  rw [supportCoeffEqCoeff_4 support_monomial_subset]
  simp

theorem supportCoeffBound_16 (P Q : MvPolynomial σ ℤ) : supportCoeff_6 (P * Q) ≤ supportCoeff_6 P * supportCoeff_6 Q := by
  have h : P * Q = ∑ a ∈ P.support, ∑ b ∈ Q.support, monomial (a + b) (P.coeff a * Q.coeff b) := by
    conv_lhs => rw [P.as_sum, Q.as_sum]
    rw [Finset.sum_mul_sum]
    simp only [monomial_mul_monomial]
  rw [h, supportCoeff_6, supportCoeff_6, supportCoeff_6, Finset.sum_mul_sum]
  refine (supportCoeffBound_19 _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  refine (supportCoeffBound_19 _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  rw [supportCoeffEqNatAbs, Int.natAbs_mul]

theorem supportCoeffEqOne_4 (i : σ) (m : ℕ) : supportCoeff_6 (X i ^ m : MvPolynomial σ ℤ) = 1 := by
  rw [X_pow_eq_monomial, supportCoeffEqNatAbs, Int.natAbs_one]

theorem supportCoeffEqNatAbs_5 (c : ℤ) : supportCoeff_6 (C c : MvPolynomial σ ℤ) = c.natAbs := supportCoeffEqNatAbs 0 c

theorem supportCoeffBound_38 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    supportCoeff_6 (∏ i ∈ s, f i) ≤ ∏ i ∈ s, supportCoeff_6 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (supportCoeffEqNatAbs_5 (σ := σ) 1).le
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (supportCoeffBound_16 _ _).trans (Nat.mul_le_mul_left _ ih)

theorem CardNatAbsCondition.mono {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : CardNatAbsCondition g P) (hg : g ≤ g') : CardNatAbsCondition g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

theorem CardNatAbsCondition.mul {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (h : CardNatAbsCondition g P) (h' : CardNatAbsCondition g' Q) : CardNatAbsCondition (g + g') (P * Q) :=
  ⟨(totalDegree_mul _ _).trans (Nat.add_le_add h.1 h'.1),
    (supportCoeffBound_16 P Q).trans (by rw [pow_add]; exact Nat.mul_le_mul h.2 h'.2)⟩

theorem sizeBound_9 {ι : Type} {g : ℕ} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) (h : ∀ i ∈ s, CardNatAbsCondition g (f i)) :
    CardNatAbsCondition (g * s.card) (∏ i ∈ s, f i) := by
  refine ⟨(totalDegree_finsetProd _ _).trans ?_, (supportCoeffBound_38 s f).trans ?_⟩
  · rw [mul_comm]
    exact Finset.sum_le_card_nsmul _ _ _ fun i hi => (h i hi).1
  · rw [pow_mul]
    exact Finset.prod_le_pow_card _ _ _ fun i hi => (h i hi).2

end Sum

theorem cardLePow_66 (n E : ℕ) : ∃ S : Finset (MvPolynomial (Fin n) ℤ),
    (∀ P, P ∈ S ↔ CardNatAbsCondition E P) ∧ S.card ≤ 2 ^ ((E + 2) * (E + 1) ^ n) := by
  classical
  set T := Fintype.piFinset fun _ : Fin n → Fin (E + 1) => Finset.Icc (-(2 ^ E : ℤ)) (2 ^ E) with hT
  let e : (Fin n → Fin (E + 1)) → Fin n →₀ ℕ := fun m => Finsupp.equivFunOnFinite.symm fun i => (m i : ℕ)
  set ψ : MvPolynomial (Fin n) ℤ → (Fin n → Fin (E + 1)) → ℤ := fun H m => H.coeff (e m)
  have maps : ∀ H ∈ {H : MvPolynomial (Fin n) ℤ | CardNatAbsCondition E H}, ψ H ∈ (T : Set ((Fin n → Fin (E + 1)) → ℤ)) := by
    intro H hH
    simp only [T, Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_Icc]
    intro m
    have h0 : (H.coeff (e m)).natAbs ≤ 2 ^ E := by
      by_cases hd : e m ∈ H.support
      · exact (Finset.single_le_sum (f := fun a => (H.coeff a).natAbs) (fun _ _ => Nat.zero_le _) hd).trans hH.2
      · rw [MvPolynomial.notMem_support_iff.mp hd]
        simp
    have h : |H.coeff (e m)| ≤ 2 ^ E := by
      rw [Int.abs_eq_natAbs]
      exact_mod_cast h0
    exact abs_le.mp h
  have inj : Set.InjOn ψ {H : MvPolynomial (Fin n) ℤ | CardNatAbsCondition E H} := by
    intro H hH H' hHImpl h
    ext d
    by_cases hd : ∀ i, d i ≤ E
    · have hm : e (fun i => ⟨d i, Nat.lt_succ_of_le (hd i)⟩) = d := by
        ext i
        simp [e]
      have := congrFun h (fun i => ⟨d i, Nat.lt_succ_of_le (hd i)⟩)
      simpa [ψ, hm] using this
    · push Not at hd
      obtain ⟨i, hi⟩ := hd
      have zero : ∀ P : MvPolynomial (Fin n) ℤ, CardNatAbsCondition E P → P.coeff d = 0 := by
        intro P hP
        apply MvPolynomial.notMem_support_iff.mp
        intro hmem
        have : d i ≤ E := le_trans (Finsupp.le_degree i d) ((le_totalDegree hmem).trans hP.1)
        omega
      rw [zero H hH, zero H' hHImpl]
  have fin := Set.Finite.of_finite_image (T.finite_toSet.subset (Set.image_subset_iff.mpr maps)) inj
  refine ⟨fin.toFinset, fun P => fin.mem_toFinset, ?_⟩
  refine (Finset.card_le_card_of_injOn (t := T) ψ (fun H hH => maps H (by simpa using hH))
    (by simpa using inj)).trans ?_
  rw [hT, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin, Int.card_Icc, pow_mul]
  refine Nat.pow_le_pow_left (Int.toNat_le.2 ?_) _
  have : (1 : ℤ) ≤ 2 ^ E := one_le_pow₀ (by norm_num)
  push_cast
  rw [pow_add]
  linarith

theorem coeffLeB {d : ℕ} {M : ℤ} {p : Polynomial ℤ} (hp : p ∈ piFinsetIcc_5 d M) {j : ℕ} (hj : j ≤ d) :
    |p.coeff j| ≤ M := by
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hp
  have h : (∑ i : Fin (d + 1), Polynomial.monomial (i : ℕ) (c i)).coeff j = c ⟨j, Nat.lt_succ_of_le hj⟩ := by
    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single ⟨j, Nat.lt_succ_of_le hj⟩]
    · simp
    · intro i _ hi
      rw [Polynomial.coeff_monomial, ite_eq_right fun h => hi (Fin.ext h)]
    · simp
  rw [h]
  exact abs_le.2 (Finset.mem_Icc.1 (Fintype.mem_piFinset.1 hc _))

theorem qNePolynomial_3 {F : Type} [Field F] [NumberField F] {d B : ℕ} (hd : finrank ℚ F ≤ d) {z : F}
    (hz : Height.logHeight₁ z ≤ B) :
    ∃ q ∈ piFinsetIcc_5 d (2 ^ (5 * B * d + d)), q ≠ 0 ∧ Polynomial.aeval z q = 0 := by
  classical
  obtain ⟨m, hm, p, hp, hPowEqPolynomial_2⟩ := finrankMembership hz
  obtain ⟨hm1, hmBImpl⟩ := Finset.mem_Icc.1 hm
  have hMBound : m ≤ 3 ^ B := hmBImpl.trans (Nat.floor_le_of_le (by exact_mod_cast expLePow_3 B))
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hPowEqPolynomial_2
  obtain ⟨hp0, hw⟩ := Polynomial.mem_roots'.1 (Multiset.mem_toFinset.1 hw)
  have hdegImpl := natDegreeLeD_7 hp
  have hm0 : m ≠ 0 := by omega
  refine ⟨p.comp (Polynomial.C (m : ℤ) * Polynomial.X), pMembership_9 ?_ fun i => ?_, fun h0 => hp0 ?_, ?_⟩
  · refine Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun i hi => ?_
    rw [Polynomial.comp_C_mul_X_coeff, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
  · rw [Polynomial.comp_C_mul_X_coeff]
    by_cases hi : i ≤ finrank ℚ F
    · have h1 := (coeffLeB hp hi).trans (maxLePow_12 _ B)
      have h2 : 2 ^ finrank ℚ F * 9 ^ (B * finrank ℚ F) * m ^ i ≤ 2 ^ (5 * B * d + d) := by
        calc 2 ^ finrank ℚ F * 9 ^ (B * finrank ℚ F) * m ^ i ≤ 2 ^ d * 9 ^ (B * d) * (3 ^ B) ^ d :=
              Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right two_pos hd)
                (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ hd)))
                ((Nat.pow_le_pow_right hm1 (hi.trans hd)).trans (Nat.pow_le_pow_left hMBound _))
          _ = 2 ^ d * 27 ^ (B * d) := by rw [← pow_mul, mul_assoc, ← mul_pow]; norm_num
          _ ≤ 2 ^ d * 32 ^ (B * d) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by norm_num) _)
          _ = 2 ^ (5 * B * d + d) := by rw [pow_add, mul_assoc 5, pow_mul 2 5, mul_comm]; norm_num
      rw [abs_mul, abs_pow, Nat.abs_cast]
      refine (mul_le_mul_of_nonneg_right h1 (by positivity)).trans ?_
      exact_mod_cast h2
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul, abs_zero]
      positivity
  · have : p = 0 := by
      ext i
      have h := congrArg (Polynomial.coeff · i) h0
      simp only [Polynomial.comp_C_mul_X_coeff, Polynomial.coeff_zero] at h
      exact (mul_eq_zero.1 h).resolve_right (pow_ne_zero _ (Nat.cast_ne_zero.2 hm0))
    rw [this, Polynomial.map_zero]
  · have hF : (m : F) ≠ 0 := Nat.cast_ne_zero.2 hm0
    rw [Polynomial.IsRoot, Polynomial.eval_map, ← Polynomial.aeval_def] at hw
    rw [Polynomial.aeval_comp, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, map_natCast,
      mul_div_cancel₀ _ hF, hw]

theorem polynomialToMvPolynomial {σ : Type} (l : σ) {d c : ℕ} {p : Polynomial ℤ} (hp : p ∈ piFinsetIcc_5 d (2 ^ c)) :
    CardNatAbsCondition (c + d) (Polynomial.toMvPolynomial l p) := by
  have h : Polynomial.toMvPolynomial l p =
      ∑ i ∈ Finset.range (d + 1), monomial (Finsupp.single l i) (p.coeff i) := by
    conv_lhs => rw [p.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le (natDegreeLeD_7 hp))]
    simp only [map_sum, map_mul, map_pow, Polynomial.toMvPolynomial_C, Polynomial.toMvPolynomial_X,
      C_mul_X_pow_eq_monomial]
  rw [h]
  refine ⟨totalDegree_finsetSum_le fun i hi => (totalDegree_monomial_le _ _).trans ?_,
    (supportCoeffBound_19 _ _).trans ?_⟩
  · have := Finset.mem_range.1 hi
    simp only [id, Finsupp.sum_single_index]
    omega
  · refine (Finset.sum_le_card_nsmul _ _ (2 ^ c) fun i hi => ?_).trans ?_
    · have := coeffLeB hp (Nat.le_of_lt_succ (Finset.mem_range.1 hi))
      rw [Int.abs_eq_natAbs] at this
      rw [supportCoeffEqNatAbs]
      exact_mod_cast this
    · rw [Finset.card_range, smul_eq_mul, pow_add, mul_comm]
      exact Nat.mul_le_mul_left _ Nat.lt_two_pow_self

theorem evalDistinct_8 {M n : ℕ} (b : Fin (M + 1)) (T : Fin n → Fin (M + 1)) (H : MvPolynomial (Fin n) ℤ) :
    ∃ Q : MvPolynomial (Fin (M + 1)) ℤ, Q.IsHomogeneous H.totalDegree ∧ supportCoeff_6 Q ≤ supportCoeff_6 H ∧
      ∀ (L : Type) [Field L] (x : Fin (M + 1) → L), x b ≠ 0 →
        aeval x Q = x b ^ H.totalDegree * aeval (fun l => x (T l) / x b) H := by
  classical
  refine ⟨∑ a ∈ H.support, C (H.coeff a) * X b ^ (H.totalDegree - a.degree) * ∏ l, X (T l) ^ (a l), ?_, ?_, ?_⟩
  · apply IsHomogeneous.sum
    intro a ha
    have hdegImpl : a.degree ≤ H.totalDegree := le_totalDegree ha
    have h1 : (C (H.coeff a) * X b ^ (H.totalDegree - a.degree) :
        MvPolynomial (Fin (M + 1)) ℤ).IsHomogeneous (0 + (H.totalDegree - a.degree)) :=
      (isHomogeneous_C _ _).mul (isHomogeneous_X_pow _ _)
    have h2 : (∏ l, X (T l) ^ (a l) : MvPolynomial (Fin (M + 1)) ℤ).IsHomogeneous (∑ l, a l) :=
      IsHomogeneous.prod _ _ _ fun l _ => isHomogeneous_X_pow _ _
    convert h1.mul h2 using 1
    rw [Finsupp.degree_eq_sum] at hdegImpl ⊢
    omega
  · refine (supportCoeffBound_19 _ _).trans (Finset.sum_le_sum fun a _ => ?_)
    refine (supportCoeffBound_16 _ _).trans ((Nat.mul_le_mul (supportCoeffBound_16 _ _) (supportCoeffBound_38 _ _)).trans ?_)
    simp only [supportCoeffEqOne_4, supportCoeffEqNatAbs_5, Finset.prod_const_one, mul_one, le_refl]
  · intro L _ x hx
    have hH : aeval (fun l => x (T l) / x b) H =
        ∑ a ∈ H.support, aeval (fun l => x (T l) / x b) (monomial a (H.coeff a)) := by
      conv_lhs => rw [H.as_sum]
      rw [map_sum]
    rw [hH]
    simp only [map_sum, map_mul, map_pow, aeval_C, aeval_X, map_prod, aeval_monomial, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    have hdegImpl : a.degree ≤ H.totalDegree := le_totalDegree ha
    rw [Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
    simp only [div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum]
    rw [Finsupp.degree_eq_sum] at hdegImpl
    have hsplit : x b ^ H.totalDegree = x b ^ (H.totalDegree - ∑ l, a l) * x b ^ (∑ l, a l) := by
      rw [← pow_add, Nat.sub_add_cancel hdegImpl]
    rw [hsplit, Finsupp.degree_eq_sum]
    field_simp

theorem addLePow_129 {g N a c : ℕ} (hN : N ≤ 2 ^ a) (hc : g + a ≤ c) : g * N + 1 ≤ 2 ^ c := by
  have h1 : g + 1 ≤ 2 ^ g := Nat.lt_two_pow_self
  have h2 : 1 ≤ 2 ^ a := Nat.one_le_two_pow
  calc g * N + 1 ≤ (g + 1) * 2 ^ a := by rw [add_mul, one_mul]; exact Nat.add_le_add (Nat.mul_le_mul_left _ hN) h2
    _ ≤ 2 ^ (g + a) := by rw [pow_add]; exact Nat.mul_le_mul_right _ h1
    _ ≤ 2 ^ c := Nat.pow_le_pow_right two_pos hc

theorem mvPolynomialEqZero_23 (M n E d B : ℕ) (b : Fin (M + 1)) (T : Fin n → Fin (M + 1)) (hn : 0 < n) :
    ∃ (H : MvPolynomial (Fin n) ℤ) (Ψ : MvPolynomial (Fin (M + 1)) ℤ) (e : ℕ), H ≠ 0 ∧ Ψ.IsHomogeneous (e + 1) ∧
      CardNatAbsCondition (2 ^ (E + 3) ^ (n + 1) + 2 ^ (20 * (d + 1) ^ 2 * (B + 1))) Ψ ∧
      (∀ (L : Type) [Field L] (x : Fin (M + 1) → L), (x b = 0 → aeval x Ψ = 0) ∧
        (x b ≠ 0 → aeval x Ψ = x b ^ (e + 1) * aeval (fun l => x (T l) / x b) H)) ∧
      ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ d → ∀ y : Fin n → F,
        ((∃ P : MvPolynomial (Fin n) ℤ, P ≠ 0 ∧ CardNatAbsCondition E P ∧ aeval y P = 0) ∨ Height.logHeight₁ (y ⟨0, hn⟩) ≤ B) →
          aeval y H = 0 := by
  classical
  obtain ⟨S, hS, hcard⟩ := cardLePow_66 n E
  set c := 5 * B * d + d with hc
  set S₁ := S.filter (· ≠ 0)
  set S₂ := (piFinsetIcc_5 d (2 ^ c)).filter (· ≠ 0)
  set H : MvPolynomial (Fin n) ℤ := (∏ P ∈ S₁, P) * ∏ p ∈ S₂, Polynomial.toMvPolynomial ⟨0, hn⟩ p with hH
  have hsize : CardNatAbsCondition (E * S₁.card + (c + d) * S₂.card) H :=
    (sizeBound_9 S₁ (fun P => P) fun P hP => (hS P).1 (Finset.mem_filter.1 hP).1).mul
      (sizeBound_9 S₂ _ fun p hp => polynomialToMvPolynomial _ (Finset.mem_filter.1 hp).1)
  have h₁ : E * S₁.card + 1 ≤ 2 ^ (E + 3) ^ (n + 1) := by
    refine addLePow_129 ((Finset.card_filter_le _ _).trans hcard) ?_
    have h1 : (E + 1) ^ n ≤ (E + 3) ^ n := Nat.pow_le_pow_left (by omega) _
    have h2 : E + 3 ≤ (E + 3) ^ n := Nat.le_self_pow hn.ne' _
    have h3 := Nat.mul_le_mul_left (E + 2) h1
    rw [pow_succ]
    nlinarith
  have h₂ : (c + d) * S₂.card + 1 ≤ 2 ^ (20 * (d + 1) ^ 2 * (B + 1)) := by
    refine addLePow_129 (a := (c + 2) * (d + 1))
      ((Finset.card_filter_le _ _).trans ((cardLeToNat _ _).trans ?_)) ?_
    · have h1 : ((2 : ℤ) ^ c).toNat = 2 ^ c := by
        rw [show ((2 : ℤ) ^ c) = ((2 ^ c : ℕ) : ℤ) by push_cast; rfl, Int.toNat_natCast]
      have h2 : 1 ≤ 2 ^ c := Nat.one_le_two_pow
      rw [h1, pow_mul]
      refine Nat.pow_le_pow_left ?_ _
      rw [pow_add 2 c 2]
      omega
    · rw [hc]
      nlinarith [Nat.zero_le (B * d), Nat.zero_le (B * d * d), Nat.zero_le (d * d)]
  obtain ⟨Q, hQ, hQs, logHeightLeFinrank⟩ := evalDistinct_8 b T H
  have hhom : (X b * Q).IsHomogeneous (H.totalDegree + 1) := by
    have := (isHomogeneous_X ℤ b).mul hQ
    rwa [Nat.add_comm 1] at this
  refine ⟨H, X b * Q, H.totalDegree, ?_, hhom, ⟨hhom.totalDegree_le.trans ?_, ?_⟩, fun L _ x => ⟨?_, ?_⟩, ?_⟩
  · refine mul_ne_zero (Finset.prod_ne_zero_iff.2 fun P hP => (Finset.mem_filter.1 hP).2)
      (Finset.prod_ne_zero_iff.2 fun p hp h0 => (Finset.mem_filter.1 hp).2 ?_)
    exact Polynomial.toMvPolynomial_injective _ (h0.trans (map_zero _).symm)
  · have := hsize.1
    omega
  · refine (supportCoeffBound_16 _ _).trans ?_
    rw [← pow_one (X b), supportCoeffEqOne_4, one_mul]
    exact hQs.trans (hsize.mono (by omega)).2
  · intro hx
    rw [map_mul, aeval_X, hx, zero_mul]
  · intro hx
    rw [map_mul, aeval_X, logHeightLeFinrank L x hx, pow_succ', mul_assoc]
  · intro F _ _ hd y hy
    rw [hH, map_mul, map_prod, map_prod]
    rcases hy with ⟨P, hP0, hP, hy⟩ | hy
    · exact mul_eq_zero_of_left (Finset.prod_eq_zero (Finset.mem_filter.2 ⟨(hS P).2 hP, hP0⟩) hy) _
    · obtain ⟨q, hq, hq0Impl, hy⟩ := qNePolynomial_3 hd hy
      refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_filter.2 ⟨hq, hq0Impl⟩) ?_)
      rw [aeval_toMvPolynomial, hy]

end Arithmetic.ToMvPolynomialCToMvPolynomialXTheory
