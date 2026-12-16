module
public import P.DiophantineApplications.FunctionSizeBounds.EvalRingHom

@[expose] public section

noncomputable section
namespace Corollaries.Curves.TranscendentalCardAntidiagonalTheory
open Corollaries.Curves
open NumberField Module Polynomial IntermediateField Arithmetic.V Arithmetic.V.EffectiveForm AbcStatement

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

lemma valueIdentity_66 (hV : DerivationValuationCondition) {O : pointsImpl F K} {x z : K} (hx : x ∈ O.1)
    (hz : z ∈ O.1) : valueImpl O (x * z) = valueImpl O x * valueImpl O z := by
  obtain ⟨φ, hφ, -, -⟩ := (hV F K).1 O
  have h := map_mul φ ⟨x, hx⟩ ⟨z, hz⟩
  rw [hφ, hφ, hφ] at h
  exact h

lemma valueIdentity_51 (hV : DerivationValuationCondition) {O : pointsImpl F K} {x z : K} (hx : x ∈ O.1)
    (hz : z ∈ O.1) : valueImpl O (x - z) = valueImpl O x - valueImpl O z := by
  obtain ⟨φ, hφ, -, -⟩ := (hV F K).1 O
  have h := map_sub φ ⟨x, hx⟩ ⟨z, hz⟩
  rw [hφ, hφ, hφ] at h
  exact h

omit [NumberField F] in
lemma xEqMvPolynomial {t y x : K} (hx : x ∈ Algebra.adjoin F {t, y}) :
    ∃ w : F[X][X], x = mvPolynomialInProof_21 t y w := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with rfl | hx
    · exact ⟨C X, by simp [mvPolynomialInProof_21]⟩
    · rw [Set.mem_singleton_iff] at hx
      subst hx
      exact ⟨X, by simp [mvPolynomialInProof_21]⟩
  | algebraMap c => exact ⟨C (C c), by simp [mvPolynomialInProof_21]⟩
  | add x z _ _ hx hz =>
    obtain ⟨p, rfl⟩ := hx
    obtain ⟨q, rfl⟩ := hz
    exact ⟨p + q, by simp [mvPolynomialInProof_21]⟩
  | mul x z _ _ hx hz =>
    obtain ⟨p, rfl⟩ := hx
    obtain ⟨q, rfl⟩ := hz
    exact ⟨p * q, by simp [mvPolynomialInProof_21]⟩

omit [NumberField F] in
lemma existsDegreeLe (A B : F[X][X]) : ∃ d, DegreeLe A d ∧ DegreeLe B d := by
  refine ⟨A.natDegree + B.natDegree + ∑ i ∈ Finset.range (A.natDegree + 1), (A.coeff i).natDegree +
    ∑ i ∈ Finset.range (B.natDegree + 1), (B.coeff i).natDegree, ⟨by omega, fun i => ?_⟩,
    ⟨by omega, fun i => ?_⟩⟩
  · by_cases hi : i ≤ A.natDegree
    · have := Finset.single_le_sum (s := Finset.range (A.natDegree + 1))
        (f := fun i => (A.coeff i).natDegree) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.2 (show i < A.natDegree + 1 by omega))
      omega
    · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
      simp
  · by_cases hi : i ≤ B.natDegree
    · have := Finset.single_le_sum (s := Finset.range (B.natDegree + 1))
        (f := fun i => (B.coeff i).natDegree) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.2 (show i < B.natDegree + 1 by omega))
      omega
    · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
      simp

omit [NumberField F] in
lemma mvPolynomialIdentity_526 {t y : K} {D : Derivation F K K} (hD : D t = 1)
    (w : F[X][X]) : ∃ w' : F[X][X],
      D (mvPolynomialInProof_21 t y w) = mvPolynomialInProof_21 t y w' + mvPolynomialInProof_21 t y (derivative w) * D y := by
  induction w using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨p', hp'⟩ := hp
    obtain ⟨q', hq'⟩ := hq
    refine ⟨p' + q', ?_⟩
    simp only [mvPolynomialInProof_21, eval₂_add, map_add] at hp' hq' ⊢
    rw [hp', hq']
    ring
  | monomial n c =>
    refine ⟨monomial n (derivative c), ?_⟩
    simp only [mvPolynomialInProof_21, eval₂_monomial, derivative_monomial, Derivation.leibniz,
      Derivation.leibniz_pow, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Derivation.map_aeval, hD,
      smul_eq_mul, nsmul_eq_mul, map_mul, map_natCast, mul_one]
    ring

omit [NumberField F] in
lemma wEqEvalEval (a b : F) (w : F[X][X]) (hw : w.evalEval a b = 0) :
    ∃ w₁ w₂ : F[X][X], w = C (X - C a) * w₁ + (X - C (C b)) * w₂ ∧
      w₂.evalEval a b = (derivative w).evalEval a b := by
  set expInProof_15 := w.map (evalRingHom a) with hwa
  have h1 : C (X - C a) ∣ w - expInProof_15.map C := by
    rw [Polynomial.C_dvd_iff_dvd_coeff]
    intro i
    simp only [coeff_sub, coeff_map, hwa, coe_evalRingHom]
    exact X_sub_C_dvd_sub_C_eval
  obtain ⟨w₁, hw₁⟩ := h1
  have hb : expInProof_15.eval b = 0 := by
    rw [← hw, hwa, eval_map, evalEval, ← coe_evalRingHom, eval, Polynomial.hom_eval₂]
    simp
  obtain ⟨w₂, hw₂⟩ : X - C b ∣ expInProof_15 := by rw [dvd_iff_isRoot]; exact hb
  have hmapImpl : expInProof_15.map C = (X - C (C b)) * w₂.map C := by
    rw [hw₂, Polynomial.map_mul]
    simp
  have hw' : w = C (X - C a) * w₁ + (X - C (C b)) * w₂.map C := by
    rw [← hmapImpl, ← hw₁]
    ring
  refine ⟨w₁, w₂.map C, hw', ?_⟩
  conv_rhs => rw [hw']
  simp [evalEval, derivative_mul]

lemma mvPolynomialEqAlgebraMap_26 (hV : DerivationValuationCondition) {P : F[X][X]} {t y : K}
    (hM : IsModel P t y) {O : pointsImpl F K} (hOMembership_3 : t ∈ O.1) (hyO : y ∈ O.1)
    (hs : valueImpl O (mvPolynomialInProof_21 t y (derivative P)) ≠ 0) (k : ℕ) :
    ∀ w : F[X][X], ∀ o ∈ O.1, mvPolynomialInProof_21 t y w = (t - algebraMap F K (valueImpl O t)) ^ k * o →
      ∃ u v : F[X][X], valueImpl O (mvPolynomialInProof_21 t y v) ≠ 0 ∧
        mvPolynomialInProof_21 t y w * mvPolynomialInProof_21 t y v = (t - algebraMap F K (valueImpl O t)) ^ k * mvPolynomialInProof_21 t y u := by
  set a := valueImpl O t with ha
  set b := valueImpl O y with hb
  have hcst : ∀ c : F, algebraMap F K c ∈ O.1 := O.2.1
  have hnposInProof : t - algebraMap F K a ∈ O.1 := sub_mem hOMembership_3 (hcst a)
  have inlInProof_57 : t - algebraMap F K a ≠ 0 := by
    intro h
    apply hM.transcendental
    rw [sub_eq_zero.1 h]
    exact isAlgebraic_algebraMap a
  have hMulIdentity_12 : valueImpl O (t - algebraMap F K a) = 0 := by
    rw [valueIdentity_51 hV hOMembership_3 (hcst a), ((hV F K).1 O).choose_spec.2.1 a, ha, sub_self]
  have logHeightLeFinrank : ∀ w : F[X][X], mvPolynomialInProof_21 t y w ∈ O.1 ∧
      valueImpl O (mvPolynomialInProof_21 t y w) = w.evalEval a b := fun w => mvPolynomialEqEvalEval hV hOMembership_3 hyO w
  have hP0 : mvPolynomialInProof_21 t y P = 0 := hM.root
  obtain ⟨p₁, p₂, hP, hp₂⟩ := wEqEvalEval a b P (by
    rw [← (logHeightLeFinrank P).2, hP0]
    obtain ⟨φ, hφ, -, -⟩ := (hV F K).1 O
    have := hφ 0
    rw [map_zero] at this
    exact this.symm)
  have hValueDistinct_3 : valueImpl O (mvPolynomialInProof_21 t y p₂) ≠ 0 := by
    rw [(logHeightLeFinrank p₂).2, hp₂, ← (logHeightLeFinrank (derivative P)).2]
    exact hs
  have hPolynomialIdentity_11 : mvPolynomialInProof_21 t y P = (t - algebraMap F K a) * mvPolynomialInProof_21 t y p₁ +
      (y - algebraMap F K b) * mvPolynomialInProof_21 t y p₂ := by
    conv_lhs => rw [hP]
    simp [mvPolynomialInProof_21]
  induction k with
  | zero =>
    intro w o _ _
    refine ⟨w, 1, ?_, by simp [mvPolynomialInProof_21]⟩
    rw [(logHeightLeFinrank 1).2]
    simp
  | succ k ih =>
    intro w o ho hw
    have hwv : w.evalEval a b = 0 := by
      rw [← (logHeightLeFinrank w).2, hw, valueIdentity_66 hV (pow_mem hnposInProof _) ho, pow_succ,
        valueIdentity_66 hV (pow_mem hnposInProof _) hnposInProof, hMulIdentity_12]
      simp
    obtain ⟨w₁, w₂, hw', -⟩ := wEqEvalEval a b w hwv
    have hMvPolynomialEqAlgebraMap_3 : mvPolynomialInProof_21 t y w = (t - algebraMap F K a) * mvPolynomialInProof_21 t y w₁ +
        (y - algebraMap F K b) * mvPolynomialInProof_21 t y w₂ := by
      conv_lhs => rw [hw']
      simp [mvPolynomialInProof_21]
    have key : (t - algebraMap F K a) * mvPolynomialInProof_21 t y (w₁ * p₂ - w₂ * p₁) =
        (t - algebraMap F K a) * ((t - algebraMap F K a) ^ k * (o * mvPolynomialInProof_21 t y p₂)) := by
      have e1 : mvPolynomialInProof_21 t y (w₁ * p₂ - w₂ * p₁) = mvPolynomialInProof_21 t y w₁ * mvPolynomialInProof_21 t y p₂ -
          mvPolynomialInProof_21 t y w₂ * mvPolynomialInProof_21 t y p₁ := by simp [mvPolynomialInProof_21]
      rw [e1]
      linear_combination (-(mvPolynomialInProof_21 t y p₂)) * hMvPolynomialEqAlgebraMap_3 + (mvPolynomialInProof_21 t y w₂) * hPolynomialIdentity_11 -
        (mvPolynomialInProof_21 t y w₂) * hP0 + (mvPolynomialInProof_21 t y p₂) * hw
    obtain ⟨u, v, hvImpl, huv⟩ := ih (w₁ * p₂ - w₂ * p₁) (o * mvPolynomialInProof_21 t y p₂)
      (mul_mem ho (logHeightLeFinrank p₂).1) (mul_left_cancel₀ inlInProof_57 key)
    refine ⟨u, p₂ * v, ?_, ?_⟩
    · have e2 : mvPolynomialInProof_21 t y (p₂ * v) = mvPolynomialInProof_21 t y p₂ * mvPolynomialInProof_21 t y v := by simp [mvPolynomialInProof_21]
      rw [e2, valueIdentity_66 hV (logHeightLeFinrank p₂).1 (logHeightLeFinrank v).1]
      exact mul_ne_zero hValueDistinct_3 hvImpl
    · have e2 : mvPolynomialInProof_21 t y (p₂ * v) = mvPolynomialInProof_21 t y p₂ * mvPolynomialInProof_21 t y v := by simp [mvPolynomialInProof_21]
      have e1 : mvPolynomialInProof_21 t y (w₁ * p₂ - w₂ * p₁) = mvPolynomialInProof_21 t y w₁ * mvPolynomialInProof_21 t y p₂ -
          mvPolynomialInProof_21 t y w₂ * mvPolynomialInProof_21 t y p₁ := by simp [mvPolynomialInProof_21]
      rw [e2, pow_succ]
      rw [e1] at huv
      linear_combination (mvPolynomialInProof_21 t y p₂ * mvPolynomialInProof_21 t y v) * hMvPolynomialEqAlgebraMap_3 -
        (mvPolynomialInProof_21 t y w₂ * mvPolynomialInProof_21 t y v) * hPolynomialIdentity_11 + (mvPolynomialInProof_21 t y w₂ * mvPolynomialInProof_21 t y v) * hP0 +
        (t - algebraMap F K a) * huv

lemma valueAlgebraMapMem (hV : DerivationValuationCondition) {P : F[X][X]} {t y : K} (hM : IsModel P t y)
    {D : Derivation F K K} (hD : D t = 1) {O : pointsImpl F K} (hOMembership_3 : t ∈ O.1) (hyO : y ∈ O.1)
    (hs : valueImpl O (mvPolynomialInProof_21 t y (derivative P)) ≠ 0) : ∀ f ∈ O.1, D f ∈ O.1 := by
  intro f hf
  set a := valueImpl O t with ha
  have hcst : ∀ c : F, algebraMap F K c ∈ O.1 := O.2.1
  have logHeightLeFinrank : ∀ w : F[X][X], mvPolynomialInProof_21 t y w ∈ O.1 ∧
      valueImpl O (mvPolynomialInProof_21 t y w) = w.evalEval a (valueImpl O y) := fun w => mvPolynomialEqEvalEval hV hOMembership_3 hyO w
  have inlInProof_57 : t - algebraMap F K a ≠ 0 := by
    intro h
    apply hM.transcendental
    rw [sub_eq_zero.1 h]
    exact isAlgebraic_algebraMap a
  have hDy : D y ∈ O.1 := by
    obtain ⟨P', hP'⟩ := mvPolynomialIdentity_526 (y := y) hD P
    have hP0 : mvPolynomialInProof_21 t y P = 0 := hM.root
    rw [hP0, map_zero] at hP'
    have hinv := (valueValuationMem hV (logHeightLeFinrank (derivative P)).1 hs).1
    have hNeInProof : mvPolynomialInProof_21 t y (derivative P) ≠ 0 := by
      intro h0
      apply hs
      rw [h0]
      obtain ⟨φ, hφ, -, -⟩ := (hV F K).1 O
      have := hφ 0
      rw [map_zero] at this
      exact this.symm
    have : D y = -(mvPolynomialInProof_21 t y P') * (mvPolynomialInProof_21 t y (derivative P))⁻¹ := by
      field_simp
      linear_combination -hP'
    rw [this]
    exact mul_mem (neg_mem (logHeightLeFinrank P').1) hinv
  have hPolynomialIdentity_15 : ∀ w : F[X][X], D (mvPolynomialInProof_21 t y w) ∈ O.1 := by
    intro w
    obtain ⟨w', hw'⟩ := mvPolynomialIdentity_526 (y := y) hD w
    rw [hw']
    exact add_mem (logHeightLeFinrank w').1 (mul_mem (logHeightLeFinrank _).1 hDy)
  have hfaImpl : f ∈ F⟮t, y⟯ := by rw [hM.adjoin_eq]; trivial
  obtain ⟨r, hr, s, hs', rfl⟩ := (IntermediateField.mem_adjoin_iff_div).1 hfaImpl
  obtain ⟨u₀, rfl⟩ := xEqMvPolynomial hr
  obtain ⟨v₀, rfl⟩ := xEqMvPolynomial hs'
  by_cases hv₀ : mvPolynomialInProof_21 t y v₀ = 0
  · rw [hv₀, div_zero, map_zero]
    exact zero_mem _
  obtain ⟨d, hNatDegreeLeN, hValuationPolynomial⟩ := existsDegreeLe P v₀
  obtain ⟨V, R, hR, -, hDetIdentity⟩ := rNeNatDegree hM hNatDegreeLeN hValuationPolynomial hv₀
  obtain ⟨R₁, hR₁, hPrimeNatAbs⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd R hR a
  have hEvalDistinct_10 : R₁.eval a ≠ 0 := by
    intro h
    exact hPrimeNatAbs (dvd_iff_isRoot.2 h)
  set m := R.rootMultiplicity a
  set f := mvPolynomialInProof_21 t y u₀ / mvPolynomialInProof_21 t y v₀ with hfdefImpl
  have hfR : mvPolynomialInProof_21 t y (u₀ * V) =
      (t - algebraMap F K a) ^ m * (f * aeval t R₁) := by
    have e : mvPolynomialInProof_21 t y (u₀ * V) = mvPolynomialInProof_21 t y u₀ * mvPolynomialInProof_21 t y V := by simp [mvPolynomialInProof_21]
    have e2 : aeval t R = (t - algebraMap F K a) ^ m * aeval t R₁ := by
      conv_lhs => rw [hR₁]
      simp
    rw [e, hfdefImpl]
    field_simp
    linear_combination (mvPolynomialInProof_21 t y u₀) * hDetIdentity + (mvPolynomialInProof_21 t y u₀) * e2
  have hAevalEqBy_13 : aeval t R₁ ∈ O.1 := by
    have := (logHeightLeFinrank (C R₁)).1
    simpa [mvPolynomialInProof_21] using this
  obtain ⟨u, v, hvImpl, huv⟩ := mvPolynomialEqAlgebraMap_26 hV hM hOMembership_3 hyO hs m (u₀ * V)
    (f * aeval t R₁) (mul_mem hf hAevalEqBy_13) hfR
  set q := mvPolynomialInProof_21 t y (C R₁ * v) with hq
  have hqe : q = aeval t R₁ * mvPolynomialInProof_21 t y v := by rw [hq]; simp [mvPolynomialInProof_21]
  have hqv : valueImpl O q ≠ 0 := by
    rw [(logHeightLeFinrank _).2]
    simp only [evalEval, eval_mul, eval_C]
    rw [← evalEval, ← (logHeightLeFinrank v).2]
    exact mul_ne_zero hEvalDistinct_10 hvImpl
  have hfq : f * q = mvPolynomialInProof_21 t y u := by
    rw [hfR] at huv
    rw [hqe]
    apply mul_left_cancel₀ (pow_ne_zero m inlInProof_57)
    linear_combination huv
  have hInvLtOneOfOneLtIdentity := (valueValuationMem hV (logHeightLeFinrank _).1 hqv).1
  have hq0Impl : q ≠ 0 := by
    intro h0
    apply hqv
    rw [h0]
    obtain ⟨φ, hφ, -, -⟩ := (hV F K).1 O
    have := hφ 0
    rw [map_zero] at this
    exact this.symm
  have hDf : D f = (D (mvPolynomialInProof_21 t y u) - f * D q) * q⁻¹ := by
    have h1 := congrArg D hfq
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at h1
    field_simp
    linear_combination h1
  rw [hDf]
  exact mul_mem (sub_mem (hPolynomialIdentity_15 u) (mul_mem hf (hPolynomialIdentity_15 _))) hInvLtOneOfOneLtIdentity

end Corollaries.Curves.TranscendentalCardAntidiagonalTheory
