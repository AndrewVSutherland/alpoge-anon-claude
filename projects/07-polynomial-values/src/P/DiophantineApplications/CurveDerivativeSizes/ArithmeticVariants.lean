module
public import P.DiophantineApplications.CurveDerivativeSizes.CorollariesCurvesCondition5
public import P.DiophantineApplications.FunctionSizeBounds.NatDegreeMulLeCoeffMulC

@[expose] public section

noncomputable section
namespace Corollaries.Curves
open NumberField Module Polynomial IntermediateField Arithmetic.V Arithmetic.V.EffectiveForm AbcStatement

def arithmeticVariants_2 (g : ℕ) : ℕ := corollariesCurves_2 (corollariesCurves_2 g) * corollariesCurves_2 g * (g + 2)

section HyperbolicUniformPointsCondition
variable {F : Type} [Field F] [NumberField F]

private lemma valueNonneg_18 (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private lemma valueEqZero_318 : ht (0 : F) = 0 := by
  simp [ht, Height.logHeight₁_zero]

private lemma valueEqZero_220 : ht (1 : F) = 0 := by
  simp [ht, Height.logHeight₁_one]

private lemma abcStatementIdentity (x : F) : ht (-x) = ht x := by
  simp [ht, Height.logHeight₁_neg]

private lemma mulLeAdd_5 (x y : F) : ht (x * y) ≤ ht x + ht y := by
  have hF : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  unfold ht
  rw [← add_div]
  exact div_le_div_of_nonneg_right (Height.logHeight₁_mul_le x y) hF.le

private lemma addLeLog_5 (x y : F) : ht (x + y) ≤ ht x + ht y + Real.log 2 := by
  have hF : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  have mapDomainEqDegree : ((Height.totalWeight F : ℕ) : ℝ) = finrank ℚ F := by
    exact_mod_cast NumberField.totalWeight_eq_finrank F
  have h := Height.logHeight₁_add_le x y
  rw [mapDomainEqDegree] at h
  unfold ht
  rw [div_le_iff₀ hF, add_mul, add_mul, div_mul_cancel₀ _ hF.ne', div_mul_cancel₀ _ hF.ne']
  linarith

private lemma logBound_10 (n : ℕ) : ht (n : F) ≤ n := by
  induction n with
  | zero => simp [valueEqZero_318]
  | succ n ih =>
    have h := addLeLog_5 (n : F) 1
    have hl : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    rw [valueEqZero_220] at h
    push_cast
    linarith

private lemma heightNonneg_3 (P : F[X][X]) (i j : ℕ) : ht ((P.coeff i).coeff j) ≤ height P := by
  have hnn : 0 ≤ height P := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => valueNonneg_18 _
  by_cases hi : i ∈ P.support
  · by_cases hj : j ∈ (P.coeff i).support
    · unfold height
      calc ht ((P.coeff i).coeff j) ≤ ∑ j ∈ (P.coeff i).support, ht ((P.coeff i).coeff j) :=
            Finset.single_le_sum (f := fun j => ht ((P.coeff i).coeff j))
              (fun j _ => valueNonneg_18 _) hj
        _ ≤ ∑ i ∈ P.support, ∑ j ∈ (P.coeff i).support, ht ((P.coeff i).coeff j) :=
            Finset.single_le_sum (f := fun i => ∑ j ∈ (P.coeff i).support, ht ((P.coeff i).coeff j))
              (fun i _ => Finset.sum_nonneg fun j _ => valueNonneg_18 _) hi
    · rw [notMem_support_iff.mp hj, valueEqZero_318]
      exact hnn
  · rw [notMem_support_iff.mp hi, coeff_zero, valueEqZero_318]
    exact hnn

private lemma mulLeAdd_57 {x : F} {H : ℝ} (hx : ht x ≤ H) (k : ℕ) :
    ht (x * (k : F)) ≤ H + k :=
  (mulLeAdd_5 _ _).trans (add_le_add hx (logBound_10 k))

end HyperbolicUniformPointsCondition

section PairFilterLogUpdateCommData
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

private lemma inlCondition {t y f : K} {g g' : ℕ} {H H' : ℝ} (h : InlCondition F t y g H f) (hg : g ≤ g')
    (hH : H ≤ H') : InlCondition F t y g' H' f := by
  obtain ⟨A, B, hB, hA, hBd, coeffInProof_56, coeffInProof_57, he⟩ := h
  exact ⟨A, B, hB, ⟨hA.1.trans hg, fun i => (hA.2 i).trans hg⟩, hBd.trans hg,
    fun i j => (coeffInProof_56 i j).trans hH, fun j => (coeffInProof_57 j).trans hH, he⟩

private lemma repGt {t y f : K} {g : ℕ} {H : ℝ} (h : InlCondition F t y g H f) : InlCondition F t y g H (-f) := by
  obtain ⟨A, B, hB, hA, hBd, coeffInProof_56, coeffInProof_57, he⟩ := h
  refine ⟨-A, B, hB, ⟨by rw [natDegree_neg]; exact hA.1, fun i => ?_⟩, hBd,
    fun i j => ?_, coeffInProof_57, ?_⟩
  · rw [coeff_neg, natDegree_neg]
    exact hA.2 i
  · rw [coeff_neg, coeff_neg, abcStatementIdentity]
    exact coeffInProof_56 i j
  · rw [eval₂_neg, mul_neg, he]

private lemma inlConditionEval {t y : K} {A : F[X][X]} {g : ℕ} {H : ℝ} (hA : DegreeLe A g)
    (coeffInProof_56 : ∀ i j, ht ((A.coeff i).coeff j) ≤ H) (hH : 0 ≤ H) :
    InlCondition F t y g H (A.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y) := by
  refine ⟨A, 1, one_ne_zero, hA, by simp, coeffInProof_56, fun j => ?_, by simp⟩
  rw [coeff_one]
  split_ifs
  · rw [valueEqZero_220]; exact hH
  · rw [valueEqZero_318]; exact hH

end PairFilterLogUpdateCommData

section Differentiation
variable {F : Type} [Field F]

private def mvPolynomialInProof_575 (P : F[X][X]) : F[X][X] :=
  ∑ i ∈ Finset.range (P.natDegree + 1), C (derivative (P.coeff i)) * X ^ i

private lemma mvPolynomialEqDerivative_5 (P : F[X][X]) (i : ℕ) :
    (mvPolynomialInProof_575 P).coeff i = derivative (P.coeff i) := by
  unfold mvPolynomialInProof_575
  rw [finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [Finset.mem_range] at h
    rw [coeff_eq_zero_of_natDegree_lt (by omega), derivative_zero]

private lemma degreeLeMvPolynomial {P : F[X][X]} {g : ℕ} (h : DegreeLe P g) :
    DegreeLe (mvPolynomialInProof_575 P) g := by
  refine ⟨natDegree_le_iff_coeff_eq_zero.mpr fun N hN => ?_, fun i => ?_⟩
  · rw [mvPolynomialEqDerivative_5, coeff_eq_zero_of_natDegree_lt (h.1.trans_lt hN), derivative_zero]
  · rw [mvPolynomialEqDerivative_5]
    exact (natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans (h.2 i))

private lemma degreeLeEqCoeff {P : F[X][X]} {g : ℕ} (h : DegreeLe P g) :
    DegreeLe (derivative P) g := by
  refine ⟨(natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans h.1), fun i => ?_⟩
  rw [coeff_derivative, show ((i : F[X]) + 1) = C ((i : F) + 1) by simp]
  exact (natDegree_mul_C_le _ _).trans (h.2 _)

variable {K : Type} [Field K] [Algebra F K]

private lemma evalEqDualNumber (D : Derivation F K K) {t : K} (y : K) (hD : D t = 1) (P : F[X][X]) :
    D (P.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y) =
      (mvPolynomialInProof_575 P).eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y +
        (derivative P).eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y * D y := by
  have hdP : derivative P = ∑ a ∈ Finset.range (P.natDegree + 1),
      C (P.coeff a * (a : F[X])) * X ^ (a - 1) := by
    rw [derivative_apply, sum_over_range]
    intro n
    simp
  rw [hdP, eval₂_eq_sum_range, mvPolynomialInProof_575, eval₂_finsetSum, eval₂_finsetSum, map_sum,
    Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [eval₂_mul, eval₂_C, eval₂_X_pow, Derivation.leibniz, Derivation.leibniz_pow,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Derivation.map_aeval, hD, map_mul, map_natCast,
    eval₂_natCast,
    smul_eq_mul, nsmul_eq_mul]
  ring

end Differentiation

section Separable
variable {F K : Type} [Field F] [Field K] [Algebra F K]

private lemma evalNeZero_69 {P Q : F[X][X]} {t y : K} (hP : IsModel P t y)
    (hQ : Q ≠ 0) (hdegImpl : Q.natDegree < P.natDegree) :
    Q.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y ≠ 0 := by
  intro h0
  let ψ : F[X] →+* F⟮t⟯ := (aeval (⟨t, mem_adjoin_simple_self F t⟩ : F⟮t⟯)).toRingHom
  have hcomp : (algebraMap F⟮t⟯ K).comp ψ = (aeval t : F[X] →ₐ[F] K).toRingHom := by
    apply Polynomial.ringHom_ext
    · intro a
      simp [ψ]
    · simp [ψ]
  have hψ : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    by_contra hNeInProof
    apply hP.transcendental
    refine ⟨p, hNeInProof, ?_⟩
    have := congrArg (algebraMap F⟮t⟯ K) hp
    rw [map_zero, ← RingHom.comp_apply, hcomp] at this
    simpa using this
  have hQ' : Q.map ψ ≠ 0 := (Polynomial.map_ne_zero_iff hψ).mpr hQ
  have oneLeExpExp : aeval y (Q.map ψ) = 0 := by
    rw [aeval_def, eval₂_map, hcomp]
    exact h0
  have hpos : 0 < finrank F⟮t⟯ K := hP.natDegree_eq ▸ hP.natDegree_pos
  have : FiniteDimensional F⟮t⟯ K := Module.finite_of_finrank_pos hpos
  have hint : IsIntegral F⟮t⟯ y := IsIntegral.of_finite F⟮t⟯ y
  have htop : F⟮t⟯⟮y⟯ = ⊤ := by
    apply IntermediateField.restrictScalars_injective F
    rw [IntermediateField.adjoin_adjoin_left, IntermediateField.restrictScalars_top,
      Set.singleton_union]
    exact hP.adjoin_eq
  have hfin : finrank F⟮t⟯ K = (minpoly F⟮t⟯ y).natDegree := by
    rw [← IntermediateField.adjoin.finrank hint, htop, IntermediateField.finrank_top']
  have hle : (minpoly F⟮t⟯ y).natDegree ≤ (Q.map ψ).natDegree :=
    natDegree_le_of_dvd (minpoly.dvd F⟮t⟯ y oneLeExpExp) hQ'
  rw [natDegree_map_eq_of_injective hψ] at hle
  have := hP.natDegree_eq
  omega

end Separable

theorem inlCondition_18 (hinv : NumberFieldDegreeLeCondition_2) {F K : Type} [Field F] [NumberField F] [Field K]
    [Algebra F K] {P : F[X][X]} {t y : K} {D : Derivation F K K} {g : ℕ} {H : ℝ}
    (hP : IsModel P t y) (hD : D t = 1) (hdegImpl : DegreeLe P g) (hH : height P ≤ H) :
    InlCondition F t y (arithmeticVariants_2 g) (arithmeticVariants_2 g * (1 + H)) (D y) := by
  have hcoefImpl : ∀ i j, ht ((P.coeff i).coeff j) ≤ H := fun i j =>
    (heightNonneg_3 P i j).trans hH
  have hH0 : 0 ≤ H := (valueNonneg_18 _).trans (hcoefImpl 0 0)
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have hMvPolynomialEqBy_25 : ∀ i j, ht (((mvPolynomialInProof_575 P).coeff i).coeff j) ≤ H + g := by
    intro i j
    rw [mvPolynomialEqDerivative_5, coeff_derivative]
    by_cases hj : j + 1 ≤ g
    · have h := mulLeAdd_57 (hcoefImpl i (j + 1)) (j + 1)
      push_cast at h
      have : ((j : ℝ) + 1) ≤ g := by exact_mod_cast hj
      linarith
    · rw [coeff_eq_zero_of_natDegree_lt ((hdegImpl.2 i).trans_lt (by omega)), zero_mul, valueEqZero_318]
      linarith
  have hDerivativeEqBy_5 : ∀ i j, ht (((derivative P).coeff i).coeff j) ≤ H + g := by
    intro i j
    rw [coeff_derivative, show ((i : F[X]) + 1) = C ((i : F) + 1) by simp, coeff_mul_C]
    by_cases hi : i + 1 ≤ g
    · have h := mulLeAdd_57 (hcoefImpl (i + 1) j) (i + 1)
      push_cast at h
      have : ((i : ℝ) + 1) ≤ g := by exact_mod_cast hi
      linarith
    · rw [coeff_eq_zero_of_natDegree_lt (hdegImpl.1.trans_lt (by omega)), coeff_zero, zero_mul,
        valueEqZero_318]
      linarith
  have hT := inlConditionEval (t := t) (y := y) (degreeLeMvPolynomial hdegImpl) hMvPolynomialEqBy_25 (by linarith)
  have hY := inlConditionEval (t := t) (y := y) (degreeLeEqCoeff hdegImpl) hDerivativeEqBy_5 (by linarith)
  have hPosOfMulPosRightIdentity : P.natDegree ≠ 0 := hP.natDegree_pos.ne'
  have hFderivDistinct : derivative P ≠ 0 := fun h => hPosOfMulPosRightIdentity (derivative_eq_zero.mp h)
  have hNeInProof := evalNeZero_69 hP hFderivDistinct (natDegree_derivative_lt hPosOfMulPosRightIdentity)
  have hDy : D y = -((mvPolynomialInProof_575 P).eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y *
      ((derivative P).eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y)⁻¹) := by
    have h0 := evalEqDualNumber D y hD P
    rw [hP.root, D.map_zero] at h0
    field_simp
    linear_combination -h0
  have hs1 : 1 ≤ corollariesCurves_2 g := Nat.one_le_iff_ne_zero.mpr (by unfold corollariesCurves_2; positivity)
  have hgs : g ≤ corollariesCurves_2 g := by
    unfold corollariesCurves_2
    calc g ≤ 4 * (g + 1) := by omega
      _ = (4 * (g + 1)) ^ 1 := (pow_one _).symm
      _ ≤ (4 * (g + 1)) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hPowEqDivLeIff := hinv F K P t y g (H + g) _ hP hdegImpl (by linarith) hY
  have hs1' : (1 : ℝ) ≤ corollariesCurves_2 g := by exact_mod_cast hs1
  have hT' := inlCondition hT hgs (show H + g ≤ corollariesCurves_2 g * (1 + (H + g)) by nlinarith)
  have hprodImpl := (hBHA_2 F K t y _ _ _ _ hT' hPowEqDivLeIff).2
  rw [hDy]
  have hr1 : 1 ≤ corollariesCurves_2 (corollariesCurves_2 g) :=
    Nat.one_le_iff_ne_zero.mpr (by unfold corollariesCurves_2; positivity)
  refine inlCondition (repGt hprodImpl) ?_ ?_
  · unfold arithmeticVariants_2
    calc corollariesCurves_2 (corollariesCurves_2 g) = corollariesCurves_2 (corollariesCurves_2 g) * 1 * 1 := by ring
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul le_rfl hs1) (by omega)
  · unfold arithmeticVariants_2
    push_cast
    have hFinrankIdentity_2 : (1 : ℝ) ≤ corollariesCurves_2 (corollariesCurves_2 g) := by exact_mod_cast hr1
    set r : ℝ := ((corollariesCurves_2 (corollariesCurves_2 g) : ℕ) : ℝ)
    set s : ℝ := ((corollariesCurves_2 g : ℕ) : ℝ)
    have realInProof_43 : 0 ≤ s * H := mul_nonneg (by linarith) hH0
    have hMulEqMulNonneg_76 : 0 ≤ s * g * H := mul_nonneg (mul_nonneg (by linarith) hg0) hH0
    have key : 1 + s * (1 + (H + g)) ≤ s * (g + 2) * (1 + H) := by nlinarith
    calc r * (1 + s * (1 + (H + g))) ≤ r * (s * (g + 2) * (1 + H)) :=
          mul_le_mul_of_nonneg_left key (by linarith)
      _ = r * s * (g + 2) * (1 + H) := by ring

end Corollaries.Curves
