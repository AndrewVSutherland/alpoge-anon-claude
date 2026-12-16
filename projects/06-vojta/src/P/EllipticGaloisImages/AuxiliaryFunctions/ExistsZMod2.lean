module

public import P.EllipticGaloisImages.AuxiliaryFunctions.ExistsZModQParam2
public import P.EllipticGaloisImages.AuxiliaryFunctions.AdjugateIdentity2
public import P.EllipticGaloisImages.AuxiliaryFunctions.ContinuousOnGtMul2
public import P.EllipticGaloisImages.AuxiliaryFunctions.FinsuppMemSupport2
import P.EllipticGaloisImages.AuxiliaryFunctions.ExistsInvNeZeroLatticeIdentity

@[expose] public section

namespace LargeGaloisImage.E
open Corollaries hiding matrixZMod_3 DetModularGroupCondition finsuppSingle iccZMod_3 zModFinsuppSingle zModMatrixZMod iccZMod qParamIccZMod qParamIccZMod_2
  icc modularFormDiscriminant_3 iccZMod_2 iccZModIcc mvPowerSeriesSubring zModStdAddChar_2 mvPolynomialInProof_27 univFilter CoreMatrixZModSubringQParamData

open UpperHalfPlane Matrix Real Function.Periodic
open scoped MatrixGroups Manifold Modular

variable {p : ℕ} [Fact p.Prime] {t : ℕ × ℕ} {N₀ m₀ : ℕ} {c : matrixZMod_3 p}
  {F : CardZModCondition p → matrixZMod_2 p → ℍ → ℂ} {ψ : CardZModCondition p}

private lemma detIdentity_5 (g : SL(2, ℤ)) : (g.1.map ((↑) : ℤ → ZMod p)).det = 1 := by
  have h := ((Int.castRingHom (ZMod p)).map_det g.1).symm
  simpa using h

private lemma zModEqDet (g : SL(2, ℤ)) (hψ : ψ.subalgebraInProof t) :
    (g.1.map ((↑) : ℤ → ZMod p) * ψ).subalgebraInProof t := by
  exact hψ.idealInProof g

private lemma adjugateEqT (hψ : ψ.subalgebraInProof t) : ψ.adjugateFactorial.subalgebraInProof t := by
  exact hψ.countableLeIntermediateField

omit [Fact p.Prime] in
private lemma qParamEqExp (τ : ℍ) : ‖qParam p τ‖ = Real.exp (-2 * π * τ.im / p) := by
  rw [norm_qParam, coe_im]

private lemma iccZModNeZero (c : matrixZMod_3 p) (ψ : CardZModCondition p) (m₀ : ℕ) {τ₁ τ₂ : ℍ}
    (h : ∀ a d : ℕ, 1 ≤ a → a ≤ m₀ → 1 ≤ d → d ≤ m₀ → (d : ℝ) * τ₂.im ≠ a * τ₁.im) :
    iccZMod_3 c ψ m₀ τ₁ τ₂ ≠ 0 := by
  unfold iccZMod_3
  refine Finset.prod_ne_zero_iff.mpr fun a ha => Finset.prod_ne_zero_iff.mpr fun d hd =>
    Finset.prod_ne_zero_iff.mpr fun b _ => zpow_ne_zero _ (sub_ne_zero.mpr fun heq => ?_)
  have hn := congrArg norm heq
  rw [norm_mul, norm_pow, norm_pow, ZMod.stdAddChar_apply, Circle.norm_coe, one_mul,
    qParamEqExp, qParamEqExp, ← Real.exp_nat_mul, ← Real.exp_nat_mul, Real.exp_eq_exp] at hn
  obtain ⟨ha₁, ha₂⟩ := Finset.mem_Icc.mp ha
  obtain ⟨hd₁, hd₂⟩ := Finset.mem_Icc.mp hd
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  apply h a d ha₁ ha₂ hd₁ hd₂
  field_simp at hn
  nlinarith [Real.pi_pos]

private lemma valueNeZero_136 (c : matrixZMod_3 p) (ψ : CardZModCondition p) (m₀ N₀ : ℕ) {τ₁ τ₂ : ℍ}
    (hj : modularFormDiscriminant τ₁ ≠ modularFormDiscriminant τ₂)
    (h : ∀ a d : ℕ, 1 ≤ a → a ≤ m₀ → 1 ≤ d → d ≤ m₀ → (d : ℝ) * τ₂.im ≠ a * τ₁.im) :
    modularFormDiscriminant_3 c ψ m₀ N₀ τ₁ τ₂ ≠ 0 := by
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hS : qParamIccZMod c ψ m₀ τ₁ τ₂ ≠ 0 := by
    unfold qParamIccZMod
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (zpow_ne_zero _ (qParam_ne_zero _))
      (zpow_ne_zero _ (qParam_ne_zero _))) (iccZModNeZero c ψ m₀ h)) (Complex.exp_ne_zero _)
  unfold modularFormDiscriminant_3
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hp) (pow_ne_zero _ hS))
    (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hp) (valueNeZero_314 _ _))
      (mul_ne_zero (pow_ne_zero _ hp) (valueNeZero_314 _ _))))
    (zpow_ne_zero _ (sub_ne_zero.mpr hj))

private lemma normSqApplyMulSelfNonnegMem {τ : ℍ} (hreImpl : |τ.re| < 1 / 2) (himImpl : 1 < τ.im) : τ ∈ 𝒟ᵒ := by
  refine ⟨?_, hreImpl⟩
  rw [Complex.normSq_apply]
  have h0 : (τ : ℂ).im = τ.im := rfl
  rw [h0]
  nlinarith [mul_self_nonneg (τ : ℂ).re]

private lemma modularGroupEqOneOrNegOneOfMemFdoNe {w τ : ℍ} (hw : w ∈ 𝒟) (hτ : τ ∈ 𝒟ᵒ) (himImpl : w.im < τ.im) :
    modularFormDiscriminant w ≠ modularFormDiscriminant τ := by
  intro h
  obtain ⟨g, hg⟩ := existsInvNeZeroLatticeIdentity h.symm
  rcases ModularGroup.eq_one_or_neg_one_of_mem_fdo_mem_fd hτ (hg ▸ hw) with rfl | rfl
  · rw [one_smul] at hg
    rw [hg] at himImpl
    exact lt_irrefl _ himImpl
  · rw [ModularGroup.SL_neg_smul, one_smul] at hg
    rw [hg] at himImpl
    exact lt_irrefl _ himImpl

private lemma distEqNormAbsReLeNorm {z : ℂ} {M : ℝ} (h : dist z ((M + 1 : ℝ) * Complex.I) < 1 / 4) :
    |z.re| < 1 / 2 ∧ M < z.im := by
  rw [dist_eq_norm] at h
  have h1 := (Complex.abs_re_le_norm (z - (M + 1 : ℝ) * Complex.I)).trans_lt h
  have h2 := (Complex.abs_im_le_norm (z - (M + 1 : ℝ) * Complex.I)).trans_lt h
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im] at h1 h2
  rw [abs_lt] at h1 h2
  constructor
  · rw [abs_lt]
    constructor <;> linarith
  · linarith

private lemma isOpenIsOpenLtEq {f g : ℍ → ℂ}
    (hf : DifferentiableOn ℂ (fun z => f (ofComplex z)) {z | 0 < z.im})
    (hg : DifferentiableOn ℂ (fun z => g (ofComplex z)) {z | 0 < z.im}) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ τ : ℍ, |τ.re| < 1 / 2 → M < τ.im → f τ = g τ) (τ : ℍ) : f τ = g τ := by
  have hU : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have hz₀ : ((M + 1 : ℝ) * Complex.I) ∈ {z : ℂ | 0 < z.im} := by
    simp only [Set.mem_ofPred_eq, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    linarith
  have logHeightLeFinrank : (fun z => f (ofComplex z)) =ᶠ[nhds ((M + 1 : ℝ) * Complex.I)]
      (fun z => g (ofComplex z)) := by
    filter_upwards [Metric.ball_mem_nhds ((M + 1 : ℝ) * Complex.I) (by norm_num : (0 : ℝ) < 1 / 4)]
      with z hz
    obtain ⟨hreImpl, himImpl⟩ := distEqNormAbsReLeNorm hz
    have hz0Impl : 0 < z.im := by linarith
    rw [ofComplex_apply_of_im_pos hz0Impl]
    exact h _ hreImpl himImpl
  have heq := (hf.analyticOnNhd hU).eqOn_of_preconnected_of_eventuallyEq (hg.analyticOnNhd hU)
    (convex_halfSpace_im_gt 0).isPreconnected hz₀ logHeightLeFinrank
  have h' := heq (show (τ : ℂ) ∈ {z : ℂ | 0 < z.im} from τ.im_pos)
  simpa only [ofComplex_apply] using h'

private def zMod_61 (p : ℕ) : SL(2, ℤ) :=
  ⟨!![1, 0; (p : ℤ), 1], by simp [det_fin_two]⟩

private lemma zModEqOne_7 : (zMod_61 p).1.map ((↑) : ℤ → ZMod p) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [zMod_61]

private lemma zModStrictBound_2 (τ : ℍ) (h : 1 < τ.im) :
    (zMod_61 p • τ).im < τ.im := by
  rw [ModularGroup.im_smul_eq_div_normSq, ModularGroup.denom_apply]
  simp only [zMod_61, Fin.isValue, of_apply, cons_val', cons_val_zero, cons_val_fin_one,
    cons_val_one, Int.cast_natCast, Int.cast_one, Complex.normSq_apply, Complex.add_re,
    Complex.mul_re, Complex.natCast_re, coe_re, Complex.natCast_im, coe_im, zero_mul, sub_zero,
    Complex.one_re, Complex.add_im, Complex.mul_im, add_zero, Complex.one_im]
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have h2 : τ.im * τ.im ≤ p * τ.im * (p * τ.im) := by
    nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul hp1 hp1 zero_le_one (by linarith))
      (mul_pos τ.im_pos τ.im_pos).le]
  have hD : 1 < (p * τ.re + 1) * (p * τ.re + 1) + p * τ.im * (p * τ.im) := by
    nlinarith [mul_self_nonneg ((p : ℝ) * τ.re + 1)]
  rw [div_lt_iff₀ (by linarith)]
  nlinarith

private lemma zModEqIccZMod_2 (hF : PrimeMatrixCondition_3) (H : DetModularGroupCondition t N₀ m₀ c F)
    (ht : t ≠ 0) (hψ : ψ.subalgebraInProof t) (g : SL(2, ℤ)) {A r n : ℕ} {b : Fin r → ℍ → ℂ}
    {β : Fin r → ℕ → subringInProof_6 p} {m : CardZModCondition p → Fin r → Fin r → subringInProof_6 p}
    {R : CardZModCondition p → ℍ → ℍ → ℂ} (hn : 0 < n) (hb : ∀ i, SummableExpCondition p A (b i) fun k => β i k)
    (hR : ∀ (ψ : CardZModCondition p) τ₁ τ₂, ψ.subalgebraInProof t → n * R ψ τ₁ τ₂ = ∑ i, ∑ i', m ψ i i' * b i τ₁ * b i' τ₂)
    (hagImpl : ∀ ψ : CardZModCondition p, ψ.subalgebraInProof t → ∃ C : ℝ, ∀ τ₁ τ₂ : ℍ, C < τ₁.im * τ₂.im →
      modularFormDiscriminant τ₁ ≠ modularFormDiscriminant τ₂ → R ψ τ₁ τ₂ = modularFormDiscriminant_3 c ψ m₀ N₀ τ₁ τ₂) :
    iccZMod_2 c (g.1.map ((↑) : ℤ → ZMod p) * ψ) m₀ N₀ = iccZMod_2 c ψ m₀ N₀ := by
  have hn0Impl : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hSubalgebraEndMembership : ∀ (φ : CardZModCondition p) τ₁ τ₂, φ.subalgebraInProof t →
      R φ τ₁ τ₂ = (n : ℂ)⁻¹ * ∑ i, ∑ i', (m φ i i' : ℂ) * b i τ₁ * b i' τ₂ := by
    intro φ τ₁ τ₂ hφ
    rw [← hR φ τ₁ τ₂ hφ, inv_mul_cancel_left₀ hn0Impl]
  have algebraMapInProof_157 : ∀ i, DifferentiableOn ℂ (fun z => b i (ofComplex z)) {z | 0 < z.im} :=
    fun i => mdifferentiable_iff.mp (hb i).1
  have hL : ∀ φ : CardZModCondition p, φ.subalgebraInProof t → ∀ τ₂,
      DifferentiableOn ℂ (fun z => R φ (ofComplex z) τ₂) {z | 0 < z.im} := by
    intro φ hφ τ₂
    simp_rw [hSubalgebraEndMembership _ _ _ hφ]
    exact DifferentiableOn.const_mul (DifferentiableOn.fun_sum fun i _ =>
      DifferentiableOn.fun_sum fun i' _ => ((algebraMapInProof_157 i).const_mul _).mul_const _) _
  have hValuationEqBy : ∀ φ : CardZModCondition p, φ.subalgebraInProof t → ∀ τ₁,
      DifferentiableOn ℂ (fun z => R φ τ₁ (ofComplex z)) {z | 0 < z.im} := by
    intro φ hφ τ₁
    simp_rw [hSubalgebraEndMembership _ _ _ hφ]
    exact DifferentiableOn.const_mul (DifferentiableOn.fun_sum fun i _ =>
      DifferentiableOn.fun_sum fun i' _ => (algebraMapInProof_157 i').const_mul _) _
  have hinv : ∀ φ : CardZModCondition p, φ.subalgebraInProof t → ∀ τ₁ τ₂, R φ (zMod_61 p • τ₁) τ₂ = R φ τ₁ τ₂ := by
    intro φ hφ τ₁
    obtain ⟨C, hC⟩ := hagImpl φ hφ
    obtain ⟨Y, hY⟩ := H.existsZModQParam ht (adjugateEqT hφ) (zMod_61 p) τ₁
    obtain ⟨h', hw⟩ := ModularGroup.exists_smul_mem_fd τ₁
    refine isOpenIsOpenLtEq (hValuationEqBy φ hφ _) (hValuationEqBy φ hφ τ₁)
      (M := max (max Y 1) (max (|C| / τ₁.im) (max (|C| / (zMod_61 p • τ₁).im)
        (h' • τ₁).im))) (le_max_of_le_left (le_max_of_le_right zero_le_one)) ?_
    intro τ₂ hreImpl himImpl
    simp only [max_lt_iff] at himImpl
    obtain ⟨⟨hY', h1⟩, hcomapImpl, submoduleMatrix_8, hw'⟩ := himImpl
    have hj : modularFormDiscriminant τ₁ ≠ modularFormDiscriminant τ₂ := by
      rw [← modularFormDenomEq h' τ₁]
      exact modularGroupEqOneOrNegOneOfMemFdoNe hw (normSqApplyMulSelfNonnegMem hreImpl h1) hw'
    have hZModDistinct_4 : modularFormDiscriminant (zMod_61 p • τ₁) ≠ modularFormDiscriminant τ₂ := by
      rw [modularFormDenomEq]
      exact hj
    have hPowEqMulLeMul : C < τ₁.im * τ₂.im := by
      have := (div_lt_iff₀ τ₁.im_pos).mp hcomapImpl
      nlinarith [le_abs_self C]
    have hZModEqBy_7 : C < (zMod_61 p • τ₁).im * τ₂.im := by
      have := (div_lt_iff₀ (zMod_61 p • τ₁).im_pos).mp submoduleMatrix_8
      nlinarith [le_abs_self C]
    have e := hY τ₂ hY'
    rw [zModEqOne_7, CardZModCondition.matrixZModIdentity_9, sub_self, zpow_zero, one_mul] at e
    rw [hC _ _ hZModEqBy_7 hZModDistinct_4, hC _ _ hPowEqMulLeMul hj, H.adjugateIdentity hF hφ _ τ₂, H.adjugateIdentity hF hφ τ₁ τ₂, e]
  rw [← sub_eq_zero]
  by_contra hk
  set K := iccZMod_2 c (g.1.map ((↑) : ℤ → ZMod p) * ψ) m₀ N₀ - iccZMod_2 c ψ m₀ N₀ with hK
  have hZModIdentity_11 := zModEqDet g hψ
  let τ₂ : ℍ := UpperHalfPlane.mk (2 * Complex.I) (by simp)
  have hOfComplex_2 : τ₂.im = 2 := by
    change (2 * Complex.I).im = 2
    simp
  have hτ₂ : τ₂ ∈ 𝒟ᵒ := by
    refine normSqApplyMulSelfNonnegMem ?_ (by rw [hOfComplex_2]; norm_num)
    change |(2 * Complex.I).re| < 1 / 2
    norm_num
  obtain ⟨C₁, hC₁⟩ := hagImpl ψ hψ
  obtain ⟨C₂, hC₂⟩ := hagImpl _ hZModIdentity_11
  obtain ⟨Y, hY⟩ := H.existsZModQParam ht hψ g τ₂
  have hm₀ : (0 : ℝ) ≤ m₀ := Nat.cast_nonneg m₀
  set M : ℝ := max (max Y (2 * (m₀ + 1) + 2)) (max (|C₁| / 2) (|C₂| / (g • τ₂).im)) with hM
  have hM0Impl : 0 ≤ M := le_max_of_le_left (le_max_of_le_right (by linarith))
  have hgood : ∀ τ₁ : ℍ, |τ₁.re| < 1 / 2 → M < τ₁.im → modularFormDiscriminant τ₁ ≠ modularFormDiscriminant τ₂ ∧
      C₁ < τ₁.im * τ₂.im ∧ C₂ < τ₁.im * (g • τ₂).im ∧ Y < τ₁.im ∧ 2 * (m₀ + 1) + 2 < τ₁.im := by
    intro τ₁ hreImpl himImpl
    simp only [hM, max_lt_iff] at himImpl
    obtain ⟨⟨hY', hbig⟩, hc1, hc2Impl⟩ := himImpl
    refine ⟨Ne.symm (modularGroupEqOneOrNegOneOfMemFdoNe (ModularGroup.fdo_subset_fd hτ₂)
      (normSqApplyMulSelfNonnegMem hreImpl (by linarith)) (by rw [hOfComplex_2]; linarith)), ?_, ?_, hY', hbig⟩
    · rw [hOfComplex_2]
      have := (div_lt_iff₀ (by norm_num : (0 : ℝ) < 2)).mp hc1
      nlinarith [le_abs_self C₁]
    · have := (div_lt_iff₀ (g • τ₂).im_pos).mp hc2Impl
      nlinarith [le_abs_self C₂]
  have hreg : ∀ τ₁ : ℍ, |τ₁.re| < 1 / 2 → M < τ₁.im →
      R (g.1.map ((↑) : ℤ → ZMod p) * ψ) τ₁ (g • τ₂) = qParam p τ₁ ^ K * R ψ τ₁ τ₂ := by
    intro τ₁ hreImpl himImpl
    obtain ⟨hj, hc1, hc2Impl, hY', -⟩ := hgood τ₁ hreImpl himImpl
    have hOrderEqBy : modularFormDiscriminant τ₁ ≠ modularFormDiscriminant (g • τ₂) := by
      rw [modularFormDenomEq]
      exact hj
    rw [hC₂ _ _ hc2Impl hOrderEqBy, hC₁ _ _ hc1 hj, hY τ₁ hY']
  have hq : DifferentiableOn ℂ (fun z => qParam p (ofComplex z : ℂ) ^ K * R ψ (ofComplex z) τ₂)
      {z | 0 < z.im} := by
    refine DifferentiableOn.mul ?_ (hL ψ hψ τ₂)
    refine DifferentiableOn.congr (f := fun z => qParam p z ^ K) ?_ ?_
    · intro z _
      exact ((differentiable_qParam z).zpow (Or.inl (qParam_ne_zero z))).differentiableWithinAt
    · intro z hz
      simp only [ofComplex_apply_of_im_pos hz]
  have hallImpl := isOpenIsOpenLtEq (hL _ hZModIdentity_11 (g • τ₂)) hq hM0Impl hreg
  let τ₀ : ℍ := UpperHalfPlane.mk ((M + 3 : ℝ) * Complex.I) (by simp; linarith)
  have hAddIdentity_52 : τ₀.im = M + 3 := by
    change (((M + 3 : ℝ) : ℂ) * Complex.I).im = M + 3
    simp
  have hByIdentity_62 : |τ₀.re| < 1 / 2 := by
    change |(((M + 3 : ℝ) : ℂ) * Complex.I).re| < 1 / 2
    simp
  obtain ⟨hMulLeAdd, hc₀, -, -, hHgood⟩ := hgood τ₀ hByIdentity_62 (by rw [hAddIdentity_52]; linarith)
  have e₁ := hallImpl (zMod_61 p • τ₀)
  rw [hinv _ hZModIdentity_11, hinv _ hψ, hreg τ₀ hByIdentity_62 (by rw [hAddIdentity_52]; linarith)] at e₁
  have hNeInProof : R ψ τ₀ τ₂ ≠ 0 := by
    rw [hC₁ _ _ hc₀ hMulLeAdd]
    refine valueNeZero_136 c ψ m₀ N₀ hMulLeAdd fun a d ha₁ _ _ hd₂ heq => ?_
    rw [hOfComplex_2] at heq
    have ha : (1 : ℝ) ≤ a := by exact_mod_cast ha₁
    have hd : (d : ℝ) ≤ m₀ := by exact_mod_cast hd₂
    nlinarith [τ₀.im_pos]
  have hqe := congrArg norm (mul_right_cancel₀ hNeInProof e₁)
  rw [norm_zpow, norm_zpow, qParamEqExp, qParamEqExp,
    zpow_left_inj₀ (Real.exp_pos _).le (Real.exp_pos _).le hk, Real.exp_eq_exp] at hqe
  have hlt := zModStrictBound_2 (p := p) τ₀ (by rw [hAddIdentity_52]; linarith)
  have hp' : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  field_simp at hqe
  nlinarith [mul_lt_mul_of_pos_left hlt Real.pi_pos]

theorem DetModularGroupCondition.zModEqIccZMod (hF : PrimeMatrixCondition_3) (H : DetModularGroupCondition t N₀ m₀ c F)
    (hp : 37 ≤ p) (ht : t ≠ 0) (hψ : ψ.subalgebraInProof t) (g : SL(2, ℤ)) :
    iccZMod_2 c (g.1.map ((↑) : ℤ → ZMod p) * ψ) m₀ N₀ = iccZMod_2 c ψ m₀ N₀ := by
  classical
  obtain ⟨A, hA⟩ : ∃ A : ℕ, ∀ x : CardZModCondition p × Fin 2, (iccZModIcc x.2 c x.1 m₀ N₀).toNat ≤ A :=
    ⟨Finset.univ.sup fun x : CardZModCondition p × Fin 2 => (iccZModIcc x.2 c x.1 m₀ N₀).toNat,
      fun x => Finset.le_sup (f := fun x : CardZModCondition p × Fin 2 => (iccZModIcc x.2 c x.1 m₀ N₀).toNat)
        (Finset.mem_univ x)⟩
  have hA' : ∀ φ : CardZModCondition p, φ.subalgebraInProof t → ∀ k, iccZModIcc k c φ m₀ N₀ ≤ A := fun φ _ k =>
    (Int.self_le_toNat _).trans (Nat.cast_le.mpr (hA (φ, k)))
  obtain ⟨r, b, β, n, m, R, hn, hb, hR, hagImpl⟩ := H.finsuppMemSupport hF hp ht hA'
  exact zModEqIccZMod_2 hF H ht hψ g hn hb hR hagImpl

theorem DetModularGroupCondition.zModIdentity_82 (hF : PrimeMatrixCondition_3) (H : DetModularGroupCondition t N₀ m₀ c F)
    (hp : 37 ≤ p) (ht : t ≠ 0) (hψ : ψ.subalgebraInProof t) (g : SL(2, ℤ)) (τ₂ : ℍ) :
    ∃ Y : ℝ, ∀ τ₁ : ℍ, Y < τ₁.im →
      modularFormDiscriminant_3 c (g.1.map ((↑) : ℤ → ZMod p) * ψ) m₀ N₀ τ₁ (g • τ₂) = modularFormDiscriminant_3 c ψ m₀ N₀ τ₁ τ₂ := by
  obtain ⟨Y, hY⟩ := H.existsZModQParam ht hψ g τ₂
  refine ⟨Y, fun τ₁ hτ₁ => ?_⟩
  rw [hY τ₁ hτ₁, H.zModEqIccZMod hF hp ht hψ g, sub_self, zpow_zero, one_mul]

theorem DetModularGroupCondition.existsZMod_3 (hF : PrimeMatrixCondition_3) (H : DetModularGroupCondition t N₀ m₀ c F)
    (hp : 37 ≤ p) (ht : t ≠ 0) (hψ : ψ.subalgebraInProof t) (g : SL(2, ℤ)) (τ₁ : ℍ) :
    ∃ Y : ℝ, ∀ τ₂ : ℍ, Y < τ₂.im →
      modularFormDiscriminant_3 c ψ m₀ N₀ (g • τ₁) τ₂ = modularFormDiscriminant_3 c (ψ * g.1.map ((↑) : ℤ → ZMod p)) m₀ N₀ τ₁ τ₂ := by
  have hAevalIdentity_22 : (ψ * g.1.map ((↑) : ℤ → ZMod p)).subalgebraInProof t := by
    exact hψ.right (by simp [detIdentity_5])
  have hadj : g.1.map ((↑) : ℤ → ZMod p) * (ψ * g.1.map ((↑) : ℤ → ZMod p)).adjugateFactorial =
      ψ.adjugateFactorial := by
    rw [CardZModCondition.adjugateFactorialEqAdjugate, CardZModCondition.mulIdentity_256, mul_adjugate, detIdentity_5, one_smul, CardZModCondition.matrixZModIdentity_9]
  obtain ⟨Y, hY⟩ := H.zModIdentity_82 hF hp ht (adjugateEqT hAevalIdentity_22) g τ₁
  refine ⟨Y, fun τ₂ hτ₂ => ?_⟩
  have h := hY τ₂ hτ₂
  rw [hadj] at h
  rw [H.adjugateIdentity hF hψ, h, ← H.adjugateIdentity hF hAevalIdentity_22]

end LargeGaloisImage.E
