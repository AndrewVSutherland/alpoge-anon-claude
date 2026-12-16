import P.MilnorWoodMethod.L2SliceExtension.DensityProject

noncomputable section

namespace Arithmetic.MilnorWood.L2Extension

open Hyperbolic (SpaceContDiffAtCondition SpaceIsOpenCondition SpaceContDiffCondition SpaceIsOpenCondition_2)

namespace coordsStar

open Hyperbolic Complex
open scoped ComplexConjugate ContDiff

section Linear
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

def matrixIdentity_10 (L : E →L[ℝ] ℂ) (v : E) : ℂ := (L v - I * L (I • v)) / 2

def symDistinct (L : E →L[ℝ] ℂ) (v : E) : ℂ := (L v + I * L (I • v)) / 2

theorem addIdentity_847 (c : ℂ) (v : E) : c • v = c.re • v + c.im • (I • v) := by
  conv_lhs => rw [← Complex.re_add_im c]
  rw [add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul]

theorem comapSubmoduleIdentity_13 (L : E →L[ℝ] ℂ) (c : ℂ) (v : E) :
    L (c • v) = c.re * L v + c.im * L (I • v) := by
  rw [addIdentity_847, map_add, L.map_smul, L.map_smul, Complex.real_smul, Complex.real_smul]

theorem mulIdentity_1303 (L : E →L[ℝ] ℂ) (c : ℂ) (v : E) :
    L (I • c • v) = c.re * L (I • v) - c.im * L v := by
  rw [smul_comm I c v, comapSubmoduleIdentity_13, smul_smul, I_mul_I, neg_smul, one_smul, map_neg]
  ring

theorem matrixIdentityIdentity_28 (L : E →L[ℝ] ℂ) (c : ℂ) (v : E) : matrixIdentity_10 L (c • v) = c * matrixIdentity_10 L v := by
  unfold matrixIdentity_10
  rw [mulIdentity_1303, comapSubmoduleIdentity_13]
  have hc : c = c.re + c.im * I := (Complex.re_add_im c).symm
  linear_combination (-((L v - I * L (I • v)) / 2)) * hc + (c.im * L (I • v) / 2) * I_sq

theorem symDistinctEqConj (L : E →L[ℝ] ℂ) (c : ℂ) (v : E) : symDistinct L (c • v) = conj c * symDistinct L v := by
  unfold symDistinct
  rw [mulIdentity_1303, comapSubmoduleIdentity_13]
  have hc : conj c = c.re - c.im * I := by apply Complex.ext <;> simp
  linear_combination (-((L v + I * L (I • v)) / 2)) * hc + (c.im * L (I • v) / 2) * I_sq

theorem matrixIdentityIdentity_31 {ι : Type} (s : Finset ι) (L : E →L[ℝ] ℂ) (w : ι → E) :
    matrixIdentity_10 L (∑ i ∈ s, w i) = ∑ i ∈ s, matrixIdentity_10 L (w i) := by
  unfold matrixIdentity_10
  rw [Finset.smul_sum, map_sum, map_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]

theorem symDistinctIdentity {ι : Type} (s : Finset ι) (L : E →L[ℝ] ℂ) (w : ι → E) :
    symDistinct L (∑ i ∈ s, w i) = ∑ i ∈ s, symDistinct L (w i) := by
  unfold symDistinct
  rw [Finset.smul_sum, map_sum, map_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]

theorem fderivEqOfRealCLM (f : E → ℝ) (y : E) :
    fderiv ℝ (fun z => (f z : ℂ)) y = ofRealCLM.comp (fderiv ℝ f y) := by
  by_cases hf : DifferentiableAt ℝ f y
  · have h := (ofRealCLM.hasFDerivAt (x := f y)).comp y hf.hasFDerivAt
    have e : (⇑ofRealCLM ∘ f) = fun z => (f z : ℂ) := by funext z; simp
    rw [e] at h
    exact h.fderiv
  · have h : ¬ DifferentiableAt ℝ (fun z => (f z : ℂ)) y := by
      intro h'
      apply hf
      have h2 := reCLM.differentiableAt.comp y h'
      have e : (⇑reCLM ∘ fun z => (f z : ℂ)) = f := by funext z; simp
      rwa [e] at h2
    rw [fderiv_zero_of_not_differentiableAt h, fderiv_zero_of_not_differentiableAt hf,
      ContinuousLinearMap.comp_zero]

end Linear

variable {n : ℕ}

theorem mvPowerSeriesIdentity (v : Space n) : v = ∑ j, v j • tendstoGtAtTop_3 j := by
  ext k
  simp [tendstoGtAtTop_3, Pi.single_apply]

theorem imLmEqReLm (g : Space n → ℂ) (y v : Space n) :
    endInProof_2 g y v = ∑ j, v j * endInProof_2 g y (tendstoGtAtTop_3 j) ∧ fderivInProof_2 g y v = evalEqZero (evalLeUniv g y) v := by
  constructor
  · show matrixIdentity_10 (fderiv ℝ g y) v = ∑ j, v j * matrixIdentity_10 (fderiv ℝ g y) (tendstoGtAtTop_3 j)
    conv_lhs => rw [mvPowerSeriesIdentity v]
    rw [matrixIdentityIdentity_31]
    exact Finset.sum_congr rfl fun j _ => matrixIdentityIdentity_28 _ _ _
  · show symDistinct (fderiv ℝ g y) v = ∑ j, symDistinct (fderiv ℝ g y) (tendstoGtAtTop_3 j) * conj (v j)
    conv_lhs => rw [mvPowerSeriesIdentity v]
    rw [symDistinctIdentity]
    exact Finset.sum_congr rfl fun j _ => by rw [symDistinctEqConj, mul_comm]

theorem star (g : Space n → ℂ) (y v : Space n) :
    endInProof_2 (fun z => conj (g z)) y v = conj (fderivInProof_2 g y v) ∧
      fderivInProof_2 (fun z => conj (g z)) y v = conj (endInProof_2 g y v) := by
  have e : (fun z => conj (g z)) = ⇑conjCLE ∘ g := by funext z; simp
  have hfd : fderiv ℝ (fun z => conj (g z)) y = (conjCLE : ℂ →L[ℝ] ℂ).comp (fderiv ℝ g y) := by
    rw [e, ContinuousLinearEquiv.comp_fderiv]
  simp only [endInProof_2, fderivInProof_2, hfd, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    conjCLE_apply, map_div₀, map_add, map_sub, map_mul, conj_I, map_ofNat]
  constructor <;> ring

theorem ring (f g : Space n → ℂ) (y v : Space n) (hf : DifferentiableAt ℝ f y)
    (hg : DifferentiableAt ℝ g y) :
    endInProof_2 (fun z => f z + g z) y v = endInProof_2 f y v + endInProof_2 g y v ∧
      fderivInProof_2 (fun z => f z + g z) y v = fderivInProof_2 f y v + fderivInProof_2 g y v ∧
      endInProof_2 (fun z => f z - g z) y v = endInProof_2 f y v - endInProof_2 g y v ∧
      fderivInProof_2 (fun z => f z - g z) y v = fderivInProof_2 f y v - fderivInProof_2 g y v ∧
      endInProof_2 (fun z => f z * g z) y v = f y * endInProof_2 g y v + endInProof_2 f y v * g y ∧
      fderivInProof_2 (fun z => f z * g z) y v = f y * fderivInProof_2 g y v + fderivInProof_2 f y v * g y := by
  have ha : fderiv ℝ (fun z => f z + g z) y = fderiv ℝ f y + fderiv ℝ g y := fderiv_add hf hg
  have hs : fderiv ℝ (fun z => f z - g z) y = fderiv ℝ f y - fderiv ℝ g y := fderiv_sub hf hg
  have hm : fderiv ℝ (fun z => f z * g z) y = f y • fderiv ℝ g y + g y • fderiv ℝ f y :=
    fderiv_mul hf hg
  simp only [endInProof_2, fderivInProof_2, ha, hs, hm, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

theorem fderivIff_3 (g : Space n → ℂ) (y : Space n) :
    evalLeUniv g y = 0 ↔ ∀ v, fderiv ℝ g y (I • v) = I * fderiv ℝ g y v := by
  constructor
  · intro h v
    have h1 : fderivInProof_2 g y v = 0 := by
      rw [(imLmEqReLm g y v).2, h]
      simp [evalEqZero]
    simp only [fderivInProof_2] at h1
    linear_combination (-2 * I) * h1 + fderiv ℝ g y (I • v) * I_sq
  · intro h
    funext j
    simp only [evalLeUniv, fderivInProof_2, h, Pi.zero_apply]
    linear_combination (fderiv ℝ g y (tendstoGtAtTop_3 j) / 2) * I_sq

theorem differentiableAtGtTop (g : Space n → ℂ) (y : Space n) (hg : DifferentiableAt ℝ g y) :
    DifferentiableAt ℂ g y ↔ evalLeUniv g y = 0 := by
  rw [differentiableAt_iff_restrictScalars ℝ hg, fderivIff_3]
  constructor
  · rintro ⟨g', hg'⟩ v
    rw [← hg']
    simp only [ContinuousLinearMap.coe_restrictScalars', map_smul, smul_eq_mul]
  · intro h
    have hsmImpl : ∀ (c : ℂ) (v : Space n),
        fderiv ℝ g y (c • v) = (RingHom.id ℂ) c • fderiv ℝ g y v := by
      intro c v
      simp only [RingHom.id_apply, smul_eq_mul]
      rw [comapSubmoduleIdentity_13, h]
      have hc : c = c.re + c.im * I := (Complex.re_add_im c).symm
      linear_combination (-(fderiv ℝ g y v)) * hc
    let g' : Space n →L[ℂ] ℂ :=
      { toFun := fderiv ℝ g y
        map_add' := (fderiv ℝ g y).map_add
        map_smul' := hsmImpl
        cont := (fderiv ℝ g y).continuous }
    exact ⟨g', by ext v; rfl⟩

theorem differentialEqAevalAeval (h : ℂ → ℂ) (l : Space n → ℂ) (y v : Space n) (hh : DifferentiableAt ℝ h (l y))
    (hl : DifferentiableAt ℂ l y) :
    fderivInProof_2 (fun z => h (l z)) y v = fderivInProof_2 h (l y) 1 * conj (fderiv ℂ l y v) := by
  have logInProof_159 : DifferentiableAt ℝ l y := hl.restrictScalars ℝ
  have hc : fderiv ℝ (fun z => h (l z)) y = (fderiv ℝ h (l y)).comp (fderiv ℝ l y) :=
    fderiv_comp y hh logInProof_159
  have hr : fderiv ℝ l y = (fderiv ℂ l y).restrictScalars ℝ := hl.fderiv_restrictScalars ℝ
  have h1 : fderiv ℝ l y v = fderiv ℂ l y v := by rw [hr]; rfl
  have h2 : fderiv ℝ l y (I • v) = I * fderiv ℂ l y v := by
    rw [hr, ContinuousLinearMap.coe_restrictScalars', map_smul, smul_eq_mul]
  have h3 : fderivInProof_2 (fun z => h (l z)) y v = symDistinct (fderiv ℝ h (l y)) (fderiv ℂ l y v) := by
    simp only [fderivInProof_2, symDistinct, hc, ContinuousLinearMap.comp_apply, h1, h2, smul_eq_mul]
  have h4 := symDistinctEqConj (fderiv ℝ h (l y)) (fderiv ℂ l y v) 1
  simp only [smul_eq_mul, mul_one] at h4
  rw [h3, h4, mul_comm]
  rfl

theorem isNonarchimedeanIff (χ : ℝ → ℝ) (f : Space n → ℝ) (y v : Space n) (hf : DifferentiableAt ℝ f y)
    (hχ : DifferentiableAt ℝ χ (f y)) :
    fderivInProof_3 (fun z => χ (f z)) y v = (deriv χ (f y) : ℝ) * fderivInProof_3 f y v := by
  have hd : fderiv ℝ (fun z => χ (f z)) y = deriv χ (f y) • fderiv ℝ f y :=
    (hχ.hasDerivAt.comp_hasFDerivAt y hf.hasFDerivAt).fderiv
  simp only [fderivInProof_3, endInProof_2, fderivEqOfRealCLM, hd, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul, ofRealCLM_apply, ofReal_mul]
  ring

theorem fderivBound_13 (f : Space n → ℝ) (y v : Space n) :
    ‖fderivInProof_3 f y v‖ ≤ ‖fderiv ℝ f y‖ * ‖v‖ := by
  set D := fderiv ℝ f y
  have ha : |D v| ≤ ‖D‖ * ‖v‖ := by simpa [Real.norm_eq_abs] using D.le_opNorm v
  have hb : |D (I • v)| ≤ ‖D‖ * ‖v‖ := by
    have h := D.le_opNorm (I • v)
    rwa [norm_smul, Complex.norm_I, one_mul, Real.norm_eq_abs] at h
  have e : fderivInProof_3 f y v = ((D v : ℂ) - I * (D (I • v) : ℂ)) / 2 := by
    simp only [fderivInProof_3, endInProof_2, fderivEqOfRealCLM, ContinuousLinearMap.comp_apply, ofRealCLM_apply, D]
  rw [e, norm_div]
  have h2 : ‖(2 : ℂ)‖ = 2 := by simp
  rw [h2]
  have h3 : ‖(D v : ℂ) - I * (D (I • v) : ℂ)‖ ≤ |D v| + |D (I • v)| := by
    refine (norm_sub_le _ _).trans (le_of_eq ?_)
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs]
  linarith

theorem normLeDetIdentity_11 (v a : Space n) : ‖evalEqZero v a‖ ^ 2 ≤ detIdentity v * detIdentity a := by
  unfold evalEqZero detIdentity
  have h1 : ‖∑ j, v j * conj (a j)‖ ≤ ∑ j, ‖v j‖ * ‖a j‖ :=
    (norm_sum_le _ _).trans
      (le_of_eq (Finset.sum_congr rfl fun j _ => by rw [norm_mul, Complex.norm_conj]))
  calc ‖∑ j, v j * conj (a j)‖ ^ 2 ≤ (∑ j, ‖v j‖ * ‖a j‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ _ := Finset.sum_mul_sq_le_sq_mul_sq _ _ _

theorem normLeDetIdentity_9 (v : Space n) : ‖v‖ ^ 2 ≤ detIdentity v := by
  have hs : 0 ≤ detIdentity v := Finset.sum_nonneg fun j _ => by positivity
  have h : ‖v‖ ≤ Real.sqrt (detIdentity v) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun j => ?_
    refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
    exact Finset.single_le_sum (f := fun i => ‖v i‖ ^ 2) (fun i _ => by positivity)
      (Finset.mem_univ j)
  calc ‖v‖ ^ 2 ≤ Real.sqrt (detIdentity v) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    _ = detIdentity v := Real.sq_sqrt hs

theorem detIdentityLeNorm_2 (v : Space n) : detIdentity v ≤ n * ‖v‖ ^ 2 := by
  calc detIdentity v = ∑ j, ‖v j‖ ^ 2 := rfl
    _ ≤ ∑ _j : Fin n, ‖v‖ ^ 2 :=
        Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm v j) 2
    _ = n * ‖v‖ ^ 2 := by simp

theorem algebraMapLocalization (g : Space n → ℂ) (y v : Space n) (hg : ContDiffAt ℝ ∞ g y) :
    ContDiffAt ℝ ∞ (fun z => endInProof_2 g z v) y ∧ ContDiffAt ℝ ∞ (fun z => fderivInProof_2 g z v) y := by
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ g) y := hg.fderiv_right (m := ∞) (by simp)
  have h1 : ContDiffAt ℝ ∞ (fun z => fderiv ℝ g z v) y := hd.clm_apply contDiffAt_const
  have h2 : ContDiffAt ℝ ∞ (fun z => fderiv ℝ g z (I • v)) y := hd.clm_apply contDiffAt_const
  exact ⟨(h1.sub (contDiffAt_const.mul h2)).div_const 2,
    (h1.add (contDiffAt_const.mul h2)).div_const 2⟩

end coordsStar

theorem coordsStar : CoordsSpaceFderivMemLpData where
  coords := fun _ g y v => coordsStar.imLmEqReLm g y v
  star := fun _ g y v => coordsStar.star g y v
  ring := fun _ f g y v hf hg => coordsStar.ring f g y v hf hg
  differentiableAtGtTop := fun _ g y hg => coordsStar.differentiableAtGtTop g y hg
  chain := fun _ h l y v hh hl => coordsStar.differentialEqAevalAeval h l y v hh hl
  real := fun _ χ f y v hf hχ => coordsStar.isNonarchimedeanIff χ f y v hf hχ
  bound := fun _ f y v a => ⟨coordsStar.fderivBound_13 f y v, coordsStar.normLeDetIdentity_11 v a,
    coordsStar.normLeDetIdentity_9 v, coordsStar.detIdentityLeNorm_2 v⟩
  smooth := fun _ g y v hg => coordsStar.algebraMapLocalization g y v hg

end Arithmetic.MilnorWood.L2Extension
