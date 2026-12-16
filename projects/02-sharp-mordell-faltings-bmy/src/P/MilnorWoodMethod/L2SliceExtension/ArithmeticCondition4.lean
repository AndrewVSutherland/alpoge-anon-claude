import P.MilnorWoodMethod.L2SliceExtension.DensityProject

noncomputable section

namespace Arithmetic.MilnorWood.L2Extension

open Hyperbolic (SpaceContDiffAtCondition SpaceIsOpenCondition SpaceContDiffCondition SpaceIsOpenCondition_2)

namespace arithmeticCondition_90

open Set Filter Topology Metric
open scoped ContDiff ComplexConjugate
open Hyperbolic (Space detIdentity fderivInProof)

theorem matrixInProof_189 {M c ε u K : ℝ} (hM : 0 < M) (hc : 0 < c) (hε : 0 < ε) (hu0 : 0 ≤ u)
    (hK : M ^ 3 / (c * ε ^ 2) ≤ K) : M * u ≤ c * K * u ^ 3 + ε := by
  have hK' : M ^ 3 / ε ^ 2 ≤ c * K := by
    rw [div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ (by positivity)] at hK
    nlinarith
  have hu3 : 0 ≤ u ^ 3 := by positivity
  by_cases h : M * u ≤ ε
  · have : 0 ≤ c * K * u ^ 3 := le_trans (mul_nonneg (by positivity) hu3)
      (mul_le_mul_of_nonneg_right hK' hu3)
    linarith
  · replace h := not_le.mp h
    have h2 : ε ^ 2 ≤ (M * u) ^ 2 := by nlinarith
    have h3 : M * u ≤ M ^ 3 / ε ^ 2 * u ^ 3 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      have : M * u * ε ^ 2 ≤ M * u * (M * u) ^ 2 :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      nlinarith [this]
    have h4 : M ^ 3 / ε ^ 2 * u ^ 3 ≤ c * K * u ^ 3 := mul_le_mul_of_nonneg_right hK' hu3
    linarith

theorem fderivLeDetIdentity (evalEqPow : SchemeBranchSmoothCurveIntegralData) {n : ℕ} (θ τ : Space n → ℝ) (y v : Space n) (P : ℝ)
    (hθ : ContDiffAt ℝ 2 θ y) (hτ : ContDiffAt ℝ 2 τ y) (hValuePos_26 : 0 ≤ θ y) (hOneLeExp : θ y ≤ 1)
    (hP : 1 ≤ P) (inlInProof_57 : 0 ≤ τ y) (hPBound_7 : τ y ≤ P)
    (hFderivLeP_2 : ‖fderiv ℝ θ y‖ ≤ P) (fderivInProof_25 : ‖fderiv ℝ (fderiv ℝ θ) y‖ ≤ P)
    (hFderivLeP : ‖fderiv ℝ τ y‖ ≤ P) (fderivInProof_24 : ‖fderiv ℝ (fderiv ℝ τ) y‖ ≤ P) :
    fderivInProof (fun z => θ z ^ 3 * τ z) y v ≤ 16 * P ^ 3 * θ y * detIdentity v := by
  have hχ : ContDiffAt ℝ 2 (fun t : ℝ => t ^ 3) (θ y) :=
    (by fun_prop : ContDiff ℝ 2 (fun t : ℝ => t ^ 3)).contDiffAt
  have hd1Impl : deriv (fun t : ℝ => t ^ 3) = fun t => 3 * t ^ 2 := by
    funext t; simp
  have hd2Impl : deriv (deriv (fun t : ℝ => t ^ 3)) (θ y) = 6 * θ y := by
    rw [hd1Impl]; simp; ring
  have hPowEqPowMul_2 : ContDiffAt ℝ 2 (fun z => θ z ^ 3) y := hθ.pow 3
  have hprodImpl := (evalEqPow.second.spaceContDiffAt n (fun z => θ z ^ 3) τ 0 y v hPowEqPowMul_2 hτ).2.2.2.2
  have toIntegerInProof : fderivInProof (fun z => θ z ^ 3) y v =
      3 * θ y ^ 2 * fderivInProof θ y v + 6 * θ y * ‖fderivInProof_3 θ y v‖ ^ 2 := by
    have := evalEqPow.fderivInProof.2.2.1 (Space n) (fun t : ℝ => t ^ 3) θ y v hθ hχ
    rw [hd2Impl, hd1Impl] at this
    exact this
  have hr : fderivInProof_3 (fun z => θ z ^ 3) y v = ((3 * θ y ^ 2 : ℝ) : ℂ) * fderivInProof_3 θ y v := by
    have := evalEqPow.first.real n (fun t : ℝ => t ^ 3) θ y v (hθ.differentiableAt (by simp))
      (hχ.differentiableAt (by simp))
    rw [hd1Impl] at this
    exact this
  rw [toIntegerInProof, hr] at hprodImpl
  rw [hprodImpl]
  have hSecondIdentity_2 := (evalEqPow.second.spaceInProof_2 n θ θ y v).1
  have hRenameInl_3 := (evalEqPow.second.spaceInProof_2 n τ τ y v).1
  have hBoundIdentity := (evalEqPow.first.bound n θ y v v).1
  have hLogBound_67 := (evalEqPow.first.bound n τ y v v).1
  have hN := (evalEqPow.first.bound n θ y v v).2.2.1
  have hreImpl : (((3 * θ y ^ 2 : ℝ) : ℂ) * fderivInProof_3 θ y v * conj (fderivInProof_3 τ y v)).re ≤
      3 * θ y ^ 2 * (‖fderivInProof_3 θ y v‖ * ‖fderivInProof_3 τ y v‖) := by
    refine (Complex.re_le_norm _).trans (le_of_eq ?_)
    rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
    ring
  set a := θ y
  set T := τ y
  set s := ‖v‖
  set X := ‖fderivInProof_3 θ y v‖
  set Y := ‖fderivInProof_3 τ y v‖
  have hs : 0 ≤ s := norm_nonneg _
  have hClosedBallMembership : 0 ≤ X := norm_nonneg _
  have hY0Impl : 0 ≤ Y := norm_nonneg _
  clear_value a T s X Y
  have hP0 : 0 ≤ P := by linarith
  have polynomialInProof_119 : X ≤ P * s := hBoundIdentity.trans (mul_le_mul_of_nonneg_right hFderivLeP_2 hs)
  have hYBound : Y ≤ P * s := hLogBound_67.trans (mul_le_mul_of_nonneg_right hFderivLeP hs)
  have hFderivEqMulLeMulOfNonnegRight : |fderivInProof θ y v| ≤ P * s ^ 2 := hSecondIdentity_2.trans (mul_le_mul_of_nonneg_right fderivInProof_25 (by positivity))
  have hFderivEqMulLeMulOfNonnegRight_2 : |fderivInProof τ y v| ≤ P * s ^ 2 := hRenameInl_3.trans (mul_le_mul_of_nonneg_right fderivInProof_24 (by positivity))
  have ha3Impl : a ^ 3 ≤ a := by nlinarith [mul_nonneg hValuePos_26 hValuePos_26]
  have ha2Impl : a ^ 2 ≤ a := by nlinarith
  have hPs : 0 ≤ P * s ^ 2 := by positivity
  have t1 : a ^ 3 * fderivInProof τ y v ≤ a * (P * s ^ 2) :=
    (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hFderivEqMulLeMulOfNonnegRight_2) (by positivity)).trans
      (mul_le_mul_of_nonneg_right ha3Impl hPs)
  have hLogBound_47 : fderivInProof θ y v * T ≤ P * s ^ 2 * P :=
    (mul_le_mul_of_nonneg_right ((le_abs_self _).trans hFderivEqMulLeMulOfNonnegRight) inlInProof_57).trans
      (mul_le_mul_of_nonneg_left hPBound_7 hPs)
  have t2 : 3 * a ^ 2 * fderivInProof θ y v * T ≤ a * (3 * P ^ 2 * s ^ 2) := by
    have h := mul_le_mul_of_nonneg_left hLogBound_47 (by positivity : (0 : ℝ) ≤ 3 * a ^ 2)
    have h' : 3 * a ^ 2 * (P * s ^ 2 * P) ≤ 3 * a * (P * s ^ 2 * P) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    calc 3 * a ^ 2 * fderivInProof θ y v * T = 3 * a ^ 2 * (fderivInProof θ y v * T) := by ring
      _ ≤ 3 * a ^ 2 * (P * s ^ 2 * P) := h
      _ ≤ 3 * a * (P * s ^ 2 * P) := h'
      _ = a * (3 * P ^ 2 * s ^ 2) := by ring
  have hX2 : X ^ 2 ≤ (P * s) ^ 2 := pow_le_pow_left₀ hClosedBallMembership polynomialInProof_119 2
  have t3Impl : 6 * a * X ^ 2 * T ≤ a * (6 * P ^ 3 * s ^ 2) := by
    have h := mul_le_mul hX2 hPBound_7 inlInProof_57 (by positivity)
    have h' := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ 6 * a)
    calc 6 * a * X ^ 2 * T = 6 * a * (X ^ 2 * T) := by ring
      _ ≤ 6 * a * ((P * s) ^ 2 * P) := h'
      _ = a * (6 * P ^ 3 * s ^ 2) := by ring
  have hXY : X * Y ≤ (P * s) * (P * s) := mul_le_mul polynomialInProof_119 hYBound hY0Impl (by positivity)
  have univPiFinset : 2 * (3 * a ^ 2 * (X * Y)) ≤ a * (6 * P ^ 2 * s ^ 2) := by
    have h := mul_le_mul_of_nonneg_left hXY (by positivity : (0 : ℝ) ≤ 6 * a ^ 2)
    have h' : 6 * a ^ 2 * ((P * s) * (P * s)) ≤ 6 * a * ((P * s) * (P * s)) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    calc 2 * (3 * a ^ 2 * (X * Y)) = 6 * a ^ 2 * (X * Y) := by ring
      _ ≤ 6 * a ^ 2 * ((P * s) * (P * s)) := h
      _ ≤ 6 * a * ((P * s) * (P * s)) := h'
      _ = a * (6 * P ^ 2 * s ^ 2) := by ring
  have hsum : a ^ 3 * fderivInProof τ y v + (3 * a ^ 2 * fderivInProof θ y v + 6 * a * X ^ 2) * T +
      2 * (((3 * a ^ 2 : ℝ) : ℂ) * fderivInProof_3 θ y v * conj (fderivInProof_3 τ y v)).re ≤
      a * s ^ 2 * (P + 3 * P ^ 2 + 6 * P ^ 3 + 6 * P ^ 2) := by
    have hexpImpl : a ^ 3 * fderivInProof τ y v + (3 * a ^ 2 * fderivInProof θ y v + 6 * a * X ^ 2) * T +
        2 * (((3 * a ^ 2 : ℝ) : ℂ) * fderivInProof_3 θ y v * conj (fderivInProof_3 τ y v)).re =
        a ^ 3 * fderivInProof τ y v + 3 * a ^ 2 * fderivInProof θ y v * T + 6 * a * X ^ 2 * T +
        2 * (((3 * a ^ 2 : ℝ) : ℂ) * fderivInProof_3 θ y v * conj (fderivInProof_3 τ y v)).re := by ring
    have hWithZeroIdentity_2 : a * s ^ 2 * (P + 3 * P ^ 2 + 6 * P ^ 3 + 6 * P ^ 2) = a * (P * s ^ 2) +
        a * (3 * P ^ 2 * s ^ 2) + a * (6 * P ^ 3 * s ^ 2) + a * (6 * P ^ 2 * s ^ 2) := by ring
    rw [hexpImpl, hWithZeroIdentity_2]
    linarith [t1, t2, t3Impl, univPiFinset, hreImpl]
  have hP2 : P ^ 2 ≤ P ^ 3 := by nlinarith
  have hP1 : P ≤ P ^ 3 := by nlinarith
  have hfin : a * s ^ 2 * (P + 3 * P ^ 2 + 6 * P ^ 3 + 6 * P ^ 2) ≤ 16 * P ^ 3 * a * detIdentity v := by
    have h1 : P + 3 * P ^ 2 + 6 * P ^ 3 + 6 * P ^ 2 ≤ 16 * P ^ 3 := by linarith
    have h2 : a * s ^ 2 * (P + 3 * P ^ 2 + 6 * P ^ 3 + 6 * P ^ 2) ≤ a * s ^ 2 * (16 * P ^ 3) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : a * s ^ 2 * (16 * P ^ 3) ≤ a * detIdentity v * (16 * P ^ 3) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN hValuePos_26) (by positivity)
    calc a * s ^ 2 * (P + 3 * P ^ 2 + 6 * P ^ 3 + 6 * P ^ 2) ≤ a * s ^ 2 * (16 * P ^ 3) := h2
      _ ≤ a * detIdentity v * (16 * P ^ 3) := h3
      _ = 16 * P ^ 3 * a * detIdentity v := by ring
  have : a ^ 3 * fderivInProof τ y v + (3 * a ^ 2 * fderivInProof θ y v + 6 * a * X ^ 2) * T +
      2 * (((3 * a ^ 2 : ℝ) : ℂ) * fderivInProof_3 θ y v * conj (fderivInProof_3 τ y v)).re ≤ 16 * P ^ 3 * a * detIdentity v :=
    hsum.trans hfin
  exact this

theorem rangeEqIdeal : ArithmeticCondition_342 := by
  intro evalEqPow maxMin_6 n B Q τ hB hQ hQLeB hτ hpos
  obtain ⟨G, padicAlgCl_21, hG, hMvPolynomialIdentity_14, hCoeffMemSubring, branchInProof_26, hκs, hPowIdentity_376, hHbasisApplyFinrankBound, hMaxMin_2⟩ := maxMin_6 n B Q hB hQ hQLeB
  have isOpenInProof_33 : IsOpen B := hB.1
  obtain ⟨δ, hδ, hAlgebraMapEqAeval_3⟩ := hCoeffMemSubring.exists_cthickening_subset_open isOpenInProof_33 branchInProof_26
  obtain ⟨θ, hθs, hToNNRealEqNNReal, hExistsContDiffSupportEqEqOneIff, hOneLeExp⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤)
    (Metric.isOpen_thickening (δ := δ / 2) (E := closure G)) isClosed_closure
    (Metric.self_subset_thickening (half_pos hδ) _)
  set W := Metric.thickening δ (closure G) with hWdef
  have hAlgebraMapEqIntermediateField_2 : tsupport θ ⊆ W := by
    rw [tsupport, hExistsContDiffSupportEqEqOneIff]
    exact (Metric.closure_thickening_subset_cthickening _ _).trans
      (Metric.cthickening_subset_thickening' hδ (by linarith) _)
  have hWcImpl : IsCompact (closure W) :=
    (hCoeffMemSubring.cthickening (r := δ)).of_isClosed_subset isClosed_closure
      (Metric.closure_thickening_subset_cthickening _ _)
  have supportCoeff_38 : closure W ⊆ B := (Metric.closure_thickening_subset_cthickening _ _).trans hAlgebraMapEqAeval_3
  have hSubsetClosureIdentity : W ⊆ B := subset_closure.trans supportCoeff_38
  have hAevalNeZero_5 : G ⊆ W := subset_closure.trans (Metric.self_subset_thickening hδ _)
  have hClosureThickeningSubsetCthickening_3 : ∀ y, 0 ≤ θ y ∧ θ y ≤ 1 := fun y => hToNNRealEqNNReal ⟨y, rfl⟩
  have hClosureThickeningSubsetCthickening : ∀ y, y ∉ B → θ y = 0 := fun y hy =>
    image_eq_zero_of_notMem_tsupport (fun h => hy (hSubsetClosureIdentity (hAlgebraMapEqIntermediateField_2 h)))
  set τ' : Space n → ℝ := fun z => θ z ^ 3 * τ z with matrixInProof_983
  have hTsupportEqBy_3 : tsupport τ' ⊆ W := by
    refine (tsupport_mul_subset_left).trans (Set.Subset.trans ?_ hAlgebraMapEqIntermediateField_2)
    refine closure_mono fun x hx => ?_
    rw [Function.mem_support] at hx ⊢
    intro h0
    apply hx
    simp [h0]
  have hContDiffEqBy_3 : ContDiff ℝ ∞ τ' := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ B
    · exact (hθs.contDiffAt.pow 3).mul (hτ.contDiffAt (isOpenInProof_33.mem_nhds hy))
    · have hy' : y ∉ tsupport τ' := fun h => hy (hSubsetClosureIdentity (hTsupportEqBy_3 h))
      exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hy')
  have hByIdentity_395 : ∀ y, 0 ≤ τ' y := by
    intro y
    by_cases hy : y ∈ B
    · exact mul_nonneg (pow_nonneg (hClosureThickeningSubsetCthickening_3 y).1 3) (hpos y hy).le
    · simp [τ', hClosureThickeningSubsetCthickening y hy]
  have hClosureThickeningSubsetCthickening_2 : GenColCondition W τ' :=
    ⟨hContDiffEqBy_3, hWcImpl.of_isClosed_subset (isClosed_tsupport _) (hTsupportEqBy_3.trans subset_closure),
      hTsupportEqBy_3, hByIdentity_395⟩
  have hEqImpl : EqOn τ' τ G := by
    intro y hy
    have : θ y = 1 := (hOneLeExp y).mp (subset_closure hy)
    simp [τ', this]
  have htop1 : (1 : WithTop ℕ∞) ≤ ∞ := by simp
  have hIntermediateFieldEqTop_8 : (1 : WithTop ℕ∞) + 1 ≤ ∞ := by simp
  obtain ⟨C1, hcomapImpl⟩ := hWcImpl.exists_bound_of_continuousOn
    ((hτ.continuousOn_fderiv_of_isOpen isOpenInProof_33 htop1).mono supportCoeff_38)
  obtain ⟨C2Impl, submoduleMatrix_8⟩ := hWcImpl.exists_bound_of_continuousOn
    (((hτ.fderiv_of_isOpen isOpenInProof_33 hIntermediateFieldEqTop_8).continuousOn_fderiv_of_isOpen isOpenInProof_33 le_rfl).mono supportCoeff_38)
  obtain ⟨fEqFinrank, hC3⟩ := hWcImpl.exists_bound_of_continuousOn (hτ.continuousOn.mono supportCoeff_38)
  obtain ⟨logHeightDistinct, submoduleMatrix_21⟩ := hWcImpl.exists_bound_of_continuousOn
    (hθs.continuous_fderiv (by simp)).continuousOn
  obtain ⟨matrixLeSubmodule, submoduleMatrix_28⟩ := hWcImpl.exists_bound_of_continuousOn
    ((hθs.fderiv_right hIntermediateFieldEqTop_8).continuous_fderiv (by simp)).continuousOn
  obtain ⟨evalNeEvalEval, toAffineInProof_5⟩ := hWcImpl.exists_bound_of_continuousOn
    ((hτ.continuousOn.mono supportCoeff_38).inv₀ fun y hy => (hpos y (supportCoeff_38 hy)).ne')
  set P : ℝ := |C1| + |C2Impl| + |fEqFinrank| + |logHeightDistinct| + |matrixLeSubmodule| + 1 with hPdef
  have hPs := abs_nonneg C1; have := abs_nonneg C2Impl; have := abs_nonneg fEqFinrank
  have := abs_nonneg logHeightDistinct; have := abs_nonneg matrixLeSubmodule
  have hP1 : 1 ≤ P := by linarith
  clear_value P
  set D : ℝ := |evalNeEvalEval| + 1 with denInProof_12
  have hD : 0 < D := by positivity
  clear_value D
  have hCardLeG : ∀ y ∈ closure W, D⁻¹ ≤ τ y := by
    intro y hy
    have h6Impl := toAffineInProof_5 y hy
    have intermediateFieldAdjoin_54 := hpos y (supportCoeff_38 hy)
    rw [Pi.inv_apply, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr intermediateFieldAdjoin_54)] at h6Impl
    exact (inv_le_comm₀ intermediateFieldAdjoin_54 hD).mp (h6Impl.trans (by linarith [le_abs_self evalNeEvalEval]))
  refine ⟨G, W, τ', hG, Metric.isOpen_thickening, hMvPolynomialIdentity_14, hAevalNeZero_5, hWcImpl, supportCoeff_38, hClosureThickeningSubsetCthickening_2, hEqImpl, ?_⟩
  intro ε hε
  set M : ℝ := 16 * P ^ 3 with hMdefImpl
  have hM : 0 < M := by positivity
  clear_value M
  set K : ℝ := M ^ 3 / (D⁻¹ * ε ^ 2) + |Real.log ε| with hLogIdentity_4
  have hK0 : 0 ≤ K := by positivity
  have hLogEqBy_48 : |Real.log ε| ≤ K := by
    have : 0 ≤ M ^ 3 / (D⁻¹ * ε ^ 2) := by positivity
    linarith
  have hKM : M ^ 3 / (D⁻¹ * ε ^ 2) ≤ K := by
    have := abs_nonneg (Real.log ε)
    linarith
  clear_value K
  have hContDiffAtIdentity_17 : ∀ y ∈ B, ContDiffAt ℝ 2 padicAlgCl_21 y := fun y hy =>
    (hκs.contDiffAt (isOpenInProof_33.mem_nhds hy)).of_le (by simp)
  have hFderivIdentity_19 : ∀ y ∈ B, ∀ v, fderivInProof (fun z => K * padicAlgCl_21 z) y v = K * fderivInProof padicAlgCl_21 y v := fun y hy v =>
    (evalEqPow.second.spaceContDiffAt n padicAlgCl_21 padicAlgCl_21 K y v (hContDiffAtIdentity_17 y hy) (hContDiffAtIdentity_17 y hy)).2.2.1
  refine ⟨fun z => K * padicAlgCl_21 z, contDiffOn_const.mul hκs, fun y hy => by simp [hPowIdentity_376 y hy],
    fun y hy => ⟨mul_nonneg hK0 (hHbasisApplyFinrankBound y hy).1, fun v => ?_⟩, fun y hy => ⟨?_, fun v => ?_⟩⟩
  · rw [hFderivIdentity_19 y hy v]; exact mul_nonneg hK0 ((hHbasisApplyFinrankBound y hy).2 v)
  · have hyBImpl : y ∈ B \ G := ⟨hSubsetClosureIdentity hy.1, hy.2⟩
    have h1 := (hMaxMin_2 y hyBImpl).1
    have : -(K * padicAlgCl_21 y) ≤ Real.log ε := by
      have : K * 1 ≤ K * padicAlgCl_21 y := mul_le_mul_of_nonneg_left h1 hK0
      have : -|Real.log ε| ≤ Real.log ε := neg_abs_le _
      linarith
    calc Real.exp (-(K * padicAlgCl_21 y)) ≤ Real.exp (Real.log ε) := Real.exp_le_exp.mpr this
      _ = ε := Real.exp_log hε
  · have hyBImpl : y ∈ B := hSubsetClosureIdentity hy.1
    have hyWImpl : y ∈ closure W := subset_closure hy.1
    have hPolynomialEqZero_3 : ContDiffAt ℝ 2 θ y := hθs.contDiffAt.of_le (by simp)
    have hContDiffAtIdentity_14 : ContDiffAt ℝ 2 τ y :=
      (hτ.contDiffAt (isOpenInProof_33.mem_nhds hyBImpl)).of_le (by simp)
    have hT := hC3 y hyWImpl
    rw [Real.norm_eq_abs] at hT
    have hbound := fderivLeDetIdentity evalEqPow θ τ y v P hPolynomialEqZero_3 hContDiffAtIdentity_14 (hClosureThickeningSubsetCthickening_3 y).1 (hClosureThickeningSubsetCthickening_3 y).2 hP1
      (hpos y hyBImpl).le (by linarith [le_abs_self (τ y), le_abs_self fEqFinrank])
      (by linarith [submoduleMatrix_21 y hyWImpl, le_abs_self logHeightDistinct]) (by linarith [submoduleMatrix_28 y hyWImpl, le_abs_self matrixLeSubmodule])
      (by linarith [hcomapImpl y hyWImpl, le_abs_self C1]) (by linarith [submoduleMatrix_8 y hyWImpl, le_abs_self C2Impl])
    have hN : 0 ≤ detIdentity v := le_trans (sq_nonneg _) (evalEqPow.first.bound n θ y v v).2.2.1
    have hscImpl := matrixInProof_189 (u := θ y) (K := K) hM (inv_pos.mpr hD) hε (hClosureThickeningSubsetCthickening_3 y).1
      hKM
    have hlv := (hMaxMin_2 y ⟨hyBImpl, hy.2⟩).2 v
    rw [hFderivIdentity_19 y hyBImpl v]
    have e1 : D⁻¹ * K * θ y ^ 3 * detIdentity v ≤ τ' y * (K * fderivInProof padicAlgCl_21 y v) := by
      have h := mul_le_mul (hCardLeG y hyWImpl) hlv hN (hpos y hyBImpl).le
      have h' := mul_le_mul_of_nonneg_left h (mul_nonneg hK0 (pow_nonneg (hClosureThickeningSubsetCthickening_3 y).1 3))
      simp only [τ']
      nlinarith [h']
    have e2 := mul_le_mul_of_nonneg_right hscImpl hN
    have : fderivInProof τ' y v ≤ M * θ y * detIdentity v := by
      simpa [hMdefImpl] using hbound
    nlinarith [e1, e2, this]

end arithmeticCondition_90

theorem arithmeticCondition_90 : ArithmeticCondition_342 := arithmeticCondition_90.rangeEqIdeal

end Arithmetic.MilnorWood.L2Extension
