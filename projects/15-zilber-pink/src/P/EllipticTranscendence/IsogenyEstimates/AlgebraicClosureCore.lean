import Mathlib
import P.EllipticTranscendence.IsogenyEstimates.AffineHeight
import P.EllipticTranscendence.IsogenyEstimates.RatFuncDenom
import P.EllipticTranscendence.IsogenyEstimates.TaylorExpansion
import P.EllipticTranscendence.IsogenyEstimates.RatFuncToAffine
import P.EllipticTranscendence.IsogenyEstimates.AddValuationWithTop
import P.EllipticTranscendence.IsogenyEstimates.Frame
import P.EllipticTranscendence.IsogenyEstimates.FinrankFinrankPos
import P.EllipticTranscendence.IsogenyEstimates.TwoTorsionPolynomialWeierstrass
import P.EllipticTranscendence.IsogenyEstimates.Subfield
import P.EllipticTranscendence.IsogenyEstimates.NumberFieldAlgebraicNumbersCondition

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

namespace IsogenyEstimates.F.CoeIsUnitTheory

open IsogenyEstimates IsogenyEstimates.F Polynomial WeierstrassCurve.Affine

section Frames

variable {K : Type} [Field K] [CharZero K] {W : WeierstrassCurve K}

theorem subNeZero (fr : Frame W) : fr.e 1 - fr.e 0 ≠ 0 :=
  sub_ne_zero.2 (fun h => by have := fr.inj h; simp at this)

theorem subNeZero_2 (fr : Frame W) : fr.e 2 - fr.e 0 ≠ 0 :=
  sub_ne_zero.2 (fun h => by have := fr.inj h; simp at this)

theorem e21 (fr : Frame W) : fr.e 2 - fr.e 1 ≠ 0 :=
  sub_ne_zero.2 (fun h => by have := fr.inj h; simp at this)

theorem lamNeZero_3 (fr : Frame W) : fr.lam ≠ 0 := div_ne_zero (subNeZero_2 fr) (subNeZero fr)

theorem lamNeOne (fr : Frame W) : fr.lam ≠ 1 := by
  intro h
  have h1 := subNeZero fr
  have h2 := e21 fr
  unfold Frame.lam at h
  rw [div_eq_one_iff_eq h1] at h
  exact h2 (by linear_combination h)

theorem algebraMapEqZero_3 (fr : Frame W) (i : Fin 3) :
    4 * fr.e i ^ 3 + (algebraMap K (AlgebraicClosure K)) W.b₂ * fr.e i ^ 2 + 2 * (algebraMap K (AlgebraicClosure K)) W.b₄ * fr.e i + (algebraMap K (AlgebraicClosure K)) W.b₆ = 0 := by
  have := fr.root i
  simp only [Cubic.toPoly, WeierstrassCurve.twoTorsionPolynomial, map_add, map_mul, map_pow, aeval_C, aeval_X,
    map_ofNat] at this
  exact this

theorem algebraMapIdentity_208 (fr : Frame W) :
    (algebraMap K (AlgebraicClosure K)) W.b₂ = -4 * (fr.e 0 + fr.e 1 + fr.e 2) ∧
    2 * (algebraMap K (AlgebraicClosure K)) W.b₄ = 4 * (fr.e 0 * fr.e 1 + fr.e 0 * fr.e 2 + fr.e 1 * fr.e 2) ∧
    (algebraMap K (AlgebraicClosure K)) W.b₆ = -4 * (fr.e 0 * fr.e 1 * fr.e 2) := by
  have tendstoGtAtTop := algebraMapEqZero_3 fr 0
  have r1 := algebraMapEqZero_3 fr 1
  have r2 := algebraMapEqZero_3 fr 2
  have h10Impl : fr.e 1 - fr.e 0 ≠ 0 := sub_ne_zero.2 (fun h => by have := fr.inj h; simp at this)
  have memComplSingletonIff : fr.e 2 - fr.e 0 ≠ 0 := sub_ne_zero.2 (fun h => by have := fr.inj h; simp at this)
  have h21 : fr.e 2 - fr.e 1 ≠ 0 := sub_ne_zero.2 (fun h => by have := fr.inj h; simp at this)
  have hAlgebraMapAlgebraicClosure : 4 * (fr.e 1 ^ 2 + fr.e 1 * fr.e 0 + fr.e 0 ^ 2) + (algebraMap K (AlgebraicClosure K)) W.b₂ * (fr.e 1 + fr.e 0) + 2 * (algebraMap K (AlgebraicClosure K)) W.b₄ = 0 :=
    mul_left_cancel₀ h10Impl (by linear_combination r1 - tendstoGtAtTop)
  have hAlgebraMapAlgebraicClosure_2 : 4 * (fr.e 2 ^ 2 + fr.e 2 * fr.e 0 + fr.e 0 ^ 2) + (algebraMap K (AlgebraicClosure K)) W.b₂ * (fr.e 2 + fr.e 0) + 2 * (algebraMap K (AlgebraicClosure K)) W.b₄ = 0 :=
    mul_left_cancel₀ memComplSingletonIff (by linear_combination r2 - tendstoGtAtTop)
  have q : 4 * (fr.e 0 + fr.e 1 + fr.e 2) + (algebraMap K (AlgebraicClosure K)) W.b₂ = 0 :=
    mul_left_cancel₀ h21 (by linear_combination hAlgebraMapAlgebraicClosure_2 - hAlgebraMapAlgebraicClosure)
  have v2 : (algebraMap K (AlgebraicClosure K)) W.b₂ = -4 * (fr.e 0 + fr.e 1 + fr.e 2) := by linear_combination q
  have gLePow : 2 * (algebraMap K (AlgebraicClosure K)) W.b₄ = 4 * (fr.e 0 * fr.e 1 + fr.e 0 * fr.e 2 + fr.e 1 * fr.e 2) := by
    rw [v2] at hAlgebraMapAlgebraicClosure; linear_combination hAlgebraMapAlgebraicClosure
  refine ⟨v2, gLePow, ?_⟩
  rw [v2, gLePow] at tendstoGtAtTop
  linear_combination tendstoGtAtTop

theorem algebraMapEqLam [W.IsElliptic] (fr : Frame W) :
    (algebraMap K (AlgebraicClosure K)) W.j = 256 * (fr.lam ^ 2 - fr.lam + 1) ^ 3 / (fr.lam ^ 2 * (fr.lam - 1) ^ 2) := by
  obtain ⟨v2, gLePow, v6⟩ := algebraMapIdentity_208 fr
  have h10Impl : fr.e 1 - fr.e 0 ≠ 0 := sub_ne_zero.2 (fun h => by have := fr.inj h; simp at this)
  have memComplSingletonIff : fr.e 2 - fr.e 0 ≠ 0 := sub_ne_zero.2 (fun h => by have := fr.inj h; simp at this)
  have h21 : fr.e 2 - fr.e 1 ≠ 0 := sub_ne_zero.2 (fun h => by have := fr.inj h; simp at this)
  have hAlgebraMapEqLinearCombination : (algebraMap K (AlgebraicClosure K)) W.b₄ = 2 * (fr.e 0 * fr.e 1 + fr.e 0 * fr.e 2 + fr.e 1 * fr.e 2) := by linear_combination gLePow / 2
  have hAlgebraMapIdentity_21 : 4 * (algebraMap K (AlgebraicClosure K)) W.b₈ = (algebraMap K (AlgebraicClosure K)) W.b₂ * (algebraMap K (AlgebraicClosure K)) W.b₆ - (algebraMap K (AlgebraicClosure K)) W.b₄ ^ 2 := by
    have := congrArg (algebraMap K (AlgebraicClosure K)) W.b_relation
    simpa only [map_mul, map_sub, map_pow, map_ofNat] using this
  have ofNatCond : (algebraMap K (AlgebraicClosure K)) W.c₄ = 16 * ((fr.e 0 + fr.e 1 + fr.e 2) ^ 2 - 3 * (fr.e 0 * fr.e 1 + fr.e 0 * fr.e 2 + fr.e 1 * fr.e 2)) := by
    simp only [WeierstrassCurve.c₄, map_sub, map_mul, map_pow, map_ofNat, v2, hAlgebraMapEqLinearCombination]
    ring
  have hΔ : (algebraMap K (AlgebraicClosure K)) W.Δ = 16 * ((fr.e 1 - fr.e 0) * (fr.e 2 - fr.e 0) * (fr.e 2 - fr.e 1)) ^ 2 := by
    have : 4 * (algebraMap K (AlgebraicClosure K)) W.Δ = 4 * (16 * ((fr.e 1 - fr.e 0) * (fr.e 2 - fr.e 0) * (fr.e 2 - fr.e 1)) ^ 2) := by
      simp only [WeierstrassCurve.Δ, map_sub, map_add, map_neg, map_mul, map_pow, map_ofNat]
      rw [v2, hAlgebraMapEqLinearCombination, v6] at hAlgebraMapIdentity_21
      rw [v2, hAlgebraMapEqLinearCombination, v6]
      linear_combination (-(-4 * (fr.e 0 + fr.e 1 + fr.e 2)) ^ 2) * hAlgebraMapIdentity_21
    exact mul_left_cancel₀ (by norm_num) this
  have hj : (algebraMap K (AlgebraicClosure K)) W.j = (algebraMap K (AlgebraicClosure K)) W.c₄ ^ 3 / (algebraMap K (AlgebraicClosure K)) W.Δ := by
    have hu : W.Δ ≠ 0 := W.isUnit_Δ.ne_zero
    have : W.j = W.c₄ ^ 3 / W.Δ := by
      rw [WeierstrassCurve.j, Units.val_inv_eq_inv_val, WeierstrassCurve.coe_Δ']
      field_simp
    rw [this, map_div₀, map_pow]
  rw [hj, ofNatCond, hΔ]
  unfold Frame.lam
  have h21' : fr.e 2 - fr.e 0 - (fr.e 1 - fr.e 0) ≠ 0 := by
    intro h; exact h21 (by linear_combination h)
  rw [div_sub_one h10Impl]
  field_simp
  ring

end Frames

theorem addLeMul_24 (a D k M ν l2Impl addLePow_2 R tendstoGtAtTop ρ h : ℝ) (ha : 0 ≤ a) (hD : 1 ≤ D) (hPowBound_85 : a * D ^ 4 ≤ k / 1024)
    (hk : 1024 ≤ k) (hM : 1 ≤ M) (hν : 0 ≤ ν) (hMulLeOne_8 : k * ν ≤ 1) (hl2Impl : 0 ≤ l2Impl) (hLe_127 : l2Impl ≤ addLePow_2)
    (hOneBound_36 : 1 ≤ addLePow_2) (hh : 0 ≤ h) (hR : 0 ≤ R) (hr0 : tendstoGtAtTop ≤ D * R)
    (hF1Impl : R ≤ l2Impl + 24 * ν * (2 * (h + 1) + 20 * l2Impl))
    (hMap_2 : ρ ≤ D * (2 * M + addLePow_2 + D * R + D ^ 3 * ((10 * (h + 1) + 50 * addLePow_2) / k + M)))
    (hU : h ≤ a * (1 + tendstoGtAtTop + ρ)) :
    102 * (h + 1) ≤ k * M * addLePow_2 := by
  have hk0Impl : 0 < k := by linarith
  set Z : ℝ := (10 * (h + 1) + 50 * addLePow_2) / k with hZImpl
  have hZ0 : 0 ≤ Z := by positivity
  have hRingHomIdentity_3 : k * Z = 10 * (h + 1) + 50 * addLePow_2 := by rw [hZImpl]; field_simp
  have D1 : D ≤ D ^ 4 := le_self_pow₀ hD (by norm_num)
  have D2 : D ^ 2 ≤ D ^ 4 := pow_le_pow_right₀ hD (by norm_num)
  have D0Impl : 1 ≤ D ^ 4 := one_le_pow₀ hD
  have hE : 1 + tendstoGtAtTop + ρ ≤ D ^ 4 * (1 + 2 * R + 3 * M + addLePow_2 + Z) := by
    have t1 : D * R ≤ D ^ 4 * R := mul_le_mul_of_nonneg_right D1 hR
    have t2 : D ^ 2 * R ≤ D ^ 4 * R := mul_le_mul_of_nonneg_right D2 hR
    have t3Impl : D * (2 * M + addLePow_2) ≤ D ^ 4 * (2 * M + addLePow_2) := mul_le_mul_of_nonneg_right D1 (by linarith)
    have univPiFinset : D * (2 * M + addLePow_2 + D * R + D ^ 3 * (Z + M)) =
        D * (2 * M + addLePow_2) + D ^ 2 * R + D ^ 4 * (Z + M) := by ring
    rw [univPiFinset] at hMap_2
    nlinarith
  have hG0Impl : 0 ≤ 1 + 2 * R + 3 * M + addLePow_2 + Z := by linarith
  have h1 : h ≤ k / 1024 * (1 + 2 * R + 3 * M + addLePow_2 + Z) := by
    calc h ≤ a * (1 + tendstoGtAtTop + ρ) := hU
      _ ≤ a * (D ^ 4 * (1 + 2 * R + 3 * M + addLePow_2 + Z)) := mul_le_mul_of_nonneg_left hE ha
      _ = (a * D ^ 4) * (1 + 2 * R + 3 * M + addLePow_2 + Z) := by ring
      _ ≤ k / 1024 * (1 + 2 * R + 3 * M + addLePow_2 + Z) := mul_le_mul_of_nonneg_right hPowBound_85 hG0Impl
  have hValueEqZero_15 : k * R ≤ k * addLePow_2 + 24 * (2 * (h + 1) + 20 * addLePow_2) := by
    have s1 : k * R ≤ k * (l2Impl + 24 * ν * (2 * (h + 1) + 20 * l2Impl)) := mul_le_mul_of_nonneg_left hF1Impl hk0Impl.le
    have s2 : k * (l2Impl + 24 * ν * (2 * (h + 1) + 20 * l2Impl)) = k * l2Impl + (k * ν) * (24 * (2 * (h + 1) + 20 * l2Impl)) := by ring
    have s3Impl : (k * ν) * (24 * (2 * (h + 1) + 20 * l2Impl)) ≤ 1 * (24 * (2 * (h + 1) + 20 * l2Impl)) :=
      mul_le_mul_of_nonneg_right hMulLeOne_8 (by positivity)
    have s4Impl : k * l2Impl ≤ k * addLePow_2 := mul_le_mul_of_nonneg_left hLe_127 hk0Impl.le
    linarith
  have h2 : 1024 * h ≤ k * (1 + 3 * M + 3 * addLePow_2) + 106 * (h + 1) + 1010 * addLePow_2 := by
    have : 1024 * h ≤ k * 1 + 2 * (k * R) + k * (3 * M) + k * addLePow_2 + k * Z := by linarith
    rw [hRingHomIdentity_3] at this
    linarith
  have hML : 1 ≤ M * addLePow_2 := by nlinarith
  have m1 : M ≤ M * addLePow_2 := le_mul_of_one_le_right (by linarith) hOneBound_36
  have prodEqMul : addLePow_2 ≤ M * addLePow_2 := le_mul_of_one_le_left (by linarith) hM
  have h3 : k * (1 + 3 * M + 3 * addLePow_2) ≤ k * (7 * (M * addLePow_2)) := mul_le_mul_of_nonneg_left (by linarith) hk0Impl.le
  have h4 : 1024 * (M * addLePow_2) ≤ k * (M * addLePow_2) := mul_le_mul_of_nonneg_right hk (by linarith)
  nlinarith

theorem coreLePow (k : ℕ) (hk : 1024 ≤ k) : 16 * (Core.coreInProof_2 k) ^ 9 ≤ k ^ k1Impl := by
  unfold Core.coreInProof_2 k1Impl
  rw [← pow_mul]
  calc 16 * k ^ (50000 ^ 11 * 9) ≤ k * k ^ (50000 ^ 11 * 9) := Nat.mul_le_mul_right _ (by omega)
    _ = k ^ (50000 ^ 11 * 9 + 1) := by rw [pow_succ]; ring
    _ ≤ k ^ 10 ^ 53 := Nat.pow_le_pow_right (by omega) (by norm_num)

theorem hjLePow (k : ℕ) (hk : 1024 ≤ k) (hj h addLePow_2 : ℝ) (hOneBound_36 : 1 ≤ addLePow_2)
    (h1 : hj ≤ 6 * h + Real.log 6912) (h2 : h + 1 ≤ k * (Core.coreInProof_2 k : ℝ) * addLePow_2) :
    hj ≤ (k : ℝ) ^ k1Impl * addLePow_2 := by
  have differentiableOnEqExp : Real.log 6912 ≤ 9 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have e1 : (2.7 : ℝ) ≤ Real.exp 1 := by
      have := Real.exp_one_gt_d9; linarith
    have intermediateFieldIndepConditionMap : Real.exp 9 = Real.exp 1 ^ 9 := by rw [← Real.exp_nat_mul]; norm_num
    rw [intermediateFieldIndepConditionMap]
    calc (6912 : ℝ) ≤ 2.7 ^ 9 := by norm_num
      _ ≤ Real.exp 1 ^ 9 := pow_le_pow_left₀ (by norm_num) e1 9
  have hk' : (1024 : ℝ) ≤ k := by exact_mod_cast hk
  have hM : (1 : ℝ) ≤ (Core.coreInProof_2 k : ℝ) := by
    have : 1 ≤ Core.coreInProof_2 k := Nat.one_le_pow _ _ (by omega)
    exact_mod_cast this
  set M : ℝ := (Core.coreInProof_2 k : ℝ) with hMdefImpl
  have p0 : 1 ≤ k * M * addLePow_2 := by
    have : (1 : ℝ) ≤ k * M := by nlinarith
    nlinarith
  have p1 : hj ≤ 15 * (k * M * addLePow_2) := by linarith
  have p2 : 15 * (k * M * addLePow_2) ≤ k * (k * M * addLePow_2) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have p3Impl : (k : ℝ) * (k * M) ≤ (k : ℝ) ^ k1Impl := by
    have : k * (k * Core.coreInProof_2 k) ≤ k ^ k1Impl := by
      unfold Core.coreInProof_2 k1Impl
      calc k * (k * k ^ 50000 ^ 11) = k ^ (50000 ^ 11 + 2) := by ring
        _ ≤ k ^ 10 ^ 53 := Nat.pow_le_pow_right (by omega) (by norm_num)
    rw [hMdefImpl]
    exact_mod_cast this
  calc hj ≤ k * (k * M * addLePow_2) := p1.trans p2
    _ = (k * (k * M)) * addLePow_2 := by ring
    _ ≤ (k : ℝ) ^ k1Impl * addLePow_2 := mul_le_mul_of_nonneg_right p3Impl (by linarith)

theorem oneLeLog_25 {N : ℕ} (hN : 0 < N) : 1 ≤ Real.log (6 * N) := by
  have h1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  rw [Real.le_log_iff_exp_le (by linarith)]
  have := Real.exp_one_lt_d9
  linarith

end IsogenyEstimates.F.CoeIsUnitTheory

namespace IsogenyEstimates.F

open IsogenyEstimates IsogenyEstimates.F IsogenyEstimates.G NumberField IsDedekindDomain

theorem finrankInl : NumberFieldAlgebraicNumbersCondition_14 := by
  intro subfieldInProof_128 hA0Impl A B hA hU K _ _ W _ N hS
  by_cases hN : N ≤ CutOutInWeightContainsSpecial A B (Module.finrank ℚ K) ^ k1Impl
  · exact Or.inl hN
  · right
    rw [not_le] at hN
    obtain ⟨T, hT, hσ⟩ := hS
    have hd : 1 ≤ Module.finrank ℚ K := Module.finrank_pos
    have hk := unfoldHdLe hA B hd
    have hNpos : 0 < N := lt_of_le_of_lt (Nat.zero_le _) hN
    have hSet : UltrafilterTendstoTendstoCharZero W N T := ⟨hNpos, hT, hσ⟩
    obtain ⟨fr⟩ := twoTorsionPolynomialWeierstrass K W
    have h1 := hA0Impl A B hA hU K W N T hSet hN fr
    have hj := CoeIsUnitTheory.algebraMapEqLam fr
    have h2 := coreInProof_30 K (AlgebraicClosure K) (algebraMap K _) W.j
    have h3 := subfieldInProof_128 (AlgebraicClosure K) fr.lam (CoeIsUnitTheory.lamNeZero_3 fr) (CoeIsUnitTheory.lamNeOne fr)
    rw [← hj, h2] at h3
    exact CoeIsUnitTheory.hjLePow _ hk _ _ _ (CoeIsUnitTheory.oneLeLog_25 hNpos) h3 h1

theorem finrankFinrankPos_44 : FrCondition_2 := by
  intro coreInProof_96 coreInProof_103 hunitInProof_6 hF1Impl hMap_2 A B hA hU K _ _ W _ N T hSet hN fr
  have hd : 1 ≤ Module.finrank ℚ K := Module.finrank_pos
  have hk := unfoldHdLe hA B hd
  have hNpos : 0 < N := hSet.1
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hNpos
  generalize hLogHeight_12 : CutOutInWeightContainsSpecial A B (Module.finrank ℚ K) = k at *
  have hk' : (1024 : ℝ) ≤ k := by exact_mod_cast hk
  have hOneBound_36 := CoeIsUnitTheory.oneLeLog_25 hNpos
  have hM : (1 : ℝ) ≤ (Core.coreInProof_2 k : ℝ) := by
    have : 1 ≤ Core.coreInProof_2 k := Nat.one_le_pow _ _ (by omega)
    exact_mod_cast this
  have hH : fr.H = affineHeightImpl fr.lam + 1 := rfl
  have hh := AbsLogHeightAbsMulHeightTheory_2.affineHeightNonneg fr.lam
  have hK0 : fr.lamDivMem ≠ 0 := fun h => CoeIsUnitTheory.lamNeZero_3 fr (congrArg Subtype.val h)
  have hK1 : fr.lamDivMem ≠ 1 := fun h => CoeIsUnitTheory.lamNeOne fr (congrArg Subtype.val h)
  let analyticAtInProof : intermediateFieldInProof_16 fr.lamDivMem := ⟨fr.lamDivMem, IntermediateField.mem_adjoin_simple_self ℚ _⟩
  have h00Impl : analyticAtInProof ≠ 0 := fun h => hK0 (congrArg Subtype.val h)
  have h01Impl : analyticAtInProof ≠ 1 := fun h => hK1 (congrArg Subtype.val h)
  have hAlgebraMapBound_8 := hU (intermediateFieldInProof_16 fr.lamDivMem) analyticAtInProof h00Impl h01Impl
  have listHeightLog : affineHeightImpl analyticAtInProof = affineHeightImpl fr.lam := by
    have a := coreInProof_30 (intermediateFieldInProof_16 fr.lamDivMem) (intermediateFieldAlgebraicClosure W) (algebraMap (intermediateFieldInProof_16 fr.lamDivMem) (intermediateFieldAlgebraicClosure W)) analyticAtInProof
    have b := coreInProof_30 (intermediateFieldAlgebraicClosure W) (AlgebraicClosure K) (algebraMap (intermediateFieldAlgebraicClosure W) (AlgebraicClosure K)) fr.lamDivMem
    have a' : affineHeightImpl fr.lamDivMem = affineHeightImpl analyticAtInProof := a
    have b' : affineHeightImpl fr.lam = affineHeightImpl fr.lamDivMem := b
    exact (b'.trans a').symm
  rw [listHeightLog] at hAlgebraMapBound_8
  have hn0Impl : 1 ≤ Module.finrank ℚ (intermediateFieldInProof_16 fr.lamDivMem) := Module.finrank_pos
  have hFinrankIdentity_35 : Module.finrank ℚ (intermediateFieldInProof_16 fr.lamDivMem) ≤ Module.finrank ℚ (intermediateFieldAlgebraicClosure W) :=
    LinearMap.finrank_le_finrank_of_injective (f := (intermediateFieldInProof_16 fr.lamDivMem).val.toLinearMap) Subtype.val_injective
  have hd' := coreInProof_96 K W
  have hfr := coreInProof_103 (intermediateFieldInProof_16 fr.lamDivMem) (intermediateFieldAlgebraicClosure W) (algebraMap (intermediateFieldInProof_16 fr.lamDivMem) (intermediateFieldAlgebraicClosure W)) analyticAtInProof h00Impl h01Impl
  have hr0 := (hunitInProof_6 (intermediateFieldInProof_16 fr.lamDivMem) analyticAtInProof h00Impl h01Impl).1
  have hR := (hunitInProof_6 (intermediateFieldAlgebraicClosure W) fr.lamDivMem hK0 hK1).1
  have hFibIdentity_2 := hF1Impl K W N T hSet fr
  have hAlgebraicClosure_2 := hMap_2 K W N T hSet fr k hk
  rw [hH] at hFibIdentity_2 hAlgebraicClosure_2 ⊢
  have hFrMembership : (Module.finrank ℚ (intermediateFieldInProof_16 fr.lamDivMem) : ℝ) * logFinrank_8 (intermediateFieldInProof_16 fr.lamDivMem) analyticAtInProof ≤
      (Module.finrank ℚ (intermediateFieldAlgebraicClosure W) : ℝ) * logFinrank_8 (intermediateFieldAlgebraicClosure W) fr.lamDivMem := hfr
  generalize Module.finrank ℚ (intermediateFieldInProof_16 fr.lamDivMem) = n0 at *
  generalize Module.finrank ℚ (intermediateFieldAlgebraicClosure W) = d' at *
  generalize Module.finrank ℚ K = d at *
  have hCoeffNeMapZero : (1 : ℝ) ≤ n0 := by exact_mod_cast hn0Impl
  have hFinrankIdentity_24 : (n0 : ℝ) ≤ d' := by exact_mod_cast hFinrankIdentity_35
  have hMulDvdMulIffLeftIdentity : (d' : ℝ) ≤ 6 * d := by exact_mod_cast hd'
  rcases hAlgebraicClosure_2 with h | h | h
  ·
    have : (1 : ℝ) ≤ (Core.coreInProof_2 k : ℝ) * Real.log (6 * N) := by nlinarith
    have h2 : (Core.coreInProof_2 k : ℝ) ≤ (Core.coreInProof_2 k : ℝ) * Real.log (6 * N) := le_mul_of_one_le_right (by linarith) hOneBound_36
    nlinarith
  · exfalso
    have h1 := CoeIsUnitTheory.coreLePow k hk
    have h2 : (16 * Core.coreInProof_2 k ^ 9 : ℕ) < N := lt_of_le_of_lt h1 hN
    have h3 : ((16 * Core.coreInProof_2 k ^ 9 : ℕ) : ℝ) < N := by exact_mod_cast h2
    push_cast at h3
    linarith
  · have hPowBound_85 : A * (n0 : ℝ) ^ B * (d' : ℝ) ^ 4 ≤ (k : ℝ) / 1024 := by
      have c1 : (n0 : ℝ) ^ B ≤ (d' : ℝ) ^ B := pow_le_pow_left₀ (by linarith) hFinrankIdentity_24 B
      have c2 : (d' : ℝ) ^ (B + 4) ≤ (6 * (d : ℝ)) ^ (B + 4) := pow_le_pow_left₀ (by linarith) hMulDvdMulIffLeftIdentity _
      have c3Impl : 1024 * A * (6 * (d : ℝ)) ^ (B + 4) ≤ k := by
        rw [← hLogHeight_12]; exact Nat.le_ceil _
      have ofNatCond : (0 : ℝ) ≤ (d' : ℝ) ^ 4 := by positivity
      have ofNatCond_2 : A * (n0 : ℝ) ^ B * (d' : ℝ) ^ 4 ≤ A * (d' : ℝ) ^ (B + 4) := by
        rw [pow_add, mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right c1 ofNatCond) (by linarith)
      have dvdRflAlg : A * (d' : ℝ) ^ (B + 4) ≤ A * (6 * (d : ℝ)) ^ (B + 4) :=
        mul_le_mul_of_nonneg_left c2 (by linarith)
      linarith
    have hMulLeOne_8 : (k : ℝ) * (N : ℝ) ^ (-(1 / 6 : ℝ)) ≤ 1 := by
      have hPowEqBy_13 : (k : ℝ) ^ 6 ≤ N := by
        have : k ^ 6 ≤ N := le_of_lt (lt_of_le_of_lt
          (Nat.pow_le_pow_right (by omega) (by unfold k1Impl; norm_num)) hN)
        exact_mod_cast this
      have hkN : (k : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 6) := by
        calc (k : ℝ) = ((k : ℝ) ^ 6) ^ ((1 : ℝ) / 6) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
          _ ≤ (N : ℝ) ^ ((1 : ℝ) / 6) := Real.rpow_le_rpow (by positivity) hPowEqBy_13 (by norm_num)
      have hpos : (0 : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 6) := by positivity
      rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv]
      exact (div_le_one hpos).2 hkN
    have hl2Impl : 0 ≤ Real.log (2 * N) := Real.log_nonneg (by linarith)
    have hLe_127 : Real.log (2 * N) ≤ Real.log (6 * N) := Real.log_le_log (by linarith) (by linarith)
    have hValueNonneg_54 : logFinrank_8 (intermediateFieldInProof_16 fr.lamDivMem) analyticAtInProof ≤ (d' : ℝ) * logFinrank_8 (intermediateFieldAlgebraicClosure W) fr.lamDivMem := by nlinarith
    have key := CoeIsUnitTheory.addLeMul_24 (A * (n0 : ℝ) ^ B) d' k (Core.coreInProof_2 k) ((N : ℝ) ^ (-(1 / 6 : ℝ)))
      (Real.log (2 * N)) (Real.log (6 * N)) (logFinrank_8 (intermediateFieldAlgebraicClosure W) fr.lamDivMem) (logFinrank_8 (intermediateFieldInProof_16 fr.lamDivMem) analyticAtInProof)
      (logNumberField_2 (intermediateFieldInProof_16 fr.lamDivMem)) (affineHeightImpl fr.lam) (by positivity) (by linarith) hPowBound_85 hk' hM (by positivity) hMulLeOne_8 hl2Impl hLe_127
      hOneBound_36 hh hR hValueNonneg_54 hFibIdentity_2 h hAlgebraMapBound_8
    have : 0 ≤ affineHeightImpl fr.lam + 1 := by linarith
    linarith

theorem hscalarInProof_6 : NumberFieldWeierstrassCurveCondition_41 → G.NumberFieldFinrankCondition_97 → G.NumberFieldLogFinrankCondition_3 → G.subfieldInProof_13 → hscalarImpl :=
  fun hd hf hr hj _ hF1Impl hMap_2 => finrankInl hj (finrankFinrankPos_44 hd hf hr hF1Impl hMap_2)

end IsogenyEstimates.F
