import Mathlib
import P.EllipticTranscendence.IsogenyEstimates.AffineHeight
import P.EllipticTranscendence.IsogenyEstimates.NumberFieldWeierstrassCurveCondition
import P.EllipticTranscendence.IsogenyEstimates.NumberFieldFinrankCondition2
import P.EllipticTranscendence.IsogenyEstimates.AlgebraicClosureCore
import P.EllipticTranscendence.IsogenyEstimates.FinrankFinrankPos
import P.EllipticTranscendence.IsogenyEstimates.TwoTorsionPolynomial
import P.EllipticTranscendence.IsogenyEstimates.TwoTorsionPolynomialWeierstrass
import P.EllipticTranscendence.IsogenyEstimates.MemInsert
import P.EllipticTranscendence.IsogenyEstimates.IsDomainMvPolynomial
import P.EllipticTranscendence.IsogenyEstimates.AddValuationWithTop3
import P.EllipticTranscendence.IsogenyEstimates.AbsNorm
import P.EllipticTranscendence.IsogenyEstimates.AbsLogHeightMulHeightBound
import P.EllipticTranscendence.IsogenyEstimates.CoreMaxSynthPendingDepth
import P.EllipticTranscendence.IsogenyEstimates.HbasisApplyFinrankPos

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

namespace IsogenyEstimates.ValuationFilterCondition_2.SelfLeRpowOfOneLeIsEllipticTheory

open IsogenyEstimates IsogenyEstimates.F IsogenyEstimates.G NumberField IsDedekindDomain

def NumberFieldFinrankCondition_327 : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A →
    ∀ (K : Type) [Field K] [NumberField K], NumberFieldFinrankCondition_143 (6 * Module.finrank ℚ K) A B →
    ∀ (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ) (T : Pt W),
      UltrafilterTendstoTendstoCharZero W N T → CutOutInWeightContainsSpecial A B (Module.finrank ℚ K) ^ k1Impl < N → ∀ fr : Frame W,
        fr.H ≤ (CutOutInWeightContainsSpecial A B (Module.finrank ℚ K) : ℝ) * (Core.coreInProof_2 (CutOutInWeightContainsSpecial A B (Module.finrank ℚ K)) : ℝ) *
          Real.log (6 * N)

theorem finrankFinrankPos_40 (coreInProof_96 : NumberFieldWeierstrassCurveCondition_41) (coreInProof_103 : G.NumberFieldFinrankCondition_97) (hunitInProof_6 : G.NumberFieldLogFinrankCondition_3) (hF1Impl : NumberFieldWeierstrassCurveCondition_25) (hMap_2 : NumberFieldWeierstrassCurveCondition_40) :
    NumberFieldFinrankCondition_327 := by
  intro A B hA K _ _ hU W _ N T hSet hN fr
  have hd : 1 ≤ Module.finrank ℚ K := Module.finrank_pos
  have hk := unfoldHdLe hA B hd
  have hNpos : 0 < N := hSet.1
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hNpos
  have hK0 : fr.lamDivMem ≠ 0 := fun h => CoeIsUnitTheory.lamNeZero_3 fr (congrArg Subtype.val h)
  have hK1 : fr.lamDivMem ≠ 1 := fun h => CoeIsUnitTheory.lamNeOne fr (congrArg Subtype.val h)
  let analyticAtInProof : intermediateFieldInProof_16 fr.lamDivMem := ⟨fr.lamDivMem, IntermediateField.mem_adjoin_simple_self ℚ _⟩
  have h00Impl : analyticAtInProof ≠ 0 := fun h => hK0 (congrArg Subtype.val h)
  have h01Impl : analyticAtInProof ≠ 1 := fun h => hK1 (congrArg Subtype.val h)
  have hFinrankIdentity_35 : Module.finrank ℚ (intermediateFieldInProof_16 fr.lamDivMem) ≤ Module.finrank ℚ (intermediateFieldAlgebraicClosure W) :=
    LinearMap.finrank_le_finrank_of_injective (f := (intermediateFieldInProof_16 fr.lamDivMem).val.toLinearMap) Subtype.val_injective
  have hd' := coreInProof_96 K W
  have hAlgebraMapBound_8 := hU (intermediateFieldInProof_16 fr.lamDivMem) (hFinrankIdentity_35.trans hd') analyticAtInProof h00Impl h01Impl
  clear hU
  generalize hLogHeight_12 : CutOutInWeightContainsSpecial A B (Module.finrank ℚ K) = k at *
  have hk' : (1024 : ℝ) ≤ k := by exact_mod_cast hk
  have hOneBound_36 := CoeIsUnitTheory.oneLeLog_25 hNpos
  have hM : (1 : ℝ) ≤ (Core.coreInProof_2 k : ℝ) := by
    have : 1 ≤ Core.coreInProof_2 k := Nat.one_le_pow _ _ (by omega)
    exact_mod_cast this
  have hH : fr.H = affineHeightImpl fr.lam + 1 := rfl
  have hh := AbsLogHeightAbsMulHeightTheory_2.affineHeightNonneg fr.lam
  have listHeightLog : affineHeightImpl analyticAtInProof = affineHeightImpl fr.lam := by
    have a := coreInProof_30 (intermediateFieldInProof_16 fr.lamDivMem) (intermediateFieldAlgebraicClosure W) (algebraMap (intermediateFieldInProof_16 fr.lamDivMem) (intermediateFieldAlgebraicClosure W)) analyticAtInProof
    have b := coreInProof_30 (intermediateFieldAlgebraicClosure W) (AlgebraicClosure K) (algebraMap (intermediateFieldAlgebraicClosure W) (AlgebraicClosure K)) fr.lamDivMem
    have a' : affineHeightImpl fr.lamDivMem = affineHeightImpl analyticAtInProof := a
    have b' : affineHeightImpl fr.lam = affineHeightImpl fr.lamDivMem := b
    exact (b'.trans a').symm
  rw [listHeightLog] at hAlgebraMapBound_8
  have hn0Impl : 1 ≤ Module.finrank ℚ (intermediateFieldInProof_16 fr.lamDivMem) := Module.finrank_pos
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
  · have : (1 : ℝ) ≤ (Core.coreInProof_2 k : ℝ) * Real.log (6 * N) := by nlinarith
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

theorem finrankInl_2 (subfieldInProof_128 : G.subfieldInProof_13) (hA0Impl : NumberFieldFinrankCondition_327) : NumberFieldFinrankCondition_278 := by
  intro A B hA K _ _ hU W _ N hS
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
    have h1 := hA0Impl A B hA K hU W N T hSet hN fr
    have hj := CoeIsUnitTheory.algebraMapEqLam fr
    have h2 := coreInProof_30 K (AlgebraicClosure K) (algebraMap K _) W.j
    have h3 := subfieldInProof_128 (AlgebraicClosure K) fr.lam (CoeIsUnitTheory.lamNeZero_3 fr) (CoeIsUnitTheory.lamNeOne fr)
    rw [← hj, h2] at h3
    exact CoeIsUnitTheory.hjLePow _ hk _ _ _ (CoeIsUnitTheory.oneLeLog_25 hNpos) h3 h1

theorem finrankFinrankPos_42 (h0 : NumberFieldFinrankCondition_278) : NumberFieldFinrankCondition_230 := by
  intro A B c κ hA hc hκ hIE K _ _ hU W _ N hValueNonneg_31 hS
  have hd : 1 ≤ Module.finrank ℚ K := Module.finrank_pos
  have hFinrankEqBy_16 : (1024 : ℝ) ≤ (CutOutInWeightContainsSpecial A B (Module.finrank ℚ K) : ℝ) := by
    exact_mod_cast unfoldHdLe hA B hd
  have hdk := AbsLogHeightAbsMulHeightTheory_2.unfoldLeTransLe hA B (Module.finrank ℚ K)
  have hie := hIE K W N hValueNonneg_31 hS
  have h00Impl := h0 A B hA K hU W N hS
  generalize k1Impl = e at h00Impl ⊢
  set k : ℝ := (CutOutInWeightContainsSpecial A B (Module.finrank ℚ K) : ℝ) with hk
  have hX : 1 ≤ k ^ e := one_le_pow₀ (by linarith)
  have hpowImpl : k ^ (e + 2) = k ^ e * k ^ 2 := pow_add _ _ _
  rw [hpowImpl]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp only [Nat.cast_zero]; positivity
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  rcases h00Impl with h1 | h2
  · have h1Impl : (N : ℝ) ≤ k ^ e := by rw [hk]; exact_mod_cast h1
    have hZImpl : k ^ e ≤ 2 * κ * (k ^ e * k ^ 2) := by
      have t1 : (1 : ℝ) ≤ k ^ 2 := one_le_pow₀ (by linarith)
      have t2 : k ^ e ≤ k ^ e * k ^ 2     := le_mul_of_one_le_right (by linarith) t1
      have t3Impl : k ^ e * k ^ 2 ≤ 2 * κ * (k ^ e * k ^ 2) :=
        le_mul_of_one_le_left (by positivity) (by linarith)
      exact t2.trans t3Impl
    have hZ1 : 1 ≤ 2 * κ * (k ^ e * k ^ 2) := hX.trans hZImpl
    have hZ2 := Real.self_le_rpow_of_one_le hZ1 (by linarith : (1 : ℝ) ≤ 2 * κ)
    have hc2Impl : (1 : ℝ) ≤ 6 * c ^ 2 := by nlinarith
    have hpos : 0 ≤ (2 * κ * (k ^ e *     k ^ 2)) ^ (2 * κ) := by linarith
    nlinarith
  · have listHeightLog : 0 ≤ affineHeightImpl W.j := AbsLogHeightAbsMulHeightTheory_2.affineHeightNonneg _
    exact AbsLogHeightAbsMulHeightTheory_2.nLePow_4 N c κ k (k ^ e) _ _ hN' hc hκ (by linarith) hX (by positivity) hdk listHeightLog h2 hie

theorem unfoldOneLePow_4 (hA : NumberFieldFinrankCondition_230) (hIE : IsEllipticCondition) : NumberFieldFinrankCondition_276 := by
  intro A B hA1 K _ _ hU W _ N hcmImpl hs
  exact hA A B isElliptic isElliptic_2 hA1 (by unfold isElliptic; exact one_le_pow₀ (by norm_num)) (by unfold isElliptic_2; norm_num) hIE
    K hU W N hcmImpl hs

end IsogenyEstimates.ValuationFilterCondition_2.SelfLeRpowOfOneLeIsEllipticTheory

namespace IsogenyEstimates.ValuationFilterCondition_2

theorem finrankInlMemInsert : IsogenyEstimates.NumberFieldFinrankCondition_278 :=
  SelfLeRpowOfOneLeIsEllipticTheory.finrankInl_2 IsogenyEstimates.G.isIntegralFiniteDimensional
    (SelfLeRpowOfOneLeIsEllipticTheory.finrankFinrankPos_40 IsogenyEstimates.F.twoTorsionPolynomialInProof IsogenyEstimates.G.mapNeZeroInjective IsogenyEstimates.G.absNormInProof IsogenyEstimates.F.memInsert
      (IsogenyEstimates.EffectiveCaseTorsionCondition.coreIdealBound IsogenyEstimates.F.isDomainMvPolynomial))

theorem coreInProof_92 : IsogenyEstimates.NumberFieldFinrankCondition_230 := SelfLeRpowOfOneLeIsEllipticTheory.finrankFinrankPos_42 finrankInlMemInsert

theorem coreInProof_75 : IsogenyEstimates.NumberFieldFinrankCondition_276 := SelfLeRpowOfOneLeIsEllipticTheory.unfoldOneLePow_4 coreInProof_92 IsogenyEstimates.EffectiveCaseTorsionCondition.hbasisApplyFinrankPos

end IsogenyEstimates.ValuationFilterCondition_2
