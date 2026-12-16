import Mathlib
import P.EllipticTranscendence.PeriodLattices.IdealConditionCondition
import P.EllipticTranscendence.IsogenyEstimates.MaxSynthPendingDepth6
import P.EllipticTranscendence.MultiplicityEstimates.HmonoIdealKeyLattice
import P.EllipticTranscendence.IsogenyEstimates.TermSubfieldInProof2
import P.EllipticTranscendence.IsogenyEstimates.MaxSynthPendingDepth5
import P.EllipticTranscendence.IsogenyEstimates.MaxSynthPendingDepth4
import P.EllipticTranscendence.IsogenyEstimates.SubmonoidEndHcoverAdm

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace JInvariantUnlikelyIntersections.G.MaxSynthPendingDepthMapTheory

open IsogenyEstimates IsogenyEstimates.TranscendenceMethod IsogenyEstimates.TranscendenceMethod.AbsLogHeightAbsMulHeightTheory

noncomputable section

theorem eqZeroOrPosZeroLe_3 : JInvariantUnlikelyIntersections.G.NumberFieldWeierstrassCurveCondition_117 := by
  intro K _ _ W _ N l hValueNeZero_21 hno hst
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN; exact Nat.zero_le _
  obtain ⟨ι, Λ, hMulEqMulNonneg_10, K1, _, _, complexInProof_18, l1, r, hl1Impl, hg, hd1Impl⟩ := mapB K W N l hValueNeZero_21 hst hN
  have hHiLeMul : affineHeightImpl l1 = affineHeightImpl l := by
    rw [← maxSynthPendingDepthInProof K1 ℂ complexInProof_18 l1, hl1Impl, maxSynthPendingDepthInProof _ ℂ ι l]
  have hnn : 0 ≤ affineHeightImpl l := affineHeightNonneg_3 l
  have hd : 1 ≤ Module.finrank ℚ K := Module.finrank_pos
  have hdR : (1 : ℝ) ≤ (Module.finrank ℚ K : ℝ) := by exact_mod_cast hd
  have hFinrankIdentity_9 : (Module.finrank ℚ K1 : ℝ) ≤ 36 * (Module.finrank ℚ K : ℝ) := by exact_mod_cast hd1Impl
  have realInProof_33 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hLogBound_38 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg realInProof_33
  have hLogIdentity_127 : Real.log (6 * (N : ℝ)) = Real.log 6 + Real.log (N : ℝ) :=
    Real.log_mul (by norm_num) (by positivity)
  have h6Impl := logStrictBound_3
  have hH : 26 ≤ 3 * affineHeightImpl l + 26 * Real.log (6 * (N : ℝ)) := by
    rw [hLogIdentity_127]; nlinarith
  have hceil : 36000 * (Module.finrank ℚ K : ℝ) * (3 * affineHeightImpl l + 26 * Real.log (6 * (N : ℝ))) ≤
      (logInProof_39 (Module.finrank ℚ K) (affineHeightImpl l) N : ℝ) := Nat.le_ceil _
  have listHeightLog : canonicalHeights_2 l1 Λ.N = 3 * affineHeightImpl l + 26 * Real.log (6 * (N : ℝ)) := by
    rw [canonicalHeights_2, hHiLeMul, hMulEqMulNonneg_10]
  generalize hℓ : logInProof_39 (Module.finrank ℚ K) (affineHeightImpl l) N = ℓ at hceil ⊢
  have hHceil : (46000 : ℝ) ≤ (ℓ : ℝ) := by nlinarith
  have hLe_16 : 46000 ≤ ℓ := by exact_mod_cast hHceil
  have hPowEqLeTrans_2 : 1000 * (Module.finrank ℚ K1 : ℝ) * canonicalHeights_2 l1 Λ.N ≤ ℓ := by
    rw [listHeightLog]; nlinarith
  have hFinrankIdentity : Height.logHeight (periodPair l1 r) / (Module.finrank ℚ K1 : ℝ) ≤ canonicalHeights_2 l1 Λ.N := by
    have := maxSynthPendingDepthInProof_2 (ι l) Λ K1 complexInProof_18 l1 r hl1Impl hg
    rw [listHeightLog]; rw [hMulEqMulNonneg_10, hHiLeMul] at this
    rw [hLogIdentity_127]; linarith
  obtain ⟨F, hF0, coreInProof_96, iteratedDerivInProof_2⟩ := maxSynthPendingDepthInProof_3 (ι l) Λ ℓ K1 complexInProof_18 l1 r hl1Impl hg hFinrankIdentity hPowEqLeTrans_2 hLe_16
  have hinj : Function.Injective (Int.castRingHom ℂ) := by
    intro a b h; simpa using h
  have hValueEqZero_36 : MvPolynomial.map (Int.castRingHom ℂ) F ≠ 0 := by
    intro h
    exact hF0 (MvPolynomial.map_injective _ hinj (h.trans (map_zero _).symm))
  have hMvPolynomialEqBy_2 : ∀ i, (MvPolynomial.map (Int.castRingHom ℂ) F).degreeOf i < endInProof_3 ℓ := by
    intro i
    refine lt_of_le_of_lt ?_ (coreInProof_96 i)
    exact MvPolynomial.degreeOf_le_iff.mpr fun m hm =>
      MvPolynomial.monomial_le_degreeOf i (MvPolynomial.support_map_subset _ _ hm)
  have hLogBound_36 : ∀ β : ℂ, (∀ z ∈ Λ.L1.lattice, β * z ∈ Λ.L1.lattice) → ∃ n : ℤ, β = n :=
    hno l hValueNeZero_21 ι Λ.L1 Λ.sInfExp
  have hZImpl := hmonoIdealKeyLattice (ι l) Λ (endInProof_3 ℓ) (periodPair_4 ℓ) (powStrictBound_7 ℓ (by omega)) _ hValueEqZero_36 hMvPolynomialEqBy_2 iteratedDerivInProof_2 hLogBound_36
  rw [hMulEqMulNonneg_10] at hZImpl
  exact hZImpl.trans (sizeLePow ℓ (by omega))

theorem finrankBound_136 (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic]
    (N : ℕ) (hno : JInvariantUnlikelyIntersections.G.AlgebraicClosurePeriodPairCondition W) (hst : AddOrderOfAlgebraicClosureCondition W N) :
    (N : ℝ) ≤ isElliptic * ((Module.finrank ℚ K : ℝ) * (1 + affineHeightImpl W.j)) ^ isElliptic_2 := by
  obtain ⟨l, hValueNeZero_21⟩ := IsUnitAbsMulHeightTheory.existsAlgebraicClosure_3 W
  have := IsUnitAbsMulHeightTheory.addBound_69 _ _ _ _ Module.finrank_pos (IsUnitAbsMulHeightTheory.affineHeightNonneg _)
    (submonoidEndHcoverAdm K W l hValueNeZero_21) (eqZeroOrPosZeroLe_3 K W N l hValueNeZero_21 hno hst)
  unfold isElliptic isElliptic_2
  exact this

theorem unfoldOneLePow_3 : JInvariantUnlikelyIntersections.G.NumberFieldWeierstrassCurveCondition_105 := by
  intro A B hA hU K _ _ W _ N hno hS
  have hc : (1 : ℝ) ≤ isElliptic := by unfold isElliptic; exact one_le_pow₀ (by norm_num)
  have hκ : (1 : ℝ) ≤ isElliptic_2 := by unfold isElliptic_2; norm_num
  have hd : 1 ≤ Module.finrank ℚ K := Module.finrank_pos
  have hFinrankEqBy_16 : (1024 : ℝ) ≤ (CutOutInWeightContainsSpecial A B (Module.finrank ℚ K) : ℝ) := by
    exact_mod_cast unfoldHdLe hA B hd
  have hdk := IsogenyEstimates.F.AbsLogHeightAbsMulHeightTheory_2.unfoldLeTransLe hA B (Module.finrank ℚ K)
  have hie := finrankBound_136 K W N hno hS
  have h00Impl := IsogenyEstimates.EffectiveCaseTorsionCondition.maxSynthPendingDepthInProof_12 A B hA hU K W N hS
  generalize isElliptic = c at hc hie ⊢
  generalize isElliptic_2 = κ at hκ hie ⊢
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
  · have listHeightLog : 0 ≤ affineHeightImpl W.j := IsogenyEstimates.F.AbsLogHeightAbsMulHeightTheory_2.affineHeightNonneg _
    exact IsogenyEstimates.F.AbsLogHeightAbsMulHeightTheory_2.nLePow_4 N c κ k (k ^ e) _ _ hN' hc hκ (by linarith) hX
      (by positivity) hdk listHeightLog h2 hie

theorem hcoverAdmAlgebraicClosure : JInvariantUnlikelyIntersections.G.CharZeroWeierstrassCurveCondition_7 := by
  intro K _ _ W _ l' hValueNeZero_21
  obtain ⟨submonoidEnd_2, hcoverAdm⟩ := hValueNeZero_21
  have e1 : (IsogenyEstimates.weierstrassCurveSubmodule l').c₄ = (↑submonoidEnd_2.u⁻¹ : AlgebraicClosure K) ^ 4 *
      algebraMap K (AlgebraicClosure K) W.c₄ := by
    rw [← hcoverAdm, WeierstrassCurve.variableChange_c₄, WeierstrassCurve.baseChange,
      WeierstrassCurve.map_c₄]
  have e2 : (IsogenyEstimates.weierstrassCurveSubmodule l').Δ = (↑submonoidEnd_2.u⁻¹ : AlgebraicClosure K) ^ 12 *
      algebraMap K (AlgebraicClosure K) W.Δ := by
    rw [← hcoverAdm, WeierstrassCurve.variableChange_Δ, WeierstrassCurve.baseChange,
      WeierstrassCurve.map_Δ]
  have hu : (↑submonoidEnd_2.u⁻¹ : AlgebraicClosure K) ≠ 0 := Units.ne_zero _
  have hΔ : algebraMap K (AlgebraicClosure K) W.Δ ≠ 0 :=
    (map_ne_zero _).2 W.isUnit_Δ.ne_zero
  rw [e1, e2, WeierstrassCurve.j, map_mul, map_pow]
  simp only [Units.val_inv_eq_inv_val, map_inv₀, WeierstrassCurve.coe_Δ']
  field_simp

end

end JInvariantUnlikelyIntersections.G.MaxSynthPendingDepthMapTheory

namespace JInvariantUnlikelyIntersections.G

theorem weierstrassCurve_23 : CharZeroWeierstrassCurveCondition_7 := MaxSynthPendingDepthMapTheory.hcoverAdmAlgebraicClosure

theorem weierstrassCurve_21 : NumberFieldWeierstrassCurveCondition_117 := MaxSynthPendingDepthMapTheory.eqZeroOrPosZeroLe_3

theorem weierstrassCurve_14 : NumberFieldWeierstrassCurveCondition_105 := MaxSynthPendingDepthMapTheory.unfoldOneLePow_3

end JInvariantUnlikelyIntersections.G
