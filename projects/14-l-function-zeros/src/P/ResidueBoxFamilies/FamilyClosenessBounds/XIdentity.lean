module

public import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.Setoid
public import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.ProjectionToBaseCongr
import P.Framework.PrimePowerFiltrations.EquivariantRules.MatrixCondition
import P.Framework.PrimePowerFiltrations.EquivariantRules.IsCenteredEquivariant
import P.Framework.SubmoduleSystems.CAT0Geometry.TendstoLimUnderEqGe2
import P.Framework.GaussianModelRealization.PartitionPaths.HIDependsOn

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.MatrixDimDimData

open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0

variable {K : Type} [Field K] (W : GaussianGeometry K) [W.IsDense] {Γ Δ Θ : Type}

namespace Bracket

theorem submoduleMatrix_122 {c : MixedSampleSpace → Δ} (hc : Loc c) (ρ : ℝ≥0) : IsFixedByStabilizer c (ρ • entropyFiltration W c) :=
  (submoduleMatrixIsClosed c).1.smul ρ _ (submoduleMatrix_3 hc)

theorem matrixCondition_3 : IsPolarToInvariants (0 : W.M.F) := fun p _ => by simp

theorem matrixCondition_77 {c : MixedSampleSpace → Δ} (hc : Loc c) (ρ : ℝ≥0) : IsPolarToInvariants (ρ • entropyFiltration W c) :=
  (matrixCondition hc).smul ρ

theorem addIdentity_1132 (y : W.M.F) (m : ℝ≥0) : y ⊞₂ m • y = (1 + m) • y := by
  rw [← addIdentity_5, one_smul]

theorem addIdentity_757 {Z : MixedSampleSpace → Θ} {c : MixedSampleSpace → Δ} (hc : Loc c) (hZc : Indep Z c) {x : W.M.F} (hxNImpl : IsPolarToInvariants x)
    (hx : IsFixedByStabilizer Z x) (m : ℝ≥0) : (x ⊞₂ entropyFiltration W c) ⊞₂ m • entropyFiltration W c = x ⊞₂ (1 + m) • entropyFiltration W c := by
  have h := (distIdentity_2 hZc hxNImpl (matrixCondition_3 W) (by rwa [boxEqTop]) hx (submoduleMatrixIsClosed Z).1.zero (submoduleMatrix_3 (W := W) hc)
    (submoduleMatrix_122 W hc m)).2.2
  rw [xIdentity, boxEqTop] at h
  rw [h, addIdentity_1132]

theorem matrixIdentity_1262 {Z : MixedSampleSpace → Θ} {c : MixedSampleSpace → Δ} (hc : Loc c) (hZc : Indep Z c) {x : W.M.F} (hxNImpl : IsPolarToInvariants x)
    (hx : IsFixedByStabilizer Z x) : conePairing (entropyFiltration W c) (x ⊞₂ entropyFiltration W c) = H c := by
  have h := (distIdentity_2 hZc (matrixCondition_3 W) hxNImpl (by rwa [xIdentity]) (submoduleMatrixIsClosed Z).1.zero hx (submoduleMatrix_3 (W := W) hc)
    (submoduleMatrix_3 (W := W) hc)).2.1
  rw [xIdentity, matrixEqZero_2, zero_add, matrixEqPow, radius_sq_entropyFiltration_eq_entropy hc] at h
  exact h

theorem sqrtBound_7 {c : MixedSampleSpace → Δ} (hc : Loc c) {T : ℝ} (hT : H c ≤ T) : radius (entropyFiltration W c) ≤ Real.sqrt T := by
  rw [← Real.sqrt_sq (valueNonneg (entropyFiltration W c)), radius_sq_entropyFiltration_eq_entropy hc]
  exact Real.sqrt_le_sqrt hT

end Bracket

open Bracket

theorem matrixLeSqrt {U : MixedSampleSpace → Γ} {V : MixedSampleSpace → Δ} {Z : MixedSampleSpace → Θ} (hU : Loc U) (hV : Loc V) (hZImpl : Loc Z)
    (hUV : Indep U V) (indepInProof_54 : Indep (pairVariables Z U) V) {a x : W.M.F} (ha : a.firstMoment = 0) (hxNImpl : IsPolarToInvariants x) (hx : IsFixedByStabilizer Z x)
    {Λ e e' T : ℝ} (hΛ : 1 ≤ Λ) (heImpl : 0 ≤ e') (hHUImpl : H U ≤ T) (hHV : H V ≤ T)
    (hd : dist (a ⊞₂ entropyFiltration W V) (x ⊞₂ entropyFiltration W V) ≤ e) (pairInProof_27 : conePairing a (entropyFiltration W (pairVariables U V)) ≤ e')
    (hlowImpl : 0 ≤ conePairing a (entropyFiltration W U) + e') :
    conePairing x (entropyFiltration W U) ≤ 2 * Λ * e' + T / (2 * Λ) + e * (1 + Λ) * Real.sqrt T := by
  obtain ⟨l, logInProof_159⟩ : ∃ l : ℝ≥0, (l : ℝ) = Λ := ⟨⟨Λ, by linarith⟩, rfl⟩
  have hl1Impl : (1 : ℝ≥0) ≤ l := by rw [← NNReal.coe_le_coe, logInProof_159, NNReal.coe_one]; exact hΛ
  obtain ⟨m, hlm, hMultiplicityEqBy⟩ : ∃ m : ℝ≥0, 1 + m = l ∧ (m : ℝ) = Λ - 1 :=
    ⟨l - 1, add_tsub_cancel_of_le hl1Impl, by rw [NNReal.coe_sub hl1Impl, NNReal.coe_one, logInProof_159]⟩
  have hm0 : (0 : ℝ) ≤ m := m.2
  have hMatrixIdentityIdentity_14 := entropyFiltration_pair_and_orthogonal_of_indep (W := W) hUV
  have downInProof : IsPolarToInvariants (entropyFiltration W U) := matrixCondition hU
  have ratFunc_85 : IsPolarToInvariants (entropyFiltration W V) := matrixCondition hV
  have hfU : IsFixedByStabilizer U (entropyFiltration W U) := submoduleMatrix_3 hU
  have hfVImpl : IsFixedByStabilizer V (entropyFiltration W V) := submoduleMatrix_3 hV
  have hValueNonnegIdentity_14 : 0 ≤ H U := valueNonneg_20 U
  have hPowEqMulNonneg_10 : 0 ≤ H V := valueNonneg_20 V
  have hT0Impl : 0 ≤ T := hValueNonnegIdentity_14.trans hHUImpl
  have hsplit : (entropyFiltration W U ⊞₂ l • entropyFiltration W V) ⊞₂ m • (entropyFiltration W U) = l • entropyFiltration W (pairVariables U V) := by
    have h := (distIdentity_2 hUV downInProof (downInProof.smul m) (by rw [addIdentity_1132]; exact downInProof.smul _) hfU
      ((submoduleMatrixIsClosed U).1.smul m _ hfU) ((submoduleMatrixIsClosed V).1.smul l _ hfVImpl) (submoduleMatrixIsClosed V).1.zero).2.2
    rw [boxEqTop, boxEqTop, addIdentity_1132, hlm] at h
    rw [h, hMatrixIdentityIdentity_14.1, boxIdentity]
  have hagImpl : conePairing a (entropyFiltration W U ⊞₂ l • entropyFiltration W V) ≤ (2 * Λ - 1) * e' := by
    have h1 := matrixBound a (entropyFiltration W U ⊞₂ l • entropyFiltration W V) (m • (entropyFiltration W U))
    rw [hsplit, matrixIdentity_2, matrixIdentity_2, logInProof_159, hMultiplicityEqBy] at h1
    have h2 : (Λ - 1) * (-e') ≤ (Λ - 1) * conePairing a (entropyFiltration W U) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h3 : Λ * conePairing a (entropyFiltration W (pairVariables U V)) ≤ Λ * e' := mul_le_mul_of_nonneg_left pairInProof_27 (by linarith)
    nlinarith
  have hng : radius (entropyFiltration W U ⊞₂ l • entropyFiltration W V) ^ 2 = H U + Λ ^ 2 * H V := by
    rw [powEqMatrix, valuationIdentity_3, matrixIdentity_2, hMatrixIdentityIdentity_14.2, radius_sq_entropyFiltration_eq_entropy hU, mul_pow, radius_sq_entropyFiltration_eq_entropy hV, logInProof_159]
    ring
  have hSupportIdentity_3 : radius (entropyFiltration W V) ^ 2 = H V := radius_sq_entropyFiltration_eq_entropy hV
  have encodeInProof_9 : 2 * Λ * (radius (entropyFiltration W U ⊞₂ l • entropyFiltration W V) * radius (entropyFiltration W V) - Λ * H V) ≤ H U := by
    have hG := valueNonneg (entropyFiltration W U ⊞₂ l • entropyFiltration W V)
    have hN := valueNonneg (entropyFiltration W V)
    have hsq : (2 * Λ * (radius (entropyFiltration W U ⊞₂ l • entropyFiltration W V) * radius (entropyFiltration W V))) ^ 2 ≤ (2 * Λ ^ 2 * H V + H U) ^ 2 := by
      have : (2 * Λ * (radius (entropyFiltration W U ⊞₂ l • entropyFiltration W V) * radius (entropyFiltration W V))) ^ 2 = 4 * Λ ^ 2 * ((H U + Λ ^ 2 * H V) * H V) := by
        rw [← hng, ← hSupportIdentity_3]; ring
      rw [this]; nlinarith [sq_nonneg (H U)]
    have hR : 0 ≤ 2 * Λ ^ 2 * H V + H U := add_nonneg (mul_nonneg (by positivity) hPowEqMulNonneg_10) hValueNonnegIdentity_14
    have hL : 0 ≤ 2 * Λ * (radius (entropyFiltration W U ⊞₂ l • entropyFiltration W V) * radius (entropyFiltration W V)) := mul_nonneg (by linarith) (mul_nonneg hG hN)
    have indepInProof_39 : 2 * Λ * (radius (entropyFiltration W U ⊞₂ l • entropyFiltration W V) * radius (entropyFiltration W V)) ≤ 2 * Λ ^ 2 * H V + H U := by nlinarith
    nlinarith [indepInProof_39]
  have h1 : conePairing (a ⊞₂ (entropyFiltration W V)) (entropyFiltration W U) + Λ * conePairing (a ⊞₂ (entropyFiltration W V)) (entropyFiltration W V) ≤ conePairing (a ⊞₂ (entropyFiltration W V)) (entropyFiltration W U ⊞₂ l • entropyFiltration W V) := by
    have := matrixBound (a ⊞₂ (entropyFiltration W V)) (entropyFiltration W U) (l • (entropyFiltration W V))
    rwa [matrixIdentity_2, logInProof_159] at this
  have h2 : conePairing (a ⊞₂ (entropyFiltration W V)) (entropyFiltration W U ⊞₂ l • entropyFiltration W V) ≤ conePairing a (entropyFiltration W U ⊞₂ l • entropyFiltration W V) + radius (entropyFiltration W U ⊞₂ l • entropyFiltration W V) * radius (entropyFiltration W V) := by
    have := matrixLeDist (entropyFiltration W U ⊞₂ l • entropyFiltration W V) (a ⊞₂ (entropyFiltration W V)) a
    rw [dist_comm, distIdentity_4, matrixIdentity (entropyFiltration W U ⊞₂ l • entropyFiltration W V), matrixIdentity (entropyFiltration W U ⊞₂ l • entropyFiltration W V)] at this
    linarith
  have hSubmoduleMatrixEqMono_20 : IsFixedByStabilizer (pairVariables Z U) x := hx.mono (ExportDependsOnTheory.submoduleInjective Z U)
  have hSubmoduleMatrixEqMono_10 : IsFixedByStabilizer (pairVariables Z U) (entropyFiltration W U) := hfU.mono (ExportDependsOnTheory.submoduleInjective_2 Z U)
  have hBracket := indepInProof_54.symm
  have h5 : conePairing (x ⊞₂ (entropyFiltration W V)) (entropyFiltration W U) = conePairing x (entropyFiltration W U) := by
    have h := (distIdentity_2 hBracket ratFunc_85 (matrixCondition_3 W) (by rwa [boxEqTop]) hfVImpl (submoduleMatrixIsClosed V).1.zero hSubmoduleMatrixEqMono_20 hSubmoduleMatrixEqMono_10).2.1
    rwa [xIdentity, matrixEqZero, zero_add, boxMidIdentityEq] at h
  have h6Impl : conePairing (x ⊞₂ (entropyFiltration W V)) (entropyFiltration W V) = H V := by
    have h := (distIdentity_2 hBracket ratFunc_85 ratFunc_85 (by rw [show (entropyFiltration W V) ⊞₂ (entropyFiltration W V) = (1 + 1 : ℝ≥0) • (entropyFiltration W V) by rw [← addIdentity_5, one_smul]]; exact ratFunc_85.smul _) hfVImpl hfVImpl hSubmoduleMatrixEqMono_20
      (submoduleMatrixIsClosed (pairVariables Z U)).1.zero).2.1
    rwa [boxEqTop, matrixEqZero, add_zero, matrixEqPow, hSupportIdentity_3, boxMidIdentityEq] at h
  have hsTImpl : radius (entropyFiltration W U) ≤ Real.sqrt T := sqrtBound_7 W hU hHUImpl
  have hsT' : radius (entropyFiltration W V) ≤ Real.sqrt T := sqrtBound_7 W hV hHV
  have he : 0 ≤ e := dist_nonneg.trans hd
  have hdU : conePairing (x ⊞₂ (entropyFiltration W V)) (entropyFiltration W U) ≤ conePairing (a ⊞₂ (entropyFiltration W V)) (entropyFiltration W U) + Real.sqrt T * e := by
    have h := matrixLeDist_2 (entropyFiltration W U) (a ⊞₂ (entropyFiltration W V)) (x ⊞₂ (entropyFiltration W V))
    have h' : radius (entropyFiltration W U) * dist (a ⊞₂ (entropyFiltration W V)) (x ⊞₂ (entropyFiltration W V)) ≤ Real.sqrt T * e :=
      mul_le_mul hsTImpl hd dist_nonneg (Real.sqrt_nonneg T)
    rw [matrixIdentity (entropyFiltration W U), matrixIdentity (entropyFiltration W U)] at h
    linarith [(abs_le.mp h).1]
  have hCombEqSubMem : conePairing (x ⊞₂ (entropyFiltration W V)) (entropyFiltration W V) ≤ conePairing (a ⊞₂ (entropyFiltration W V)) (entropyFiltration W V) + Real.sqrt T * e := by
    have h := matrixLeDist_2 (entropyFiltration W V) (a ⊞₂ (entropyFiltration W V)) (x ⊞₂ (entropyFiltration W V))
    have h' : radius (entropyFiltration W V) * dist (a ⊞₂ (entropyFiltration W V)) (x ⊞₂ (entropyFiltration W V)) ≤ Real.sqrt T * e :=
      mul_le_mul hsT' hd dist_nonneg (Real.sqrt_nonneg T)
    rw [matrixIdentity (entropyFiltration W V), matrixIdentity (entropyFiltration W V)] at h
    linarith [(abs_le.mp h).1]
  rw [h5] at hdU
  rw [h6Impl] at hCombEqSubMem
  have hMatrixEqBy_39 : Λ * H V ≤ Λ * conePairing (a ⊞₂ (entropyFiltration W V)) (entropyFiltration W V) + Λ * (Real.sqrt T * e) := by
    rw [← mul_add]; exact mul_le_mul_of_nonneg_left hCombEqSubMem (by linarith)
  have hValueNonneg_23 : 0 < 2 * Λ := by linarith
  have hq : radius (entropyFiltration W U ⊞₂ l • entropyFiltration W V) * radius (entropyFiltration W V) - Λ * H V ≤ T / (2 * Λ) := by
    rw [le_div_iff₀ hValueNonneg_23]; nlinarith
  nlinarith

theorem matrixSqrt {c : MixedSampleSpace → Δ} {Z : MixedSampleSpace → Θ} (hc : Loc c) (hZImpl : Loc Z) (hZc : Indep Z c)
    {a x' : W.M.F} (ha : a.firstMoment = 0) (hx' : x'.firstMoment = 0) (hxNImpl : IsPolarToInvariants x') (hfix : IsFixedByStabilizer Z x') {e e' T : ℝ}
    (hHc : H c ≤ T) (hna : radius a ≤ 2 * Real.sqrt T) (hnx : radius x' ≤ 2 * Real.sqrt T)
    (hd : dist (a ⊞₂ entropyFiltration W c) (x' ⊞₂ entropyFiltration W c) ≤ e) (hn : |radius a ^ 2 - radius x' ^ 2| ≤ e') :
    |conePairing a (entropyFiltration W c)| ≤ (e' + e * (6 * Real.sqrt T + e)) / 2 := by
  have hH : radius (entropyFiltration W c) ^ 2 = H c := radius_sq_entropyFiltration_eq_entropy hc
  have hT0Impl : 0 ≤ T := (valueNonneg_20 c).trans hHc
  have hs : Real.sqrt T ^ 2 = T := Real.sq_sqrt hT0Impl
  have hs0 : 0 ≤ Real.sqrt T := Real.sqrt_nonneg T
  have hx0 : conePairing x' (entropyFiltration W c) = 0 := matrixEqZero_3 hZc hxNImpl hfix (submoduleMatrix_3 hc)
  have hA := powEqMatrix a (entropyFiltration W c)
  have hB := powEqMatrix x' (entropyFiltration W c)
  have he : 0 ≤ e := dist_nonneg.trans hd
  have hAB : |radius (a ⊞₂ entropyFiltration W c) - radius (x' ⊞₂ entropyFiltration W c)| ≤ e :=
    (abs_dist_sub_le (a ⊞₂ entropyFiltration W c) (x' ⊞₂ entropyFiltration W c) 0).trans hd
  have hB0 := valueNonneg (x' ⊞₂ entropyFiltration W c)
  have hA0Impl := valueNonneg (a ⊞₂ entropyFiltration W c)
  have frameInProof_3 : radius (x' ⊞₂ entropyFiltration W c) ≤ 3 * Real.sqrt T := by
    have hx2 : radius x' ^ 2 ≤ 4 * T := by
      have := mul_le_mul hnx hnx (valueNonneg x') (by positivity)
      nlinarith
    have hB2 : radius (x' ⊞₂ entropyFiltration W c) ^ 2 ≤ (3 * Real.sqrt T) ^ 2 := by
      rw [hB, hx0, hH]; nlinarith
    nlinarith
  have hsum : radius (a ⊞₂ entropyFiltration W c) + radius (x' ⊞₂ entropyFiltration W c) ≤ 6 * Real.sqrt T + e := by
    linarith [(abs_le.mp hAB).2]
  have hkeyImpl : |radius (a ⊞₂ entropyFiltration W c) ^ 2 - radius (x' ⊞₂ entropyFiltration W c) ^ 2| ≤ e * (6 * Real.sqrt T + e) := by
    rw [show radius (a ⊞₂ entropyFiltration W c) ^ 2 - radius (x' ⊞₂ entropyFiltration W c) ^ 2 =
        (radius (a ⊞₂ entropyFiltration W c) - radius (x' ⊞₂ entropyFiltration W c)) * (radius (a ⊞₂ entropyFiltration W c) + radius (x' ⊞₂ entropyFiltration W c)) by ring,
      abs_mul, abs_of_nonneg (add_nonneg hA0Impl hB0)]
    exact mul_le_mul hAB hsum (add_nonneg hA0Impl hB0) he
  have h2 : 2 * conePairing a (entropyFiltration W c) =
      (radius (a ⊞₂ entropyFiltration W c) ^ 2 - radius (x' ⊞₂ entropyFiltration W c) ^ 2) - (radius a ^ 2 - radius x' ^ 2) := by
    rw [hA, hB, hx0]; ring
  obtain ⟨k1Impl, k2Impl⟩ := abs_le.mp hkeyImpl
  obtain ⟨n1, n2Impl⟩ := abs_le.mp hn
  rw [abs_le]
  constructor <;> linarith

theorem distLeSqrt_4 {c : MixedSampleSpace → Δ} {Z : MixedSampleSpace → Θ} (hc : Loc c) (hZImpl : Loc Z) (hZc : Indep Z c)
    {a x' : W.M.F} (ha : a.firstMoment = 0) (hx' : x'.firstMoment = 0) (hxNImpl : IsPolarToInvariants x') (hfix : IsFixedByStabilizer Z x') {e e' T : ℝ}
    (hHc : H c ≤ T) (hna : radius a ≤ 2 * Real.sqrt T) (hnx : radius x' ≤ 2 * Real.sqrt T)
    (hd : dist (a ⊞₂ entropyFiltration W c) (x' ⊞₂ entropyFiltration W c) ≤ e) (hn : |radius a ^ 2 - radius x' ^ 2| ≤ e')
    {ρ : ℝ≥0} (hρ : 1 ≤ ρ) :
    dist (a ⊞₂ ρ • entropyFiltration W c) (x' ⊞₂ ρ • entropyFiltration W c) ^ 2 ≤ e' + 4 * e * Real.sqrt T := by
  have hH : radius (entropyFiltration W c) ^ 2 = H c := radius_sq_entropyFiltration_eq_entropy hc
  have logHeightInProof_9 : conePairing (entropyFiltration W c) (entropyFiltration W c) = H c := by rw [matrixEqPow, hH]
  have hx0 : conePairing x' (entropyFiltration W c) = 0 := matrixEqZero_3 hZc hxNImpl hfix (submoduleMatrix_3 hc)
  have primesInProof_24 : 1 + (ρ - 1) = ρ := add_tsub_cancel_of_le hρ
  have hMultiplicityEqBy : ((ρ - 1 : ℝ≥0) : ℝ) = (ρ : ℝ) - 1 := by rw [NNReal.coe_sub hρ, NNReal.coe_one]
  have algebraMapInProof_148 : (1 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have hdec := addIdentity_757 W hc hZc hxNImpl hfix (ρ - 1)
  rw [primesInProof_24] at hdec
  have hP : conePairing (a ⊞₂ ρ • entropyFiltration W c) (x' ⊞₂ entropyFiltration W c) + ((ρ : ℝ) - 1) * conePairing (a ⊞₂ ρ • entropyFiltration W c) (entropyFiltration W c) ≤
      conePairing (a ⊞₂ ρ • entropyFiltration W c) (x' ⊞₂ ρ • entropyFiltration W c) := by
    have := matrixBound (a ⊞₂ ρ • entropyFiltration W c) (x' ⊞₂ entropyFiltration W c) ((ρ - 1) • entropyFiltration W c)
    rwa [hdec, matrixIdentity_2, hMultiplicityEqBy] at this
  have hQ : conePairing a (x' ⊞₂ entropyFiltration W c) + ρ * H c ≤ conePairing (a ⊞₂ ρ • entropyFiltration W c) (x' ⊞₂ entropyFiltration W c) := by
    have := matrixBound (x' ⊞₂ entropyFiltration W c) a (ρ • entropyFiltration W c)
    rw [matrixIdentity_2, matrixIdentity _ (entropyFiltration W c), matrixIdentity_1262 W hc hZc hxNImpl hfix] at this
    rw [matrixIdentity a, matrixIdentity (a ⊞₂ ρ • entropyFiltration W c)]
    exact this
  have hR : conePairing a (entropyFiltration W c) + ρ * H c ≤ conePairing (a ⊞₂ ρ • entropyFiltration W c) (entropyFiltration W c) := by
    have := matrixBound (entropyFiltration W c) a (ρ • entropyFiltration W c)
    rw [matrixIdentity_2, logHeightInProof_9] at this
    rw [matrixIdentity a, matrixIdentity (a ⊞₂ ρ • entropyFiltration W c)]
    exact this
  have hR' : ((ρ : ℝ) - 1) * (conePairing a (entropyFiltration W c) + ρ * H c) ≤ ((ρ : ℝ) - 1) * conePairing (a ⊞₂ ρ • entropyFiltration W c) (entropyFiltration W c) :=
    mul_le_mul_of_nonneg_left hR (by linarith)
  have hS : radius a ^ 2 + conePairing a (entropyFiltration W c) - 2 * Real.sqrt T * e ≤ conePairing a (x' ⊞₂ entropyFiltration W c) := by
    have h1 := matrixBound a a (entropyFiltration W c)
    rw [matrixEqPow] at h1
    have h2 := matrixLeDist a (a ⊞₂ entropyFiltration W c) (x' ⊞₂ entropyFiltration W c)
    have h3 : radius a * dist (a ⊞₂ entropyFiltration W c) (x' ⊞₂ entropyFiltration W c) ≤ 2 * Real.sqrt T * e :=
      mul_le_mul hna hd dist_nonneg (by positivity)
    linarith
  have hNa : radius (a ⊞₂ ρ • entropyFiltration W c) ^ 2 = radius a ^ 2 + (ρ : ℝ) ^ 2 * H c + 2 * (ρ * conePairing a (entropyFiltration W c)) := by
    rw [powEqMatrix, valuationIdentity_3, matrixIdentity_2, mul_pow, hH]
  have isIntegralInProof_183 : radius (x' ⊞₂ ρ • entropyFiltration W c) ^ 2 = radius x' ^ 2 + (ρ : ℝ) ^ 2 * H c := by
    rw [powEqMatrix, valuationIdentity_3, matrixIdentity_2, mul_pow, hH, hx0]; ring
  rw [integrableOnEqIoi, hNa, isIntegralInProof_183]
  obtain ⟨n1, n2Impl⟩ := abs_le.mp hn
  nlinarith

theorem distIdentity_73 {X : MixedSampleSpace → Γ} {c : MixedSampleSpace → Δ} (hX : Loc X) (hc : Loc c) (hXc : Indep X c)
    {x x' : W.M.F} (hxNImpl : IsPolarToInvariants x) (matrixCondition_96 : IsPolarToInvariants x') (matrixCondition_101 : IsPolarToInvariants (x ⊞₂ x')) (hx : IsFixedByStabilizer X x) (hx' : IsFixedByStabilizer X x')
    (ρ : ℝ≥0) :
    dist (x ⊞₂ ρ • entropyFiltration W c) (x' ⊞₂ ρ • entropyFiltration W c) = dist x x' := by
  have h := (distIdentity_2 hXc hxNImpl matrixCondition_96 matrixCondition_101 hx hx' (submoduleMatrix_122 W hc ρ) (submoduleMatrix_122 W hc ρ)).1
  rw [dist_self] at h
  have h' : dist (x ⊞₂ ρ • entropyFiltration W c) (x' ⊞₂ ρ • entropyFiltration W c) ^ 2 = dist x x' ^ 2 := by rw [h]; ring
  exact (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).mp h'

theorem xIdentity_27 {X : MixedSampleSpace → Γ} {c : MixedSampleSpace → Δ} (hX : Loc X) (hc : Loc c) (hXc : Indep X c)
    {x : W.M.F} (hxNImpl : IsPolarToInvariants x) (hx : IsFixedByStabilizer X x) (ρ : ℝ≥0) :
    projFixedByStabilizer X (x ⊞₂ ρ • entropyFiltration W c) = x := by
  have hk : IsDeterminedBy (fun _ : MixedSampleSpace => ()) c := fun _ _ _ => rfl
  have h1 : IsDeterminedBy (pairVariables X fun _ : MixedSampleSpace => ()) X := fun _ _ h => by simp [pairVariables, h]
  rw [projMonoEq (ExportDependsOnTheory.submoduleInjective X (fun _ : MixedSampleSpace => ())) h1, distBoundUIdentityEq hXc hk hxNImpl hx (submoduleMatrix_122 W hc ρ),
    polynomialIffIdentity_2, (matrixConditionIffPolynomialIff _).mp (matrixCondition_77 W hc ρ), boxEqTop]

end ArtinLSeries.MatrixDimDimData
