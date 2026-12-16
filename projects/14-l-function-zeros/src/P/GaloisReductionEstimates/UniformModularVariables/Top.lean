module

public import P.GaloisPrimeEstimates.ScaleParameters.TowerConstants
import P.GaloisPrimeEstimates.ScaleParameters.DistLeAdd2
import P.BoxTileEstimates.RationalApproximation.MatrixBound2
import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.Matrix
import P.GaussianGeometryEstimates.BoundedFiltrationIntegrals.IsRat
import P.Framework.GaussianModelRealization.PartitionPaths.HIDependsOn
import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp
import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.Setoid
import P.Framework.PrimePowerFiltrations.EquivariantRules.Box
import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.ProjectionToBaseCongr
import P.Framework.SubmoduleSystems.CAT0Geometry.TendstoLimUnderEqGe2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.MatrixDimDimData.DigitsAddMulModSelfRightTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory RadialMetricAction

theorem addIdentity_851 {Q a b : ℕ} (hb : b < Q) : (a * Q + b) / Q = a ∧ (a * Q + b) % Q = b := by
  have hQ : 0 < Q := Nat.lt_of_le_of_lt (Nat.zero_le _) hb
  refine ⟨?_, ?_⟩
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hQ, Nat.div_eq_of_lt hb, Nat.zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]

theorem powStrictBound_64 {q₀ m k : ℕ} [NeZero q₀] (hmkImpl : m ≤ k) (c : ZMod (q₀ ^ k)) {x : ℕ} (hx : x < q₀ ^ m) :
    c.val / q₀ ^ m * q₀ ^ m + x < q₀ ^ k := by
  have hN : q₀ ^ k = q₀ ^ (k - m) * q₀ ^ m := by rw [← pow_add, Nat.sub_add_cancel hmkImpl]
  have hV : c.val / q₀ ^ m < q₀ ^ (k - m) :=
    Nat.div_lt_of_lt_mul (lt_of_lt_of_eq (ZMod.val_lt c) (by rw [hN, mul_comm]))
  calc c.val / q₀ ^ m * q₀ ^ m + x < c.val / q₀ ^ m * q₀ ^ m + q₀ ^ m := Nat.add_lt_add_left hx _
    _ = (c.val / q₀ ^ m + 1) * q₀ ^ m := by ring
    _ ≤ q₀ ^ (k - m) * q₀ ^ m := Nat.mul_le_mul_right _ hV
    _ = q₀ ^ k := hN.symm

def low (q₀ m k : ℕ) (c : ZMod (q₀ ^ k)) : ZMod (q₀ ^ m) := (c.val : ZMod (q₀ ^ m))

def top (q₀ m k : ℕ) (c : ZMod (q₀ ^ k)) (x : ZMod (q₀ ^ m)) : ZMod (q₀ ^ k) :=
  ((c.val / q₀ ^ m * q₀ ^ m + x.val : ℕ) : ZMod (q₀ ^ k))

section Digits

variable {q₀ m k : ℕ} [NeZero q₀]

theorem lowEqPow_2 (c : ZMod (q₀ ^ k)) : (low q₀ m k c).val = c.val % q₀ ^ m := by
  unfold low; rw [ZMod.val_natCast]

theorem valuationSubringEqOne_3 (hmkImpl : m ≤ k) (c : ZMod (q₀ ^ k)) (x : ZMod (q₀ ^ m)) :
    (top q₀ m k c x).val = c.val / q₀ ^ m * q₀ ^ m + x.val := by
  unfold top; rw [ZMod.val_natCast, Nat.mod_eq_of_lt (powStrictBound_64 hmkImpl c (ZMod.val_lt x))]

theorem adjoinEqTop_19 (hmkImpl : m ≤ k) (c : ZMod (q₀ ^ k)) (x : ZMod (q₀ ^ m)) :
    (top q₀ m k c x).val / q₀ ^ m = c.val / q₀ ^ m := by
  rw [valuationSubringEqOne_3 hmkImpl]; exact (addIdentity_851 (ZMod.val_lt x)).1

theorem topIdentity_87 (hmkImpl : m ≤ k) (c : ZMod (q₀ ^ k)) (x : ZMod (q₀ ^ m)) :
    (top q₀ m k c x).val % q₀ ^ m = x.val := by
  rw [valuationSubringEqOne_3 hmkImpl]; exact (addIdentity_851 (ZMod.val_lt x)).2

theorem topEqZMod (c : ZMod (q₀ ^ k)) (x : ZMod (q₀ ^ m)) :
    top q₀ m k c x + (((low q₀ m k c).val : ℤ) : ZMod (q₀ ^ k)) = c + (x.val : ZMod (q₀ ^ k)) := by
  rw [lowEqPow_2, Int.cast_natCast]
  unfold top
  rw [← Nat.cast_add]
  conv_rhs => rw [← ZMod.natCast_zmod_val c]
  rw [← Nat.cast_add]
  congr 1
  rw [Nat.add_right_comm, Nat.div_add_mod']

theorem injectiveGtTop (hmkImpl : m ≤ k) :
    Function.Injective fun p : ZMod (q₀ ^ k) × ZMod (q₀ ^ m) => (top q₀ m k p.1 p.2, low q₀ m k p.1) := by
  rintro ⟨c, x⟩ ⟨c', x'⟩ h
  simp only [Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  have e1 := congrArg ZMod.val h1
  have e2 : c.val % q₀ ^ m = c'.val % q₀ ^ m := by
    rw [← lowEqPow_2, ← lowEqPow_2, h2]
  have hdivImpl : c.val / q₀ ^ m = c'.val / q₀ ^ m := by
    rw [← adjoinEqTop_19 hmkImpl c x, ← adjoinEqTop_19 hmkImpl c' x', e1]
  have hc : c.val = c'.val :=
    calc c.val = c.val / q₀ ^ m * q₀ ^ m + c.val % q₀ ^ m := (Nat.div_add_mod' _ _).symm
      _ = c'.val / q₀ ^ m * q₀ ^ m + c'.val % q₀ ^ m := by rw [hdivImpl, e2]
      _ = c'.val := Nat.div_add_mod' _ _
  have hx : x.val = x'.val := by
    rw [← topIdentity_87 hmkImpl c x, ← topIdentity_87 hmkImpl c' x', e1]
  exact Prod.ext (ZMod.val_injective _ hc) (ZMod.val_injective _ hx)

end Digits

theorem matrixLeSqrt_3 (w : ZeroFreeHalfPlane.PairMemDomUpperData) {sc : UltrafilterTendstoAtTopRepData} {q₀ m k : ℕ} [NeZero q₀] (hmkImpl : m ≤ k)
    {a η : ℕ → ℝ → ℝ≥0} (J : w.AtTopMeasureCondition sc (q₀ ^ k) a) (J' : w.AtTopMeasureCondition sc (q₀ ^ k) η)
    (hle : ∀ j μ, a j μ ≤ η j μ) (prodMulDistribHprod : 4 * (q₀ : ℝ) ^ m ≤ sc.τ * (q₀ : ℝ) ^ k) {ε₀ : ℝ}
    (submoduleZMod_126 : ∀ X : MixedSampleSpace → ZMod (q₀ ^ k), IsUniformLocal X →
      conePairing (J'.Y X) (entropyFiltration w.A.toGaussianGeometry fun o => (X o).val / q₀ ^ m) ≤ ε₀)
    {M : MixedSampleSpace → ZMod (q₀ ^ k)} {X₀ : MixedSampleSpace → ZMod (q₀ ^ m)} (extInProof_17 : IsUniformLocal (pairVariables M X₀)) :
    conePairing (J.Y fun o => M o + ((X₀ o).val : ZMod (q₀ ^ k))) (entropyFiltration w.A.toGaussianGeometry M) ≤
      ε₀ + 1000 * sc.e * sc.T + 50 * sc.e * Real.sqrt sc.T := by
  classical
  set L := fun o => M o + ((X₀ o).val : ZMod (q₀ ^ k))
  set r : MixedSampleSpace → ZMod (q₀ ^ m) := fun o => low q₀ m k (M o)
  set L₀ : MixedSampleSpace → ZMod (q₀ ^ k) := fun o => top q₀ m k (M o) (X₀ o)
  set V : MixedSampleSpace → ℕ := fun o => (L₀ o).val / q₀ ^ m
  have boundedDegree_139 : IsUniformLocal M := submoduleSubmoduleHA extInProof_17
  have hML : Loc M := boundedDegree_139.1
  have pairInProof_27 : IsUniformLocal (pairVariables L₀ r) :=
    submoduleIndep extInProof_17 (Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (injectiveGtTop hmkImpl)))
  obtain ⟨hIndepIff_6, hruImpl, hind⟩ := indepIff.mp pairInProof_27
  have hAevalDistinct : Loc r := hruImpl.1
  have hrM : IsDeterminedBy r M := fun ω ω' h => by
    show low q₀ m k (M ω) = low q₀ m k (M ω'); rw [h]
  have hDivAddMod : IsDeterminedBy V L₀ := fun ω ω' h => by
    show (L₀ ω).val / q₀ ^ m = (L₀ ω').val / q₀ ^ m; rw [h]
  have hVMemL : Loc V := Loc.rootSharpMordellConjecture hIndepIff_6.1 hDivAddMod
  have frInProof_3 : ∀ o, V o = (M o).val / q₀ ^ m := fun o => adjoinEqTop_19 hmkImpl (M o) (X₀ o)
  have hN : Real.log ((q₀ ^ k : ℕ) : ℝ) ≤ sc.T := J.hCardBound
  have housePhase : H M = Real.log ((q₀ ^ k : ℕ) : ℝ) := by rw [boundedDegree_139.H, ZMod.card]
  have coeffCondition_100 : H r ≤ sc.G := le_trans (logIdentityCardBoundLe hML hrM) (by rw [housePhase]; exact hN.trans sc.maxBound)
  have hHV : H V ≤ sc.T := le_trans (logIdentityCardBoundLe hIndepIff_6.1 hDivAddMod) (by rw [hIndepIff_6.H, ZMod.card]; exact hN)
  have hNLeAdd : radius (entropyFiltration w.A.toGaussianGeometry M) ≤ √sc.T := by
    rw [← Real.sqrt_sq (valueNonneg _), radius_sq_entropyFiltration_eq_entropy hML, housePhase]; exact Real.sqrt_le_sqrt hN
  have h1 := RadialMetricAction.matrixBound (entropyFiltration w.A.toGaussianGeometry M) (entropyFiltration w.A.toGaussianGeometry r) (J.Y L)
  have h2 : conePairing (entropyFiltration w.A.toGaussianGeometry M) (entropyFiltration w.A.toGaussianGeometry r) = H r := conePairing_eq_entropy_of_isDeterminedBy hML hrM
  let infinitePlaceInProof : ZMod (q₀ ^ m) → ℤ := fun c => (c.val : ℤ)
  have hκ : ∀ c, |((infinitePlaceInProof c : ℤ) : ℝ)| ≤ sc.τ * ((q₀ ^ k : ℕ) : ℝ) / 4 := by
    intro c
    have hc : (c.val : ℝ) < (q₀ : ℝ) ^ m := by exact_mod_cast ZMod.val_lt c
    show |((c.val : ℤ) : ℝ)| ≤ _
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
    push_cast
    linarith
  have hsh := PairMemDomUpperData.AtTopMeasureCondition.distLeMul_9 w J hIndepIff_6 hAevalDistinct hind coeffCondition_100 infinitePlaceInProof hκ
  have hLeq : mvPolynomialPolynomial_2 L₀ (infinitePlaceInProof ∘ r) = L := by
    funext o; exact topEqZMod (M o) (X₀ o)
  rw [hLeq] at hsh
  have h3 := RadialMetricAction.matrixLeDist_2 (entropyFiltration w.A.toGaussianGeometry M) (entropyFiltration w.A.toGaussianGeometry r ⊞₂ J.Y L)
    (entropyFiltration w.A.toGaussianGeometry r ⊞₂ J.Y L₀)
  have h4 : dist (entropyFiltration w.A.toGaussianGeometry r ⊞₂ J.Y L) (entropyFiltration w.A.toGaussianGeometry r ⊞₂ J.Y L₀) ≤ 50 * sc.e := by
    rw [boxMidIdentityEq (entropyFiltration w.A.toGaussianGeometry r), boxMidIdentityEq (entropyFiltration w.A.toGaussianGeometry r)]; exact hsh
  have hprodImpl : radius (entropyFiltration w.A.toGaussianGeometry M) *
      dist (entropyFiltration w.A.toGaussianGeometry r ⊞₂ J.Y L) (entropyFiltration w.A.toGaussianGeometry r ⊞₂ J.Y L₀) ≤ √sc.T * (50 * sc.e) :=
    mul_le_mul hNLeAdd h4 dist_nonneg (Real.sqrt_nonneg _)
  have hRMembership_2 : Indep r V := hind.symm.mono (submoduleInjectiveSubmodule r) hDivAddMod
  have hFLeM_2 : entropyFiltration w.A.toGaussianGeometry M = entropyFiltration w.A.toGaussianGeometry r ⊞₂ entropyFiltration w.A.toGaussianGeometry V := by
    rw [← (entropyFiltration_pair_and_orthogonal_of_indep hRMembership_2).1]
    refine leAntisymmSetoidBoundEq (fun ω ω' h => ?_) (fun ω ω' h => ?_)
    · have h' : r ω = r ω' ∧ V ω = V ω' := Prod.mk.inj h
      have e1 : (M ω).val % q₀ ^ m = (M ω').val % q₀ ^ m :=
        (lowEqPow_2 (M ω)).symm.trans ((congrArg ZMod.val h'.1).trans (lowEqPow_2 (M ω')))
      have e2 : (M ω).val / q₀ ^ m = (M ω').val / q₀ ^ m := (frInProof_3 ω).symm.trans (h'.2.trans (frInProof_3 ω'))
      refine ZMod.val_injective _ ?_
      calc (M ω).val = (M ω).val / q₀ ^ m * q₀ ^ m + (M ω).val % q₀ ^ m := (Nat.div_add_mod' _ _).symm
        _ = (M ω').val / q₀ ^ m * q₀ ^ m + (M ω').val % q₀ ^ m := by rw [e1, e2]
        _ = (M ω').val := Nat.div_add_mod' _ _
    · show (r ω, V ω) = (r ω', V ω')
      rw [Prod.mk.injEq]
      exact ⟨by show low q₀ m k (M ω) = low q₀ m k (M ω'); rw [h], by rw [frInProof_3, frInProof_3, h]⟩
  have logInProof_154 := (IndepIsDenseTheory.distIdentity_51 (W := w.A.toGaussianGeometry) hind.symm (matrixCondition hAevalDistinct) (submoduleMatrix_3 hAevalDistinct)
    (IsFixedByStabilizer.mono (submoduleMatrix_3 hVMemL) hDivAddMod) (J.fix L₀ hIndepIff_6) 1 1).1
  simp only [one_smul, NNReal.coe_one, one_mul] at logInProof_154
  rw [radius_sq_entropyFiltration_eq_entropy hAevalDistinct] at logInProof_154
  have h5 : conePairing (entropyFiltration w.A.toGaussianGeometry M) (entropyFiltration w.A.toGaussianGeometry r ⊞₂ J.Y L₀) =
      H r + conePairing (J.Y L₀) (entropyFiltration w.A.toGaussianGeometry V) := by
    rw [hFLeM_2, matrixIdentity (J.Y L₀)]
    linarith [logInProof_154]
  have hmono := ArtinLSeries.MatrixDimDimData.matrixBound_165 w J J' hle hIndepIff_6 hVMemL hHV
  have hf : conePairing (J'.Y L₀) (entropyFiltration w.A.toGaussianGeometry V) ≤ ε₀ := submoduleZMod_126 L₀ hIndepIff_6
  rw [matrixIdentity]
  linarith [(abs_sub_le_iff.mp h3).1]

end ArtinLSeries.MatrixDimDimData.DigitsAddMulModSelfRightTheory
