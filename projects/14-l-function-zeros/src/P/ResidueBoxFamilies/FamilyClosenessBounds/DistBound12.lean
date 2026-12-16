module

public import P.ResidueBoxFamilies.ResidueFamilyEstimates.EtaleCoordinatesCondition
public import P.ResidueBoxFamilies.FamilyOperations.Restrict
public import P.ResidueBoxFamilies.FamilyClosenessBounds.SmulIdentity
public import P.ResidueBoxFamilies.FamilyClosenessBounds.ProductSubmodules
public import P.ResidueBoxFamilies.UniformVariables.DistBound
public import P.ResidueBoxFamilies.UniformVariables.DistBound2
public import P.ResidueBoxFamilies.FamilyClosenessBounds.DistBound13
public import P.ResidueBoxFamilies.FamilyClosenessBounds.DistBound10
public import P.ResidueBoxFamilies.FamilyClosenessBounds.PowBound2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.ResidueFamilyEstimates

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {q Q : ℕ} [NeZero q] [NeZero Q] {a b : ℕ → ℝ → ℝ≥0}

namespace PrimeNeZeroLamSideData

theorem addGt_154 {Θ R : Type} [Fintype Θ] [AddGroup Θ] [Fintype R] (h : R → Θ) {Y : MixedSampleSpace → Θ × R}
    (hY : IsUniformLocal Y) : IsUniformLocal fun o => (Y o).1 + h (Y o).2 := by
  have hp : IsUniformLocal (pairVariables (fun o => (Y o).1) (fun o => (Y o).2)) := hY
  have := (Indep.mvPolynomialDvdAeval (submoduleSubmoduleHA hp) (indepIff.1 hp).2.2 fun c => Equiv.addRight (h c)).1
  simpa using this

theorem indicatorLeSelf {Θ R : Type} [Fintype Θ] [Fintype R] {Y : MixedSampleSpace → Θ × R} (hY : IsUniformLocal Y) :
    IsUniformLocal fun o => (Y o).2 :=
  submoduleHASubmodule (E := fun o => (Y o).1) (E' := fun o => (Y o).2) hY

theorem computableGt_18 {Θ R : Type} [Fintype Θ] [Fintype R] {Y : MixedSampleSpace → Θ × R} (hY : IsUniformLocal Y) :
    IsUniformLocal fun o => (Y o).1 :=
  submoduleSubmoduleHA (E := fun o => (Y o).1) (E' := fun o => (Y o).2) hY

end PrimeNeZeroLamSideData

theorem distBound_289 {g : ℕ → ℝ → ℝ≥0} (hagImpl : ∀ m μ, a m μ ≤ g m μ) (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q)
    (hLogLePow_11 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) (hT : TendstoNhdsCondition sc) (lab_2 : w.AtTopMeasureCondition sc Q a) (CoprimeSupportSupMatrixToEData : w.AtTopMeasureCondition sc Q g)
    {Q' : ℕ} [NeZero Q'] (hQ' : (Q : ℝ) * sc.T ^ 10 ≤ Q') (hLogLePow_19 : Real.log Q' ≤ sc.T ^ (1 / 1000 : ℝ)) (zMod_285 : w.AtTopMeasureCondition sc Q' a) {ζ : NeZeroFamZModCellData w sc q a}
    (hζ : NeZeroSubmoduleZModData ζ) {B : MixedSampleSpace → ZMod Q} {X : MixedSampleSpace → ZMod q} (hBX : IsUniformLocal fun o => (B o, X o)) :
    dist (ζ.Y X ⊞₂ CoprimeSupportSupMatrixToEData.Y B) (lab_2.Y (fun o => B o + ((X o).val : ZMod Q)) ⊞₂ CoprimeSupportSupMatrixToEData.Y B) ≤ oneInProof sc 1 := by
  classical
  have hderivPowAt : (8 : ℝ) ^ 24 ≤ sc.T :=
    ((pow_le_pow_left₀ (by norm_num) (by norm_num : (8 : ℝ) ≤ 10) 24).trans
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : 24 ≤ 5000))).trans hT.1
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) hderivPowAt
  have hT0Impl : 0 < sc.T := by linarith only [coefficientNormInProof]
  obtain ⟨W, hIsUnitEqBy, coeffReverse⟩ := isRatLeSqrt (ZMod Q') hBX.1
  have hValuationIdentity_5 : IsUniformLocal fun o => (W o, (B o, X o)) := indepIff.2 ⟨hIsUnitEqBy, hBX, coeffReverse⟩
  have inlInr_6 : ∀ Y : MixedSampleSpace → ZMod Q' × (ZMod Q × ZMod q), IsUniformLocal Y →
      IsUniformLocal fun o => (Y o).1 + (((Y o).2.2).val : ZMod Q') + (((Y o).2.1).val : ZMod Q') := by
    intro Y hY
    have h := PrimeNeZeroLamSideData.addGt_154 (fun r : ZMod Q × ZMod q => ((r.2.val : ZMod Q') + (r.1.val : ZMod Q'))) hY
    simpa only [add_assoc] using h
  have uH : ∀ Y : MixedSampleSpace → ZMod Q' × (ZMod Q × ZMod q), IsUniformLocal Y →
      IsUniformLocal fun o => (Y o).1 + (((Y o).2.2).val : ZMod Q') := fun Y hY =>
    PrimeNeZeroLamSideData.addGt_154 (fun r : ZMod Q × ZMod q => (r.2.val : ZMod Q')) hY
  have hSubmoduleZMod : ∀ Y : MixedSampleSpace → ZMod Q' × (ZMod Q × ZMod q), IsUniformLocal Y →
      IsUniformLocal fun o => (Y o).2.1 + (((Y o).2.2).val : ZMod Q) := fun Y hY =>
    PrimeNeZeroLamSideData.addGt_154 (fun x : ZMod q => (x.val : ZMod Q)) (PrimeNeZeroLamSideData.indicatorLeSelf hY)
  have mvPolynomialInProof_1031 : ∀ Y : MixedSampleSpace → ZMod Q' × (ZMod Q × ZMod q), IsUniformLocal Y → IsUniformLocal fun o => (Y o).2.1 := fun Y hY =>
    PrimeNeZeroLamSideData.computableGt_18 (PrimeNeZeroLamSideData.indicatorLeSelf hY)
  have hUMemZ : ∀ Y : MixedSampleSpace → ZMod Q' × (ZMod Q × ZMod q), IsUniformLocal Y → IsUniformLocal fun o => (Y o).2.2 := fun Y hY =>
    PrimeNeZeroLamSideData.indicatorLeSelf (PrimeNeZeroLamSideData.indicatorLeSelf hY)
  let hcoordEach : FamImpl w (ZMod Q' × (ZMod Q × ZMod q)) := zMod_285.toNeZeroSubmoduleZModDigitsData.toFamImpl.comapSubmodule
    (fun y => y.1 + ((y.2.2).val : ZMod Q') + ((y.2.1).val : ZMod Q')) inlInr_6
  let H1 : FamImpl w (ZMod Q' × (ZMod Q × ZMod q)) := zMod_285.toNeZeroSubmoduleZModDigitsData.toFamImpl.comapSubmodule
    (fun y => y.1 + ((y.2.2).val : ZMod Q')) uH
  let famZMod_34 : FamImpl w (ZMod Q' × (ZMod Q × ZMod q)) := lab_2.toNeZeroSubmoduleZModDigitsData.toFamImpl.comapSubmodule
    (fun y => y.2.1 + ((y.2.2).val : ZMod Q)) hSubmoduleZMod
  let submonoidInProof : FamImpl w (ZMod Q' × (ZMod Q × ZMod q)) := CoprimeSupportSupMatrixToEData.toNeZeroSubmoduleZModDigitsData.toFamImpl.comapSubmodule (fun y => y.2.1) mvPolynomialInProof_1031
  let SubmoduleMatrixCondition_2 : FamImpl w (ZMod Q' × (ZMod Q × ZMod q)) := ζ.toFamImpl.comapSubmodule (fun y => y.2.2) hUMemZ
  have hDistGtToNNReal : ∀ (ρ : ℝ≥0) (y : FamImpl w (ZMod Q' × (ZMod Q × ZMod q)))
      (Y : MixedSampleSpace → ZMod Q' × (ZMod Q × ZMod q)),
      IsUniformLocal Y → IsFixedByStabilizer (fun o => (Y o).2) (y.Y Y) → (toExtLeMatrix ρ Prod.fst Prod.snd y).Y Y = y.Y Y := by
    intro ρ y Y hY hfix
    have hp : IsUniformLocal (pairVariables (fun o => (Y o).1) (fun o => (Y o).2)) := hY
    exact hZSubmoduleMatrixEq ρ (fun u v h => Prod.ext (congrArg Prod.fst h) (congrArg Prod.snd h)) y Y hY
      (indepIff.1 hp).2.2 (submoduleMatrix_41 _) hfix valueEqZero_85 (y.mean Y hY) (xIdentity _).symm
  have hSubmoduleMatrixIdentity_83 : ∀ Y : MixedSampleSpace → ZMod Q' × (ZMod Q × ZMod q), IsUniformLocal Y → IsFixedByStabilizer (fun o => (Y o).2) (famZMod_34.Y Y) :=
    fun Y hY => IsFixedByStabilizer.mono (lab_2.fix _ (hSubmoduleZMod Y hY)) (dependsOnGt _ (fun r : ZMod Q × ZMod q => r.1 + (r.2.val : ZMod Q)))
  have hSubmoduleMatrixIdentity_88 : ∀ Y : MixedSampleSpace → ZMod Q' × (ZMod Q × ZMod q), IsUniformLocal Y → IsFixedByStabilizer (fun o => (Y o).2) (submonoidInProof.Y Y) :=
    fun Y hY => IsFixedByStabilizer.mono (CoprimeSupportSupMatrixToEData.fix _ (mvPolynomialInProof_1031 Y hY)) (dependsOnGt _ (fun r : ZMod Q × ZMod q => r.1))
  have hSubmoduleMatrixIdentity_91 : ∀ Y : MixedSampleSpace → ZMod Q' × (ZMod Q × ZMod q), IsUniformLocal Y → IsFixedByStabilizer (fun o => (Y o).2) (SubmoduleMatrixCondition_2.Y Y) :=
    fun Y hY => IsFixedByStabilizer.mono (ζ.fix _ (hUMemZ Y hY)) (dependsOnGt _ (fun r : ZMod Q × ZMod q => r.2))
  have hsTImpl : (2 : ℝ) ≤ √sc.T := (Real.le_sqrt (by norm_num) hT0Impl.le).2 (by nlinarith only [hderivPowAt])
  have hLogEqBy_200 : Real.log Q' ≤ sc.T / 2 := by
    have h1 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
    rw [← Real.sqrt_eq_rpow] at h1
    nlinarith only [hLogLePow_19, h1, hsTImpl, Real.mul_self_sqrt hT0Impl.le]
  have hLeMulOfOneLeRightIdentity_2 : (q : ℝ) * sc.T ^ 10 ≤ Q' :=
    hQ.trans (le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ coefficientNormInProof)) hQ')
  have hA1 : CondSuccCondition (distDistBound 1 Prod.fst hcoordEach) (distDistBound 1 Prod.fst famZMod_34) (2 / sc.T) := by
    intro Y hY
    have h := LeOneAddRightTheory.distBound_226 hQ hQ' hLogLePow_19 hT lab_2 zMod_285 (W := fun o => (Y o).1)
      (B := fun o => (Y o).2.1) (X := fun o => (Y o).2.2) hY
    show dist (hcoordEach.Y Y ⊞₂ (1 : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry fun o => (Y o).1)
      (famZMod_34.Y Y ⊞₂ (1 : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry fun o => (Y o).1) ≤ 2 / sc.T
    rw [one_smul]
    exact h
  have hN1 : CondSuccCondition (toExtLeMatrix 1 Prod.fst Prod.snd hcoordEach) famZMod_34 (2 / sc.T) := by
    intro Y hY
    have h := CondSuccCondition.univCard 1 (CondSuccCondition.distDistBound 1 Prod.snd hA1) Y hY
    rw [← hDistGtToNNReal 1 famZMod_34 Y hY (hSubmoduleMatrixIdentity_83 Y hY)]
    exact h
  have hN2 : CondSuccCondition (toExtLeMatrix 1 Prod.fst Prod.snd submonoidInProof) submonoidInProof (2 / sc.T) := by
    intro Y hY
    rw [hDistGtToNNReal 1 submonoidInProof Y hY (hSubmoduleMatrixIdentity_88 Y hY), dist_self]
    positivity
  have hA3 : CondSuccCondition (distDistBound 1 Prod.fst H1) (distDistBound 1 Prod.fst SubmoduleMatrixCondition_2) (1 / sc.T) := by
    intro Y hY
    have hp : IsUniformLocal (pairVariables (fun o => (Y o).1) (fun o => (Y o).2)) := hY
    have indepInProof_42 : IsUniformLocal fun o => ((Y o).1, (Y o).2.2) :=
      indepIff.2 ⟨PrimeNeZeroLamSideData.computableGt_18 hY, hUMemZ Y hY, Indep.mono (indepIff.1 hp).2.2 (submoduleInjectiveSubmodule _)
        (dependsOnGt _ (fun r : ZMod Q × ZMod q => r.2))⟩
    have h := ζ.cell Q' hLeMulOfOneLeRightIdentity_2 hLogEqBy_200 zMod_285 (fun o => (Y o).1) (fun o => (Y o).2.2) indepInProof_42
    have hsh : mvPolynomialPolynomial_2 (fun o => (Y o).1) (lieLeNorm fun o => (Y o).2.2) = fun o => (Y o).1 + (((Y o).2.2).val : ZMod Q') := by
      funext o
      simp [mvPolynomialPolynomial_2, lieLeNorm]
    rw [hsh] at h
    show dist (H1.Y Y ⊞₂ (1 : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry fun o => (Y o).1)
      (SubmoduleMatrixCondition_2.Y Y ⊞₂ (1 : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry fun o => (Y o).1) ≤ 1 / sc.T
    rw [one_smul]
    exact h
  have hPowBound_4 : CondSuccCondition (toExtLeMatrix 1 Prod.fst Prod.snd H1) SubmoduleMatrixCondition_2 (2 / sc.T) := by
    intro Y hY
    have h := CondSuccCondition.univCard 1 (CondSuccCondition.distDistBound 1 Prod.snd hA3) Y hY
    rw [← hDistGtToNNReal 1 SubmoduleMatrixCondition_2 Y hY (hSubmoduleMatrixIdentity_91 Y hY)]
    exact h.trans (div_le_div_of_nonneg_right (by norm_num) hT0Impl.le)
  have extInProof_11 : CondSuccCondition (add hcoordEach submonoidInProof) (add H1 submonoidInProof) (100 / sc.T) := fun Y hY =>
    LeOneAddRightTheory.distBound_234 hagImpl hQ' hT zMod_285 CoprimeSupportSupMatrixToEData (W := fun o => (Y o).1) (B := fun o => (Y o).2.1)
      (X := fun o => (Y o).2.2) hY
  have hM1 := LeOneAddRightTheory.distBound_104 (y₁ := hcoordEach) (y₂ := submonoidInProof) (famZMod_33 := famZMod_34) (y₂' := submonoidInProof)
    (ε := 2 / sc.T) (s := sc.T ^ (-(3 / 4 : ℝ))) (by positivity) (by positivity) hN1 hN2 hValuationIdentity_5
    (LeOneAddRightTheory.distBound_186 hagImpl hQ hLogLePow_11 hT lab_2 CoprimeSupportSupMatrixToEData hQ' hLogLePow_19 zMod_285 hζ hValuationIdentity_5)
  have hM2 := LeOneAddRightTheory.distBound_104 (y₁ := H1) (y₂ := submonoidInProof) (famZMod_33 := SubmoduleMatrixCondition_2) (y₂' := submonoidInProof)
    (ε := 2 / sc.T) (s := sc.T ^ (-(3 / 4 : ℝ))) (by positivity) (by positivity) hPowBound_4 hN2 hValuationIdentity_5
    (LeOneAddRightTheory.distBound_213 hLeMulOfOneLeRightIdentity_2 hLogLePow_19 hT CoprimeSupportSupMatrixToEData zMod_285 hζ hValuationIdentity_5)
  have hS := CondSuccCondition.toExtLeMatrix 2 Prod.fst Prod.snd extInProof_11 _ hValuationIdentity_5
  have hPowIdentity_150 : radius (famZMod_34.Y fun o => (W o, (B o, X o))) ^ 2 ≤ 2 * sc.T ^ (1 / 1000 : ℝ) :=
    LeOneAddRightTheory.powBoundInProof_245 hT lab_2 (hSubmoduleZMod _ hValuationIdentity_5)
  have realInProof_41 : radius (submonoidInProof.Y fun o => (W o, (B o, X o))) ^ 2 ≤ 2 * sc.T ^ (1 / 1000 : ℝ) :=
    LeOneAddRightTheory.powBoundInProof_245 hT CoprimeSupportSupMatrixToEData (mvPolynomialInProof_1031 _ hValuationIdentity_5)
  have hInlEqBy_3 : radius (SubmoduleMatrixCondition_2.Y fun o => (W o, (B o, X o))) ^ 2 ≤ 2 * sc.T ^ (1 / 1000 : ℝ) :=
    LeOneAddRightTheory.powBoundInProof_494 hT lab_2 hζ (hUMemZ _ hValuationIdentity_5)
  have hdn : ∀ x y : w.A.M.F, dist x y ^ 2 ≤ 2 * (radius x ^ 2 + radius y ^ 2) := by
    intro x y
    have h1 := dist_triangle x 0 y
    have h2 : dist (0 : w.A.M.F) y = radius y := dist_comm _ _
    have h0 : dist x 0 = radius x := rfl
    have hx : 0 ≤ radius x := dist_nonneg
    have hy : 0 ≤ radius y := dist_nonneg
    have hd : 0 ≤ dist x y := dist_nonneg
    nlinarith [sq_nonneg (radius x - radius y)]
  set N : ℝ := sc.T ^ (1 / 1000 : ℝ) with hXIdentity_2
  set u : ℝ := sc.T ^ (-(1 / 24 : ℝ)) with hu
  have hu0 : 0 < u := Real.rpow_pos_of_pos hT0Impl _
  have hGenEqBy : ∀ k : ℕ, u ^ k = sc.T ^ (-(1 / 24 : ℝ) * k) := fun k => by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul hT0Impl.le]
  have hPowEqRpowNegOne_2 : u ^ 24 = sc.T⁻¹ := by rw [hGenEqBy]; norm_num; exact Real.rpow_neg_one _
  have hPowIdentity_249 : u ^ 18 = sc.T ^ (-(3 / 4 : ℝ)) := by rw [hGenEqBy]; norm_num
  have hCardEqBy_14 : u ^ 8 = oneInProof sc 1 := by rw [hGenEqBy, oneInProof, pow_one]; norm_num
  have hN1 : 1 ≤ N := Real.one_le_rpow coefficientNormInProof (by norm_num)
  have hNu : N * u ≤ 1 := by
    rw [hXIdentity_2, hu, ← Real.rpow_add hT0Impl]
    exact Real.rpow_le_one_of_one_le_of_nonpos coefficientNormInProof (by norm_num)
  have hPowEqPowLePowOfLeOne_4 : u ≤ 1 / 8 := by
    by_contra h
    push_neg at h
    have h1 := pow_lt_pow_left₀ h (by norm_num) (by norm_num : (24 : ℕ) ≠ 0)
    rw [hPowEqRpowNegOne_2] at h1
    have h2 : sc.T⁻¹ ≤ ((8 : ℝ) ^ 24)⁻¹ := inv_anti₀ (by positivity) hderivPowAt
    have h3 : ((1 : ℝ) / 8) ^ 24 = ((8 : ℝ) ^ 24)⁻¹ := by norm_num
    linarith only [h1, h2, h3]
  have hε : 2 / sc.T = 2 * u ^ 24 := by rw [hPowEqRpowNegOne_2, div_eq_mul_inv]
  have hPowEqLeSelfPow_12 : u ^ 5 ≤ 1 / 24 := (pow_le_pow_left₀ hu0.le hPowEqPowLePowOfLeOne_4 5).trans (by norm_num)
  have hPowEqPowLePowLeft_38 : u ^ 30 ≤ 1 / 16 := (pow_le_pow_left₀ hu0.le hPowEqPowLePowOfLeOne_4 30).trans (by norm_num)
  have hPowEqPowLePowLeft_20 : u ^ 16 ≤ 1 / 200 := (pow_le_pow_left₀ hu0.le hPowEqPowLePowOfLeOne_4 16).trans (by norm_num)
  have hPowEqLeTrans_113 : u ^ 18 ≤ N := le_trans (pow_le_one₀ hu0.le (hPowEqPowLePowOfLeOne_4.trans (by norm_num))) hN1
  have key : ∀ d D : ℝ, 0 ≤ d → D ^ 2 ≤ 8 * N →
      d ^ 2 ≤ sc.T ^ (-(3 / 4 : ℝ)) + 4 * (2 / sc.T) * √(D ^ 2 + sc.T ^ (-(3 / 4 : ℝ))) + 4 * (2 / sc.T) ^ 2 →
      d ≤ 2 * u ^ 9 := by
    intro d D hd hD h
    rw [← hPowIdentity_249, hε] at h
    have hsq : √(D ^ 2 + u ^ 18) ≤ 3 * N := by
      calc √(D ^ 2 + u ^ 18) ≤ √((3 * N) ^ 2) := Real.sqrt_le_sqrt (by nlinarith only [hD, hPowEqLeTrans_113, hN1])
        _ = 3 * N := Real.sqrt_sq (by positivity)
    have e1 : 4 * (2 * u ^ 24) * √(D ^ 2 + u ^ 18) ≤ u ^ 18 := by
      calc 4 * (2 * u ^ 24) * √(D ^ 2 + u ^ 18) ≤ 4 * (2 * u ^ 24) * (3 * N) := by gcongr
        _ = 24 * u ^ 5 * u ^ 18 * (N * u) := by ring
        _ ≤ 24 * (1 / 24) * u ^ 18 * 1 := by gcongr
        _ = u ^ 18 := by ring
    have e2 : 4 * (2 * u ^ 24) ^ 2 ≤ u ^ 18 := by
      calc 4 * (2 * u ^ 24) ^ 2 = 16 * u ^ 30 * u ^ 18 := by ring
        _ ≤ 16 * (1 / 16) * u ^ 18 := by gcongr
        _ = u ^ 18 := by ring
    have h3 : d ^ 2 ≤ (2 * u ^ 9) ^ 2 := by nlinarith only [h, e1, e2, pow_pos hu0 18]
    exact (pow_le_pow_iff_left₀ hd (by positivity) two_ne_zero).1 h3
  have hD1 : dist (famZMod_34.Y fun o => (W o, (B o, X o))) (submonoidInProof.Y fun o => (W o, (B o, X o))) ^ 2 ≤ 8 * N := by
    have := hdn (famZMod_34.Y fun o => (W o, (B o, X o))) (submonoidInProof.Y fun o => (W o, (B o, X o)))
    linarith only [this, hPowIdentity_150, realInProof_41]
  have hD2Impl : dist (SubmoduleMatrixCondition_2.Y fun o => (W o, (B o, X o))) (submonoidInProof.Y fun o => (W o, (B o, X o))) ^ 2 ≤ 8 * N := by
    have := hdn (SubmoduleMatrixCondition_2.Y fun o => (W o, (B o, X o))) (submonoidInProof.Y fun o => (W o, (B o, X o)))
    linarith only [this, hInlEqBy_3, realInProof_41]
  have k1Impl := key _ _ dist_nonneg hD1 hM1
  have k2Impl := key _ _ dist_nonneg hD2Impl hM2
  change dist ((add SubmoduleMatrixCondition_2 submonoidInProof).Y fun o => (W o, (B o, X o))) ((add famZMod_34 submonoidInProof).Y fun o => (W o, (B o, X o))) ≤ oneInProof sc 1
  rw [← hCardEqBy_14]
  have hS' : dist ((toExtLeMatrix 2 Prod.fst Prod.snd (add H1 submonoidInProof)).Y fun o => (W o, (B o, X o)))
      ((toExtLeMatrix 2 Prod.fst Prod.snd (add hcoordEach submonoidInProof)).Y fun o => (W o, (B o, X o))) ≤ 100 * u ^ 24 := by
    rw [dist_comm, hPowEqRpowNegOne_2, ← div_eq_mul_inv]
    exact hS
  have matrixIdentity_41 := k2Impl
  rw [dist_comm] at matrixIdentity_41
  calc _ ≤ _ := dist_triangle4 _ ((toExtLeMatrix 2 Prod.fst Prod.snd (add H1 submonoidInProof)).Y fun o => (W o, (B o, X o)))
        ((toExtLeMatrix 2 Prod.fst Prod.snd (add hcoordEach submonoidInProof)).Y fun o => (W o, (B o, X o))) _
    _ ≤ 2 * u ^ 9 + 100 * u ^ 24 + 2 * u ^ 9 := by gcongr
    _ = u ^ 8 * (4 * u + 100 * u ^ 16) := by ring
    _ ≤ u ^ 8 * 1 := by
        gcongr
        nlinarith only [hPowEqPowLePowOfLeOne_4, hPowEqPowLePowLeft_20]
    _ = u ^ 8 := by ring

end ArtinLSeries.ResidueFamilyEstimates
