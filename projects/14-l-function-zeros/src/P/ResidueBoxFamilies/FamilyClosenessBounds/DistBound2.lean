module
public import P.ResidueBoxFamilies.CoefficientNets.ArtinLSeries
public import P.GaloisPrimeEstimates.ScaleParameters.LamCondition
public import P.ResidueBoxFamilies.ResidueFamilyEstimates.EtaleCoordinatesCondition
public import P.ResidueBoxFamilies.FamilyOperations.Restrict
public import P.ResidueBoxFamilies.FamilyClosenessBounds.ProductSubmodules
public import P.ResidueBoxFamilies.FamilyClosenessBounds.SmulIdentity
public import P.ResidueBoxFamilies.FamilyClosenessBounds.DistBound10
public import P.ResidueBoxFamilies.FamilyClosenessBounds.IndepCondition
public import P.ResidueBoxFamilies.FamilyClosenessBounds.TgLam
public import P.ResidueBoxFamilies.FamilyClosenessBounds.DistLeMul
public import P.ResidueBoxFamilies.FamilyClosenessBounds.DistBound7
public import P.ResidueBoxFamilies.FamilyClosenessBounds.DistBound11
public import P.ResidueBoxFamilies.FamilyClosenessBounds.DistBound3
public import P.ResidueBoxFamilies.FamilyClosenessBounds.DistLePow
public import P.ResidueBoxFamilies.FamilyClosenessBounds.MatrixIdentity
public import P.ResidueBoxFamilies.FamilyClosenessBounds.PowLeMatrix
public import P.ResidueBoxFamilies.FamilyClosenessBounds.PowBound
public import P.ResidueBoxFamilies.FamilyClosenessBounds.DistFix
public import P.ResidueBoxFamilies.FamilyClosenessBounds.PowLeMatrix2
import P.Framework.SubmoduleSystems.CAT0Geometry.TendstoLimUnderEqGe2


@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section


namespace ArtinLSeries.CoefficientNets.TilesHXTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {grImpl : TendstoFinsetSumCondition} {q q' : ℕ} [NeZero q] [NeZero q']
  {p g g' top : ℕ → ℝ → ℝ≥0} {lam : ℝ≥0}

open ArtinLSeries.CoefficientNets.PowLtPowLeftOneLeRpowTheory

theorem distBound_172 (hlam : lam ≤ 1) (hT : ResidueFamilyEstimates.TendstoNhdsCondition sc)
    (hAddLeFoldl : sc.T ^ (1 / 2000 : ℝ) + 21 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ))
    (hst : ZeroFreeHalfPlane.MeasurableCondition sc.n p ∧ ZeroFreeHalfPlane.MeasurableCondition sc.n g ∧ ZeroFreeHalfPlane.MeasurableCondition sc.n g' ∧ ZeroFreeHalfPlane.MeasurableCondition sc.n top)
    (topInProof_65 : grImpl.LamCondition p ∧ grImpl.LamCondition g ∧ grImpl.LamCondition g' ∧ grImpl.LamCondition top)
    (hg : ∀ j μ, g j μ = 0 ∨ g j μ = 1) (hg' : ∀ j μ, g' j μ = 0 ∨ g' j μ = 1)
    (hTopIdentity_8 : ∀ j μ, top j μ = 0 ∨ top j μ = 1)
    (hgg' : ∀ j μ, g j μ ≤ g' j μ) (hp : ∀ j μ, p j μ ≤ lam) (hLamIdentity_19 : ∀ j μ, g' j μ ≠ 0 → p j μ = lam)
    (htop : ∀ j μ, p j μ + (1 - lam) * g' j μ ≤ top j μ)
    (hsup : ∀ (a : ℕ → ℝ → ℝ≥0), ZeroFreeHalfPlane.MeasurableCondition sc.n a → grImpl.LamCondition a → (∀ j μ, a j μ ≤ top j μ) →
      (∀ (Q : ℕ) [NeZero Q], sc.T ^ (1 / 2000 : ℝ) ≤ Real.log Q → Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) →
        Nonempty (w.AtTopMeasureCondition sc Q a)) ∧
      (∃ ζ : NeZeroFamZModCellData w sc q a, ResidueFamilyEstimates.NeZeroSubmoduleZModData ζ) ∧ (∃ ζ : NeZeroFamZModCellData w sc q' a, ResidueFamilyEstimates.NeZeroSubmoduleZModData ζ))
    (hqqImpl : (q' : ℝ) * sc.T ^ 10 ≤ q) (hLogLePow_13 : Real.log q ≤ sc.T ^ (1 / 2000 : ℝ))
    {ζ₁ : NeZeroFamZModCellData w sc q (p + (1 - lam) • g')} {ζ₂ : NeZeroFamZModCellData w sc q' g} {ζ : NeZeroFamZModCellData w sc q (p + (1 - lam) • g)}
    (hζ₁ : ResidueFamilyEstimates.NeZeroSubmoduleZModData ζ₁) (hζ₂ : ResidueFamilyEstimates.NeZeroSubmoduleZModData ζ₂) (hζ : ResidueFamilyEstimates.NeZeroSubmoduleZModData ζ)
    {Z : MixedSampleSpace → ZMod q} {X' : MixedSampleSpace → ZMod q'} (setoidInProof_19 : IsUniformLocal fun o => (Z o, X' o)) :
    dist (projFixedByStabilizer Z ((ζ₁.Y (fun o => Z o - ((X' o).val : ZMod q)) ⊞₂ (1 - lam) • ζ₂.Y X') ⊞₂
      lam • entropyFiltration w.A.toGaussianGeometry X')) (ζ.Y Z) ≤ ResidueFamilyEstimates.oneInProof sc 5 := by
  have H : TilesConstSmulTheory.IndepCondition w sc grImpl q q' p g g' top lam :=
    ⟨hlam, hT, hAddLeFoldl, hst, topInProof_65, hg, hg', hTopIdentity_8, hgg', hp, hLamIdentity_19, htop, hsup, hqqImpl, hLogLePow_13⟩
  obtain ⟨⟨finiteIndexInProof_22, rpowLeRpowOfExponentLe⟩, ⟨lamInProof_95, tmInProof_2⟩, ⟨lamInProof_89, tmInProof⟩, ⟨lamInProof_99, tmInProof_4⟩, ⟨lamInProof_98, tmInProof_3⟩⟩ := TilesConstSmulTheory.lamInProof_39 H
  have hU : ∀ V : MixedSampleSpace → ZMod q × ZMod q', IsUniformLocal V →
      IsUniformLocal fun o => (V o).1 - (((V o).2.val : ℕ) : ZMod q) :=
    comapGt (zModGt_58 q q')
  have hF : ∀ V : MixedSampleSpace → ZMod q × ZMod q', IsUniformLocal V → IsUniformLocal fun o => (V o).1 :=
    comapGt toFunInvFunMap_2
  have hS : ∀ V : MixedSampleSpace → ZMod q × ZMod q', IsUniformLocal V → IsUniformLocal fun o => (V o).2 :=
    comapGt toFunInvFunMap
  let sh : ZMod q × ZMod q' → ZMod q := fun a => a.1 - ((a.2.val : ℕ) : ZMod q)
  let y₀ : FamImpl w (ZMod q × ZMod q') :=
    distDistBound lam Prod.snd (add (ζ₁.toFamImpl.comapSubmodule sh hU) ((ζ₂.toFamImpl.comapSubmodule Prod.snd hS).smul (1 - lam)))
  let y₁ : FamImpl w (ZMod q × ZMod q') := distDistBound lam Prod.snd (finiteIndexInProof_22.toFamImpl.comapSubmodule sh hU)
  let y₂ : FamImpl w (ZMod q × ZMod q') := add (lamInProof_95.toFamImpl.comapSubmodule sh hU) (lamInProof_89.toFamImpl.comapSubmodule Prod.snd hS)
  let famZMod_33 : FamImpl w (ZMod q × ZMod q') := distDistBound lam Prod.snd (finiteIndexInProof_22.toFamImpl.comapSubmodule Prod.fst hF)
  let y₂' : FamImpl w (ZMod q × ZMod q') := add (lamInProof_99.toFamImpl.comapSubmodule Prod.snd hS) (lamInProof_98.toFamImpl.comapSubmodule Prod.fst hF)
  have hsum : CondSuccCondition y₀ (add y₁ y₂) (3 * ResidueFamilyEstimates.oneInProof sc 2) := fun W hW =>
    TilesConstSmulTheory.distLeMul_50 (Z := fun o => (W o).1) (X' := fun o => (W o).2) H hζ₁ hζ₂ rpowLeRpowOfExponentLe tmInProof_2 tmInProof hW
  have hg₁ : CondSuccCondition (toExtLeMatrix 2 Prod.fst Prod.snd y₁) famZMod_33 (ResidueFamilyEstimates.oneInProof sc 2) := fun W hW =>
    TilesConstSmulTheory.distBound_192 (Z := fun o => (W o).1) (X' := fun o => (W o).2) H rpowLeRpowOfExponentLe hW
  have hg₂ : CondSuccCondition (toExtLeMatrix 2 Prod.fst Prod.snd y₂) y₂' (ResidueFamilyEstimates.oneInProof sc 3) := fun W hW =>
    TilesConstSmulTheory.distBound_203 (Z := fun o => (W o).1) (X' := fun o => (W o).2) H tmInProof_2 tmInProof tmInProof_4 tmInProof_3 hW
  have hd : dist (y₁.Y fun o => (Z o, X' o)) (y₂.Y fun o => (Z o, X' o)) ^ 2 ≤
      dist (famZMod_33.Y fun o => (Z o, X' o)) (y₂'.Y fun o => (Z o, X' o)) ^ 2 +
        sc.T ^ (1 / 100 : ℝ) * ResidueFamilyEstimates.oneInProof sc 2 :=
    TilesConstSmulTheory.distBound_240 H rpowLeRpowOfExponentLe tmInProof_2 tmInProof tmInProof_4 tmInProof_3 setoidInProof_19
  have heightLeFinrank : dist (famZMod_33.Y fun o => (Z o, X' o)) (y₂'.Y fun o => (Z o, X' o)) ≤ sc.T ^ (1 / 100 : ℝ) :=
    TilesConstSmulTheory.distLePow_41 H rpowLeRpowOfExponentLe tmInProof_4 tmInProof_3 setoidInProof_19
  have hTn : 0 ≤ sc.T := le_trans (by positivity) hT.1
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have hErrBound : ∀ k : ℕ, 0 ≤ ResidueFamilyEstimates.oneInProof sc k := fun k => Real.rpow_nonneg hTn _
  have h23 : ResidueFamilyEstimates.oneInProof sc 2 ≤ ResidueFamilyEstimates.oneInProof sc 3 := Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
  set hf : ℝ≥0 := 1 / 2 with hhf
  have rEqZero : 0 < hf := by norm_num [hhf]
  have hfr : (hf : ℝ) = 1 / 2 := by norm_num [hhf]
  have hExpBound_9 : ∀ {y y' : FamImpl w (ZMod q × ZMod q')} {e : ℝ}, CondSuccCondition (toExtLeMatrix 2 Prod.fst Prod.snd y) y' e →
      CondSuccCondition (toExtLeMatrix 1 Prod.fst Prod.snd (y.smul hf)) (y'.smul hf) ((hf : ℝ) * e) := by
    intro y y' e h W hW
    have hs := smulIdentity_6 2 hf rEqZero Prod.fst Prod.snd y W hW
    rw [show hf * 2 = 1 by norm_num [hhf]] at hs
    rw [hs]
    show dist (hf • _) (hf • y'.Y W) ≤ _
    rw [RadialMetricAction.distIdentity]
    exact mul_le_mul_of_nonneg_left (h W hW) hf.2
  have hz₁ : CondSuccCondition (toExtLeMatrix 1 Prod.fst Prod.snd (y₁.smul hf)) (famZMod_33.smul hf) (ResidueFamilyEstimates.oneInProof sc 3) := fun W hW =>
    (hExpBound_9 hg₁ W hW).trans (by rw [hfr]; linarith [hErrBound 2])
  have hz₂ : CondSuccCondition (toExtLeMatrix 1 Prod.fst Prod.snd (y₂.smul hf)) (y₂'.smul hf) (ResidueFamilyEstimates.oneInProof sc 3) := fun W hW =>
    (hExpBound_9 hg₂ W hW).trans (by rw [hfr]; linarith [hErrBound 3])
  set D' := dist (famZMod_33.Y fun o => (Z o, X' o)) (y₂'.Y fun o => (Z o, X' o)) with hD'
  set s := sc.T ^ (1 / 100 : ℝ) * ResidueFamilyEstimates.oneInProof sc 2 with hs
  have hs0 : 0 ≤ s := mul_nonneg (Real.rpow_nonneg hTn _) (hErrBound 2)
  have isHomogeneousTotalDegree_4 : dist ((famZMod_33.smul hf).Y fun o => (Z o, X' o)) ((y₂'.smul hf).Y fun o => (Z o, X' o)) = 1 / 2 * D' := by
    show dist (hf • _) (hf • _) = _
    rw [RadialMetricAction.distIdentity, hfr]
  have hDistStrictBound : dist ((y₁.smul hf).Y fun o => (Z o, X' o)) ((y₂.smul hf).Y fun o => (Z o, X' o)) ^ 2 ≤
      dist ((famZMod_33.smul hf).Y fun o => (Z o, X' o)) ((y₂'.smul hf).Y fun o => (Z o, X' o)) ^ 2 + s / 4 := by
    rw [isHomogeneousTotalDegree_4]
    show dist (hf • _) (hf • _) ^ 2 ≤ _
    rw [RadialMetricAction.distIdentity, hfr]
    nlinarith [hd]
  have hmid := ArtinLSeries.ResidueFamilyEstimates.LeOneAddRightTheory.distBound_104 (hErrBound 3) (by positivity) hz₁ hz₂ setoidInProof_19 hDistStrictBound
  rw [isHomogeneousTotalDegree_4] at hmid
  have hsum' : CondSuccCondition (y₀.smul hf) (add (y₁.smul hf) (y₂.smul hf)) ((hf : ℝ) * (3 * ResidueFamilyEstimates.oneInProof sc 2)) := fun W hW => by
    show dist (hf • y₀.Y W) (hf • y₁.Y W ⊞₂ hf • y₂.Y W) ≤ _
    rw [← RadialMetricAction.boxIdentity, RadialMetricAction.distIdentity]
    exact mul_le_mul_of_nonneg_left (hsum W hW) hf.2
  have hA := CondSuccCondition.toExtLeMatrix 2 Prod.fst Prod.snd hsum' _ setoidInProof_19
  have hValueNonneg_52 : 0 ≤ D' := dist_nonneg
  have hDistGt_2 : dist ((toExtLeMatrix 2 Prod.fst Prod.snd (add (y₁.smul hf) (y₂.smul hf))).Y fun o => (Z o, X' o))
      ((add (famZMod_33.smul hf) (y₂'.smul hf)).Y fun o => (Z o, X' o)) ^ 2 ≤
      s + 4 * ResidueFamilyEstimates.oneInProof sc 3 * √(D' ^ 2 + s) + 4 * ResidueFamilyEstimates.oneInProof sc 3 ^ 2 := by
    refine hmid.trans ?_
    have e1 : √((1 / 2 * D') ^ 2 + s / 4) ≤ √(D' ^ 2 + s) := Real.sqrt_le_sqrt (by nlinarith)
    have e2 := mul_le_mul_of_nonneg_left e1 (by linarith [hErrBound 3] : (0 : ℝ) ≤ 4 * ResidueFamilyEstimates.oneInProof sc 3)
    linarith
  have hnum := addBound_293 hT (dA := (hf : ℝ) * (3 * ResidueFamilyEstimates.oneInProof sc 2)) (by rw [hfr]; linarith [hErrBound 2])
    dist_nonneg hValueNonneg_52 heightLeFinrank hDistGt_2
  have hDistGt : dist ((toExtLeMatrix 2 Prod.fst Prod.snd (y₀.smul hf)).Y fun o => (Z o, X' o))
      ((add (famZMod_33.smul hf) (y₂'.smul hf)).Y fun o => (Z o, X' o)) ≤ ResidueFamilyEstimates.oneInProof sc 4 :=
    (dist_triangle _ _ _).trans (le_trans (add_le_add hA le_rfl) hnum)
  have hpr := TilesConstSmulTheory.distLeAdd_39 setoidInProof_19 (y₀ := y₀.smul hf) (y := ζ.toFamImpl.smul hf) (ε' := (hf : ℝ) * ResidueFamilyEstimates.oneInProof sc 2)
    (δ := (hf : ℝ) ^ 2 * ResidueFamilyEstimates.oneInProof sc 3) hDistGt
    (fun v hvImpl hv0Impl => by
      show conePairing (hf • (famZMod_33.Y fun o => (Z o, X' o)) ⊞₂ hf • (y₂'.Y fun o => (Z o, X' o))) v ≤
        conePairing (hf • ζ.Y Z) v + (hf : ℝ) * ResidueFamilyEstimates.oneInProof sc 2 * radius v
      have pairInProof_27 : conePairing ((famZMod_33.Y fun o => (Z o, X' o)) ⊞₂ (y₂'.Y fun o => (Z o, X' o))) v ≤
          conePairing (ζ.Y Z) v + ResidueFamilyEstimates.oneInProof sc 2 * radius v := TilesConstSmulTheory.matrixIdentity_816 H rpowLeRpowOfExponentLe tmInProof_4 tmInProof_3 hζ setoidInProof_19 v hvImpl hv0Impl
      exact matrixBound_175 hf _ _ _ v _ pairInProof_27)
    (by
      show radius (hf • ζ.Y Z) ^ 2 - (hf : ℝ) ^ 2 * ResidueFamilyEstimates.oneInProof sc 3 ≤
        conePairing (hf • (y₀.Y fun o => (Z o, X' o))) (hf • ζ.Y Z)
      have hlowImpl : radius (ζ.Y Z) ^ 2 - ResidueFamilyEstimates.oneInProof sc 3 ≤ conePairing (y₀.Y fun o => (Z o, X' o)) (ζ.Y Z) :=
        TilesConstSmulTheory.powLeMatrix_24 H hζ₁ hζ₂ hζ setoidInProof_19
      exact powLeMatrix_17 hf _ _ _ hlowImpl)
  change dist (projFixedByStabilizer Z (hf • (y₀.Y fun o => (Z o, X' o)))) (hf • ζ.Y Z) ^ 2 ≤
    (ResidueFamilyEstimates.oneInProof sc 4 + (hf : ℝ) * ResidueFamilyEstimates.oneInProof sc 2) * radius (projFixedByStabilizer Z (hf • (y₀.Y fun o => (Z o, X' o)))) +
      (hf : ℝ) ^ 2 * ResidueFamilyEstimates.oneInProof sc 3 at hpr
  rw [projIdentitySmulEq_2, RadialMetricAction.distIdentity, RadialMetricAction.valuationIdentity_3, hfr] at hpr
  set m := projFixedByStabilizer Z (y₀.Y fun o => (Z o, X' o)) with hm
  have hl := TilesConstSmulTheory.powBoundInProof_749 H hζ (hF _ setoidInProof_19)
  have hN : radius m ≤ 10 * sc.T ^ (1 / 2000 : ℝ) + dist m (ζ.Y Z) := by
    have := dist_triangle m (ζ.Y Z) 0
    show dist m 0 ≤ _
    change radius (ζ.Y Z) ≤ _ at hl
    change dist (ζ.Y Z) 0 ≤ _ at hl
    linarith
  have hD : dist m (ζ.Y Z) ^ 2 ≤ (2 * ResidueFamilyEstimates.oneInProof sc 4 + ResidueFamilyEstimates.oneInProof sc 2) * radius m + ResidueFamilyEstimates.oneInProof sc 3 := by
    nlinarith [hErrBound 2, hErrBound 3, hErrBound 4]
  exact dBound_10 hT dist_nonneg hN hD

end ArtinLSeries.CoefficientNets.TilesHXTheory
