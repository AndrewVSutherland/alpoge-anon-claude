module

public import P.ResidueBoxFamilies.ResidueFamilyEstimates.EtaleCoordinatesCondition
public import P.ResidueBoxFamilies.FamilyOperations.Restrict
public import P.ResidueBoxFamilies.FamilyClosenessBounds.ProductSubmodules
public import P.ResidueBoxFamilies.FamilyOperations.FamProductSubmodules
public import P.ResidueBoxFamilies.FamilyClosenessBounds.DistLeMul2
public import P.ResidueBoxFamilies.FamilyClosenessBounds.DistBound4
public import P.ResidueBoxFamilies.FamilyClosenessBounds.DistBound9
public import P.ResidueBoxFamilies.FamilyClosenessBounds.DistBound5
public import P.ResidueBoxFamilies.FamilyClosenessBounds.DistLePow2
public import P.ResidueBoxFamilies.FamilyOperations.ComputableGtHXEq
public import P.ResidueBoxFamilies.FamilyClosenessBounds.DistBound10
import P.Framework.PrimePowerFiltrations.EquivariantRules.ZilberPinkHeightsIdentity

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.ResidueFamilyEstimates.PowLtPowLeftOneLeRpowTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData}

theorem zModGt_71 (q q' : ℕ) [NeZero q] [NeZero q'] :
    SubmoduleCondition_3 (fun p : ZMod q × ZMod q' => p.1 + ((p.2.val : ℕ) : ZMod q)) := by
  intro c
  let e : {p : ZMod q × ZMod q' // p.1 + ((p.2.val : ℕ) : ZMod q) = c} ≃ ZMod q' :=
    { toFun := fun p => p.1.2
      invFun := fun x => ⟨(c - ((x.val : ℕ) : ZMod q), x), by simp⟩
      left_inv := by
        rintro ⟨⟨z, x⟩, hp⟩
        subst hp
        exact Subtype.ext (Prod.ext (by simp) rfl)
      right_inv := fun x => rfl }
  rw [(Nat.card_congr e).trans Nat.card_eq_fintype_card, Fintype.card_prod, mul_comm]

theorem addBound_575 {sc : UltrafilterTendstoAtTopRepData} (hT : TendstoNhdsCondition sc) {dA d D' : ℝ} (hdA : dA ≤ 2 * oneInProof sc 2) (hd0Impl : 0 ≤ d)
    (hValueNonneg_52 : 0 ≤ D') (hD' : D' ≤ sc.T ^ (1 / 100 : ℝ))
    (hd : d ^ 2 ≤ sc.T ^ (1 / 100 : ℝ) * oneInProof sc 2 +
      4 * oneInProof sc 2 * √(D' ^ 2 + sc.T ^ (1 / 100 : ℝ) * oneInProof sc 2) + 4 * oneInProof sc 2 ^ 2) :
    dA + d ≤ oneInProof sc 3 := by
  have hT0Impl : (10 : ℝ) ^ 5000 ≤ sc.T := hT.1
  have hLtOfLtOfLeIdentity : 0 < sc.T := lt_of_lt_of_le (by positivity) hT0Impl
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT0Impl
  set u : ℝ := sc.T ^ (1 / 5400 : ℝ) with hu
  have hu1 : 1 ≤ u := Real.one_le_rpow coefficientNormInProof (by norm_num)
  have hu0 : 0 < u := by linarith
  have hpowImpl : ∀ k : ℕ, sc.T ^ ((k : ℝ) / 5400) = u ^ k := fun k => by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul hLtOfLtOfLeIdentity.le]
    congr 1
    ring
  have hε : oneInProof sc 2 = (u ^ 600)⁻¹ := by
    rw [← hpowImpl, ← Real.rpow_neg hLtOfLtOfLeIdentity.le]
    unfold oneInProof
    norm_num
  have hPowEqMinLeRight : oneInProof sc 3 = (u ^ 200)⁻¹ := by
    rw [← hpowImpl, ← Real.rpow_neg hLtOfLtOfLeIdentity.le]
    unfold oneInProof
    norm_num
  have hmarkedImpl : sc.T ^ (1 / 100 : ℝ) = u ^ 54 := by
    rw [← hpowImpl]
    norm_num
  have hTuImpl : sc.T = u ^ 5400 := by
    rw [← hpowImpl]
    norm_num
  have h6Impl : (6 : ℝ) ≤ u ^ 73 := by
    by_contra hlt
    push_neg at hlt
    have h1 : (u ^ 73) ^ 74 ≤ 6 ^ 74 := pow_le_pow_left₀ (by positivity) hlt.le 74
    have h2 : u ^ 5400 ≤ (u ^ 73) ^ 74 := by
      rw [← pow_mul]
      exact pow_le_pow_right₀ hu1 (by norm_num)
    have h3 : (6 : ℝ) ^ 74 < 10 ^ 5000 :=
      lt_of_lt_of_le (pow_lt_pow_left₀ (by norm_num) (by norm_num) (by norm_num))
        (pow_le_pow_right₀ (by norm_num) (by norm_num))
    have hTT : sc.T < sc.T :=
      calc sc.T = u ^ 5400 := hTuImpl
        _ ≤ (u ^ 73) ^ 74 := h2
        _ ≤ 6 ^ 74 := h1
        _ < 10 ^ 5000 := h3
        _ ≤ sc.T := hT0Impl
    exact lt_irrefl _ hTT
  have hPowEqBy_425 : 6 * (u ^ 273)⁻¹ ≤ oneInProof sc 3 := by
    rw [hPowEqMinLeRight, show u ^ 273 = u ^ 200 * u ^ 73 by ring, mul_inv]
    have ha : 0 < (u ^ 200)⁻¹ := by positivity
    have hb : u ^ 73 * (u ^ 73)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
    have hb0Impl : 0 < (u ^ 73)⁻¹ := by positivity
    have mvPowerSeries_48 : 6 * (u ^ 73)⁻¹ ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_right h6Impl hb0Impl.le]
    nlinarith [mul_le_mul_of_nonneg_left mvPowerSeries_48 ha.le]
  set ε := oneInProof sc 2 with univErase_21
  set k : ℝ := (u ^ 273)⁻¹ with hk
  have hk0Impl : 0 < k := by positivity
  have hk1Impl : k ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hu1)
  have hε0 : 0 ≤ ε := by rw [hε]; positivity
  have hPowEqOneLePow_107 : 1 ≤ u ^ 54 := one_le_pow₀ hu1
  have hs : sc.T ^ (1 / 100 : ℝ) * ε = k ^ 2 := by
    rw [hmarkedImpl, hε, hk]
    field_simp
  have hPowEqHmarked : ε * u ^ 54 = k ^ 2 := by rw [← hs, hmarkedImpl, mul_comm]
  have hPowEqPowLeOfLeOne : ε ≤ k ^ 2 := by
    rw [← hPowEqHmarked]
    exact le_mul_of_one_le_right hε0 hPowEqOneLePow_107
  have hk2Impl : k ^ 2 ≤ 1 := by nlinarith
  have hsq : √(D' ^ 2 + sc.T ^ (1 / 100 : ℝ) * ε) ≤ 2 * u ^ 54 := by
    have hD2Impl : D' ^ 2 ≤ (u ^ 54) ^ 2 := pow_le_pow_left₀ hValueNonneg_52 (by rwa [hmarkedImpl] at hD') 2
    calc √(D' ^ 2 + sc.T ^ (1 / 100 : ℝ) * ε) ≤ √((2 * u ^ 54) ^ 2) := by
          apply Real.sqrt_le_sqrt
          rw [hs]
          nlinarith [mul_le_mul hPowEqOneLePow_107 hPowEqOneLePow_107 zero_le_one (by linarith)]
      _ = 2 * u ^ 54 := Real.sqrt_sq (by positivity)
  have h4 : 4 * ε * √(D' ^ 2 + sc.T ^ (1 / 100 : ℝ) * ε) ≤ 8 * k ^ 2 := by
    have := mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ 4 * ε)
    nlinarith [this, hPowEqHmarked]
  have hε2 : ε ^ 2 ≤ k ^ 2 := by nlinarith
  have hPowEqBy_619 : d ^ 2 ≤ (4 * k) ^ 2 := by
    have e1 : (4 * k) ^ 2 = 16 * k ^ 2 := by ring
    rw [e1]
    linarith [hd, h4, hε2, hs]
  have distInProof_14 : d ≤ 4 * k := (pow_le_pow_iff_left₀ hd0Impl (by positivity) two_ne_zero).mp hPowEqBy_619
  have hkkImpl : k ^ 2 ≤ k := by nlinarith
  linarith

theorem distBound_303 {sc : UltrafilterTendstoAtTopRepData} {q q' Q Q₂ : ℕ} [NeZero q] [NeZero q'] [NeZero Q] [NeZero Q₂]
    {a : ℕ → ℝ → ℝ≥0} {θ : ℝ≥0} (hθ : sc.T⁻¹ ≤ θ) (hOneLeExp : θ ≤ 1) (hT : TendstoNhdsCondition sc)
    (hq : (q' : ℝ) * sc.T ^ 4 ≤ q) (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q) (hLogLePow_11 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ))
    (hQ₂ : (Q : ℝ) * sc.T ^ 10 ≤ Q₂) (hLogLePow_18 : Real.log Q₂ ≤ sc.T ^ (1 / 1000 : ℝ))
    (lab_2 : w.AtTopMeasureCondition sc Q a) (Jm : w.AtTopMeasureCondition sc Q fun m μ => min (a m μ) θ)
    (hSubGt_5 : w.AtTopMeasureCondition sc Q fun m μ => a m μ - θ) (hZeroGe_18 : w.AtTopMeasureCondition sc Q ((1 / 2 : ℝ≥0) • a))
    (hZeroGe_13 : w.AtTopMeasureCondition sc Q ((1 / 2 : ℝ≥0) • (a + fun m μ => min (a m μ) θ)))
    (hZeroGe_17 : w.AtTopMeasureCondition sc Q ((1 / 2 : ℝ≥0) • (a + fun m μ => a m μ - θ)))
    (hMinGt_12 : w.AtTopMeasureCondition sc Q₂ fun m μ => min (a m μ) θ)
    {ζ : NeZeroFamZModCellData w sc q a} {hMinGt : NeZeroFamZModCellData w sc q fun m μ => min (a m μ) θ}
    {minInProof_12 : NeZeroFamZModCellData w sc q' fun m μ => a m μ - θ} {minInProof_14 : NeZeroFamZModCellData w sc q fun m μ => a m μ - θ}
    {minInProof_17 : NeZeroFamZModCellData w sc q ((1 / 2 : ℝ≥0) • a)}
    {minInProof_18 : NeZeroFamZModCellData w sc q ((1 / 2 : ℝ≥0) • (a + fun m μ => min (a m μ) θ))}
    {minInProof_20 : NeZeroFamZModCellData w sc q ((1 / 2 : ℝ≥0) • (a + fun m μ => a m μ - θ))}
    (hζ : NeZeroSubmoduleZModData ζ) (hPowEqOne : NeZeroSubmoduleZModData hMinGt) (minInProof_13 : NeZeroSubmoduleZModData minInProof_12) (minInProof_15 : NeZeroSubmoduleZModData minInProof_14) (minInProof_16 : NeZeroSubmoduleZModData minInProof_17)
    (minInProof_19 : NeZeroSubmoduleZModData minInProof_18) (minInProof_21 : NeZeroSubmoduleZModData minInProof_20) {Z : MixedSampleSpace → ZMod q} {X' : MixedSampleSpace → ZMod q'}
    (setoidInProof_19 : IsUniformLocal fun o => (Z o, X' o)) :
    dist (projFixedByStabilizer Z (aevalEqRange w.A.toGaussianGeometry 2
        (ζ.Y (fun o => Z o + ((X' o).val : ZMod q)) ⊞₂ θ • entropyFiltration w.A.toGaussianGeometry X' ⊞₂
          (2 : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry Z ⊞₂ (2 : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry X'))) (hMinGt.Y Z) ≤
      oneInProof sc 3 := by
  have hU : ∀ V : MixedSampleSpace → ZMod q × ZMod q', IsUniformLocal V →
      IsUniformLocal fun o => (V o).1 + (((V o).2.val : ℕ) : ZMod q) :=
    comapGt (zModGt_71 q q')
  have hF : ∀ V : MixedSampleSpace → ZMod q × ZMod q', IsUniformLocal V → IsUniformLocal fun o => (V o).1 :=
    comapGt toFunInvFunMap_2
  have hS : ∀ V : MixedSampleSpace → ZMod q × ZMod q', IsUniformLocal V → IsUniformLocal fun o => (V o).2 :=
    comapGt toFunInvFunMap
  let sh : ZMod q × ZMod q' → ZMod q := fun p => p.1 + ((p.2.val : ℕ) : ZMod q)
  let y₀ : FamImpl w (ZMod q × ZMod q') := distDistBound θ Prod.snd (ζ.toFamImpl.comapSubmodule sh hU)
  let y₁ : FamImpl w (ZMod q × ZMod q') := distDistBound θ Prod.snd (hMinGt.toFamImpl.comapSubmodule sh hU)
  let y₂ : FamImpl w (ZMod q × ZMod q') := minInProof_14.toFamImpl.comapSubmodule sh hU
  let famZMod_33 : FamImpl w (ZMod q × ZMod q') := distDistBound θ Prod.snd (hMinGt.toFamImpl.comapSubmodule Prod.fst hF)
  let y₂' : FamImpl w (ZMod q × ZMod q') := minInProof_12.toFamImpl.comapSubmodule Prod.snd hS
  have hsum : CondSuccCondition y₀ (add y₁ y₂) (2 * oneInProof sc 2) := fun W hW =>
    TilesHXTheory.distLeMul_46 (Z := fun o => (W o).1) (X' := fun o => (W o).2) hT hQ hLogLePow_11 hq lab_2 Jm hSubGt_5 hZeroGe_18
      hZeroGe_13 hZeroGe_17 hζ hPowEqOne minInProof_15 minInProof_16 minInProof_19 minInProof_21 hW
  have hg₁ : CondSuccCondition (toExtLeMatrix 1 Prod.fst Prod.snd y₁) famZMod_33 (oneInProof sc 2) := fun W hW =>
    TilesHXTheory.distBound_165 (Z := fun o => (W o).1) (X' := fun o => (W o).2) hOneLeExp hT hQ hLogLePow_11 hq Jm hQ₂
      hLogLePow_18 hMinGt_12 hPowEqOne hW
  have hg₂ : CondSuccCondition (toExtLeMatrix 1 Prod.fst Prod.snd y₂) y₂' (oneInProof sc 2) := fun W hW =>
    TilesHXTheory.distBound_166 (Z := fun o => (W o).1) (X' := fun o => (W o).2) hT hQ hLogLePow_11 hq hSubGt_5 minInProof_15 minInProof_13 hW
  have hd : dist (y₁.Y fun o => (Z o, X' o)) (y₂.Y fun o => (Z o, X' o)) ^ 2 ≤
      dist (famZMod_33.Y fun o => (Z o, X' o)) (y₂'.Y fun o => (Z o, X' o)) ^ 2 +
        sc.T ^ (1 / 100 : ℝ) * oneInProof sc 2 :=
    TilesHXTheory.distBound_171 hθ hOneLeExp hT hQ hLogLePow_11 hq lab_2 Jm hSubGt_5 hZeroGe_18 hQ₂ hLogLePow_18 hMinGt_12 hPowEqOne minInProof_15 minInProof_13 minInProof_16 setoidInProof_19
  have heightLeFinrank : dist (famZMod_33.Y fun o => (Z o, X' o)) (y₂'.Y fun o => (Z o, X' o)) ≤ sc.T ^ (1 / 100 : ℝ) :=
    TilesHXTheory.distLePow_23 hOneLeExp hT hQ hLogLePow_11 hq Jm hSubGt_5 hPowEqOne minInProof_13 setoidInProof_19
  have hTn : 0 ≤ sc.T := le_trans (by positivity) hT.1
  have hUnfoldIdentity_2 : 0 ≤ oneInProof sc 2 := Real.rpow_nonneg hTn _
  have hs0 : 0 ≤ sc.T ^ (1 / 100 : ℝ) * oneInProof sc 2 := mul_nonneg (Real.rpow_nonneg hTn _) hUnfoldIdentity_2
  have hmid := LeOneAddRightTheory.distBound_104 hUnfoldIdentity_2 hs0 hg₁ hg₂ setoidInProof_19 hd
  have hA := CondSuccCondition.toExtLeMatrix 2 Prod.fst Prod.snd hsum _ setoidInProof_19
  have hpushImpl : projFixedByStabilizer Z ((add famZMod_33 y₂').Y fun o => (Z o, X' o)) = hMinGt.Y Z :=
    TilesHXTheory.computableGtHXEq (θ := θ) hMinGt minInProof_12 setoidInProof_19
  have hnum := addBound_575 hT hA dist_nonneg dist_nonneg heightLeFinrank hmid
  have hlip := ENNRealIsDenseTheory.distBound_12 Z ((toExtLeMatrix 2 Prod.fst Prod.snd y₀).Y fun o => (Z o, X' o))
    ((add famZMod_33 y₂').Y fun o => (Z o, X' o))
  rw [hpushImpl] at hlip
  exact hlip.trans ((dist_triangle _ _ _).trans hnum)

end ArtinLSeries.ResidueFamilyEstimates.PowLtPowLeftOneLeRpowTheory

namespace ArtinLSeries.ResidueFamilyEstimates

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations

theorem neZeroCard : ∀ {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {σ : Type} [Fintype σ] [DecidableEq σ]
    {q q' Q : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] [∀ α, NeZero (Q α)]
    {a : σ → ℕ → ℝ → ℝ≥0} {θ : ℝ≥0}, (sc.T)⁻¹ ≤ θ → θ ≤ 1 → TendstoNhdsCondition sc → (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) →
    ∀ (ζ : ∀ α, NeZeroFamZModCellData w sc (q α) (a α)) (hMinGt : ∀ α, NeZeroFamZModCellData w sc (q α) fun m μ => min (a α m μ) θ)
      (minInProof_12 : ∀ α, NeZeroFamZModCellData w sc (q' α) fun m μ => a α m μ - θ)
      (minInProof_14 : ∀ α, NeZeroFamZModCellData w sc (q α) fun m μ => a α m μ - θ),
    (∀ α, NeZeroSubmoduleZModData (ζ α)) → (∀ α, NeZeroSubmoduleZModData (hMinGt α)) → (∀ α, NeZeroSubmoduleZModData (minInProof_12 α)) → (∀ α, NeZeroSubmoduleZModData (minInProof_14 α)) →
    ∀ (minInProof_17 : ∀ α, NeZeroFamZModCellData w sc (q α) ((1 / 2 : ℝ≥0) • a α))
      (minInProof_18 : ∀ α, NeZeroFamZModCellData w sc (q α) ((1 / 2 : ℝ≥0) • (a α + fun m μ => min (a α m μ) θ)))
      (minInProof_20 : ∀ α, NeZeroFamZModCellData w sc (q α) ((1 / 2 : ℝ≥0) • (a α + fun m μ => a α m μ - θ))),
    (∀ α, NeZeroSubmoduleZModData (minInProof_17 α)) → (∀ α, NeZeroSubmoduleZModData (minInProof_18 α)) → (∀ α, NeZeroSubmoduleZModData (minInProof_20 α)) →
    (∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ q α) → (∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α) →
    (∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ)) →
    (∀ α, Nonempty (w.AtTopMeasureCondition sc (Q α) (a α)) ∧ Nonempty (w.AtTopMeasureCondition sc (Q α) fun m μ => min (a α m μ) θ) ∧
      Nonempty (w.AtTopMeasureCondition sc (Q α) fun m μ => a α m μ - θ)) →
    (∀ α, Nonempty (w.AtTopMeasureCondition sc (Q α) ((1 / 2 : ℝ≥0) • a α)) ∧
      Nonempty (w.AtTopMeasureCondition sc (Q α) ((1 / 2 : ℝ≥0) • (a α + fun m μ => min (a α m μ) θ))) ∧
      Nonempty (w.AtTopMeasureCondition sc (Q α) ((1 / 2 : ℝ≥0) • (a α + fun m μ => a α m μ - θ)))) →
    ∀ (Q₂ : σ → ℕ) [∀ α, NeZero (Q₂ α)], (∀ α, (Q α : ℝ) * sc.T ^ 10 ≤ Q₂ α) →
    (∀ α, Real.log (Q₂ α) ≤ sc.T ^ (1 / 1000 : ℝ)) → (∀ α, Nonempty (w.AtTopMeasureCondition sc (Q₂ α) fun m μ => min (a α m μ) θ)) →
    CondSuccCondition (famZMod_2 θ q' (FamImpl.productSubmodules fun α => (ζ α).toFamImpl)) (FamImpl.productSubmodules fun α => (hMinGt α).toFamImpl)
      (oneInProof sc 3 * √(Fintype.card σ)) := by
  intro w sc σ _ _ q q' Q _ _ _ a θ hθ hOneLeExp hT _ ζ hMinGt minInProof_12 minInProof_14 hζ hPowEqOne minInProof_13 minInProof_15 minInProof_17 minInProof_18 minInProof_20 minInProof_16 minInProof_19 minInProof_21
    hq hQ hLogLePow_11 hJImpl hTLeH Q₂ _ hQ₂ hLogLePow_18 minInProof_25
  have hRpowNonnegIdentity : 0 ≤ oneInProof sc 3 := Real.rpow_nonneg (le_trans (by positivity) hT.1) _
  have hmainImpl : CondSuccCondition (famZMod_2 θ q' (FamImpl.productSubmodules fun α => (ζ α).toFamImpl)) (FamImpl.productSubmodules fun α => (hMinGt α).toFamImpl)
      (√(∑ _α : σ, oneInProof sc 3 ^ 2)) := by
    refine TilesHXTheory.famProductSubmodules_3 θ (e := fun _ => oneInProof sc 3) (fun _ => hRpowNonnegIdentity) (fun α Z X' setoidInProof_19 => ?_)
    obtain ⟨lab_2, Jm, hSubGt_5⟩ := hJImpl α
    obtain ⟨hZeroGe_18, hZeroGe_13, hZeroGe_17⟩ := hTLeH α
    exact PowLtPowLeftOneLeRpowTheory.distBound_303 hθ hOneLeExp hT (hq α) (hQ α) (hLogLePow_11 α) (hQ₂ α) (hLogLePow_18 α) lab_2.some Jm.some hSubGt_5.some
      hZeroGe_18.some hZeroGe_13.some hZeroGe_17.some (minInProof_25 α).some (hζ α) (hPowEqOne α) (minInProof_13 α) (minInProof_15 α) (minInProof_16 α) (minInProof_19 α)
      (minInProof_21 α) setoidInProof_19
  intro X hX
  refine (hmainImpl X hX).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _),
    Real.sqrt_sq hRpowNonnegIdentity]
  ring

end ArtinLSeries.ResidueFamilyEstimates
