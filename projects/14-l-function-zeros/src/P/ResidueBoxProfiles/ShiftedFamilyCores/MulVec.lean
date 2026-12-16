module

public import P.ResidueBoxProfiles.RationalPointProperty.Chart
public import P.BoxTileEstimates.RationalApproximation.FilterIndicator
public import P.ResidueBoxProfiles.ShiftedFamilyCores.RationalPoint
public import P.ResidueBoxProfiles.ShiftedFamilyCores.ZModBound
public import P.ResidueBoxProfiles.ShiftedFamilyCores.DistBound
public import P.ResidueBoxProfiles.ShiftedFamilyCores.DistBound2
public import P.ResidueBoxProfiles.ShiftedFamilyCores.ZModLeSqrt
public import P.ResidueBoxProfiles.ShiftedFamilyCores.DistLeAdd
public import P.ResidueBoxProfiles.ShiftedFamilyCores.CoreSys
public import P.ResidueBoxProfiles.RationalPointProperty.CoeffConditionGtCard2
public import P.ResidueConePoints.TransvectionCones.AppIncGt
public import P.ResidueBoxProfiles.ShiftedFamilyCores.LogEqExp

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.ShiftedCoefficientFamilies

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.ProjectiveLineCones ArtinLSeries.Filter ArtinLSeries.FamilyOperations
open ArtinLSeries.ShiftedCoefficientFamilies.SysCoreTheory ArtinLSeries.ShiftedCoefficientFamilies.AddSqExistsInfinitePrimesTheory

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData}

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {Q Q' : Φ × Fin (r + 1) → ℕ}
  [∀ α, NeZero (Q α)] [∀ α, NeZero (Q' α)]

def mulVecInProof (ρ₀ : ℝ≥0) (g : Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0) (φ : Φ) : FinSignTypeAttributeData r :=
  fun i => (((r - (i : ℕ) : ℕ) : ℝ≥0) + ρ₀) • g (φ, i)

def famZMod {sc : UltrafilterTendstoAtTopRepData} (ρ₀ : ℝ≥0) {g : Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.AtTopMeasureCondition sc (Q α) (g α)) :
    FamImpl w (∀ α, ZMod (Q α)) :=
  FamImpl.productSubmodules fun α => FamImpl.smul (((r - (α.2 : ℕ) : ℕ) : ℝ≥0) + ρ₀) (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl

def coreInProof_5 (P : Nat.Primes) (n : ℕ) (a : Φ → FinSignTypeAttributeData r) (E : MixedSampleSpace → Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ n))
    (v : SpecAlgebraicClosureCarrier) : (w.core P).W'.M.F :=
  if h : 7 ≤ (P : ℕ) then boxSum Finset.univ fun φ => coneRev (w.sys P h) n (a φ) (fun o l => E o (φ, l)) v
  else 0

theorem fullGtCore_2 {sc : UltrafilterTendstoAtTopRepData} (hscImpl : ResidueFamilyEstimates.TendstoNhdsCondition sc) (v : SpecAlgebraicClosureCarrier) (hvImpl : ∀ u : ℤ, v = some u → |u| ≤ 2) (ρ₀ : ℝ≥0)
    (hρ : (r : ℝ) + ρ₀ ≤ sc.T ^ (1 / 1000 : ℝ)) {g : Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0}
    (J : ∀ α, w.AtTopMeasureCondition sc (Q α) (g α))
    (hst : ∀ α, MeasurableCondition sc.n (g α)) (hg : ∀ α m μ, g α m μ ≤ 1) (hQ : ∀ α β, 3 ^ r * (r + 1) * (Q' β : ℝ) * sc.T ^ 10 ≤ Q α)
    (hQ' : ∀ α, 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * Q' α)
    (differentiableOnEqExp : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ))
    (hnm : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) :
    FullImpl.ArithmeticSearchHeightsCondition sc (sc.τ / sc.T) (evalIdentity_2 Q' v ρ₀ (famZMod ρ₀ J))
      (fun P E => coreInProof_5 P sc.n (mulVecInProof ρ₀ g) E v) (ResidueFamilyEstimates.oneInProof sc 5) := by
  show FullImpl.ArithmeticSearchHeightsCondition sc (sc.τ / sc.T) (evalIdentity_2 Q' v ρ₀ (famZMod_11 ρ₀ J))
    (fun P E => coreInProof_24 P sc.n (artinLSeriesMatrix ρ₀ g) E v) (ResidueFamilyEstimates.oneInProof sc 5)
  obtain ⟨frameInProof_10, hExpIdentity_2, hExpIdentity_6, hB, hMatrixIdentity_4⟩ := logEqExp_2 hscImpl
  have hExpPosIdentity_2 : 0 ≤ ResidueFamilyEstimates.oneInProof sc 5 := by rw [hExpIdentity_6]; exact (Real.exp_pos _).le
  have hε0 : 0 ≤ ResidueFamilyEstimates.oneInProof sc 3 := by rw [hExpIdentity_2]; exact (Real.exp_pos _).le
  have hSmoothHypersurfacesEqIdx : ResidueFamilyEstimates.oneInProof sc 5 / 2 + ResidueFamilyEstimates.oneInProof sc 5 / 8 ≤ ResidueFamilyEstimates.oneInProof sc 5 := by linarith only [hExpPosIdentity_2]
  intro X hX
  obtain ⟨idealInProof_10, hIX⟩ := hX.1
  obtain ⟨A₁, hA₁, hPullEqIndep⟩ := isRatLeSqrt (∀ α, ZMod (Q α)) hX.1
  obtain ⟨submonoidInProof_17, hVolumeIdentity_2⟩ := hA₁.1
  have h₁ : IsUniformLocal (pairVariables X A₁) := indepIff.2 ⟨hX, hA₁, hPullEqIndep.symm⟩
  have hI : DependsOn (pairVariables X A₁) ((idealInProof_10 ∪ submonoidInProof_17 : Finset MixedAlphabetIndex) : Set MixedAlphabetIndex) :=
    ExportDependsOnTheory.dependsOnInProof hIX hVolumeIdentity_2
  obtain ⟨A₂, I₁, hd, hA₂, hFinsuppIdentityZMod_5⟩ := finsuppIdentity (∀ α, ZMod (Q α)) (idealInProof_10 ∪ submonoidInProof_17)
  have hI₁ : DependsOn A₂ (I₁ : Set MixedAlphabetIndex) := ExportDependsOnTheory.dependsOnInProof_2 hFinsuppIdentityZMod_5
  have h₂ : IsUniformLocal (pairVariables X A₂) :=
    indepIff.2 ⟨hX, hA₂, indepInProof hIX hI₁ (Finset.disjoint_union_left.1 hd).1⟩
  have hG := DependsOnCoreTheory.zModLeSqrt hscImpl v hvImpl ρ₀ hρ J hst hg hQ hQ' differentiableOnEqExp hnm X A₁ A₂ h₁ h₂ hd hI hI₁
  have hPa := RpowSubLeMulInvIffTheory.zModBound_21 hscImpl v hvImpl ρ₀ hρ J hst hg hQ hQ' differentiableOnEqExp hnm X A₁ h₁
  have hpushImpl := DependsOnDisjointTheory.distBound_227 v ρ₀ (famZMod_11 ρ₀ J) X A₁ A₂ h₁ h₂ hd hI hI₁
  have hAlgebraicClosure := (evalIdentity_2 Q' v ρ₀ (famZMod_11 ρ₀ J)).fix X hX
  generalize (evalIdentity_2 Q' v ρ₀ (famZMod_11 ρ₀ J)).Y X = z at hpushImpl hAlgebraicClosure ⊢
  generalize zModLift v ρ₀ (famZMod_11 ρ₀ J) (pairVariables X A₁) = y₁ at hpushImpl hG hPa
  generalize zModLift v ρ₀ (famZMod_11 ρ₀ J) (pairVariables X A₂) = y₂ at hpushImpl hG
  refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono sc.ω (TotalDegreeRegularCondition.EvalGtNcardCondition.depGt sc.ω hG hPa) hSmoothHypersurfacesEqIdx ?_
  rintro P errInProof_14 ⟨errInProof_16, coreInProof_111⟩ E hE hEX
  beta_reduce
  have hMatrixBound := errInProof_16 E hE hEX
  have hpa := coreInProof_111 E hE hEX
  have hpr := CoreRpowAddTheory.distBound_239 (w := w) hscImpl v hvImpl ρ₀ hρ hst hg hQ' hnm X A₁ h₁ P errInProof_14 E hE hEX
  obtain ⟨subIff_4, hSumMemRange, hip⟩ :=
    SqrtMulSelfRevTheory.coreInProof_73 (w := w) hscImpl v hvImpl ρ₀ hρ hst hg hQ' differentiableOnEqExp hnm X A₁ h₁ P errInProof_14 E hE hEX
  clear errInProof_16 coreInProof_111 hG hPa
  generalize coreInProof_24 (w := w) P sc.n (artinLSeriesMatrix ρ₀ g) E v = t at hpa hpr subIff_4 hip ⊢
  generalize coreInProof_27 (w := w) P ρ₀ A₁ = Pa at hMatrixBound hpa hpr hSumMemRange hip
  have sqrtLog_7 : ∀ u, radius ((w.core P).evalEqZero_2 u) = radius u := fun u => by
    show dist _ 0 = dist _ 0
    rw [← (w.core P).valueEqZero_31, (w.core P).isometryInProof.dist_eq]
  have hm0 : 0 ≤ radius Pa := by
    show 0 ≤ dist _ _
    exact dist_nonneg
  have hCoreEqBy_2 : 0 ≤ radius ((w.core P).evalEqZero_2 t) := by
    show 0 ≤ dist _ _
    exact dist_nonneg
  have hSubmoduleMatrixEqResIdentity : IsFixedByStabilizer X (w.A.reduceFiltration P z) := fun g hg => by rw [← resIdentity_7, hAlgebraicClosure g hg]
  have hp : dist (projFixedByStabilizer X ((w.core P).evalEqZero_2 (t ⊞₂ Pa))) ((w.core P).evalEqZero_2 t) ≤ ResidueFamilyEstimates.oneInProof sc 3 := by
    rw [← eqOfForallDistLeLiftEq (w.core P) hX.1]
    exact hpr
  have hyz : dist y₁ z ≤ radius Pa + 3 * ResidueFamilyEstimates.oneInProof sc 3 :=
    eLeAdd_2 dist_nonneg dist_nonneg hm0 hε0 hMatrixBound hpushImpl
  have hx : dist ((w.core P).evalEqZero_2 (t ⊞₂ Pa)) (w.A.reduceFiltration P z) ≤ radius Pa + 4 * ResidueFamilyEstimates.oneInProof sc 3 := by
    have h1 := dist_triangle ((w.core P).evalEqZero_2 (t ⊞₂ Pa)) (w.A.reduceFiltration P y₁) (w.A.reduceFiltration P z)
    have h2 : dist ((w.core P).evalEqZero_2 (t ⊞₂ Pa)) (w.A.reduceFiltration P y₁) ≤ ResidueFamilyEstimates.oneInProof sc 3 := by
      rw [dist_comm]
      exact hpa
    have h3 := (distBound_3 P y₁ z).trans hyz
    linarith only [h1, h2, h3]
  have hxn : radius ((w.core P).evalEqZero_2 t) ^ 2 + radius Pa ^ 2 - 2 * ResidueFamilyEstimates.oneInProof sc 3 * radius Pa ≤
      radius ((w.core P).evalEqZero_2 (t ⊞₂ Pa)) ^ 2 := by
    rw [sqrtLog_7, sqrtLog_7, powEqMatrix]
    linarith only [hip]
  have hclImpl := ResProjTheory.distLeAdd_42 hSubmoduleMatrixEqResIdentity hε0 hMatrixIdentity_4 hm0 hp hx hxn
  have hkeyImpl := addLePow_113 frameInProof_10 hExpIdentity_2 hExpIdentity_6 hm0 hCoreEqBy_2 (hB ▸ hSumMemRange) (by rw [sqrtLog_7, ← hB]; exact subIff_4)
  exact aLeB_7 dist_nonneg hExpPosIdentity_2 (hclImpl.trans hkeyImpl)

theorem coeffConditionFam {sc : UltrafilterTendstoAtTopRepData} (hscImpl : ResidueFamilyEstimates.TendstoNhdsCondition sc) (v : SpecAlgebraicClosureCarrier) (hvImpl : ∀ u : ℤ, v = some u → |u| ≤ 2)
    (ρ₀ c : ℝ≥0) (hρ : (c : ℝ) + r + ρ₀ ≤ sc.T ^ (1 / 1000 : ℝ)) {g : Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0}
    (J : ∀ α, w.AtTopMeasureCondition sc (Q α) (g α))
    (hQ' : ∀ α, 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * Q' α)
    (differentiableOnEqExp : ∀ α, Real.log (Q α) + Real.log (Q' α) ≤ sc.T ^ (1 / 1000 : ℝ))
    (hnm : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) :
    CoeffCondition_3 (FamImpl.smul c (evalIdentity_2 Q' v ρ₀ (famZMod ρ₀ J))) (sc.G ^ 2) (ResidueFamilyEstimates.oneInProof sc 5) := by
  have coefficientNormInProof_3 : (10 : ℝ) ^ 5000 ≤ sc.T := hscImpl.1
  have hT0Impl : 0 < sc.T := lt_of_lt_of_le (by norm_num) coefficientNormInProof_3
  set a : ℝ := sc.T ^ (1 / 1000 : ℝ) with mvPowerSeriesSlice
  have ha0 : 0 < a := Real.rpow_pos_of_pos hT0Impl _
  have haTImpl : a ^ 1000 = sc.T := by
    rw [mvPowerSeriesSlice, ← Real.rpow_natCast, ← Real.rpow_mul hT0Impl.le]
    norm_num
  have hb : sc.T ^ (1 / 100 : ℝ) = a ^ 10 := by
    rw [mvPowerSeriesSlice, ← Real.rpow_natCast, ← Real.rpow_mul hT0Impl.le]
    norm_num
  have hPowIdentity_35 : 10 ^ 5 ≤ a := by
    by_contra hlt
    push_neg at hlt
    have h : a ^ 1000 < (10 ^ 5) ^ 1000 := pow_lt_pow_left₀ hlt ha0.le (by norm_num)
    rw [haTImpl, ← pow_mul] at h
    exact absurd coefficientNormInProof_3 (not_le.2 h)
  have ha1Impl : 1 ≤ a := le_trans (by norm_num) hPowIdentity_35
  have hIndepGt : a ^ 1000 ≤ sc.G := by rw [haTImpl]; exact sc.maxBound
  have hc0 : (0 : ℝ) ≤ c := c.2
  have kInProof : (0 : ℝ) ≤ ρ₀ := ρ₀.2
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hLamBound_4 : (r : ℝ) + ρ₀ ≤ a := by linarith
  obtain ⟨idealAbsNorm_16, hDn⟩ := logBound_212 (K := (r : ℝ) + ρ₀) hPowIdentity_35 hIndepGt (by positivity) hr0 (by linarith) hLamBound_4
  set S₁ : ℝ := 2 * a ^ 10 * sc.G with hS₁
  have hG1Impl : 1 ≤ sc.G := le_trans (one_le_pow₀ ha1Impl) hIndepGt
  have h10Impl : (10 : ℝ) ^ 50 ≤ a ^ 10 := by
    calc (10 : ℝ) ^ 50 = (10 ^ 5) ^ 10 := by norm_num
      _ ≤ a ^ 10 := pow_le_pow_left₀ (by norm_num) hPowIdentity_35 10
  have hPowEqBy_301 : a ^ 10 ≤ S₁ := by
    have h := mul_le_mul_of_nonneg_left hG1Impl (pow_nonneg ha0.le 10)
    rw [hS₁]
    nlinarith [pow_nonneg ha0.le 10]
  have hS1 : 10 ^ 9 ≤ S₁ := le_trans (by norm_num) (le_trans h10Impl hPowEqBy_301)
  have extInProof_4 : 1 ≤ S₁ := le_trans (by norm_num) hS1
  obtain ⟨ω, hω⟩ := lBound_5 ((S₁ ^ 9) ^ 140)
  have hAddLeFoldl : ElimBoundHRData (S₁ ^ 9) S₁ (a ^ 10)⁻¹ :=
    { hPowLeS := le_trans (by norm_num) (le_trans hS1 (le_self_pow₀ extInProof_4 (by norm_num)))
      hPowBound_6 := hS1
      hSBound := le_self_pow₀ extInProof_4 (by norm_num)
      hPowLeS_2 := pow_le_pow_right₀ extInProof_4 (by norm_num)
      hLe_9 := by
        rw [one_div]
        exact inv_anti₀ (by positivity) hPowEqBy_301
      hOneBound := inv_le_one_of_one_le₀ (one_le_pow₀ ha1Impl)
      elimBound := ⟨ω, hω⟩ }
  have hH : Real.log (∏ α, (Q α : ℝ)) ≤ a ^ 2 := by
    rw [Real.log_prod (fun α _ => by exact_mod_cast (NeZero.ne (Q α)))]
    have hle : ∀ α ∈ (Finset.univ : Finset (Φ × Fin (r + 1))), Real.log (Q α) ≤ a := by
      intro α _
      have h1 := differentiableOnEqExp α
      have h2 : 0 ≤ Real.log (Q' α : ℝ) := Real.log_natCast_nonneg _
      linarith
    calc ∑ α, Real.log (Q α : ℝ) ≤ ∑ _α : Φ × Fin (r + 1), a := Finset.sum_le_sum hle
      _ = (Fintype.card (Φ × Fin (r + 1)) : ℝ) * a := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ a * a := mul_le_mul_of_nonneg_right hnm ha0.le
      _ = a ^ 2 := by ring
  have hIsRatIdentity := ArtinLSeries.ShiftedCoefficientFamilies.HinnerLengthToListTheory.rationalPoint_4 hscImpl ρ₀ hLamBound_4 J hnm
  rw [hb] at hIsRatIdentity
  have hRatEqDivLeOne : FamilyOperations.RationalPointInProof (famZMod ρ₀ J) (a ^ 10 * sc.G) (a ^ 10 * sc.G ^ 2) (1 / sc.T) := hIsRatIdentity
  have haS : a ≤ S₁ := le_trans (le_self_pow₀ ha1Impl (by norm_num)) hPowEqBy_301
  have logHeightLeNum := logLeSqrt (q' := Q') hAddLeFoldl v ρ₀ (by linarith) ha1Impl haS hH idealAbsNorm_16 hDn hRatEqDivLeOne
  have hca : (c : ℝ) ≤ a := by linarith
  have hS0 : 0 ≤ S₁ := le_trans zero_le_one extInProof_4
  have hε0 : 0 < (a ^ 10)⁻¹ := inv_pos.2 (by positivity)
  have powLePowIffRightOfLtOne : 1 / sc.T ≤ (a ^ 10)⁻¹ := by
    rw [← haTImpl, one_div]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ ha1Impl (by norm_num))
  have hcoefImpl : 2 * ((r : ℝ) + (ρ₀ : ℝ)) + r + 3 ≤ 4 * a := by linarith
  have ho' : 1 / sc.T + (2 * ((r : ℝ) + (ρ₀ : ℝ)) + r + 3) * (a ^ 10)⁻¹ ≤ 5 * a * (a ^ 10)⁻¹ := by
    have h1 : (a ^ 10)⁻¹ ≤ a * (a ^ 10)⁻¹ := le_mul_of_one_le_left hε0.le ha1Impl
    have h2 := mul_le_mul_of_nonneg_right hcoefImpl hε0.le
    linarith
  have hErrBound : (a ^ 5)⁻¹ ≤ ResidueFamilyEstimates.oneInProof sc 5 := by
    unfold ResidueFamilyEstimates.oneInProof
    rw [← haTImpl, ← Real.rpow_natCast a 1000, ← Real.rpow_mul ha0.le, ← Real.rpow_natCast a 5,
      ← Real.rpow_neg ha0.le]
    apply Real.rpow_le_rpow_of_exponent_le ha1Impl
    norm_num
  have h5 : 5 * a ^ 2 * (a ^ 10)⁻¹ ≤ (a ^ 5)⁻¹ := by
    have e : 5 * a ^ 2 * (a ^ 10)⁻¹ = (5 / a ^ 3) * (a ^ 5)⁻¹ := by
      field_simp
    rw [e]
    have ha3Impl : 5 ≤ a ^ 3 := le_trans (by linarith) (le_self_pow₀ ha1Impl (by norm_num))
    have hq : 5 / a ^ 3 ≤ 1 := (div_le_one (by positivity)).2 ha3Impl
    exact mul_le_of_le_one_left (inv_nonneg.2 (by positivity)) hq
  have h11Impl : 2 * a ^ 11 ≤ sc.G := by
    have e : a ^ 1000 = a ^ 11 * a ^ 989 := by ring
    have h2 : 2 ≤ a ^ 989 := le_trans (by linarith) (le_self_pow₀ ha1Impl (by norm_num))
    have h3 : 0 ≤ a ^ 11 := by positivity
    nlinarith
  intro X hX
  obtain ⟨y, hy, distInProof_13⟩ := logHeightLeNum X hX
  refine ⟨c • y, (hy.range.smul c).mono ?_, ?_⟩
  · calc (c : ℝ) * _ ≤ (c : ℝ) * S₁ := mul_le_mul_of_nonneg_left idealAbsNorm_16 hc0
      _ ≤ a * S₁ := mul_le_mul_of_nonneg_right hca hS0
      _ = (2 * a ^ 11) * sc.G := by rw [hS₁]; ring
      _ ≤ sc.G * sc.G := mul_le_mul_of_nonneg_right h11Impl (le_trans zero_le_one hG1Impl)
      _ = sc.G ^ 2 := by ring
  · show dist (c • y) (c • (evalIdentity_2 Q' v ρ₀ (famZMod ρ₀ J)).Y X) ≤ ResidueFamilyEstimates.oneInProof sc 5
    rw [RadialMetricAction.distIdentity]
    calc (c : ℝ) * dist y _ ≤ a * (5 * a * (a ^ 10)⁻¹) :=
          mul_le_mul hca (distInProof_13.trans ho') dist_nonneg ha0.le
      _ = 5 * a ^ 2 * (a ^ 10)⁻¹ := by ring
      _ ≤ (a ^ 5)⁻¹ := h5
      _ ≤ ResidueFamilyEstimates.oneInProof sc 5 := hErrBound

end ArtinLSeries.ShiftedCoefficientFamilies
