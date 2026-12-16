module

public import P.EntropyEstimates.ShiftedEntropyInequality.ScInvAnti
public import P.EntropyEstimates.ShiftedEntropyInequality.SpanUniv
public import P.EntropyEstimates.ScaleWindowEstimates.ExistsNeZeroLog3
public import P.EntropyEstimates.ShiftedEntropyInequality.PadicAlgClMono
public import P.EntropyEstimates.ShiftedEntropyInequality.NeZeroLeSc5
public import P.EntropyEstimates.ShiftedEntropyInequality.DistGt
public import P.GaloisReductionEstimates.RationalBoxSums.PolynomialIdentityGt
public import P.ResidueBoxProfiles.RationalPointProperty.DistEqCone
import P.Framework.PrimePowerFiltrations.EquivariantRules.ShiftProj
import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.Core
import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.ProjectionToBaseCongr
import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.Filter.IndicatorConeTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.ProjectiveLineCones ArtinLSeries.Filter ArtinLSeries.Filter.IndicatorConeTheory_2

theorem mulBoundInProof_418 {sc : UltrafilterTendstoAtTopRepData} (hT : (100 : ℝ) ^ 100 ≤ sc.T) : 8 * ResidueFamilyEstimates.oneInProof sc 3 ≤ ResidueFamilyEstimates.oneInProof sc 4 := by
  have hT0Impl : 0 < sc.T := lt_of_lt_of_le (by positivity) hT
  have h3 : ResidueFamilyEstimates.oneInProof sc 3 = ResidueFamilyEstimates.oneInProof sc 4 ^ 3 := by
    unfold ResidueFamilyEstimates.oneInProof
    rw [← Real.rpow_mul_natCast hT0Impl.le]
    norm_num
  have h4 : ResidueFamilyEstimates.oneInProof sc 4 ≤ 1 / 3 := by
    have h1 : ((100 : ℝ) ^ 100) ^ ((1 : ℝ) / 81) ≤ sc.T ^ ((1 : ℝ) / 81) :=
      Real.rpow_le_rpow (by positivity) hT (by norm_num)
    have h2 : (3 : ℝ) ≤ ((100 : ℝ) ^ 100) ^ ((1 : ℝ) / 81) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      calc (3 : ℝ) ≤ 100 := by norm_num
        _ = (100 : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have e : -((1 / 3 : ℝ) ^ 4) = -((1 : ℝ) / 81) := by norm_num
    unfold ResidueFamilyEstimates.oneInProof
    rw [e, Real.rpow_neg hT0Impl.le]
    calc (sc.T ^ ((1 : ℝ) / 81))⁻¹ ≤ (3 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (h2.trans h1)
      _ = 1 / 3 := by norm_num
  have h0 : 0 ≤ ResidueFamilyEstimates.oneInProof sc 4 := valueNonneg_13 sc 4
  rw [h3]
  nlinarith [mul_nonneg h0 h0]

theorem cardLePow_2 (s : UltrafilterTendstoAtTopRepData) (ht : ResidueFamilyEstimates.TendstoNhdsCondition s) : s.τ ≤ s.T⁻¹ ^ 80 := by
  have hSqrtEqSqrtPos : 0 < s.T := by linarith [s.tEqLeSelfPowLe]
  have hSqrtEqOneLeSqrt_2 : 1 ≤ s.T := by linarith [s.tEqLeSelfPowLe]
  have memComplSingletonIff : s.T ^ (-20 : ℝ) = (s.T ^ 20)⁻¹ := by rw [Real.rpow_neg hSqrtEqSqrtPos.le]; norm_cast
  have he : s.e ≤ (s.T ^ 20)⁻¹ := memComplSingletonIff ▸ ht.2.2
  have hq : s.e / s.T ≤ s.T⁻¹ ^ 21 := by
    calc s.e / s.T = s.e * s.T⁻¹ := div_eq_mul_inv _ _
      _ ≤ (s.T ^ 20)⁻¹ * s.T⁻¹ := mul_le_mul_of_nonneg_right he (inv_nonneg.2 hSqrtEqSqrtPos.le)
      _ = s.T⁻¹ ^ 21 := by rw [← inv_pow]; ring
  have hDivPosIdentity : 0 ≤ s.T⁻¹ := inv_nonneg.2 hSqrtEqSqrtPos.le
  have hinv1 : s.T⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hSqrtEqOneLeSqrt_2
  calc s.τ ≤ (s.e / s.T) ^ 4 := s.hPowBound_2
    _ ≤ (s.T⁻¹ ^ 21) ^ 4 := pow_le_pow_left₀ (div_nonneg s.valuePos.le hSqrtEqSqrtPos.le) hq 4
    _ = s.T⁻¹ ^ 84 := by rw [← pow_mul]
    _ ≤ s.T⁻¹ ^ 80 := pow_le_pow_of_le_one hDivPosIdentity hinv1 (by norm_num)

theorem neZeroLeSc_2 (hH : NeZeroMeasurableConditionCondition) : ∃ C c : ℕ, ∀ (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition), padicAlgCl c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl hMap : ℕ),
      PairFilterLogUpdateCommData C c sc g ε Θ r κ m N ϖ i₀ kl hMap →
    ∀ R' : ℕ, (ϖ : ℝ) * sc.G ^ 2 ≤ R' → (R' : ℝ) ≤ sc.G ^ 4 →
    ∀ sc' : UltrafilterTendstoAtTopRepData, padicAlgCl c sc' g → sc'.ω = sc.ω → sc'.T = sc.T → sc'.G = sc.G → sc'.n = m →
    ∀ (Q' : Fin (m + 1) → ℕ) [∀ i, NeZero (Q' i)], UnivFilterCondition_2 ((g.β * sc.T) ^ c) Q' →
      (∀ i, Real.log (Q' i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ K : ∀ i, w.AtTopMeasureCondition sc' (Q' i) (Cone.coneInProof_2 sc'.n ((iocExp g i₀ kl hMap).indicator fun _ => (1 : ℝ≥0))),
    ∀ B : MixedSampleSpace → AffineHeightSubfieldCondition (κ := κ) Q', IsUniformLocal B →
      sc.ω.EvalGtNcardCondition (1 / 4) fun P => ∀ (h7 : 7 ≤ (P : ℕ)) (Z : MixedSampleSpace → Fin κ → Fin (m + 1) → ZMod ((P : ℕ) ^ sc.n)),
        SubmoduleCondition_2 sc.τ (fun α o => Z o α.1 α.2) (fun α o => ((B o α).val : ℤ)) →
        dist (w.A.reduceFiltration P ((famInProof_10 (κ := κ) ϖ R' K).Y B))
          ((w.core P).evalEqZero_2 (ϖ⁻¹ • ArithmeticProofFramework.ResidueGeometry.aevalEqRange (w.core P).W' (5 * ϖ * m)
            (spanUniv_27 (w.sys P h7) (5 * ϖ) (iocExp g i₀ kl hMap) Z))) ≤ ResidueFamilyEstimates.oneInProof sc 4 := by
  obtain ⟨HasDerivAtCondition, ch, hsh⟩ := ArtinLSeries.Filter.existsNeZeroLog_5
  obtain ⟨addSubgroupInProof_2, cr, hrc⟩ := neZeroLeSc_3 hH
  obtain ⟨cs, hMulMemAdjoin⟩ := distGt_8
  refine ⟨addSubgroupInProof_2, ch + cr + cs + 100, ?_⟩
  intro w sc g hE ε Θ r κ m N _ ϖ i₀ kl hMap hS R' hR1 hR2Impl sc' hEImpl hω hT hG hn Q' _ dirInProof_10 differentiableOnEqExp K B hB
  subst hn
  have hTBound_2 : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith
  have hLe_50 : (100 : ℝ) ≤ Θ := hS.leTransLe
  have hOneStrictBound_2 : (1 : ℝ) ≤ Θ := by linarith
  have hPowIdentity_163 : ∀ c', c' ≤ ch + cr + cs + 100 → Θ ^ c' ≤ sc.T :=
    fun c' h => (pow_le_pow_right₀ hOneStrictBound_2 h).trans hS.hPowBound_7
  have logInProof_149 : sc.T ^ (ch + cr + cs + 100) ≤ g.β := hE.logBound.2.2.2.1
  have hBaseIdentity_4 : (1 : ℝ) ≤ g.β * sc.T := hE.oneLeMul
  have hMBound_6 : ((sc'.n : ℕ) : ℝ) ≤ Θ := (Nat.cast_le.mpr hS.hMLeR).trans hS.r_le
  have hmn : sc'.n ≤ sc.n := hS.hMLeR.trans hS.r_le_n
  have hValueNonneg_21 := g.hValuePos_2
  have hb0Impl := g.hValuePos
  have hWithZeroIdentity : 1 ≤ Real.exp (i₀ * g.η) := Real.one_le_exp (by positivity)
  have hExpEqAddOneLeExp_2 : Real.exp (i₀ * g.η) ≤ sc.T := by
    have hK : (i₀ : ℝ) * g.η ≤ g.K * g.η :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.le_add_right i₀ hMap).trans hS.hAddBound_4) hValueNonneg_21.le
    exact (Real.exp_le_exp.mpr hK).trans hE.logBound.2.2.1
  have hLe_57 : sc.T ≤ ϖ := by
    rw [hS.hExpIdentity]
    have h2 : sc.T ^ 2 ≤ g.β := (pow_le_pow_right₀ coefficientNormInProof (by omega)).trans logInProof_149
    have h3 : g.β ≤ g.β * Real.exp (i₀ * g.η) := le_mul_of_one_le_right hb0Impl.le hWithZeroIdentity
    nlinarith
  have hScEqBy_2 : (ϖ : ℝ) ≤ g.β * sc.T := by
    rw [hS.hExpIdentity]
    have := mul_le_mul_of_nonneg_left hExpEqAddOneLeExp_2 hb0Impl.le
    nlinarith
  have hValueNeZero_16 : (0 : ℝ) < ϖ := by linarith
  have hValuationDistinct_25 : ϖ ≠ 0 := fun h => by rw [h] at hValueNeZero_16; simp at hValueNeZero_16
  have hEDistinct := hsh w sc' g (hEImpl.mono (by omega)) Θ hLe_50 (by rw [hT]; exact hPowIdentity_163 ch (by omega)) κ sc'.n
    hS.hOneLeM hMBound_6 hS.realInProof_6 ϖ R' (by rw [hT]; exact hLe_57) (by rw [hT]; exact hScEqBy_2) (by rw [hG]; exact hR1)
    (by rw [hG]; exact hR2Impl) Q' (by rw [hT]; exact dirInProof_10.mono (pow_le_pow_right₀ hBaseIdentity_4 (by omega)))
    (by rw [hT]; exact differentiableOnEqExp) _ K B hB
  have hMonoIdentity_12 := hrc w sc g (hE.mono (by omega)) ε Θ r κ sc'.n N ϖ i₀ kl hMap (hS.mono le_rfl (by omega))
    R' hR1 hR2Impl sc' (hEImpl.mono (by omega)) hω hT hG rfl Q' (dirInProof_10.mono (pow_le_pow_right₀ hBaseIdentity_4 (by omega))) differentiableOnEqExp K B hB
  rw [hω] at hEDistinct
  have hErrBound : ResidueFamilyEstimates.oneInProof sc' 3 = ResidueFamilyEstimates.oneInProof sc 3 := by unfold ResidueFamilyEstimates.oneInProof; rw [hT]
  have h8Impl := mulBoundInProof_418 (le_trans (pow_le_pow_left₀ (by norm_num) hLe_50 100) (hPowIdentity_163 100 (by omega)))
  have hτ : sc.τ ≤ sc.T⁻¹ ^ 80 := cardLePow_2 sc hE.subfieldIdentity_2
  have hτ' : sc'.τ ≤ sc.T⁻¹ ^ 80 := by rw [← hT]; exact cardLePow_2 sc' hEImpl.subfieldIdentity_2
  have hmeas : MeasurableSet (iocExp g i₀ kl hMap) := by unfold iocExp; exact measurableSet_Ioc
  have hScEqPowLeOne : sc'.τ ≤ 1 := hτ'.trans (pow_le_one₀ (inv_nonneg.2 (by linarith)) (inv_le_one_of_one_le₀ coefficientNormInProof))
  refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono sc.ω (TotalDegreeRegularCondition.EvalGtNcardCondition.depGt sc.ω hEDistinct hMonoIdentity_12) (by norm_num) ?_
  rintro P hP ⟨hPs, primeInProof_32⟩ h7 Z hZImpl
  obtain ⟨-, hPY⟩ := sc.existsComputableEffectiveCase P hP
  have hSqrtBound_2 : ((P : ℕ) : ℝ) ≤ sc'.Y := by
    have hw := sc'.existsComputableEffectiveCase
    rw [hω] at hw
    exact (hw P hP).2
  have hQPos : ∀ α : matrixInProof_2 κ sc'.n, (0 : ℝ) < Q' α.2 := fun α => by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have hQP : ∀ α : matrixInProof_2 κ sc'.n, ((P : ℕ) : ℝ) ^ sc'.n ≤ sc'.τ / 10 * Q' α.2 := by
    intro α
    have hh := (K α.2).hat
    have : ((P : ℕ) : ℝ) ^ sc'.n ≤ sc'.Y ^ sc'.n := pow_le_pow_left₀ (by positivity) hSqrtBound_2 _
    linarith
  obtain ⟨E, squarefreeInProof_10, hOneLeMul_5⟩ := zModLePow_2 (q := fun α : matrixInProof_2 κ sc'.n => Q' α.2)
    (X := fun α o => B o α) hB (m := (P : ℕ) ^ sc'.n) (fun α => by
      have h1 := hQP α
      have h2 : ((P : ℕ) : ℝ) ^ sc'.n ≤ Q' α.2 := by nlinarith [hQPos α, sc'.valuePos_2]
      exact_mod_cast h2)
  have idealSpan_49 : SubmoduleCondition_2 sc'.τ E (fun α o => ((B o α).val : ℤ)) := by
    refine ⟨squarefreeInProof_10, fun α => (hOneLeMul_5 α).trans ?_⟩
    rw [div_le_iff₀ (hQPos α)]
    push_cast
    have h1 := hQP α
    have h2 := mul_nonneg sc'.valuePos_2.le (hQPos α).le
    linarith
  have hScIdentity_7 : IsUniformLocal (fun o (k : Fin κ) (i : Fin (sc'.n + 1)) => E (k, i) o) :=
    ExportDependsOnTheory.submoduleIndep idealSpan_49.1 (Equiv.curry (Fin κ) (Fin (sc'.n + 1)) (ZMod ((P : ℕ) ^ sc'.n)))
  have hZu : IsUniformLocal Z :=
    ExportDependsOnTheory.submoduleIndep hZImpl.1 (Equiv.curry (Fin κ) (Fin (sc'.n + 1)) (ZMod ((P : ℕ) ^ sc.n)))
  have hLogBound_54 : ((sc'.n : ℕ) : ℝ) * Real.log ((P : ℕ) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have hP1 : (1 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ (P : ℕ))
    have hAlgebraMapNeZero : 0 ≤ Real.log ((P : ℕ) : ℝ) := Real.log_nonneg hP1
    have hLLeY : Real.log ((P : ℕ) : ℝ) ≤ Real.log sc.Y := Real.log_le_log (by linarith) hPY
    have hmn' : ((sc'.n : ℕ) : ℝ) ≤ (sc.n : ℝ) := by exact_mod_cast hmn
    have hn0Impl : (0 : ℝ) ≤ sc.n := by positivity
    calc ((sc'.n : ℕ) : ℝ) * Real.log ((P : ℕ) : ℝ) ≤ sc.n * Real.log ((P : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right hmn' hAlgebraMapNeZero
      _ ≤ sc.n * Real.log sc.Y := mul_le_mul_of_nonneg_left hLLeY hn0Impl
      _ ≤ _ := hE.subfieldIdentity_2.2.1
  set oneLtTop := spanUniv_27 (w.sys P h7) (5 * ϖ) (iocExp g i₀ kl hMap)
    (fun o (k : Fin κ) (i : Fin (sc'.n + 1)) => E (k, i) o) with hXE
  set hPowEqLeMulOfOneLeLeft_3 := spanUniv_27 (w.sys P h7) (5 * ϖ) (iocExp g i₀ kl hMap) Z with hXZ
  have hcongInProof_3 : hPowEqLeMulOfOneLeLeft_3 = spanUniv_27 (w.sys P h7) (5 * ϖ) (iocExp g i₀ kl hMap)
      (fun ω k i => lowDigits (P : ℕ) sc'.n (Z ω k i)) :=
    subMembershipIdentity_19 (w.sys P h7) hmn (5 * ϖ) hmeas hZu
  have hZModEqSubgroup : SubmoduleCondition_2 sc.τ (fun α ω => lowDigits (P : ℕ) sc'.n (Z ω α.1 α.2)) (fun α o => ((B o α).val : ℤ)) :=
    polynomialIdentityGt_3 hmn hZImpl
  have hSubfieldIdentityIdentity := hMulMemAdjoin w sc Θ hLe_50 (hPowIdentity_163 cs (by omega)) hE.subfieldIdentity_2 κ sc'.n hS.hOneLeM hMBound_6 hS.realInProof_6 P h7 hLogBound_54 ϖ
    (by exact_mod_cast hValueNeZero_16) _ hmeas sc.τ sc'.τ hτ hτ' _ _ _ hZModEqSubgroup idealSpan_49
  have hSubmoduleMatrixIdentity_10 : IsFixedByStabilizer (fun o (k : Fin κ) (i : Fin (sc'.n + 1)) => E (k, i) o) oneLtTop :=
    submoduleMatrixSubMembership (w.sys P h7) (5 * ϖ) hmeas hScIdentity_7 le_rfl
  have hSubmoduleMatrixEqSys : IsFixedByStabilizer Z hPowEqLeMulOfOneLeLeft_3 := submoduleMatrixSubMembership (w.sys P h7) (5 * ϖ) hmeas hZu hmn
  have hSmulIdentity_11 : SubmoduleMatrixSubmoduleSize (ϖ⁻¹ • oneLtTop) := ((submoduleMatrixIsClosed _).1.smul _ _ hSubmoduleMatrixIdentity_10).impMono hScIdentity_7.1
  have hSmulIdentity_15 : SubmoduleMatrixSubmoduleSize (ϖ⁻¹ • hPowEqLeMulOfOneLeLeft_3) := ((submoduleMatrixIsClosed _).1.smul _ _ hSubmoduleMatrixEqSys).impMono hZu.1
  have evalEqNatDegree : ϖ⁻¹ • aevalEqRange (w.core P).W' (5 * ϖ * (sc'.n : ℝ≥0)) hPowEqLeMulOfOneLeLeft_3 =
      aevalEqRange (w.core P).W' (5 * (sc'.n : ℝ≥0)) (ϖ⁻¹ • hPowEqLeMulOfOneLeLeft_3) := by
    rw [← mulIdentity_813 hZu hSubmoduleMatrixEqSys]
    congr 1
    rw [mul_comm 5 ϖ, mul_assoc, ← mul_assoc ϖ⁻¹, inv_mul_cancel₀ hValuationDistinct_25, one_mul]
  have hidImpl := spanEqMul (w.sys P h7) ϖ hmeas hScIdentity_7
  have hd1Impl : dist (w.A.reduceFiltration P ((famInProof_3 ϖ R' fun v => famInProof_7 (κ := κ) K v).Y B)) ((w.core P).evalEqZero_2 (ϖ⁻¹ • oneLtTop)) ≤
      ResidueFamilyEstimates.oneInProof sc 3 := by
    rw [← hErrBound, hXE, ← hidImpl]
    exact hPs h7 E idealSpan_49
  have hc1 := primeInProof_32 (ϖ⁻¹ • oneLtTop) hSmulIdentity_11
  have hc2Impl : dist ((w.core P).evalEqZero_2 (aevalEqRange (w.core P).W' (5 * (sc'.n : ℝ≥0)) (ϖ⁻¹ • oneLtTop)))
      ((w.core P).evalEqZero_2 (aevalEqRange (w.core P).W' (5 * (sc'.n : ℝ≥0)) (ϖ⁻¹ • hPowEqLeMulOfOneLeLeft_3))) ≤ dist (ϖ⁻¹ • oneLtTop) (ϖ⁻¹ • hPowEqLeMulOfOneLeLeft_3) := by
    rw [(w.core P).isometryInProof.dist_eq]
    exact distBound_25 hSmulIdentity_11 hSmulIdentity_15 _
  have hc3 : dist (ϖ⁻¹ • oneLtTop) (ϖ⁻¹ • hPowEqLeMulOfOneLeLeft_3) ≤ ResidueFamilyEstimates.oneInProof sc 4 / 2 := by
    rw [dist_comm, hcongInProof_3]
    exact hSubfieldIdentityIdentity
  rw [evalEqNatDegree]
  have htriImpl := dist_triangle (w.A.reduceFiltration P ((famInProof_10 (κ := κ) ϖ R' K).Y B))
    ((w.core P).evalEqZero_2 (aevalEqRange (w.core P).W' (5 * (sc'.n : ℝ≥0)) (ϖ⁻¹ • oneLtTop)))
    ((w.core P).evalEqZero_2 (aevalEqRange (w.core P).W' (5 * (sc'.n : ℝ≥0)) (ϖ⁻¹ • hPowEqLeMulOfOneLeLeft_3)))
  have h0 := valueNonneg_13 sc 3
  linarith

end ArtinLSeries.Filter.IndicatorConeTheory
