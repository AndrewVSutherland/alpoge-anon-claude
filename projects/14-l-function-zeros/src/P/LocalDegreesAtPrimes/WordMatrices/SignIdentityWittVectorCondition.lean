module

public import P.LocalDegreesAtPrimes.WordMatrices.Points
public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.MvPolynomialLog
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.Const
public import P.LocalDegreesAtPrimes.WordMatrices.OneLeLim

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
namespace SubMatrixWordWordData
open ArithmeticGaussianGeometry
variable {A : ArithmeticGaussianGeometry} {σ : UltrafilterFilterAtTopExpNonnegData} {d : ArakelovDegree A} (R : (linearIndependentEqInl d σ).Real)
  {𝔏 : Type} [CompleteRankLattice 𝔏] (𝔘 : CompleteRankLattice.UltrafilterSubmoduleSystemProduct σ.𝒰 (fun _ => A.M.Sub Unit) 𝔏)

theorem rangeLeAdd (A : ArithmeticGaussianGeometry) (_J : ℕ) : totalRank (A.M.Sub Unit) ≤ 1 := A.mass.le
def idealInclusion (lam : ℕ → ℕ) (y : ℕ → A.M.F) : L2Filtration 𝔏 :=
  (𝔘.filterEqLim 1 (rangeLeAdd A)).choose fun J => (lam J : ℝ≥0)⁻¹ • y J

structure SignIdentityWittVectorCondition (σ : UltrafilterFilterAtTopExpNonnegData) (lam : ℕ → ℕ) : Prop where
  tendstoGtHyperfilter : Tendsto lam σ.𝒰 atTop
  le : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), (lam J : ℝ) ^ 3 ≤ c * σ.u J

variable {lam : ℕ → ℕ} {c : ℕ} {y z : ℕ → A.M.F}
theorem SignIdentityWittVectorCondition.lamNeZero (hl : SignIdentityWittVectorCondition σ lam) : ∀ᶠ J in (σ.𝒰 : Filter ℕ), lam J ≠ 0 :=
  hl.tendstoGtHyperfilter.eventually_ne_atTop 0
private theorem lamIdentity_2 (hy : A.SubmoduleSubmoduleConditionCondition_2 lam c y) (J : ℕ) :
    ((lam J : ℝ≥0)⁻¹ • y J).truncate c = (lam J : ℝ≥0)⁻¹ • y J :=
  L2Filtration.LowStepFtopData.lamIdentity_2 (by rw [NNReal.coe_natCast]; exact hy.existsComputableEffectiveCase J)
private theorem matrixIdentity_209 (hy : A.SubmoduleSubmoduleConditionCondition_2 lam c y) (hz : A.SubmoduleSubmoduleConditionCondition_2 lam c z) :
    conePairing (idealInclusion 𝔘 lam y) (idealInclusion 𝔘 lam z) =
             ultralimit σ.𝒰 (fun J => conePairing ((lam J : ℝ≥0)⁻¹ • y J) ((lam J : ℝ≥0)⁻¹ • z J)) ∧
      (𝔘.filterEqLim 1 (rangeLeAdd A)).choose
          (fun J => (lam J : ℝ≥0)⁻¹ • y J ⊞₂ (lam J : ℝ≥0)⁻¹ • z J) =
        idealInclusion 𝔘 lam y ⊞₂ idealInclusion 𝔘 lam z ∧
      ∀ a, (idealInclusion 𝔘 lam y).step a =
        ⨅ b ∈ Set.Iio a, 𝔘.cls fun J => ((lam J : ℝ≥0)⁻¹ • y J).step b :=
  (𝔘.filterEqLim 1 (rangeLeAdd A)).choose_spec _ _ fun ε hε =>
    ⟨c, .of_forall fun J => by simp [lamIdentity_2 hy, lamIdentity_2 hz, hε.le]⟩
private theorem lamGt (hy : A.SubmoduleSubmoduleConditionCondition_2 lam c y) : L2Filtration.FilterDistCondition σ.𝒰 fun J => (lam J : ℝ≥0)⁻¹ • y J :=
  .lowInt c (.of_forall (lamIdentity_2 hy))
private theorem idealInclusionEqLam (hy : A.SubmoduleSubmoduleConditionCondition_2 lam c y) :
    idealInclusion 𝔘 lam y = 𝔘.mvPolynomialIffHyperfilter fun J => (lam J : ℝ≥0)⁻¹ • y J :=
  L2Filtration.ext (funext fun a => ((matrixIdentity_209 𝔘 hy hy).2.2 a).trans (𝔘.stepEqIio (lamGt hy) a).symm)
theorem idealInclusionEqIio (hl : SignIdentityWittVectorCondition σ lam) (hy : A.SubmoduleSubmoduleConditionCondition_2 lam c y) (β : ℝ) :
    (idealInclusion 𝔘 lam y).step β = ⨅ b ∈ Set.Iio β, 𝔘.cls fun J => (y J).step (b * lam J) := by
  rw [(matrixIdentity_209 𝔘 hy hy).2.2]
  refine iInf_congr fun b => iInf_congr fun _ => 𝔘.clsIdentity ?_
  filter_upwards [hl.lamNeZero] with J hJImpl using L2Filtration.stepIdentity_33 hJImpl _ _
theorem idealInclusionLeCls (hl : SignIdentityWittVectorCondition σ lam) (hy : A.SubmoduleSubmoduleConditionCondition_2 lam c y) {b β : ℝ} (h : b < β) :
    (idealInclusion 𝔘 lam y).step β ≤ 𝔘.cls fun J => (y J).step (b * lam J) := by
  rw [idealInclusionEqIio 𝔘 hl hy]
  exact iInf₂_le b h
theorem clsLeIdealInclusion (hl : SignIdentityWittVectorCondition σ lam) (hy : A.SubmoduleSubmoduleConditionCondition_2 lam c y) (β : ℝ) :
    (𝔘.cls fun J => (y J).step (β * lam J)) ≤ (idealInclusion 𝔘 lam y).step β := by
  rw [idealInclusionEqIio 𝔘 hl hy]
  exact le_iInf₂ fun b hb => OrderHomClass.mono 𝔘.cls fun J =>
    (y J).anti (mul_le_mul_of_nonneg_right (le_of_lt hb) (Nat.cast_nonneg _))
theorem idealInclusionLam (hl : SignIdentityWittVectorCondition σ lam) (hy : A.SubmoduleSubmoduleConditionCondition_2 lam c y) : (idealInclusion 𝔘 lam y).LowStepFtopData c := by
  have w := L2Filtration.lowIteEqLeft (idealInclusion 𝔘 lam y) c
  rw [NNReal.coe_natCast, idealInclusionEqLam 𝔘 hy, ← 𝔘.limIdentity_7 (lamGt hy)] at w
  rw [idealInclusionEqLam 𝔘 hy]
  simpa only [lamIdentity_2 hy] using w
theorem tendstoGtMatrix_4 (hl : SignIdentityWittVectorCondition σ lam) (hy : A.SubmoduleSubmoduleConditionCondition_2 lam c y) (hz : A.SubmoduleSubmoduleConditionCondition_2 lam c z) :
    Tendsto (fun J => conePairing (y J) (z J) / (lam J : ℝ) ^ 2) σ.𝒰
      (𝓝 (conePairing (idealInclusion 𝔘 lam y) (idealInclusion 𝔘 lam z))) := by
  rw [idealInclusionEqLam 𝔘 hy, idealInclusionEqLam 𝔘 hz]
  refine (𝔘.tendstoGtLim (lamGt hy) (lamGt hz)).congr fun J => ?_
  rw [RadialMetricAction.matrixIdentity_4, RadialMetricAction.matrixIdentity, RadialMetricAction.matrixIdentity_4, RadialMetricAction.matrixIdentity (z J)]
  push_cast
  ring
theorem tendstoGtLam_10 (hl : SignIdentityWittVectorCondition σ lam) (hy : A.SubmoduleSubmoduleConditionCondition_2 lam c y) :
    Tendsto (fun J => (y J).firstMoment / lam J) σ.𝒰 (𝓝 (idealInclusion 𝔘 lam y).firstMoment) := by
  rw [idealInclusionEqLam 𝔘 hy]
  refine (𝔘.tendstoGtLim_2 (lamGt hy)).congr fun J => ?_
  rw [L2Filtration.mulIdentity_2]
  push_cast
  ring
theorem idealInclusionIdentity_7 (hl : SignIdentityWittVectorCondition σ lam) (hy : A.SubmoduleSubmoduleConditionCondition_2 lam c y) (hz : A.SubmoduleSubmoduleConditionCondition_2 lam c z) :
    idealInclusion 𝔘 lam (fun J => y J ⊞₂ z J) = idealInclusion 𝔘 lam y ⊞₂ idealInclusion 𝔘 lam z := by
  rw [← (matrixIdentity_209 𝔘 hy hz).2.1]
  exact congrArg (𝔘.filterEqLim 1 (rangeLeAdd A)).choose (funext fun J => RadialMetricAction.boxIdentity _ _ _)
theorem tendstoGtDist_4 (hl : SignIdentityWittVectorCondition σ lam) (hy : A.SubmoduleSubmoduleConditionCondition_2 lam c y) (hz : A.SubmoduleSubmoduleConditionCondition_2 lam c z) (ξ : ℝ≥0) :
    Tendsto (fun J => dist (ξ • y J) (z J) / lam J) σ.𝒰
      (𝓝 (dist (ξ • idealInclusion 𝔘 lam y) (idealInclusion 𝔘 lam z))) := by
  have hξ := 𝔘.limIdentity_2 (lamGt hy) (t := fun _ => ξ) tendsto_const_nhds
  rw [idealInclusionEqLam 𝔘 hy, idealInclusionEqLam 𝔘 hz, ← hξ.2]
  refine (𝔘.tendstoGtDist hξ.1 (lamGt hz)).congr fun J => ?_
  rw [smul_smul, mul_comm, ← smul_smul, RadialMetricAction.distIdentity]
  push_cast
  ring
theorem idealInclusionIdentity_18 (hl : SignIdentityWittVectorCondition σ lam) (hy : A.SubmoduleSubmoduleConditionCondition_2 lam c y) (g : ℕ → renamingGroup MixedAlphabetIndex) {γ₀ : 𝔏 → 𝔏}
    (h : ∀ S, γ₀ (𝔘.cls S) = 𝔘.cls fun J => (A.act.hom (g J)).app Unit (S J)) (β : ℝ) :
    (idealInclusion 𝔘 lam fun J => A.toGaussianGeometry.actFiltration (g J) (y J)).step β = γ₀ ((idealInclusion 𝔘 lam y).step β) := by
  have logLeNatAbs : ∀ J (S : A.M.Sub Unit), val ((A.act.hom (g J)).app Unit S) = val S :=
    fun J => A.rank_act (g J) Unit
  obtain ⟨F, hF, -⟩ := 𝔘.injectiveEqIsPushout 𝔘 (fun J S => (A.act.hom (g J)).app Unit S) 1
    (.of_forall fun J => ⟨fun _ _ => (A.act.hom (g J)).mono, fun a b _ => by rw [logLeNatAbs, logLeNatAbs, one_mul]⟩)
  have hvImpl : ∀ S, val (F S) = val S := fun S => by
    obtain ⟨S, rfl⟩ := 𝔘.surj S
    simp only [hF, 𝔘.hClsEqTendstoGt, logLeNatAbs]
  have ht : F ⊤ = ⊤ := by
    rw [← 𝔘.idealInclusionEqTop, hF]
    exact congrArg 𝔘.cls (funext fun J => (A.act.hom (g J)).appEqTop)
  have e := 𝔘.clsGt 𝔘 (fun J => ⟨(A.act.hom (g J)).app Unit, OrderHomClass.mono _⟩)
    (fun J => A.rank_act (g J) Unit) (fun J => (A.act.hom (g J)).appEqTop) F hvImpl ht hF (lamGt hy)
  simp only [L2Filtration.lipschitzWithMkOneEq] at e
  obtain ⟨S, hS⟩ := 𝔘.surj ((idealInclusion 𝔘 lam y).step β)
  rw [idealInclusionEqLam 𝔘 (hy.valuationStrictBound g), ← hS, h, ← hF, hS, idealInclusionEqLam 𝔘 hy, ← L2Filtration.stepIdentity_2 F hvImpl ht, e]
  rfl
theorem lamInProof_36 {r : ℕ → ℕ}
    (hy : ∀ J, A.IsFiniteStepGenerated (y J) ∧ BinaryForms.IsIntegerStepWithin (y J) (r J) ∧ r J ≤ c * lam J) : A.SubmoduleSubmoduleConditionCondition_2 lam c y :=
  fun J => ⟨(hy J).1, (hy J).2.1.lamInProof_2 (hy J).2.2⟩
theorem tendstoGtLog_13 (hl : SignIdentityWittVectorCondition σ lam) (hz : A.SubmoduleSubmoduleConditionCondition_2 lam c z) {x : ℕ → ℚ} {ξ : ℝ≥0}
    (hx : Tendsto (fun J => lam J * Real.log |(x J : ℝ)| / σ.u J) σ.𝒰 (𝓝 ξ)) :
    Tendsto (fun J => (z J).firstMoment * Real.log |(x J : ℝ)| / σ.u J) σ.𝒰
      (𝓝 (ξ • idealInclusion 𝔘 lam z).firstMoment) := by
  rw [L2Filtration.mulIdentity_2, mul_comm (ξ : ℝ)]
  refine ((tendstoGtLam_10 𝔘 hl hz).mul hx).congr' ?_
  filter_upwards [hl.lamNeZero] with J hJImpl
  rw [div_mul_div_comm, mul_left_comm, mul_div_mul_left _ _ (Nat.cast_ne_zero.2 hJImpl)]
theorem existsWittVectorTruncate (hl : SignIdentityWittVectorCondition σ lam) {r : ℕ → ℕ} {x : ℕ → ℚ} {ξ : ℝ≥0}
    (hz : ∀ J, A.IsFiniteStepGenerated (z J) ∧ BinaryForms.IsIntegerStepWithin (z J) (r J) ∧ r J ≤ c * lam J ∧ 1 ≤ |x J|)
    (hx : Tendsto (fun J => lam J * Real.log |(x J : ℝ)| / σ.u J) σ.𝒰 (𝓝 ξ)) :
    ∃ l : SubMatrixWordWordData A σ, l.WordCondition ∧ R.U l = ((surjectiveIffValuation R 𝔘).realizeFiltration (ξ • idealInclusion 𝔘 lam z)).pt.1 ∧
      ∀ J U, A.IsStepGenerated U →
        d.supportGtLog (l.S J) (l.t J) U = d.supportGtLog (subInProof_37 (z J) (r J)) (matrixInProof_110 (x J) (r J)) U := by
  have h : LamFilterConditionFinOneLeData σ lam c z r x ξ := ⟨hl.le, fun J => (hz J).1, fun J => (hz J).2.1,
    fun J => (hz J).2.2.1, fun J => (hz J).2.2.2, hx⟩
  have hy : A.SubmoduleSubmoduleConditionCondition_2 lam c z := lamInProof_36 fun J => ⟨(hz J).1, (hz J).2.1, (hz J).2.2.1⟩
  have hU := (h.mulNegMulBound.U R).1
  refine ⟨h.subInProof_69, h.mulNegMulBound, (ClosedSubmoduleSystem.aEqB_25 ((surjectiveIffValuation R 𝔘).realizeFiltration _).pt.2 hU ?_
    ((h.integralIdentityLeEvalDistinct R (tendstoGtLog_13 𝔘 hl hy hx)).trans ((surjectiveIffValuation R 𝔘).integralIdentityIdentity_8 _).ge)).symm,
    fun _ _ _ => rfl⟩
  refine (surjectiveIffValuation R 𝔘).grpOverBound_3 ((idealInclusionLam 𝔘 hl hy).smul ξ) hU fun β =>
    ClosedSubmoduleSystem.aLeN hU fun ε hε => ?_
  by_cases hbot : ξ = 0 ∧ 0 < β
  · obtain ⟨rfl, h0⟩ := hbot
    rw [RadialMetricAction.valueEqZero_3, L2Filtration.stepEqBot, if_neg (not_le.2 h0), GeometryPlace.subEqBot, ClosedSubmoduleSystem.subEqBot_4]
    exact bot_le
  obtain ⟨b₀, b, hb, hβ, hs⟩ : ∃ b₀ b : ℝ, b < b₀ ∧ β ≤ ε + ξ * b ∧
      (ξ • idealInclusion 𝔘 lam z).step β ≤ (idealInclusion 𝔘 lam z).step b₀ := by
    rcases eq_or_ne ξ 0 with rfl | hξ
    · refine ⟨-c, -c - 1, by linarith, ?_,
        le_top.trans_eq ((idealInclusionLam 𝔘 hl hy).low _ le_rfl).symm⟩
      simp only [NNReal.coe_zero, zero_mul, add_zero]
      linarith [not_lt.1 fun h => hbot ⟨rfl, h⟩]
    · have hp : (0 : ℝ) < ξ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hξ)
      refine ⟨β / ξ, (β - ε) / ξ, (div_lt_div_iff_of_pos_right hp).2 (by linarith), ?_,
        (L2Filtration.stepBoundInProof hξ _ _).le⟩
      rw [mul_div_cancel₀ _ hp.ne']
      linarith
  have w : ∀ J, A.IsStepGenerated ((z J).step (b * lam J)) := fun J => (hz J).1.2 _
  have hY := (tendstoGt_14 R _ w).1.1
  calc R.C.scale (-β) ((surjectiveIffValuation R 𝔘).realize ((ξ • idealInclusion 𝔘 lam z).step β))
    _ ≤ R.C.scale (-β) (R.U (intermediateFieldGt _ w)) := (ClosedSubmoduleSystem.monotoneInProof _ ((surjectiveIffValuation R 𝔘).pure _).1 hY).2
        (((surjectiveIffValuation R 𝔘).realize.mono (hs.trans (idealInclusionLeCls 𝔘 hl hy hb))).trans (grpOverIdentity_16 R 𝔘 _ w).le)
    _ ≤ R.C.scale (-ε + -(ξ * b)) (R.U (intermediateFieldGt _ w)) := ClosedSubmoduleSystem.subAddCancelSubNonnegLe (by linarith) hY
    _ = R.C.scale (-ε) (R.U (mvPolynomialPolynomial_2 (ξ * b) (intermediateFieldGt _ w))) := by
      rw [ClosedSubmoduleSystem.singleEqMul _ _ hY]; exact congrArg _ (R.hEqInProof_6 _ _).symm
    _ ≤ R.C.scale (-ε) (R.U h.subInProof_69) :=
      (ClosedSubmoduleSystem.monotoneInProof _ (R.mem _) (R.C.L_le_C _ hU)).2 (R.mono (h.mulBoundInProof_81 b w fun _ => le_rfl))
theorem tendstoGt_30 {l : SubMatrixWordWordData A σ} (h : l.WordCondition) (U : ℕ → A.M.Sub Unit)
    (hU : ∀ J, A.IsStepGenerated (U J)) :
    Tendsto (fun J => d.supportGtLog (l.S J) (l.t J) (U J) / σ.u J) σ.𝒰
      (𝓝 (R.C.limUnderAtTop_2 (R.U (intermediateFieldGt U hU)) (R.U l))) := by
  obtain ⟨mem, ⟨φ₀, hφ₀⟩, integralIdentity⟩ := h.U R
  obtain ⟨pure, rk⟩ := tendstoGt_14 R U hU
  obtain ⟨C, hC⟩ := l.norm
  obtain ⟨φ, h₀, h₁, h₂⟩ : ∃ φ : ℝ, 0 ≤ φ ∧ φ₀ ≤ φ ∧ C ≤ φ :=
    ⟨max 0 (max φ₀ C), by simp, by simp, by simp⟩
  have value := (ClosedSubmoduleSystem.comapDistinctEqIntegralIdentity_2 pure mem φ).2
  rw [← ClosedSubmoduleSystem.comapDistinctIdentity pure mem (ClosedSubmoduleSystem.BoundedDegreeImpl.mono hφ₀ h₁).2, ClosedSubmoduleSystem.nIdentity] at value
  have err := ((UltrafilterFilterAtTopExpNonnegData.FilterCondition_3.algebraMapInProof_6 l.rank 2).add σ.filterConditionGtOne).tendstoGtMul.const_mul 3
  rw [mul_zero] at err
  rw [value, mul_comm φ]
  refine ((integralIdentity.sub (tendstoGtMatrix_13 R h hU φ)).add (rk.mul (σ.tendstoGtLog_10 φ))).congr_dist
    (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ err)
  filter_upwards [hC, h.subEqTop_9, σ.atTopInProof] with J hJImpl top hu
  have norm : StepLogCondition_2 (l.t J) (expInProof_19 (σ.u J) φ) := fun k i => (hJImpl k i).trans <| by
    rw [expInProof_19, if_pos h₀, Rat.cast_intCast]
    exact (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right h₂ hu.le)).trans (Int.le_ceil _)
  have app := d.matrixLeCard_2 (l.word J) top (hU J) (valuePos_42 (σ.u J) φ) norm
  rw [Fintype.card_fin] at app
  rw [Real.dist_eq, ← mul_div_assoc, ← mul_div_assoc, ← sub_div, ← add_div, ← sub_div, abs_div,
    abs_of_pos hu, abs_sub_comm]
  exact div_le_div_of_nonneg_right app hu.le
section Sum
variable {v : GeometryPlace 𝔏} {n : v.T.toLatticeSystem.X} {φ : ℝ} {χ : ℕ → A.M.Sub Unit → ℝ}
  (lim : ∀ U : ℕ → A.M.Sub Unit, (∀ J, A.IsStepGenerated (U J)) →
    Tendsto (fun J => χ J (U J)) σ.𝒰 (𝓝 (v.T.limUnderAtTop_2 (v.realize (𝔘.cls U)) n.pt.1)))
include lim

theorem stepBoundInProof_54 (hy : ∀ J, A.IsFiniteStepGenerated (y J)) (hb : v.T.BoundedDegreeImpl n.pt.1 φ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ J in (σ.𝒰 : Filter ℕ), ∀ a b, a ≤ b → |χ J ((y J).step a) - χ J ((y J).step b)| ≤
      φ * (val ((y J).step a) - val ((y J).step b)) + ε := by
  let E J a b := |χ J ((y J).step a) - χ J ((y J).step b)| ≤
    φ * (val ((y J).step a) - val ((y J).step b)) + ε
  have pick : ∀ J, ∃ a b, a ≤ b ∧ (E J a b → ∀ a b, a ≤ b → E J a b) := fun J => by
    by_contra! h
    obtain ⟨a, b, hab, supportLeLog⟩ := (h 0 0 le_rfl).2
    exact supportLeLog (h a b hab).1
  choose a b hab hp using pick
  have lhs := ((lim _ fun J => (hy J).2 (a J)).sub (lim _ fun J => (hy J).2 (b J))).abs
  have rhs := (((𝔘.tendstoGtAtTop_8 fun J => (y J).step (a J)).sub
    (𝔘.tendstoGtAtTop_8 fun J => (y J).step (b J))).const_mul φ).add_const ε
  have lt := (v.grpOverClosed hb
    (OrderHomClass.mono 𝔘.cls fun J => (y J).anti (hab J))).trans_lt (lt_add_of_pos_right _ hε)
  filter_upwards [lhs.eventually_lt rhs lt] with J hJImpl using hp J hJImpl.le
theorem tendstoGtLam_8 (hl : SignIdentityWittVectorCondition σ lam) (hy : A.SubmoduleSubmoduleConditionCondition_2 lam c y) (hφ : 0 ≤ φ)
    (hb : v.T.BoundedDegreeImpl n.pt.1 φ) (h0 : v.integralIdentity n = 0) (bot : ∀ J, χ J ⊥ = 0) (top : ∀ J, χ J ⊤ = 0) :
    Tendsto (fun J => ∫ a, χ J (((lam J : ℝ≥0)⁻¹ • y J).step a)) σ.𝒰
      (𝓝 (v.b (idealInclusion 𝔘 lam y) n)) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨δ, hδ, hNormLeD⟩ := exists_pos_mul_lt (div_pos hε three_pos) (2 * dist n L2Point.o + 2 * φ)
  obtain ⟨K, hK⟩ := exists_nat_ge ((c + δ) / δ)
  rw [div_le_iff₀ hδ] at hK
  have hSqrtIdentity_2 : (0 : ℝ) < δ * (2 * K) := by linarith [c.cast_nonneg (α := ℝ)]
  obtain ⟨η, hη, e⟩ : ∃ η : ℝ, 0 < η ∧ δ * (2 * K) * η = ε / 3 :=
    ⟨ε / 3 / (δ * (2 * K)), by positivity, mul_div_cancel₀ _ hSqrtIdentity_2.ne'⟩
  have isOpenMemTarget := v.iocGrpOver (idealInclusionLam 𝔘 hl hy) hδ hφ h0 hb
    (C := fun i => 𝔘.cls fun J => (y J).step (i * δ * lam J))
    (fun i => idealInclusionLeCls 𝔘 hl hy (by push_cast; linarith)) (fun i => clsLeIdealInclusion 𝔘 hl hy _) hK
  have sumsImpl := (tendsto_finsetSum (Finset.Ioc (-(K : ℤ)) K) fun i _ =>
    lim _ fun J => (hy J).1.2 (i * δ * lam J)).const_mul δ
  filter_upwards [Metric.tendsto_nhds.1 sumsImpl (ε / 3) (by positivity), hl.lamNeZero,
    stepBoundInProof_54 𝔘 lim (fun J => (hy J).1.smul (lam J : ℝ≥0)⁻¹) hb hη] with J h₁ ne evalBoundInProof
  have h₂ := (hy.existsComputableEffectiveCase J).stepIoc ((hy J).1.smul _).1 hδ hφ (χ J) (bot J) (top J)
    evalBoundInProof (K := K) (by linarith)
  simp only [L2Filtration.stepIdentity_33 ne _ (_ * δ), show totalRank (A.M.Sub Unit) = 1 from A.mass, mul_one,
    mul_add δ] at h₂
  rw [Real.dist_eq, abs_lt] at h₁ ⊢
  rw [abs_le] at h₂ isOpenMemTarget
  constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2, isOpenMemTarget.1, isOpenMemTarget.2, e]
end Sum

theorem tendstoGtIoc_3 (hl : SignIdentityWittVectorCondition σ lam) {r : ℕ → ℕ} (hr : ∀ J, r J ≤ c * lam J) {a : ℕ → ℝ}
    (ha : Tendsto (fun J => a J / σ.u J) σ.𝒰 (𝓝 0)) : Tendsto (fun J =>
      (∑ i ∈ Finset.Ioc (-(r J : ℤ)) (r J), FiniteMassSubmoduleSystem.rank ((y J).step i) * a J) / (lam J * σ.u J))
      σ.𝒰 (𝓝 0) := by
  have lim := ha.abs.const_mul (2 * c : ℝ)
  rw [abs_zero, mul_zero] at lim
  refine squeeze_zero_norm' ?_ lim
  filter_upwards [hl.lamNeZero, σ.atTopInProof] with J hJImpl hu
  have hp : (0 : ℝ) < lam J * σ.u J := mul_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero hJImpl)) hu
  have hs := Finset.sum_le_card_nsmul (Finset.Ioc (-(r J : ℤ)) (r J))
    (fun i => FiniteMassSubmoduleSystem.rank ((y J).step i)) 1 fun i _ =>
      (CompleteRankLattice.leTopOrdNonnegLe ((y J).step i)).trans_eq A.mass
  rw [Int.card_Ioc, show ((r J : ℤ) - -(r J : ℤ)).toNat = 2 * r J by omega, nsmul_eq_mul,
    mul_one] at hs
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hp, ← Finset.sum_mul, abs_mul, div_le_iff₀ hp, abs_div,
    abs_of_pos hu, abs_of_nonneg (Finset.sum_nonneg fun (i : ℤ) _ =>
      show (0 : ℝ) ≤ FiniteMassSubmoduleSystem.rank ((y J).step i) from CompleteRankLattice.padicValRatNonneg ((y J).step i))]
  have hr' : (r J : ℝ) ≤ c * lam J := by exact_mod_cast hr J
  calc _ ≤ 2 * c * lam J * |a J| := by gcongr; push_cast at hs; linarith
    _ = _ := by field_simp
theorem tendstoGtIoc_2 (hl : SignIdentityWittVectorCondition σ lam) {l : SubMatrixWordWordData A σ} (h : l.WordCondition) {r : ℕ → ℕ}
    (hy : ∀ J, A.IsFiniteStepGenerated (y J) ∧ BinaryForms.IsIntegerStepWithin (y J) (r J) ∧ r J ≤ c * lam J) (n : R.C.X)
    (hn : n.pt.1 = R.C.scale (R.C.toLatticeSystem.logIndex (R.U l)) (R.U l)) {a : ℕ → ℝ}
    (ha : Tendsto (fun J => a J / σ.u J) σ.𝒰 (𝓝 (R.C.toLatticeSystem.logIndex (R.U l)))) :
    Tendsto (fun J => (∑ i ∈ Finset.Ioc (-(r J : ℤ)) (r J), (d.supportGtLog (l.S J) (l.t J) ((y J).step i) -
      FiniteMassSubmoduleSystem.rank ((y J).step i) * a J)) / (lam J * σ.u J)) σ.𝒰
      (𝓝 ((surjectiveIffValuation R 𝔘).b (idealInclusion 𝔘 lam y) n)) := by
  obtain ⟨mem, ⟨φ, hφ⟩, integralIdentity⟩ := h.U R
  let χ : ℕ → A.M.Sub Unit → ℝ := fun J U =>
    (d.supportGtLog (l.S J) (l.t J) U - FiniteMassSubmoduleSystem.rank U * d.rationalMapDegreeDefect (l.S J) (l.t J)) / σ.u J
  have bot : ∀ J, χ J ⊥ = 0 := fun J => by simp [χ, d.botEqZero_2 (l.word J), FiniteMassSubmoduleSystem.rank_bot]
  have top : ∀ J, χ J ⊤ = 0 := fun J => by
    simp [χ, d.topIdentity_25, show FiniteMassSubmoduleSystem.rank (⊤ : A.M.Sub Unit) = 1 from A.mass]
  have lim : ∀ U : ℕ → A.M.Sub Unit, (∀ J, A.IsStepGenerated (U J)) →
      Tendsto (fun J => χ J (U J)) σ.𝒰 (𝓝 (R.C.limUnderAtTop_2 ((surjectiveIffValuation R 𝔘).realize (𝔘.cls U)) n.pt.1)) :=
    fun U hU => by
      obtain ⟨pure, rk⟩ := tendstoGt_14 R U hU
      rw [grpOverIdentity_16 R 𝔘 U hU, hn, ← neg_neg (R.C.toLatticeSystem.logIndex _), ClosedSubmoduleSystem.addIdentity_30 pure mem,
        neg_mul, mul_comm, ← sub_eq_add_neg]
      exact ((tendstoGt_30 R h U hU).sub (rk.mul integralIdentity)).congr fun J => by simp only [χ]; ring
  have h0 : (surjectiveIffValuation R 𝔘).integralIdentity n = 0 := by
    change R.C.toLatticeSystem.logIndex n.pt.1 = 0
    rw [hn, ClosedSubmoduleSystem.integralIdentityIdentity_6 _ mem]
    simp
  have main := tendstoGtLam_8 𝔘 (v := surjectiveIffValuation R 𝔘) lim hl (lamInProof_36 hy) (by positivity)
    (hn ▸ (ClosedSubmoduleSystem.BoundedDegreeImpl.mono hφ (le_abs_self φ)).finrankEqSubmodule (R.mem l) _) h0 bot top
  have diff : Tendsto (fun J => (d.rationalMapDegreeDefect (l.S J) (l.t J) - a J) / σ.u J) σ.𝒰 (𝓝 0) := by
    simpa only [sub_div, sub_self] using integralIdentity.sub ha
  have sum := main.add (tendstoGtIoc_3 (y := y) hl (fun J => (hy J).2.2) diff)
  rw [add_zero] at sum
  refine sum.congr' ?_
  filter_upwards [hl.lamNeZero, σ.atTopInProof] with J hJImpl hu
  have hAlgebraMapNeZero : (lam J : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hJImpl
  simp only [L2Filtration.stepIdentity_33 hJImpl]
  rw [Measure.integral_comp_mul_right (fun a => χ J ((y J).step a)),
    (hy J).2.1.stepEqIoc _ (bot J) (top J), abs_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)),
    smul_eq_mul, Finset.mul_sum, Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by simp only [χ]; field_simp; ring
theorem tendstoGtIoc (hl : SignIdentityWittVectorCondition σ lam) {l : SubMatrixWordWordData A σ} (h : l.WordCondition) {r : ℕ → ℕ}
    (hy : ∀ J, A.IsFiniteStepGenerated (y J) ∧ BinaryForms.IsIntegerStepWithin (y J) (r J) ∧ r J ≤ c * lam J) (n : R.C.X)
    (hn : n.pt.1 = R.C.scale (R.C.toLatticeSystem.logIndex (R.U l)) (R.U l)) :
    Tendsto (fun J => (∑ i ∈ Finset.Ioc (-(r J : ℤ)) (r J), (d.supportGtLog (l.S J) (l.t J) ((y J).step i) -
      FiniteMassSubmoduleSystem.rank ((y J).step i) * (R.C.toLatticeSystem.logIndex (R.U l) * σ.u J))) / (lam J * σ.u J)) σ.𝒰
      (𝓝 ((surjectiveIffValuation R 𝔘).b (idealInclusion 𝔘 lam y) n)) :=
  tendstoGtIoc_2 R 𝔘 hl h hy n hn (tendsto_const_nhds.congr'
    (σ.atTopInProof.mono fun J hu => (mul_div_cancel_right₀ _ hu.ne').symm))
end SubMatrixWordWordData
end ArithmeticProofFramework
