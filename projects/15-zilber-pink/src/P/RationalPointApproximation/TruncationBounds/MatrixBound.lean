module
public import P.RationalPointApproximation.TruncationBounds.ResIdentity
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.Data
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.ValueEqZero
public import P.Framework.SubmoduleSystems.L2Filtrations.DegIdentityTopIdentityGt
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.OfApply
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MatrixIdentity
public import P.GaloisReductionEstimates.FiltrationReduction.DistBound
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.MonoMonotoneTopValEqData
public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.SubBound

@[expose] public section

noncomputable section
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework RadialMetricAction BinaryForms

theorem lipschitzWithGtMatrix_2 {L : Type} [CompleteRankLattice L] (x : L2Filtration L) :
    LipschitzWith (Real.toNNReal (radius x)) fun y : L2Filtration L => conePairing x y := by
  refine LipschitzWith.of_dist_le_mul fun y y' => ?_
  rw [Real.dist_eq, Real.coe_toNNReal _ (valueNonneg x)]
  exact matrixLeDist_2 x y y'

theorem supportMonomialNeZero_4 {K : Type} [Field K] (s : OnePoint K) : BinaryForms.homogeneousCoords s ≠ 0 := by
  induction s using OnePoint.rec with
  | infty => intro h; exact one_ne_zero (congrArg Prod.fst h : (1 : K) = 0)
  | coe a => intro h; exact one_ne_zero (congrArg Prod.snd h : (1 : K) = 0)

theorem stepEqBot_18 {L : Type} [CompleteRankLattice L] {y : L2Filtration L} (hy : (Set.range y.step).Finite) :
    ∃ b₀ b₁ : ℝ, (∀ b ≤ b₀, y.step b = ⊤) ∧ ∀ b, b₁ ≤ b → y.step b = ⊥ := by
  have hex : ∀ U ∈ Set.range y.step, ∃ a, y.step a = U := fun U hU => hU
  choose! f hf using hex
  set S := ∑ U ∈ hy.toFinset, |f U|
  have hle : ∀ a, |f (y.step a)| ≤ S := fun a =>
    Finset.single_le_sum (f := fun U => |f U|) (fun _ _ => abs_nonneg _) (by simp)
  refine ⟨-S, S, fun b hb => ?_, fun b hb => ?_⟩
  · refine le_antisymm le_top ?_
    rw [← y.top]
    refine iSup_le fun a => ?_
    have h1 : b ≤ f (y.step a) := by linarith [neg_abs_le (f (y.step a)), hle a]
    calc y.step a = y.step (f (y.step a)) := (hf _ ⟨a, rfl⟩).symm
      _ ≤ y.step b := y.anti h1
  · refine le_antisymm ?_ bot_le
    rw [← y.bot]
    refine le_iInf fun a => ?_
    have h1 : f (y.step a) ≤ b := by linarith [le_abs_self (f (y.step a)), hle a]
    calc y.step b ≤ y.step (f (y.step a)) := y.anti h1
      _ = y.step a := hf _ ⟨a, rfl⟩

theorem stepIdentity_98 {K : Type} [Field K] {N : FiniteMassSubmoduleSystem.{0} K} (c : SaturatedFiltration N) (p : K × K) (a : ℝ) :
    (c.fiber p).step a = (c.step a).fiber p := by
  show (c.stepGt_2 p).toL2Filtration.step a = _
  rw [IsL2Filtration.stepEqApp]

namespace DepSubalgebraEndDegreeDepData
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : FiniteMassSubmoduleSystem.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : PairCondition 𝔽 O M P 𝔓} {ι : O →+* AlgebraicClosureZMod P} {R : FiniteMassSubmoduleSystem.{0} (AlgebraicClosureZMod P)}
  (Z : DepSubalgebraEndDegreeDepData B ι R)

theorem constBound_3 {𝔟 : SaturatedFamily M} (h : 𝔟.HasFiniteDegree) (U : M.Sub Unit) {p : AlgebraicClosureZMod P × AlgebraicClosureZMod P} (hp : p ≠ 0) :
    (𝔟.degreeOfLeN (SaturatedFamily.const U)).rank ≤ FiniteMassSubmoduleSystem.rank (M := R) ((Z.resInProof_4 𝔟).fiber p ⊓ Z.red U) := by
  have : Infinite 𝔽 := CharZero.infinite 𝔽
  have hc : (𝔟.degreeOfLeN (SaturatedFamily.const U)).HasFiniteDegree := h.degreeOfLeN (SaturatedFamily.constEqZero U).1
  obtain ⟨-, hrk, -, -⟩ := Z.resIdentity_11 hc
  have h1 : Z.resInProof_4 (𝔟.degreeOfLeN (SaturatedFamily.const U)) ≤ Z.resInProof_4 𝔟 := Z.resBound_2 (SaturatedFamily.infLeLeftInfLeRightLe _ _)
  have h2 : Z.resInProof_4 (𝔟.degreeOfLeN (SaturatedFamily.const U)) ≤ SaturatedFamily.const (Z.red U) := by
    rw [← Z.resEqConst]; exact Z.resBound_2 (SaturatedFamily.infLeRightInfEqLeftLe _ _)
  rw [← hrk, ← SaturatedFamily.tendstoNhdsUniqueEq _ hp]
  apply FiniteMassSubmoduleSystem.powLePowLeftSuccLeSuccLe
  exact le_inf (SaturatedFamily.iSupMonoSubmoduleSystemLe h1 p) ((SaturatedFamily.iSupMonoSubmoduleSystemLe h2 p).trans (SaturatedFamily.constEqS _ p).le)

theorem constMatrix {𝔟 : SaturatedFamily M} (h : 𝔟.HasFiniteDegree) {q : 𝔽 × 𝔽} (hq : q ≠ 0) {p : AlgebraicClosureZMod P × AlgebraicClosureZMod P}
    (hp : p ≠ 0) {y : M.F} {ε b₀ b₁ : ℝ} (hb₀ : ∀ b ≤ b₀, y.step b = ⊤) (hb₁ : ∀ b, b₁ ≤ b → y.step b = ⊥)
    (hcondImpl : ∀ U ∈ Set.range y.step, FiniteMassSubmoduleSystem.rank (M := M) (𝔟.fiber q ⊓ U) ≤ (𝔟.degreeOfLeN (SaturatedFamily.const U)).rank + ε) :
    conePairing (L2Filtration.ofLatticeElement (𝔟.fiber q)) y ≤
      conePairing (L2Filtration.ofLatticeElement ((Z.resInProof_4 𝔟).fiber p)) (Z.resInProof y) + (MeasureTheory.volume (Set.Ioo b₀ b₁)).toReal * ε := by
  obtain ⟨-, hrk, -, -⟩ := Z.resIdentity_11 h
  have hvalImpl : val (𝔟.fiber q) = val ((Z.resInProof_4 𝔟).fiber p) := by
    rw [FiniteMassSubmoduleSystem.subCardEq, FiniteMassSubmoduleSystem.subCardEq, SaturatedFamily.tendstoNhdsUniqueEq _ hq, SaturatedFamily.tendstoNhdsUniqueEq _ hp, hrk]
  have hf := L2Filtration.InfEqLeftStepTheory.integrableGtStep (𝔟.fiber q) y
  have hg := L2Filtration.InfEqLeftStepTheory.integrableGtStep ((Z.resInProof_4 𝔟).fiber p) (Z.resInProof y)
  have hi : MeasureTheory.Integrable ((Set.Ioo b₀ b₁).indicator fun _ => ε) :=
    (MeasureTheory.integrable_indicator_iff measurableSet_Ioo).2 (MeasureTheory.integrableOn_const (by simp))
  have hptImpl : ∀ b, (val (𝔟.fiber q ⊓ y.step b) - if b ≤ 0 then val (𝔟.fiber q) else 0) ≤
      (val ((Z.resInProof_4 𝔟).fiber p ⊓ (Z.resInProof y).step b) - if b ≤ 0 then val ((Z.resInProof_4 𝔟).fiber p) else 0) +
        (Set.Ioo b₀ b₁).indicator (fun _ => ε) b := by
    intro b
    rw [Z.resEqRed, hvalImpl]
    by_cases hlo : b ≤ b₀
    · have hnot : b ∉ Set.Ioo b₀ b₁ := fun hb => (not_lt.2 hlo) hb.1
      rw [hb₀ b hlo, Z.redEqTop, inf_top_eq, inf_top_eq, hvalImpl, Set.indicator_of_notMem hnot]
      simp
    · by_cases hhi : b₁ ≤ b
      · have hnot : b ∉ Set.Ioo b₀ b₁ := fun hb => (not_lt.2 hhi) hb.2
        rw [hb₁ b hhi, Z.redEqBot, inf_bot_eq, inf_bot_eq, Set.indicator_of_notMem hnot]
        simp [FiniteMassSubmoduleSystem.subCardEq, FiniteMassSubmoduleSystem.rank_bot]
      · push Not at hlo hhi
        rw [Set.indicator_of_mem (show b ∈ Set.Ioo b₀ b₁ from ⟨hlo, hhi⟩)]
        have h1 := hcondImpl (y.step b) ⟨b, rfl⟩
        have h2 := Z.constBound_3 h (y.step b) hp
        simp only [FiniteMassSubmoduleSystem.subCardEq]
        linarith
  rw [L2Filtration.InfEqLeftStepTheory.stepIdentity_3, L2Filtration.InfEqLeftStepTheory.stepIdentity_3]
  calc ∫ b, (val (𝔟.fiber q ⊓ y.step b) - if b ≤ 0 then val (𝔟.fiber q) else 0)
      ≤ ∫ b, ((val ((Z.resInProof_4 𝔟).fiber p ⊓ (Z.resInProof y).step b) -
          if b ≤ 0 then val ((Z.resInProof_4 𝔟).fiber p) else 0) + (Set.Ioo b₀ b₁).indicator (fun _ => ε) b) :=
        MeasureTheory.integral_mono hf (hg.add hi) hptImpl
    _ = _ := by
        rw [MeasureTheory.integral_add hg hi, MeasureTheory.integral_indicator_const _ measurableSet_Ioo]
        simp [MeasureTheory.Measure.real, smul_eq_mul]

theorem matrixBound_108 {k : ℕ} (D : BinaryForms.Data M k) {p : AlgebraicClosureZMod P × AlgebraicClosureZMod P} (hp : p ≠ 0) {y : M.F}
    (hy : (Set.range y.step).Finite) : ∑ v, conePairing (D.z v) y ≤ conePairing (Z.resInProof_2 D.saturatedFiltration p) (Z.resInProof y) := by
  have : Infinite 𝔽 := CharZero.infinite 𝔽
  obtain ⟨b₀, b₁, hb₀, hb₁⟩ := stepEqBot_18 hy
  obtain ⟨a₀, ha₀⟩ := D.saturatedFiltration.low
  obtain ⟨a₁, ha₁⟩ := D.saturatedFiltration.high
  have htop : ∀ a ≤ a₀, D.saturatedFiltration.step a = SaturatedFamily.const ⊤ := fun a ha =>
    le_antisymm (SaturatedFamily.constBound _) (ha₀ ▸ D.saturatedFiltration.anti ha)
  have hbot : ∀ a, a₁ ≤ a → D.saturatedFiltration.step a = SaturatedFamily.const ⊥ := fun a ha =>
    le_antisymm (ha₁ ▸ D.saturatedFiltration.anti ha) (SaturatedFamily.constBound_2 _)
  set subfieldInProof := (MeasureTheory.volume (Set.Ioo b₀ b₁)).toReal
  set adjugateMatrix := (MeasureTheory.volume (Set.Ioo a₀ a₁)).toReal
  have infinitePlaceInProof_44 : 0 ≤ adjugateMatrix := ENNReal.toReal_nonneg
  have aevalPderiv_5 : 0 ≤ subfieldInProof := ENNReal.toReal_nonneg
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  set ε := δ / (adjugateMatrix * subfieldInProof + 1)
  have hε : 0 < ε := div_pos hδ (by positivity)
  have logHeightLeFinrank : ∀ᶠ s : OnePoint 𝔽 in Filter.cofinite, ∀ 𝔟 ∈ Set.range D.saturatedFiltration.step, ∀ U ∈ Set.range y.step,
      FiniteMassSubmoduleSystem.rank (M := M) (𝔟.fiber (BinaryForms.homogeneousCoords s) ⊓ U) ≤ (𝔟.degreeOfLeN (SaturatedFamily.const U)).rank + ε := by
    rw [Filter.eventually_all_finite D.saturatedFiltration.fin]
    rintro 𝔟 ⟨a, rfl⟩
    rw [Filter.eventually_all_finite hy]
    intro U _
    have ht := SaturatedFamily.tendstoGt_2 (D.saturatedFiltration.deg a) (SaturatedFamily.constEqZero U).1
    simp only [SaturatedFamily.constEqS] at ht
    exact ht.eventually (ge_mem_nhds (lt_add_of_pos_right _ hε))
  have : Infinite (OnePoint 𝔽) := Infinite.of_injective _ OnePoint.coe_injective
  obtain ⟨s, hs⟩ := logHeightLeFinrank.exists
  have hps := supportMonomialNeZero_4 s
  have spanUniv_33 : (Z.resInProof y).firstMoment = y.firstMoment := (Z.resIdentity_2 y).1
  have hf := L2Filtration.InfEqLeftStepTheory.integrableGtStep_2 (D.saturatedFiltration.fiber (BinaryForms.homogeneousCoords s)) y
  have hg := L2Filtration.InfEqLeftStepTheory.integrableGtStep_2 (Z.resInProof_2 D.saturatedFiltration p) (Z.resInProof y)
  have hi : MeasureTheory.Integrable ((Set.Ioo a₀ a₁).indicator fun _ => subfieldInProof * ε) :=
    (MeasureTheory.integrable_indicator_iff measurableSet_Ioo).2 (MeasureTheory.integrableOn_const (by simp))
  have hptImpl : ∀ a, (conePairing (L2Filtration.ofLatticeElement ((D.saturatedFiltration.fiber (BinaryForms.homogeneousCoords s)).step a)) y - if a ≤ 0 then y.firstMoment else 0) ≤
      (conePairing (L2Filtration.ofLatticeElement ((Z.resInProof_2 D.saturatedFiltration p).step a)) (Z.resInProof y) - if a ≤ 0 then (Z.resInProof y).firstMoment else 0) +
        (Set.Ioo a₀ a₁).indicator (fun _ => subfieldInProof * ε) a := by
    intro a
    have hr : (Z.resInProof_2 D.saturatedFiltration p).step a = (Z.resInProof_4 (D.saturatedFiltration.step a)).fiber p := stepIdentity_98 _ p a
    rw [stepIdentity_98, hr, spanUniv_33]
    by_cases hlo : a ≤ a₀
    · have hnot : a ∉ Set.Ioo a₀ a₁ := fun ha => (not_lt.2 hlo) ha.1
      rw [htop a hlo, SaturatedFamily.constEqS, Z.resEqConst, Z.redEqTop, SaturatedFamily.constEqS, Set.indicator_of_notMem hnot,
        L2Filtration.InfEqLeftStepTheory.topIdentity_3, L2Filtration.InfEqLeftStepTheory.topIdentity_3, spanUniv_33]
      simp
    · by_cases hhi : a₁ ≤ a
      · have hnot : a ∉ Set.Ioo a₀ a₁ := fun ha => (not_lt.2 hhi) ha.2
        rw [hbot a hhi, SaturatedFamily.constEqS, Z.resEqConst, Z.redEqBot, SaturatedFamily.constEqS, Set.indicator_of_notMem hnot,
          L2Filtration.botEqZero, L2Filtration.botEqZero, matrixEqZero_2, matrixEqZero_2]
        simp
      · push Not at hlo hhi
        rw [Set.indicator_of_mem (show a ∈ Set.Ioo a₀ a₁ from ⟨hlo, hhi⟩)]
        have := Z.constMatrix (D.saturatedFiltration.deg a) hps hp hb₀ hb₁ (hs _ ⟨a, rfl⟩)
        linarith
  have hmainImpl : conePairing (D.saturatedFiltration.fiber (BinaryForms.homogeneousCoords s)) y ≤ conePairing (Z.resInProof_2 D.saturatedFiltration p) (Z.resInProof y) + adjugateMatrix * (subfieldInProof * ε) := by
    rw [L2Filtration.InfEqLeftStepTheory.integrableEqStep, L2Filtration.InfEqLeftStepTheory.integrableEqStep (Z.resInProof_2 D.saturatedFiltration p)]
    calc _ ≤ ∫ a, ((conePairing (L2Filtration.ofLatticeElement ((Z.resInProof_2 D.saturatedFiltration p).step a)) (Z.resInProof y) -
            if a ≤ 0 then (Z.resInProof y).firstMoment else 0) + (Set.Ioo a₀ a₁).indicator (fun _ => subfieldInProof * ε) a) :=
          MeasureTheory.integral_mono hf (hg.add hi) hptImpl
      _ = _ := by
          rw [MeasureTheory.integral_add hg hi, MeasureTheory.integral_indicator_const _ measurableSet_Ioo]
          simp [MeasureTheory.Measure.real, smul_eq_mul, adjugateMatrix]
  have finsuppSingle_53 : adjugateMatrix * (subfieldInProof * ε) ≤ δ := by
    have : adjugateMatrix * (subfieldInProof * ε) = δ * (adjugateMatrix * subfieldInProof / (adjugateMatrix * subfieldInProof + 1)) := by
      simp only [ε]; field_simp
    rw [this]
    have : adjugateMatrix * subfieldInProof / (adjugateMatrix * subfieldInProof + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
    nlinarith
  calc ∑ v, conePairing (D.z v) y ≤ conePairing (D.saturatedFiltration.fiber (BinaryForms.homogeneousCoords s)) y := BinaryForms.aIdentity D (BinaryForms.homogeneousCoords s) hps y
    _ ≤ _ := hmainImpl
    _ ≤ _ := by linarith

theorem matrixBound_26 {k : ℕ} (D : BinaryForms.Data M k) {p : AlgebraicClosureZMod P × AlgebraicClosureZMod P} (hp : p ≠ 0) (y : M.F) :
    ∑ v, conePairing (D.z v) y ≤ conePairing (Z.resInProof_2 D.saturatedFiltration p) (Z.resInProof y) := by
  have hred : LipschitzWith 1 Z.resInProof :=
    LipschitzWith.of_dist_le_mul fun y z => by simpa using Z.distBound_9 y z
  have hL : Continuous fun y : M.F => ∑ v, conePairing (D.z v) y :=
    continuous_finsetSum _ fun v _ => (lipschitzWithGtMatrix_2 (D.z v)).continuous
  have hR : Continuous fun y : M.F => conePairing (Z.resInProof_2 D.saturatedFiltration p) (Z.resInProof y) :=
    (lipschitzWithGtMatrix_2 _).continuous.comp hred.continuous
  have hC := isClosed_le hL hR
  have hsub : {y : M.F | (Set.range y.step).Finite} ⊆
      {y : M.F | ∑ v, conePairing (D.z v) y ≤ conePairing (Z.resInProof_2 D.saturatedFiltration p) (Z.resInProof y)} :=
    fun y hy => Z.matrixBound_108 D hp hy
  have hallImpl := (L2Filtration.denseRangeInProof.mono hsub).closure_eq
  rw [hC.closure_eq] at hallImpl
  have hy : y ∈ {y : M.F | ∑ v, conePairing (D.z v) y ≤ conePairing (Z.resInProof_2 D.saturatedFiltration p) (Z.resInProof y)} := by
    rw [hallImpl]; exact Set.mem_univ y
  exact hy

end DepSubalgebraEndDegreeDepData

end ZeroFreeHalfPlane.Field
