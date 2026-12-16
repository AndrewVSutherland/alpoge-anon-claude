module

public import P.RationalPointApproximation.FamilyResidueBounds.RedRes
public import P.RationalPointApproximation.FamilyResidueBounds.StepEqBot

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework RadialMetricAction BinaryForms

variable {A : ArithmeticGaussianGeometry} (P : Nat.Primes)

theorem constBound_3 {𝔟 : SaturatedFamily A.M} (h : 𝔟.HasFiniteDegree) (U : A.M.Sub Unit) {p : AlgebraicClosureZMod P × AlgebraicClosureZMod P} (hp : p ≠ 0) :
    (𝔟.degreeOfLeN (SaturatedFamily.const U)).rank ≤ FiniteMassSubmoduleSystem.rank (M := (A.res P).M) ((resInProof_4 P 𝔟).fiber p ⊓ A.red P U) := by
  obtain ⟨hfin, -, -, hle⟩ := resIdentity_11 P h
  have hc : (𝔟.degreeOfLeN (SaturatedFamily.const U)).HasFiniteDegree := h.degreeOfLeN (SaturatedFamily.constEqZero U).1
  have hd : ((resInProof_4 P 𝔟).degreeOfLeN (SaturatedFamily.const (A.red P U))).HasFiniteDegree := hfin.degreeOfLeN (SaturatedFamily.constEqZero _).1
  have hlg : ∀ e : ℕ, FiniteMassSubmoduleSystem.rank ((𝔟.degreeOfLeN (SaturatedFamily.const U)).b e) ≤
      FiniteMassSubmoduleSystem.rank (((resInProof_4 P 𝔟).degreeOfLeN (SaturatedFamily.const (A.red P U))).b e) := by
    intro e
    rw [← A.rank_red P ((𝔟.degreeOfLeN (SaturatedFamily.const U)).b e), ← FiniteMassSubmoduleSystem.subCardEq, ← FiniteMassSubmoduleSystem.subCardEq]
    apply RealValuedLattice.strictMonotoneLe
    show A.red P (𝔟.b e ⊓ BinaryForms.piSubspace fun _ : Fin e => U) ≤
      (resInProof_4 P 𝔟).b e ⊓ BinaryForms.piSubspace fun _ : Fin e => A.red P U
    refine le_inf (((A.red P).monotone inf_le_left).trans (hle e)) ?_
    exact ((A.red P).monotone inf_le_right).trans (ArithmeticGaussianGeometry.redEqSupportMonomial P (fun _ : Fin e => U)).le
  have key : (𝔟.degreeOfLeN (SaturatedFamily.const U)).rank ≤ ((resInProof_4 P 𝔟).degreeOfLeN (SaturatedFamily.const (A.red P U))).rank := by
    by_contra hlt
    push_neg at hlt
    have hconv := hc.tendstoGtAtTop_5.sub hd.tendstoGtAtTop_5
    have hlinImpl : Filter.Tendsto (fun e : ℕ => (e : ℝ) * ((𝔟.degreeOfLeN (SaturatedFamily.const U)).rank -
        ((resInProof_4 P 𝔟).degreeOfLeN (SaturatedFamily.const (A.red P U))).rank)) Filter.atTop Filter.atTop :=
      tendsto_natCast_atTop_atTop.atTop_mul_const (sub_pos.2 hlt)
    have hbig : Filter.Tendsto (fun e : ℕ => ((e : ℝ) * (𝔟.degreeOfLeN (SaturatedFamily.const U)).rank -
        FiniteMassSubmoduleSystem.rank ((𝔟.degreeOfLeN (SaturatedFamily.const U)).b e)) - ((e : ℝ) * ((resInProof_4 P 𝔟).degreeOfLeN (SaturatedFamily.const (A.red P U))).rank -
        FiniteMassSubmoduleSystem.rank (((resInProof_4 P 𝔟).degreeOfLeN (SaturatedFamily.const (A.red P U))).b e))) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_mono (fun e => by nlinarith [hlg e]) hlinImpl
    exact not_tendsto_nhds_of_tendsto_atTop hbig _ hconv
  calc (𝔟.degreeOfLeN (SaturatedFamily.const U)).rank ≤ ((resInProof_4 P 𝔟).degreeOfLeN (SaturatedFamily.const (A.red P U))).rank := key
    _ ≤ FiniteMassSubmoduleSystem.rank (M := (A.res P).M) ((resInProof_4 P 𝔟).fiber p ⊓ (SaturatedFamily.const (A.red P U)).fiber p) :=
        SaturatedFamily.leInfInfLeLeftLe_2 _ _ hp
    _ = _ := by rw [SaturatedFamily.constEqS]

theorem constMatrix {𝔟 : SaturatedFamily A.M} (h : 𝔟.HasFiniteDegree) {q : ℚ × ℚ} (hq : q ≠ 0) {p : AlgebraicClosureZMod P × AlgebraicClosureZMod P}
    (hp : p ≠ 0) {y : A.M.F} {ε b₀ b₁ : ℝ} (hb₀ : ∀ b ≤ b₀, y.step b = ⊤) (hb₁ : ∀ b, b₁ ≤ b → y.step b = ⊥)
    (hcondImpl : ∀ U ∈ Set.range y.step, FiniteMassSubmoduleSystem.rank (M := A.M) (𝔟.fiber q ⊓ U) ≤ (𝔟.degreeOfLeN (SaturatedFamily.const U)).rank + ε) :
    conePairing (L2Filtration.ofLatticeElement (𝔟.fiber q)) y ≤
      conePairing (L2Filtration.ofLatticeElement ((resInProof_4 P 𝔟).fiber p)) (A.reduceFiltration P y) + (MeasureTheory.volume (Set.Ioo b₀ b₁)).toReal * ε := by
  obtain ⟨-, hrk, -, -⟩ := resIdentity_11 P h
  have hvalImpl : val (𝔟.fiber q) = val ((resInProof_4 P 𝔟).fiber p) := by
    rw [FiniteMassSubmoduleSystem.subCardEq, FiniteMassSubmoduleSystem.subCardEq, SaturatedFamily.tendstoNhdsUniqueEq _ hq, SaturatedFamily.tendstoNhdsUniqueEq _ hp, hrk]
  have hf := L2Filtration.InfEqLeftStepTheory.integrableGtStep (𝔟.fiber q) y
  have hg := L2Filtration.InfEqLeftStepTheory.integrableGtStep ((resInProof_4 P 𝔟).fiber p) (A.reduceFiltration P y)
  have hi : MeasureTheory.Integrable ((Set.Ioo b₀ b₁).indicator fun _ => ε) :=
    (MeasureTheory.integrable_indicator_iff measurableSet_Ioo).2 (MeasureTheory.integrableOn_const (by simp))
  have hptImpl : ∀ b, (val (𝔟.fiber q ⊓ y.step b) - if b ≤ 0 then val (𝔟.fiber q) else 0) ≤
      (val ((resInProof_4 P 𝔟).fiber p ⊓ (A.reduceFiltration P y).step b) - if b ≤ 0 then val ((resInProof_4 P 𝔟).fiber p) else 0) +
        (Set.Ioo b₀ b₁).indicator (fun _ => ε) b := by
    intro b
    have hstepImpl : (A.reduceFiltration P y).step b = A.red P (y.step b) := by simp [ArithmeticGaussianGeometry.reduceFiltration]
    rw [hstepImpl, hvalImpl]
    by_cases hlo : b ≤ b₀
    · have hnot : b ∉ Set.Ioo b₀ b₁ := fun hb => (not_lt.2 hlo) hb.1
      rw [hb₀ b hlo, A.redEqTop_2 P, inf_top_eq, inf_top_eq, hvalImpl, Set.indicator_of_notMem hnot]
      simp
    · by_cases hhi : b₁ ≤ b
      · have hnot : b ∉ Set.Ioo b₀ b₁ := fun hb => (not_lt.2 hhi) hb.2
        rw [hb₁ b hhi, ArithmeticGaussianGeometry.redEqBot P, inf_bot_eq, inf_bot_eq, Set.indicator_of_notMem hnot]
        simp [FiniteMassSubmoduleSystem.subCardEq, FiniteMassSubmoduleSystem.rank_bot]
      · push_neg at hlo hhi
        rw [Set.indicator_of_mem (show b ∈ Set.Ioo b₀ b₁ from ⟨hlo, hhi⟩)]
        have h1 := hcondImpl (y.step b) ⟨b, rfl⟩
        have h2 := constBound_3 P h (y.step b) hp
        simp only [FiniteMassSubmoduleSystem.subCardEq]
        linarith
  rw [L2Filtration.InfEqLeftStepTheory.stepIdentity_3, L2Filtration.InfEqLeftStepTheory.stepIdentity_3]
  calc ∫ b, (val (𝔟.fiber q ⊓ y.step b) - if b ≤ 0 then val (𝔟.fiber q) else 0)
      ≤ ∫ b, ((val ((resInProof_4 P 𝔟).fiber p ⊓ (A.reduceFiltration P y).step b) -
          if b ≤ 0 then val ((resInProof_4 P 𝔟).fiber p) else 0) + (Set.Ioo b₀ b₁).indicator (fun _ => ε) b) :=
        MeasureTheory.integral_mono hf (hg.add hi) hptImpl
    _ = _ := by
        rw [MeasureTheory.integral_add hg hi, MeasureTheory.integral_indicator_const _ measurableSet_Ioo]
        simp [MeasureTheory.Measure.real, smul_eq_mul]

theorem matrixBound_108 {k : ℕ} (D : BinaryForms.Data A.M k) {p : AlgebraicClosureZMod P × AlgebraicClosureZMod P} (hp : p ≠ 0) {y : A.M.F}
    (hy : (Set.range y.step).Finite) : ∑ v, conePairing (D.z v) y ≤ conePairing (resInProof_2 P D.saturatedFiltration p) (A.reduceFiltration P y) := by
  obtain ⟨b₀, b₁, hb₀, hb₁⟩ := stepEqBot_5 hy
  obtain ⟨a₀, ha₀⟩ := D.saturatedFiltration.low
  obtain ⟨a₁, ha₁⟩ := D.saturatedFiltration.high
  have htop : ∀ a ≤ a₀, D.saturatedFiltration.step a = SaturatedFamily.const ⊤ := fun a ha =>
    le_antisymm (constBound _) (ha₀ ▸ D.saturatedFiltration.anti ha)
  have hbot : ∀ a, a₁ ≤ a → D.saturatedFiltration.step a = SaturatedFamily.const ⊥ := fun a ha =>
    le_antisymm (ha₁ ▸ D.saturatedFiltration.anti ha) (constBound_2 _)
  set subfieldInProof := (MeasureTheory.volume (Set.Ioo b₀ b₁)).toReal
  set adjugateMatrix := (MeasureTheory.volume (Set.Ioo a₀ a₁)).toReal
  have infinitePlaceInProof_44 : 0 ≤ adjugateMatrix := ENNReal.toReal_nonneg
  have aevalPderiv_5 : 0 ≤ subfieldInProof := ENNReal.toReal_nonneg
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  set ε := δ / (adjugateMatrix * subfieldInProof + 1)
  have hε : 0 < ε := div_pos hδ (by positivity)
  have logHeightLeFinrank : ∀ᶠ s : OnePoint ℚ in Filter.cofinite, ∀ 𝔟 ∈ Set.range D.saturatedFiltration.step, ∀ U ∈ Set.range y.step,
      FiniteMassSubmoduleSystem.rank (M := A.M) (𝔟.fiber (BinaryForms.homogeneousCoords s) ⊓ U) ≤ (𝔟.degreeOfLeN (SaturatedFamily.const U)).rank + ε := by
    rw [Filter.eventually_all_finite D.saturatedFiltration.fin]
    rintro 𝔟 ⟨a, rfl⟩
    rw [Filter.eventually_all_finite hy]
    intro U _
    have ht := SaturatedFamily.tendstoGt_2 (D.saturatedFiltration.deg a) (SaturatedFamily.constEqZero U).1
    simp only [SaturatedFamily.constEqS] at ht
    exact ht.eventually (ge_mem_nhds (lt_add_of_pos_right _ hε))
  haveI : Infinite (OnePoint ℚ) := Infinite.of_injective _ OnePoint.coe_injective
  obtain ⟨s, hs⟩ := logHeightLeFinrank.exists
  have hps := valueNeZero_4 s
  have spanUniv_33 : (A.reduceFiltration P y).firstMoment = y.firstMoment := (ArithmeticProofFramework.ResidueGeometry.resIdentity_2 P y).1
  have hf := L2Filtration.InfEqLeftStepTheory.integrableGtStep_2 (D.saturatedFiltration.fiber (BinaryForms.homogeneousCoords s)) y
  have hg := L2Filtration.InfEqLeftStepTheory.integrableGtStep_2 (resInProof_2 P D.saturatedFiltration p) (A.reduceFiltration P y)
  have hi : MeasureTheory.Integrable ((Set.Ioo a₀ a₁).indicator fun _ => subfieldInProof * ε) :=
    (MeasureTheory.integrable_indicator_iff measurableSet_Ioo).2 (MeasureTheory.integrableOn_const (by simp))
  have hptImpl : ∀ a, (conePairing (L2Filtration.ofLatticeElement ((D.saturatedFiltration.fiber (BinaryForms.homogeneousCoords s)).step a)) y - if a ≤ 0 then y.firstMoment else 0) ≤
      (conePairing (L2Filtration.ofLatticeElement ((resInProof_2 P D.saturatedFiltration p).step a)) (A.reduceFiltration P y) - if a ≤ 0 then (A.reduceFiltration P y).firstMoment else 0) +
        (Set.Ioo a₀ a₁).indicator (fun _ => subfieldInProof * ε) a := by
    intro a
    have hc : (D.saturatedFiltration.fiber (BinaryForms.homogeneousCoords s)).step a = (D.saturatedFiltration.step a).fiber (BinaryForms.homogeneousCoords s) := by simp [BinaryForms.SaturatedFiltration.fiber]
    rw [hc, resIdentity_22 P D.saturatedFiltration hp a, spanUniv_33]
    by_cases hlo : a ≤ a₀
    · have hnot : a ∉ Set.Ioo a₀ a₁ := fun ha => (not_lt.2 hlo) ha.1
      rw [htop a hlo, SaturatedFamily.constEqS, resEqTop_3 P hp, Set.indicator_of_notMem hnot,
        L2Filtration.InfEqLeftStepTheory.topIdentity_3, L2Filtration.InfEqLeftStepTheory.topIdentity_3, spanUniv_33]
      simp
    · by_cases hhi : a₁ ≤ a
      · have hnot : a ∉ Set.Ioo a₀ a₁ := fun ha => (not_lt.2 hhi) ha.2
        rw [hbot a hhi, SaturatedFamily.constEqS, resEqBot P p, Set.indicator_of_notMem hnot, L2Filtration.botEqZero,
          L2Filtration.botEqZero, matrixEqZero_2, matrixEqZero_2]
        simp
      · push_neg at hlo hhi
        rw [Set.indicator_of_mem (show a ∈ Set.Ioo a₀ a₁ from ⟨hlo, hhi⟩)]
        have := constMatrix P (D.saturatedFiltration.deg a) hps hp hb₀ hb₁ (hs _ ⟨a, rfl⟩)
        linarith
  have hmainImpl : conePairing (D.saturatedFiltration.fiber (BinaryForms.homogeneousCoords s)) y ≤ conePairing (resInProof_2 P D.saturatedFiltration p) (A.reduceFiltration P y) + adjugateMatrix * (subfieldInProof * ε) := by
    rw [L2Filtration.InfEqLeftStepTheory.integrableEqStep, L2Filtration.InfEqLeftStepTheory.integrableEqStep (resInProof_2 P D.saturatedFiltration p)]
    calc _ ≤ ∫ a, ((conePairing (L2Filtration.ofLatticeElement ((resInProof_2 P D.saturatedFiltration p).step a)) (A.reduceFiltration P y) -
            if a ≤ 0 then (A.reduceFiltration P y).firstMoment else 0) + (Set.Ioo a₀ a₁).indicator (fun _ => subfieldInProof * ε) a) :=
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

theorem matrixBound_26 {k : ℕ} (D : BinaryForms.Data A.M k) {p : AlgebraicClosureZMod P × AlgebraicClosureZMod P} (hp : p ≠ 0) (y : A.M.F) :
    ∑ v, conePairing (D.z v) y ≤ conePairing (resInProof_2 P D.saturatedFiltration p) (A.reduceFiltration P y) := by
  have hred : LipschitzWith 1 (A.reduceFiltration P) :=
    LipschitzWith.of_dist_le_mul fun y z => by simpa using ArithmeticProofFramework.ResidueGeometry.distBound_3 P y z
  have hL : Continuous fun y : A.M.F => ∑ v, conePairing (D.z v) y :=
    continuous_finset_sum _ fun v _ => (lipschitzWithGtMatrix (D.z v)).continuous
  have hR : Continuous fun y : A.M.F => conePairing (resInProof_2 P D.saturatedFiltration p) (A.reduceFiltration P y) :=
    (lipschitzWithGtMatrix _).continuous.comp hred.continuous
  have hC := isClosed_le hL hR
  have hsub : {y : A.M.F | (Set.range y.step).Finite} ⊆
      {y : A.M.F | ∑ v, conePairing (D.z v) y ≤ conePairing (resInProof_2 P D.saturatedFiltration p) (A.reduceFiltration P y)} :=
    fun y hy => matrixBound_108 P D hp hy
  have hallImpl := (L2Filtration.denseRangeInProof.mono hsub).closure_eq
  rw [hC.closure_eq] at hallImpl
  have hy : y ∈ {y : A.M.F | ∑ v, conePairing (D.z v) y ≤ conePairing (resInProof_2 P D.saturatedFiltration p) (A.reduceFiltration P y)} := by
    rw [hallImpl]; exact Set.mem_univ y
  exact hy

end ZeroFreeHalfPlane
