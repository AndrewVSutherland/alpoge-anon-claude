module
public import P.Framework.PointHyperplaneModels.SL2Representations.AppGtGt
public import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.DistLeMass
public import P.Framework.SubmoduleSystems.FiniteMassSystems.SubmoduleSystemSub

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators Measure
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.DiracSFiniteTheory
open RadialMetricAction BinaryForms SubmoduleSystem FiniteMassSubmoduleSystem

section Ultra
universe u
variable {I : Type} {𝒰 : Ultrafilter I} {L : I → Type u} [∀ i, CompleteRankLattice (L i)] {N : Type u} [CompleteRankLattice N]
  (U : CompleteRankLattice.UltrafilterSubmoduleSystemProduct 𝒰 L N) {x y z : ∀ i, L2Filtration (L i)} (hx : L2Filtration.FilterDistCondition 𝒰 x)
include hx

theorem limIdentityConstIdentity (hy : L2Filtration.FilterDistCondition 𝒰 y) (h : ∀ i, L2Filtration.IsOpposite (x i) (y i)) : L2Filtration.IsOpposite (U.mvPolynomialIffHyperfilter x) (U.mvPolynomialIffHyperfilter y) :=
  (U.limIdentity hx hy).2.symm.trans ((U.limsupCongrMonoEq (.of_forall h)).trans (U.constIdentity_4 0).2)

theorem limTendstoNhdsUnique (hy : L2Filtration.FilterDistCondition 𝒰 y) (hz : L2Filtration.FilterDistCondition 𝒰 z) (o : ∀ i, L2Filtration.IsOpposite (x i) (y i))
    (h : ∀ i, L2Filtration.PairingsCancelOnSteps (x i) (y i) (z i)) : L2Filtration.PairingsCancelOnSteps (U.mvPolynomialIffHyperfilter x) (U.mvPolynomialIffHyperfilter y) (U.mvPolynomialIffHyperfilter z) :=
  ((limIdentityConstIdentity U hx hy o).sEqStep _).2 <| tendsto_nhds_unique ((U.tendstoGtLim hz hx).add (U.tendstoGtLim hz hy))
    (tendsto_const_nhds.congr fun i => (((o i).sEqStep _).1 (h i)).symm)

theorem mBound_14 {g : ℝ} (hg : 0 < g) {m : ℝ≥0∞} (hm : m ≠ ∞)
    (h : ∀ᶠ i in (𝒰 : Filter I), UnivFilterCondition (x i).rankMeasure g m)
    (a : ℝ) : (U.mvPolynomialIffHyperfilter x).rankMeasure {a} ≤ m := by
  set c := a + g / 2 with hc
  have top : (U.mvPolynomialIffHyperfilter x).step a ≤ U.cls fun i => (x i).step (a - g / 2) :=
    (U.stepEqIio hx a).le.trans (iInf₂_le _ (by simp only [Set.mem_Iio]; linarith))
  have bot : (U.cls fun i => (x i).step c) ≤ (U.mvPolynomialIffHyperfilter x).step c := (U.stepEqIio hx c).ge.trans'
    (le_iInf₂ fun b hb => OrderHomClass.mono U.cls fun i => (x i).anti (Set.mem_Iio.1 hb).le)
  have le : (U.mvPolynomialIffHyperfilter x).rankMeasure.real (Set.Ico a c) ≤ m.toReal := by
    rw [realEqStep_3 _ (by linarith [hc])]
    refine (sub_le_sub (RealValuedLattice.strictMonotoneLe top) (RealValuedLattice.strictMonotoneLe bot)).trans (le_of_tendsto
      ((U.tendstoGtAtTop_8 _).sub (U.tendstoGtAtTop_8 fun i => (x i).step c)) (h.mono fun i hi => ?_))
    rw [← realEqStep_3 _ (by linarith [hc]), show c = a - g / 2 + g by rw [hc]; ring]
    exact ENNReal.toReal_mono hm (hi _)
  calc (U.mvPolynomialIffHyperfilter x).rankMeasure {a} ≤ (U.mvPolynomialIffHyperfilter x).rankMeasure (Set.Ico a c) := measure_mono (by simp [c, hg])
    _ ≤ m := by rw [← ofReal_measureReal, ← ENNReal.ofReal_toReal hm]; exact ENNReal.ofReal_le_ofReal le
end Ultra

variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {p : ℕ} [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K]
  [IsAlgClosed K] {L : OnePoint K → OneCoordFiltration M} {I : Type} {𝒰 : Ultrafilter I} {r : I → ℝ} {ν : I → Measure ℝ}
  (S : ∀ i, MetricSpaceCountablePolynomialDep p L (r i) (ν i)) {ρ : ℝ≥0} (hr : ∀ i, r i ≤ ρ)
include hr

theorem eventuallyGeMemNhdsGt (s : OnePoint K) : L2Filtration.FilterDistCondition 𝒰 fun i => (S i).T s := by
  refine L2Filtration.FilterDistCondition.rootFilter fun ε hε => ?_
  obtain ⟨A, hA⟩ := L2Filtration.FilterDistCondition.boxLimIdentity (𝒰 := 𝒰) (x := fun _ => L s) (.of_forall fun _ => rfl) ε hε
  choose y hy hd using fun i => (S i).tail s A
  refine ⟨y, .lowInt (A + ρ) (.of_forall fun i => L2Filtration.LowStepFtopData.lamIdentity_2 ((hy i).mono ?_)),
    hA.mono fun i e => (hd i).trans e⟩
  push_cast; linarith [hr i]

include S in
theorem valuedLeMultiplicative (cardBound : ∀ n : ℕ, ∃ g > 0, ∀ᶠ i in (𝒰 : Filter I), UnivFilterCondition (ν i) g (2⁻¹ ^ n))
    [∀ i, SFinite (ν i)] (hM : M.mass = 1) : ∃ (M' : FiniteMassSubmoduleSystem.{0} K) (φ : M.toSubmoduleSystem.Hom M'.toSubmoduleSystem)
      (hφ : ∀ A : M.Sub Unit, rank (M := M') (φ.app Unit A) = rank A) (L' : OnePoint K → OneCoordFiltration M'),
      OnePointTopPlaceData p L' ∧ OnePointCondition_2 p L' ∧ (∀ s, dist (L' s) (mapFiltration φ hφ (L s)) ≤ ρ) ∧
      ∀ y, OnePointInftyCondition L y → OnePointInftyCondition L' (mapFiltration φ hφ y) := by
  obtain ⟨N, ⟨U⟩⟩ := FiniteMassSubmoduleSystem.subGt 𝒰 (fun i => (S i).N) 1 fun i => (S i).mass.le
  have hφ : ∀ A : M.Sub Unit, rank (M := N) ((U.submoduleSystemSub_16 fun i => (S i).φ).app Unit A) = rank A := fun A => by
    rw [U.appEqIdealInclusion_2, U.idealInclusionIdentity_3, tendstoGtIdentity (g := fun _ => rank A) (.of_forall fun i => (S i).hAppIdentity_2 A), tendstoGtEqC]
  have hmapImpl (y : OneCoordFiltration M) : mapFiltration _ hφ y = U.mvPolynomialIffHyperfilter fun i => mapFiltration (S i).φ (S i).hAppIdentity_2 y :=
    (U.subInProof_35 Unit).limFilterGt _ _ _ _ _ _ (fun _ => rfl) y
  have lamGt (y : OneCoordFiltration M) : L2Filtration.FilterDistCondition 𝒰 fun i => mapFiltration (S i).φ (S i).hAppIdentity_2 y :=
    .boxLimIdentity (.of_forall fun i => coneIdentity_3 _ _ y)
  have topInProof s s' (ne : s ≠ s') :=
    limIdentityConstIdentity (U.subInProof_35 Unit) (eventuallyGeMemNhdsGt S hr _) (eventuallyGeMemNhdsGt S hr _) fun i => (S i).setoidGt.topInProof s s' ne
  have : ∀ s, IsProbabilityMeasure (L s).rankMeasure := fun s =>
    isProbabilityMeasure_iff_real.2 ((L2Filtration.rankMeasure_univ _).trans hM)
  refine ⟨N, _, hφ, fun s => U.mvPolynomialIffHyperfilter fun i => (S i).T s, ⟨topInProof, fun s => ?_⟩,
    fun s a => ?_, fun s => ?_, fun y => ?_⟩
  · exact (ultraUltrafilterGt p _ _ U (fun i => (S i).mass.le) (fun v i => (S i).T v) fun v _ => eventuallyGeMemNhdsGt S hr v).trans
      (congrArg U.mvPolynomialIffHyperfilter (funext fun i => (S i).setoidGt.placeInProof s))
  ·
    refine nonpos_iff_eq_zero.1 (ge_of_tendsto'
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (2⁻¹ : ℝ≥0∞) < 1)) fun n => ?_)
    obtain ⟨g, hg, h⟩ := cardBound n
    exact mBound_14 (U.subInProof_35 Unit) (eventuallyGeMemNhdsGt S hr _) hg (ENNReal.pow_ne_top (by norm_num))
      (h.mono fun i e => by rw [(S i).law]; exact e.icoIdentityLintegralMono _) a
  · rw [hmapImpl]
    exact le_of_tendsto ((U.subInProof_35 Unit).tendstoGtDist (eventuallyGeMemNhdsGt S hr s) (lamGt _))
      (.of_forall fun i => ((S i).dist_le s).trans (hr i))
  · rw [hmapImpl]
    exact impInProof_3 p fun s s' ne k => limTendstoNhdsUnique _ (eventuallyGeMemNhdsGt S hr _) (eventuallyGeMemNhdsGt S hr _) (lamGt y)
      (fun i => (S i).setoidGt.topInProof s s' ne) fun i => (S i).comapBound s s' y ne k
end ArithmeticProofFramework.ResidueGeometry.DiracSFiniteTheory
