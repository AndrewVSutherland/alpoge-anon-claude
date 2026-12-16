module
public import P.Framework.GaussianModels.StepRankIntegrals.StepsClosed
public import P.Framework.GaussianModels.StepRankIntegrals.RepresentedGaussianModel
import P.Framework.GaussianModelRealization.PartitionPaths.ElimInr

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction FiniteMassSubmoduleSystem

theorem PartitionPath.IsFiltrationOn.wEqZero_5 {x : PartitionPath MixedAlphabetIndex} {I I' : Finset MixedAlphabetIndex} (h : x.IsFiltrationOn I) (h' : x.IsFiltrationOn I')
    (hd : Disjoint I I') : x = .zero := by
  funext t
  rw [ElimCondition.aevalIffEqBot]
  split_ifs with ht
  ·
    refine le_bot_iff.1 fun ω ω' e => funext fun n => ?_
    by_cases hn : n ∈ I
    · exact ElimCondition.iffElimCondition.1 (((h'.neg t ht).le.trans inf_le_right) e) n
        (Finset.disjoint_left.1 hd hn)
    · exact ElimCondition.iffElimCondition.1 (((h.neg t ht).le.trans inf_le_right) e) n hn
  ·
    refine top_unique fun ω ω' _ => ?_
    let hSumLeSum : SampleSpace MixedAlphabetIndex := fun n => if n ∈ I then ω n else ω' n
    have e₁ : coordinatePartition I ω hSumLeSum := ElimCondition.valuationBoundIff.2 fun n hn => by simp [hSumLeSum, hn]
    have e₂ : coordinatePartition I' hSumLeSum ω' := ElimCondition.valuationBoundIff.2 fun n hn => by
      simp [hSumLeSum, Finset.disjoint_right.1 hd hn]
    exact (x t).iseqv.trans (h.pos t (not_le.1 ht) e₁) (h'.pos t (not_le.1 ht) e₂)

theorem PartitionPath.valuationBoundNeAevalIff {I : Finset MixedAlphabetIndex} (hI : I.Nonempty) : PartitionPath.F (coordinatePartition I) ≠ .zero := by
  intro h
  have e := congrFun h 1
  norm_num [PartitionPath.zero, PartitionPath.F] at e
  obtain ⟨n, hn⟩ := hI
  have two := CoordinateAlphabet.two_le n
  let ω : SampleSpace MixedAlphabetIndex := fun k => ⟨0, by have := CoordinateAlphabet.two_le k; omega⟩
  let ω' : SampleSpace MixedAlphabetIndex := Function.update ω n ⟨1, by omega⟩
  have : coordinatePartition I ω ω' := e.ge (by trivial)
  have := congrArg Fin.val (ElimCondition.valuationBoundIff.1 this n hn)
  simp [ω', ω] at this
  omega

namespace GaussianSeedModel
variable (m : GaussianSeedModel MixedAlphabetIndex)

abbrev uniformMordellCountSharpEqRoot (I : Finset MixedAlphabetIndex) (ι : Type) [Fintype ι] : Set (m.M.Sub ι) :=
  {S | SubmoduleSystem.GeneratedBy (stepSubspacesOn PartitionPath.IsNonnegativeFiltration m.F I) ι S}
abbrev top (I : Finset MixedAlphabetIndex) : m.M.F := m.F (.F (coordinatePartition I))

variable {I I' : Finset MixedAlphabetIndex} {x x' : PartitionPath MixedAlphabetIndex}
theorem stepCondition_19 (hx : x.IsNonnegativeFiltration) (h : x.IsFiltrationOn I) : StepCondition_5 (m.uniformMordellCountSharpEqRoot I) (m.F x) :=
  fun a => SubmoduleSystem.GeneratedBy.gen ⟨x, a, hx, h, rfl⟩
theorem stepConditionTop (I : Finset MixedAlphabetIndex) : StepCondition_5 (m.uniformMordellCountSharpEqRoot I) (m.top I) :=
  m.stepCondition_19 (PartitionPath.iteEqLeftEvalIff le_rfl) (PartitionPath.zeroLeOneMove le_rfl)
theorem topEqZero_3 (I : Finset MixedAlphabetIndex) : (m.top I).firstMoment = 0 :=
  ((HasGaussianChainLaw.algebraMapMapRingHom m.mass leTopImpMap m.normal).2.1 _ (PartitionPath.iteEqLeftEvalIff le_rfl)).1
theorem topEqZero_5 (hI : I.Nonempty) (a : ℝ) : (m.top I).rankMeasure {a} = 0 :=
  m.rep.valueEqZero_257 leTopImpMap m.uniformMordellCountSharpIffRoot (PartitionPath.iteEqLeftEvalIff le_rfl) (PartitionPath.valuationBoundNeAevalIff hI) a
theorem aevalIffEqTop (I : Finset MixedAlphabetIndex) (ϱ : ℝ≥0) : m.F (PartitionPath.zero.lift ϱ I) = ϱ • m.top I := by
  rw [m.liftEqValuationBound leTopImpMap.zero PartitionPath.aevalIff_6 ϱ,
    (HasGaussianChainLaw.algebraMapMapRingHom m.mass leTopImpMap m.normal).1, RadialMetricAction.boxEqTop]
theorem topEqLift (h : x.IsFiltrationOn I) {ϱ : ℝ} (hLamBound_3 : 0 ≤ ϱ) (hc : (x.lift ϱ I).IsNonnegativeFiltration) (τ : ℝ≥0) :
    τ • m.top I ⊞₂ m.F (x.lift ϱ I) = m.F (x.lift (ϱ + τ) I) := by
  rw [← h.liftIdentity_10 ϱ τ]
  exact (m.liftEqValuationBound hc (h.lift hLamBound_3) τ).symm

section System
variable {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (y y' : κ → PartitionPath MixedAlphabetIndex) (β : κ → ℝ)

def liftInProof_19 (I I' : Finset MixedAlphabetIndex) (ϱ realInProof_38 : ℝ) : ℝ :=
  jd v (fun i => m.F ((y i).lift ϱ I) ⊞₂ m.F ((y' i).lift realInProof_38 I')) β

omit [DecidableEq ρ] [Fintype κ] in
theorem liftIdentity_17 (ϱ realInProof_38 : ℝ) : m.liftInProof_19 v y y' β I I' ϱ realInProof_38 = m.liftInProof_19 v y' y β I' I realInProof_38 ϱ :=
  congrArg (fun z => jd v z β) (funext fun _ => RadialMetricAction.boxMidIdentityEq _ _)

variable {v y y'} (hvImpl : GaussianRealCondition v) (hd : Disjoint I I') (hy : ∀ i, (y i).IsFiltrationOn I) (hy' : ∀ i, (y' i).IsFiltrationOn I')
  {realInProof_75 : ℝ} (h₀ : 0 ≤ realInProof_75) (ch : ∀ ϱ ≥ realInProof_75, ∀ i, ((y i).lift ϱ I).IsNonnegativeFiltration) (ch' : ∀ ϱ ≥ realInProof_75, ∀ i, ((y' i).lift ϱ I').IsNonnegativeFiltration)
include hd hy hy' h₀ ch ch'

omit [DecidableEq ρ] in
theorem liftIdentity_22 {ϱ : ℝ} (hLamBound_3 : realInProof_75 ≤ ϱ) : m.liftInProof_19 v y y' β I I' ϱ ϱ =
    integratedColumnRank m.F ((⟨v, fun i => (y i).add (y' i), β⟩ : FilteredColumnSystem MixedAlphabetIndex ρ κ).mapLabels (PartitionPath.lift ϱ (I ∪ I'))) := by
  have hValueNonneg_43 := h₀.trans hLamBound_3
  rw [liftInProof_19, diteEqLeftOfFintypeGt]
  refine congrArg (fun z => jd v z β) (funext fun i => ?_)
  show _ = m.F (((y i).add (y' i)).lift ϱ (I ∪ I'))
  rw [PartitionPath.liftIdentity_9 (hy i) (hy' i) hd hValueNonneg_43,
    m.add I I' _ _ (ch ϱ hLamBound_3 i) (ch' ϱ hLamBound_3 i) ((hy i).lift hValueNonneg_43) ((hy' i).lift hValueNonneg_43) hd]

omit [DecidableEq ρ] [Fintype κ] in
private theorem liftEqTop {ϱ realInProof_38 : ℝ} (hLamBound_3 : realInProof_75 ≤ ϱ) (hValueNonneg_57 : realInProof_75 ≤ realInProof_38) (τ : ℝ≥0) :
    m.liftInProof_19 v y y' β I I' (ϱ + τ) realInProof_38 =
      jd v (fun i => τ • m.top I ⊞₂ (m.F ((y i).lift ϱ I) ⊞₂ m.F ((y' i).lift realInProof_38 I'))) β := by
  have hValueNonneg_43 := h₀.trans hLamBound_3
  rw [liftInProof_19]
  refine congrArg (fun z => jd v z β) (funext fun i => ?_)
  rw [← m.topEqLift (hy i) hValueNonneg_43 (ch ϱ hLamBound_3 i) τ]
  exact FiniteMassSubmoduleSystem.Indep.elimShiftEq (fun S hS T hT => m.prod I I' hd S T hS hT)
    (SubmoduleSystem.submoduleSystemGt _) (SubmoduleSystem.submoduleSystemGt _)
    ((m.stepConditionTop I).smul (SubmoduleSystem.submoduleSystemGt _) τ)
    (m.stepCondition_19 (ch ϱ hLamBound_3 i) ((hy i).lift hValueNonneg_43))
    (m.stepCondition_19 (ch' realInProof_38 hValueNonneg_57 i) ((hy' i).lift (h₀.trans hValueNonneg_57)))

include hvImpl
theorem liftBound_10 {ϱ σ realInProof_38 : ℝ} (hLamBound_3 : realInProof_75 ≤ ϱ) (hσ : ϱ ≤ σ) (hValueNonneg_57 : realInProof_75 ≤ realInProof_38) :
    m.liftInProof_19 v y y' β I I' σ realInProof_38 ≤ m.liftInProof_19 v y y' β I I' ϱ realInProof_38 := by
  obtain ⟨τ, rfl⟩ : ∃ τ : ℝ≥0, σ = ϱ + τ := ⟨(σ - ϱ).toNNReal, by rw [Real.coe_toNNReal _ (sub_nonneg.2 hσ), add_sub_cancel]⟩
  have add := liftEqTop m (v := v) β hd hy hy' h₀ ch ch' hLamBound_3 hValueNonneg_57
  have uniformBounds_35 := add 0
  rw [NNReal.coe_zero, add_zero] at uniformBounds_35
  rw [add, uniformBounds_35]
  exact antitoneGe m.mass hvImpl (m.topEqZero_3 I) _ β (zero_le : 0 ≤ τ)

theorem lLeLift {L : ℝ} (lim : Tendsto (fun ϱ => m.liftInProof_19 v y y' β I I' ϱ ϱ) atTop (𝓝 L)) {ϱ realInProof_38 : ℝ}
    (hLamBound_3 : realInProof_75 ≤ ϱ) (hValueNonneg_57 : realInProof_75 ≤ realInProof_38) : L ≤ m.liftInProof_19 v y y' β I I' ϱ realInProof_38 := by
  refine le_of_tendsto lim ?_
  filter_upwards [eventually_ge_atTop ϱ, eventually_ge_atTop realInProof_38] with s h₁ h₂
  calc _ ≤ m.liftInProof_19 v y y' β I I' ϱ s :=
        liftBound_10 m β hvImpl hd hy hy' h₀ ch ch' hLamBound_3 h₁ (hValueNonneg_57.trans h₂)
    _ ≤ _ := by
        simpa only [liftIdentity_17 m v y'] using liftBound_10 m β hvImpl hd.symm hy' hy h₀ ch' ch hValueNonneg_57 h₂ hLamBound_3

theorem liftMemIcc {L : ℝ} (lim : Tendsto (fun ϱ => m.liftInProof_19 v y y' β I I' ϱ ϱ) atTop (𝓝 L)) {ϱ : ℝ≥0}
    (hLamBound_3 : realInProof_75 ≤ ϱ) {η : ℝ} (B : SubMassClosedStepsData (m.uniformMordellCountSharpEqRoot I) (m.uniformMordellCountSharpEqRoot I') (m.top I) (m.top I') ϱ η) :
    jd v (fun i => B.G (m.F ((y i).lift ϱ I)) ⊞₂ B.G' (m.F ((y' i).lift ϱ I'))) β ∈
      Set.Icc (L - 2 * (Fintype.card ρ * η)) (m.liftInProof_19 v y y' β I I' ϱ ϱ + 2 * (Fintype.card ρ * η)) := by
  have mulBoundInProof := fun i => m.stepCondition_19 (ch ϱ hLamBound_3 i) ((hy i).lift ϱ.2)
  have constantCoeffEqAdd := fun i => m.stepCondition_19 (ch' ϱ hLamBound_3 i) ((hy' i).lift ϱ.2)
  have up : ∀ τ : ℝ≥0, realInProof_75 ≤ ϱ + τ := fun τ => le_add_of_le_of_nonneg hLamBound_3 τ.2
  refine ⟨B.lower hvImpl _ _ β mulBoundInProof constantCoeffEqAdd (fun σ i => ?_) L (fun τ σ => ?_), B.upper hvImpl _ _ β mulBoundInProof constantCoeffEqAdd⟩
  · convert m.stepCondition_19 (ch' _ (up σ) i) ((hy' i).lift (h₀.trans (up σ))) using 1
    exact m.topEqLift (hy' i) ϱ.2 (ch' ϱ hLamBound_3 i) σ
  · convert lLeLift m β hvImpl hd hy hy' h₀ ch ch' lim (up τ) (up σ) using 1
    exact congrArg (fun z => jd v z β) (funext fun i => congrArg₂ RadialMetricAction.box
      (m.topEqLift (hy i) ϱ.2 (ch ϱ hLamBound_3 i) τ) (m.topEqLift (hy' i) ϱ.2 (ch' ϱ hLamBound_3 i) σ))
end System

variable {m} {ϱ : ℝ≥0} {η : ℝ} (B : SubMassClosedStepsData (m.uniformMordellCountSharpEqRoot I) (m.uniformMordellCountSharpEqRoot I') (m.top I) (m.top I') ϱ η)

open Classical in
def approx (x : PartitionPath MixedAlphabetIndex) : B.N.F :=
  if x = .zero then 0 else if x.IsFiltrationOn I then B.G (m.F (x.lift ϱ I)) else B.G' (m.F (x.lift ϱ I'))

theorem approxEqZero : approx B .zero = 0 := by
  simp [approx]

theorem stepConditionApprox_2 (h : x.IsFiltrationOn I) (hc : (x.lift ϱ I).IsNonnegativeFiltration) : StepCondition_5 B.𝒱 (approx B x) := by
  unfold approx
  split_ifs
  · exact StepCondition_5.aevalIff B.closed
  · exact B.steps _ (m.stepCondition_19 hc (h.lift ϱ.2))

theorem stepConditionApprox (hd : Disjoint I I') (h : x.IsFiltrationOn I') (hc : (x.lift ϱ I').IsNonnegativeFiltration) :
    StepCondition_5 B.subInProof_60 (approx B x) := by
  unfold approx
  split_ifs with h0 h1
  · exact StepCondition_5.aevalIff B.closed'
  · exact absurd (h1.wEqZero_5 h hd) h0
  · exact B.steps' _ (m.stepCondition_19 hc (h.lift ϱ.2))

open Classical in
theorem distLeMul_35 (x : PartitionPath MixedAlphabetIndex) :
    dist (approx B x) (B.G (m.F ((if x.IsFiltrationOn I then x else .zero).lift ϱ I)) ⊞₂
      B.G' (m.F ((if x.IsFiltrationOn I then .zero else x).lift ϱ I'))) ≤ 2 * η := by
  have hValuePos_3 : 0 ≤ η := (dist_nonneg).trans B.small
  unfold approx
  by_cases h0 : x = .zero
  ·
    subst h0
    simp only [ite_self, m.aevalIffEqTop]
    have := RadialMetricAction.distBound (0 : B.N.F) 0 (B.G (ϱ • m.top I)) (B.G' (ϱ • m.top I'))
    rw [RadialMetricAction.boxEqTop, dist_comm 0 (B.G _), dist_comm 0 (B.G' _)] at this
    exact this.trans ((add_le_add B.small B.qNeAeval).trans_eq (two_mul η).symm)
  · by_cases h : x.IsFiltrationOn I
    · simp only [h0, h, ite_false, ite_true, m.aevalIffEqTop, RadialMetricAction.distIdentity_4]
      linarith [B.qNeAeval]
    · simp only [h0, h, ite_false, m.aevalIffEqTop, RadialMetricAction.boxMidIdentityEq (B.G _), RadialMetricAction.distIdentity_4]
      linarith [B.small]

theorem IsAdmissibleSubringCondition.tendstoGtApprox {J : ColumnFunctional MixedAlphabetIndex} (hJImpl : m.IsAdmissibleSubringCondition J) (hd : Disjoint I I')
    (B : ∀ n : ℕ, SubMassClosedStepsData (m.uniformMordellCountSharpEqRoot I) (m.uniformMordellCountSharpEqRoot I') (m.top I) (m.top I') n (1 / (n + 1)))
    {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : FilteredColumnSystem MixedAlphabetIndex ρ κ)
    (hs : s.IsAdmissible fun x => x.IsFiltrationOn I ∨ x.IsFiltrationOn I') :
    Tendsto (fun n => integratedColumnRank (approx (B n)) s) atTop (𝓝 (J s)) := by
  classical
  obtain ⟨hx, hvImpl⟩ := hs
  let y : κ → PartitionPath MixedAlphabetIndex := fun i => if (s.x i).IsFiltrationOn I then s.x i else .zero
  let y' : κ → PartitionPath MixedAlphabetIndex := fun i => if (s.x i).IsFiltrationOn I then .zero else s.x i
  have hy : ∀ i, (y i).IsFiltrationOn I := fun i => by
    by_cases h : (s.x i).IsFiltrationOn I <;> simp [y, h, PartitionPath.aevalIff_6]
  have hy' : ∀ i, (y' i).IsFiltrationOn I' := fun i => by
    by_cases h : (s.x i).IsFiltrationOn I <;> simp [y', h, PartitionPath.aevalIff_6, (hx i).resolve_left]
  have hsum : ∀ i, (y i).add (y' i) = s.x i := fun i => by
    by_cases h : (s.x i).IsFiltrationOn I <;> simp [y, y', h, PartitionPath.aevalIffEqX, PartitionPath.add_comm' PartitionPath.zero]
  obtain ⟨a, ha⟩ := eventually_atTop.1 ((eventually_all.2 fun i => (hy i).atTopLift).and
    ((eventually_all.2 fun i => (hy' i).atTopLift).and (eventually_ge_atTop 0)))
  have h₀ := (ha a le_rfl).2.2
  have ch := fun ϱ h => (ha ϱ h).1
  have ch' := fun ϱ h => (ha ϱ h).2.1
  have lim : Tendsto (fun ϱ => m.liftInProof_19 s.v y y' s.β I I' ϱ ϱ) atTop (𝓝 (J s)) := by
    refine (hJImpl s (I ∪ I') ⟨fun i => (hx i).elim (⟨I, ·⟩) (⟨I', ·⟩), hvImpl⟩ fun i => (hx i).elim
      (·.elimConditionMonoFinite Finset.subset_union_left) (·.elimConditionMonoFinite Finset.subset_union_right)).congr' ?_
    filter_upwards [eventually_ge_atTop a] with ϱ hLamBound_3
    rw [liftIdentity_22 m s.β hd hy hy' h₀ ch ch' hLamBound_3]
    simp only [hsum]
  have err (n : ℕ) : |integratedColumnRank (approx (B n)) s - jd s.v (fun i =>
      (B n).G (m.F ((y i).lift (n : ℝ≥0) I)) ⊞₂ (B n).G' (m.F ((y' i).lift (n : ℝ≥0) I'))) s.β|
      ≤ Fintype.card κ * (2 * (1 / ((n : ℝ) + 1))) := by
    rw [diteEqLeftOfFintypeGt]
    refine (subLeDist_8 (B n).mass hvImpl _ _ s.β).trans
      ((Finset.sum_le_sum fun i _ => distLeMul_35 (B n) (s.x i)).trans ?_)
    simp
  have e : Tendsto (fun n : ℕ => (2 * Fintype.card ρ + 2 * Fintype.card κ) * (1 / ((n : ℝ) + 1)))
      atTop (𝓝 0) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2 * Fintype.card ρ + 2 * Fintype.card κ : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun n : ℕ => J s - (2 * Fintype.card ρ + 2 * Fintype.card κ) * (1 / ((n : ℝ) + 1)))
    (h := fun n : ℕ => m.liftInProof_19 s.v y y' s.β I I' ((n : ℝ≥0) : ℝ) ((n : ℝ≥0) : ℝ) +
      (2 * Fintype.card ρ + 2 * Fintype.card κ) * (1 / ((n : ℝ) + 1)))
    (by simpa using tendsto_const_nhds.sub e)
    (by simpa [Function.comp_def] using (lim.comp tendsto_natCast_atTop_atTop).add e) ?_ ?_ <;>
  · filter_upwards [eventually_ge_atTop ⌈a⌉₊] with n hn
    have b := liftMemIcc m s.β hvImpl hd hy hy' h₀ ch ch' lim (by simpa using Nat.ceil_le.1 hn) (B n)
    have c := abs_le.1 (err n)
    linarith [b.1, b.2, c.1, c.2]

end GaussianSeedModel
end ArithmeticProofFramework
