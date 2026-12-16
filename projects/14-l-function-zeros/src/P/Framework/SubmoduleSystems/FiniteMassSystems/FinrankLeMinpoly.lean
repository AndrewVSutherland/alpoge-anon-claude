module

public import P.Framework.SubmoduleSystems.FiniteMassSystems.ComapSubmodule2
public import P.Framework.PrimePowerFiltrations.GoodRuleTowers.ComapSubmodule
import P.MetricUltralimits.QuotientAndGradedSystems.SubLeS
import P.Framework.SubmoduleSystems.FiniteMassSystems.GenXIdentity

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
universe u

namespace FiniteMassSubmoduleSystem
variable {R : Type} [CommRing R] {M : FiniteMassSubmoduleSystem.{u} R} {ι : Type} [Fintype ι]
open RadialMetricAction
theorem iccIff {x x' : M.F} (h : L2Filtration.IsOpposite x x') (a : ℝ) (ha : x.rankMeasure {a} = 0) :
    ∃ e : M.toSubmoduleSystem.subalgebraEnd, e * e = e ∧ SubmoduleSystem.Sub.subInProof_3 e ⊤ = x.step a ∧
      SubmoduleSystem.Sub.subInProof_3 (1 - e) ⊤ = x'.step (-a) :=
  SubmoduleSystem.mulEqSub (h.isComplLinearMap ha)
theorem sEqStep {x x' : M.F} (h : L2Filtration.IsOpposite x x') (_hm : x.firstMoment = 0) (S : M.Sub Unit) :
    L2Filtration.PairingsCancelAt x x' S ↔
    ∀ a, x.rankMeasure {a} = 0 → S = (S ⊓ x.step a) ⊔ (S ⊓ x'.step (-a)) :=
  h.sEqStep_2 S
def finrankLeMinpoly (f : M.toSubmoduleSystem.subalgebraEnd) : ℝ := rank (SubmoduleSystem.Sub.subInProof_3 f (⊤ : M.Sub Unit))
theorem valueNonneg_36 (f : M.toSubmoduleSystem.subalgebraEnd) : 0 ≤ finrankLeMinpoly f := ENNReal.toReal_nonneg
theorem iffSubIffSub_2 {f : M.toSubmoduleSystem.subalgebraEnd} : finrankLeMinpoly f = 0 ↔ f = 0 := by
  rw [finrankLeMinpoly, ← ComplSubsetComplComplUnionTheory.subIff_8]
  exact ⟨fun h => of_not_not fun hNeInProof =>
    (strictMono_rank (bot_lt_iff_ne_bot.2 hNeInProof)).ne (rank_bot.trans h.symm), fun h => by rw [h, rank_bot]⟩
theorem addLeS (f g : M.toSubmoduleSystem.subalgebraEnd) : finrankLeMinpoly (f + g) ≤ finrankLeMinpoly f + finrankLeMinpoly g :=
  (strictMono_rank.monotone (SubmoduleSystem.Sub.addBound_11 f g ⊤)).trans (ComplSubsetComplComplUnionTheory.addBound_38 _ _)
theorem subBoundSubmoduleSystemEq (f : M.toSubmoduleSystem.subalgebraEnd) : finrankLeMinpoly (-f) = finrankLeMinpoly f :=
  congrArg rank (ComplSubsetComplComplUnionTheory.negMemLeAntisymmEq f ⊤)
theorem mulBoundInProof_19 (f g : M.toSubmoduleSystem.subalgebraEnd) : finrankLeMinpoly (f * g) ≤ finrankLeMinpoly f ∧ finrankLeMinpoly (f * g) ≤ finrankLeMinpoly g := by
  refine ⟨strictMono_rank.monotone (ComplSubsetComplComplUnionTheory.subBound_9 f g), ?_⟩
  rw [finrankLeMinpoly, finrankLeMinpoly, SubmoduleSystem.Sub.mulIdentity_15]
  exact ComplSubsetComplComplUnionTheory.valueNonneg_51 f _
theorem addIdentity_145 {e e' : M.toSubmoduleSystem.subalgebraEnd} (he : e * e = e) (heImpl : e' * e' = e') (h : e * e' = 0)
    (h' : e' * e = 0) : finrankLeMinpoly (e + e') = finrankLeMinpoly e + finrankLeMinpoly e' := by
  obtain ⟨hs, hi⟩ := ComplSubsetComplComplUnionTheory.subIdentity_71 (ι := Unit) he heImpl h h'
  have hm := rank_sup_add_rank_inf (SubmoduleSystem.Sub.subInProof_3 e (⊤ : M.Sub Unit)) (SubmoduleSystem.Sub.subInProof_3 e' ⊤)
  rw [hi, rank_bot, add_zero] at hm
  rw [finrankLeMinpoly, hs, hm, finrankLeMinpoly, finrankLeMinpoly]
theorem subLeCard (f g : M.toSubmoduleSystem.subalgebraEnd) (S : M.Sub ι) :
    RealValuedLattice.rankDistance (S.subInProof_3 f : M.Sub ι) (S.subInProof_3 g) ≤ 2 * Fintype.card ι * finrankLeMinpoly (f - g) := by
  have h₂ := ComplSubsetComplComplUnionTheory.relLeCard g f S
  rw [← neg_sub, ← finrankLeMinpoly, subBoundSubmoduleSystemEq, finrankLeMinpoly] at h₂
  rw [RealValuedLattice.relIdentity_2, finrankLeMinpoly]
  linarith [ComplSubsetComplComplUnionTheory.relLeCard f g S]
theorem tendstoGtSubmoduleSystem_2 (f : ℕ → M.toSubmoduleSystem.subalgebraEnd)
    (h : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, rank (SubmoduleSystem.Sub.subInProof_3 (f m - f n) (⊤ : M.Sub Unit)) < ε) :
    ∃ g : M.toSubmoduleSystem.subalgebraEnd,
      Tendsto (fun n => rank (SubmoduleSystem.Sub.subInProof_3 (f n - g) (⊤ : M.Sub Unit))) atTop (𝓝 0) :=
  ComplSubsetComplComplUnionTheory.existsLimSig f h
theorem tendstoGtAtTop_16 {J : Type*} (f : J → M.toSubmoduleSystem.subalgebraEnd) (h : Summable fun j => finrankLeMinpoly (f j)) :
    ∃ g : M.toSubmoduleSystem.subalgebraEnd, Tendsto (fun s : Finset J => finrankLeMinpoly (∑ j ∈ s, f j - g)) atTop (𝓝 0) := by
  let _ : SeminormedAddCommGroup M.toSubmoduleSystem.subalgebraEnd := AddGroupSeminorm.toSeminormedAddCommGroup
    { toFun := finrankLeMinpoly, map_zero' := iffSubIffSub_2.2 rfl, add_le' := addLeS, neg' := subBoundSubmoduleSystemEq }
  have : CompleteSpace M.toSubmoduleSystem.subalgebraEnd := Metric.complete_of_cauchySeq_tendsto fun u hu =>
    (tendstoGtSubmoduleSystem_2 u fun ε hε => (Metric.cauchySeq_iff.1 hu ε hε).imp fun _ hN m hm n hn =>
      (dist_eq_norm (u m) (u n)).symm.trans_lt (hN m hm n hn)).imp fun _ hg =>
      tendsto_iff_norm_sub_tendsto_zero.2 hg
  obtain ⟨g, hg⟩ := Summable.of_norm (f := f) h
  exact ⟨g, tendsto_iff_norm_sub_tendsto_zero.1 hg⟩
theorem appIdentity_12 (f : M.toSubmoduleSystem.subalgebraEndˣ) :
    ∃ φ : M.toSubmoduleSystem.Hom M.toSubmoduleSystem, SubAppCondition φ ∧ ∀ ι [Fintype ι] A, φ.app ι A = A.subInProof_3 f.1 := by
  obtain ⟨φ, hφ⟩ := SubmoduleSystem.appIdentity_12 f
  have hl : Function.LeftInverse f⁻¹.1.1 f.1.1 := fun w => congrArg (·.1 w) f.inv_mul
  exact ⟨φ, fun ι _ A => by rw [hφ]; exact ComplSubsetComplComplUnionTheory.addZero_2 hl.injective A, hφ⟩
theorem submoduleSystemLeS {Ω : Type*} [MeasurableSpace Ω] (C : MeasurableSpaceMeasureFinCellData Ω (M.Sub Unit)) :
    ∃ e : Set Ω → M.toSubmoduleSystem.subalgebraEnd, e Set.univ = 1 ∧
      (∀ E F, MeasurableSet E → MeasurableSet F → e (E ∩ F) = e E * e F) ∧
      (∀ E F, MeasurableSet E → MeasurableSet F → Disjoint E F → e (E ∪ F) = e E + e F) ∧
      (∀ E, MeasurableSet E → SubmoduleSystem.Sub.subInProof_3 (e E) ⊤ = C.cell E) ∧
      ∀ S, C.MeasurableSetCellCondition S ↔ ∀ E, MeasurableSet E → SubmoduleSystem.Sub.subInProof_3 (e E) S ≤ S := by
  obtain ⟨e, he⟩ := ComplSubsetComplComplUnionTheory.subalgebraEndEqSub C
  exact ⟨e, ComplSubsetComplComplUnionTheory.univEqOne_3 he, fun _ _ hE hF => ComplSubsetComplComplUnionTheory.interEqMul he hE hF,
    fun _ _ hE hF hd => ComplSubsetComplComplUnionTheory.unionEqAdd_4 he hE hF hd, fun E hE => (he E hE).2.1,
    ComplSubsetComplComplUnionTheory.subLeS_2 he⟩
theorem genXIdentity {x x' : M.F} (h : L2Filtration.IsOpposite x x') {𝒰 : Set (M.Sub Unit)}
    (h𝒰 : ∀ U ∈ 𝒰, L2Filtration.PairingsCancelAt x x' U)
    {S : M.Sub ι} (hS : SubmoduleSystem.GeneratedBy 𝒰 ι S) : L2Filtration.PairingsCancelAt (subInProof_49 ι x) (subInProof_49 ι x') S :=
  ComplSubsetComplComplUnionTheory.genXIdentity h h𝒰 hS
theorem xIdentity_28 (x : M.F) : subInProof_49 Unit x = x := ComplSubsetComplComplUnionTheory.xIdentity_28 x
end FiniteMassSubmoduleSystem

end ArithmeticProofFramework
