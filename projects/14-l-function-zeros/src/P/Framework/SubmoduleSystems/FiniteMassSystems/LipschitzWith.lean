module

public import P.Framework.SubmoduleSystems.FiniteMassSystems.FiniteMassSubmoduleSystemLaxHom
import P.Framework.SubmoduleSystems.FiniteMassSystems.IccSub
import P.MetricUltralimits.QuotientAndGradedSystems.SubBot
import P.Framework.SubmoduleSystems.FiniteMassSystems.Lift2
import P.MetricUltralimits.QuotientAndGradedSystems.IdealBound

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
universe u

namespace FiniteMassSubmoduleSystem
variable {R : Type} [CommRing R] {M N : FiniteMassSubmoduleSystem.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]
open RadialMetricAction
namespace LaxHom
variable (d : LaxHom M N)
@[simp] theorem stepEqApp (x : M.F) (a : ℝ) : (d.mapFiltration x).step a = d.app Unit (x.step a) := rfl
include d in
theorem eNNRealLeMetric : N.mass = M.mass := by
  rw [FiniteMassSubmoduleSystem.mass, FiniteMassSubmoduleSystem.mass, ← d.app_top Unit, d.rank_app]
theorem subEqBot_9 : d.app ι ⊥ = ⊥ := by
  by_contra hNeInProof
  have hlt := strictMono_rank (bot_lt_iff_ne_bot.2 hNeInProof)
  simp only [d.rank_app, rank_bot, lt_self_iff_false] at hlt
theorem subSubmoduleSystemEq [DecidableEq ι] [DecidableEq κ] {t : Matrix κ ι R} {s : Matrix ι κ R}
    (h : t * s = 1) (h' : s * t = 1) (A : M.Sub ι) : d.app κ (A.map t) = (d.app ι A).map t :=
  AppSubTheory.subSubmoduleSystemEq d h' A
theorem submoduleSystemIdentity_15 {J : Type} [Fintype J] (A : J → M.Sub ι) :
    d.app (ι × J) (SubmoduleSystem.Sub.pi A) = SubmoduleSystem.Sub.pi fun j => d.app ι (A j) :=
  AppSubTheory.submoduleSystemIdentity_15 d A
theorem lipschitzWithInProof_2 : LipschitzWith 1 d.mapFiltration :=
  L2Filtration.lipschitzWithInProof (d.app Unit) (d.rank_app Unit) (d.app_top Unit)
theorem matrixNonpos (x y : M.F) : conePairing x y ≤ conePairing (d.mapFiltration x) (d.mapFiltration y) :=
  (L2Filtration.matrixIdentity_18 (d.app Unit) (d.rank_app Unit) (d.app_top Unit) x y).1
theorem matrixIdentityEq_3 (x : M.F) : radius (d.mapFiltration x) = radius x :=
  (L2Filtration.matrixIdentity_18 (d.app Unit) (d.rank_app Unit) (d.app_top Unit) x x).2
theorem matrixEq_2 (x : M.F) : (d.mapFiltration x).rankMeasure = x.rankMeasure :=
  L2Filtration.stepIdentityEq (d.app Unit) (d.rank_app Unit) (d.app_top Unit) x
theorem matrixEq_3 (x : M.F) : (d.mapFiltration x).firstMoment = x.firstMoment :=
  L2Filtration.measurableSndEq (d.app Unit) (d.rank_app Unit) (d.app_top Unit) x
theorem continuousContinuousEq_2 (t : ℝ≥0) (x : M.F) : d.mapFiltration (t • x) = t • d.mapFiltration x :=
  L2Filtration.lipschitzWithMkOneEq (d.app Unit) (d.rank_app Unit) (d.app_top Unit) t x
theorem valueEqZero_66 : d.mapFiltration 0 = 0 :=
  L2Filtration.valueEqZero_47 (d.app Unit) (d.rank_app Unit) (d.app_top Unit)
theorem continuousContinuousEq {x y : M.F} (h : conePairing (d.mapFiltration x) (d.mapFiltration y) = conePairing x y) :
    d.mapFiltration (x ⊞₂ y) = d.mapFiltration x ⊞₂ d.mapFiltration y :=
  L2Filtration.distIdentityEq (d.app Unit) (d.rank_app Unit) (d.app_top Unit) x y h
theorem supComm {x x' : M.F} (h : L2Filtration.IsOpposite x x') (e : dist (d.mapFiltration x) (d.mapFiltration x') = dist x x') :
    L2Filtration.IsOpposite (d.mapFiltration x) (d.mapFiltration x') :=
  L2Filtration.IsOpposite.isometryOfDistEq (d.app Unit) (d.rank_app Unit) (d.app_top Unit) h e
end LaxHom

namespace SubAntiAntitoneCastSuccLeSuccData
variable (C : M.SubAntiAntitoneCastSuccLeSuccData)
theorem coeffLeCard (j : Fin C.n) : C.c j.succ ≤ C.c j.castSucc :=
  AppSubTheory.coeffLeCard C j
theorem mulOneAIdentityEq (S T : M.Sub ι) : rank (C.subInProof_32 ι S ⊓ C.subInProof_32 ι T) =
    ∑ j, rank (subInProof_31 (C.coeffLeCard j) ι S ⊓ subInProof_31 (C.coeffLeCard j) ι T) :=
  AppSubTheory.mulOneAIdentityEq C S T
theorem subIdentity_49 : ∃ φ : (FiniteMassSubmoduleSystem.productSubmodules fun j => M.relDistinctSubmoduleSystem _ _ (C.coeffLeCard j)).toSubmoduleSystem.Hom C.grImpl.toSubmoduleSystem,
    SubAppCondition φ ∧ ∀ ι [Fintype ι] (S : M.Sub ι),
      φ.app ι (SubmoduleSystem.productSubmodulesSub fun j => subInProof_31 (C.coeffLeCard j) ι S) = C.subInProof_32 ι S :=
  AppSubTheory.subIdentity_49 C
theorem subEqApp {G : Type} [Group G] (a : ClosedAppSubAppData G M)
    (h : ∀ g j, (a.hom g).app Unit (C.c j) = C.c j) :
    ∃ b : ClosedAppSubAppData G C.grImpl, C.valueNonnegPolynomialLe.SubAppCondition_2 a b ∧
      ∀ g ι [Fintype ι] S, CompleteMeasuredSubmoduleSystem.lift ((b.hom g).app ι S) = (a.hom g).app _ (CompleteMeasuredSubmoduleSystem.lift S) :=
  AppSubTheory.subEqApp C a h
theorem stepCondition_8 {n n' : M.F} (h : L2Filtration.IsOpposite n n') (hc : ∀ j, L2Filtration.PairingsCancelAt n n' (C.c j)) :
    L2Filtration.IsOpposite (C.stepCondition_4 n) (C.stepCondition_4 n') :=
  AppSubTheory.stepCondition_8 C h hc
end SubAntiAntitoneCastSuccLeSuccData

section leIffLe_2
variable {b a : M.Sub Unit} (h : b ≤ a)
open MapRelIffMapInfTheory
@[simp] theorem stepIdentity_53 (x : M.F) (c : ℝ) : (topIdentityBotIdentity h x).step c = subInProof_31 h Unit (x.step c) := rfl
theorem surjectiveInProof_9 : Function.Surjective (subInProof_31 h ι) :=
  fun T => ⟨aevalEqZero_3 T, tIdentity_5 T⟩
theorem iffSupLeIffAndIffLeft {S T : M.Sub ι} :
    subInProof_31 h ι S ≤ subInProof_31 h ι T ↔ S ⊓ a.pow ι ≤ T ⊓ a.pow ι ⊔ b.pow ι := by
  rw [← valuationLeOne_8, symmApplyEqSubEq, symmApplyEqSubEq]
  exact ⟨fun l => le_sup_left.trans l, fun l => sup_le l le_sup_right⟩
theorem leInfSubmoduleSystemEq {S T : M.Sub ι} (hT : b.pow ι ≤ T) :
    subInProof_31 h ι (S ⊓ T) = subInProof_31 h ι S ⊓ subInProof_31 h ι T := by
  have hb : b.pow ι ≤ T ⊓ a.pow ι := le_inf hT (SubmoduleSystem.Sub.spanBound_2 h)
  apply injectiveSub
  rw [aboveIdentity_2, symmApplyEqSubEq, symmApplyEqSubEq, symmApplyEqSubEq, sup_eq_left.2 hb,
    inf_inf_distrib_right, sup_comm _ (b.pow ι), sup_comm _ (b.pow ι), sup_inf_assoc_of_le _ hb]
theorem injectiveSubAboveIdentityEq {S T : M.Sub ι} (hT : T ≤ a.pow ι) :
    subInProof_31 h ι (S ⊔ T) = subInProof_31 h ι S ⊔ subInProof_31 h ι T := by
  apply injectiveSub
  rw [aboveIdentity, symmApplyEqSubEq, symmApplyEqSubEq, symmApplyEqSubEq, inf_eq_left.2 hT, sup_comm S T,
    sup_inf_assoc_of_le S hT, sup_comm T, sup_sup_distrib_right]
theorem subIdentitySupLeLe (t : Matrix κ ι R) (S : M.Sub ι) :
    (subInProof_31 h ι S).map t ≤ subInProof_31 h κ (S.map t) := by
  rw [← valuationLeOne_8, subIdentity_7, symmApplyEqSubEq, symmApplyEqSubEq, SubmoduleSystem.Sub.subDirectSumSubmodules]
  exact sup_le (sup_le (le_sup_of_le_left (le_inf (SubmoduleSystem.Sub.monoIdentity t inf_le_left)
    ((SubmoduleSystem.Sub.monoIdentity t inf_le_right).trans (SubmoduleSystem.Sub.arithmeticActionSumMemLe t a))))
    (le_sup_of_le_right (SubmoduleSystem.Sub.arithmeticActionSumMemLe t b))) le_sup_right
theorem leAntisymmSubIdentityEq (t : Matrix κ ι R) {S : M.Sub ι} (hS : S ≤ a.pow ι) :
    subInProof_31 h κ (S.map t) = (subInProof_31 h ι S).map t := by
  refine le_antisymm ?_ (subIdentitySupLeLe h t S)
  rw [← valuationLeOne_8, subIdentity_7, symmApplyEqSubEq, symmApplyEqSubEq, inf_eq_left.2 hS]
  exact sup_le_sup_right (inf_le_left.trans (SubmoduleSystem.Sub.monoIdentity t le_sup_left)) _
theorem haveIBound (x y : M.F) : haveI : Fact (b ≤ a) := ⟨h⟩
    L2Filtration.jointRankMeasure (topIdentityBotIdentity h x) (topIdentityBotIdentity h y) = L2Filtration.jointRankMeasure (L2Filtration.finrankBound b a x) (L2Filtration.finrankBound b a y) := by
  have : Fact (b ≤ a) := ⟨h⟩
  rw [iccSubIdentity, iccSubIdentity]
  exact L2Filtration.matrixMatrixIdentityEq_2 _ _ _ (fun c e => (iccSub h).map_inf c e) _ _
theorem lipschitzWithInProof_7 : LipschitzWith 1 (topIdentityBotIdentity h) :=
  LipschitzWith.of_dist_le_mul fun x y => by
    simpa [topIdentityBotIdentity] using L2Filtration.distBound_67 (subInProof_31 h Unit) 1 (subLeMul_6 h) (topIdentity_6 h Unit)
      (botIdentity_5 h Unit) x y
end leIffLe_2
end FiniteMassSubmoduleSystem

end ArithmeticProofFramework
