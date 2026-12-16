module

public import P.Framework.SubmoduleSystems.MeasuredSystems.DirectedPartialSups
public import P.Framework.SubmoduleSystems.MeasuredSystems.Ultralimit
import P.MetricUltralimits.UltraproductsAndIdempotents.TransitionMap

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
universe u

structure CompleteRankLattice.UltrafilterSubmoduleSystemProduct {I : Type} (𝒰 : Ultrafilter I) (L : I → Type u) [∀ i, CompleteRankLattice (L i)]
    (N : Type u) [CompleteRankLattice N] where
  cls : LatticeHom (∀ i, L i) N
  surj : Function.Surjective cls
  hClsEqTendstoGt : ∀ a, val (cls a) = ultralimit 𝒰 fun i => val (a i)
  bdd : ∃ C, ∀ᶠ i in (𝒰 : Filter I), totalRank (L i) ≤ C

theorem CompleteRankLattice.existsLimUniv {I : Type} (𝒰 : Ultrafilter I) (L : I → Type u) [∀ i, CompleteRankLattice (L i)]
    (C : ℝ)
    (h : ∀ᶠ i in (𝒰 : Filter I), totalRank (L i) ≤ C) :
    ∃ (N : Type u) (_ : CompleteRankLattice N), Nonempty (CompleteRankLattice.UltrafilterSubmoduleSystemProduct 𝒰 L N) := by
  let _ := LatticeInfCommTheory.QuotientSetoidCarrier.strictInProof h
  exact ⟨_, inferInstance, ⟨⟨LatticeInfCommTheory.QuotientSetoidCarrier.idealInclusion 𝒰 L, LatticeInfCommTheory.QuotientSetoidCarrier.surjectiveInProof_10,
    fun _ => rfl, C, h⟩⟩⟩

theorem CompleteRankLattice.subGt {I : Type} (𝒰 : Ultrafilter I) (L : I → Type u) [∀ i, CompleteRankLattice (L i)]
    (C : ℝ)
    (h : ∀ i, totalRank (L i) ≤ C) : ∃ (N : Type u) (_ : CompleteRankLattice N), Nonempty (CompleteRankLattice.UltrafilterSubmoduleSystemProduct 𝒰 L N) :=
  CompleteRankLattice.existsLimUniv 𝒰 L C (.of_forall h)

namespace CompleteRankLattice.UltrafilterSubmoduleSystemProduct
variable {I : Type} {𝒰 : Ultrafilter I} {L : I → Type u} [∀ i, CompleteRankLattice (L i)] {N : Type u} [CompleteRankLattice N]
  (U : CompleteRankLattice.UltrafilterSubmoduleSystemProduct 𝒰 L N)

theorem tendstoGtAtTop_8 (a : ∀ i, L i) : Tendsto (fun i => val (a i)) 𝒰 (𝓝 (val (U.cls a))) := by
  obtain ⟨C, hC⟩ := U.bdd
  exact U.hClsEqTendstoGt a ▸ tendstoTendstoGt 𝒰 (hC.mono fun i hi =>
    (abs_of_nonneg (CompleteRankLattice.padicValRatNonneg _)).trans_le ((CompleteRankLattice.leTopOrdNonnegLe _).trans hi))

theorem tendstoGtRel (a b : ∀ i, L i) :
    Tendsto (fun i => RealValuedLattice.rel (a i) (b i)) 𝒰 (𝓝 (RealValuedLattice.rel (U.cls a) (U.cls b))) := by
  simpa only [RealValuedLattice.rel, InfHomClass.map_inf, Pi.inf_apply] using
    (U.tendstoGtAtTop_8 a).sub (U.tendstoGtAtTop_8 (a ⊓ b))

theorem tendstoGtStep_2 (a b : ∀ i, L i) :
    Tendsto (fun i => RealValuedLattice.rankDistance (a i) (b i)) 𝒰 (𝓝 (RealValuedLattice.rankDistance (U.cls a) (U.cls b))) := by
  simpa only [RealValuedLattice.rankDistance, InfHomClass.map_inf, SupHomClass.map_sup, Pi.inf_apply,
    Pi.sup_apply] using
    (U.tendstoGtAtTop_8 (a ⊔ b)).sub (U.tendstoGtAtTop_8 (a ⊓ b))

theorem clsIffTendsto {a b : ∀ i, L i} :
    U.cls a ≤ U.cls b ↔ Tendsto (fun i => RealValuedLattice.rel (a i) (b i)) 𝒰 (𝓝 0) :=
  ⟨fun h => by simpa [RealValuedLattice.relEqZero h] using U.tendstoGtRel a b,
    fun h => RealValuedLattice.aLeB (tendsto_nhds_unique (U.tendstoGtRel a b) h).le⟩

theorem clsIdentity {a b : ∀ i, L i} (h : ∀ᶠ i in (𝒰 : Filter I), a i = b i) : U.cls a = U.cls b :=
  RealValuedLattice.aEqB_5 <| tendsto_nhds_unique (U.tendstoGtStep_2 a b) <|
    tendsto_const_nhds.congr' (h.mono fun i hi => by simp [hi, RealValuedLattice.valueEqZero_30])

theorem idealInclusionEqTop : U.cls ⊤ = ⊤ :=
  let ⟨_, hb⟩ := U.surj ⊤
  top_unique (hb ▸ OrderHomClass.mono U.cls le_top)

theorem clsEqBot : U.cls ⊥ = ⊥ :=
  let ⟨_, hb⟩ := U.surj ⊥
  bot_unique (hb ▸ OrderHomClass.mono U.cls bot_le)

include U in
theorem tendstoGtLam_4 : Tendsto (fun i => totalRank (L i)) 𝒰 (𝓝 (totalRank N)) := by
  simpa [totalRank, U.idealInclusionEqTop] using U.tendstoGtAtTop_8 ⊤

theorem injectiveEqIsPushout {L' : I → Type u} [∀ i, CompleteRankLattice (L' i)] {N' : Type u} [CompleteRankLattice N']
    (U' : CompleteRankLattice.UltrafilterSubmoduleSystemProduct 𝒰 L' N')
    (f : ∀ i, L i → L' i) (C : ℝ) (hf : ∀ᶠ i in (𝒰 : Filter I), Monotone (f i) ∧
      ∀ a b, b ≤ a → val (f i a) - val (f i b) ≤ C * (val a - val b)) :
    ∃ F : N →o N', (∀ a, F (U.cls a) = U'.cls fun i => f i (a i)) ∧
      ∀ a b, b ≤ a → val (F a) - val (F b) ≤ C * (val a - val b) := by
  choose rep hrep using U.surj
  have key a b : RealValuedLattice.rel (U'.cls fun i => f i (a i)) (U'.cls fun i => f i (b i)) ≤
      C * RealValuedLattice.rel (U.cls a) (U.cls b) :=
    le_of_tendsto_of_tendsto (U'.tendstoGtRel _ _) ((U.tendstoGtRel a b).const_mul C)
      (hf.mono fun i hi => by
        unfold RealValuedLattice.rel
        linarith [hi.2 _ (a i ⊓ b i) inf_le_left, RealValuedLattice.strictMonotoneLe (hi.1.map_inf_le (a i) (b i))])
  have le a b (h : U.cls a ≤ U.cls b) : U'.cls (fun i => f i (a i)) ≤ U'.cls fun i => f i (b i) :=
    RealValuedLattice.aLeB ((key a b).trans (by rw [RealValuedLattice.relEqZero h, mul_zero]))
  have mono : Monotone fun x => U'.cls fun i => f i (rep x i) :=
    fun y x h => le (rep y) (rep x) (by rwa [hrep, hrep])
  refine ⟨⟨_, mono⟩, fun a => le_antisymm (le _ _ (hrep _).le) (le _ _ (hrep _).ge),
    fun x y h => ?_⟩
  simpa only [OrderHom.coe_mk, hrep, RealValuedLattice.relEqSub_2, sup_eq_left.2 h, sup_eq_left.2 (mono h)]
    using key (rep x) (rep y)

end CompleteRankLattice.UltrafilterSubmoduleSystemProduct

end ArithmeticProofFramework
