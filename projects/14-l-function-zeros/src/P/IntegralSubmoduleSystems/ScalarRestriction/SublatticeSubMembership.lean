module
public import P.IntegralSubmoduleSystems.ScalarRestriction.SublatticeSub
public import P.Framework.SubmoduleSystems.FiniteMassSystems.SubOrderIso

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
open Filter Topology
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework

variable {O : Type} [CommRing O] {D : Type} [Fintype D]

namespace SumProdDistribTendstoOfTendstoOfTheory

theorem relBound_82 (T : ClosedSubmoduleSystem) {ι κ : Type} [Fintype ι] [Fintype κ] (A A' : T.Sub ι) (C C' : T.Sub κ) :
    T.rel (A.directSum C) (A'.directSum C') ≤ T.rel A A' + T.rel C C' := by
  rw [SubmoduleSystem.Sub.directSumSubmodulesEqComap, SubmoduleSystem.Sub.directSumSubmodulesEqComap]
  refine (relBound_43 _ _ _).trans (add_le_add ?_ ?_)
  · exact (relBound_30 inf_le_left _).trans (MeasuredSubmoduleSystem.relBound_8 _ _ _ _)
  · exact (relBound_30 inf_le_right _).trans (MeasuredSubmoduleSystem.relBound_8 _ _ _ _)

open Classical in
theorem directSumSubmodulesIdentity_28 {T : ClosedSubmoduleSystem} {ω : Module.Basis D ℤ O} {f : ℕ} (isoInProof_2 : ClosedBasisSubIsoData T ω f) (B : ClosedBasisSubPureData T ω f)
    (ι κ : Type) [Fintype ι] [Fintype κ] :
    B.u (ι ⊕ κ) = ((B.u ι).directSum (B.u κ)).map (matrixInProof_337 (Equiv.sumProdDistrib ι κ D).symm) := by
  rw [← isoInProof_2.leAntisymmUnivEq B (ι ⊕ κ), MapRelIffMapInfTheory.directSumSubmodulesIdentity_2, isoInProof_2.subInProof_139, isoInProof_2.leAntisymmUnivEq, isoInProof_2.leAntisymmUnivEq]

end SumProdDistribTendstoOfTendstoOfTheory

namespace NeTopOfLeNeTopAddNeTopTheory
variable {T : ClosedSubmoduleSystem} {ω : Module.Basis D ℤ O} {f : ℕ} {isoInProof_2 : ClosedBasisSubIsoData T ω f} {B : ClosedBasisSubPureData T ω f}

theorem sublatticeSubMembership_12 {ι κ : Type} [Fintype ι] [Fintype κ] : ∀ S ∈ sublatticeSub isoInProof_2 B ι, ∀ S' ∈ sublatticeSub isoInProof_2 B κ,
    S.directSum S' ∈ sublatticeSub isoInProof_2 B (ι ⊕ κ) := by
  intro S hS S' hS'
  refine ⟨?_, ?_⟩ <;> rw [isoInProof_2.subInProof_139]
  · exact T.map_mem_C _ _ (T.directSum_mem_C _ hS.1 _ hS'.1)
  · have h := hS.2.add hS'.2
    rw [add_zero] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => bot_le) (fun φ => ?_)
    dsimp only
    rw [SumProdDistribTendstoOfTendstoOfTheory.directSumSubmodulesIdentity_28 isoInProof_2 B ι κ, ClosedSubmoduleSystem.mapMatrixEqUnits _ _ (T.directSum_mem_C _ B.subringClosure _ B.subringClosure),
      ClosedSubmoduleSystem.directSumSubmodulesIdentity_7 _ B.subringClosure B.subringClosure]
    exact (MeasuredSubmoduleSystem.relBound_5 _ _ _ _).trans (SumProdDistribTendstoOfTendstoOfTheory.relBound_82 T _ _ _ _)

theorem sublatticeSubMembership_7 {ι κ : Type} [Fintype ι] [Fintype κ] : ∀ A ∈ sublatticeSub_2 isoInProof_2 B ι, ∀ A' ∈ sublatticeSub_2 isoInProof_2 B κ,
    A.directSum A' ∈ sublatticeSub_2 isoInProof_2 B (ι ⊕ κ) := by
  intro A hA A' hA'
  refine ⟨sublatticeSubMembership_12 A hA.1 A' hA'.1, ?_⟩
  rw [isoInProof_2.subInProof_139, SumProdDistribTendstoOfTendstoOfTheory.directSumSubmodulesIdentity_28 isoInProof_2 B ι κ]
  exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hA.2, hA'.2⟩)
    ((MeasuredSubmoduleSystem.relBound_5 _ _ _ _).trans (SumProdDistribTendstoOfTendstoOfTheory.relBound_82 T _ _ _ _))

end NeTopOfLeNeTopAddNeTopTheory

end ZeroFreeHalfPlane.Field
