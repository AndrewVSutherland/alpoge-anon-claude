module

public import P.MetricUltralimits.UltraproductsAndIdempotents.FoundationsLemmas
import P.MetricUltralimits.UltraproductsAndIdempotents.SubmodulePowerSeries
import P.MetricUltralimits.QuotientAndGradedSystems.Isomorphic

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.WittCellGeometry
open FiniteMassSubmoduleSystem SubmoduleSystem

variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

structure SubalgebraEndIdemSupportIdentityData (M : FiniteMassSubmoduleSystem.{0} K) (ι : Type) where
  π : ι →₀ M.toSubmoduleSystem.subalgebraEnd
  idem : ∀ i, π i * π i = π i
  supportIdentity : ∀ i i', i ≠ i' → π i * π i' = 0
  total : π.sum (fun _ f => f) = 1

namespace SubalgebraEndIdemSupportIdentityData
variable {ι : Type} (G : SubalgebraEndIdemSupportIdentityData M ι)
open Classical in
def degreeOfEqMinpoly (s : Set ι) : M.toSubmoduleSystem.subalgebraEnd := G.π.sum fun i f => if i ∈ s then f else 0
def intermediateFieldGt (s : Set ι) : M.Sub Unit := Sub.subInProof_3 (G.degreeOfEqMinpoly s) ⊤
def IsLocalRingIdealCondition (S : M.Sub Unit) : Prop := ∀ i, S.subInProof_3 (G.π i) ≤ S

open Classical in
private theorem inlIdentity_3 (s : Set ι) : G.degreeOfEqMinpoly s = ∑ i ∈ G.π.support, if i ∈ s then G.π i else 0 := rfl
open Classical in
private theorem mulIdentity_88 (s : Set ι) (i : ι) : G.degreeOfEqMinpoly s * G.π i = if i ∈ s then G.π i else 0 := by
  rw [inlIdentity_3, Finset.sum_mul]
  by_cases hi : i ∈ G.π.support
  · rw [Finset.sum_eq_single i (fun j _ hj => by simp [G.supportIdentity j i hj]) (absurd hi)]
    simp [G.idem]
  · simp [Finsupp.notMem_support_iff.1 hi]
theorem inlIdentitySumEqSingleEq (i : ι) : G.degreeOfEqMinpoly {i} = G.π i := by
  classical
  simp [SubalgebraEndIdemSupportIdentityData.degreeOfEqMinpoly, Finsupp.sum, eq_comm]
theorem mulEqInter (s s' : Set ι) : G.degreeOfEqMinpoly s * G.degreeOfEqMinpoly s' = G.degreeOfEqMinpoly (s ∩ s') := by
  classical
  rw [inlIdentity_3 G s', Finset.mul_sum, inlIdentity_3 G (s ∩ s')]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_ite, mul_zero, mulIdentity_88]
  split_ifs <;> simp_all
theorem univEqOne_2 : G.degreeOfEqMinpoly Set.univ = 1 := by
  simpa [degreeOfEqMinpoly] using G.total
theorem unionEqAdd {s s' : Set ι} (h : Disjoint s s') : G.degreeOfEqMinpoly (s ∪ s') = G.degreeOfEqMinpoly s + G.degreeOfEqMinpoly s' := by
  classical
  simp only [inlIdentity_3, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hs : i ∈ s <;> simp [hs, Set.disjoint_left.1 h]
private theorem interIdentity_6 (s s' : Set ι) (w : M.toSubmoduleSystem.W) :
    (G.degreeOfEqMinpoly s).1 ((G.degreeOfEqMinpoly s').1 w) = (G.degreeOfEqMinpoly (s ∩ s')).1 w := by
  rw [← G.mulEqInter]; rfl
private theorem iffInterIdentityInterSelf {s : Set ι} {x : Unit → M.toSubmoduleSystem.W} :
    x ∈ (G.intermediateFieldGt s).1 ↔ (G.degreeOfEqMinpoly s).1 (x ()) = x () := by
  refine ⟨?_, fun h => ⟨x, trivial, funext fun _ => h⟩⟩
  rintro ⟨y, -, rfl⟩
  exact (G.interIdentity_6 s s _).trans (by rw [Set.inter_self]; rfl)
private theorem sBound_20 {s : Set ι} {A S : M.Sub Unit} (h : ∀ i ∈ s, A.subInProof_3 (G.π i) ≤ S) :
    A.subInProof_3 (G.degreeOfEqMinpoly s) ≤ S := by
  classical
  rw [inlIdentity_3]
  refine Finset.sum_induction _ (fun f => A.subInProof_3 f ≤ S)
    (fun f g hf hg => (Sub.addBound_11 f g A).trans (sup_le hf hg))
    (by simp [Sub.botIdentity]) fun i _ => ?_
  split_ifs <;> simp_all [Sub.botIdentity]
private theorem subIdentity_114 (i : ι) : G.intermediateFieldGt {i} = Sub.subInProof_3 (G.π i) ⊤ := by
  rw [intermediateFieldGt, G.inlIdentitySumEqSingleEq]
private theorem mulBoundInProof_264 (s : Set ι) (f : M.toSubmoduleSystem.subalgebraEnd) (A : M.Sub Unit) :
    A.subInProof_3 (G.degreeOfEqMinpoly s * f) ≤ G.intermediateFieldGt s := by
  exact (Sub.mulIdentity_15 _ _ _).trans_le ((Sub.galoisConnectionSub _).monotone_l le_top)
theorem sBoundSubLe {s s' : Set ι} (h : ∀ i ∈ s, G.π i ≠ 0 → i ∈ s') : G.intermediateFieldGt s ≤ G.intermediateFieldGt s' := by
  refine G.sBound_20 fun i hi => ?_
  by_cases h0 : G.π i = 0
  · simp [h0, Sub.botIdentity]
  · simpa [G.mulIdentity_88, h i hi h0] using G.mulBoundInProof_264 s' (G.π i) ⊤
theorem univEqTop : G.intermediateFieldGt Set.univ = ⊤ := by
  rw [intermediateFieldGt, univEqOne_2, Sub.aIdentity_4]
theorem emptyEqBot : G.intermediateFieldGt ∅ = ⊥ := by
  simp [intermediateFieldGt, degreeOfEqMinpoly, Finsupp.sum, Sub.botIdentity]
theorem interIdentity_3 (s s' : Set ι) : G.intermediateFieldGt (s ∩ s') = G.intermediateFieldGt s ⊓ G.intermediateFieldGt s' := by
  refine le_antisymm (le_inf (G.sBoundSubLe fun i hi _ => hi.1) (G.sBoundSubLe fun i hi _ => hi.2))
    fun x ⟨h₁, h₂⟩ => G.iffInterIdentityInterSelf.2 ?_
  rw [← G.interIdentity_6, G.iffInterIdentityInterSelf.1 h₂, G.iffInterIdentityInterSelf.1 h₁]
theorem coordLeWithZero {s : Set ι} {S : M.Sub Unit} (h : ∀ i ∈ s, G.intermediateFieldGt {i} ≤ S) : G.intermediateFieldGt s ≤ S := by
  exact G.sBound_20 fun i hi => (G.subIdentity_114 i).symm.trans_le (h i hi)
theorem sBound_3 {s : Set ι} {S : M.Sub Unit} {f : M.toSubmoduleSystem.subalgebraEnd}
    (h : ∀ i ∈ s, (G.intermediateFieldGt {i}).subInProof_3 f ≤ S) :
    (G.intermediateFieldGt s).subInProof_3 f ≤ S := by
  exact (Sub.galoisConnectionSub f).l_le (G.coordLeWithZero fun i hi => (Sub.galoisConnectionSub f).le_u (h i hi))
theorem sBoundSubIdentityLe {f : M.toSubmoduleSystem.subalgebraEnd} {φ : ι → ι}
    (h : ∀ i, f * G.π i = G.π (φ i) * f * G.π i)
    (s : Set ι) : (G.intermediateFieldGt s).subInProof_3 f ≤ G.intermediateFieldGt (φ '' s) := by
  refine G.sBound_3 fun i hi => ?_
  rw [G.subIdentity_114, ← Sub.mulIdentity_15, h, ← G.inlIdentitySumEqSingleEq (φ i), mul_assoc]
  exact (G.mulBoundInProof_264 _ _ _).trans (G.sBoundSubLe fun j hj _ => ⟨i, hi, hj.symm⟩)
theorem subInProof_79 {f : M.toSubmoduleSystem.subalgebraEnd} {φ : ι → ι} (h : ∀ i, f * G.π i = G.π (φ i) * f) :
    G.IsLocalRingIdealCondition (Sub.subInProof_18 f ⊥) := by
  refine fun i => (Sub.galoisConnectionSub f).le_u ?_
  rw [← Sub.mulIdentity_15, h, Sub.mulIdentity_15, le_bot_iff.1 ((Sub.galoisConnectionSub f).l_u_le ⊥)]
  exact (Sub.galoisConnectionSub _).l_bot.le
private theorem IsLocalRingIdealCondition.unionIdentity_14 {G : SubalgebraEndIdemSupportIdentityData M ι} {S : M.Sub Unit} (h : G.IsLocalRingIdealCondition S) {s s' : Set ι}
    (hs : Disjoint s s') : S ⊓ G.intermediateFieldGt (s ∪ s') = S ⊓ G.intermediateFieldGt s ⊔ S ⊓ G.intermediateFieldGt s' := by
  refine le_antisymm (fun x ⟨hS, hu⟩ => ?_)
    (sup_le (inf_le_inf_left _ (G.sBoundSubLe fun i hi _ => .inl hi))
    (inf_le_inf_left _ (G.sBoundSubLe fun i hi _ => .inr hi)))
  have part t : (fun _ => (G.degreeOfEqMinpoly t).1 (x ())) ∈ (S ⊓ G.intermediateFieldGt t).1 :=
    ⟨G.sBound_20 (fun i _ => h i) ⟨x, hS, rfl⟩, (Sub.galoisConnectionSub _).monotone_l le_top ⟨x, hS, rfl⟩⟩
  convert Submodule.add_mem_sup (part s) (part s') using 1
  exact funext fun _ => (G.iffInterIdentityInterSelf.1 hu).symm.trans (congrArg (fun f => f.1 (x ())) (G.unionEqAdd hs))
private theorem IsLocalRingIdealCondition.unionEqAdd_7 {G : SubalgebraEndIdemSupportIdentityData M ι} {S : M.Sub Unit} (h : G.IsLocalRingIdealCondition S) {s s' : Set ι}
    (hs : Disjoint s s') : rank (S ⊓ G.intermediateFieldGt (s ∪ s')) = rank (S ⊓ G.intermediateFieldGt s) + rank (S ⊓ G.intermediateFieldGt s') := by
  have e : G.intermediateFieldGt s ⊓ G.intermediateFieldGt s' = ⊥ := by rw [← G.interIdentity_3, hs.inter_eq, G.emptyEqBot]
  rw [h.unionIdentity_14 hs, ← rank_sup_add_rank_inf,
    le_bot_iff.1 ((inf_le_inf inf_le_right inf_le_right).trans e.le), FiniteMassSubmoduleSystem.rank_bot, add_zero]
theorem IsLocalRingIdealCondition.sumIdentity_93 {G : SubalgebraEndIdemSupportIdentityData M ι} {S : M.Sub Unit} (h : G.IsLocalRingIdealCondition S) {κ : Type} (t : Finset κ)
    (s : κ → Set ι) (hs : (t : Set κ).PairwiseDisjoint s) :
    rank (S ⊓ G.intermediateFieldGt (⋃ k ∈ t, s k)) = ∑ k ∈ t, rank (S ⊓ G.intermediateFieldGt (s k)) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [G.emptyEqBot, FiniteMassSubmoduleSystem.rank_bot]
  | insert k t hk ih =>
    rw [Finset.sum_insert hk, Finset.set_biUnion_insert, h.unionEqAdd_7, ih (hs.subset (by simp))]
    exact Set.disjoint_iUnion₂_right.2 fun j hj => hs (by simp) (by simp [hj])
      fun e => hk (e ▸ hj)
end SubalgebraEndIdemSupportIdentityData

section monotoneL
variable {ι : Type} [Fintype ι]
theorem subEqEval (b : Submodule K (ι → K)) (U : M.Sub Unit) : ∃ S : M.Sub ι,
    S.1 = Submodule.span K
      {x | ∃ v ∈ b, ∃ w : M.toSubmoduleSystem.W, (fun _ : Unit => w) ∈ U.1 ∧ x = fun i => v i • w} := by
  obtain ⟨t, s, h⟩ := EvalApplyInjectiveMapQTheory.existsMatrixFinrank_2 b
  exact ⟨_, h.leAntisymmSubmoduleEq U⟩
def singleIdentity_2 (b : Submodule K (ι → K)) (U : M.Sub Unit) : M.Sub ι := (subEqEval b U).choose
private theorem singleIdentityIdentity_11 (b : Submodule K (ι → K)) (U : M.Sub Unit) :
    (singleIdentity_2 b U).1 = EvalApplyInjectiveMapQTheory.submodulePowerSeries b U := by
  exact (subEqEval b U).choose_spec
theorem singleIdentityIffScalarColumnImage {b : Submodule K (ι → K)} {U : M.Sub Unit} {S : M.Sub ι} :
    singleIdentity_2 b U ≤ S ↔ ∀ v ∈ b, U.columnImage v ≤ S := by
  show (singleIdentity_2 b U).1 ≤ S.1 ↔ _
  rw [singleIdentityIdentity_11, Submodule.span_le]
  constructor
  · intro hS v hvImpl x hx
    obtain ⟨w, hw, rfl⟩ := Sub.scalarColumnImageIff.1 hx
    exact hS ⟨v, hvImpl, w, hw, rfl⟩
  · rintro hS _ ⟨v, hvImpl, w, hw, rfl⟩
    exact hS v hvImpl (Sub.scalarColumnImageIff.2 ⟨w, hw, rfl⟩)
theorem singleIdentityIdentity_5 (b b' : Submodule K (ι → K)) (U : M.Sub Unit) :
    singleIdentity_2 (b ⊔ b') U = singleIdentity_2 b U ⊔ singleIdentity_2 b' U := by
  refine le_antisymm (singleIdentityIffScalarColumnImage.2 fun v hvImpl x hx => ?_)
    (sup_le (singleIdentityIffScalarColumnImage.2 fun v hvImpl => singleIdentityIffScalarColumnImage.1 le_rfl v (Submodule.mem_sup_left hvImpl))
      (singleIdentityIffScalarColumnImage.2 fun v hvImpl => singleIdentityIffScalarColumnImage.1 le_rfl v (Submodule.mem_sup_right hvImpl)))
  obtain ⟨c, hc, c', hc', rfl⟩ := Submodule.mem_sup.1 hvImpl
  obtain ⟨w, hw, rfl⟩ := Sub.scalarColumnImageIff.1 hx
  simp only [Pi.add_apply, add_smul]
  exact Submodule.add_mem_sup (singleIdentityIffScalarColumnImage.1 le_rfl c hc (Sub.scalarColumnImageIff.2 ⟨w, hw, rfl⟩))
    (singleIdentityIffScalarColumnImage.1 le_rfl c' hc' (Sub.scalarColumnImageIff.2 ⟨w, hw, rfl⟩))
theorem singleIdentityIdentity_3 (b b' : Submodule K (ι → K)) (U : M.Sub Unit) :
    singleIdentity_2 (b ⊓ b') U = singleIdentity_2 b U ⊓ singleIdentity_2 b' U := by
  ext x
  simp [singleIdentityIdentity_11, EvalApplyInjectiveMapQTheory.dualIff_2, forall_and] <;> tauto
theorem singleIdentityEqFinrank (b : Submodule K (ι → K)) (U : M.Sub Unit) :
    rank (singleIdentity_2 b U) = Module.finrank K b * rank U := by
  obtain ⟨t, s, h⟩ := EvalApplyInjectiveMapQTheory.existsMatrixFinrank_2 b
  exact (congrArg rank (Subtype.ext ((singleIdentityIdentity_11 b U).trans (h.leAntisymmSubmoduleEq U).symm))).trans
    (h.subEqMul_2 U)
end monotoneL

section Matrix2g
variable {κ : Type} [Fintype κ] {A B : M.Sub κ}
theorem submoduleIdentity_32 (hBA : B ≤ A) (t : Matrix κ κ M.toSubmoduleSystem.subalgebraEnd) (hA : A.subInProof_34 t ≤ A)
    (hB : B.subInProof_34 t ≤ B) :
    ∃ g : (M.toCompleteMeasuredSubmoduleSystem.sNeMass A B hBA (relDistinct _ _)).toSubmoduleSystem.subalgebraEnd, ∀ x : A.1,
      g.1 (Submodule.Quotient.mk x) = Submodule.Quotient.mk ⟨linearMapProj t x.1, hA ⟨x.1, x.2, rfl⟩⟩ := by
  exact EvalApplyInjectiveMapQTheory.submoduleIdentity_32 hBA t hA hB
def subalgebraSubalgebraEnd (b a : M.Sub Unit) : Subalgebra K M.toSubmoduleSystem.subalgebraEnd where
  carrier := {f | a.subInProof_3 f ≤ a ∧ b.subInProof_3 f ≤ b}
  mul_mem' {f g} hf hg :=
    ⟨(Sub.mulIdentity_15 f g a).trans_le (((Sub.galoisConnectionSub f).monotone_l hg.1).trans hf.1),
    (Sub.mulIdentity_15 f g b).trans_le (((Sub.galoisConnectionSub f).monotone_l hg.2).trans hf.2)⟩
  add_mem' {f g} hf hg := ⟨(Sub.addBound_11 f g a).trans (sup_le hf.1 hg.1),
    (Sub.addBound_11 f g b).trans (sup_le hf.2 hg.2)⟩
  algebraMap_mem' r := by
    constructor <;> rintro _ ⟨x, hx, rfl⟩ <;> exact Submodule.smul_mem _ r hx
theorem existsSubalgebraEndSub {b a : M.Sub Unit} (h : b ≤ a) :
    ∃ ψ : subalgebraSubalgebraEnd b a →ₐ[K] (M.relDistinctSubmoduleSystem b a h).toSubmoduleSystem.subalgebraEnd,
      (∀ f (S : M.Sub Unit), S ≤ a →
        (subInProof_31 h Unit S).subInProof_3 (ψ f) = subInProof_31 h Unit (S.subInProof_3 f.1)) ∧
    ∀ f, ψ f = 0 ↔ a.subInProof_3 f.1 ≤ b := by
  have ha (f : subalgebraSubalgebraEnd b a) : a.subInProof_3 f.1 ≤ a := f.2.1
  choose g hg using fun f : subalgebraSubalgebraEnd b a => EvalApplyInjectiveMapQTheory.existsActMatrix h f.1 f.2.1 f.2.2
  have e := EvalApplyInjectiveMapQTheory.algebraMapInProof_29 h (R := K)
  refine ⟨{
      toFun := g
      map_one' := (hg 1).isomorphicImpl (by simpa using e 1) (ha 1)
      map_mul' := fun f f' => (hg _).isomorphicImpl ((hg f).mul (hg f') f'.2.1) (ha _)
      map_zero' := (hg 0).isomorphicImpl (by simpa using e 0) (ha 0)
      map_add' := fun f f' => (hg _).isomorphicImpl ((hg f).add (hg f') f.2.1 f'.2.1) (ha _)
      commutes' := fun r => (hg _).isomorphicImpl (e r) (ha _) },
    fun f S hS => (hg f).subMonotoneLEq f.2.1 hS, fun f => (hg f).iffGIdentity f.2.1⟩
end Matrix2g

end ArithmeticProofFramework.PrimePowerModules.WittCellGeometry
