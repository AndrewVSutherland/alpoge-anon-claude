module
public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.BoundedDegree
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.OfApply

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0 L2Filtration
namespace ClosedSubmoduleSystem

structure ClosedMatrixIdentityGrpOverCmpData (T : ClosedSubmoduleSystem) (𝔏 : Type) [CompleteRankLattice 𝔏] where
  matrixIdentity_7 : totalRank 𝔏 = 1
  grpOver : 𝔏 →o T.toSubmoduleSystem.Sub Unit
  pure : ∀ S, T.IsPure (grpOver S)
  hGrpOverIdentity_4 : ∀ S, T.localRank (grpOver S) = val S

namespace ClosedMatrixIdentityGrpOverCmpData
variable {T : ClosedSubmoduleSystem}

theorem nIdentityMem : T.o ∈ T.L Unit := by simpa only [nIdentity] using T.pow_mem Unit
theorem lubMem : T.o ∈ T.C Unit := T.L_le_C Unit nIdentityMem
theorem shiftNegNegEq : (L2Point.o : T.toLatticeSystem.X).pt.1 = T.o := nIdentity T.o
theorem shiftIdentity_7 (r : ℝ) (A : T.L Unit) : (ShiftLattice.shift r A).1 = T.scale (-r) A.1 := by
  rw [T.scale_eq_shift_neg, neg_neg]; rfl
theorem rankEqOne_2 : ShiftLattice.rank (T.L Unit) = 1 := by
  show ((Fintype.card Unit : ℕ) : ℝ) = 1; simp
theorem fEqG_11 {F G : T.toLatticeSystem.X} (h : F.pt.1 = G.pt.1) : F = G := L2Point.ext (Subtype.ext h)
theorem integralIdentityBound_3 {ι : Type} [Fintype ι] {A B : T.Sub ι} (hA : A ∈ T.L ι) (hB : B ∈ T.L ι) (h : A ≤ B) :
    T.toLatticeSystem.logIndex A ≤ T.toLatticeSystem.logIndex B := RealValuedLattice.strictMonotoneLe (show (⟨A, hA⟩ : T.L ι) ≤ ⟨B, hB⟩ from h)
theorem aIdentity_33 {ι : Type} [Fintype ι] {A : T.Sub ι} (hA : A ∈ T.C ι) (c : ℝ) : T.scale (-c) (T.scale c A) = A := by
  rw [← singleEqMul _ _ hA, neg_add_cancel, sIdentity hA]
theorem integralIdentityIdentity_32 (F G : T.toLatticeSystem.X) (r : ℝ) :
    L2Point.shiftedRelativeRank F G r = T.toLatticeSystem.logIndex F.pt.1 - T.toLatticeSystem.logIndex (F.pt.1 ⊓ T.scale (-r) G.pt.1) := by
  rw [L2Point.shiftedRelativeRank, RealValuedLattice.rel, ← shiftIdentity_7]; rfl
theorem integralIdentityIdentity_38 (F G : T.toLatticeSystem.X) (r : ℝ) :
    L2Point.shiftedRelativeRank F G r = T.toLatticeSystem.logIndex (F.pt.1 ⊔ T.scale (-r) G.pt.1) - T.toLatticeSystem.logIndex (T.scale (-r) G.pt.1) := by
  rw [L2Point.shiftedRelativeRank, RealValuedLattice.relEqSub_2, ← shiftIdentity_7]; rfl

variable {𝔏 : Type} [CompleteRankLattice 𝔏] (P : T.ClosedMatrixIdentityGrpOverCmpData 𝔏) {s s' : ℝ → 𝔏} {n n' : T.Sub Unit}

theorem mvPolynomialNeIsHomogeneous (S : 𝔏) : P.grpOver S ∈ T.C Unit := (P.pure S).1
theorem subIdentityMonoLe (S : 𝔏) : P.grpOver S ≤ T.o := nIdentity T.o ▸ (P.pure S).2.1
theorem subIdentity_2 : P.grpOver ⊤ = T.o := by
  have h := cardIdentity_5 (T := T) (ι := Unit)
  rw [← nIdentity T.o]
  refine IsPure.sIdentity_3 (P.pure ⊤) h.1 (P.pure ⊤).2.1 ?_
  rw [h.2, P.hGrpOverIdentity_4, show val (⊤ : 𝔏) = totalRank 𝔏 from rfl, P.matrixIdentity_7]; simp
theorem subEqBot : P.grpOver ⊥ = ⊥ :=
  (IsPure.sIdentity_3 (subEqZero_3 (T := T) (ι := Unit)).1 (P.pure ⊥) bot_le
    (by rw [P.hGrpOverIdentity_4, CompleteRankLattice.val_bot, (subEqZero_3 (T := T) (ι := Unit)).2])).symm

def RangeStepCondition_3 (s : ℝ → 𝔏) (n : T.Sub Unit) : Prop := IsLUB (range fun β : ℝ => T.scale (-β) (P.grpOver (s β))) n

theorem grpOverEqENNReal (hs : AntiAntitoneLowAntiData s) : ∃ n ∈ T.L Unit, P.RangeStepCondition_3 s n ∧ T.toLatticeSystem.logIndex n = ∫ β, subMembership s β := by
  have e : ∀ b, (T.localRank (P.grpOver (s b)) - if b < 0 then ((Fintype.card Unit : ℕ) : ℝ) else 0) = subMembership s b := fun b => by
    rw [P.hGrpOverIdentity_4, subMembership, Fintype.card_unit, Nat.cast_one, ← P.matrixIdentity_7]
  have anti : Antitone fun b => P.grpOver (s b) := P.grpOver.monotone.comp_antitone hs.anti
  obtain ⟨n, hn, hc, hvImpl⟩ := rangeEqCard (fun b => P.pure (s b)) anti (by simpa only [e] using hs.integrableSubMembership)
  obtain ⟨a, ha⟩ := hs.low
  refine ⟨n, hn, isLUBGt_2 (fun b => P.pure (s b)) anti
    ⟨a, (congrArg P.grpOver ha).trans (P.subIdentity_2.trans (nIdentity T.o).symm)⟩ hc hn, ?_⟩
  simpa only [e] using hvImpl

variable {P}
theorem RangeStepCondition_3.le (h : P.RangeStepCondition_3 s n) (β : ℝ) : T.scale (-β) (P.grpOver (s β)) ≤ n := h.1 (mem_range_self β)
theorem RangeStepCondition_3.xLeY (h : P.RangeStepCondition_3 s n) {U : T.Sub Unit} (hU : ∀ β, T.scale (-β) (P.grpOver (s β)) ≤ U) : n ≤ U :=
  h.2 (forall_mem_range.2 hU)
theorem RangeStepCondition_3.appMembership (h : P.RangeStepCondition_3 s n) (hs : AntiAntitoneLowAntiData s) : n ∈ T.L Unit := by
  obtain ⟨m, hm, hj, -⟩ := P.grpOverEqENNReal hs
  rwa [IsLUB.unique h hj]
theorem RangeStepCondition_3.nMembership_12 (h : P.RangeStepCondition_3 s n) (hs : AntiAntitoneLowAntiData s) : n ∈ T.C Unit := T.L_le_C _ (h.appMembership hs)
theorem RangeStepCondition_3.integralIdentity (h : P.RangeStepCondition_3 s n) (hs : AntiAntitoneLowAntiData s) : T.toLatticeSystem.logIndex n = ∫ β, subMembership s β := by
  obtain ⟨m, -, hj, hvImpl⟩ := P.grpOverEqENNReal hs
  rwa [IsLUB.unique h hj]
theorem RangeStepCondition_3.mono (h : P.RangeStepCondition_3 s n) (h' : P.RangeStepCondition_3 s' n') (le : ∀ β, s β ≤ s' β) : n ≤ n' :=
  h.xLeY fun β => ((monotoneInProof _ (P.mvPolynomialNeIsHomogeneous _) (P.mvPolynomialNeIsHomogeneous _)).2 (P.grpOver.monotone (le β))).trans (h'.le β)

theorem RangeStepCondition_3.finrankEqSubmodule (h : P.RangeStepCondition_3 s n) (hs : AntiAntitoneLowAntiData s) (c : ℝ) : P.RangeStepCondition_3 (fun β => s (β - c)) (T.scale (-c) n) := by
  obtain ⟨m, -, hm, -⟩ := P.grpOverEqENNReal (hs.intermediateFieldGt c)
  have hn := h.nMembership_12 hs
  have hmC := hm.nMembership_12 (hs.intermediateFieldGt c)
  suffices e : m = T.scale (-c) n by rwa [← e]
  refine le_antisymm (hm.xLeY fun β => ?_) ?_
  · rw [show -β = -c + -(β - c) by ring, singleEqMul _ _ (P.mvPolynomialNeIsHomogeneous _)]
    exact (monotoneInProof _ (T.scale_mem_C _ _ (P.mvPolynomialNeIsHomogeneous _)) hn).2 (h.le _)
  · have : n ≤ T.scale c m := h.xLeY fun β => by
      have := (monotoneInProof c (T.scale_mem_C _ _ (P.mvPolynomialNeIsHomogeneous _)) hmC).2 (hm.le (β + c))
      rwa [← singleEqMul _ _ (P.mvPolynomialNeIsHomogeneous _), add_sub_cancel_right, show c + -(β + c) = -β by ring] at this
    exact ((monotoneInProof _ hn (T.scale_mem_C _ _ hmC)).2 this).trans_eq (aIdentity_33 hmC c)

theorem RangeStepCondition_3.submoduleEqTop (h : P.RangeStepCondition_3 s n) (h' : P.RangeStepCondition_3 s' n') (cmp : ∀ β, s β ≤ s' β ∨ s' β ≤ s β) :
    P.RangeStepCondition_3 (fun β => s β ⊔ s' β) (n ⊔ n') := by
  constructor
  · rintro _ ⟨β, rfl⟩
    rcases cmp β with c | c
    · exact (sup_eq_right.2 c ▸ h'.le β).trans le_sup_right
    · exact (sup_eq_left.2 c ▸ h.le β).trans le_sup_left
  · intro U hU
    have mono := fun {a b : 𝔏} (e : a ≤ b) β => (monotoneInProof (-β) (P.mvPolynomialNeIsHomogeneous a) (P.mvPolynomialNeIsHomogeneous b)).2 (P.grpOver.monotone e)
    exact sup_le (h.xLeY fun β => (mono le_sup_left β).trans (hU (mem_range_self β)))
      (h'.xLeY fun β => (mono le_sup_right β).trans (hU (mem_range_self β)))

theorem RangeStepCondition_3.mvPolynomialIdentity_10 (h : P.RangeStepCondition_3 s n) (hs : AntiAntitoneLowAntiData s) : ∃ F : T.toLatticeSystem.X, F.pt.1 = n := by
  obtain ⟨R, -, low, high⟩ := hs.filterLePow
  refine ClosedSubmoduleSystem.mvPolynomialIdentity_10 (h.appMembership hs) (φ := R) ⟨?_, h.xLeY fun β => ?_⟩
  · have := h.le (-R)
    rwa [neg_neg, low _ le_rfl, P.subIdentity_2] at this
  · rcases le_total β R with hβ | hβ
    · exact ((monotoneInProof _ (P.mvPolynomialNeIsHomogeneous _) lubMem).2 (P.subIdentityMonoLe _)).trans
        (subAddCancelSubNonnegLe (neg_le_neg hβ) lubMem)
    · rw [high _ hβ, P.subEqBot, subEqBot_4]; exact bot_le

theorem stepInProof_7 : P.RangeStepCondition_3 (0 : L2Filtration 𝔏).step T.o := by
  constructor
  · rintro _ ⟨β, rfl⟩
    dsimp only
    rw [stepEqBot]
    split_ifs with hβ
    · rw [P.subIdentity_2]; exact T.scale_le _ (neg_nonneg.2 hβ) _ lubMem
    · rw [P.subEqBot, subEqBot_4]; exact bot_le
  · intro U hU
    have := hU (mem_range_self (0 : ℝ))
    simpa only [stepEqBot, le_refl, ↓reduceIte, P.subIdentity_2, neg_zero, sIdentity lubMem] using this

variable {y y' : L2Filtration 𝔏} {F G : T.toLatticeSystem.X}

theorem RangeStepCondition_3.iocBound_5 (h : P.RangeStepCondition_3 y.step F.pt.1) (h' : P.RangeStepCondition_3 y'.step G.pt.1) (hy : AntiAntitoneLowAntiData y.step)
    (hy' : AntiAntitoneLowAntiData y'.step) (r : ℝ) : L2Point.shiftedRelativeRank F G r ≤ L2Filtration.integratedRelativeRank y y' r := by
  have hm := h'.finrankEqSubmodule hy' r
  obtain ⟨k, hk, hj, hvImpl⟩ := P.grpOverEqENNReal (hy.degreeOfLeN (hy'.intermediateFieldGt r))
  have le : k ≤ F.pt.1 ⊓ T.scale (-r) G.pt.1 :=
    le_inf (hj.mono h fun _ => inf_le_left) (hj.mono hm fun _ => inf_le_right)
  have := integralIdentityBound_3 hk ((T.L Unit).inf_mem F.pt.2 (hSTendstoMem _ G.pt.2)) le
  rw [integralIdentityIdentity_32, h.integralIdentity hy, L2Filtration.integratedRelativeRank, hy.relEqSubMembership (hy'.intermediateFieldGt r)]
  linarith

theorem RangeStepCondition_3.maxIdentity_2 (h : P.RangeStepCondition_3 y.step F.pt.1) (h' : P.RangeStepCondition_3 y'.step G.pt.1) (hy : AntiAntitoneLowAntiData y.step)
    (hy' : AntiAntitoneLowAntiData y'.step) (cmp : ∀ a b, y.step a ≤ y'.step b ∨ y'.step b ≤ y.step a) (r : ℝ) :
    L2Point.shiftedRelativeRank F G r = L2Filtration.integratedRelativeRank y y' r := by
  have hm := h'.finrankEqSubmodule hy' r
  have hsup := h.submoduleEqTop hm fun β => cmp β (β - r)
  rw [integralIdentityIdentity_38, hsup.integralIdentity (hy.submoduleEqTop (hy'.intermediateFieldGt r)), hm.integralIdentity (hy'.intermediateFieldGt r), L2Filtration.integratedRelativeRank,
    hy.relEqSubMembership_2 (hy'.intermediateFieldGt r)]

theorem RangeStepCondition_3.filterLeDist (h : P.RangeStepCondition_3 y.step F.pt.1) (h' : P.RangeStepCondition_3 y'.step G.pt.1) (hy : AntiAntitoneLowAntiData y.step)
    (hy' : AntiAntitoneLowAntiData y'.step) : dist F G ≤ dist y y' := by
  rw [L2Point.distEqIoi, L2Filtration.distEqIoi]
  refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (setIntegral_mono
    ((L2Point.integrableOnIoi F G).add (L2Point.integrableOnIoi G F)) ((hy.integrableOnIoi hy').add
    (hy'.integrableOnIoi hy)) fun r => add_le_add (h.iocBound_5 h' hy hy' r) (h'.iocBound_5 h hy' hy r)) zero_le_two)

theorem RangeStepCondition_3.distIdentity_11 (h : P.RangeStepCondition_3 y.step F.pt.1) (h' : P.RangeStepCondition_3 y'.step G.pt.1) (hy : AntiAntitoneLowAntiData y.step)
    (hy' : AntiAntitoneLowAntiData y'.step) (cmp : ∀ a b, y.step a ≤ y'.step b ∨ y'.step b ≤ y.step a) : dist F G = dist y y' := by
  rw [L2Point.distEqIoi, L2Filtration.distEqIoi]
  simp only [h.maxIdentity_2 h' hy hy' cmp, h'.maxIdentity_2 h hy' hy fun a b => (cmp b a).symm]

theorem RangeStepCondition_3.distIdentity_84 (h : P.RangeStepCondition_3 y.step F.pt.1) (hy : AntiAntitoneLowAntiData y.step) : dist F L2Point.o = radius y := by
  have h0 : P.RangeStepCondition_3 (0 : L2Filtration 𝔏).step (L2Point.o : T.toLatticeSystem.X).pt.1 := by rw [shiftNegNegEq]; exact stepInProof_7
  exact h.distIdentity_11 h0 hy antiInProof.of_applyInProof fun a b => by rw [stepEqBot]; split_ifs <;> simp

variable (P) in
theorem continuousGtGrpOver : ∃ hMap_5 : L2Filtration 𝔏 → T.toLatticeSystem.X, Continuous hMap_5 ∧
    ∀ y : L2Filtration 𝔏, (range y.step).Finite → P.RangeStepCondition_3 y.step (hMap_5 y).pt.1 := by
  let S := {y : L2Filtration 𝔏 | (range y.step).Finite}
  have ex : ∀ y : S, ∃ F : T.toLatticeSystem.X, P.RangeStepCondition_3 y.1.step F.pt.1 := fun y => by
    obtain ⟨n, -, hn, -⟩ := P.grpOverEqENNReal (stepInProof_2 y.2)
    obtain ⟨F, hF⟩ := hn.mvPolynomialIdentity_10 (stepInProof_2 y.2)
    exact ⟨F, hF ▸ hn⟩
  choose f hf using ex
  have evalBoundInProof : LipschitzWith 1 f := LipschitzWith.of_dist_le_mul fun y y' => by
    rw [NNReal.coe_one, one_mul]
    exact (hf y).filterLeDist (hf y') (stepInProof_2 y.2) (stepInProof_2 y'.2)
  have lamGt := isUniformInducing_val S
  have comapInProof : DenseRange ((↑) : S → L2Filtration 𝔏) := by rw [DenseRange, Subtype.range_coe]; exact denseRangeInProof
  refine ⟨(lamGt.isDenseInducing comapInProof).extend f,
    (uniformContinuous_uniformly_extend lamGt comapInProof evalBoundInProof.uniformContinuous).continuous, fun y hy => ?_⟩
  have e := uniformly_extend_of_ind lamGt comapInProof evalBoundInProof.uniformContinuous ⟨y, hy⟩
  exact (congrArg (fun F : T.toLatticeSystem.X => P.RangeStepCondition_3 y.step F.pt.1) e).mpr (hf ⟨y, hy⟩)

end ClosedMatrixIdentityGrpOverCmpData
end ClosedSubmoduleSystem
end ArithmeticProofFramework
