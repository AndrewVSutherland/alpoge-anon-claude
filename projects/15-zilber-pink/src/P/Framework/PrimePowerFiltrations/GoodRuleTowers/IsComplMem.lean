module

public import P.Framework.PrimePowerFiltrations.GoodRuleTowers.LogEqExp

@[expose] public section

open Filter Topology MeasureTheory
noncomputable section
namespace ArithmeticProofFramework.ValBotCellTheory
variable {L : Type*} [CompleteRankLattice L] {K : Sublattice L}

structure SublatticeMemMemIsComplData (K : Sublattice L) (e e' : L) : Prop where
  mem : e ∈ K
  mem' : e' ∈ K
  isCompl : IsCompl e e'
  cut : ∀ S ∈ K, S = S ⊓ e ⊔ S ⊓ e'

private theorem addIdentity_358 {a b : L} (h : Disjoint a b) : val (a ⊔ b) = val a + val b := by
  have := RealValuedLattice.val_sup_add_val_inf a b
  rwa [h.eq_bot, CompleteRankLattice.val_bot, add_zero] at this

private theorem bMemK (closed : RealValuedLattice.isAlgClosedIsLocalRing (K : Set L) ⊆ K) {a : ℕ → L} {b : L}
    (ha : ∀ n, a n ∈ K) (hd : ∀ n, RealValuedLattice.rankDistance b (a n) ≤ |val (a n) - val b|)
    (t : Tendsto (fun n => val (a n)) atTop (𝓝 (val b))) : b ∈ K :=
  closed fun ε hε =>
    let ⟨n, hn⟩ := Metric.tendsto_atTop.1 t ε hε
    ⟨a n, ha n, (hd n).trans_lt (hn n le_rfl)⟩

theorem addIff_26 {S e e' : L} (h : Disjoint e e') :
    S = S ⊓ e ⊔ S ⊓ e' ↔ val S = val (S ⊓ e) + val (S ⊓ e') := by
  rw [← addIdentity_358 (h.mono inf_le_right inf_le_right)]
  exact ⟨fun h' => h' ▸ rfl, fun h' =>
    (RealValuedLattice.aEqB_3 (sup_le inf_le_left inf_le_left) h'.le).symm⟩

namespace SublatticeMemMemIsComplData
variable {e e' f f' : L}

theorem symm (h : SublatticeMemMemIsComplData K e e') : SublatticeMemMemIsComplData K e' e :=
  ⟨h.mem', h.mem, h.isCompl.symm, fun S hS => (h.cut S hS).trans (sup_comm _ _)⟩

theorem top (hb : ⊥ ∈ K) (ht : ⊤ ∈ K) : SublatticeMemMemIsComplData K ⊤ ⊥ :=
  ⟨ht, hb, isCompl_top_bot, fun S _ => by simp⟩

theorem sBound_16 (h : SublatticeMemMemIsComplData K e e') {S : L} (hS : S ∈ K) (d : Disjoint S e) : S ≤ e' :=
  (h.cut S hS).le.trans (sup_le (d.eq_bot.trans_le bot_le) inf_le_right)

theorem fIdentity_31 (h : SublatticeMemMemIsComplData K e e') (hf : f ∈ K) (c : IsCompl e f) : f = e' := by
  refine RealValuedLattice.aEqB_3 (h.sBound_16 hf c.disjoint.symm) ?_
  have := congrArg val (c.sup_eq_top.trans h.isCompl.sup_eq_top.symm)
  rw [addIdentity_358 c.disjoint, addIdentity_358 h.isCompl.disjoint] at this
  linarith

theorem normLeSingle (h : SublatticeMemMemIsComplData K e e') (g : SublatticeMemMemIsComplData K f f') (le : e ≤ f) : f' ≤ e' :=
  h.sBound_16 g.mem' (g.isCompl.disjoint.symm.mono_right le)

theorem supSupSupCommCutEq (h : SublatticeMemMemIsComplData K e e') {S T : L} (hS : S ∈ K) (hT : T ∈ K) :
    (S ⊔ T) ⊓ e = S ⊓ e ⊔ T ⊓ e := by
  conv_lhs => rw [h.cut S hS, h.cut T hT, sup_sup_sup_comm]
  rw [sup_inf_assoc_of_le _ (sup_le inf_le_right inf_le_right),
    (h.isCompl.disjoint.symm.mono_left (sup_le inf_le_right inf_le_right)).eq_bot, sup_bot_eq]

theorem degreeOfLeN (h : SublatticeMemMemIsComplData K e e') (g : SublatticeMemMemIsComplData K f f') : SublatticeMemMemIsComplData K (e ⊓ f) (e' ⊔ f') := by
  refine ⟨K.inf_mem h.mem g.mem, K.sup_mem h.mem' g.mem',
    ⟨disjoint_iff.2 ?_, codisjoint_iff.2 (eq_top_iff.2 ?_)⟩, fun S hS => ?_⟩
  · rw [inf_comm, ← inf_assoc, h.supSupSupCommCutEq h.mem' g.mem', h.isCompl.symm.inf_eq_bot, bot_sup_eq,
      inf_right_comm, g.isCompl.symm.inf_eq_bot, bot_inf_eq]
  · refine g.isCompl.sup_eq_top.ge.trans (sup_le ((h.cut f g.mem).le.trans ?_) ?_)
    · exact sup_le_sup (inf_comm f e).le (inf_le_right.trans le_sup_left)
    · exact le_sup_right.trans le_sup_right
  · refine le_antisymm ?_ (sup_le inf_le_left inf_le_left)
    calc S = S ⊓ f ⊓ e ⊔ S ⊓ f ⊓ e' ⊔ S ⊓ f' := by
          rw [← h.cut _ (K.inf_mem hS g.mem), ← g.cut S hS]
      _ ≤ _ := sup_le (sup_le_sup ((inf_assoc S f e).trans_le (inf_le_inf_left S (inf_comm f e).le))
          ((inf_le_inf_right e' inf_le_left).trans (inf_le_inf_left S le_sup_left)))
          (le_sup_of_le_right (inf_le_inf_left S le_sup_right))

theorem submoduleEqTop (h : SublatticeMemMemIsComplData K e e') (g : SublatticeMemMemIsComplData K f f') : SublatticeMemMemIsComplData K (e ⊔ f) (e' ⊓ f') :=
  (h.symm.degreeOfLeN g.symm).symm

theorem antiAntitone (closed : RealValuedLattice.isAlgClosedIsLocalRing (K : Set L) ⊆ K) {e e' : ℕ → L} (h : ∀ n, SublatticeMemMemIsComplData K (e n) (e' n))
    (mono : Monotone e) : SublatticeMemMemIsComplData K (⨆ n, e n) (⨅ n, e' n) := by
  have hAddEqZero : Antitone e' := fun m n hmn => (h m).normLeSingle (h n) (mono hmn)
  have disjointSpan : Disjoint (⨆ n, e n) (⨅ n, e' n) := by
    rw [disjoint_iff, inf_comm, CompleteRankLattice.infLeInfLeftRelBoundEq mono.directed_le, iSup_eq_bot]
    exact fun n => ((h n).isCompl.disjoint.symm.mono_left (iInf_le e' n)).eq_bot
  refine ⟨bMemK closed (fun n => (h n).mem) (fun n => ?_) (CompleteRankLattice.tendstoGtAtTop_7 mono),
    bMemK closed (fun n => (h n).mem') (fun n => ?_) (CompleteRankLattice.tendstoGtAtTop_6 hAddEqZero),
    ⟨disjointSpan, ?_⟩, fun S hS => (addIff_26 disjointSpan).2 <| tendsto_nhds_unique (l := atTop)
      (tendsto_const_nhds.congr fun n =>
        (addIff_26 (h n).isCompl.disjoint).1 ((h n).cut S hS)) ?_⟩
  · rw [RealValuedLattice.supCommInfCommEq, RealValuedLattice.subIdentity_3 (le_iSup e n), abs_sub_comm]
    exact le_abs_self _
  · rw [RealValuedLattice.subIdentity_3 (iInf_le e' n)]
    exact le_abs_self _
  · rw [codisjoint_iff, CompleteRankLattice.supLeSupLeftSupLeSupRightEq hAddEqZero.directed_ge, iInf_eq_top]
    exact fun n => ((h n).isCompl.codisjoint.mono_left (le_iSup e n)).eq_top
  · rw [CompleteRankLattice.infLeInfLeftRelBoundEq mono.directed_le, inf_iInf]
    exact (CompleteRankLattice.tendstoGtAtTop_7 fun m n hmn => inf_le_inf_left S (mono hmn)).add
      (CompleteRankLattice.tendstoGtAtTop_6 fun m n hmn => inf_le_inf_left S (hAddEqZero hmn))
end SublatticeMemMemIsComplData

def sublatticeInProof (K : Sublattice L) : Sublattice L where
  carrier := {e | ∃ e', SublatticeMemMemIsComplData K e e'}
  supClosed' := fun _ ⟨_, ha⟩ _ ⟨_, hb⟩ => ⟨_, ha.submoduleEqTop hb⟩
  infClosed' := fun _ ⟨_, ha⟩ _ ⟨_, hb⟩ => ⟨_, ha.degreeOfLeN hb⟩

theorem sublatticeMembership (closed : RealValuedLattice.isAlgClosedIsLocalRing (K : Set L) ⊆ K) {e : ℕ → L} (h : ∀ n, e n ∈ sublatticeInProof K)
    (anti : Antitone e) : ⨅ n, e n ∈ sublatticeInProof K := by
  choose c hc using h
  exact ⟨_, (SublatticeMemMemIsComplData.antiAntitone closed (fun n => (hc n).symm)
    fun m n hmn => (hc n).normLeSingle (hc m) (anti hmn)).symm⟩

theorem sublatticeInProof_3.{u} {L : Type u} [CompleteRankLattice L] {K : Sublattice L} (hb : ⊥ ∈ K)
    (ht : ⊤ ∈ K) (closed : RealValuedLattice.isAlgClosedIsLocalRing (K : Set L) ⊆ K) :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (C : MeasurableSpaceMeasureFinCellData Ω L),
      (∀ e ∈ sublatticeInProof K, ∃ E, MeasurableSet E ∧ C.cell E = e) ∧ ∀ S ∈ K, C.MeasurableSetCellCondition S := by
  let _ : BoundedOrder (sublatticeInProof K) :=
    Subtype.boundedOrder ⟨⊤, (SublatticeMemMemIsComplData.top hb ht).symm⟩ ⟨⊥, SublatticeMemMemIsComplData.top hb ht⟩
  let _ : DistribLattice (sublatticeInProof K) := DistribLattice.ofInfSupLe fun a b c => by
    obtain ⟨_, ha⟩ := a.2
    exact ((inf_comm (a : L) _).trans (ha.supSupSupCommCutEq b.2.choose_spec.mem c.2.choose_spec.mem)).trans_le
      (sup_le_sup (inf_comm _ _).le (inf_comm _ _).le)
  let _ : ComplementedLattice (sublatticeInProof K) := ⟨fun a => by
    obtain ⟨a', ha⟩ := a.2
    exact ⟨⟨a', a, ha.symm⟩, IsCompl.of_eq (Subtype.ext ha.isCompl.inf_eq_bot)
      (Subtype.ext ha.isCompl.sup_eq_top)⟩⟩
  let _ : BooleanAlgebra (sublatticeInProof K) := DistribLattice.booleanAlgebraOfComplemented _
  let ι : BoundedLatticeHom (sublatticeInProof K) L :=
    { toFun := Subtype.val, map_sup' := fun _ _ => rfl, map_inf' := fun _ _ => rfl,
      map_top' := rfl, map_bot' := rfl }
  obtain ⟨C, hcomapImpl, submoduleMatrix_8⟩ := cellIdentity_7 (ι := ι) Subtype.val_injective fun b hmono => by
    choose c hc using fun n => (b n).2
    exact ⟨⟨_, _, SublatticeMemMemIsComplData.antiAntitone closed hc fun m n hmn => hmono hmn⟩, rfl⟩
  refine ⟨orderIdeal (sublatticeInProof K), inferInstance, C,
    fun e he => ⟨logEqExp (⟨e, he⟩ : sublatticeInProof K), measurableSetInProof_11 _, hcomapImpl _⟩, fun S hS E hE => ?_⟩
  obtain ⟨b, hb1⟩ := submoduleMatrix_8 E
  obtain ⟨b2Impl, hb2⟩ := submoduleMatrix_8 Eᶜ
  obtain ⟨b', hcen⟩ := b.2
  have hc := C.isComplCell hE
  rw [hb1] at hc ⊢
  rw [hcen.fIdentity_31 (hb2 ▸ b2Impl.2.choose_spec.mem) hc]
  exact hcen.cut S hS

end ArithmeticProofFramework.ValBotCellTheory
