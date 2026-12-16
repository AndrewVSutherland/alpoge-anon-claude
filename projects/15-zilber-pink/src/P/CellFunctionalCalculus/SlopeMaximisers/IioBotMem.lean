module

public import P.Framework.SubmoduleSystems.L2Filtrations.AEqTop

@[expose] public section

open Filter Topology MeasureTheory Set
noncomputable section
namespace ArithmeticProofFramework
namespace ValBotLintegralLiminfLeTheory
open RealValuedLattice
variable {L : Type*} [CompleteRankLattice L]

structure SublatticeBotMemTopMemIioData (P : Sublattice L) (d : L → ℝ) : Prop where
  bot_mem : ⊥ ∈ P
  top_mem : ⊤ ∈ P
  bot : d ⊥ = 0
  sup : ∀ a ∈ P, ∀ b ∈ P, d a + d b ≤ d (a ⊔ b) + d (a ⊓ b)
  existsIdealWellFoundedGt : ∀ T c, (∀ ε > 0, ∃ S ∈ P, rankDistance S T < ε ∧ c - ε < d S) → T ∈ P ∧ c ≤ d T
  bdd : ∃ C, ∀ S ∈ P, d S ≤ C

def IioCondition (P : Sublattice L) (d : L → ℝ) (a : ℝ) (S : L) : Prop :=
  S ∈ P ∧ ∀ T ∈ P, d T - a * val T ≤ d S - a * val S

def matrixGtUpperBounds (P : Sublattice L) (d : L → ℝ) (a : ℝ) : ℝ := sSup ((fun S => d S - a * val S) '' P)

variable {P : Sublattice L} {d : L → ℝ}

theorem IioCondition.le (sup : ∀ a ∈ P, ∀ b ∈ P, d a + d b ≤ d (a ⊔ b) + d (a ⊓ b)) {a a' : ℝ}
    (h : a < a') {S S' : L}
    (hS : IioCondition P d a S) (hS' : IioCondition P d a' S') : S' ≤ S := by
  have h1 := hS.2 _ (P.sup_mem hS.1 hS'.1)
  have h2 := hS'.2 _ (P.inf_mem hS.1 hS'.1)
  rw [show val (S ⊔ S') = val S + val S' - val (S ⊓ S') by linarith [RealValuedLattice.val_sup_add_val_inf S S']] at h1
  have key : (a' - a) * val S' ≤ (a' - a) * val (S ⊓ S') := by linarith [sup S hS.1 S' hS'.1]
  exact RealValuedLattice.aEqB_3 inf_le_right (le_of_mul_le_mul_left key (sub_pos.2 h)) ▸
    inf_le_left

private theorem xNonpos_2 {x C : ℝ} (h : ∀ n : ℕ, n * x ≤ C) : x ≤ 0 := by
  by_contra hx
  obtain ⟨n, hn⟩ := exists_nat_gt (C / x)
  linarith [h n, (div_lt_iff₀ (not_le.1 hx)).1 hn]

namespace SublatticeBotMemTopMemIioData
variable (hd : SublatticeBotMemTopMemIioData P d)
include hd

theorem andLimMem {ι : Type*} {l : Filter ι} [l.NeBot] {S : ι → L} {u : ι → ℝ} {T : L} {c : ℝ}
    (hS : ∀ᶠ i in l, S i ∈ P ∧ u i ≤ d (S i)) (lim : Tendsto (fun i => rankDistance (S i) T) l (𝓝 0))
    (hu : Tendsto u l (𝓝 c)) : T ∈ P ∧ c ≤ d T := by
  refine hd.existsIdealWellFoundedGt T c fun ε hε => ?_
  have h1 := lim.eventually (gt_mem_nhds hε)
  have h2 := hu.eventually (lt_mem_nhds (show c - ε < c by linarith))
  obtain ⟨i, hi, hValueNeZero_36, h2i⟩ := (hS.and (h1.and h2)).exists
  exact ⟨S i, hi.1, hValueNeZero_36, h2i.trans_le hi.2⟩

theorem bddAboveGtMul (a : ℝ) : BddAbove ((fun S => d S - a * val S) '' P) := by
  obtain ⟨C, hC⟩ := hd.bdd
  refine ⟨C + |a| * totalRank L, ?_⟩
  rintro _ ⟨S, hS, rfl⟩
  show d S - a * val S ≤ _
  nlinarith [hC S hS, neg_le_abs a, abs_nonneg a, CompleteRankLattice.padicValRatNonneg S, CompleteRankLattice.leTopOrdNonnegLe S]

private theorem mulGt_74 (a : ℝ) : ((fun S => d S - a * val S) '' (P : Set L)).Nonempty :=
  ⟨_, ⊥, hd.bot_mem, rfl⟩

theorem mulBoundInProof_172 (a : ℝ) {S : L} (hS : S ∈ P) : d S - a * val S ≤ matrixGtUpperBounds P d a :=
  le_csSup (hd.bddAboveGtMul a) ⟨S, hS, rfl⟩

private theorem mulBoundInProof_451 {a : ℝ} {S : L} (hS : IioCondition P d a S) :
    matrixGtUpperBounds P d a ≤ d S - a * val S :=
  csSup_le (mulGt_74 hd a) (by rintro _ ⟨U, hU, rfl⟩; exact hS.2 U hU)

theorem genEqAeval (a : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ S ∈ P, matrixGtUpperBounds P d a - ε < d S - a * val S := by
  obtain ⟨_, ⟨S, hS, rfl⟩, h⟩ :=
    exists_lt_of_lt_csSup (mulGt_74 hd a) (show matrixGtUpperBounds P d a - ε < matrixGtUpperBounds P d a by linarith)
  exact ⟨S, hS, h⟩

theorem antitoneInProof_12 : Antitone (matrixGtUpperBounds P d) := fun a b hab ↦
  csSup_le (mulGt_74 hd b) <| by
    rintro _ ⟨S, hS, rfl⟩
    show d S - b * val S ≤ _
    linarith [hd.mulBoundInProof_172 a hS, mul_le_mul_of_nonneg_right hab (CompleteRankLattice.padicValRatNonneg S)]

theorem valuationEqOne_71 {a r : ℝ} (h : HasDerivAt (matrixGtUpperBounds P d) (-r) a) {η : ℝ} (hη : 0 < η) :
    ∃ ε > 0, ∀ S ∈ P, matrixGtUpperBounds P d a - ε < d S - a * val S → |val S - r| ≤ η := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero] at h
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (h.def (half_pos hη))
  have ht : 0 < δ / 2 := half_pos hδ
  have e1 := hball (y := δ / 2) (by rw [Real.dist_0_eq_abs, abs_of_pos ht]; linarith)
  have e2 := hball (y := -(δ / 2)) (by rw [Real.dist_0_eq_abs, abs_neg, abs_of_pos ht]; linarith)
  simp only [Real.norm_eq_abs, smul_eq_mul, abs_neg, abs_of_pos ht] at e1 e2
  refine ⟨η / 2 * (δ / 2), by positivity, fun S hS hSn => abs_le.2 ⟨?_, ?_⟩⟩ <;>
    nlinarith [hd.mulBoundInProof_172 (a + δ / 2) hS, hd.mulBoundInProof_172 (a + -(δ / 2)) hS, (abs_le.1 e1).2,
      (abs_le.1 e2).2]

theorem mulBoundInProof_54 {a : ℝ} (h : DifferentiableAt ℝ (matrixGtUpperBounds P d) a) {η : ℝ} (hη : 0 < η) :
    ∃ ε > 0, ∀ S ∈ P, ∀ T ∈ P, matrixGtUpperBounds P d a - ε < d S - a * val S →
      matrixGtUpperBounds P d a - ε < d T - a * val T → rankDistance S T < η := by
  obtain ⟨ε, hε, hvImpl⟩ := hd.valuationEqOne_71 (a := a) (r := -deriv (matrixGtUpperBounds P d) a)
    (by simpa using h.hasDerivAt) (η := η / 3) (by positivity)
  refine ⟨ε / 2, half_pos hε, fun S hS T hT hSn hTn => ?_⟩
  have hu := P.sup_mem hS hT
  have hi := P.inf_mem hS hT
  have hm : a * val (S ⊔ T) + a * val (S ⊓ T) = a * val S + a * val T := by
    rw [← mul_add, ← mul_add, RealValuedLattice.val_sup_add_val_inf]
  have valuationIff_5 := abs_le.1 (hvImpl _ hu (by linarith [hd.mulBoundInProof_172 a hi, hd.sup S hS T hT]))
  have idealInProof_6 := abs_le.1 (hvImpl _ hi (by linarith [hd.mulBoundInProof_172 a hu, hd.sup S hS T hT]))
  show val (S ⊔ T) - val (S ⊓ T) < η
  linarith [valuationIff_5.1, valuationIff_5.2, idealInProof_6.1, idealInProof_6.2]

theorem existsOneDivPosOfNatTendstoOneDivAdd {a : ℝ} (h : DifferentiableAt ℝ (matrixGtUpperBounds P d) a) : ∃ S, IioCondition P d a S := by
  have hex : ∀ n : ℕ, ∃ S ∈ P, matrixGtUpperBounds P d a - 1 / ((n : ℝ) + 1) < d S - a * val S :=
    fun n => hd.genEqAeval a (by positivity)
  choose S hSP hSn using hex
  have hc : ∀ ε > 0, ∃ k, ∀ m ≥ k, ∀ n ≥ k, rankDistance (S m) (S n) < ε := by
    intro η hη
    obtain ⟨ε, hε, valuationAlgebraMap_5⟩ := hd.mulBoundInProof_54 h hη
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    refine ⟨k, fun m hm n hn => valuationAlgebraMap_5 _ (hSP m) _ (hSP n) ?_ ?_⟩
    · linarith [hSn m, Nat.one_div_le_one_div (α := ℝ) hm]
    · linarith [hSn n, Nat.one_div_le_one_div (α := ℝ) hn]
  obtain ⟨T, hT⟩ := RealValuedLattice.existsLimSig S hc
  have hvalImpl : Tendsto (fun n => val (S n)) atTop (𝓝 (val T)) := tendsto_iff_dist_tendsto_zero.2
    (squeeze_zero (fun _ => dist_nonneg) (fun n => RealValuedLattice.subBound (S n) T) hT)
  obtain ⟨hEqInProof_38, argumentInProof⟩ := hd.andLimMem (.of_forall fun n => ⟨hSP n, by linarith [hSn n]⟩) hT
    (((tendsto_const_nhds (x := matrixGtUpperBounds P d a)).sub tendsto_one_div_add_atTop_nhds_zero_nat).add
      (hvalImpl.const_mul a))
  exact ⟨T, hEqInProof_38, fun U hU => by linarith [hd.mulBoundInProof_172 a hU]⟩

theorem denseInProof_12 : Dense {a | ∃ S, IioCondition P d a S} := by
  have hmono : Monotone fun a => -matrixGtUpperBounds P d a := fun a b hab => neg_le_neg (hd.antitoneInProof_12 hab)
  refine Dense.mono ?_ (Measure.dense_of_ae (μ := volume) hmono.ae_differentiableAt)
  exact fun a ha => hd.existsOneDivPosOfNatTendstoOneDivAdd (by simpa using ha.neg)

theorem iioMembership {G : Set ℝ} (hG : Dense G) {m : ℝ → L} (hm : ∀ b ∈ G, IioCondition P d b (m b))
    (a : ℝ) : IioCondition P d a (⨅ b ∈ G ∩ Iio a, m b) := by
  have hNeInProof : Nonempty {b // b ∈ G ∩ Iio a} := by
    obtain ⟨b, hb, hb'⟩ := hG.exists_between (show a - 1 < a by linarith)
    exact ⟨⟨b, hb, hb'.2⟩⟩
  have hanti : Antitone fun i : {b // b ∈ G ∩ Iio a} => m i.1 := by
    intro i j hij
    rcases hij.lt_or_eq with hlt | rfl
    exacts [IioCondition.le hd.sup (show (i : ℝ) < j from hlt) (hm _ i.2.1) (hm _ j.2.1), le_rfl]
  rw [iInf_subtype']
  have hcoe : Tendsto (fun i : {b // b ∈ G ∩ Iio a} => (i : ℝ)) atTop (𝓝 a) := by
    refine tendsto_order.2
      ⟨fun x hx => ?_, fun x hx => Eventually.of_forall fun i => i.2.2.trans hx⟩
    obtain ⟨b, hb, hb'⟩ := hG.exists_between hx
    exact (eventually_ge_atTop (⟨b, hb, hb'.2⟩ : {b // b ∈ G ∩ Iio a})).mono
      fun i hi => hb'.1.trans_le (Subtype.coe_le_coe.2 hi)
  have hvalImpl := CompleteRankLattice.tendstoGtAtTop_6 hanti
  have hd1Impl : Tendsto (fun i : {b // b ∈ G ∩ Iio a} =>
      rankDistance (m i.1) (⨅ j : {b // b ∈ G ∩ Iio a}, m j.1)) atTop (𝓝 0) :=
    (sub_self (val (⨅ j : {b // b ∈ G ∩ Iio a}, m j.1)) ▸ hvalImpl.sub_const _).congr
    fun i => by rw [RealValuedLattice.supCommInfCommEq, RealValuedLattice.subIdentity_3 (iInf_le _ i)]
  obtain ⟨hEqInProof_38, argumentInProof⟩ := hd.andLimMem (.of_forall fun i => ⟨(hm _ i.2.1).1, by
    linarith [mulBoundInProof_451 hd (hm _ i.2.1), hd.antitoneInProof_12 (le_of_lt i.2.2)]⟩) hd1Impl
    ((tendsto_const_nhds (x := matrixGtUpperBounds P d a)).add (hcoe.mul hvalImpl))
  exact ⟨hEqInProof_38, fun U hU => by linarith [hd.mulBoundInProof_172 a hU]⟩

theorem evalEqTotalDegree : ∃ s : ℝ → L, Antitone s ∧ (∀ a, s a = ⨅ b ∈ Iio a, s b) ∧
    ⨆ a, s a = ⊤ ∧ ⨅ a, s a = ⊥ ∧ ∀ a, IioCondition P d a (s a) := by
  have hG := hd.denseInProof_12
  have hex : ∀ b ∈ {a | ∃ S, IioCondition P d a S}, ∃ S, IioCondition P d b S := fun b hb => hb
  choose! m hm using hex
  obtain ⟨s, hs⟩ : ∃ s : ℝ → L, ∀ a, s a = ⨅ b ∈ {a | ∃ S, IioCondition P d a S} ∩ Iio a, m b :=
    ⟨_, fun _ => rfl⟩
  have hmax : ∀ a, IioCondition P d a (s a) := fun a => by rw [hs]; exact hd.iioMembership hG hm a
  have hanti : Antitone s := by
    intro a a' h
    rw [hs, hs]
    exact le_iInf₂ fun b hb => iInf₂_le b ⟨hb.1, hb.2.trans_le h⟩
  obtain ⟨C, hC⟩ := hd.bdd
  refine ⟨s, hanti, fun a => le_antisymm (le_iInf₂ fun b hb => hanti (le_of_lt hb)) ?_, ?_, ?_,
    hmax⟩
  · conv_rhs => rw [hs a]
    refine le_iInf₂ fun c hc => ?_
    obtain ⟨b, hcb, hba⟩ := exists_between hc.2
    calc ⨅ b ∈ Iio a, s b ≤ s b := iInf₂_le b hba
      _ ≤ m c := by rw [hs b]; exact iInf₂_le c ⟨hc.1, hcb⟩
  · apply CompleteRankLattice.aEqTop
    show val (⊤ : L) ≤ _
    refine sub_nonpos.1 (xNonpos_2 (C := C - d ⊤) fun n => ?_)
    have h4 := mul_le_mul_of_nonneg_left (RealValuedLattice.strictMonotoneLe (le_iSup s (-(n : ℝ)))) n.cast_nonneg
    linarith [(hmax (-n)).2 ⊤ hd.top_mem, hC _ (hmax (-n)).1]
  · apply CompleteRankLattice.aEqBot
    refine xNonpos_2 (C := C) fun n => ?_
    have h1 := (hmax n).2 ⊥ hd.bot_mem
    rw [hd.bot, CompleteRankLattice.val_bot] at h1
    have h4 := mul_le_mul_of_nonneg_left (RealValuedLattice.strictMonotoneLe (iInf_le s (n : ℝ))) n.cast_nonneg
    linarith [hC _ (hmax n).1]

end SublatticeBotMemTopMemIioData
end ValBotLintegralLiminfLeTheory
end ArithmeticProofFramework
