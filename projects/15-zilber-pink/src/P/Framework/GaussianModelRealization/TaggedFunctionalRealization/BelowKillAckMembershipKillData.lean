module

public import P.Framework.GaussianModelRealization.TaggedFunctionalRealization.GaussianRealReal
import P.Framework.GaussianModelRealization.TaggedFunctionalRealization.EtaleCoordinates
import P.Framework.GaussianModelRealization.TaggedFunctionalRealization.TendstoGt

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace ArithmeticProofFramework.FlatRealization
open ProbabilityTheory MeasureTheory
variable {C R J : Type}

def EuclideanSpaceInnerCondition (r : CardMonoCondition C R) (pc : J → ℝ → C) (pr : J → ℝ → R) (G : J → J → ℝ) : Prop :=
  ∃ (q : ℕ) (ξ : J → EuclideanSpace ℝ (Fin q))
    (r' : CardMonoCondition (EuclideanSpace ℝ (Fin q)) (EuclideanSpace ℝ (Fin q))),
    TagMatrixIccData r' ∧ (∀ j j', inner ℝ (ξ j) (ξ j') = G j j') ∧
    ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → J × ℝ≥0 × ℝ) (a : ι → J × ℝ≥0 × ℝ)
      (m : Matrix κ ι ℚ),
      r.N (fun k => ⟨pr (b k).1 (b k).2.1, (b k).2.2⟩)
        (fun i => ⟨pc (a i).1 (a i).2.1, (a i).2.2⟩) m =
      r'.N (fun k => ⟨((b k).2.1 : ℝ) • ξ (b k).1, (b k).2.2⟩)
        (fun i => ⟨((a i).2.1 : ℝ) • ξ (a i).1, (a i).2.2⟩) m

structure BelowKillAckMembershipKillData (r : CardMonoCondition C R) (c₀ : C) (pr : ℝ → R) (σ b : ℝ) (u : C) : Prop where
  below : r.TagMatrixCondition u c₀
  kill : ∀ y ≥ (0 : ℝ), r.ackMembership ⟨pr y, 0⟩ ⟨u, 0⟩ ≤ Real.exp (-(y * b))
  mass : gaussianRealReal_2 σ b ≤ r.ackMembership ⟨pr 0, 0⟩ ⟨u, 0⟩

structure BelowKillAckMembershipKillData_2 (r : CardMonoCondition C R) (r₀ : R) (pc : ℝ → C) (σ b : ℝ) (τ : R) : Prop where
  below : r.TagMatrixCondition_2 τ r₀
  kill : ∀ y ≥ (0 : ℝ), r.ackMembership ⟨τ, 0⟩ ⟨pc y, 0⟩ ≤ Real.exp (y * b)
  mass : 1 - gaussianRealReal_2 σ b ≤ r.ackMembership ⟨τ, 0⟩ ⟨pc 0, 0⟩

namespace EuclideanSpaceInnerCondition
variable {r : CardMonoCondition C R} {pc : J → ℝ → C} {pr : J → ℝ → R} {G : J → J → ℝ} (h : EuclideanSpaceInnerCondition r pc pr G)
  {c₀ : C} {r₀ : R} (hc : ∀ j, pc j 0 = c₀) (hr : ∀ j, pr j 0 = r₀) (ρ : PreorderSubMonotoneTagData r)
include h hc hr

private theorem exists_etaleChart : ∃ (q : ℕ) (ξ : J → EuclideanSpace ℝ (Fin q)) (r' : CardMonoCondition _ _),
    TagIioAeEqIicTheory.EtaleCoordinates r pc pr c₀ r₀ r' ξ ∧ (∀ j j', inner ℝ (ξ j) (ξ j') = G j j') ∧
      (∀ j, ‖ξ j‖ ^ 2 = G j j) ∧ ∀ j, ‖ξ j‖ = √(G j j) := by
  obtain ⟨q, ξ, r', hf, hG, hN⟩ := h
  have hn : ∀ j, ‖ξ j‖ ^ 2 = G j j := fun j => by rw [← hG, real_inner_self_eq_norm_sq]
  refine ⟨q, ξ, r', ⟨hf, hc, hr, fun b a m => hN (fun k => ((b k).c.1, (b k).c.2, (b k).h))
    (fun i => ((a i).c.1, (a i).c.2, (a i).h)) m⟩, hG, hn, fun j => ?_⟩
  rw [← hn, Real.sqrt_sq (norm_nonneg _)]

theorem ackMembershipEqExp (j : J) {y : ℝ} (hy : 0 ≤ y) (c d : ℝ) :
    r.ackMembership ⟨r₀, d⟩ ⟨pc j y, c⟩ = Real.exp (c - d + y ^ 2 * G j j / 2) := by
  obtain ⟨q, ξ, r', hC, -, hn, -⟩ := exists_etaleChart h hc hr
  rw [← hr j, hC.ackMembershipEqExp j j hy le_rfl, zero_smul, sub_zero, norm_smul, mul_pow, hn,
    Real.norm_eq_abs, sq_abs]

theorem relEqENNReal_8 (j : J) (c b : ℝ) : ρ.M.rel (ρ.aevalEqRange ⟨r₀, 0⟩ (pc j) c b) (ρ.K ⟨r₀, 0⟩) =
    ENNReal.ofReal (Real.exp c * gaussianRealReal_2 √(G j j) b) := by
  obtain ⟨q, ξ, r', hC, -, -, hs⟩ := exists_etaleChart h hc hr
  rw [hC.relEqENNReal_8, hs]

theorem relEqENNReal_10 (j j' : J) {p q s : ℝ} (hp : p ^ 2 = G j j) (hq : p * q = G j j')
    (hs : q ^ 2 + s ^ 2 = G j' j') (a b : ℝ) :
    ρ.M.rel (ρ.aevalEqRange ⟨r₀, 0⟩ (pc j) 0 a ⊓ ρ.aevalEqRange ⟨r₀, 0⟩ (pc j') 0 b) (ρ.K ⟨r₀, 0⟩) =
      ENNReal.ofReal (bivariateGaussianTail p q s a b) := by
  obtain ⟨n, ξ, r', hC, hG, hn, -⟩ := exists_etaleChart h hc hr
  exact hC.relEqENNReal_10 ρ j j' (by rw [hn, hp]) (by rw [hG, hq]) (by rw [hn, hs]) a b

theorem matrixEqMul_13 (j : J) {y : ℝ} (hy : 0 ≤ y) (β β' : ℝ) :
    r.matrixInProof_112 (fun _ : Unit => ⟨r₀, 0⟩) (fun o : Bool => if o then ⟨pc j y, β⟩ else ⟨c₀, β'⟩) =
      expMax (y * √(G j j)) β β' := by
  obtain ⟨q, ξ, r', hC, -, -, hs⟩ := exists_etaleChart h hc hr
  rw [hC.matrixEqMul_13 j hy, norm_smul, Real.norm_eq_abs, abs_of_nonneg hy, hs]

theorem matrixEqMul_16 (j : J) {y : ℝ} (hy : 0 ≤ y) (β β' : ℝ) :
    r.matrixInProof_112 (fun o : Bool => if o then ⟨pr j y, -β⟩ else ⟨r₀, -β'⟩) (fun _ : Unit => ⟨c₀, 0⟩) =
      expMax (y * √(G j j)) β β' := by
  obtain ⟨q, ξ, r', hC, -, -, hs⟩ := exists_etaleChart h hc hr
  rw [hC.matrixEqMul_16 j hy, norm_smul, Real.norm_eq_abs, abs_of_nonneg hy, hs]

theorem ackMembershipEqExp_3 (j : J) {y : ℝ} (hy : 0 ≤ y) (c d : ℝ) :
    r.ackMembership ⟨pr j y, d⟩ ⟨c₀, c⟩ = Real.exp (c - d + y ^ 2 * G j j / 2) := by
  obtain ⟨q, ξ, r', hC, -, hn, -⟩ := exists_etaleChart h hc hr
  rw [← hc j, hC.ackMembershipEqExp j j le_rfl hy, zero_smul, zero_sub, norm_neg, norm_smul, mul_pow, hn,
    Real.norm_eq_abs, sq_abs]

theorem relBound_25 (j : J) {y : ℝ} (hy : 0 < y) (c : ℝ) {ε : ℝ≥0∞} (hε : 0 < ε) : ∃ B : Finset ℝ,
    ρ.M.rel (ρ.U ⟨pc j y, c⟩) ((B.sup fun b => ρ.aevalEqRange ⟨r₀, 0⟩ (pc j) (c + y * b) b) ⊔ ρ.K ⟨r₀, 0⟩)
      ≤ ε := by
  obtain ⟨q, ξ, r', hC, -⟩ := exists_etaleChart h hc hr
  exact hC.relBound_25 ρ j hy c hε

omit h hc hr in
private theorem leSupRightLe_5 (j : J) (c b : ℝ) : ρ.K ⟨r₀, 0⟩ ≤ ρ.aevalEqRange ⟨r₀, 0⟩ (pc j) c b :=
  (PreorderSubMonotoneTagData.isGLBEqMul ρ _ _ c b).2 <| by rintro _ ⟨y, -, rfl⟩; exact le_sup_right

private theorem chartExistsEtaleChartLe (hs : r.LocSubmoduleCondition_2) (j : J) {b : ℝ} {u : C} (below : r.TagMatrixCondition u c₀)
    (kill : ∀ y ≥ (0 : ℝ), r.ackMembership ⟨pr j y, 0⟩ ⟨u, 0⟩ ≤ Real.exp (-(y * b))) (c : ℝ) :
    ρ.U ⟨u, c⟩ ≤ ρ.aevalEqRange ⟨r₀, 0⟩ (pc j) c b := by
  obtain ⟨q, ξ, r', hC, -⟩ := exists_etaleChart h hc hr
  refine (PreorderSubMonotoneTagData.isGLBIdentity ρ hs _ _ c b).2 ?_
  rintro _ ⟨b'', hbImpl, rfl⟩
  obtain ⟨b', h1, h2⟩ := exists_between hbImpl
  have hK : ρ.M.CondSuccCondition atTop (fun _ : ℝ => ρ.U ⟨u, c⟩) fun y => ρ.K ⟨pr j y, -(y * b')⟩ :=
    TagIioAeEqIicTheory.atTopGt_2 ρ (c := c) (sub_pos.2 h2) fun y hy => by
      rw [TagIioAeEqIicTheory.ackMembershipEqExp_2 hs]
      exact (mul_le_mul_of_nonneg_left (kill y hy) (Real.exp_pos _).le).trans_eq
        (by rw [← Real.exp_add]; ring_nf)
  have hU : ∀ y : ℝ, ρ.U ⟨u, c⟩ ≤ ρ.U ⟨c₀, c⟩ ⊔ ρ.K ⟨r₀, 0⟩ ⊓ ρ.K ⟨pr j y, -(y * b')⟩ := fun y =>
    (PreorderSubMonotoneTagData.lowBound_2 ρ below c fun o : Bool =>
      if o then (⟨r₀, 0⟩ : Tag R) else ⟨pr j y, -(y * b')⟩).trans <| sup_le_sup_left (by
        rw [PreorderSubMonotoneTagData.low.eq_1]
        exact le_inf (Finset.inf_le (mem_univ true)) (Finset.inf_le (mem_univ false))) _
  exact CompleteMeasuredSubmoduleSystem.eRealLeDeg ρ.M (l := atTop) <|
    ((MeasuredSubmoduleSystem.CondSuccCondition.lamInProof_2 (Eventually.of_forall hU)).infIdemGt hK).trans <|
      (MeasuredSubmoduleSystem.CondSuccCondition.lamInProof_2 (Eventually.of_forall fun _ => TagIioAeEqIicTheory.supCommSupInfAssocOfLeLe)).trans
        (hC.atTopGt_4 ρ j c h1)

theorem supLeBelowEq (hs : r.LocSubmoduleCondition_2) (j : J) (hj : 0 < G j j) {b : ℝ} {u : C}
    (hu : BelowKillAckMembershipKillData r c₀ (pr j) √(G j j) b u) (c : ℝ) :
    ρ.U ⟨u, c⟩ ⊔ ρ.K ⟨r₀, 0⟩ = ρ.aevalEqRange ⟨r₀, 0⟩ (pc j) c b := by
  have hX : ρ.U ⟨u, c⟩ ⊔ ρ.K ⟨r₀, 0⟩ ≤ ρ.aevalEqRange ⟨r₀, 0⟩ (pc j) c b :=
    sup_le (chartExistsEtaleChartLe h hc hr ρ hs j hu.below hu.kill c) (leSupRightLe_5 ρ j c b)
  refine le_antisymm hX (CompleteMeasuredSubmoduleSystem.strict _ ?_)
  have hlowImpl : ρ.M.rel (ρ.aevalEqRange ⟨r₀, 0⟩ (pc j) c b) (ρ.K ⟨r₀, 0⟩) ≤
      ρ.M.rel (ρ.U ⟨u, c⟩ ⊔ ρ.K ⟨r₀, 0⟩) (ρ.K ⟨r₀, 0⟩) := by
    refine (relEqENNReal_8 h hc hr ρ j c b).le.trans
      ((?_ : _ ≤ ρ.M.rel (ρ.U ⟨u, c⟩) _).trans (ρ.M.relBound_11 le_sup_left le_rfl))
    rw [PreorderSubMonotoneTagData.relEqENNReal_3, TagIioAeEqIicTheory.ackMembershipEqExp_2 hs, sub_zero, ← hr j]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hu.mass (Real.exp_pos c).le)
  rw [ρ.M.rel_add le_sup_right hX] at hlowImpl
  exact le_zero_iff.1 ((ENNReal.add_le_add_iff_right (ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    ((ρ.M.relBound_11 hX le_rfl).trans (relEqENNReal_8 h hc hr ρ j c b).le))).1 (by rwa [zero_add]))

omit h hr in
private theorem rootIffPlainLe (hs : r.LocSubmoduleCondition_2) (j : J) {b b' : ℝ} (hb : b < b') {τ : R}
    (below : r.TagMatrixCondition_2 τ r₀)
    (kill : ∀ y ≥ (0 : ℝ), r.ackMembership ⟨τ, 0⟩ ⟨pc j y, 0⟩ ≤ Real.exp (y * b)) (c : ℝ) :
    ρ.aevalEqRange ⟨r₀, 0⟩ (pc j) c b' ≤ ρ.U ⟨c₀, c⟩ ⊓ ρ.K ⟨τ, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩ := by
  have h0 : ρ.aevalEqRange ⟨r₀, 0⟩ (pc j) c b' ≤ ρ.U ⟨c₀, c⟩ ⊔ ρ.K ⟨r₀, 0⟩ := by
    simpa [hc] using (PreorderSubMonotoneTagData.isGLBEqMul ρ ⟨r₀, 0⟩ (pc j) c b').1 ⟨0, le_rfl, rfl⟩
  have hK : ρ.M.CondSuccCondition atTop (fun y : ℝ => ρ.U ⟨pc j y, c - y * b'⟩) fun _ => ρ.K ⟨τ, 0⟩ :=
    TagIioAeEqIicTheory.atTopGt_2 ρ (c := c) (sub_pos.2 hb) fun y hy => by
      rw [TagIioAeEqIicTheory.ackMembershipEqExp_2 hs, sub_zero]
      exact (mul_le_mul_of_nonneg_left (kill y hy) (Real.exp_pos _).le).trans_eq
        (by rw [← Real.exp_add]; ring_nf)
  have hX : ρ.M.CondSuccCondition atTop (fun _ : ℝ => ρ.aevalEqRange ⟨r₀, 0⟩ (pc j) c b')
      fun y => ρ.U ⟨pc j y, c - y * b'⟩ ⊓ ρ.K ⟨τ, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩ :=
    (((MeasuredSubmoduleSystem.CondSuccCondition.lamInProof_2 (Eventually.of_forall fun _ => le_rfl)).infIdemGt hK).submoduleEqTop
    (MeasuredSubmoduleSystem.CondSuccCondition.lamInProof_2 (Eventually.of_forall fun _ => le_rfl))).mono
    ((eventually_ge_atTop 0).mono fun y hy => (PreorderSubMonotoneTagData.isGLBEqMul ρ _ _ c b').1 ⟨y, hy, rfl⟩)
    (Eventually.of_forall fun _ => le_rfl)
  have htrImpl : ∀ y : ℝ, ρ.K ⟨r₀, 0⟩ ⊓ (ρ.U ⟨c₀, c⟩ ⊔ ρ.U ⟨pc j y, c - y * b'⟩) ≤ ρ.K ⟨τ, 0⟩ := by
    intro y
    refine (inf_le_inf_left _ (sup_le ?_ ?_)).trans (PreorderSubMonotoneTagData.tagIsGLBLe ρ below 0 fun o : Bool =>
      if o then (⟨c₀, c⟩ : Tag C) else ⟨pc j y, c - y * b'⟩)
    all_goals rw [PreorderSubMonotoneTagData.high.eq_1]
    exacts [Finset.le_sup_of_le (Finset.mem_univ true) le_rfl,
      Finset.le_sup_of_le (Finset.mem_univ false) le_rfl]
  exact CompleteMeasuredSubmoduleSystem.eRealLeDeg ρ.M (l := atTop) <|
    ((MeasuredSubmoduleSystem.CondSuccCondition.lamInProof_2 (Eventually.of_forall fun _ => h0)).infIdemGt hX).trans
      (MeasuredSubmoduleSystem.CondSuccCondition.lamInProof_2 (Eventually.of_forall fun y => TagIioAeEqIicTheory.infCommSupCommLe (htrImpl y)))

private theorem limTendstoGtGt (j : J) (hj : 0 < G j j) {c b : ℝ} {Y : ρ.Sub Unit}
    (above : ∀ b' > b, ρ.aevalEqRange ⟨r₀, 0⟩ (pc j) c b' ≤ Y)
    (len : ρ.M.rel Y (ρ.K ⟨r₀, 0⟩) ≤ ENNReal.ofReal (Real.exp c * gaussianRealReal_2 √(G j j) b)) :
    ρ.M.CondSuccCondition (𝓝[>] b) (fun _ => Y) fun b' => ρ.aevalEqRange ⟨r₀, 0⟩ (pc j) c b' := by
  have ht : Tendsto (fun b' => Real.exp c * gaussianRealReal_2 √(G j j) b - Real.exp c * gaussianRealReal_2 √(G j j) b')
      (𝓝[>] b) (𝓝 0) := by
    have := (tendsto_const_nhds (x := Real.exp c * gaussianRealReal_2 √(G j j) b)).sub
      ((TagIioAeEqIicTheory.tendstoGt_19 (Real.sqrt_pos.2 hj) b).const_mul (Real.exp c))
    rwa [sub_self] at this
  refine MeasuredSubmoduleSystem.CondSuccCondition.tendstoOfTendstoOfTendstoOfLeOfLe (by simpa using ENNReal.tendsto_ofReal ht) ?_
  filter_upwards [self_mem_nhdsWithin] with b' hb'
  exact TagIioAeEqIicTheory.relLeENNReal_5 ρ.M.toMeasuredSubmoduleSystem (leSupRightLe_5 ρ j c b') (above b' hb') len
    (mul_nonneg (Real.exp_pos c).le (TagIioAeEqIicTheory.valueNonneg_139 _ _)) (relEqENNReal_8 h hc hr ρ j c b')

theorem aboveBelowEq (hs : r.LocSubmoduleCondition_2) (j : J) (hj : 0 < G j j) {b : ℝ} {τ : R}
    (hτ : BelowKillAckMembershipKillData_2 r r₀ (pc j) √(G j j) b τ) (c : ℝ) :
    ρ.U ⟨c₀, c⟩ ⊓ ρ.K ⟨τ, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩ = ρ.aevalEqRange ⟨r₀, 0⟩ (pc j) c b := by
  have hab := fun b' (hb' : b < b') => rootIffPlainLe hc ρ hs j hb' hτ.below hτ.kill c
  have hcb := fun b' (hb' : b < b') => PreorderSubMonotoneTagData.univInProof_2 ρ ⟨r₀, 0⟩ (pc j) (c := c) le_rfl hb'.le
  have htrImpl : ρ.K ⟨r₀, 0⟩ ⊓ ρ.U ⟨c₀, c⟩ ≤ ρ.K ⟨τ, 0⟩ := by
    simpa [PreorderSubMonotoneTagData.high.eq_1] using
      PreorderSubMonotoneTagData.tagIsGLBLe ρ hτ.below 0 fun _ : Unit => (⟨c₀, c⟩ : Tag C)
  have e := TagIioAeEqIicTheory.relIdentity_53 ρ.M.toMeasuredSubmoduleSystem htrImpl
  have h1 : r.ackMembership ⟨r₀, 0⟩ ⟨c₀, c⟩ = Real.exp c := by simpa [hc] using ackMembershipEqExp h hc hr j le_rfl c 0
  have h2 : ENNReal.ofReal (Real.exp c * (1 - gaussianRealReal_2 √(G j j) b)) ≤
      ρ.M.rel (ρ.U ⟨c₀, c⟩) (ρ.K ⟨τ, 0⟩) := by
    rw [PreorderSubMonotoneTagData.relEqENNReal_3, TagIioAeEqIicTheory.ackMembershipEqExp_2 hs, sub_zero, ← hc j]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hτ.mass (Real.exp_pos c).le)
  rw [PreorderSubMonotoneTagData.relEqENNReal_3, h1] at e
  refine le_antisymm (CompleteMeasuredSubmoduleSystem.eRealLeDeg ρ.M ((limTendstoGtGt h hc hr ρ j hj hab ?_).mono
    (Eventually.of_forall fun _ => le_rfl) ?_)) (CompleteMeasuredSubmoduleSystem.eRealLeDeg ρ.M
    ((limTendstoGtGt h hc hr ρ j hj hcb (relEqENNReal_8 h hc hr ρ j c b).le).mono
    (Eventually.of_forall fun _ => le_rfl) ?_))
  · refine ((MeasuredSubmoduleSystem.relBound_48 ρ.M.toMeasuredSubmoduleSystem (sup_comm _ _).le le_rfl).trans ?_).trans
      (ENNReal.le_sub_of_add_le_left ENNReal.ofReal_ne_top ((add_le_add h2 le_rfl).trans e.ge)
        |>.trans (tsub_le_iff_right.2 ?_))
    · rw [MeasuredSubmoduleSystem.relEqZero_2, zero_add]; exact MeasuredSubmoduleSystem.relBound_11 _ inf_le_right le_rfl
    · exact (ENNReal.ofReal_add_le).trans_eq' (by congr 1; ring)
  all_goals filter_upwards [self_mem_nhdsWithin] with b' hb'
  exacts [hcb b' hb', hab b' hb']

end EuclideanSpaceInnerCondition
end ArithmeticProofFramework.FlatRealization
