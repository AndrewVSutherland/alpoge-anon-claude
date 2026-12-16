module

public import P.Framework.GaussianModelRealization.PartitionPaths.AIdentity

@[expose] public section

open Filter Topology
noncomputable section
namespace ArithmeticProofFramework
open IsCompleteCAT0
namespace CastRingHomSeparableCondition

structure MetricSpaceBddBddAboveFixData {F X : Type} [MetricSpace X] (𝓕 : Set F) (π : F → X) (Λ ε : ℝ) (Ψ : F → ℝ) :
    Prop where
  bdd : BddAbove (Ψ '' 𝓕)
  mid : ∀ y ∈ 𝓕, ∀ z ∈ 𝓕, ∃ u ∈ 𝓕, (Ψ y + Ψ z) / 2 + Λ * dist (π y) (π z) ^ 2 / 8 - ε ≤ Ψ u

structure MetricSpaceMemElimFixData {F X : Type} [MetricSpace X] (𝓕 : Set F) (π : F → X) (Λ ε : ℝ) (Ψ : F → ℝ)
    (y : F) : Prop where
  mem : y ∈ 𝓕
  le : ∀ z ∈ 𝓕, Ψ z ≤ Ψ y + ε
  elimInProof_3 : ∀ z ∈ 𝓕, Ψ z ≤ Ψ y + 4 * ε - Λ * dist (π y) (π z) ^ 2 / 4

section Metric
variable {F X : Type} [MetricSpace X] {𝓕 : Set F} {π : F → X} {Λ ε a : ℝ} {Ψ toAffinePoint_50 : F → ℝ} {y y' : F}

theorem MetricSpaceBddBddAboveFixData.existsExistsLtOfLtCsSupImage (h : MetricSpaceBddBddAboveFixData 𝓕 π Λ ε Ψ) (ne : 𝓕.Nonempty) (hε : 0 < ε) :
    ∃ y, MetricSpaceMemElimFixData 𝓕 π Λ ε Ψ y := by
  have top : ∀ z ∈ 𝓕, Ψ z ≤ sSup (Ψ '' 𝓕) := fun z hz => le_csSup h.bdd ⟨z, hz, rfl⟩
  obtain ⟨_, ⟨y, hy, rfl⟩, factorialBound⟩ :=
    exists_lt_of_lt_csSup (ne.image Ψ) (sub_lt_self (sSup (Ψ '' 𝓕)) hε)
  refine ⟨y, hy, fun z hz => by linarith [top z hz], fun z hz => ?_⟩
  obtain ⟨u, hu, hmid⟩ := h.mid y hy z hz
  linarith [top u hu]

theorem MetricSpaceMemElimFixData.distLeMul_63 (h : MetricSpaceMemElimFixData 𝓕 π Λ ε Ψ y) (hΛ : 0 < Λ) {z : F} (hz : z ∈ 𝓕)
    (e : Ψ z = Ψ y) : dist (π y) (π z) ≤ 4 * √(ε / Λ) := by
  have sq : (dist (π y) (π z) / 4) ^ 2 ≤ ε / Λ := by
    rw [le_div_iff₀ hΛ]
    nlinarith [h.elimInProof_3 z hz]
  linarith [(le_abs_self _).trans (Real.abs_le_sqrt sq)]

theorem MetricSpaceMemElimFixData.filterLeDist (h : MetricSpaceMemElimFixData 𝓕 π Λ ε Ψ y) (h' : MetricSpaceMemElimFixData 𝓕 π Λ ε toAffinePoint_50 y') (hΛ : 0 < Λ)
    (hε : 0 ≤ ε) (ha : 0 ≤ a) (evalBoundInProof : (Ψ y - toAffinePoint_50 y) - (Ψ y' - toAffinePoint_50 y') ≤ a * dist (π y) (π y')) :
    dist (π y) (π y') ≤ 2 * a / Λ + 4 * √(ε / Λ) := by
  have s1 := h.elimInProof_3 y' h'.mem
  have s2 := h'.elimInProof_3 y h.mem
  rw [dist_comm (π y')] at s2
  have hr := Real.sq_sqrt (div_nonneg hε hΛ.le)
  have tendstoGtAtTop := Real.sqrt_nonneg (ε / Λ)
  generalize dist (π y) (π y') = d at *
  generalize √(ε / Λ) = r at *
  have key : Λ * d ^ 2 ≤ 2 * a * d + 16 * (Λ * r ^ 2) := by
    rw [hr, mul_div_cancel₀ _ hΛ.ne']
    linarith
  have main : d * Λ ≤ 2 * a + 4 * r * Λ := by
    by_contra! hlt
    have mulLePow : 4 * r ≤ d := by nlinarith
    have d0 : 0 < d := by nlinarith
    nlinarith [mul_lt_mul_of_pos_left hlt d0,
      mul_le_mul_of_nonneg_left mulLePow (by positivity : 0 ≤ 4 * r * Λ)]
  rw [div_add' _ _ _ hΛ.ne', le_div_iff₀ hΛ]
  linarith

end Metric

variable {X : Type} [MetricSpace X] [IsCompleteCAT0 X] [MulAction (renamingGroup MixedAlphabetIndex) X]
  [IsIsometricSMul (renamingGroup MixedAlphabetIndex) X]
  (fix : (MulAction.fixedPoints (renamingGroup MixedAlphabetIndex) X).Nonempty)
include fix

theorem projMemAIdentity (Z : SamplePartition MixedAlphabetIndex) (p : X) : proj (aIdentity_16 X Z) p ∈ aIdentity_16 X Z :=
  projMembership (aIdentity_37 fix Z) p

theorem distBound_220 (Z : SamplePartition MixedAlphabetIndex) (p q : X) :
    dist p (proj (aIdentity_16 X Z) p) ≤ dist p q + dist q (proj (aIdentity_16 X Z) q) :=
  (distBound_14 (aIdentity_37 fix Z) p (projMemAIdentity fix Z q)).trans (dist_triangle _ _ _)

theorem distBound_254 {β : Type} (J : β → Finset MixedAlphabetIndex) (p : X) {s : Finset β} (hs : s.Nonempty) :
    dist p (proj (aIdentity_16 X (coordinatePartition (s.inf' hs J))) p) ^ 2 ≤
      ∑ i ∈ s, dist p (proj (aIdentity_16 X (coordinatePartition (J i))) p) ^ 2 := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i => simp
  | cons i s hi hs ih =>
    rw [Finset.inf'_cons hs, Finset.sum_cons, Finset.inf_eq_inter]
    exact (distBound_114 fix _ _ p).trans (add_le_add le_rfl ih)

omit fix in
theorem univEqEmpty {β : Type} [Fintype β] [DecidableEq β] [Nonempty β] {I : β → Finset MixedAlphabetIndex}
    (hI : Pairwise fun i j => Disjoint (I i) (I j)) :
    Finset.univ.inf' Finset.univ_nonempty (fun i => (Finset.univ.erase i).biUnion I) = ∅ := by
  refine Finset.eq_empty_of_forall_notMem fun n hn => ?_
  have all : ∀ i, ∃ j, j ≠ i ∧ n ∈ I j := fun i => by
    simpa using Finset.mem_of_subset (Finset.inf'_le _ (Finset.mem_univ i)) hn
  obtain ⟨j, -, hj⟩ := all (Classical.arbitrary β)
  obtain ⟨k, hkj, hk⟩ := all j
  exact Finset.disjoint_left.1 (hI hkj) hk hj

theorem univLeCard_6 {β : Type} [Fintype β] [DecidableEq β] [Nonempty β]
    {I : β → Finset MixedAlphabetIndex} (hI : Pairwise fun i j => Disjoint (I i) (I j)) {𝓕 : Set X}
    (ne : 𝓕.Nonempty) {π : X → X}
    (smul_mem : ∀ g : renamingGroup MixedAlphabetIndex, ∀ y ∈ 𝓕, g • y ∈ 𝓕) (subgroupEquiv_27 : ∀ (g : renamingGroup MixedAlphabetIndex) y, π (g • y) = g • π y)
    {Λ ε a : ℝ} (hΛ : 0 < Λ) (hε : 0 < ε) (ha : 0 ≤ a) {Ψ : Finset β → X → ℝ}
    (matrixInProof_170 : ∀ s, MetricSpaceBddBddAboveFixData 𝓕 π Λ ε (Ψ s))
    (inv : ∀ s, ∀ g ∈ adjoinLeSubmodule (coordinatePartition (s.biUnion I)), ∀ y ∈ 𝓕, Ψ s (g • y) = Ψ s y)
    (evalBoundInProof : ∀ i, ∀ y ∈ 𝓕, ∀ z ∈ 𝓕, (Ψ .univ y - Ψ (Finset.univ.erase i) y) -
      (Ψ .univ z - Ψ (Finset.univ.erase i) z) ≤ a * dist (π y) (π z)) :
    ∃ y ∈ 𝓕, (∀ z ∈ 𝓕, Ψ .univ z ≤ Ψ .univ y + ε) ∧ ∃ q ∈ MulAction.fixedPoints (renamingGroup MixedAlphabetIndex) X,
      dist (π y) q ^ 2 ≤ Fintype.card β * (2 * a / Λ + 8 * √(ε / Λ)) ^ 2 := by
  obtain ⟨y, hy⟩ := (matrixInProof_170 .univ).existsExistsLtOfLtCsSupImage ne hε
  have isOpenMemTarget : ∀ i, dist (π y) (proj (aIdentity_16 X (coordinatePartition ((Finset.univ.erase i).biUnion I))) (π y)) ≤
      2 * a / Λ + 8 * √(ε / Λ) := fun i => by
    obtain ⟨y', hy'⟩ := (matrixInProof_170 (Finset.univ.erase i)).existsExistsLtOfLtCsSupImage ne hε
    have orbit := distLeR_5 fix (coordinatePartition ((Finset.univ.erase i).biUnion I)) (π y')
      (4 * √(ε / Λ)) fun g hg => by
        rw [← subgroupEquiv_27, dist_comm]
        exact hy'.distLeMul_63 hΛ (smul_mem g y' hy'.mem) (inv _ g hg y' hy'.mem)
    linarith [distBound_220 fix (coordinatePartition ((Finset.univ.erase i).biUnion I)) (π y) (π y'),
      hy.filterLeDist hy' hΛ hε.le ha (evalBoundInProof i y hy.mem y' hy'.mem)]
  refine ⟨y, hy.mem, hy.le, proj (aIdentity_16 X (coordinatePartition ∅)) (π y), ?_, ?_⟩
  · rw [← aIdentityEqMulAction]
    exact projMemAIdentity fix _ _
  have mvPolynomialSubring := distBound_254 fix (fun i => (Finset.univ.erase i).biUnion I) (π y) Finset.univ_nonempty
  rw [univEqEmpty hI] at mvPolynomialSubring
  refine mvPolynomialSubring.trans ((Finset.sum_le_sum fun i _ => pow_le_pow_left₀ dist_nonneg (isOpenMemTarget i) 2).trans ?_)
  simp

end CastRingHomSeparableCondition
end ArithmeticProofFramework
