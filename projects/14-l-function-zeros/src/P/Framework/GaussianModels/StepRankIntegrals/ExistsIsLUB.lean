module
public import P.Framework.GaussianModels.StepRankIntegrals.MatrixZMod
import P.Framework.GaussianModelRealization.TaggedFunctionalRealization.RelInfComm

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace ArithmeticProofFramework.SubalgebraIsFractionRingCondition
open ClosedSubmoduleSystem
variable {T : ClosedSubmoduleSystem} {ι : Type} [Fintype ι] {S S' : T.Sub ι}

theorem relEqENNReal_12 (hS : S ∈ T.L ι) (hS' : S' ∈ T.L ι) (le : S' ≤ S) :
    T.rel S S' = ENNReal.ofReal (T.toLatticeSystem.logIndex S - T.toLatticeSystem.logIndex S') := by
  rw [← comapDistinctEqIntegralIdentity hS hS', ClosedSubmoduleSystem.comapDistinct, T.rel_eq_zero_of_le le, ENNReal.toReal_zero, sub_zero,
    ENNReal.ofReal_toReal (LatticeSystem.relDistinct ⟨S, hS⟩ ⟨S', hS'⟩)]

theorem integralIdentityBound (hS : S ∈ T.L ι) (hS' : S' ∈ T.L ι) (le : S' ≤ S) : T.toLatticeSystem.logIndex S' ≤ T.toLatticeSystem.logIndex S := by
  have h := comapDistinctEqIntegralIdentity hS hS'
  rw [ClosedSubmoduleSystem.comapDistinct, T.rel_eq_zero_of_le le, ENNReal.toReal_zero, sub_zero] at h
  linarith [ENNReal.toReal_nonneg (a := T.rel S S')]

theorem isLUBEqV {a : ℕ → T.Sub ι} (ha : ∀ n, a n ∈ T.L ι) (mono : Monotone a) {v : ℝ}
    (lim : Tendsto (fun n => T.toLatticeSystem.logIndex (a n)) atTop (𝓝 v)) :
    ∃ b ∈ T.L ι, IsLUB (Set.range a) b ∧ T.toLatticeSystem.logIndex b = v := by
  obtain ⟨b, hb, lb⟩ := T.toLatticeSystem.tendstoBound_12 ι (fun n => ⟨a n, ha n⟩) (fun _ _ h => mono h) lim.bddAbove_range
  refine ⟨b.1, b.2, ⟨by rintro _ ⟨n, rfl⟩; exact hb n, fun U hU => T.strict (nonpos_iff_eq_zero.1 ?_)⟩,
    tendsto_nhds_unique lb lim⟩
  refine ge_of_tendsto' (by simpa using ENNReal.tendsto_ofReal (lb.const_sub (T.toLatticeSystem.logIndex b.1))) fun n => ?_
  exact (T.relBound_2 _ (a n) U).trans_eq (by rw [T.rel_eq_zero_of_le (hU ⟨n, rfl⟩), add_zero, relEqENNReal_12 b.2 (ha n) (hb n)])

theorem isGLBEqV {a : ℕ → T.Sub ι} (ha : ∀ n, a n ∈ T.L ι) (anti : Antitone a) {v : ℝ}
    (lim : Tendsto (fun n => T.toLatticeSystem.logIndex (a n)) atTop (𝓝 v)) :
    ∃ b ∈ T.L ι, IsGLB (Set.range a) b ∧ T.toLatticeSystem.logIndex b = v := by
  obtain ⟨b, hb, lb⟩ := T.toLatticeSystem.tendstoBound_7 ι (fun n => ⟨a n, ha n⟩) (fun _ _ h => anti h) lim.bddBelow_range
  refine ⟨b.1, b.2, ⟨by rintro _ ⟨n, rfl⟩; exact hb n, fun U hU => T.strict (nonpos_iff_eq_zero.1 ?_)⟩,
    tendsto_nhds_unique lb lim⟩
  refine ge_of_tendsto' (by simpa using ENNReal.tendsto_ofReal (lb.sub_const (T.toLatticeSystem.logIndex b.1))) fun n => ?_
  exact (T.relBound_2 U (a n) _).trans_eq (by rw [T.rel_eq_zero_of_le (hU ⟨n, rfl⟩), zero_add, relEqENNReal_12 (ha n) b.2 (hb n)])

theorem existsIsLUB {G : Set (T.Sub ι)} (hG : ∀ g ∈ G, g ∈ T.C ι) {φ : ℝ} (hφ : T.scale φ (T.o.pow ι) ∈ G)
    (hS : S ∈ T.L ι) (le : S ∈ upperBounds G) : ∃ N ∈ T.L ι, IsLUB G N := by
  let K := {X | X ∈ T.L ι ∧ X ∈ lowerBounds (upperBounds G)}
  have sup_mem : ∀ X ∈ K, ∀ Y ∈ K, X ⊔ Y ∈ K := fun X hX Y hY =>
    ⟨(T.L ι).sup_mem hX.1 hY.1, fun U hU => sup_le (hX.2 hU) (hY.2 hU)⟩
  have bdd : BddAbove (T.toLatticeSystem.logIndex '' K) := ⟨_, by rintro _ ⟨X, hX, rfl⟩; exact integralIdentityBound hS hX.1 (hX.2 le)⟩
  have w : T.scale φ (T.o.pow ι) ∈ K := ⟨hSTendstoMem φ (T.pow_mem ι), fun U hU => hU hφ⟩
  obtain ⟨u, -, hu, hKMembership_3⟩ := exists_seq_tendsto_sSup ⟨_, Set.mem_image_of_mem T.toLatticeSystem.logIndex w⟩ bdd
  choose X hX hXLeExp using hKMembership_3
  have aevalMemO : ∀ n, partialSups X n ∈ K := fun n => by
    rw [partialSups_apply]; exact Finset.sup'_induction _ _ sup_mem fun i _ => hX i
  obtain ⟨b, hbL, hRangeStepIdentity, hvImpl⟩ := isLUBEqV (fun n => (aevalMemO n).1) (partialSups X).monotone
    (tendsto_of_tendsto_of_tendsto_of_le_of_le (hu.congr fun n => (hXLeExp n).symm) tendsto_const_nhds
      (fun n => integralIdentityBound (aevalMemO n).1 (hX n).1 (le_partialSups X n)) fun n => le_csSup bdd ⟨_, aevalMemO n, rfl⟩)
  have hValueEqZero_18 : b ∈ K := ⟨hbL, fun U hU => hRangeStepIdentity.2 (by rintro _ ⟨n, rfl⟩; exact (aevalMemO n).2 hU)⟩
  refine ⟨b, hbL, fun g hg => ?_, fun U hU => hValueEqZero_18.2 hU⟩
  have hc : b ⊔ T.subInProof φ g ∈ K := sup_mem b hValueEqZero_18 _ ⟨T.sup_scale_mem_L φ g (hG g hg), fun U hU => sup_le (hU hg) (hU hφ)⟩
  have hcb : b ⊔ T.subInProof φ g ≤ b := T.strict (by
    rw [relEqENNReal_12 hc.1 hbL le_sup_left, ENNReal.ofReal_eq_zero, sub_nonpos, hvImpl]
    exact le_csSup bdd ⟨_, hc, rfl⟩)
  exact (show g ≤ T.subInProof φ g from le_sup_left).trans (le_sup_right.trans hcb)

end ArithmeticProofFramework.SubalgebraIsFractionRingCondition
