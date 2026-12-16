module
public import P.Framework.GaussianModels.StepRankIntegrals.SubmoduleSystemIdentity2
import P.Framework.GaussianModels.StepRankIntegrals.IntegralEqZero
import P.Framework.GaussianModels.StepRankIntegrals.CardBound
import P.Framework.GaussianModels.StepRankIntegrals.ScalarColumnImageLeS
import P.Framework.GaussianModels.StepRankIntegrals.ExistsIsLUB
import P.Framework.GaussianModels.StepRankIntegrals.InrBoundLeSum

@[expose] public section

open MeasureTheory Filter Topology
open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework
open ToRealLeOfLeOfRealLeInfTheory ClosedSubmoduleSystem

theorem ToRealLeOfLeOfRealLeInfTheory.integrableGtMax (d β : ℝ) :
    Integrable fun b => gaussianRealReal d (b - β) - if b < 0 then (1 : ℝ) else 0 := by
  have hI : ∀ a c : ℝ, Integrable ((Set.Ico a c).indicator fun _ => (1 : ℝ)) := fun a c =>
    (((continuous_const : Continuous fun _ : ℝ => (1 : ℝ)).integrableOn_Icc (μ := volume) (a := a) (b := c)).mono_set
      Set.Ico_subset_Icc_self).integrable_indicator measurableSet_Ico
  refine (((integrableGtSub_2 d).comp_sub_right β).add ((hI 0 β).sub (hI β 0))).congr
    (Eventually.of_forall fun b => ?_)
  rcases lt_or_ge b 0 with h0 | h0 <;> rcases lt_or_ge b β with hb | hb <;>
    simp [sub_neg, h0, hb, not_le_of_gt, not_lt_of_ge]
  all_goals ring

variable {N : Type} [CoordinateAlphabet N] [DecidableEq N] {Q : PartitionPath N → Prop} {f : ColumnFunctional N}

namespace ClosedSubUZeroData
variable (R : ClosedSubUZeroData Q f) (hQ : PlusAevalIffScaleMoveAddData Q) (hf : ColumnFunctionalAxioms Q f) (hp : ValuationBoundCondition Q f)
  {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] {s : FilteredColumnSystem N ρ κ} (hs : s.IsAdmissible Q)
include hQ hf hp hs

theorem normIdentityMem (b : ℝ) : R.subInProof_19 s b ∈ R.T.C ρ :=
  submoduleSystemMembership_2 s.v fun i => (R.normIdentity_6 hQ hf hp (hs.1 i) _).1.1

theorem normIdentityLe (b : ℝ) : R.subInProof_19 s b ≤ R.T.o.pow ρ :=
  submoduleSystemSubLe_4 fun i => (R.normIdentity_6 hQ hf hp (hs.1 i) _).1

theorem antitoneInProof_9 : Antitone (R.subInProof_19 s) := fun _ _ h =>
  AntitoneIoiTheory.iSupMonoLe s.v fun i => R.antitoneInProof_4 hQ hf hp (hs.1 i) (sub_le_sub_right h _)

theorem evalIffIdentity_12 {ξ : ℝ} (hξ : 0 < ξ) (b : ℝ) : R.subInProof_19 (s.evalIff ξ) b = R.subInProof_19 s (b / ξ) := by
  refine congrArg (SubmoduleSystem.Sub.isUnitGtElim s.v) (funext fun i => ?_)
  rw [← R.evalIffIdentity_7 hQ hf hp (hs.1 i) hξ, mul_sub, mul_div_cancel₀ _ hξ.ne']; rfl

theorem integrableGtCard_2 {g : ℝ → ℝ} (anti : Antitone g) {φ : ℝ} (hφ : 0 < φ)
    (low : ∀ b, R.T.normLeN (R.subInProof_19 s b) φ / φ ≤ g b) (high : ∀ b, g b ≤ R.T.localRank (R.T.inrBound (R.subInProof_19 s b))) :
    Integrable fun b => g b - if b < 0 then (Fintype.card ρ : ℝ) else 0 := by
  choose c hc using hs.2
  set st : ℝ → ℝ := fun b => if b < 0 then 1 else 0
  set t : κ → ℝ → ℝ := fun i b => gaussianRealReal (s.x i).norm (b - s.β i)
  have hSubIdentity_55 : ∀ i b, R.T.localRank (R.mvPolynomialEqLam (s.x i) (b - s.β i)) = t i b := fun i b =>
    (R.normIdentity_6 hQ hf hp (hs.1 i) _).2
  have pure : ∀ b i, R.T.IsPure (R.mvPolynomialEqLam (s.x i) (b - s.β i)) := fun b i => (R.normIdentity_6 hQ hf hp (hs.1 i) _).1
  have lo : ∀ b, ∑ j, t (c j) b ≤ g b := fun b => by
    simpa only [hSubIdentity_55] using (sumBound_65 (pure b) hc hφ).trans (low b)
  have hi : ∀ b, g b ≤ ∑ i, t i b := fun b => by
    simpa only [hSubIdentity_55] using (high b).trans (inrBoundLeSum_2 (pure b))
  have card : ∀ b, g b ≤ Fintype.card ρ := fun b => (high b).trans <| by
    simpa only [AntitoneIoiTheory.inrBoundEqCard] using AntitoneIoiTheory.inrBoundBound_3 (R.normIdentityMem hQ hf hp hs b) hSSIdentityMem le_rfl
      (R.normIdentityLe hQ hf hp hs b)
  have bound : Integrable fun b => ∑ j, |t (c j) b - st b| + ∑ i, |t i b - st b| :=
    (integrable_finsetSum _ fun j _ => (integrableGtMax _ _).abs).add
      (integrable_finsetSum _ fun i _ => (integrableGtMax _ _).abs)
  refine bound.mono' ((anti.measurable.sub (antitoneGt_3 (Nat.cast_nonneg _)).measurable).aestronglyMeasurable)
    (Eventually.of_forall fun b => ?_)
  have h₁ := Finset.abs_sum_le_sum_abs (fun j => t (c j) b - st b) Finset.univ
  have h₂ := Finset.abs_sum_le_sum_abs (fun i => t i b - st b) Finset.univ
  have h₃ : 0 ≤ ∑ i, |t i b - st b| := Finset.sum_nonneg fun i _ => abs_nonneg _
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h₁ h₂
  rw [Real.norm_eq_abs, abs_le]
  by_cases hb : b < 0 <;> simp only [st, hb, ↓reduceIte, mul_one, mul_zero, sub_zero] at h₁ h₂ ⊢ <;>
    constructor <;> linarith [lo b, hi b, card b, abs_le.1 h₁, abs_le.1 h₂]

theorem antitoneGtInrBound : Antitone fun b => R.T.inrBound (R.subInProof_19 s b) := fun _ _ h =>
  inrBoundInclusion (R.normIdentityMem hQ hf hp hs _) (R.normIdentityMem hQ hf hp hs _) (R.normIdentityLe hQ hf hp hs _) (R.antitoneInProof_9 hQ hf hp hs h)

theorem integrableGtInrBound :
    Integrable fun b => R.T.localRank (R.T.inrBound (R.subInProof_19 s b)) - if b < 0 then (Fintype.card ρ : ℝ) else 0 :=
  R.integrableGtCard_2 hQ hf hp hs (fun _ _ h => AntitoneIoiTheory.inrBoundBound_3 (R.normIdentityMem hQ hf hp hs _)
    (R.normIdentityMem hQ hf hp hs _) (R.normIdentityLe hQ hf hp hs _) (R.antitoneInProof_9 hQ hf hp hs h)) one_pos
    (fun b => inrBoundBound_5 (R.normIdentityMem hQ hf hp hs b) (R.normIdentityLe hQ hf hp hs b) one_pos) fun _ => le_rfl

theorem integrableGtCard {φ : ℝ} (hφ : 0 < φ) :
    Integrable fun b => R.T.normLeN (R.subInProof_19 s b) φ / φ - if b < 0 then (Fintype.card ρ : ℝ) else 0 :=
  R.integrableGtCard_2 hQ hf hp hs (fun _ _ h => div_le_div_of_nonneg_right
    (AntitoneIoiTheory.eNNRealToRealMonoLe (R.normIdentityLe hQ hf hp hs _) (R.antitoneInProof_9 hQ hf hp hs h) φ) hφ.le) hφ (fun _ => le_rfl)
    fun b => inrBoundBound_5 (R.normIdentityMem hQ hf hp hs b) (R.normIdentityLe hQ hf hp hs b) hφ

private theorem submoduleSystemBound_18 (b : ℝ) :
    R.T.scale (-b) (R.subInProof_19 s b) ≤ SubmoduleSystem.Sub.isUnitGtElim s.v fun i => R.T.scale (-s.β i) (R.U (s.x i)) := by
  have mem : ∀ i, R.mvPolynomialEqLam (s.x i) (b - s.β i) ∈ R.T.C Unit := fun i => (R.normIdentity_6 hQ hf hp (hs.1 i) _).1.1
  rw [ClosedSubUZeroData.subInProof_19, submoduleSystemIdentity_24 _ _ mem]
  refine AntitoneIoiTheory.iSupMonoLe s.v fun i => ?_
  rw [show -b = -s.β i + -(b - s.β i) by ring, singleEqMul _ _ (mem i),
    monotoneInProof _ (R.T.scale_mem_C _ _ (mem i)) (R.mem _ (hs.1 i))]
  exact (R.rangeGt_4 hQ hf hp (hs.1 i)).2.1 _ ⟨b - s.β i, rfl⟩

private theorem submoduleSystemMembership_6 : SubmoduleSystem.Sub.isUnitGtElim s.v (fun i => R.T.scale (-s.β i) (R.U (s.x i))) ∈ R.T.L ρ := by
  have hC := submoduleSystemMembership_2 s.v fun i => R.T.scale_mem_C (-s.β i) _ (R.mem _ (hs.1 i))
  exact sMembership_8 hC fun φ => cardBound_73 (isomMem φ hC) (R.normIdentityMem hQ hf hp hs)
    (R.normIdentityLe hQ hf hp hs) (R.antitoneInProof_9 hQ hf hp hs)
    (fun b => (R.submoduleSystemBound_18 hQ hf hp hs b).trans (isAdmissibleReflLe φ _)) one_pos (R.integrableGtCard hQ hf hp hs one_pos)

theorem cardBound_77 {φ : ℝ} (hφ : 0 < φ) :
    (∫ b, (R.T.normLeN (R.subInProof_19 s b) φ / φ - if b < 0 then (Fintype.card ρ : ℝ) else 0)) - Fintype.card ρ * φ ≤ f s :=
  R.value s hs ▸ cardBound_73 (R.submoduleSystemMembership_6 hQ hf hp hs) (R.normIdentityMem hQ hf hp hs) (R.normIdentityLe hQ hf hp hs)
    (R.antitoneInProof_9 hQ hf hp hs) (R.submoduleSystemBound_18 hQ hf hp hs) hφ (R.integrableGtCard hQ hf hp hs hφ)

theorem inrBoundBound_4 :
    f s ≤ ∫ b, (R.T.localRank (R.T.inrBound (R.subInProof_19 s b)) - if b < 0 then (Fintype.card ρ : ℝ) else 0) := by
  have hS := fun b => inrBoundBound (R.normIdentityMem hQ hf hp hs b) (R.normIdentityLe hQ hf hp hs b)
  obtain ⟨n, hltImpl, hn, integralIdentity⟩ := ClosedSubmoduleSystem.rangeEqCard (fun b => (hS b).1) (R.antitoneGtInrBound hQ hf hp hs)
    (R.integrableGtInrBound hQ hf hp hs)
  have hnCImpl : n ∈ R.T.C ρ := hn.1
  have up : ∀ {X : R.T.Sub ρ}, X ∈ R.T.C ρ → ∀ t, R.T.scale (-t) X ≤ n ↔ X ≤ R.T.scale t n := fun hX t => by
    rw [← monotoneInProof (-t) hX (R.T.scale_mem_C t n hnCImpl), ← singleEqMul _ _ hnCImpl, neg_add_cancel, sIdentity hnCImpl]
  rw [← R.value s hs, ← integralIdentity]
  refine SubalgebraIsFractionRingCondition.integralIdentityBound hltImpl (R.submoduleSystemMembership_6 hQ hf hp hs) (Finset.sup_le fun i _ => ?_)
  have logInProof_154 : ∀ b, R.mvPolynomialEqLam (s.x i) b ∈ R.T.C Unit := fun b => (R.normIdentity_6 hQ hf hp (hs.1 i) b).1.1
  have hSubmoduleSystemEqMatrix : ∀ {V}, V ∈ R.T.C Unit → SubmoduleSystem.Sub.columnImage (fun j => s.v j i) V ∈ R.T.C ρ := fun h => R.T.map_mem_C _ _ h
  rw [← scalarColumnImageIdentity_2 _ _ (R.mem _ (hs.1 i))]
  refine (up (hSubmoduleSystemEqMatrix (R.mem _ (hs.1 i))) _).2 (scalarColumnImageLeS logInProof_154 (R.rangeGt_4 hQ hf hp (hs.1 i)) _
    (R.T.scale_mem_C _ n hnCImpl) fun b => (up (R.T.scale_mem_C _ _ (hSubmoduleSystemEqMatrix (logInProof_154 b))) _).1 ?_)
  rw [← singleEqMul _ _ (hSubmoduleSystemEqMatrix (logInProof_154 b)), show -s.β i + -b = -(b + s.β i) by ring]
  refine le_trans ((monotoneInProof _ (hSubmoduleSystemEqMatrix (logInProof_154 b)) (hS _).1.1).2 (le_trans ?_ (hS _).2.1)) (hn.2.1 _ ⟨b + s.β i, rfl⟩)
  have := AntitoneIoiTheory.scalarColumnImageBound_2 s.v (fun k => R.mvPolynomialEqLam (s.x k) (b + s.β i - s.β k)) i
  simp only [add_sub_cancel_right] at this
  exact this
end ClosedSubUZeroData

end ArithmeticProofFramework
