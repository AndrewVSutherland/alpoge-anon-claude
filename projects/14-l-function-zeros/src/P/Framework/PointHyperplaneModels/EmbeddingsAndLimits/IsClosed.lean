module

public import P.Framework.PointHyperplaneModels.ModelAxioms.DistLeMeasure

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework

structure TopBotSupIInfSubtypeData {L : Type*} [CompleteRankLattice L] (𝒟 : Set L) : Prop where
  top : ⊤ ∈ 𝒟
  bot : ⊥ ∈ 𝒟
  sup : ∀ a ∈ 𝒟, ∀ b ∈ 𝒟, a ⊔ b ∈ 𝒟
  inf : ∀ a ∈ 𝒟, ∀ b ∈ 𝒟, a ⊓ b ∈ 𝒟
  lim : ∀ a, (∀ ε > 0, ∃ b ∈ 𝒟, RealValuedLattice.rankDistance a b < ε) → a ∈ 𝒟

namespace L2Filtration
open RadialMetricAction RealValuedLattice
variable {L : Type*} [CompleteRankLattice L]

theorem measureEqENNReal (x y : L2Filtration L) (a b : ℝ) :
    (jointRankMeasure x y).real (Ici a ×ˢ Iio b) = rel (x.step a) (y.step b) := by
  have hs : Ici a ×ˢ Iio b = Ici a ×ˢ (univ : Set ℝ) \ Ici a ×ˢ Ici b := by
    ext p
    simp only [mem_prod, mem_Ici, mem_Iio, mem_univ, Set.mem_sdiff, and_true, not_and, not_le]
    tauto
  rw [hs, measureReal_sdiff (prod_mono le_rfl (subset_univ _))
    (measurableSet_Ici.prod measurableSet_Ici), measureEqStep_2, jointRankMeasure_Ici_prod_Ici, rel]

theorem relLeDist (x y : L2Filtration L) (a : ℝ) {r : ℝ} (hr : 0 < r) :
    r ^ 2 * rel (x.step a) (y.step (a - r)) ≤ dist x y ^ 2 := by
  have hint : Integrable (fun p : ℝ × ℝ => (p.1 - p.2) ^ 2) (jointRankMeasure x y) :=
    ((memLpGtMeasure x y).sub (memLpGtMeasure_2 x y)).integrable_sq
  have key := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun p : ℝ × ℝ => sq_nonneg (p.1 - p.2)) hint (r ^ 2)
  rw [dist_sq_eq_integral_sq_sub, ← measureEqENNReal]
  refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono ?_) (sq_nonneg r)) key
  rintro ⟨p, q⟩ ⟨hp, hq⟩
  simp only [mem_Ici, mem_Iio] at hp hq
  show r ^ 2 ≤ (p - q) ^ 2
  have h1 : r ≤ p - q := by linarith
  nlinarith

theorem stepStrictBound_2 (x : L2Filtration L) (a : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ b < a, val (x.step b) < val (x.step a) + ε := by
  have : Nonempty (Iio a) := ⟨⟨a - 1, by simp⟩⟩
  have hanti : Antitone fun b : Iio a => x.step b := fun b c hbc => x.anti hbc
  have heq : (⨅ b : Iio a, x.step b) = x.step a := by rw [x.left a, iInf_subtype']
  have ht := CompleteRankLattice.tendstoGtAtTop_6 hanti
  rw [heq] at ht
  obtain ⟨b, hb⟩ := (ht.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε))).exists
  exact ⟨b, b.2, hb⟩
end L2Filtration

namespace TopBotSupIInfSubtypeData
open RadialMetricAction RealValuedLattice L2Filtration
variable {L : Type*} [CompleteRankLattice L] {𝒟 : Set L} (h : TopBotSupIInfSubtypeData 𝒟)
include h

theorem limSupMem {ι : Type*} {a : ι → L} (ha : ∀ i, a i ∈ 𝒟) : ⨆ i, a i ∈ 𝒟 := by
  refine h.lim _ fun ε hε => ?_
  obtain ⟨s, hs⟩ := CompleteRankLattice.supStrictBound a hε
  refine ⟨s.sup a, Finset.sup_induction h.bot h.sup fun i _ => ha i, ?_⟩
  rw [supCommInfCommEq, subIdentity_3 (Finset.sup_le fun i _ => le_iSup a i)]
  linarith

theorem limInfMem {ι : Type*} {a : ι → L} (ha : ∀ i, a i ∈ 𝒟) : ⨅ i, a i ∈ 𝒟 := by
  refine h.lim _ fun ε hε => ?_
  obtain ⟨s, hs⟩ := CompleteRankLattice.infLtAdd a hε
  refine ⟨s.inf a, Finset.inf_induction h.top h.inf fun i _ => ha i, ?_⟩
  rw [subIdentity_3 (Finset.le_inf fun i _ => iInf_le a i)]
  linarith

theorem stepEqBot (t : ℝ) : (0 : L2Filtration L).step t ∈ 𝒟 := by
  rw [L2Filtration.stepEqBot]
  split_ifs
  exacts [h.top, h.bot]

theorem stepBoundInProof (c : ℝ≥0) {x : L2Filtration L} (hx : ∀ t, x.step t ∈ 𝒟) (t : ℝ) : (c • x).step t ∈ 𝒟 := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [RadialMetricAction.valueEqZero_3]
    exact h.stepEqBot t
  · rw [L2Filtration.stepBoundInProof hc]
    exact hx _

theorem stepEqIcc {x y : L2Filtration L} (hx : ∀ t, x.step t ∈ 𝒟) (hy : ∀ t, y.step t ∈ 𝒟) (t : ℝ) :
    (x ⊞₂ y).step t ∈ 𝒟 := by
  rw [L2Filtration.stepEqIcc, iInf_subtype']
  exact h.limInfMem fun _ => h.limSupMem fun b => h.inf _ (hx b) _ (hy _)

theorem isClosedImpl : IsClosed {y : L2Filtration L | ∀ t, y.step t ∈ 𝒟} :=
  L2Filtration.isClosedMembership fun a ha => h.lim a ha
end TopBotSupIInfSubtypeData

end ArithmeticProofFramework
