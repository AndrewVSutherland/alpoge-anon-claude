module
public import P.LogMeasureWeights.ConePointAverages.MeasurableConditionCardGam

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane.Cone.ConeOnePointTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] {N : Finset (OnePoint (ZMod p))} {n : ℕ}
  {a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} {U : ι → Set ℝ} {ω : OnePoint (ZMod p) → ℕ → ι → ℝ≥0}

theorem rangeIdentity_107 {γ : ℕ → ι → ℝ≥0} (hγ : ∀ m, n ≤ m → γ m = 0) (t : ℝ≥0) (i : ℕ) (μ : ℝ)
    (f : Set ℝ → ℕ → ℝ≥0 → ℕ → ℝ → ℝ≥0)
    (hf : ∀ V m j, f V m t j = if j < m then gam V else if j = m then t • gam V else 0) :
    ∑ q ∈ Finset.range n ×ˢ Finset.univ, γ q.1 q.2 * f (U q.2) q.1 t i μ =
      ∑ m ∈ (Finset.range n).filter (i < ·), gam_6 U γ m μ + t * gam_6 U γ i μ := by
  classical
  rw [Finset.sum_product]
  have inner : ∀ m, ∑ i' : ι, γ m i' * f (U i') m t i μ =
      (if i < m then gam_6 U γ m μ else 0) + (if i = m then t * gam_6 U γ m μ else 0) := by
    intro m
    simp only [hf]
    by_cases h1 : i < m
    · have h2 : i ≠ m := by omega
      simp [h1, h2, gam_6]
    · by_cases h2 : i = m
      · subst h2
        simp [gam_6, Finset.mul_sum, Pi.smul_apply, smul_eq_mul, mul_left_comm]
      · simp [h1, h2]
  rw [Finset.sum_congr rfl fun m _ => inner m, Finset.sum_add_distrib, ← Finset.sum_filter]
  congr 1
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · have : n ≤ i := by simpa using h
    simp [gam_6, hγ i this]

theorem rangeIdentity_44 (H : OnePointZModIooConditionData N n a c U ω) (i : ℕ) :
    ZeroFreeHalfPlane.aevalEqRange p (coneInProof_8 N a c i) = ∑ q ∈ Finset.range n ×ˢ Finset.univ,
      (cardInProof_28 N n ω) q.1 q.2 • ZeroFreeHalfPlane.aevalEqRange p (gam_5 (U q.2) q.1 (N.card : ℝ≥0)⁻¹ i) + ZeroFreeHalfPlane.aevalEqRange p ((cardGam_2 N n a c U (cardInProof_28 N n ω)) i) := by
  have hγ : ∀ m, n ≤ m → (cardInProof_28 N n ω) m = 0 := fun m hm => by
    funext i'
    simp [cardInProof_28, not_lt.2 hm]
  funext μ
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hμ : μ ∈ windowRange p
  · simp only [ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_mem hμ]
    have hs := rangeIdentity_107 (U := U) hγ (1 - (N.card : ℝ≥0)⁻¹) i μ (fun V m _ => gam_5 V m (N.card : ℝ≥0)⁻¹)
      (fun V m j => by simp only [gam_5])
    rw [hs]
    have hr := (cardEqRangeFilter H hμ i).2
    have ltAddIffPosRight := cardEqSub H i hμ
    have hCurIdentity : (N.card : ℝ≥0)⁻¹ ≤ 1 := by
      have := cardLtOne N H.hk
      rw [← NNReal.coe_le_coe, ← NNReal.coe_lt_coe] at *
      push_cast at *
      linarith [inv_nonneg.2 (Nat.cast_nonneg (α := ℝ) N.card)]
    rw [← NNReal.coe_inj]
    push_cast [NNReal.coe_sub hCurIdentity]
    have hAevalEqAlgebraMap_5 : (1 - 2 * (N.card : ℝ)⁻¹) * (gam_6 U (cardInProof_28 N n ω) i μ : ℝ) = (toNNRealMin N (a - c) i μ : ℝ) := by
      rw [← cardIdentity_19 N H.hk, ← NNReal.coe_mul, ltAddIffPosRight]
    rw [sumIdentity_64 H i hμ, hr]
    unfold rangeFilter_15
    push_cast
    linear_combination (-1 : ℝ) * hAevalEqAlgebraMap_5
  · simp [ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_notMem hμ]

theorem rangeIdentity_49 (H : OnePointZModIooConditionData N n a c U ω) (i : ℕ) :
    ZeroFreeHalfPlane.aevalEqRange p (coneInProof_7 N a c i) = ∑ q ∈ Finset.range n ×ˢ Finset.univ,
      (cardInProof_28 N n ω) q.1 q.2 • ZeroFreeHalfPlane.aevalEqRange p (gam_4 (U q.2) q.1 (N.card : ℝ≥0)⁻¹ i) + ZeroFreeHalfPlane.aevalEqRange p ((cardGam_2 N n a c U (cardInProof_28 N n ω)) i) := by
  have hγ : ∀ m, n ≤ m → (cardInProof_28 N n ω) m = 0 := fun m hm => by
    funext i'
    simp [cardInProof_28, not_lt.2 hm]
  funext μ
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hμ : μ ∈ windowRange p
  · simp only [ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_mem hμ]
    have hs := rangeIdentity_107 (U := U) hγ (N.card : ℝ≥0)⁻¹ i μ (fun V m _ => gam_4 V m (N.card : ℝ≥0)⁻¹)
      (fun V m j => by simp only [gam_4])
    rw [hs]
    have e := rangeFilterIdentity_2 H hμ i
    unfold rangeFilter_2 at e
    rw [← e]
    ring
  · simp [ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_notMem hμ]

theorem addEqSum_5 (H : OnePointZModIooConditionData N n a c U ω) (i : ℕ) :
    ZeroFreeHalfPlane.aevalEqRange p (coneInProof_8 N a c i) + ZeroFreeHalfPlane.aevalEqRange p (coneInProof_7 N a c i) =
      ∑ v ∈ N, (ZeroFreeHalfPlane.aevalEqRange p (a v i) + ZeroFreeHalfPlane.aevalEqRange p (c v i)) := by
  funext μ
  simp only [Pi.add_apply, Finset.sum_apply]
  by_cases hμ : μ ∈ windowRange p
  · simp only [ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_mem hμ]
    rw [← NNReal.coe_inj]
    push_cast
    rw [sumIdentity_64 H i hμ, sumIdentity_48 H i hμ]
    ring
  · simp [ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_notMem hμ]

end ZeroFreeHalfPlane.Cone.ConeOnePointTheory
