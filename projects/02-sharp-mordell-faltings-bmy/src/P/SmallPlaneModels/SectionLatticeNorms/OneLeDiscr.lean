module
public import P.SmallPlaneModels.SectionLatticeNorms.MulLePow
public import P.SmallPlaneModels.ReducedLatticeBases.LamDiscrHbHlift

@[expose] public section

noncomputable section

open NumberField Module
open Arithmetic.V.EffectiveForm

namespace Arithmetic.CurveReduction.MatrixPosDefCondition_2

private lemma rangeLePow_28 (d D : ℕ) (hD : 1 ≤ D) :
    1 + ∑ i ∈ Finset.range d, ((2 : ℝ) ^ (d + 1) * D) ^ i ≤
      ((d * 2 ^ ((d + 1) * d) + 1 : ℕ) : ℝ) * (D : ℝ) ^ (d * 2 ^ ((d + 1) * d) + 1) := by
  set c := d * 2 ^ ((d + 1) * d) + 1 with hc
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hdc : d ≤ c := by
    have : d ≤ d * 2 ^ ((d + 1) * d) := Nat.le_mul_of_pos_right d (Nat.two_pow_pos _)
    omega
  have htermImpl : ∀ i ∈ Finset.range d, ((2 : ℝ) ^ (d + 1) * D) ^ i ≤ 2 ^ ((d + 1) * d) * (D : ℝ) ^ c := by
    intro i hi
    have hidImpl : i < d := Finset.mem_range.mp hi
    rw [mul_pow, ← pow_mul]
    gcongr
    · exact one_le_two
    · omega
  calc 1 + ∑ i ∈ Finset.range d, ((2 : ℝ) ^ (d + 1) * D) ^ i
      ≤ (D : ℝ) ^ c + ∑ _i ∈ Finset.range d, 2 ^ ((d + 1) * d) * (D : ℝ) ^ c :=
        add_le_add (one_le_pow₀ hD1) (Finset.sum_le_sum htermImpl)
    _ = (c : ℝ) * (D : ℝ) ^ c := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hc]
        push_cast
        ring

private lemma powBoundInProof_1917 {G : ℕ → ℕ} (hG : ValuationCondition G) {i b d : ℕ} (hd : d ≤ G^[i] b) :
    d * 2 ^ ((d + 1) * d) + 1 ≤ G^[i + 5] b := by
  have h1 : d + 1 ≤ G^[i + 1] b := hG.succLeCastSucc hd
  have h2 : (d + 1) * d ≤ G^[i + 2] b := hG.mulLeMax h1 (hG.up hd (by omega))
  have h3 : 2 ^ ((d + 1) * d) ≤ G^[i + 3] b := hG.powLeExp h2
  have h4 : d * 2 ^ ((d + 1) * d) ≤ G^[i + 4] b := hG.mulLeMax (hG.up hd (by omega)) h3
  exact hG.succLeCastSucc h4

theorem oneLeDiscr_3 {G : ℕ → ℕ} (hG : ValuationCondition G) {i b : ℕ} (K : Type) [Field K] [NumberField K]
    (hd : finrank ℚ K ≤ G^[i] b) :
    ∃ κ : ℝ, 1 ≤ κ ∧ κ ≤ (G^[i + 6] b : ℕ) * ((discr K).natAbs : ℝ) ^ G^[i + 6] b ∧ InfinitePlaceCondition_3 K κ ∧
      InfinitePlaceCondition_2 K (⌈8 * κ⌉₊ ^ finrank ℚ K) := by
  obtain ⟨θ, hθ, hH⟩ := discrNatAbs K
  have hD1 : (1 : ℝ) ≤ (discr K).natAbs := discrBound_3 K
  have hD : 1 ≤ (discr K).natAbs := by exact_mod_cast hD1
  set d := finrank ℚ K
  set c := d * 2 ^ ((d + 1) * d) + 1
  have hc : c ≤ G^[i + 6] b := hG.up (powBoundInProof_1917 hG hd) (by omega)
  refine ⟨1 + ∑ j ∈ Finset.range d, ((2 : ℝ) ^ (d + 1) * ((discr K).natAbs : ℝ)) ^ j, ?_, ?_,
    embeddingInfinitePlace mixedSpaceSubmodule K θ _ hθ hH,
    finrankRange mixedSpaceSubmodule K θ _ hθ hH⟩
  · have : 0 ≤ ∑ j ∈ Finset.range d, ((2 : ℝ) ^ (d + 1) * ((discr K).natAbs : ℝ)) ^ j :=
      Finset.sum_nonneg fun j _ => by positivity
    linarith
  · refine (rangeLePow_28 d _ hD).trans ?_
    have hc' : (c : ℝ) ≤ (G^[i + 6] b : ℕ) := by exact_mod_cast hc
    gcongr

end Arithmetic.CurveReduction.MatrixPosDefCondition_2
