module
public import P.ResidueBoxProfiles.ScaleIndicatorProfiles.BoxMap

@[expose] public section

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl.BoxOneLeSqrtTheory

theorem addLePow_64 {ρ W D E a b S : ℝ} (hρ : 1 ≤ ρ) (hW : 0 ≤ W) (hDE : D ≤ E) (hE : 0 ≤ E) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hS : 0 ≤ S)
    (h : (ρ + 1) * (W + 1 + 1) * (W + 4) * E + (ρ + 1) * (W + 1 + 1) * (W + 4) * (a * b) ≤ S / 10 ^ 9) :
    (W + 1) * D + (W + 1) * a * b ≤ S ∧ (W + 1) * E + (W + 1) * a * b ≤ S / 10 ^ 9 ∧
      ρ * ((W + 1) * E + (W + 1) * a * b) + a * b + (W + 2) * a * b ≤ S / 10 ^ 9 := by
  have hab : 0 ≤ a * b := mul_nonneg ha hb
  have t1 : W + 1 + 1 ≤ (ρ + 1) * (W + 1 + 1) := le_mul_of_one_le_left (by linarith) (by linarith)
  have t2 : (ρ + 1) * (W + 1 + 1) ≤ (ρ + 1) * (W + 1 + 1) * (W + 4) :=
    le_mul_of_one_le_right (by positivity) (by linarith)
  have t3Impl : (ρ + 1) * (W + 1 + 1) = ρ * (W + 1) + ρ + W + 2 := by ring
  have hP1 : W + 1 ≤ (ρ + 1) * (W + 1 + 1) * (W + 4) := by linarith
  have hP2 : ρ * (W + 1) + W + 3 ≤ (ρ + 1) * (W + 1 + 1) * (W + 4) := by linarith
  have e1 : (W + 1) * E ≤ (ρ + 1) * (W + 1 + 1) * (W + 4) * E := mul_le_mul_of_nonneg_right hP1 hE
  have e2 : (W + 1) * (a * b) ≤ (ρ + 1) * (W + 1 + 1) * (W + 4) * (a * b) := mul_le_mul_of_nonneg_right hP1 hab
  have e3Impl : ρ * (W + 1) * E ≤ (ρ + 1) * (W + 1 + 1) * (W + 4) * E :=
    mul_le_mul_of_nonneg_right (by linarith) hE
  have e4 : (ρ * (W + 1) + W + 3) * (a * b) ≤ (ρ + 1) * (W + 1 + 1) * (W + 4) * (a * b) :=
    mul_le_mul_of_nonneg_right hP2 hab
  have e5 : (W + 1) * D ≤ (W + 1) * E := mul_le_mul_of_nonneg_left hDE (by linarith)
  have hPowEqDivLeSelf : S / 10 ^ 9 ≤ S := div_le_self hS (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · have : (W + 1) * a * b = (W + 1) * (a * b) := by ring
    rw [this]; linarith
  · have : (W + 1) * a * b = (W + 1) * (a * b) := by ring
    rw [this]; linarith
  · have : ρ * ((W + 1) * E + (W + 1) * a * b) + a * b + (W + 2) * a * b =
        ρ * (W + 1) * E + (ρ * (W + 1) + W + 3) * (a * b) := by ring
    rw [this]; linarith

theorem addBound_298 {ρ W rr R δ σ ℓ S₂ : ℝ} (hρ : ρ = W + 2 * rr) (hr : 1 ≤ rr) (hW : 0 ≤ W) (hR : 0 ≤ R)
    (hδ1 : δ ≤ 1) (hσ : 1 ≤ σ) (hℓ : 0 ≤ ℓ)
    (hA : ρ * ((W + 1) * (R + 1)) + 1 + 20 * (ρ + 1) * σ * (1 + ℓ) + W + 2 + ρ + σ ≤ S₂) :
    (W + 1) * (R + 1) ≤ S₂ ∧ (W + 1) * (R + δ) ≤ S₂ ∧ ρ ≤ S₂ ∧ W + 2 * rr ≤ S₂ ∧ σ ≤ S₂ ∧
      ρ * ((W + 1) * (R + δ)) + δ + 20 * (W + 2 * rr + 1) * σ * (1 + ℓ) + W + 2 ≤ S₂ ∧ ρ⁻¹ ≤ S₂ := by
  have algebraMapInProof_148 : 1 ≤ ρ := by rw [hρ]; linarith
  have h0 : 0 ≤ 20 * (ρ + 1) * σ * (1 + ℓ) := by positivity
  have hN : 0 ≤ (W + 1) * (R + 1) := by positivity
  have h1 : (W + 1) * (R + 1) ≤ ρ * ((W + 1) * (R + 1)) := le_mul_of_one_le_left hN algebraMapInProof_148
  have h2 : (W + 1) * (R + δ) ≤ (W + 1) * (R + 1) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h3 : ρ * ((W + 1) * (R + δ)) ≤ ρ * ((W + 1) * (R + 1)) := mul_le_mul_of_nonneg_left h2 (by linarith)
  have h4 : ρ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ algebraMapInProof_148
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, ?_, by linarith⟩
  rw [← hρ]; linarith

theorem addLeSubmodule_2 {W rr R δ σ ℓ s L submoduleInProof_30 : ℝ} (hW : 0 ≤ W) (hr : 1 ≤ rr) (hR : 0 ≤ R)
    (hδ1 : δ ≤ 1) (hσ1 : 1 ≤ σ) (hσ : σ ≤ s * (W + 1)) (hValueNonneg_25 : 0 ≤ ℓ) (hℓ : ℓ ≤ 2 * L) (hL : 1 ≤ L)
    (hs : 0 ≤ s) (sqrtCard_3 : 200 * (R + 1 + s * L) * (W + 1) ≤ submoduleInProof_30) :
    (W + 2 * rr)⁻¹ * ((W + 2 * rr) * ((W + 1) * (R + δ)) + δ + 20 * (W + 2 * rr + 1) * σ * (1 + ℓ) + W + 2)
      + δ ≤ submoduleInProof_30 := by
  have hρ : 0 < W + 2 * rr := by linarith
  have algebraMapInProof_148 : 1 ≤ W + 2 * rr := by linarith
  have key : (W + 2 * rr) * ((W + 1) * (R + δ)) + δ + 20 * (W + 2 * rr + 1) * σ * (1 + ℓ) + W + 2 ≤
      (W + 2 * rr) * (submoduleInProof_30 - δ) := by
    have a1 : (W + 1) * (R + δ) ≤ (W + 1) * (R + 1) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have a2 : σ * (1 + ℓ) ≤ (s * (W + 1)) * (3 * L) :=
      mul_le_mul hσ (by linarith) (by linarith) (by positivity)
    have a3 : 20 * (W + 2 * rr + 1) * σ * (1 + ℓ) ≤ 40 * (W + 2 * rr) * ((s * (W + 1)) * (3 * L)) := by
      have : 20 * (W + 2 * rr + 1) * σ * (1 + ℓ) = 20 * (W + 2 * rr + 1) * (σ * (1 + ℓ)) := by ring
      rw [this]
      have hpos : 0 ≤ σ * (1 + ℓ) := by positivity
      calc 20 * (W + 2 * rr + 1) * (σ * (1 + ℓ)) ≤ 40 * (W + 2 * rr) * (σ * (1 + ℓ)) :=
            mul_le_mul_of_nonneg_right (by linarith) hpos
        _ ≤ 40 * (W + 2 * rr) * ((s * (W + 1)) * (3 * L)) :=
            mul_le_mul_of_nonneg_left a2 (by linarith)
    have a4Impl : (W + 2 * rr) * ((W + 1) * (R + δ)) ≤ (W + 2 * rr) * ((W + 1) * (R + 1)) :=
      mul_le_mul_of_nonneg_left a1 hρ.le
    have ackBound_2 : (W + 2 * rr) * (200 * (R + 1 + s * L) * (W + 1) - δ) ≤ (W + 2 * rr) * (submoduleInProof_30 - δ) :=
      mul_le_mul_of_nonneg_left (by linarith) hρ.le
    have ackBound_3 : 1 ≤ (W + 1) * (R + 1) := by nlinarith
    have a7 : (W + 2 * rr) * 1 ≤ (W + 2 * rr) * ((W + 1) * (R + 1)) := mul_le_mul_of_nonneg_left ackBound_3 hρ.le
    have ackBound_5 : (W + 2 * rr) * δ ≤ (W + 2 * rr) * 1 := mul_le_mul_of_nonneg_left hδ1 hρ.le
    have valuationBoundContainsSpecialLe : 0 ≤ (W + 2 * rr) * (s * (W + 1) * L) := by positivity
    linarith
  have : (W + 2 * rr)⁻¹ * ((W + 2 * rr) * ((W + 1) * (R + δ)) + δ + 20 * (W + 2 * rr + 1) * σ * (1 + ℓ) + W + 2)
      ≤ submoduleInProof_30 - δ := by rw [inv_mul_le_iff₀ hρ]; exact key
  linarith

theorem sqrtBound_51 {W rr o δ : ℝ} (hW : 0 ≤ W) (hr : 1 ≤ rr) (ho : 0 ≤ o) (hδ : 0 ≤ δ) :
    (W + 2 * rr)⁻¹ * ((W + 2 * rr) * (Real.sqrt (W + 1) * o + δ) + δ + (2 * (W + 2 * rr) + W + 3) * δ) + δ ≤
      200 * (Real.sqrt (W + 1) * (o + δ)) := by
  have hρ : 0 < W + 2 * rr := by linarith
  have hn : 1 ≤ Real.sqrt (W + 1) := by rw [Real.one_le_sqrt]; linarith
  have key : (W + 2 * rr) * (Real.sqrt (W + 1) * o + δ) + δ + (2 * (W + 2 * rr) + W + 3) * δ ≤
      (W + 2 * rr) * (200 * (Real.sqrt (W + 1) * (o + δ)) - δ) := by
    have b1Impl : (W + 2 * rr) * δ ≤ (W + 2 * rr) * (Real.sqrt (W + 1) * δ) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hδ hn) hρ.le
    have b2Impl : δ ≤ (W + 2 * rr) * δ := le_mul_of_one_le_left hδ (by linarith)
    have b3Impl : (2 * (W + 2 * rr) + W + 3) * δ ≤ 6 * ((W + 2 * rr) * δ) := by nlinarith
    have b4Impl : 0 ≤ (W + 2 * rr) * (Real.sqrt (W + 1) * o) := by positivity
    nlinarith
  have : (W + 2 * rr)⁻¹ * ((W + 2 * rr) * (Real.sqrt (W + 1) * o + δ) + δ + (2 * (W + 2 * rr) + W + 3) * δ)
      ≤ 200 * (Real.sqrt (W + 1) * (o + δ)) - δ := by rw [inv_mul_le_iff₀ hρ]; exact key
  linarith

theorem addLeT {ρ a b W L R T : ℝ} (hρ : 1 ≤ ρ) (hab : a ≤ b) (ha : 0 ≤ a) (hL : 0 ≤ L)
    (hR : 0 ≤ R) (hW : 0 ≤ W) (h : 200 * ρ * (R + 1 + b * L) * (W + 1) ≤ T) :
    200 * (R + 1 + a * L) * (W + 1) ≤ T := by
  have e1 : a * L ≤ b * L := mul_le_mul_of_nonneg_right hab hL
  have e2 : 0 ≤ a * L := mul_nonneg ha hL
  have e3Impl : (R + 1 + a * L) * (W + 1) ≤ (R + 1 + b * L) * (W + 1) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have e4 : 0 ≤ (R + 1 + b * L) * (W + 1) := mul_nonneg (by linarith) (by linarith)
  have e5 : (R + 1 + b * L) * (W + 1) ≤ ρ * ((R + 1 + b * L) * (W + 1)) := le_mul_of_one_le_left e4 hρ
  linarith

end ArtinLSeries.CutOutInWeightImpl.BoxOneLeSqrtTheory
