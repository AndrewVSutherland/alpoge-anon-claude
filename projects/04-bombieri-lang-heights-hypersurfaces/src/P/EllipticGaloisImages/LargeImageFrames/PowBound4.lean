module
public import P.EllipticGaloisImages.LargeImageFrames.Frame

@[expose] public section

namespace Corollaries.LargeModPImage


theorem powBoundInProof_937 {p : ℕ} (hp : 10 ^ 40 ≤ p) :
    (p : ℝ) ^ (1 / 4 : ℝ) / 4 ≤ (⌊(p : ℝ) ^ (1 / 4 : ℝ)⌋₊ : ℝ) / 3 - 10 ^ 8 := by
  set x : ℝ := (p : ℝ) ^ (1 / 4 : ℝ) with hx
  have hOrderBound : (10 : ℝ) ^ 10 = ((10 : ℝ) ^ 40) ^ (1 / 4 : ℝ) := by
    rw [show (10 : ℝ) ^ 40 = ((10 : ℝ) ^ 10) ^ (4 : ℝ) by norm_num,
      ← Real.rpow_mul (by norm_num)]
    norm_num
  have hPowLeS_5 : (10 : ℝ) ^ 10 ≤ x := by
    rw [hOrderBound, hx]
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hp) (by norm_num)
  have hfl : x - 1 < (⌊x⌋₊ : ℝ) := Nat.sub_one_lt_floor x
  norm_num at hPowLeS_5 ⊢
  linarith

end Corollaries.LargeModPImage
