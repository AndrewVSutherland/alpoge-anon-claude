import P.PointedCurveHeights.ExplicitDiscriminantFamilies.PowLeProd
import P.PointedCurveHeights.ExplicitDiscriminantFamilies.ProdIdentity
import P.PointedCurveHeights.ExplicitDiscriminantFamilies.IoiEqProd

noncomputable section

open NumberField Module Polynomial

namespace Arithmetic.MilnorWood.CosSinDistCondition
open CoversAndRothBounds

open IoiCondition in
theorem hBOneLePow : IoiCondition := by
  intro e he
  have hn : 0 < 2 * e := by omega
  obtain ⟨B, hB, hB'⟩ := powLeProd_2 hn
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = 4 ^ (2 * (2 * e) + 1) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = (2 ^ (2 * e + 1)) ^ (2 * e + 1) := ⟨_, rfl⟩
  have ha1Impl : 1 ≤ a := ha ▸ one_le_pow₀ (by norm_num)
  have hb1 : 1 ≤ b := hb ▸ one_le_pow₀ (one_le_pow₀ one_le_two)
  have hab : 1 ≤ a * b := one_le_mul_of_one_le_of_one_le ha1Impl hb1
  have hle : B ≤ a * b * B := le_mul_of_one_le_left (by linarith) hab
  refine ⟨a * b * B, hB.trans hle, fun t ht => ?_⟩
  have ht0Impl : 0 < t := by linarith
  have htc : (t : ℂ) ≠ 0 := by exact_mod_cast ht0Impl.ne'
  obtain ⟨z, hz⟩ := liftEqProd hn (t : ℂ)
  obtain ⟨h1, h2⟩ := hB' t (hle.trans ht) z hz
  have h3 := ioiEqProd hn (even_two_mul e) htc hz
  rw [Complex.norm_real, Real.norm_of_nonneg ht0Impl.le, ← ha, ← hb] at h3
  have hP : 0 ≤ ∏ i, ∏ j ∈ Finset.Ioi i, ‖ioiCondition (z i) - ioiCondition (z j)‖ ^ 2 := by positivity
  have hQ : 0 ≤ ∏ i, ‖((2 * e : ℕ) : ℂ) + 2 * z i - (2 * e : ℕ) * z i ^ 2‖ := by positivity
  have hlowImpl : t ≤ a * b * B * ∏ i, ∏ j ∈ Finset.Ioi i, ‖ioiCondition (z i) - ioiCondition (z j)‖ ^ 2 := by
    generalize ∏ i, ∏ j ∈ Finset.Ioi i, ‖ioiCondition (z i) - ioiCondition (z j)‖ ^ 2 = P at *
    generalize ∏ i, ‖((2 * e : ℕ) : ℂ) + 2 * z i - (2 * e : ℕ) * z i ^ 2‖ = Q at *
    refine le_of_mul_le_mul_left ?_ ht0Impl
    calc t * t = t ^ 2 := (sq t).symm
      _ ≤ B * Q := h1
      _ ≤ B * (b * Q) := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hQ hb1) (by linarith)
      _ = t * (a * B * P) := by rw [← h3]; ring
      _ ≤ t * (a * b * B * P) := by gcongr; exact le_mul_of_one_le_right (by linarith) hb1
  refine ⟨fun i => ioiCondition (z i), prodIdentity_50 htc hz fun i j hij => ?_, hlowImpl, ?_⟩
  · by_contra hNeInProof
    have h0 : ‖ioiCondition (z i) - ioiCondition (z j)‖ = 0 := norm_eq_zero.2 (sub_eq_zero.2 hij)
    rw [ioiEqUniv fun i => ioiCondition (z i), Finset.prod_eq_zero (Finset.mem_univ i)
      (Finset.prod_eq_zero (Finset.mem_erase.2 ⟨Ne.symm hNeInProof, Finset.mem_univ j⟩) h0)] at hlowImpl
    linarith
  · generalize ∏ i, ∏ j ∈ Finset.Ioi i, ‖ioiCondition (z i) - ioiCondition (z j)‖ ^ 2 = P at *
    generalize ∏ i, ‖((2 * e : ℕ) : ℂ) + 2 * z i - (2 * e : ℕ) * z i ^ 2‖ = Q at *
    refine le_of_mul_le_mul_left ?_ ht0Impl
    calc t * P ≤ t * a * P := by gcongr; exact le_mul_of_one_le_right ht0Impl.le ha1Impl
      _ = b * Q := h3
      _ ≤ b * (B * t ^ 2) := by gcongr
      _ ≤ a * (b * (B * t ^ 2)) := le_mul_of_one_le_left (by positivity) ha1Impl
      _ = t * (a * b * B * t) := by ring

end Arithmetic.MilnorWood.CosSinDistCondition
