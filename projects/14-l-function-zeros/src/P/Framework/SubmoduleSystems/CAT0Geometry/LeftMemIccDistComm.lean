module

public import P.Framework.SubmoduleSystems.CAT0Geometry.DistBound2

@[expose] public section

open Filter Topology Set
namespace ArithmeticProofFramework.IsCompleteCAT0.MetricSpaceMidTheory
variable {X : Type*} [MetricSpace X] [IsCompleteCAT0 X]

def valuationPrimes (z x y : X) (t : ℝ) : Prop :=
  dist z (geodesicPoint x y t) ^ 2 = (1 - t) * dist z x ^ 2 + t * dist z y ^ 2 - t * (1 - t) * dist x y ^ 2

theorem valuationPrimes.symm {z x y : X} {t : ℝ} (h : valuationPrimes z x y t) (ht : t ∈ Icc (0:ℝ) 1) :
    valuationPrimes z y x (1 - t) := by
  unfold valuationPrimes at *
  rw [← subIdentity_58 x y ht, h, dist_comm y x]
  ring

theorem valuationPrimes.lamInProof_2 {z x y : X} {τ t : ℝ} (h : valuationPrimes z x y τ) (h0 : 0 < τ) (hle : τ ≤ t)
    (h1 : t ≤ 1) : valuationPrimes z x y t := by
  have ht0Impl : 0 < t := h0.trans_le hle
  have ht : t ∈ Icc (0:ℝ) 1 := ⟨ht0Impl.le, h1⟩
  obtain ⟨u, hu0, hu1, rfl⟩ : ∃ u, 0 < u ∧ u ≤ 1 ∧ τ = u * t :=
    ⟨τ / t, div_pos h0 ht0Impl, (div_le_one ht0Impl).2 hle, (div_mul_cancel₀ τ ht0Impl.ne').symm⟩
  have hg : geodesicPoint x (geodesicPoint x y t) u = geodesicPoint x y (u * t) := by
    simpa [xIdentity_64] using addIdentity_251 x y (r := 0) ⟨le_rfl, zero_le_one⟩ ht ⟨hu0.le, hu1⟩
  have h2 := dist_sq_geodesicPoint_le x (geodesicPoint x y t) z ⟨hu0.le, hu1⟩
  unfold valuationPrimes at *
  rw [hg, distIdentity_13 x y ht, h] at h2
  exact le_antisymm (dist_sq_geodesicPoint_le x y z ht) (le_of_mul_le_mul_left (by linarith) hu0)

theorem valuationPrimes.all {z x y : X} {τ t : ℝ} (h : valuationPrimes z x y τ) (hτ : τ ∈ Ioo (0:ℝ) 1)
    (ht : t ∈ Icc (0:ℝ) 1) : valuationPrimes z x y t := by
  rcases le_total τ t with hle | hle
  · exact h.lamInProof_2 hτ.1 hle ht.2
  · have hs := (h.symm (Ioo_subset_Icc_self hτ)).lamInProof_2 (t := 1 - t) (by linarith [hτ.2])
      (by linarith) (by linarith [ht.1])
    simpa using hs.symm ⟨by linarith [ht.2], by linarith [ht.1]⟩

private lemma nLeE {N E K : ℝ} (h : ∀ t ∈ Ioc (0:ℝ) 1, N ≤ E + t * K) : N ≤ E := by
  refine ge_of_tendsto (?_ : Tendsto (fun t : ℝ => E + t * K) (𝓝[>] 0) (𝓝 E)) ?_
  · exact ((by fun_prop : Continuous fun t : ℝ => E + t * K).tendsto' 0 E (by simp)).mono_left
      nhdsWithin_le_nhds
  · filter_upwards [Ioc_mem_nhdsGT one_pos] with t ht using h t ht

theorem iooMembership_2 : (1 / 2 : ℝ) ∈ Ioo (0:ℝ) 1 := ⟨by norm_num, by norm_num⟩

theorem valuationPrimes.valuationPrimes_3 {z x y : X} (h : valuationPrimes z x y (1 / 2)) : valuationPrimes y z x (1 / 2) := by
  unfold valuationPrimes
  refine le_antisymm (dist_sq_geodesicPoint_le z x y latticeIffDen) ?_
  apply nLeE (K := dist y (geodesicPoint z x (1 / 2)) * dist x y
    + (dist z y ^ 2 + 3 * dist x y ^ 2 - dist z x ^ 2) / 4)
  intro t ht
  have ht' : t ∈ Icc (0:ℝ) 1 := Ioc_subset_Icc_self ht
  obtain ⟨p, hp⟩ : ∃ p, p = geodesicPoint x y t := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = geodesicPoint z p (1 / 2) := ⟨_, rfl⟩
  have hE : dist z p ^ 2
      = (1 - t) * dist z x ^ 2 + t * dist z y ^ 2 - t * (1 - t) * dist x y ^ 2 :=
    hp ▸ h.all iooMembership_2 ht'
  have hxp : dist x p = t * dist x y := hp ▸ distIdentity_13 x y ht'
  have hX := dist_sq_geodesicPoint_le z p x latticeIffDen
  have hL := dist_sq_geodesicPoint_le x y r ht'
  have hrp : dist r p = (1 - 1 / 2) * dist z p := hr ▸ distIdentity_16 z p latticeIffDen
  have hrn : dist r (geodesicPoint z x (1 / 2)) ≤ 1 / 2 * dist p x := hr ▸ distBound_170 z p x latticeIffDen
  rw [← hp, hrp] at hL
  rw [← hr, hxp, dist_comm x z, dist_comm x r] at hX
  have hDist_11 : (1 - 1 / 2) * dist z y ^ 2 + 1 / 2 * ((1 - t) * dist x y) ^ 2
      - 1 / 2 * (1 - 1 / 2) * dist z p ^ 2 ≤ dist y r ^ 2 := by
    refine le_of_mul_le_mul_left ?_ ht.1
    rw [dist_comm r y] at hL
    nlinarith [hL, mul_le_mul_of_nonneg_left hX (sub_nonneg.2 ht.2), hE]
  have htriImpl : dist y r ≤ dist y (geodesicPoint z x (1 / 2)) + 1 / 2 * (t * dist x y) := by
    linarith [dist_triangle y (geodesicPoint z x (1 / 2)) r, dist_comm r (geodesicPoint z x (1 / 2)), dist_comm p x]
  rw [dist_comm y z, dist_comm y x]
  nlinarith [pow_le_pow_left₀ dist_nonneg htriImpl 2, hDist_11, hE]

theorem valuationPrimes.toAffinePoint_22 {z x y : X} {τ t : ℝ} (h : valuationPrimes z x y τ) (hτ : τ ∈ Ioo (0:ℝ) 1)
    (ht : t ∈ Icc (0:ℝ) 1) : valuationPrimes y z x t :=
  (h.all hτ latticeIffDen).valuationPrimes_3.all iooMembership_2 ht

theorem distIdentity_60 {x y z : X} {τ : ℝ} (hτ : τ ∈ Ioo (0:ℝ) 1) (h : valuationPrimes z x y τ) {s t : ℝ}
    (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) : dist (geodesicPoint z x s) (geodesicPoint z y t) ^ 2 =
      s ^ 2 * dist z x ^ 2 + t ^ 2 * dist z y ^ 2
        - s * t * (dist z x ^ 2 + dist z y ^ 2 - dist x y ^ 2) := by
  have hs2Impl : s / 2 ∈ Icc (0:ℝ) 1 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hg : geodesicPoint z (geodesicPoint z x s) (1 / 2) = geodesicPoint z x (s / 2) := by
    simpa [xIdentity_64, div_eq_inv_mul] using
      addIdentity_251 z x (r := 0) ⟨le_rfl, zero_le_one⟩ hs latticeIffDen
  have e2 : dist y (geodesicPoint z x s) ^ 2 = _ := h.toAffinePoint_22 hτ hs
  have hA : valuationPrimes y z (geodesicPoint z x s) (1 / 2) := by
    have e1 : dist y (geodesicPoint z x (s / 2)) ^ 2 = _ := h.toAffinePoint_22 hτ hs2Impl
    unfold valuationPrimes
    rw [hg, e1, e2, distIdentity_13 z x hs]
    ring
  have hR : dist (geodesicPoint z x s) (geodesicPoint y z (1 - t)) ^ 2 = _ :=
    hA.toAffinePoint_22 iooMembership_2 ⟨by linarith [ht.2], by linarith [ht.1]⟩
  rw [subIdentity_58 z y ht, hR, dist_comm (geodesicPoint z x s) y, e2, dist_comm (geodesicPoint z x s) z,
    distIdentity_13 z x hs, dist_comm y z, dist_comm y x]
  ring

end ArithmeticProofFramework.IsCompleteCAT0.MetricSpaceMidTheory
