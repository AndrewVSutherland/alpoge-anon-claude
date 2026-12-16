module
public import P.DiophantineApplications.RationalDistanceHeights.LiftCondition

@[expose] public section

noncomputable section

namespace Corollaries.EffectiveNumberFieldBounds

open Metric Arithmetic.V.EffectiveForm

section Normed

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem ballInclusionInProof_6 {e : E} (he : ‖e‖ = 1) (x : E)
    {ρ : ℝ} (hρ : 0 < ρ) {T : Set E} {N : ℕ} (hT : T.encard ≤ N) :
    ∃ y, ball y (ρ / (N + 1)) ⊆ ball x ρ \ T := by
  set r := ρ / (N + 1) with hr
  have hN : (0 : ℝ) < N + 1 := by positivity
  have hr0 : 0 < r := by positivity
  let c : Fin (N + 1) → E := fun k => x + ((2 * (k : ℝ) - N) * r) • e
  have hcx (k : Fin (N + 1)) : dist (c k) x ≤ N * r := by
    have hk : (k : ℝ) ≤ N := by exact_mod_cast Nat.lt_succ_iff.mp k.isLt
    have hk0Impl : (0 : ℝ) ≤ k := by positivity
    simp only [c, dist_eq_norm, add_sub_cancel_left, norm_smul, he, mul_one, Real.norm_eq_abs,
      abs_mul, abs_of_pos hr0]
    gcongr
    rw [abs_le]
    constructor <;> linarith
  have hsub (k : Fin (N + 1)) : ball (c k) r ⊆ ball x ρ := by
    intro z hz
    rw [mem_ball] at hz ⊢
    calc dist z x ≤ dist z (c k) + dist (c k) x := dist_triangle _ _ _
      _ < r + N * r := by linarith [hcx k]
      _ = ρ := by rw [hr]; field_simp; ring
  by_contra hNeInProof
  push Not at hNeInProof
  have rangeInProof_117 (k : Fin (N + 1)) : ∃ z ∈ ball (c k) r, z ∈ T := by
    obtain ⟨z, hz, hzT⟩ := Set.not_subset.mp (hNeInProof (c k))
    refine ⟨z, hz, ?_⟩
    by_contra h
    exact hzT ⟨hsub k hz, h⟩
  choose t htc htT using rangeInProof_117
  have hinj : Function.Injective t := by
    intro k l existsDenCast
    by_contra hne'
    have hKlEqLog : (1 : ℝ) ≤ |(k : ℝ) - l| := by
      rcases lt_or_gt_of_ne hne' with h | h
      · rw [abs_sub_comm, abs_of_pos (sub_pos.mpr (by exact_mod_cast h : (k : ℝ) < l))]
        have : (k : ℕ) + 1 ≤ l := h
        have : (k : ℝ) + 1 ≤ l := by exact_mod_cast this
        linarith
      · rw [abs_of_pos (sub_pos.mpr (by exact_mod_cast h : (l : ℝ) < k))]
        have : (l : ℕ) + 1 ≤ k := h
        have : (l : ℝ) + 1 ≤ k := by exact_mod_cast this
        linarith
    have hd : dist (c k) (c l) = 2 * r * |(k : ℝ) - l| := by
      simp only [c, dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, norm_smul, he, mul_one,
        Real.norm_eq_abs]
      rw [show (2 * (k : ℝ) - N) * r - (2 * l - N) * r = 2 * r * (k - l) by ring, abs_mul,
        abs_of_pos (by positivity : (0 : ℝ) < 2 * r)]
    have h1 := mem_ball.mp (htc k)
    have h2 := mem_ball.mp (htc l)
    have : dist (c k) (c l) < 2 * r := by
      calc dist (c k) (c l) ≤ dist (c k) (t k) + dist (t l) (c l) := by
            rw [existsDenCast]; exact dist_triangle _ _ _
        _ < r + r := by rw [dist_comm] at h1; linarith
        _ = 2 * r := by ring
    rw [hd] at this
    nlinarith
  have hle : ((N + 1 : ℕ) : ℕ∞) ≤ N := by
    calc ((N + 1 : ℕ) : ℕ∞) = (Set.range t).encard := by
          rw [hinj.encard_range]; simp
      _ ≤ T.encard := Set.encard_le_encard (Set.range_subset_iff.mpr htT)
      _ ≤ N := hT
  exact absurd (by exact_mod_cast hle : N + 1 ≤ N) (by omega)

private theorem ballNeR {φ : E → ℝ}
    (hφ : ∀ u v, |φ u - φ v| ≤ dist u v) {x e : E} (he : ‖e‖ = 1)
    (hEqInProof_44 : ∀ s : ℝ, 0 ≤ s → φ (x + s • e) = φ x + s) (r : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ y, ball y (ρ / 4) ⊆ ball x ρ ∧ ∀ z ∈ ball y (ρ / 4), φ z ≠ r := by
  have hdist (s : ℝ) (hs : 0 ≤ s) : dist (x + s • e) x = s := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, he, mul_one, Real.norm_eq_abs,
      abs_of_nonneg hs]
  have hinImpl (s : ℝ) (hs : 0 ≤ s) (hSStrictBound_2 : s ≤ 3 * ρ / 4) : ball (x + s • e) (ρ / 4) ⊆ ball x ρ := by
    intro z hz
    rw [mem_ball] at hz ⊢
    linarith [dist_triangle z (x + s • e) x, hdist s hs]
  by_cases h : r ≤ φ x + ρ / 2
  · refine ⟨x + (3 * ρ / 4) • e, hinImpl _ (by positivity) le_rfl, fun z hz => ?_⟩
    have h1 := (abs_le.mp (hφ z (x + (3 * ρ / 4) • e))).1
    rw [hEqInProof_44 _ (by positivity)] at h1
    linarith [mem_ball.mp hz]
  · refine ⟨x + (ρ / 4) • e, hinImpl _ (by positivity) (by linarith), fun z hz => ?_⟩
    have h1 := (abs_le.mp (hφ z (x + (ρ / 4) • e))).2
    rw [hEqInProof_44 _ (by positivity)] at h1
    linarith [mem_ball.mp hz]

end Normed

private theorem ballInclusionInProof_7 {Γ : Set (EuclideanSpace ℝ (Fin 2))}
    (hΓ : IsLineOrCircle Γ) (x : EuclideanSpace ℝ (Fin 2)) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ y, ball y (ρ / 4) ⊆ ball x ρ ∧ ∀ z ∈ ball y (ρ / 4), z ∉ Γ := by
  rcases hΓ with ⟨a, b, c, hab, rfl⟩ | ⟨c, r, -, rfl⟩
  · set v : EuclideanSpace ℝ (Fin 2) := !₂[a, b]
    have hvImpl : v ≠ 0 := by
      intro h
      rcases hab with ha | hb
      · exact ha (by simpa [v] using congrArg (· 0) h)
      · exact hb (by simpa [v] using congrArg (· 1) h)
    set n : EuclideanSpace ℝ (Fin 2) := ‖v‖⁻¹ • v
    have hn : ‖n‖ = 1 := norm_smul_inv_norm hvImpl
    have hφ (u w : EuclideanSpace ℝ (Fin 2)) : |inner ℝ n u - inner ℝ n w| ≤ dist u w := by
      rw [← inner_sub_right, dist_eq_norm]
      simpa [hn] using abs_real_inner_le_norm n (u - w)
    have hEqInProof_44 (s : ℝ) (_ : 0 ≤ s) : inner ℝ n (x + s • n) = inner ℝ n x + s := by
      rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hn]
      ring
    obtain ⟨y, hy, hNeInProof⟩ := ballNeR hφ hn hEqInProof_44 (‖v‖⁻¹ * c) hρ
    refine ⟨y, hy, fun z hz hZMembership_4 => hNeInProof z hz ?_⟩
    have hz : a * z 0 + b * z 1 = c := hZMembership_4
    have hValuationEqOne_3 : inner ℝ v z = a * z 0 + b * z 1 := by
      simp [v, PiLp.inner_apply, Fin.sum_univ_two, mul_comm]
    rw [real_inner_smul_left, hValuationEqOne_3, hz]
  · obtain ⟨e, he, hxe⟩ : ∃ e : EuclideanSpace ℝ (Fin 2), ‖e‖ = 1 ∧ x - c = ‖x - c‖ • e := by
      by_cases hxc : x = c
      · obtain ⟨e, he⟩ := exists_norm_eq (EuclideanSpace ℝ (Fin 2)) zero_le_one
        exact ⟨e, he, by simp [hxc]⟩
      · have hLeTransIdentity_46 : x - c ≠ 0 := sub_ne_zero.mpr hxc
        refine ⟨‖x - c‖⁻¹ • (x - c), norm_smul_inv_norm hLeTransIdentity_46, ?_⟩
        rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hLeTransIdentity_46), one_smul]
    have hEqInProof_44 (s : ℝ) (hs : 0 ≤ s) : dist (x + s • e) c = dist x c + s := by
      rw [dist_eq_norm, dist_eq_norm, show x + s • e - c = (‖x - c‖ + s) • e by
        rw [add_smul, ← hxe]; abel, norm_smul, he, mul_one, Real.norm_eq_abs,
        abs_of_nonneg (by positivity)]
    obtain ⟨y, hy, hNeInProof⟩ :=
      ballNeR (fun u w => abs_dist_sub_le u w c) he hEqInProof_44 r hρ
    exact ⟨y, hy, fun z hz hZMembership_4 => hNeInProof z hz (mem_sphere.mp hZMembership_4)⟩

theorem liftCondition_88 : LiftCondition_202 := by
  intro G G' hL hC g S p hp x ρ hρ
  have hG : G g ≤ G' g := hL.le (i := 1) (by simp) (by norm_num)
  have memComplSingletonIff_6 : 19 ≤ G' g := hL.le ((hL.1.powBoundInProof_7 g).trans' (by norm_num)) (by norm_num)
  have hElimDistinctEqMonoLeft {N : ℕ} (hN : N ≤ G' g) : ρ / (G' g + 1) ≤ ρ / (N + 1) := by
    gcongr
  obtain ⟨e, he⟩ := exists_norm_eq (EuclideanSpace ℝ (Fin 2)) zero_le_one
  rcases hC g S p hp with ⟨Γ, hΓ, hT⟩ | hS
  · obtain ⟨y₀, hy₀, hBallInclusion⟩ := ballInclusionInProof_7 hΓ x hρ
    obtain ⟨y, hy⟩ := ballInclusionInProof_6 he y₀ (by positivity : 0 < ρ / 4)
      (N := 4) (by exact_mod_cast hT)
    refine ⟨y, fun z hz => ?_⟩
    have hr : ρ / (G' g + 1) ≤ ρ / 4 / ((4 : ℕ) + 1) := by
      calc ρ / (G' g + 1) ≤ ρ / ((19 : ℕ) + 1) := hElimDistinctEqMonoLeft memComplSingletonIff_6
        _ = ρ / 4 / ((4 : ℕ) + 1) := by norm_num; ring
    obtain ⟨h1, h2⟩ := hy (ball_subset_ball hr hz)
    exact ⟨hy₀ h1, fun hCoeffMemS => h2 ⟨hCoeffMemS, hBallInclusion z h1⟩⟩
  · obtain ⟨y, hy⟩ := ballInclusionInProof_6 he x hρ hS
    exact ⟨y, (ball_subset_ball (hElimDistinctEqMonoLeft hG)).trans hy⟩

end Corollaries.EffectiveNumberFieldBounds
