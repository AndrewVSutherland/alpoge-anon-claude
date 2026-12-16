module
public import P.DiophantineApplications.RationalDistanceSets.RationalDistanceNearLineOrCircle2

@[expose] public section

noncomputable section

namespace Corollaries.RationalDistanceSets

open ComplexConjugate

private lemma addIdentity_881 {a b g₁ g₂ : ℝ} (hn : a * a + b * b ≠ 0)
    (hg : g₁ * g₁ + g₂ * g₂ ≠ 0) (h : a * a + b * b = 2 * (a * g₁ + b * g₂)) :
    a / (a * a + b * b) = (g₁ * b - g₂ * a) / ((a * a + b * b) * (g₁ * g₁ + g₂ * g₂)) * -g₂ +
        g₁ / (2 * (g₁ * g₁ + g₂ * g₂)) ∧
      b / (a * a + b * b) = (g₁ * b - g₂ * a) / ((a * a + b * b) * (g₁ * g₁ + g₂ * g₂)) * g₁ +
        g₂ / (2 * (g₁ * g₁ + g₂ * g₂)) := by
  have hs : a * g₁ + b * g₂ ≠ 0 := fun h₀ => hn (by rw [h, h₀, mul_zero])
  have hg' : g₁ ^ 2 + g₂ ^ 2 ≠ 0 := by rwa [sq, sq]
  rw [h]
  constructor <;> field_simp <;> ring

private lemma mulIdentity_1259 {a b n v₁ v₂ r p₁ p₂ o₁ o₂ : ℝ} (hn : n ≠ 0)
    (h₁ : o₁ + a / n = r * v₁ + p₁) (h₂ : o₂ + b / n = r * v₂ + p₂) :
    a * v₂ - b * v₁ = ((p₁ - o₁) * v₂ - (p₂ - o₂) * v₁) * n := by
  have e₁ : p₁ - o₁ = a / n - r * v₁ := by linarith
  have e₂ : p₂ - o₂ = b / n - r * v₂ := by linarith
  rw [e₁, e₂]
  field_simp
  ring

private lemma aEqAdd_8 {a b v₁ v₂ : ℝ} (hvImpl : v₁ * v₁ + v₂ * v₂ ≠ 0)
    (h : a * v₂ - b * v₁ = 0) :
    a = (a * v₁ + b * v₂) / (v₁ * v₁ + v₂ * v₂) * v₁ ∧
      b = (a * v₁ + b * v₂) / (v₁ * v₁ + v₂ * v₂) * v₂ := by
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, eq_div_iff hvImpl, eq_div_iff hvImpl]
  exact ⟨by linear_combination v₂ * h, by linear_combination -v₁ * h⟩

private lemma addIdentity_971 {a b v₁ v₂ k : ℝ} (hk : k ≠ 0)
    (h : a * v₂ - b * v₁ = k * (a * a + b * b)) :
    (a - v₂ / (2 * k)) * (a - v₂ / (2 * k)) + (b - -v₁ / (2 * k)) * (b - -v₁ / (2 * k)) =
      v₂ / (2 * k) * (v₂ / (2 * k)) + -v₁ / (2 * k) * (-v₁ / (2 * k)) := by
  have e : (a - v₂ / (2 * k)) * (a - v₂ / (2 * k)) + (b - -v₁ / (2 * k)) * (b - -v₁ / (2 * k)) -
      (v₂ / (2 * k) * (v₂ / (2 * k)) + -v₁ / (2 * k) * (-v₁ / (2 * k))) =
      (a * a + b * b) - (a * v₂ - b * v₁) / k := by ring
  rw [h, mul_div_cancel_left₀ _ hk, sub_self] at e
  exact sub_eq_zero.mp e

private def conjInProof_52 (O z : ℂ) : ℂ := O + (conj (z - O))⁻¹

private lemma conjEqZ (O z : ℂ) : conjInProof_52 O (conjInProof_52 O z) = z := by
  simp [conjInProof_52]

private lemma injectiveConj (O : ℂ) : Function.Injective (conjInProof_52 O) :=
  Function.LeftInverse.injective (conjEqZ O)

private lemma conjEqAdd_2 (O z : ℂ) :
    (conjInProof_52 O z).re = O.re + (z.re - O.re) /
      ((z.re - O.re) * (z.re - O.re) + (z.im - O.im) * (z.im - O.im)) := by
  rw [conjInProof_52, Complex.add_re, Complex.inv_re, Complex.normSq_conj, Complex.conj_re,
    Complex.normSq_apply, Complex.sub_re, Complex.sub_im]

private lemma conjEqAdd (O z : ℂ) :
    (conjInProof_52 O z).im = O.im + (z.im - O.im) /
      ((z.re - O.re) * (z.re - O.re) + (z.im - O.im) * (z.im - O.im)) := by
  rw [conjInProof_52, Complex.add_im, Complex.inv_im, Complex.normSq_conj, Complex.conj_im, neg_neg,
    Complex.normSq_apply, Complex.sub_re, Complex.sub_im]

private lemma addNeZero_30 {O z : ℂ} (hz : z ≠ O) :
    (z.re - O.re) * (z.re - O.re) + (z.im - O.im) * (z.im - O.im) ≠ 0 := by
  have h := Complex.normSq_eq_zero.not.mpr (sub_ne_zero.mpr hz)
  rwa [Complex.normSq_apply, Complex.sub_re, Complex.sub_im] at h

private lemma conjEqNorm {O z w : ℂ} (hz : z ≠ O) (hw : w ≠ O) :
    ‖conjInProof_52 O z - conjInProof_52 O w‖ = ‖z - w‖ / (‖z - O‖ * ‖w - O‖) := by
  have hz' : conj (z - O) ≠ 0 := (map_ne_zero _).mpr (sub_ne_zero.mpr hz)
  have hw' : conj (w - O) ≠ 0 := (map_ne_zero _).mpr (sub_ne_zero.mpr hw)
  rw [conjInProof_52, conjInProof_52, add_sub_add_left_eq_sub, inv_sub_inv hz' hw', ← map_sub, ← map_mul,
    norm_div, Complex.norm_conj, Complex.norm_conj, norm_mul, sub_sub_sub_cancel_right,
    norm_sub_rev w z]

private lemma conjEqNormSq {O c z : ℂ} (hz : z ≠ O) (hc : ‖z - c‖ = ‖O - c‖) :
    ∃ r : ℝ, conjInProof_52 O z =
      r * (Complex.I * (c - O)) + (O + (c - O) / ((2 * Complex.normSq (c - O) : ℝ) : ℂ)) := by
  have hn := addNeZero_30 hz
  have encardEuclideanGeometry : (z.re - O.re) * (z.re - O.re) + (z.im - O.im) * (z.im - O.im) =
      2 * ((z.re - O.re) * (c.re - O.re) + (z.im - O.im) * (c.im - O.im)) := by
    have h := congrArg (· ^ 2) hc
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im] at h
    linear_combination h
  have hg : (c.re - O.re) * (c.re - O.re) + (c.im - O.im) * (c.im - O.im) ≠ 0 := by
    intro h
    have h₁ : c.re - O.re = 0 := by
      nlinarith [mul_self_nonneg (c.re - O.re), mul_self_nonneg (c.im - O.im)]
    have h₂ : c.im - O.im = 0 := by
      nlinarith [mul_self_nonneg (c.re - O.re), mul_self_nonneg (c.im - O.im)]
    apply hn
    rw [encardEuclideanGeometry, h₁, h₂]
    ring
  obtain ⟨h₁, h₂⟩ := addIdentity_881 hn hg encardEuclideanGeometry
  refine ⟨((c.re - O.re) * (z.im - O.im) - (c.im - O.im) * (z.re - O.re)) /
    (((z.re - O.re) * (z.re - O.re) + (z.im - O.im) * (z.im - O.im)) *
      ((c.re - O.re) * (c.re - O.re) + (c.im - O.im) * (c.im - O.im))), ?_⟩
  apply Complex.ext
  · simp only [conjEqAdd_2, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.div_ofReal_re, Complex.sub_re,
      Complex.sub_im, Complex.normSq_apply]
    linear_combination h₁
  · simp only [conjEqAdd, Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.div_ofReal_im, Complex.sub_re,
      Complex.sub_im, Complex.normSq_apply]
    linear_combination h₂

private lemma collinearEuclideanGeometry {O : ℂ} {U A : Set ℂ}
    (hA : Collinear ℝ A) (hU : ∀ z ∈ U, z ≠ O → conjInProof_52 O z ∈ A) :
    Collinear ℝ U ∨ EuclideanGeometry.Cospherical U := by
  obtain ⟨p, v, hp⟩ := (collinear_iff_exists_forall_eq_smul_vadd A).1 hA
  have hU' : ∀ z ∈ U, z ≠ O → ∃ r : ℝ, conjInProof_52 O z = r * v + p := fun z hz hzO => by
    obtain ⟨r, hr⟩ := hp _ (hU z hz hzO)
    exact ⟨r, by rw [hr, vadd_eq_add, Complex.real_smul]⟩
  rcases eq_or_ne v 0 with rfl | hvImpl
  · refine Or.inl ((collinear_pair ℝ O (conjInProof_52 O p)).subset fun z hz => ?_)
    by_cases hzO : z = O
    · exact Or.inl hzO
    obtain ⟨r, hr⟩ := hU' z hz hzO
    rw [mul_zero, zero_add] at hr
    refine Or.inr ?_
    rw [← hr, conjEqZ]
    exact Set.mem_singleton z
  obtain ⟨k, hk⟩ : ∃ k : ℝ, k = (p.re - O.re) * v.im - (p.im - O.im) * v.re := ⟨_, rfl⟩
  have hPowIdentity_9 : ∀ z ∈ U, (z.re - O.re) * v.im - (z.im - O.im) * v.re =
      k * ((z.re - O.re) * (z.re - O.re) + (z.im - O.im) * (z.im - O.im)) := fun z hz => by
    by_cases hzO : z = O
    · simp [hzO]
    obtain ⟨r, hr⟩ := hU' z hz hzO
    have h₁ := congrArg Complex.re hr
    have h₂ := congrArg Complex.im hr
    simp only [conjEqAdd_2, conjEqAdd, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero] at h₁ h₂
    rw [hk]
    linear_combination mulIdentity_1259 (addNeZero_30 hzO) h₁ h₂
  have submoduleZMod_125 : v.re * v.re + v.im * v.im ≠ 0 := by
    have h := Complex.normSq_eq_zero.not.mpr hvImpl
    rwa [Complex.normSq_apply] at h
  rcases eq_or_ne k 0 with hk₀ | hk₀
  · refine Or.inl ((collinear_iff_exists_forall_eq_smul_vadd U).2 ⟨O, v, fun z hz => ?_⟩)
    have h := hPowIdentity_9 z hz
    rw [hk₀, zero_mul] at h
    obtain ⟨h₁, h₂⟩ := aEqAdd_8 submoduleZMod_125 h
    refine ⟨((z.re - O.re) * v.re + (z.im - O.im) * v.im) / (v.re * v.re + v.im * v.im), ?_⟩
    rw [vadd_eq_add, Complex.real_smul]
    apply Complex.ext
    · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
      linear_combination h₁
    · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
      linear_combination h₂
  · refine Or.inr ⟨O + ⟨v.im / (2 * k), -v.re / (2 * k)⟩,
      ‖(⟨v.im / (2 * k), -v.re / (2 * k)⟩ : ℂ)‖, fun z hz => ?_⟩
    have h := addIdentity_971 hk₀ (hPowIdentity_9 z hz)
    rw [dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm,
      Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im]
    linear_combination h

theorem hBEncard : CorollariesCondition_376 := by
  intro B hL S T hS hTS hB hT
  have hB' : (B : ℕ∞) < T.encard := lt_of_le_of_lt (Nat.cast_le.mpr (Nat.le_succ B)) hB
  rcases hT with hT | ⟨c, ρ, hc⟩
  · obtain ⟨T', hIsSquare, hcard, hT'⟩ := hL S T hS hTS hB' hT
    exact ⟨T', hIsSquare, hcard, Or.inl hT'⟩
  obtain ⟨O, hOT⟩ := Set.nonempty_of_encard_ne_zero (pos_of_gt hB').ne'
  have hordBound := hTS hOT
  have logHeightLeNum : CorollariesCondition_6 (conjInProof_52 O '' (S \ {O})) := by
    rintro _ ⟨z, ⟨hCoeffMemS, hzO⟩, rfl⟩ _ ⟨w, ⟨hwS, hwO⟩, rfl⟩
    obtain ⟨q, hq⟩ := hS z hCoeffMemS w hwS
    obtain ⟨q₁, hq₁⟩ := hS z hCoeffMemS O hordBound
    obtain ⟨q₂, hq₂⟩ := hS w hwS O hordBound
    refine ⟨q / (q₁ * q₂), ?_⟩
    rw [conjEqNorm hzO hwO, hq, hq₁, hq₂]
    push_cast
    rfl
  have hLogBound_36 : Collinear ℝ (conjInProof_52 O '' (T \ {O})) := by
    refine (collinear_iff_exists_forall_eq_smul_vadd _).2
      ⟨O + (c - O) / ((2 * Complex.normSq (c - O) : ℝ) : ℂ), Complex.I * (c - O), ?_⟩
    rintro _ ⟨z, ⟨hzT, hzO⟩, rfl⟩
    have hzcImpl : ‖z - c‖ = ‖O - c‖ := by
      rw [← Complex.dist_eq, ← Complex.dist_eq, hc z hzT, hc O hOT]
    obtain ⟨r, hr⟩ := conjEqNormSq hzO hzcImpl
    exact ⟨r, by rw [hr, vadd_eq_add, Complex.real_smul]⟩
  have hcard : (B : ℕ∞) < (conjInProof_52 O '' (T \ {O})).encard := by
    rw [(injectiveConj O).encard_image]
    refine lt_of_not_ge fun h => hB.not_ge ?_
    rw [← Set.encard_sdiff_singleton_add_one hOT]
    push_cast
    gcongr
  obtain ⟨T'', hTHT_2, hTHT, hT''⟩ :=
    hL _ _ logHeightLeNum (Set.image_mono fun z hz => ⟨hTS hz.1, hz.2⟩) hcard hLogBound_36
  refine ⟨{z ∈ S | z = O ∨ conjInProof_52 O z ∈ T''}, fun z hz => hz.1, ?_,
    collinearEuclideanGeometry hT'' fun z hz hzO => hz.2.resolve_left hzO⟩
  calc (S \ {z ∈ S | z = O ∨ conjInProof_52 O z ∈ T''}).encard
      = (conjInProof_52 O '' (S \ {z ∈ S | z = O ∨ conjInProof_52 O z ∈ T''})).encard :=
        ((injectiveConj O).encard_image _).symm
    _ ≤ (conjInProof_52 O '' (S \ {O}) \ T'').encard := by
      refine Set.encard_le_encard ?_
      rintro _ ⟨z, ⟨hCoeffMemS, hz⟩, rfl⟩
      obtain ⟨hzO, hzT⟩ := not_or.mp fun h => hz ⟨hCoeffMemS, h⟩
      exact ⟨⟨z, ⟨hCoeffMemS, hzO⟩, rfl⟩, hzT⟩
    _ ≤ 4 := hTHT

end Corollaries.RationalDistanceSets
