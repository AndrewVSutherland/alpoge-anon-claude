import P.MilnorWoodMethod.VolumePositivity.DiamondLowerBound

namespace Arithmetic.MilnorWood.VolumePositivity

open Filter Topology Set Metric

variable {ι : Type} [Fintype ι] [DecidableEq ι] {i₀ : ι} {v : (ι → ℝ) → ℝ} {D : Set (ι → ℝ)}

omit [Fintype ι] in
private lemma singleLeAdd (hnn : ∀ x, 0 ≤ v x) (hmono : Monotone v)
    (hcont : ∀ x, Tendsto (fun ε : ℝ => v (x + Pi.single i₀ ε)) (𝓝[>] 0) (𝓝 (v x)))
    (hsup : ∀ x, 0 < v x → ∀ ε > (0 : ℝ), ∃ b ∈ D, ∀ i t,
      v x + t * b i ≤ v (x + Pi.single i₀ ε + Pi.single i t))
    (w : ι → ℝ) (i : ι) {t : ℝ} (ht : 0 ≤ t) :
    v w - v (w - Pi.single i t) ≤ t * v (w + fun _ => 2) := by
  rcases (hnn w).eq_or_lt with h0 | hpos
  · rw [← h0]
    have := hnn (w - Pi.single i t)
    have := mul_nonneg ht (hnn (w + fun _ => 2))
    linarith
  · have finsuppSingle_53 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < 1 := nhdsWithin_le_nhds (gt_mem_nhds one_pos)
    have logHeightLeFinrank : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        v w - t * v (w + fun _ => 2) ≤ v (w - Pi.single i t + Pi.single i₀ ε) := by
      filter_upwards [self_mem_nhdsWithin, finsuppSingle_53] with ε hε hSubMemPow
      obtain ⟨b, -, hb⟩ := hsup w hpos ε hε
      have h1 := hb i 1
      have h2 := hb i (-t)
      have hle : w + Pi.single i₀ ε + Pi.single i 1 ≤ w + fun _ => 2 := by
        intro j
        simp only [Pi.add_apply, Pi.single_apply]
        have : (0 : ℝ) < ε := hε
        split_ifs <;> linarith
      have h3 := hmono hle
      have heq : w + Pi.single i₀ ε + Pi.single i (-t) = w - Pi.single i t + Pi.single i₀ ε := by
        ext j
        simp only [Pi.add_apply, Pi.sub_apply, Pi.single_apply]
        split_ifs <;> ring
      rw [heq] at h2
      have hbiImpl : b i ≤ v (w + fun _ => 2) - v w := by linarith
      have := mul_le_mul_of_nonneg_left hbiImpl ht
      have := mul_nonneg ht (hnn w)
      linarith
    have := ge_of_tendsto (hcont (w - Pi.single i t)) logHeightLeFinrank
    linarith

omit [Fintype ι] in
private lemma singleLeCard (hnn : ∀ x, 0 ≤ v x) (hmono : Monotone v)
    (hcont : ∀ x, Tendsto (fun ε : ℝ => v (x + Pi.single i₀ ε)) (𝓝[>] 0) (𝓝 (v x)))
    (hsup : ∀ x, 0 < v x → ∀ ε > (0 : ℝ), ∃ b ∈ D, ∀ i t,
      v x + t * b i ≤ v (x + Pi.single i₀ ε + Pi.single i t))
    (u : ι → ℝ) {d : ℝ} (hd : 0 ≤ d) (s : Finset ι) :
    v u - v (u - ∑ i ∈ s, Pi.single i d) ≤ s.card * d * v (u + fun _ => 2) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.card_insert_of_notMem hj]
    have h1 := singleLeAdd hnn hmono hcont hsup (u - ∑ i ∈ s, Pi.single i d) j hd
    have hle : u - ∑ i ∈ s, Pi.single i d + (fun _ => 2) ≤ u + fun _ => 2 := by
      intro k
      simp only [Pi.add_apply, Pi.sub_apply, Finset.sum_apply]
      have : 0 ≤ ∑ i ∈ s, (Pi.single i d : ι → ℝ) k :=
        Finset.sum_nonneg fun i _ => by
          simp only [Pi.single_apply]
          split_ifs <;> linarith
      linarith
    have h2 := mul_le_mul_of_nonneg_left (hmono hle) hd
    have heq : u - (Pi.single j d + ∑ i ∈ s, Pi.single i d)
        = u - ∑ i ∈ s, Pi.single i d - Pi.single j d := by abel
    rw [heq]
    push_cast
    linarith

private lemma locallyLipschitzInProof (hnn : ∀ x, 0 ≤ v x) (hmono : Monotone v)
    (hcont : ∀ x, Tendsto (fun ε : ℝ => v (x + Pi.single i₀ ε)) (𝓝[>] 0) (𝓝 (v x)))
    (hsup : ∀ x, 0 < v x → ∀ ε > (0 : ℝ), ∃ b ∈ D, ∀ i t,
      v x + t * b i ≤ v (x + Pi.single i₀ ε + Pi.single i t)) :
    LocallyLipschitz v := by
  intro x₀
  have hM : 0 ≤ Fintype.card ι * v (x₀ + fun _ => 5) := mul_nonneg (Nat.cast_nonneg _) (hnn _)
  refine ⟨(Fintype.card ι * v (x₀ + fun _ => 5)).toNNReal, ball x₀ 1, ball_mem_nhds _ one_pos, ?_⟩
  have hcoord : ∀ y ∈ ball x₀ 1, ∀ k, |y k - x₀ k| < 1 := fun y hy k => by
    rw [← Real.dist_eq]
    exact (dist_le_pi_dist y x₀ k).trans_lt (mem_ball.mp hy)
  have key : ∀ y ∈ ball x₀ 1, ∀ z ∈ ball x₀ 1,
      v z - v y ≤ Fintype.card ι * v (x₀ + fun _ => 5) * dist z y := by
    intro y hy z hz
    have hd : 0 ≤ dist z y := dist_nonneg
    have hd2Impl : dist z y ≤ 2 := by
      have := dist_triangle z x₀ y
      rw [dist_comm x₀ y] at this
      linarith [mem_ball.mp hy, mem_ball.mp hz]
    have hzkImpl : ∀ k, |z k - y k| ≤ dist z y := fun k => by
      rw [← Real.dist_eq]
      exact dist_le_pi_dist z y k
    have hz' : z ≤ y + fun _ => dist z y := fun k => by
      simp only [Pi.add_apply]
      linarith [(abs_le.mp (hzkImpl k)).2]
    have hs := singleLeCard hnn hmono hcont hsup (y + fun _ => dist z y) hd Finset.univ
    have hsum : (y + fun _ => dist z y) - ∑ i, (Pi.single i (dist z y) : ι → ℝ) = y := by
      ext k
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hsum, Finset.card_univ] at hs
    have hbound : y + (fun _ => dist z y) + (fun _ => 2) ≤ x₀ + fun _ => 5 := fun k => by
      simp only [Pi.add_apply]
      linarith [(abs_lt.mp (hcoord y hy k)).2]
    have hc : (0 : ℝ) ≤ Fintype.card ι * dist z y := by positivity
    have h1 := mul_le_mul_of_nonneg_left (hmono hbound) hc
    have h2 := hmono hz'
    nlinarith
  apply LipschitzOnWith.of_dist_le_mul
  intro y hy z hz
  rw [Real.coe_toNNReal _ hM, Real.dist_eq, abs_sub_le_iff]
  constructor
  · exact key z hz y hy
  · have := key y hy z hz
    rwa [dist_comm] at this

private lemma normLeAdd_10 (i j : ι) (a c : ℝ) :
    ‖(Pi.single i a + Pi.single j c : ι → ℝ)‖ ≤ |a| + |c| := by
  refine (norm_add_le _ _).trans (le_of_eq ?_)
  rw [Pi.norm_single, Pi.norm_single, Real.norm_eq_abs, Real.norm_eq_abs]

omit [Fintype ι] in
private lemma singleIdentity_98 (L : (ι → ℝ) →L[ℝ] ℝ) (j : ι) (c : ℝ) :
    L (Pi.single j c) = c * L (Pi.single j 1) := by
  rw [← smul_eq_mul, ← map_smul, ← Pi.single_smul', smul_eq_mul, mul_one]

private lemma fderivMemClosure
    (hsup : ∀ x, 0 < v x → ∀ ε > (0 : ℝ), ∃ b ∈ D, ∀ i t,
      v x + t * b i ≤ v (x + Pi.single i₀ ε + Pi.single i t))
    (x : ι → ℝ) (hx : 0 < v x) (hdiff : DifferentiableAt ℝ v x) :
    (fun i => fderiv ℝ v x (Pi.single i 1)) ∈ closure D := by
  obtain ⟨L, hL⟩ : ∃ L, L = fderiv ℝ v x := ⟨_, rfl⟩
  rw [← hL]
  have hDifferentiableOnStrictBound : HasFDerivAt v L x := hL ▸ hdiff.hasFDerivAt
  rw [Metric.mem_closure_iff]
  intro δ hδ
  have hη : 0 < δ / 4 := by positivity
  obtain ⟨r, hr, hball⟩ : ∃ r > 0, ∀ h : ι → ℝ, ‖h‖ < r → |v (x + h) - v x - L h| ≤ δ / 4 * ‖h‖ := by
    obtain ⟨r, hr, hr'⟩ := Metric.eventually_nhds_iff.mp (hDifferentiableOnStrictBound.isLittleO.def hη)
    refine ⟨r, hr, fun h hh => ?_⟩
    have := @hr' (x + h) (by rwa [dist_self_add_left])
    simpa using this
  have hs : 0 < r / 3 := by positivity
  have hA : 1 ≤ |L (Pi.single i₀ 1)| + 1 := by linarith [abs_nonneg (L (Pi.single i₀ 1))]
  have hc : 0 < min (r / 3) (δ / 4 * (r / 3)) := lt_min hs (by positivity)
  obtain ⟨ε, hε, hPowStrictBound_2, h1⟩ : ∃ ε > (0 : ℝ), ε ≤ r / 3 ∧
      ε * (|L (Pi.single i₀ 1)| + 1) ≤ δ / 4 * (r / 3) := by
    refine ⟨min (r / 3) (δ / 4 * (r / 3)) / (|L (Pi.single i₀ 1)| + 1), by positivity, ?_, ?_⟩
    · exact (div_le_self hc.le hA).trans (min_le_left _ _)
    · rw [div_mul_cancel₀ _ (by positivity)]
      exact min_le_right _ _
  obtain ⟨b, algebraMapInProof_157, hb⟩ := hsup x hx ε hε
  refine ⟨b, algebraMapInProof_157, ?_⟩
  rw [dist_pi_lt_iff hδ]
  intro i
  have hSingleEqBy : ε * L (Pi.single i₀ 1) ≤ δ / 4 * (r / 3) := by
    nlinarith [le_abs_self (L (Pi.single i₀ 1))]
  have evalMemMul : ∀ t, |t| = r / 3 →
      t * b i ≤ ε * L (Pi.single i₀ 1) + t * L (Pi.single i 1) + δ / 4 * (ε + r / 3) := by
    intro t ht
    have hnorm := normLeAdd_10 i₀ i ε t
    rw [abs_of_pos hε, ht] at hnorm
    have h2 := hball (Pi.single i₀ ε + Pi.single i t) (by linarith)
    rw [map_add, singleIdentity_98 L i₀ ε, singleIdentity_98 L i t, ← add_assoc] at h2
    have h3 := hb i t
    have := (abs_le.mp h2).2
    linarith [mul_le_mul_of_nonneg_left hnorm hη.le]
  have e1 := evalMemMul (r / 3) (abs_of_pos hs)
  have e2 := evalMemMul (-(r / 3)) (by rw [abs_neg, abs_of_pos hs])
  have hAddLeOne := mul_le_mul_of_nonneg_left hPowStrictBound_2 hη.le
  have a1 : r / 3 * (b i - L (Pi.single i 1)) ≤ r / 3 * (3 * (δ / 4)) := by linarith
  have a2 : r / 3 * (L (Pi.single i 1) - b i) ≤ r / 3 * (3 * (δ / 4)) := by linarith
  have c1 := le_of_mul_le_mul_left a1 hs
  have c2 := le_of_mul_le_mul_left a2 hs
  rw [Real.dist_eq, abs_sub_lt_iff]
  constructor <;> linarith

theorem hmonoHcont : LocLocalTensorTensorData := by
  intro ι _ _ i₀ v D hnn hmono hcont hsup
  exact ⟨locallyLipschitzInProof hnn hmono hcont hsup,
    fun x hx hdiff => fderivMemClosure hsup x hx hdiff⟩

end Arithmetic.MilnorWood.VolumePositivity
