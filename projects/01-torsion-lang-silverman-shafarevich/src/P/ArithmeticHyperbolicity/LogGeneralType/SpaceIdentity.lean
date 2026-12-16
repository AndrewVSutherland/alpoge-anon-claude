import P.ArithmeticHyperbolicity.PlurisubharmonicWeights.ConeConditionPtsConditionCondition

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex

namespace Arithmetic.Hyperbolic.StepProofs.EtaleCoordinatesCondition_3.NormAddAnalyticAtSumTheory

open Arithmetic.Hyperbolic

variable {N n : ℕ}

private def spaceInProof_14 (l : Space N) : Space N →L[ℂ] ℂ := ∑ i, l i • ContinuousLinearMap.proj i

private lemma spaceIdentity_17 (l w : Space N) : spaceInProof_14 l w = l ⬝ᵥ w := by
  simp [spaceInProof_14, dotProduct]

private lemma hasFDerivAtGtMvPolynomial (P : MvPolynomial (Fin N) ℂ) (y : Space N) :
    HasFDerivAt (fun x : Space N => MvPolynomial.eval x P) (spaceInProof_14 (evalLeUniv P y)) y := by
  induction P using MvPolynomial.induction_on generalizing y with
  | C a =>
    have : spaceInProof_14 (evalLeUniv (MvPolynomial.C a) y) = 0 := by
      ext w; simp [spaceIdentity_17, evalLeUniv, dotProduct]
    simpa [this] using hasFDerivAt_const a y
  | add p q hp hq =>
    convert (hp y).add (hq y) using 1
    · funext x; simp
    · ext w; simp [spaceIdentity_17, evalLeUniv, dotProduct, add_mul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    have h2 : HasFDerivAt (fun x : Space N => x i) (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N => ℂ) i) y :=
      hasFDerivAt_apply i y
    convert (hp y).mul h2 using 1
    · funext x; simp
    · ext w
      simp [spaceIdentity_17, evalLeUniv, dotProduct, MvPolynomial.pderiv_X, Pi.single_apply, mul_comm]
      simp only [apply_ite (MvPolynomial.eval y), map_zero, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun _ _ => by ring

private lemma eqnCondition_3 {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] (C : Cone N n)
    {f : G → Space N} {f' : G →L[ℂ] Space N} {w : G} (hf : HasFDerivAt f f' w)
    (hpts : ∀ᶠ w' in 𝓝 w, f w' ∈ C.pts) (e : G) : C.EqnCondition (f w) (f' e) := by
  intro j
  have h1 : HasFDerivAt (fun w' => MvPolynomial.eval (f w') (C.eqn j))
      ((spaceInProof_14 (evalLeUniv (C.eqn j) (f w))).comp f') w := (hasFDerivAtGtMvPolynomial _ _).comp w hf
  have h0 : HasFDerivAt (fun w' => MvPolynomial.eval (f w') (C.eqn j)) (0 : G →L[ℂ] ℂ) w := by
    apply (hasFDerivAt_const (0 : ℂ) w).congr_of_eventuallyEq
    filter_upwards [hpts] with w' hw' using hw'.2 j
  have := congrArg (fun A : G →L[ℂ] ℂ => A e) (h1.unique h0)
  simpa [spaceIdentity_17] using this

private lemma hasFDerivAtSpaceEq {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    {f : G → Space N} {f' : G →L[ℂ] Space N} {w : G} (hf : HasFDerivAt f f' w) (l : Space N)
    (μ : G →L[ℂ] ℂ) (k : ℂ) (h : ∀ᶠ w' in 𝓝 w, l ⬝ᵥ f w' = μ w' + k) (e : G) : l ⬝ᵥ f' e = μ e := by
  have h1 : HasFDerivAt (fun w' => l ⬝ᵥ f w') ((spaceInProof_14 l).comp f') w := by
    convert (spaceInProof_14 l).hasFDerivAt.comp w hf using 1
    funext w'; simp [spaceIdentity_17]
  have h2 : HasFDerivAt (fun w' => l ⬝ᵥ f w') μ w :=
    (μ.hasFDerivAt.add_const k).congr_of_eventuallyEq h
  have := congrArg (fun A : G →L[ℂ] ℂ => A e) (h1.unique h2)
  simpa [spaceIdentity_17] using this

private lemma consInProof_14 (extInProof_5 : ConeIsCompactCondition) (C : Cone N n) {p : Space N} {D : Fin (n + 1) → Space N}
    (h : C.OrthonormalCondition p D) {c : ℂ} (hc : c ≠ 0) : C.OrthonormalCondition (c • p) (c • D) := by
  obtain ⟨hp, htan, hli⟩ := h
  have hs := ((extInProof_5 N n C).2.2 p hp).1 c hc
  refine ⟨hs.1, fun a => ?_, ?_⟩
  · intro j
    have := hs.2 (D a) (htan a) j
    simp [dotProduct_smul, this]
  · rw [Fintype.linearIndependent_iff] at hli ⊢
    intro g hg b
    have := hli (fun b => g b * c) (by simpa [mul_smul] using hg) b
    exact (mul_eq_zero.mp this).resolve_right hc

private lemma starLeNorm (l w : Space N) : ‖l ⬝ᵥ w‖ ≤ N * ‖l‖ * ‖w‖ := by
  calc ‖l ⬝ᵥ w‖ ≤ ∑ i, ‖l i * w i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin N, ‖l‖ * ‖w‖ := Finset.sum_le_sum fun i _ => by
        rw [norm_mul]
        exact mul_le_mul (norm_le_pi_norm l i) (norm_le_pi_norm w i) (norm_nonneg _) (norm_nonneg _)
    _ = N * ‖l‖ * ‖w‖ := by simp [mul_assoc]

private lemma analyticAtGtStar {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] {f g : G → Space N}
    {x : G} (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) : AnalyticAt ℂ (fun p => f p ⬝ᵥ g p) x := by
  have e : (fun p => f p ⬝ᵥ g p) = ∑ i : Fin N, fun p => f p i * g p i := by
    funext p; simp [dotProduct]
  rw [e]
  refine Finset.analyticAt_sum (𝕜 := ℂ) _ fun i _ => ?_
  have hp := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N => ℂ) i).analyticAt
  exact ((hp _).comp hf).mul ((hp _).comp hg)

private def spaceInProof_23 : Space n →L[ℂ] Space (n + 1) :=
  ContinuousLinearMap.pi fun a => Fin.cases (motive := fun _ => Space n →L[ℂ] ℂ) 0
    (fun j => ContinuousLinearMap.proj j) a

private lemma spaceEqZero_3 (w : Space n) : spaceInProof_23 w 0 = 0 := by simp [spaceInProof_23]

private lemma spaceIdentity_16 (w : Space n) (j : Fin n) : spaceInProof_23 w j.succ = w j := by simp [spaceInProof_23]

private lemma spaceLeNorm_4 (w : Space n) : ‖spaceInProof_23 w‖ ≤ ‖w‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg w)).2 fun a => ?_
  cases a using Fin.cases with
  | zero => simp [spaceEqZero_3]
  | succ j => rw [spaceIdentity_16]; exact norm_le_pi_norm w j

private lemma hasFDerivAtFderiv_2 {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    {E : Space N × (Fin (n + 1) → Space N) × Space (n + 1) → Space N} {y : Space N} {L : Fin (n + 1) → Space N}
    (ι : G →L[ℂ] Space (n + 1)) {w : G} (hE : DifferentiableAt ℂ E (y, L, ι w)) :
    HasFDerivAt (fun w' => E (y, L, ι w'))
      ((fderiv ℂ E (y, L, ι w)).comp ((0 : G →L[ℂ] Space N).prod ((0 : G →L[ℂ] (Fin (n + 1) → Space N)).prod ι)))
      w :=
  hE.hasFDerivAt.comp w (HasFDerivAt.prodMk (hasFDerivAt_const y w)
    (HasFDerivAt.prodMk (hasFDerivAt_const L w) ι.hasFDerivAt))

private lemma fderivGt_12 (C : Cone N n) {realInProof_96 : ℝ}
    {E : Space N × (Fin (n + 1) → Space N) × Space (n + 1) → Space N} {y : Space N} {L : Fin (n + 1) → Space N}
    (hE : ∀ v ∈ closedBall (0 : Space (n + 1)) realInProof_96, AnalyticAt ℂ E (y, L, v) ∧ E (y, L, v) ∈ C.pts ∧
      ∀ a, L a ⬝ᵥ (E (y, L, v) - y) = v a)
    {v : Space (n + 1)} (hvImpl : v ∈ ball (0 : Space (n + 1)) realInProof_96) :
    C.OrthonormalCondition (E (y, L, v)) (fun a => fderiv ℂ E (y, L, v) (0, 0, Pi.single a 1)) := by
  have hd := hasFDerivAtFderiv_2 (G := Space (n + 1)) (ContinuousLinearMap.id ℂ _)
    (hE v (ball_subset_closedBall hvImpl)).1.differentiableAt
  have valuationAlgebraMap_5 : ∀ᶠ v' in 𝓝 v, v' ∈ closedBall (0 : Space (n + 1)) realInProof_96 :=
    Filter.mem_of_superset (isOpen_ball.mem_nhds hvImpl) ball_subset_closedBall
  have hSpanGtWithLp : ∀ a b, L a ⬝ᵥ fderiv ℂ E (y, L, v) (0, 0, Pi.single b 1) = if a = b then 1 else 0 := by
    intro a b
    have := hasFDerivAtSpaceEq hd (L a) (ContinuousLinearMap.proj a) (L a ⬝ᵥ y)
      (valuationAlgebraMap_5.mono fun v' hv' => by
        have := (hE v' hv').2.2 a
        rw [dotProduct_sub] at this
        simp only [ContinuousLinearMap.id_apply, ContinuousLinearMap.proj_apply]
        linear_combination this) (Pi.single b 1)
    simpa [Pi.single_apply] using this
  refine ⟨(hE v (ball_subset_closedBall hvImpl)).2.1, fun a => ?_, ?_⟩
  · have := eqnCondition_3 C hd (valuationAlgebraMap_5.mono fun v' hv' => (hE v' hv').2.1) (Pi.single a 1)
    simpa using this
  · rw [Fintype.linearIndependent_iff]
    intro g hg a
    have := congrArg (spaceInProof_14 (L a)) hg
    simpa [map_sum, spaceIdentity_17, hSpanGtWithLp] using this

theorem spaceIdentity_4 (extInProof_5 : ConeIsCompactCondition) (pderivInProof_11 : EtaleCoordinates) (C : Cone N n) (ρ T : ℝ) (hρ : 0 < ρ) :
    ∃ ρ₁ > 0, ρ₁ ≤ ρ ∧ ∀ (X : ℂ → Space N) B L (V : ℂ → Space N) Y, C.EqnCondition_2 T X B L → AnalyticOnNhdClosedBallCondition T V →
      C.AddSubmonoidIsOpenIsOpenAnalyticOn ρ T X V Y → ∃ F : ℂ → ℂ → Fin (n + 1) → Space N, ∀ t ∈ ball (0 : ℂ) ρ₁,
        (∀ z ∈ closedBall (0 : ℂ) 1, AnalyticAt ℂ (fun p : ℂ × ℂ => F p.1 p.2) (t, z) ∧
          C.OrthonormalCondition (Y t z) (F t z)) ∧ F t 0 = F 0 0 := by
  obtain ⟨realInProof_96, continuousInProof_99, E, hE⟩ := pderivInProof_11 N n C (T + N * T + 1)
  set K : ℝ := (N + 1) * (|T| + 1) * ((|T| + 1) * (1 + ρ + ρ ^ 2)) with hK
  have hK0 : 0 < K := by positivity
  refine ⟨min ρ (min (1 / (2 * K)) (realInProof_96 / (4 * K))), by positivity, min_le_left _ _, ?_⟩
  intro X B L V Y hX hV hY
  set ρ₁ := min ρ (min (1 / (2 * K)) (realInProof_96 / (4 * K))) with hSizeLePow
  have hNormNonnegIdentity_2 : 0 < ρ₁ := by positivity
  have hsub : ball (0 : ℂ) ρ₁ ⊆ ball 0 ρ := ball_subset_ball (min_le_left _ _)
  obtain ⟨hfr, eqnsInProof_3, hBBound_6, hLbImpl⟩ := hX
  obtain ⟨hAnalyticAtEqAnalyticAtId, W, R, hW, hR⟩ := hY
  have hT : 0 ≤ T := le_trans (norm_nonneg _) (hV.2.1 0 (mem_closedBall_self zero_le_one))
  have cardInProof_125 : (0 : ℝ) ≤ N * T := mul_nonneg (Nat.cast_nonneg _) hT
  have hSpanGtWithLp : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ a, L z a ⬝ᵥ X z = if a = 0 then 1 else 0 := by
    intro z hz a
    simpa using (hfr z hz).2 a 0
  have lamInProof_78 : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ a, ‖L z a‖ ≤ T := fun z hz a =>
    le_trans (norm_le_pi_norm (L z) a) (hLbImpl.2.1 z hz)
  have hNormEqBy_9 : ∀ z ∈ closedBall (0 : ℂ) 1, 1 ≤ N * T * ‖X z‖ := by
    intro z hz
    have h1 := starLeNorm (L z 0) (X z)
    rw [hSpanGtWithLp z hz 0] at h1
    simp only [↓reduceIte, norm_one] at h1
    calc (1 : ℝ) ≤ N * ‖L z 0‖ * ‖X z‖ := h1
      _ ≤ N * T * ‖X z‖ := by gcongr; exact lamInProof_78 z hz 0
  have hchart : ∀ z ∈ closedBall (0 : ℂ) 1, E (X z, L z, 0) = X z ∧ ∀ v ∈ closedBall (0 : Space (n + 1)) realInProof_96,
      AnalyticAt ℂ E (X z, L z, v) ∧ E (X z, L z, v) ∈ C.pts ∧ ∀ a, L z a ⬝ᵥ (E (X z, L z, v) - X z) = v a := by
    intro z hz
    have hValueEqZero_22 : ‖X z‖ ≤ T := eqnsInProof_3.2.1 z hz
    refine hE (X z) (Fin.cons (X z) (B z)) (L z) (hfr z hz).1 (by linarith)
      (by nlinarith [norm_nonneg (X z), hNormEqBy_9 z hz]) ?_ (by linarith [hLbImpl.2.1 z hz]) (hfr z hz).2
    refine (pi_norm_le_iff_of_nonneg (by linarith)).2 fun a => ?_
    cases a using Fin.cases with
    | zero => simp only [Fin.cons_zero]; linarith
    | succ j =>
      simp only [Fin.cons_succ]
      linarith [norm_le_pi_norm (B z) j, hBBound_6.2.1 z hz]
  have hYX : ∀ t ∈ ball (0 : ℂ) ρ, ∀ z ∈ closedBall (0 : ℂ) 1,
      ‖Y t z - X z‖ ≤ ‖t‖ * (T * (1 + ρ + ρ ^ 2)) := by
    intro t ht z hz
    have ht' : ‖t‖ < ρ := by simpa using ht
    rw [(hR t ht).2.1 z hz]
    have e1 : ‖t • V z‖ ≤ ‖t‖ * T := by
      rw [norm_smul]; exact mul_le_mul_of_nonneg_left (hV.2.1 z hz) (norm_nonneg _)
    have e2 : ‖t ^ 2 • W z‖ ≤ ‖t‖ ^ 2 * T := by
      rw [norm_smul, norm_pow]; exact mul_le_mul_of_nonneg_left (hW.2.1 z hz) (by positivity)
    have e3Impl : ‖t ^ 3 • R t z‖ ≤ ‖t‖ ^ 3 * T := by
      rw [norm_smul, norm_pow]; exact mul_le_mul_of_nonneg_left ((hR t ht).1.2.1 z hz) (by positivity)
    have e : X z + t • V z + t ^ 2 • W z + t ^ 3 • R t z - X z = t • V z + t ^ 2 • W z + t ^ 3 • R t z := by abel
    rw [e]
    have h0 := norm_nonneg t
    have h1 : ‖t‖ ^ 2 ≤ ‖t‖ * ρ := by nlinarith
    have hsq : ‖t‖ ^ 2 ≤ ρ ^ 2 := by nlinarith
    have h2 : ‖t‖ ^ 3 ≤ ‖t‖ * ρ ^ 2 := by nlinarith [mul_le_mul_of_nonneg_left hsq h0]
    calc _ ≤ ‖t • V z‖ + ‖t ^ 2 • W z‖ + ‖t ^ 3 • R t z‖ := norm_add₃_le
      _ ≤ ‖t‖ * T + ‖t‖ ^ 2 * T + ‖t‖ ^ 3 * T := by linarith
      _ ≤ ‖t‖ * (T * (1 + ρ + ρ ^ 2)) := by
        nlinarith [mul_le_mul_of_nonneg_right h1 hT, mul_le_mul_of_nonneg_right h2 hT]
  obtain ⟨c, hc⟩ : ∃ c : ℂ → ℂ → ℂ, ∀ t z, c t z = L z 0 ⬝ᵥ Y t z := ⟨_, fun _ _ => rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : ℂ → ℂ → Space n, ∀ t z j, u t z j = L z j.succ ⬝ᵥ Y t z / c t z :=
    ⟨fun t z j => L z j.succ ⬝ᵥ Y t z / c t z, fun _ _ _ => rfl⟩
  obtain ⟨F, hF⟩ : ∃ F : ℂ → ℂ → Fin (n + 1) → Space N, ∀ t z,
      F t z = c t z • fun a => fderiv ℂ E (X z, L z, spaceInProof_23 (u t z)) (0, 0, Pi.single a 1) :=
    ⟨_, fun _ _ => rfl⟩
  have hgood : ∀ t ∈ ball (0 : ℂ) ρ₁, ∀ z ∈ closedBall (0 : ℂ) 1,
      c t z ≠ 0 ∧ spaceInProof_23 (u t z) ∈ ball (0 : Space (n + 1)) realInProof_96 := by
    intro t ht z hz
    have ht' : ‖t‖ < ρ₁ := by simpa using ht
    have h1 : ‖t‖ < 1 / (2 * K) := lt_of_lt_of_le ht' (le_trans (min_le_right _ _) (min_le_left _ _))
    have h2 : ‖t‖ < realInProof_96 / (4 * K) := lt_of_lt_of_le ht' (le_trans (min_le_right _ _) (min_le_right _ _))
    rw [lt_div_iff₀ (by positivity)] at h1 h2
    have hDifferentiableOnStrictBound : ∀ a, ‖L z a ⬝ᵥ (Y t z - X z)‖ ≤ K * ‖t‖ := by
      intro a
      have hq : 0 ≤ 1 + ρ + ρ ^ 2 := by positivity
      have key : (N : ℝ) * T * T ≤ (N + 1) * (T + 1) * (T + 1) := by
        nlinarith [mul_nonneg (Nat.cast_nonneg N : (0 : ℝ) ≤ N) hT, sq_nonneg T]
      calc _ ≤ N * ‖L z a‖ * ‖Y t z - X z‖ := starLeNorm _ _
        _ ≤ N * T * (‖t‖ * (T * (1 + ρ + ρ ^ 2))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (lamInProof_78 z hz a) (Nat.cast_nonneg _)) (hYX t (hsub ht) z hz)
            (norm_nonneg _) cardInProof_125
        _ = ‖t‖ * (1 + ρ + ρ ^ 2) * (N * T * T) := by ring
        _ ≤ ‖t‖ * (1 + ρ + ρ ^ 2) * ((N + 1) * (T + 1) * (T + 1)) := by gcongr
        _ = K * ‖t‖ := by rw [hK, abs_of_nonneg hT]; ring
    have hcmImpl : c t z - 1 = L z 0 ⬝ᵥ (Y t z - X z) := by
      rw [hc, dotProduct_sub, hSpanGtWithLp z hz 0]; simp
    have hcnImpl : (1 : ℝ) / 2 ≤ ‖c t z‖ := by
      have h3 := hDifferentiableOnStrictBound 0
      rw [← hcmImpl] at h3
      have h4 := norm_sub_norm_le (1 : ℂ) (c t z)
      rw [norm_sub_rev, norm_one] at h4
      linarith
    have hcneImpl : c t z ≠ 0 := by
      intro h; rw [h, norm_zero] at hcnImpl; linarith
    refine ⟨hcneImpl, ?_⟩
    have hubImpl : ‖u t z‖ ≤ 2 * K * ‖t‖ := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_
      have hj : L z j.succ ⬝ᵥ Y t z = L z j.succ ⬝ᵥ (Y t z - X z) := by
        rw [dotProduct_sub, hSpanGtWithLp z hz j.succ]; simp [Fin.succ_ne_zero]
      rw [hu, norm_div, div_le_iff₀ (by linarith), hj]
      nlinarith [hDifferentiableOnStrictBound j.succ, mul_le_mul_of_nonneg_left hcnImpl (by positivity : (0 : ℝ) ≤ 2 * K * ‖t‖)]
    rw [mem_ball_zero_iff]
    linarith [spaceLeNorm_4 (u t z)]
  have hJImpl : ∀ t ∈ ball (0 : ℂ) ρ₁, ∀ z ∈ closedBall (0 : ℂ) 1,
      AnalyticAt ℂ (fun p : ℂ × ℂ => c p.1 p.2 • E (X p.2, L p.2, spaceInProof_23 (u p.1 p.2))) (t, z) ∧
      AnalyticAt ℂ (fun p : ℂ × ℂ => F p.1 p.2) (t, z) := by
    intro t ht z hz
    obtain ⟨hcneImpl, hvImpl⟩ := hgood t ht z hz
    have hLamIdentity : AnalyticAt ℂ (fun p : ℂ × ℂ => Y p.1 p.2) (t, z) := (hAnalyticAtEqAnalyticAtId t (hsub ht) z hz).1
    have locInProof_63 : AnalyticAt ℂ (fun p : ℂ × ℂ => L p.2) (t, z) := (hLbImpl.1 z hz).comp analyticAt_snd
    have eqvInProof_52 : AnalyticAt ℂ (fun p : ℂ × ℂ => X p.2) (t, z) := (eqnsInProof_3.1 z hz).comp analyticAt_snd
    have isIntegralInProof_182 : ∀ a, AnalyticAt ℂ (fun p : ℂ × ℂ => L p.2 a) (t, z) := fun a =>
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (n + 1) => Space N) a).analyticAt _).comp locInProof_63
    have hCNotMemAdjoin : AnalyticAt ℂ (fun p : ℂ × ℂ => c p.1 p.2) (t, z) := by
      simp only [hc]; exact analyticAtGtStar (isIntegralInProof_182 0) hLamIdentity
    have hMem_23 : AnalyticAt ℂ (fun p : ℂ × ℂ => u p.1 p.2) (t, z) := by
      have e : (fun p : ℂ × ℂ => u p.1 p.2) = fun p j => L p.2 j.succ ⬝ᵥ Y p.1 p.2 / c p.1 p.2 := by
        funext p j; exact hu _ _ _
      rw [e]
      exact AnalyticAt.pi fun j => (analyticAtGtStar (isIntegralInProof_182 j.succ) hLamIdentity).div hCNotMemAdjoin hcneImpl
    have hqA : AnalyticAt ℂ (fun p : ℂ × ℂ => (X p.2, L p.2, spaceInProof_23 (u p.1 p.2))) (t, z) :=
      eqvInProof_52.prod (locInProof_63.prod ((spaceInProof_23.analyticAt _).comp hMem_23))
    have hEAImpl : AnalyticAt ℂ E (X z, L z, spaceInProof_23 (u t z)) := ((hchart z hz).2 _ (ball_subset_closedBall hvImpl)).1
    have hEqImpl : AnalyticAt ℂ (fun p : ℂ × ℂ => E (X p.2, L p.2, spaceInProof_23 (u p.1 p.2))) (t, z) :=
      AnalyticAt.comp_of_eq hEAImpl hqA rfl
    have hAdjoinMembership_3 : AnalyticAt ℂ (fun p : ℂ × ℂ => fderiv ℂ E (X p.2, L p.2, spaceInProof_23 (u p.1 p.2))) (t, z) :=
      AnalyticAt.comp_of_eq hEAImpl.fderiv hqA rfl
    refine ⟨hCNotMemAdjoin.smul hEqImpl, ?_⟩
    have hD : ∀ a, AnalyticAt ℂ
        (fun p : ℂ × ℂ => fderiv ℂ E (X p.2, L p.2, spaceInProof_23 (u p.1 p.2)) (0, 0, Pi.single a 1)) (t, z) :=
      fun a => ((ContinuousLinearMap.apply ℂ (Space N)
        (((0 : Space N), (0 : Fin (n + 1) → Space N), (Pi.single a 1 : Space (n + 1))))).analyticAt _).comp
          hAdjoinMembership_3
    have e : (fun p : ℂ × ℂ => F p.1 p.2) = fun p => c p.1 p.2 •
        fun a => fderiv ℂ E (X p.2, L p.2, spaceInProof_23 (u p.1 p.2)) (0, 0, Pi.single a 1) := by
      funext p; exact hF _ _
    rw [e]
    exact hCNotMemAdjoin.smul (AnalyticAt.pi hD)
  have hidImpl : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ t ∈ ball (0 : ℂ) ρ₁,
      Y t z = c t z • E (X z, L z, spaceInProof_23 (u t z)) := by
    intro z hz
    have hPtsIdentity_2 : X z ∈ C.pts := (hfr z hz).1.1
    have hClosedBallEqBy_3 : ∀ w ∈ ball (0 : Space n) realInProof_96, spaceInProof_23 w ∈ closedBall (0 : Space (n + 1)) realInProof_96 := by
      intro w hw
      rw [mem_ball_zero_iff] at hw
      rw [mem_closedBall_zero_iff]
      exact (spaceLeNorm_4 w).trans hw.le
    set χ : Space n → Space N := fun w => E (X z, L z, spaceInProof_23 w) with hχ
    have hAnalyticAtEqBy_2 : ∀ w ∈ ball (0 : Space n) realInProof_96, ∀ a,
        L z a ⬝ᵥ χ w = spaceInProof_23 w a + (if a = 0 then 1 else 0) := by
      intro w hw a
      have := ((hchart z hz).2 _ (hClosedBallEqBy_3 w hw)).2.2 a
      rw [dotProduct_sub, hSpanGtWithLp z hz a] at this
      show L z a ⬝ᵥ E (X z, L z, spaceInProof_23 w) = _
      linear_combination this
    have hHasFDerivAtEqDifferentiableAt : ∀ w ∈ ball (0 : Space n) realInProof_96, HasFDerivAt χ ((fderiv ℂ E (X z, L z, spaceInProof_23 w)).comp
        ((0 : Space n →L[ℂ] Space N).prod ((0 : Space n →L[ℂ] (Fin (n + 1) → Space N)).prod spaceInProof_23))) w :=
      fun w hw => hasFDerivAtFderiv_2 spaceInProof_23 ((hchart z hz).2 _ (hClosedBallEqBy_3 w hw)).1.differentiableAt
    have hEvalSubringEqZero : AnalyticAt ℂ χ 0 := by
      have h0 := ((hchart z hz).2 (spaceInProof_23 0) (hClosedBallEqBy_3 0 (mem_ball_self continuousInProof_99))).1
      exact AnalyticAt.comp_of_eq h0 (analyticAt_const.prod (analyticAt_const.prod (spaceInProof_23.analyticAt 0))) rfl
    have hValueEqZero_20 : χ 0 = X z := by
      show E (X z, L z, spaceInProof_23 0) = X z
      rw [map_zero]; exact (hchart z hz).1
    have hSpaceEqBy : ∀ᶠ w in 𝓝 (0 : Space n), C.OrthonormalCondition (χ w) (spaceInProof χ w) := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self continuousInProof_99)] with w hw
      have hpts : ∀ᶠ w' in 𝓝 w, χ w' ∈ C.pts := by
        filter_upwards [isOpen_ball.mem_nhds hw] with w' hw' using ((hchart z hz).2 _ (hClosedBallEqBy_3 w' hw')).2.1
      have hPtsEqSelfOfNhds : χ w ∈ C.pts := hpts.self_of_nhds
      have hfd := hHasFDerivAtEqDifferentiableAt w hw
      have hRangeNotMem : ∀ e a, L z a ⬝ᵥ fderiv ℂ χ w e = spaceInProof_23 e a := by
        intro e a
        rw [hfd.fderiv]
        refine hasFDerivAtSpaceEq hfd (L z a) ((ContinuousLinearMap.proj a).comp spaceInProof_23)
          (if a = 0 then 1 else 0) ?_ e
        filter_upwards [isOpen_ball.mem_nhds hw] with w' hw'
        rw [hAnalyticAtEqBy_2 w' hw' a]; rfl
      refine ⟨hPtsEqSelfOfNhds, fun b => ?_, ?_⟩
      · cases b using Fin.cases with
        | zero =>
          obtain ⟨V', hV'⟩ := ((extInProof_5 N n C).2.2 _ hPtsEqSelfOfNhds).2.1
          simpa [spaceInProof] using hV'.2.1 0
        | succ j =>
          simp only [spaceInProof, Fin.cons_succ]
          rw [hfd.fderiv]
          exact eqnCondition_3 C hfd hpts (tendstoGtAtTop_3 j)
      · rw [Fintype.linearIndependent_iff]
        intro g hg
        have key : ∀ a, g 0 * (spaceInProof_23 w a + if a = 0 then 1 else 0) +
            ∑ j : Fin n, g j.succ * spaceInProof_23 (tendstoGtAtTop_3 j) a = 0 := by
          intro a
          have := congrArg (spaceInProof_14 (L z a)) hg
          rw [map_sum, Fin.sum_univ_succ] at this
          simpa [spaceIdentity_17, spaceInProof, hAnalyticAtEqBy_2 w hw a, hRangeNotMem] using this
        have hg0 : g 0 = 0 := by simpa [spaceEqZero_3] using key 0
        intro b
        cases b using Fin.cases with
        | zero => exact hg0
        | succ k =>
          have := key k.succ
          simpa [spaceIdentity_16, hg0, tendstoGtAtTop_3, Pi.single_apply, Fin.succ_ne_zero] using this
    have hcov := ((extInProof_5 N n C).2.2 (X z) hPtsIdentity_2).2.2.2.2 χ 0 hEvalSubringEqZero hValueEqZero_20 hSpaceEqBy (ball (0 : Space n) realInProof_96)
      (isOpen_ball.mem_nhds (mem_ball_self continuousInProof_99))
    have hAnalyticAtIdentity_16 : ∀ t ∈ ball (0 : ℂ) ρ, AnalyticAt ℂ (fun t => Y t z) t := fun t ht =>
      AnalyticAt.comp_of_eq (hAnalyticAtEqAnalyticAtId t ht z hz).1 (analyticAt_id.prod analyticAt_const) rfl
    have hY0Impl : Y 0 z = X z := by simpa using (hR 0 (mem_ball_self hρ)).2.1 z hz
    have htend : Tendsto (fun t => Y t z) (𝓝 0) (𝓝[C.pts] (X z)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have := (hAnalyticAtIdentity_16 0 (mem_ball_self hρ)).continuousAt
        rwa [ContinuousAt, hY0Impl] at this
      · filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hρ)] with t ht using (hAnalyticAtEqAnalyticAtId t ht z hz).2
    have logHeightLeFinrank : (fun t => Y t z) =ᶠ[𝓝 0] fun t => c t z • E (X z, L z, spaceInProof_23 (u t z)) := by
      filter_upwards [htend.eventually hcov, isOpen_ball.mem_nhds (mem_ball_self hρ)] with t hw ht
      obtain ⟨w, hw, c', hMulEqAevalIdentity⟩ := hw
      have hc' : c t z = c' := by
        rw [hc, hMulEqAevalIdentity, dotProduct_smul, hAnalyticAtEqBy_2 w hw 0, spaceEqZero_3]; simp
      have hValueNonneg_36 : c' ≠ 0 := by
        rintro rfl
        have := (hAnalyticAtEqAnalyticAtId t ht z hz).2.1
        rw [hMulEqAevalIdentity, zero_smul] at this
        exact this rfl
      have hu' : u t z = w := by
        funext j
        rw [hu, hc', hMulEqAevalIdentity, dotProduct_smul, hAnalyticAtEqBy_2 w hw j.succ, spaceIdentity_16]
        simp only [Fin.succ_ne_zero, ↓reduceIte, add_zero, smul_eq_mul]
        field_simp
      show Y t z = c t z • E (X z, L z, spaceInProof_23 (u t z))
      rw [hu', hc', hMulEqAevalIdentity]
    intro t ht
    exact AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (fun t ht => hAnalyticAtIdentity_16 t (hsub ht))
      (fun t ht => AnalyticAt.comp_of_eq (hJImpl t ht z hz).1 (analyticAt_id.prod analyticAt_const) rfl)
      (convex_ball 0 ρ₁).isPreconnected (mem_ball_self hNormNonnegIdentity_2) logHeightLeFinrank ht
  have hBall_11 : ∀ t ∈ ball (0 : ℂ) ρ₁, Y t 0 = Y 0 0 := fun t ht =>
    ((hR t (hsub ht)).2.2.1).trans ((hR 0 (mem_ball_self hρ)).2.2.1).symm
  refine ⟨F, fun t ht => ⟨fun z hz => ⟨(hJImpl t ht z hz).2, ?_⟩, ?_⟩⟩
  · obtain ⟨hcneImpl, hvImpl⟩ := hgood t ht z hz
    rw [hF, hidImpl z hz t ht]
    exact consInProof_14 extInProof_5 C (fderivGt_12 C (hchart z hz).2 hvImpl) hcneImpl
  · have hc0 : c t 0 = c 0 0 := by rw [hc, hc, hBall_11 t ht]
    have hu0 : u t 0 = u 0 0 := by funext j; rw [hu, hu, hBall_11 t ht, hc0]
    rw [hF, hF, hc0, hu0]

end Arithmetic.Hyperbolic.StepProofs.EtaleCoordinatesCondition_3.NormAddAnalyticAtSumTheory
