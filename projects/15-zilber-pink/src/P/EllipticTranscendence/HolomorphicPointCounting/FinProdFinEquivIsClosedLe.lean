import Mathlib
import P.EllipticTranscendence.HolomorphicPointCounting.DifferentiableOnBallCondition
import P.EllipticTranscendence.HolomorphicPointCounting.CountableIdentity
import P.EllipticTranscendence.HolomorphicPointCounting.Range
import P.EllipticTranscendence.HolomorphicPointCounting.RangeInfinite
import P.EllipticTranscendence.HolomorphicPointCounting.HheadLiftIdentity

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace JInvariantUnlikelyIntersections.A.MaxSynthPendingDepthBallTheory

open Complex Metric Polynomial

theorem differentiableOnInProof_5 {N δ : ℕ} (g : Fin N → ℂ → ℂ) (hg : ∀ j, DifferentiableOn ℂ (g j) (ball 0 1))
    (w : Fin (δ + 1) → Fin N → ℂ) : DifferentiableOn ℂ (ballInProof_5 g w) HsInProof := by
  intro u hu
  have hgjImpl : ∀ j, DifferentiableAt ℂ (fun v => g j (eeImpl v)) u := fun j =>
    ((hg j).differentiableAt (isOpen_ball.mem_nhds (ballMembership_2 hu))).comp u (differentiableInProof_9 u)
  apply DifferentiableAt.differentiableWithinAt
  unfold ballInProof_5
  refine DifferentiableAt.fun_sum (fun i _ => ?_)
  refine DifferentiableAt.mul (by fun_prop) ?_
  exact DifferentiableAt.fun_sum (fun j _ => (hgjImpl j).const_mul _)

theorem unfoldIteratedDerivCompConstAdd {μ : ℕ} {κ ρ : ℝ} {f : ℂ → ℂ} {ζ : ℂ}
    (h : DifferentiableOnBallCondition_3 μ κ ρ (fun v => f (ζ + v)) 0) : DifferentiableOnBallCondition_3 μ κ ρ f ζ := by
  obtain ⟨h1, hd, l, hl, ha, hb⟩ := h
  have matrixIdentity_56 : ∀ m, ofRealIdentity_2 m (fun v => f (ζ + v)) 0 = ofRealIdentity_2 m f ζ := by
    intro m
    unfold ofRealIdentity_2
    rw [iteratedDeriv_comp_const_add]
    simp
  refine ⟨h1, ?_, l, hl, by rwa [← matrixIdentity_56], fun t ht => ?_⟩
  · have hc := hd.comp (s := ball ζ (2 * ρ)) (f := fun t => t - ζ) (by fun_prop)
      (fun t ht => by simpa [mem_ball, dist_eq_norm] using ht)
    exact hc.congr (fun t _ => by simp)
  · have := hb (t - ζ) (by simpa [mem_closedBall, dist_eq_norm] using ht)
    rw [← matrixIdentity_56]
    simpa using this

theorem addIdentity_424 {f g : ℂ → ℂ} {s : Set ℂ} (hs : IsOpen s) {ζ : ℂ} (hζ : ζ ∈ s)
    (hf : DifferentiableOn ℂ f s) (hg : DifferentiableOn ℂ g s) (l : ℕ) :
    ofRealIdentity_2 l (fun v => f v + g v) ζ = ofRealIdentity_2 l f ζ + ofRealIdentity_2 l g ζ := by
  unfold ofRealIdentity_2
  rw [iteratedDeriv_fun_add ((hf.contDiffOn hs).contDiffAt (hs.mem_nhds hζ))
    ((hg.contDiffOn hs).contDiffAt (hs.mem_nhds hζ)), smul_add]

theorem addEqSum_15 {N δ : ℕ} (g : Fin N → ℂ → ℂ) (w : Fin (δ + 1) → Fin N → ℂ) (ζ : ℂ) :
    ∃ w' : Fin (δ + 1) → Fin N → ℂ, ∀ v : ℂ,
      ballInProof_5 g w (ζ + v) = ∑ j : Fin (δ + 1), v ^ (j : ℕ) * iteratedDerivEqIteratedFDeriv g w' j (eeImpl ζ * eeImpl v) := by
  set P : Fin (δ + 1) → Fin (δ + 1) → ℂ := fun i j => ((X + C ζ) ^ (i : ℕ)).coeff j with hP
  have hpowImpl : ∀ (i : Fin (δ + 1)) (v : ℂ),
      (ζ + v) ^ (i : ℕ) = ∑ j : Fin (δ + 1), P i j * v ^ (j : ℕ) := by
    intro i v
    have h := eval_eq_sum_range' (p := (X + C ζ) ^ (i : ℕ)) (n := δ + 1)
      (by rw [natDegree_pow_X_add_C]; omega) v
    have h2 := Fin.sum_univ_eq_sum_range (fun j => ((X + C ζ) ^ (i : ℕ)).coeff j * v ^ j) (δ + 1)
    rw [← h2] at h
    simp only [eval_pow, eval_add, eval_X, eval_C] at h
    rw [add_comm]
    exact h
  refine ⟨fun j k => ∑ i, P i j * w i k, fun v => ?_⟩
  calc ballInProof_5 g w (ζ + v)
      = ∑ i : Fin (δ + 1), ∑ k : Fin N, ∑ j : Fin (δ + 1),
          P i j * w i k * (v ^ (j : ℕ) * g k (eeImpl ζ * eeImpl v)) := by
        simp only [ballInProof_5, singleIdentity_9, hpowImpl, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun k _ =>
          Finset.sum_congr rfl (fun j _ => by ring)))
    _ = ∑ k : Fin N, ∑ i : Fin (δ + 1), ∑ j : Fin (δ + 1),
          P i j * w i k * (v ^ (j : ℕ) * g k (eeImpl ζ * eeImpl v)) := Finset.sum_comm
    _ = ∑ k : Fin N, ∑ j : Fin (δ + 1), ∑ i : Fin (δ + 1),
          P i j * w i k * (v ^ (j : ℕ) * g k (eeImpl ζ * eeImpl v)) :=
        Finset.sum_congr rfl (fun k _ => Finset.sum_comm)
    _ = ∑ j : Fin (δ + 1), ∑ k : Fin N, ∑ i : Fin (δ + 1),
          P i j * w i k * (v ^ (j : ℕ) * g k (eeImpl ζ * eeImpl v)) := Finset.sum_comm
    _ = ∑ j : Fin (δ + 1), v ^ (j : ℕ) * iteratedDerivEqIteratedFDeriv g (fun j k => ∑ i, P i j * w i k) j (eeImpl ζ * eeImpl v) := by
        simp only [iteratedDerivEqIteratedFDeriv, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun k _ =>
          Finset.sum_congr rfl (fun i _ => by ring)))

noncomputable def coeffEqSign (δ K : ℕ) (i : Fin ((δ + 1) * (K + 1))) (v : ℂ) : ℂ :=
  v ^ ((finProdFinEquiv.symm i).1 : ℕ) * eeImpl ((((finProdFinEquiv.symm i).2 : ℕ) : ℂ) * v)

theorem differentiableInProof_8 (δ K : ℕ) (i : Fin ((δ + 1) * (K + 1))) : Differentiable ℂ (coeffEqSign δ K i) := by
  unfold coeffEqSign eeImpl
  fun_prop

theorem sumEqFinProdFinEquiv (δ K : ℕ) (c : Fin ((δ + 1) * (K + 1)) → ℂ) (v : ℂ) :
    ∑ i, c i * coeffEqSign δ K i v = ∑ j : Fin (δ + 1),
      v ^ (j : ℕ) * ∑ k : Fin (K + 1), c (finProdFinEquiv (j, k)) * eeImpl v ^ (k : ℕ) := by
  rw [← finProdFinEquiv.sum_comp (fun i => c i * coeffEqSign δ K i v), Fintype.sum_prod_type]
  simp only [coeffEqSign, Equiv.symm_apply_apply, mulEqPow_15, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun k _ => by ring))

theorem isOpenStrictBound_4 : IsOpen {v : ℂ | -1 < v.im} := isOpen_lt continuous_const Complex.continuous_im

theorem isConnectedStrictBound : IsConnected {v : ℂ | -1 < v.im} :=
  ⟨⟨0, by simp⟩, (convex_halfSpace_im_gt (r := -1)).isPreconnected⟩

theorem ballInclusionInProof_3 : ball (0 : ℂ) (2 * (1 / 4)) ⊆ {v : ℂ | -1 < v.im} := by
  intro v hvImpl
  have h1 : ‖v‖ < 2 * (1 / 4) := by simpa using hvImpl
  have h2 := abs_le.1 (Complex.abs_im_le_norm v)
  show -1 < v.im
  linarith

theorem linearIndependentGt_8 (δ K : ℕ) :
    LinearIndependent ℂ (fun i => fun u : ({v : ℂ | -1 < v.im} : Set ℂ) => coeffEqSign δ K i u) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hz : ∀ u ∈ HsInProof, ∑ j : Fin (δ + 1), u ^ (j : ℕ) *
      (fun j q => ∑ k : Fin (K + 1), c (finProdFinEquiv (j, k)) * q ^ (k : ℕ)) j (eeImpl u) = 0 := by
    intro u hu
    have h0 : 0 < u.im := hu
    have hu' : -1 < u.im := by linarith
    have h := congrFun hc ⟨u, hu'⟩
    have h' : ∑ i, c i * coeffEqSign δ K i u = 0 := by
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using h
    rw [sumEqFinProdFinEquiv] at h'
    exact h'
  have h7 := JInvariantUnlikelyIntersections.A.rangeInfinite δ
    (fun j q => ∑ k : Fin (K + 1), c (finProdFinEquiv (j, k)) * q ^ (k : ℕ)) hz
  intro i
  have hc0 := valueEqZero_790
    (fun k => c (finProdFinEquiv ((finProdFinEquiv.symm i).1, k))) _ rangeGtInfinite (by
      rintro z ⟨m, rfl⟩
      have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      refine h7 (finProdFinEquiv.symm i).1 _ ?_
      show 0 < (Complex.I * ((m : ℂ) + 1)).im
      simpa [Complex.mul_im] using hm)
  have hh := hc0 (finProdFinEquiv.symm i).2
  simp only [Prod.mk.eta, Equiv.apply_symm_apply] at hh
  exact hh

noncomputable def hfam {N δ : ℕ} (g : Fin N → ℂ → ℂ) (p : Fin ((δ + 1) * N)) (u : ℂ) : ℂ :=
  u ^ ((finProdFinEquiv.symm p).1 : ℕ) * g (finProdFinEquiv.symm p).2 (eeImpl u)

theorem finProdFinEquivInProof_6 {N δ : ℕ} (g : Fin N → ℂ → ℂ) (w : Fin (δ + 1) → Fin N → ℂ) (u : ℂ) :
    ∑ p, w (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2 * hfam (δ := δ) g p u =
      ballInProof_5 g w u := by
  rw [← finProdFinEquiv.sum_comp (fun p => w (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2 *
    hfam (δ := δ) g p u), Fintype.sum_prod_type]
  simp only [hfam, Equiv.symm_apply_apply, ballInProof_5, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))

theorem differentiableOnInProof_2 {N δ : ℕ} (g : Fin N → ℂ → ℂ) (hg : ∀ j, DifferentiableOn ℂ (g j) (ball 0 1))
    (p : Fin ((δ + 1) * N)) : DifferentiableOn ℂ (hfam (δ := δ) g p) HsInProof := by
  intro u hu
  apply DifferentiableAt.differentiableWithinAt
  unfold hfam
  refine DifferentiableAt.mul (by fun_prop) ?_
  exact ((hg _).differentiableAt (isOpen_ball.mem_nhds (ballMembership_2 hu))).comp u
    (differentiableInProof_9 u)

theorem isConnectedInProof : IsConnected HsInProof :=
  ⟨⟨Complex.I, by simp [HsInProof]⟩, JInvariantUnlikelyIntersections.A.LePureIffOfNhdsWithinTheory.isPreconnectedInProof⟩

def CutOutInWeightContainsSpecial (S : ℝ) : Set ℂ := {u | -1 ≤ u.re ∧ u.re ≤ 2 ∧ 3 / 4 ≤ u.im ∧ u.im ≤ S}

theorem isCompactInProof_3 (S : ℝ) : IsCompact (CutOutInWeightContainsSpecial S) := by
  apply Metric.isCompact_of_isClosed_isBounded
  · simp only [CutOutInWeightContainsSpecial, Set.ofPred_and]
    exact (isClosed_le continuous_const Complex.continuous_re).inter
      ((isClosed_le Complex.continuous_re continuous_const).inter
        ((isClosed_le continuous_const Complex.continuous_im).inter
          (isClosed_le Complex.continuous_im continuous_const)))
  · refine isBounded_iff_forall_norm_le.2 ⟨2 + |S|, fun u hu => ?_⟩
    obtain ⟨h1, h2, h3, h4⟩ := hu
    have hreImpl : |u.re| ≤ 2 := abs_le.2 ⟨by linarith, h2⟩
    have himImpl : |u.im| ≤ |S| := by
      rw [abs_of_nonneg (by linarith)]
      exact le_trans h4 (le_abs_self S)
    linarith [Complex.norm_le_abs_re_add_abs_im u]

theorem addMembership_16 {ζ v : ℂ} (hζ : 3 / 4 ≤ ζ.im) (hvImpl : v ∈ ball (0 : ℂ) (1 / 2)) : ζ + v ∈ HsInProof := by
  have h1 : ‖v‖ < 1 / 2 := by simpa using hvImpl
  have h2 := abs_le.1 (Complex.abs_im_le_norm v)
  show 0 < (ζ + v).im
  rw [Complex.add_im]
  linarith

theorem ballInclusionInProof_2 (S : ℝ) {ζ : ℂ} (hζ : ζ ∈ CutOutInWeightContainsSpecial S) : ball ζ (2 * (1 / 4)) ⊆ HsInProof := by
  intro z hz
  have h : z = ζ + (z - ζ) := by ring
  rw [h]
  have hz' : ‖z - ζ‖ < 2 * (1 / 4) := by simpa [dist_eq_norm] using hz
  exact addMembership_16 hζ.2.2.1 (by rw [mem_ball_zero_iff]; linarith)

end JInvariantUnlikelyIntersections.A.MaxSynthPendingDepthBallTheory
