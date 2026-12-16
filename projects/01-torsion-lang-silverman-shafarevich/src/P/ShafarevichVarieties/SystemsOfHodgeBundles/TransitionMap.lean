import Mathlib

set_option autoImplicit false
noncomputable section
open Filter Topology Asymptotics Metric
namespace ProjectiveVarieties.Hodge.BallDifferentiableOnCondition

section AlgImpl
variable {A : Type} [Ring A]

theorem rangeEqMul_8 {n : ℕ} {q : ℕ → A} (o : ∀ j k, q j * q k = if j = k then q k else 0) (z : ∀ k, n < k → q k = 0) (a : ℕ → A)
    (j : ℕ) : (∑ k ∈ Finset.range (n + 1), a k * q k) * q j = a j * q j := by
  rw [Finset.sum_mul, Finset.sum_eq_single j]
  · rw [mul_assoc, o, if_pos rfl]
  · exact fun k _ h => by rw [mul_assoc, o, if_neg h, mul_zero]
  · exact fun h => by rw [z j (by simpa using h), mul_zero]

theorem rangeIdentity_135 {n : ℕ} {q : ℕ → A} (o : ∀ j k, q j * q k = if j = k then q k else 0) (z : ∀ k, n < k → q k = 0)
    (a b c : ℕ → A) : (∑ k ∈ Finset.range (n + 1), a k * q k) * ∑ k ∈ Finset.range (n + 1), q k * b k * c k =
      ∑ k ∈ Finset.range (n + 1), a k * q k * b k * c k := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [← mul_assoc, ← mul_assoc, rangeEqMul_8 o z]

structure Or (p F : A) : Prop where
  morGt_2 : p * F = 0
  matrixMvPolynomial_3 : F * p = 0
  pp : p * p = p
  hcoordEachInl : F * F = F

theorem supportIdentity {q : ℕ → A} (o : ∀ j k, q j * q k = if j = k then q k else 0) (k : ℕ) : Or (q k) (∑ j ∈ Finset.range k, q j) := by
  have a : ∀ k, q k * ∑ j ∈ Finset.range k, q j = 0 := fun k => by
    rw [Finset.mul_sum]
    exact Finset.sum_eq_zero fun j h => by rw [o, if_neg (Finset.mem_range.1 h).ne']
  have b : ∀ k, (∑ j ∈ Finset.range k, q j) * q k = 0 := fun k => by
    rw [Finset.sum_mul]
    exact Finset.sum_eq_zero fun j h => by rw [o, if_neg (Finset.mem_range.1 h).ne]
  have c : ∀ k, q k * q k = q k := fun k => by rw [o, if_pos rfl]
  refine ⟨a k, b k, c k, ?_⟩
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, add_mul, mul_add, mul_add, ih, a, b, c, add_zero, zero_add]

structure subgroupInProof_4 (G P F : A) : Prop where
  GP : G * P = P
  AddSubmonoidAevalCondition : P * G = G
  FG : F * G = F
  submoduleInProof_65 : G * F = G

theorem detEqFromCols {p F r P G G₁ : A} (a : Or p F) (b : Or r P) (g : subgroupInProof_4 G P F) (g₁ : subgroupInProof_4 G₁ (P + r) (F + p)) :
    p * G₁ = p ∧ F * G₁ = F ∧ r * G₁ = (1 - P) * G₁ ∧ p * (1 - G) * r * G₁ * p = p ∧ r * G₁ * p * (1 - G) * r = r := by
  have h1 : p * G₁ = p := by
    have := congrArg (p * ·) g₁.FG
    simpa only [← mul_assoc, mul_add, a.morGt_2, a.pp, zero_add] using this
  have h2 : F * G₁ = F := by linear_combination (norm := noncomm_ring) g₁.FG - h1
  have h3 : r * G₁ = (1 - P) * G₁ := by linear_combination (norm := noncomm_ring) g₁.AddSubmonoidAevalCondition
  have h4 : G * G₁ = G := by rw [← g.submoduleInProof_65, mul_assoc, h2]
  have h5 : G * p = 0 := by rw [← g.submoduleInProof_65, mul_assoc, a.matrixMvPolynomial_3, mul_zero]
  have h6Impl : G₁ * r = r := by
    have := congrArg (· * r) g₁.GP
    simpa only [mul_assoc, add_mul, b.matrixMvPolynomial_3, b.pp, zero_add] using this
  have h7 : G₁ * P = P := by linear_combination (norm := noncomm_ring) g₁.GP - h6Impl
  have h8Impl : G₁ * G = G := by rw [← g.AddSubmonoidAevalCondition, ← mul_assoc, h7]
  have h9Impl : r * G = 0 := by rw [← g.AddSubmonoidAevalCondition, ← mul_assoc, b.morGt_2, zero_mul]
  have k1Impl : (1 - G) * r * G₁ = G₁ - G := by
    linear_combination (norm := noncomm_ring) (1 - G) * h3 + g.GP * G₁ - h4
  have k2Impl : G₁ * p * (1 - G) = G₁ - G := by
    linear_combination (norm := noncomm_ring) g₁.submoduleInProof_65 * (1 - G) + G₁ * g.FG - h8Impl
  refine ⟨h1, h2, h3, ?_, ?_⟩
  · linear_combination (norm := noncomm_ring) p * k1Impl * p + h1 * p - p * h5 + a.pp
  · linear_combination (norm := noncomm_ring) r * k2Impl * r + r * h6Impl - h9Impl * r + b.pp
end AlgImpl

variable {B A : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] [CStarAlgebra A] {s : B} {i j : ℕ} {f g : B → A}

def submoduleMvPowerSeries (s : B) (j : ℕ) (f : B → A) : Prop := f =O[𝓝 s] fun t => ‖t - s‖ ^ j

omit [NormedSpace ℂ B]
theorem cGt_8 (c : A) : submoduleMvPowerSeries s 0 fun _ => c := by
  simp only [submoduleMvPowerSeries, pow_zero]
  exact isBigO_const_const _ one_ne_zero _
theorem submoduleMvPowerSeries.mul (a : submoduleMvPowerSeries s i f) (b : submoduleMvPowerSeries s j g) : submoduleMvPowerSeries s (i + j) fun t => f t * g t :=
  (IsBigO.mul a b).congr_right fun _ => (pow_add _ _ _).symm
theorem submoduleMvPowerSeries.isAlgClosedIsLocalRing (c : A) (b : submoduleMvPowerSeries s j g) : submoduleMvPowerSeries s j fun t => c * g t := by simpa only [zero_add] using (cGt_8 c).mul b
theorem submoduleMvPowerSeries.fderivEqZero (b : submoduleMvPowerSeries s j g) (c : A) : submoduleMvPowerSeries s j fun t => g t * c := b.mul (cGt_8 c)
theorem submoduleMvPowerSeries.add (a : submoduleMvPowerSeries s j f) (b : submoduleMvPowerSeries s j g) : submoduleMvPowerSeries s j fun t => f t + g t := IsBigO.add a b
theorem submoduleMvPowerSeries.intermediateFieldGt (a : submoduleMvPowerSeries s j f) (b : submoduleMvPowerSeries s j g) : submoduleMvPowerSeries s j fun t => f t - g t := IsBigO.sub a b
theorem submoduleMvPowerSeries.existsCharZeroIsAlgClosed (a : submoduleMvPowerSeries s j f) : submoduleMvPowerSeries s j fun t => -f t := IsBigO.neg_left a
theorem submoduleMvPowerSeries.star (a : submoduleMvPowerSeries s j f) : submoduleMvPowerSeries s j fun t => star (f t) :=
  ((IsBigO.norm_left a).congr_left fun t => (norm_star (f t)).symm).of_norm_left
theorem submoduleMvPowerSeries.transitionMapImpl (a : submoduleMvPowerSeries s (j + 1) f) : submoduleMvPowerSeries s j f :=
  IsBigO.trans a ((isLittleO_norm_pow_norm_pow j.lt_succ_self).comp_tendsto (tendsto_sub_nhds_zero_iff.2 tendsto_id)).isBigO
theorem submoduleMvPowerSeries.ev (a : submoduleMvPowerSeries s j f) (h : ∀ᶠ t in 𝓝 s, g t = f t) : submoduleMvPowerSeries s j g := IsBigO.congr' a (EventuallyEq.symm h) .rfl
theorem submoduleMvPowerSeries.eq (a : submoduleMvPowerSeries s j f) (h : ∀ t, g t = f t) : submoduleMvPowerSeries s j g := a.ev (.of_forall h)
theorem submoduleMvPowerSeries.mprInProof {S : Finset ℕ} {f : ℕ → B → A} (h : ∀ k ∈ S, submoduleMvPowerSeries s j (f k)) : submoduleMvPowerSeries s j fun t => ∑ k ∈ S, f k t :=
  (IsBigO.sum h).congr_left fun _ => by simp only [Finset.sum_apply]
theorem normRightCongrRight (h : f =O[𝓝 s] fun t => t - s) : submoduleMvPowerSeries s 1 f := h.norm_right.congr_right fun _ => (pow_one _).symm
theorem submoduleMvPowerSeries.bound (a : submoduleMvPowerSeries s j f) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t in 𝓝 s, ‖f t‖ ≤ C * ‖t - s‖ ^ j := by
  obtain ⟨c, c0, h⟩ := IsBigO.exists_nonneg a
  exact ⟨c, c0, h.bound.mono fun t h => by rwa [norm_pow, norm_norm] at h⟩

theorem distBound_4 (σ : A) (a : submoduleMvPowerSeries s 2 fun t => f t - g t) (b : submoduleMvPowerSeries s 1 g) :
    submoduleMvPowerSeries s 3 fun t => σ * star (f t) * σ * f t - σ * star (g t) * σ * g t :=
  have c : submoduleMvPowerSeries s 1 f := (a.transitionMapImpl.add b).eq fun _ => (sub_add_cancel _ _).symm
  ((((a.star.isAlgClosedIsLocalRing σ).fderivEqZero σ).mul c).add (((b.star.isAlgClosedIsLocalRing σ).fderivEqZero σ).mul a)).eq fun t => by rw [star_sub]; noncomm_ring

theorem term {p F σ : A} {τ G P : B → A} (o : Or p F) (sp : star p = p) (sF : star F = F) (ssImpl : σ * σ = 1) (cp : σ * p = p * σ)
    (cF : σ * F = F * σ) (c1 : ∀ t, σ * τ t = -(τ t * σ)) (c2 : ∀ t, σ * star (τ t) = -(star (τ t) * σ))
    (c3Impl : ∀ t, F * star (τ t) * p = star (τ t) * p)
    (e : ∀ᶠ t in 𝓝 s, p * g t = p ∧ F * g t = 0 ∧ G t * P t = P t ∧ P t * G t = G t ∧ P t * P t = P t ∧ star (P t) * σ = σ * P t)
    (isBigOInProof_2 : submoduleMvPowerSeries s 1 τ) (rationalPointAlgebraicNumbersMem : submoduleMvPowerSeries s 2 fun t => g t - p - τ t * p) (hSubGt_2 : submoduleMvPowerSeries s 2 fun t => G t - F - (1 - F) * τ t * F)
    (hSubGt_3 : submoduleMvPowerSeries s 1 fun t => P t - F) :
    submoduleMvPowerSeries s 3 fun t => σ * star (g t) * σ * (1 - P t) * g t - (p + p * τ t * star (τ t) * p - p * star (τ t) * τ t * p) := by
  have elimSubmodule : submoduleMvPowerSeries s 1 fun t => g t - p := (rationalPointAlgebraicNumbersMem.transitionMapImpl.add (isBigOInProof_2.fderivEqZero p)).eq fun _ => (sub_add_cancel _ _).symm
  have isOpenInProof_36 : submoduleMvPowerSeries s 1 fun t => G t - F := (hSubGt_2.transitionMapImpl.add ((isBigOInProof_2.isAlgClosedIsLocalRing (1 - F)).fderivEqZero F)).eq fun _ => (sub_add_cancel _ _).symm
  have starIdentitySubEqAddNeg : submoduleMvPowerSeries s 0 g := (elimSubmodule.transitionMapImpl.add (cGt_8 p)).eq fun _ => (sub_add_cancel _ _).symm
  have hMulEqMono_2 : submoduleMvPowerSeries s 1 fun t => P t * g t := (hSubGt_3.mul starIdentitySubEqAddNeg).ev (e.mono fun t h => by rw [sub_mul, h.2.1, sub_zero])
  have j0Impl : σ * F * σ = F := by rw [cF, mul_assoc, ssImpl, mul_one]
  have j1Impl : σ * p * σ = p := by rw [cp, mul_assoc, ssImpl, mul_one]
  have hStarIdentity_3 := (isOpenInProof_36.star.isAlgClosedIsLocalRing σ).fderivEqZero σ
  have hStarIdentity_5 : submoduleMvPowerSeries s 2 fun t => P t * g t - -(star (τ t) * p) :=
    ((((((hSubGt_2.star.isAlgClosedIsLocalRing σ).fderivEqZero σ).fderivEqZero p).add (hStarIdentity_3.mul elimSubmodule)).intermediateFieldGt (hStarIdentity_3.mul hMulEqMono_2)).add (isOpenInProof_36.mul hMulEqMono_2)).ev (e.mono fun t h => by
      obtain ⟨-, h2, h3, h4, -, h6Impl⟩ := h
      have i1Impl : σ * (F * (star (τ t) * (1 - F))) * σ * p = -(star (τ t) * p) := by
        linear_combination (norm := noncomm_ring) σ * F * star (τ t) * (1 - F) * cp - σ * F * star (τ t) * o.matrixMvPolynomial_3 * σ
          + σ * c3Impl t * σ + c2 t * p * σ - star (τ t) * j1Impl
      have i2Impl : star (G t) * σ * g t = star (G t) * σ * (P t * g t) := by
        rw [← mul_assoc, mul_assoc (star (G t)) σ (P t), ← h6Impl, ← mul_assoc, ← star_mul, h4]
      have i3Impl : σ * F * σ * g t = 0 := by rw [j0Impl, h2]
      have i4Impl : σ * F * σ * (P t * g t) = F * (P t * g t) := by rw [j0Impl]
      have powBoundInProof_12 : G t * (P t * g t) = P t * g t := by rw [← mul_assoc, h3]
      simp only [star_sub, star_mul, star_one, sF]
      linear_combination (norm := noncomm_ring) i1Impl - σ * i2Impl + i3Impl - i4Impl - powBoundInProof_12)
  refine ((distBound_4 σ rationalPointAlgebraicNumbersMem (isBigOInProof_2.fderivEqZero p)).intermediateFieldGt (distBound_4 σ hStarIdentity_5 (isBigOInProof_2.star.fderivEqZero p).existsCharZeroIsAlgClosed)).ev (e.mono fun t h => ?_)
  obtain ⟨h1, -, -, -, h5, h6Impl⟩ := h
  have h1Impl : star (g t) * p = p := by simpa only [star_mul, sp] using congrArg star h1
  have k1Impl : σ * p * σ * g t = p := by rw [j1Impl, h1]
  have k2Impl : σ * star (g t) * σ * p = p := by
    linear_combination (norm := noncomm_ring) σ * star (g t) * cp + σ * h1Impl * σ + j1Impl
  have k3 : σ * p * σ * p = p := by rw [j1Impl, o.pp]
  have j2Impl : σ * p * star (τ t) * σ = -(p * star (τ t)) := by
    linear_combination (norm := noncomm_ring) σ * p * c2 t - j1Impl * star (τ t)
  have hValuationSubringGtPowerSeries : σ * p * τ t * σ = -(p * τ t) := by linear_combination (norm := noncomm_ring) σ * p * c1 t - j1Impl * τ t
  have hPowerSeriesGt : star (P t) * σ * P t = σ * P t := by rw [h6Impl, mul_assoc, h5]
  simp only [star_sub, star_mul, star_neg, star_star, sp]
  linear_combination (norm := noncomm_ring) k1Impl + k2Impl - k3 + j2Impl * τ t * p + σ * star (g t) * hPowerSeriesGt * g t - hValuationSubringGtPowerSeries * star (τ t) * p

theorem fderivIdentity {E H K : B → A} (isBigOInProof : submoduleMvPowerSeries s 2 E) (hAddGt_7 : submoduleMvPowerSeries s 3 fun t => H t - (1 + E t)) (e : ∀ᶠ t in 𝓝 s, K t * H t = 1) :
    submoduleMvPowerSeries s 3 fun t => K t - (1 - E t) := by
  have oneMemPow : submoduleMvPowerSeries s 1 fun t => 1 - H t := (hAddGt_7.transitionMapImpl.add isBigOInProof).transitionMapImpl.existsCharZeroIsAlgClosed.eq fun t => by noncomm_ring
  have z : Tendsto (fun t : B => ‖t - s‖ ^ 1) (𝓝 s) (𝓝 0) := by
    simpa only [pow_one] using tendsto_norm_sub_self s
  have l := (tendsto_zero_iff_norm_tendsto_zero.1 (IsBigO.trans_tendsto oneMemPow z)).eventually_le_const (show (0 : ℝ) < 1 / 2 by norm_num)
  have sqrtInProof_7 : submoduleMvPowerSeries s 0 K := IsBigO.of_bound (2 * ‖(1 : A)‖) ((e.and l).mono fun t h => by
    have a : K t = K t * (1 - H t) + 1 := by linear_combination (norm := noncomm_ring) h.1
    have b := (norm_add_le (K t * (1 - H t)) 1).trans (add_le_add_left ((norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_left h.2 (norm_nonneg _))) _)
    rw [← a] at b
    rw [pow_zero, norm_one (α := ℝ), mul_one]
    linarith)
  have oneBound : submoduleMvPowerSeries s (0 + 3) _ := sqrtInProof_7.mul ((isBigOInProof.mul isBigOInProof).transitionMapImpl.intermediateFieldGt (hAddGt_7.mul ((cGt_8 1).intermediateFieldGt isBigOInProof.transitionMapImpl.transitionMapImpl)))
  exact oneBound.ev (e.mono fun t h => by linear_combination (norm := noncomm_ring) h * (1 - E t))

variable [NormedSpace ℂ B]
theorem subGt_34 [FiniteDimensional ℂ B] (θ : B →ₗ[ℂ] A) : submoduleMvPowerSeries s 1 fun t => θ (t - s) :=
  normRightCongrRight ((LinearMap.toContinuousLinearMap θ).isBigO_sub _ s)
theorem fderivGt_5 (d : ∀ᶠ t in 𝓝 s, DifferentiableAt ℂ f t) (d' : DifferentiableAt ℂ (fderiv ℂ f) s) :
    submoduleMvPowerSeries s 2 fun t => f t - f s - fderiv ℂ f s (t - s) := by
  obtain ⟨c, c0, h⟩ := d'.isBigO_sub.exists_nonneg
  obtain ⟨r, tendstoGtAtTop, hr⟩ := Metric.eventually_nhds_iff_ball.1 (d.and h.bound)
  refine IsBigO.of_bound c (mem_of_superset (ball_mem_nhds s tendstoGtAtTop) fun t ht => ?_)
  have sub : closedBall s ‖t - s‖ ⊆ ball s r := closedBall_subset_ball (mem_ball_iff_norm.1 ht)
  have := (convex_closedBall s ‖t - s‖).norm_image_sub_le_of_norm_fderiv_le' (𝕜 := ℂ) (f := f) (φ := fderiv ℂ f s)
    (C := c * ‖t - s‖) (fun x hx => (hr x (sub hx)).1)
    (fun x hx => (hr x (sub hx)).2.trans (mul_le_mul_of_nonneg_left (mem_closedBall_iff_norm.1 hx) c0))
    (mem_closedBall_self (norm_nonneg _)) (mem_closedBall_iff_norm.2 le_rfl)
  rwa [Set.mem_setOf_eq, norm_pow, norm_norm, pow_two, ← mul_assoc]

end ProjectiveVarieties.Hodge.BallDifferentiableOnCondition
