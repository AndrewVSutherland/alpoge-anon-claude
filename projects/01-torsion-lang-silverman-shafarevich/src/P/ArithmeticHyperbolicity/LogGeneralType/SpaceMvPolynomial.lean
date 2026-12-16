import P.ArithmeticHyperbolicity.LogGeneralType.ConeConditionPtsConditionCondition
import P.ArithmeticHyperbolicity.LogGeneralType.BallContinuousAtId
import P.ArithmeticHyperbolicity.LogGeneralType.CDistinct

noncomputable section

open Metric Set Filter Topology

namespace Arithmetic.Hyperbolic.Log

open Dist0EqAbsAddLtAddOfLtOfLeTheory MemCodiscreteWithinExtractZerosTheory

variable {N M : ℕ}

private theorem mvPolynomialIdentity_5 {p : MvPolynomial (Fin N) ℂ} {d : ℕ} (hp : p.IsHomogeneous d)
    (c : ℂ) (x : Space N) : MvPolynomial.eval (c • x) p = c ^ d * MvPolynomial.eval x p := by
  conv_lhs => rw [p.as_sum]
  conv_rhs => rw [p.as_sum]
  simp only [map_sum, Finset.mul_sum, MvPolynomial.eval_monomial]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hd : (m.sum fun _ k => k) = d := by
    simpa [Finsupp.weight_apply, Finsupp.sum] using hp (MvPolynomial.mem_support_iff.1 hm)
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow]
  rw [Finsupp.prod_mul, ← hd, Finsupp.prod, Finsupp.sum, Finset.prod_pow_eq_pow_sum]
  ring

private theorem differentiableGtMvPolynomial (p : MvPolynomial (Fin N) ℂ) :
    Differentiable ℂ fun x : Space N => MvPolynomial.eval x p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp => simp only [map_mul, MvPolynomial.eval_X]; exact hp.mul (differentiable_apply i)

private theorem valuePos_31 {x : Space N} (hx : x ≠ 0) : 0 < detIdentity x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
  exact Finset.sum_pos' (fun j _ => by positivity) ⟨i, Finset.mem_univ _, pow_pos (norm_pos_iff.2 hi) 2⟩

private theorem normIdentity_3 (c : ℂ) (v : Space N) : detIdentity (c • v) = ‖c‖ ^ 2 * detIdentity v := by
  simp [detIdentity, mul_pow, Finset.mul_sum]

private theorem valueNonneg_9 (v : Space N) : 0 ≤ detIdentity v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private def logPos (ρ : ℝ) (y x : Space N) : ℝ :=
  ρ * ‖star y ⬝ᵥ x‖ ^ 2 - detIdentity ((detIdentity y : ℂ) • x - (star y ⬝ᵥ x) • y)

private theorem continuousLogPos (ρ : ℝ) (y : Space N) : Continuous (logPos ρ y) := by
  show Continuous fun x => logPos ρ y x
  simp only [logPos, detIdentity, dotProduct]
  fun_prop

private theorem logPosIdentity (ρ : ℝ) (y x : Space N) (c : ℂ) :
    logPos ρ y (c • x) = ‖c‖ ^ 2 * logPos ρ y x := by
  have h1 : (detIdentity y : ℂ) • (c • x) - (star y ⬝ᵥ (c • x)) • y =
      c • ((detIdentity y : ℂ) • x - (star y ⬝ᵥ x) • y) := by
    rw [dotProduct_smul, smul_eq_mul, smul_sub, smul_comm c (detIdentity y : ℂ) x, mul_smul]
  rw [logPos, logPos, h1, normIdentity_3, dotProduct_smul, smul_eq_mul, norm_mul]
  ring

private theorem logPosEqNorm (ρ : ℝ) (y : Space N) (c : ℂ) :
    logPos ρ y (c • y) = ρ * ‖c‖ ^ 2 * detIdentity y ^ 2 := by
  have hyyImpl : star y ⬝ᵥ y = (detIdentity y : ℂ) := by
    simp [dotProduct, detIdentity, Complex.conj_mul']
  have h0 : (detIdentity y : ℂ) • (c • y) - (star y ⬝ᵥ (c • y)) • y = 0 := by
    rw [dotProduct_smul, hyyImpl, smul_smul, smul_eq_mul, mul_comm c, sub_self]
  rw [logPos, h0, dotProduct_smul, hyyImpl, smul_eq_mul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (valueNonneg_9 y)]
  simp [detIdentity]
  ring

private theorem logPosBound {ρ ρ' : ℝ} (h : ρ ≤ ρ') (y x : Space N) : logPos ρ y x ≤ logPos ρ' y x := by
  unfold logPos
  gcongr

private theorem addBound_101 (u v : Space N) : detIdentity (u + v) ≤ 2 * detIdentity u + 2 * detIdentity v := by
  unfold detIdentity
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have h1 := norm_add_le (u i) (v i)
  simp only [Pi.add_apply]
  nlinarith [sq_nonneg (‖u i‖ - ‖v i‖), norm_nonneg (u i), norm_nonneg (v i), norm_nonneg (u i + v i)]

private theorem normBoundInProof_15 (v : Space N) : detIdentity v ≤ N * ‖v‖ ^ 2 := by
  unfold detIdentity
  calc ∑ i, ‖v i‖ ^ 2 ≤ ∑ _i : Fin N, ‖v‖ ^ 2 :=
        Finset.sum_le_sum fun i _ => by gcongr; exact norm_le_pi_norm v i
    _ = N * ‖v‖ ^ 2 := by simp

private theorem normLeSqrt (v : Space N) : ‖v‖ ≤ Real.sqrt (detIdentity v) := by
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
  refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
  exact Finset.single_le_sum (f := fun i => ‖v i‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ i)

private theorem starDistinct {y x : Space N} (hy : 0 < detIdentity y) {ρ : ℝ} (hρ : ρ ≤ detIdentity y / 4)
    (hx : 0 < logPos ρ y x) : star y ⬝ᵥ x ≠ 0 ∧ detIdentity ((star y ⬝ᵥ x)⁻¹ • x) ≤ 3 / detIdentity y ∧
      1 / (4 * detIdentity y) ≤ detIdentity ((star y ⬝ᵥ x)⁻¹ • x) := by
  unfold logPos at hx
  set l := star y ⬝ᵥ x with starInProof_9
  have hl : l ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hx
    nlinarith [valueNonneg_9 ((detIdentity y : ℂ) • x - (0 : ℂ) • y)]
  set Z := l⁻¹ • x
  set W := (detIdentity y : ℂ) • Z - y
  have hW : (detIdentity y : ℂ) • x - l • y = l • W := by
    ext i
    simp only [W, Z, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
  have hl2Impl : 0 < ‖l‖ ^ 2 := by positivity
  have hAevalIdentity_63 : detIdentity W < ρ := by
    rw [hW, normIdentity_3] at hx
    nlinarith
  have hZModDistinct : detIdentity ((detIdentity y : ℂ) • Z) = detIdentity y ^ 2 * detIdentity Z := by
    rw [normIdentity_3, Complex.norm_real, Real.norm_of_nonneg hy.le]
  have hupImpl := addBound_101 W y
  have hlo := addBound_101 ((detIdentity y : ℂ) • Z) (-W)
  rw [show W + y = (detIdentity y : ℂ) • Z by simp [W], hZModDistinct] at hupImpl
  rw [show (detIdentity y : ℂ) • Z + -W = y by simp [W], hZModDistinct,
    show detIdentity (-W) = detIdentity W by simpa using normIdentity_3 (-1) W] at hlo
  have h0 := valueNonneg_9 W
  refine ⟨hl, ?_, ?_⟩
  · rw [le_div_iff₀ hy]
    nlinarith
  · rw [div_le_iff₀ (by positivity)]
    nlinarith

private theorem derivLePow (hG : DepLamAllDepData) {y : Space N} (hy : y ≠ 0) {ρ : ℝ}
    (hρ : ρ ≤ detIdentity y / 4) : ∃ K : ℝ, ∀ (X : ℂ → Space N) (s : ℝ), 0 < s → DifferentiableOn ℂ X (ball 0 s) →
      (∀ z ∈ ball (0 : ℂ) s, 0 < logPos ρ y (X z)) → measurableEqCons (X 0) (deriv X 0) ≤ K / s ^ 2 := by
  have hny : 0 < detIdentity y := valuePos_31 hy
  refine ⟨48 * N, fun X s hs hX hIcoInclusion => ?_⟩
  set l : Space N → ℂ := fun x => star y ⬝ᵥ x with starInProof_9
  have hLdNonneg : Differentiable ℂ l := by
    simp only [starInProof_9, dotProduct]
    fun_prop
  set Z : ℂ → Space N := fun z => (l (X z))⁻¹ • X z with spaceInProof_38
  have hb := fun z hz => starDistinct hny hρ (hIcoInclusion z hz)
  have h0s : (0 : ℂ) ∈ ball (0 : ℂ) s := mem_ball_self hs
  have hSumNeZero : DifferentiableOn ℂ (fun z => l (X z)) (ball 0 s) := hLdNonneg.comp_differentiableOn hX
  have hZIdentity : DifferentiableOn ℂ Z (ball 0 s) :=
    (hSumNeZero.inv fun z hz => (hb z hz).1).smul hX
  have hZ0 : DifferentiableAt ℂ Z 0 := hZIdentity.differentiableAt (isOpen_ball.mem_nhds h0s)
  have hAlgebraMapNeZero : DifferentiableAt ℂ (fun z => l (X z)) 0 := hSumNeZero.differentiableAt (isOpen_ball.mem_nhds h0s)
  have heq : (fun z => l (X z) • Z z) =ᶠ[𝓝 0] X := by
    filter_upwards [isOpen_ball.mem_nhds h0s] with z hz
    simp only [Z]
    rw [smul_smul, mul_inv_cancel₀ (show l (X z) ≠ 0 from (hb z hz).1), one_smul]
  have hderImpl : deriv X 0 = l (X 0) • deriv Z 0 + deriv (fun z => l (X z)) 0 • Z 0 :=
    ((hAlgebraMapNeZero.hasDerivAt.smul hZ0.hasDerivAt).congr_of_eventuallyEq heq.symm).deriv
  have hClosedBallMembership : X 0 = l (X 0) • Z 0 := heq.eq_of_nhds.symm
  obtain ⟨hl, hMatrixEqBy_14, hStar⟩ := hb 0 h0s
  have hAlgebraMapEqBy_3 : 0 < detIdentity (Z 0) := lt_of_lt_of_le (by positivity) hStar
  have hZne : Z 0 ≠ 0 := fun h => by simp [h, detIdentity] at hAlgebraMapEqBy_3
  obtain ⟨-, -, hfleImpl, hinv⟩ := ((hG N 0).2 (Z 0) hZne).2 (deriv Z 0)
  have hf : measurableEqCons (X 0) (deriv X 0) = measurableEqCons (Z 0) (deriv Z 0) := by
    have h1 := hinv (l (X 0)) (deriv (fun z => l (X z)) 0) hl
    rw [← hClosedBallMembership, ← hderImpl] at h1
    exact h1
  set T := Real.sqrt (3 / detIdentity y)
  have hs2Impl : 0 < s / 2 := half_pos hs
  have hcl' : closedBall (0 : ℂ) (s / 2) ⊆ ball 0 s := closedBall_subset_ball (half_lt_self hs)
  have hclImpl : closure (ball (0 : ℂ) (s / 2)) ⊆ ball 0 s := by rwa [closure_ball _ hs2Impl.ne']
  have hC := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hs2Impl (hZIdentity.mono hclImpl).diffContOnCl
    (C := T) fun z hz => (normLeSqrt _).trans (Real.sqrt_le_sqrt
      (hb z (hcl' (sphere_subset_closedBall hz))).2.1)
  have hT2Impl : T ^ 2 = 3 / detIdentity y := Real.sq_sqrt (by positivity)
  have hd2Impl : ‖deriv Z 0‖ ^ 2 ≤ (T / (s / 2)) ^ 2 := by gcongr
  have hN := normBoundInProof_15 (deriv Z 0)
  have hfd := hfleImpl
  rw [hf]
  calc measurableEqCons (Z 0) (deriv Z 0) ≤ detIdentity (deriv Z 0) / detIdentity (Z 0) := hfd
    _ ≤ detIdentity (deriv Z 0) * (4 * detIdentity y) := by
        rw [div_le_iff₀ hAlgebraMapEqBy_3]
        have := valueNonneg_9 (deriv Z 0)
        rw [div_le_iff₀ (by positivity)] at hStar
        nlinarith
    _ ≤ N * (T / (s / 2)) ^ 2 * (4 * detIdentity y) := by
        gcongr
        exact hN.trans (by gcongr)
    _ = 48 * N / s ^ 2 := by
        rw [div_pow, hT2Impl]
        field_simp
        ring

private theorem xEqZero_15 {x : Space N} (hx : detIdentity x = 0) : x = 0 := by
  funext i
  have h := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => by positivity)).1 hx i (Finset.mem_univ _)
  simpa using h

private theorem valuationIdentity_67 (extInProof_5 : ConeIsCompactCondition) {n : ℕ} {C : Cone N n} {x : Space N} (hx : x ∈ C.pts) :
    ∃ s : ℂ, s ≠ 0 ∧ s⁻¹ • x ∈ C.pts ∧ detIdentity (s⁻¹ • x) = 1 ∧ x = s • (s⁻¹ • x) := by
  have hpos := valuePos_31 hx.1
  have hs : (Real.sqrt (detIdentity x) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 hpos)
  refine ⟨Real.sqrt (detIdentity x), hs, (((extInProof_5 N n C).2.2 x hx).1 _ (inv_ne_zero hs)).1, ?_, ?_⟩
  · rw [normIdentity_3, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow,
      Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
  · rw [smul_smul, mul_inv_cancel₀ hs, one_smul]

private theorem existsPtsLogPos (extInProof_5 : ConeIsCompactCondition) {n : ℕ} {C : Cone N n} {y : Space N} (hy : y ∈ C.pts)
    {Q : Space N → Prop} (hQ : IsClosed {x | Q x}) (hQs : ∀ x ∈ C.pts, ∀ c : ℂ, c ≠ 0 → Q (c • x) → Q x)
    (complexInProof_11 : ∀ c : ℂ, c ≠ 0 → ¬ Q (c • y)) : ∃ ρ > 0, ∀ x ∈ C.pts, 0 ≤ logPos ρ y x → ¬ Q x := by
  set Z := {x ∈ C.pts | detIdentity x = 1} ∩ {x | Q x} with spaceInProof_38
  have hZImpl : IsCompact Z := (extInProof_5 N n C).1.inter_right hQ
  set g : Space N → ℝ := fun x => detIdentity ((detIdentity y : ℂ) • x - (star y ⬝ᵥ x) • y) with hgdef
  set f : Space N → ℝ := fun x => ‖star y ⬝ᵥ x‖ ^ 2 with hfdefImpl
  have hMem_25 : ∀ ρ x, logPos ρ y x = ρ * f x - g x := fun ρ x => rfl
  have hgcImpl : Continuous g := by
    have h1 := continuousLogPos 0 y
    have : g = fun x => - logPos 0 y x := by funext x; simp [hMem_25, f]
    rw [this]; exact h1.neg
  have hfc : Continuous f := by
    have h1 := (continuousLogPos 1 y).add hgcImpl
    have : f = fun x => logPos 1 y x + g x := by funext x; simp [hMem_25]
    rw [this]; exact h1
  have hValueEqZero_21 : ∀ x ∈ Z, 0 < g x := by
    rintro x ⟨⟨hx, hx1⟩, hQx⟩
    rcases (show (0 : ℝ) ≤ g x from Finset.sum_nonneg fun _ _ => by positivity).lt_or_eq with h | h
    · exact h
    exfalso
    have h0 := xEqZero_15 h.symm
    have hny : (detIdentity y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (valuePos_31 hy.1).ne'
    have hxy : x = ((detIdentity y : ℂ)⁻¹ * (star y ⬝ᵥ x)) • y := by
      rw [mul_smul, ← sub_eq_zero.1 h0, smul_smul, inv_mul_cancel₀ hny, one_smul]
    have hc : (detIdentity y : ℂ)⁻¹ * (star y ⬝ᵥ x) ≠ 0 := by
      intro hc
      rw [hc, zero_smul] at hxy
      rw [hxy] at hx1
      simp [detIdentity] at hx1
    exact complexInProof_11 _ hc (hxy ▸ hQx)
  obtain ⟨ρ, hρ, aevalInProof_85⟩ : ∃ ρ > 0, ∀ x ∈ Z, logPos ρ y x < 0 := by
    rcases Z.eq_empty_or_nonempty with hE | hNeInProof
    · exact ⟨1, one_pos, by simp [hE]⟩
    obtain ⟨inlInProof, hxm, hminImpl⟩ := hZImpl.exists_isMinOn hNeInProof hgcImpl.continuousOn
    obtain ⟨xM, hAevalEqRange, hmax⟩ := hZImpl.exists_isMaxOn hNeInProof hfc.continuousOn
    have hm := hValueEqZero_21 inlInProof hxm
    have hB : 0 ≤ f xM := by positivity
    refine ⟨g inlInProof / (f xM + 1), by positivity, fun x hx => ?_⟩
    rw [hMem_25]
    have h1 : f x ≤ f xM := hmax hx
    have h2 : g inlInProof ≤ g x := hminImpl hx
    have h3 : g inlInProof / (f xM + 1) * f x ≤ g inlInProof / (f xM + 1) * f xM := by gcongr
    have h4 : g inlInProof / (f xM + 1) * f xM < g inlInProof := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith
    linarith
  refine ⟨ρ, hρ, fun x hx hw hQx => ?_⟩
  obtain ⟨s, hs, hx1, hn1, hxs⟩ := valuationIdentity_67 extInProof_5 hx
  have hQ1Impl : Q (s⁻¹ • x) := hQs _ hx1 s hs (hxs ▸ hQx)
  have hw1 := aevalInProof_85 _ ⟨⟨hx1, hn1⟩, hQ1Impl⟩
  rw [hxs, logPosIdentity] at hw
  have : 0 < ‖s‖ ^ 2 := by positivity
  nlinarith

private theorem lBound_10 (extInProof_5 : ConeIsCompactCondition) {n : ℕ} {C : Cone N n} {S Δ : Set (Space M)}
    (hSMembership_2 : ∀ p ∈ S, ∀ c : ℂ, c ≠ 0 → c • p ∈ S) (hHyp : HyperbolicModulo S Δ) {A : Space N → Space M} {d : ℕ}
    (hA : Differentiable ℂ A) (hAs : ∀ (c : ℂ) x, A (c • x) = c ^ d • A x) {U : Set (Space N)}
    (hU : IsOpen U) (hASImpl : ∀ x ∈ C.pts ∩ U, A x ∈ S) {y : Space N} (hy : y ∈ C.pts) (hyU : y ∈ U)
    (hNotMem_2 : A y ∉ Δ) {ρ : ℝ} (hρ : 0 < ρ) (hIcoInclusion : ∀ x ∈ C.pts, 0 ≤ logPos ρ y x → x ∈ U)
    (hinj : ∀ x ∈ C.pts, x ∈ U → ∀ c : ℂ, A x = c • A y → ∃ μ : ℂ, μ ≠ 0 ∧ x = μ • y) :
    ∃ δ > 0, ∀ x ∈ C.pts, logPos ρ y x = 0 → ∀ c : ℂ, c ≠ 0 → ∀ L, Chain S L (A y) (c • A x) → δ ≤ L := by
  by_contra hcon
  simp only [not_exists, not_and, not_forall, not_le] at hcon
  set K := {x ∈ C.pts | detIdentity x = 1} ∩ {x | logPos ρ y x = 0} with hLogIdentity_4
  have hK : IsCompact K := (extInProof_5 N n C).1.inter_right (isClosed_eq (continuousLogPos ρ y) continuous_const)
  have hseq : ∀ k : ℕ, ∃ u ∈ K, ∃ L < 1 / ((k : ℝ) + 1), Chain S L (A y) (A u) := by
    intro k
    obtain ⟨x, hx, hw, c, hc, L, hL, hBlockTriangularEqBy⟩ := hcon (1 / ((k : ℝ) + 1)) (by positivity)
    obtain ⟨s, hs, hx1, hn1, hxs⟩ := valuationIdentity_67 extInProof_5 hx
    refine ⟨s⁻¹ • x, ⟨⟨hx1, hn1⟩, ?_⟩, L, hBlockTriangularEqBy, ?_⟩
    · show logPos ρ y (s⁻¹ • x) = 0
      rw [logPosIdentity, hw, mul_zero]
    · have h2 := reflHc hL (inv_ne_zero (mul_ne_zero hc (pow_ne_zero d hs)))
      have e1 : (c * s ^ d)⁻¹ * c * s ^ d = 1 := by
        rw [mul_assoc, inv_mul_cancel₀ (mul_ne_zero hc (pow_ne_zero d hs))]
      rwa [hxs, hAs, smul_smul, smul_smul, e1, one_smul] at h2
  choose u hu L hL hch using hseq
  obtain ⟨xs, hxs, φ, hφ, hlim⟩ := hK.tendsto_subseq hu
  have hPtsIdentity_6 : xs ∈ C.pts := hxs.1.1
  have hLeOfEqIdentity : xs ∈ U := hIcoInclusion xs hPtsIdentity_6 (le_of_eq hxs.2.symm)
  have hFilterIdentity_10 : Filter.Tendsto (u ∘ φ) Filter.atTop (𝓝[C.pts] xs) :=
    tendsto_nhdsWithin_iff.2 ⟨hlim, Filter.Eventually.of_forall fun k => (hu (φ k)).1.1⟩
  have hzeroImpl : ∀ ε > 0, ∃ L < ε, Chain S L (A y) (A xs) := by
    intro ε hε
    have logHeightLeFinrank := hFilterIdentity_10.eventually (pts_4 extInProof_5 hSMembership_2 hA hAs hU hASImpl hPtsIdentity_6 hLeOfEqIdentity (half_pos hε))
    have finsuppSingle_53 : ∀ᶠ k in Filter.atTop, 1 / ((φ k : ℝ) + 1) < ε / 2 := by
      obtain ⟨k₀, hk₀⟩ := exists_nat_one_div_lt (half_pos hε)
      refine Filter.eventually_atTop.2 ⟨k₀, fun k hk => lt_of_le_of_lt ?_ hk₀⟩
      have : (k₀ : ℝ) ≤ φ k := by exact_mod_cast hk.trans (hφ.id_le k)
      gcongr
    obtain ⟨k, hk1Impl, hk2Impl⟩ := (logHeightLeFinrank.and finsuppSingle_53).exists
    obtain ⟨L', hL', hch'⟩ := (hk1Impl 1 one_ne_zero).2
    rw [one_smul] at hch'
    exact ⟨L (φ k) + L', by linarith [hL (φ k)], reflReflHc (hch (φ k)) hch'⟩
  rcases hHyp (A y) (hASImpl y ⟨hy, hyU⟩) (A xs) (hASImpl xs ⟨hPtsIdentity_6, hLeOfEqIdentity⟩) hzeroImpl with ⟨c, hc⟩ | ⟨hyDImpl, -⟩
  · obtain ⟨μ, hμ, hNormEqLeMaxLeft⟩ := hinj xs hPtsIdentity_6 hLeOfEqIdentity c hc
    have h1 : logPos ρ y xs = 0 := hxs.2
    rw [hNormEqLeMaxLeft, logPosEqNorm] at h1
    have hny := valuePos_31 hy.1
    have : 0 < ρ * ‖μ‖ ^ 2 * detIdentity y ^ 2 := by positivity
    linarith
  · exact hNotMem_2 hyDImpl

private theorem logStrictBound_7 {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε > 0, ε < 1 ∧ ∀ s : ℝ, 0 ≤ s → s < ε → Real.log ((1 + s) / (1 - s)) < δ := by
  have hc : ContinuousAt (fun s : ℝ => Real.log ((1 + s) / (1 - s))) 0 := by
    refine ContinuousAt.log ?_ (by norm_num)
    exact (continuous_const.add continuous_id).continuousAt.div
      (continuous_const.sub continuous_id).continuousAt (by norm_num)
  obtain ⟨ε₀, hε₀, hε⟩ := Metric.continuousAt_iff.1 hc δ hδ
  refine ⟨min ε₀ (1 / 2), lt_min hε₀ (by norm_num), (min_le_right _ _).trans_lt (by norm_num),
    fun s hs0 hs => ?_⟩
  have h1 := hε (x := s) (by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hs0]; exact hs.trans_le (min_le_left _ _))
  simp only [add_zero, sub_zero, div_one, Real.log_one, Real.dist_eq] at h1
  exact (le_abs_self _).trans_lt h1

private theorem ptsToConeMem (extInProof_5 : ConeIsCompactCondition) {n : ℕ} (C : Pair N n) {x : Space N} (hx : x ∈ C.valuationBound_6)
    {c : ℂ} (hc : c ≠ 0) : c • x ∈ C.valuationBound_6 := by
  have hcx : c • x ∈ C.pts := (((extInProof_5 N n C.toCone).2.2 x hx.1).1 c hc).1
  refine ⟨hcx, ((C.fibre _ hcx).2.2.2.2).1 fun V hV => ?_⟩
  have hVx : C.EqnCondition x V := by
    have := (((extInProof_5 N n C.toCone).2.2 (c • x) hcx).1 c⁻¹ (inv_ne_zero hc)).2 V hV
    rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this
  obtain ⟨c', hc'⟩ := ((C.fibre x hx.1).2.2.2.2).2 hx.2 V hVx
  refine ⟨(c ^ C.e)⁻¹ • c', ?_⟩
  rw [← hc']
  funext l
  simp only [sumEqRange, Pi.smul_apply, smul_eq_mul, mvPolynomialIdentity_5 (C.degrees.1 _ l)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hce : c ^ C.e ≠ 0 := pow_ne_zero _ hc
  field_simp

theorem spaceMvPolynomial : BrodyCondition := by
  intro hG extInProof_5 N n M e e' C S Δ a₀ b h hS0 hSMembership_2 hHyp he hb ha hloc hab y hy hhy hNotMem_2
  set A : Space N → Space M := fun x i => MvPolynomial.eval x (a₀ i) with hAEqAdd
  set B : Space M → Space N := fun q l => MvPolynomial.eval q (b l) with hBdefImpl
  have gam_3 : Differentiable ℂ A := differentiable_pi.2 fun i => differentiableGtMvPolynomial (a₀ i)
  have hAs : ∀ (c : ℂ) x, A (c • x) = c ^ e' • A x := fun c x => funext fun i => by
    simp [A, mvPolynomialIdentity_5 (ha i)]
  have hBs : ∀ (c : ℂ) q, B (c • q) = c ^ e • B q := fun c q => funext fun l => by
    simp [B, mvPolynomialIdentity_5 (hb l)]
  have hBA : ∀ x ∈ C.pts, B (A x) = MvPolynomial.eval x h • x := fun x hx => funext fun l => by
    simpa [B, A] using hab x hx l
  have hB0 : B 0 = 0 := by
    have := hBs 0 0
    rwa [zero_smul, zero_pow he.ne', zero_smul] at this
  have hInsertEqBy_2 : ∀ x ∈ C.valuationBound_6, A x ∈ insert 0 S := by
    intro x hx
    obtain ⟨a, haS, hrel⟩ := hloc x hx
    by_cases h0 : A x = 0
    · exact Or.inl h0
    refine Or.inr (vMemS_2 hS0 hSMembership_2 haS h0 fun i j => ?_)
    simpa [A] using hrel x hx.1 i j
  set U : Set (Space N) := {x | MvPolynomial.eval x h ≠ 0} ∩ {x | ∃ l, MvPolynomial.eval x (C.boundaryFrom l) ≠ 0}
    with hUdef
  have hU : IsOpen U := by
    refine (isOpen_ne_fun (MvPolynomial.continuous_eval h) continuous_const).inter ?_
    rw [Set.ofPred_exists]
    exact isOpen_iUnion fun l => isOpen_ne_fun (MvPolynomial.continuous_eval _) continuous_const
  have hASImpl : ∀ x ∈ C.pts ∩ U, A x ∈ S := by
    rintro x ⟨hx, hxU⟩
    rcases hInsertEqBy_2 x ⟨hx, hxU.2⟩ with h0 | h0
    · exfalso
      have h1 := hBA x hx
      rw [show A x = 0 from h0, hB0] at h1
      exact smul_ne_zero hxU.1 hx.1 h1.symm
    · exact h0
  have hpts : ∀ x ∈ C.pts, ∀ c : ℂ, c ≠ 0 → c • x ∈ C.pts := fun x hx c hc =>
    (((extInProof_5 N n C.toCone).2.2 x hx).1 c hc).1
  have hUs : ∀ x ∈ C.pts, ∀ c : ℂ, c ≠ 0 → x ∈ U → c • x ∈ U := by
    intro x hx c hc hxU
    refine ⟨fun hcx => ?_, (ptsToConeMem extInProof_5 C ⟨hx, hxU.2⟩ hc).2⟩
    have h1 := hBA (c • x) (hpts x hx c hc)
    rw [hAs, hBs, hBA x hx] at h1
    have h2 : MvPolynomial.eval (c • x) h = 0 := hcx
    rw [h2, zero_smul, smul_smul] at h1
    exact smul_ne_zero (mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ hc)) hxU.1) hx.1 h1
  have hyU : y ∈ U := ⟨hhy, hy.2⟩
  obtain ⟨ρ₁, hSizeLePow, hIsClosedCompl⟩ := existsPtsLogPos extInProof_5 hy.1 (Q := fun x => x ∉ U) hU.isClosed_compl
    (fun x hx c hc hQ hxU => hQ (hUs x hx c hc hxU))
    (fun c hc hQ => hQ (hUs y hy.1 c hc hyU))
  have hny : 0 < detIdentity y := valuePos_31 hy.1.1
  set ρ := min ρ₁ (detIdentity y / 4) with hMaxSqrtEqMax
  have kInProof : 0 < ρ := lt_min hSizeLePow (by positivity)
  have hIcoInclusion : ∀ x ∈ C.pts, 0 ≤ logPos ρ y x → x ∈ U := fun x hx hw =>
    not_not.1 (hIsClosedCompl x hx (hw.trans (logPosBound (min_le_left _ _) y x)))
  have hinj : ∀ x ∈ C.pts, x ∈ U → ∀ c : ℂ, A x = c • A y → ∃ μ : ℂ, μ ≠ 0 ∧ x = μ • y := by
    intro x hx hxU c hc
    have h1 := hBA x hx
    rw [hc, hBs, hBA y hy.1, smul_smul] at h1
    refine ⟨(MvPolynomial.eval x h)⁻¹ * (c ^ e * MvPolynomial.eval y h), ?_, ?_⟩
    · rintro h0
      apply hx.1
      have h3 : c ^ e * MvPolynomial.eval y h = 0 :=
        (mul_eq_zero.1 h0).resolve_left (inv_ne_zero hxU.1)
      have h2 : MvPolynomial.eval x h • x = 0 := by
        rw [← h1, h3, zero_smul]
      exact (smul_eq_zero.1 h2).resolve_left hxU.1
    · rw [mul_smul, h1, smul_smul, inv_mul_cancel₀ hxU.1, one_smul]
  obtain ⟨δ, hδ, hMvPolynomialIdentity_30⟩ := lBound_10 extInProof_5 hSMembership_2 hHyp gam_3 hAs hU hASImpl hy.1 hyU hNotMem_2 kInProof hIcoInclusion hinj
  obtain ⟨ε, hε0, hSubMemPow, hHalfPos_6⟩ := logStrictBound_7 (half_pos hδ)
  obtain ⟨K, hK⟩ := derivLePow hG hy.1.1 (min_le_right _ _)
  refine ⟨K / (ε / 2) ^ 2, ?_⟩
  have hwy : 0 < logPos ρ y y := by
    have h1 := logPosEqNorm ρ y 1
    rw [one_smul, norm_one] at h1
    rw [h1]
    positivity
  have hMvPolynomialIdentity_12 : ∀ᶠ x in 𝓝 y, 0 < logPos ρ y x :=
    (continuousLogPos ρ y).continuousAt.eventually (lt_mem_nhds hwy)
  have hClosedBallIdentity := pts_4 extInProof_5 hSMembership_2 gam_3 hAs hU hASImpl hy.1 hyU (half_pos hδ)
  rw [eventually_nhdsWithin_iff] at hClosedBallIdentity
  filter_upwards [hMvPolynomialIdentity_12, hClosedBallIdentity] with x hx1 hx2
  intro X hX hClosedBallMembership
  have hPtsEqMemBallSelf : x ∈ C.pts := hClosedBallMembership ▸ (hX.2 0 (mem_ball_self one_pos)).1
  set F : ℂ → Space M := fun z => A (X z) with hArgIdentity
  have hF : DifferentiableOn ℂ F (ball 0 1) := gam_3.comp_differentiableOn hX.1
  have flatAlgebraMap : ∀ z ∈ ball (0 : ℂ) 1, F z ∈ insert 0 S := fun z hz => hInsertEqBy_2 _ (hX.2 z hz)
  have hSpaceMembership : ∀ z ∈ ball (0 : ℂ) 1, ∃ E : ℂ → Space M, ContinuousAt E z ∧ E z ∈ S ∧
      ∀ᶠ ζ in 𝓝 z, ∀ i j, E ζ i * F ζ j = E ζ j * F ζ i := by
    intro z hz
    obtain ⟨a, haS, hrel⟩ := hloc (X z) (hX.2 z hz)
    have sumBound : Differentiable ℂ fun x : Space N => fun i => MvPolynomial.eval x (a i) :=
      differentiable_pi.2 fun i => differentiableGtMvPolynomial (a i)
    refine ⟨fun ζ i => MvPolynomial.eval (X ζ) (a i),
      sumBound.continuous.continuousAt.comp (hX.1.continuousOn.continuousAt (isOpen_ball.mem_nhds hz)), haS, ?_⟩
    filter_upwards [isOpen_ball.mem_nhds hz] with ζ hζ
    intro i j
    simpa [F, A] using hrel (X ζ) (hX.2 ζ hζ).1 i j
  have hBall : ∀ z ∈ ball (0 : ℂ) 1, X z ∈ U → F z ≠ 0 := fun z hz hzUImpl h0 =>
    hS0 (h0 ▸ hASImpl (X z) ⟨(hX.2 z hz).1, hzUImpl⟩)
  have hxU : x ∈ U := hIcoInclusion x hPtsEqMemBallSelf hx1.le
  have hF0 : F 0 ≠ 0 := hBall 0 (mem_ball_self one_pos) (hClosedBallMembership ▸ hxU)
  obtain ⟨G, differentiableAtInProof_33, hBallMembership_3, errInProof_15⟩ := cDistinct_3 hS0 hSMembership_2 hF flatAlgebraMap hSpaceMembership hF0 (r := 1 / 2) (by norm_num)
  have hCardEqLeTrans : ε / 2 < 1 / 2 := by linarith
  have hinImpl : ∀ z ∈ ball (0 : ℂ) (ε / 2), 0 < logPos ρ y (X z) := by
    intro z hz
    by_contra hle'
    have hle := not_lt.1 hle'
    have hz1Impl : ∀ t ∈ Icc (0 : ℝ) 1, ((t : ℂ) • z) ∈ ball (0 : ℂ) (ε / 2) := by
      intro t ht
      rw [mem_ball_zero_iff] at hz ⊢
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ht.1]
      calc t * ‖z‖ ≤ 1 * ‖z‖ := by gcongr; exact ht.2
        _ < ε / 2 := by rw [one_mul]; exact hz
    have hsub : ball (0 : ℂ) (ε / 2) ⊆ ball 0 1 := ball_subset_ball (by linarith)
    have hcont : ContinuousOn (fun t : ℝ => logPos ρ y (X ((t : ℂ) • z))) (Icc 0 1) := by
      refine (continuousLogPos ρ y).comp_continuousOn ?_
      refine (hX.1.continuousOn.mono hsub).comp (by fun_prop : Continuous fun t : ℝ => (t : ℂ) • z).continuousOn
        (fun t ht => hz1Impl t ht)
    have shrinkInProof : (0 : ℝ) ∈ Icc (logPos ρ y (X (((1 : ℝ) : ℂ) • z))) (logPos ρ y (X (((0 : ℝ) : ℂ) • z))) := by
      refine ⟨by simpa using hle, ?_⟩
      simpa [hClosedBallMembership] using hx1.le
    obtain ⟨t, ht, hwt⟩ := intermediate_value_Icc' zero_le_one hcont shrinkInProof
    set w : ℂ := (t : ℂ) • z with starInProof_8
    have hw : w ∈ ball (0 : ℂ) (ε / 2) := hz1Impl t ht
    have hw1 : w ∈ ball (0 : ℂ) 1 := hsub hw
    have hPtsIdentity_5 : X w ∈ C.pts := (hX.2 w hw1).1
    have hwUImpl : X w ∈ U := hIcoInclusion _ hPtsIdentity_5 (le_of_eq hwt.symm)
    obtain ⟨padicIntDistinct, algebraMapInProof_149, submoduleInProof_679⟩ := errInProof_15 w (ball_subset_ball hCardEqLeTrans.le hw) (hBall w hw1 hwUImpl)
    obtain ⟨c0, hc0, hG0Impl⟩ := errInProof_15 0 (mem_ball_self (by norm_num)) hF0
    obtain ⟨L₁, hL₁, hch₁⟩ := (hx2 hPtsEqMemBallSelf c0 hc0).1
    have hmapImpl : ∀ z' ∈ ball (0 : ℂ) 1, (1 / 2 : ℂ) * z' ∈ ball (0 : ℂ) (1 / 2) := by
      intro z' hz'
      rw [mem_ball_zero_iff] at hz' ⊢
      rw [norm_mul]
      norm_num
      linarith
    have hD : DifferentiableOn ℂ (fun z' => G ((1 / 2 : ℂ) * z')) (ball 0 1) :=
      differentiableAtInProof_33.comp (by fun_prop) hmapImpl
    have hDS : ∀ z' ∈ ball (0 : ℂ) 1, G ((1 / 2 : ℂ) * z') ∈ S := fun z' hz' => hBallMembership_3 _ (hmapImpl z' hz')
    have hw2Impl : ‖(2 : ℂ) * w‖ < ε := by
      rw [mem_ball_zero_iff] at hw
      rw [norm_mul]
      norm_num
      linarith
    have hch₂ := logInProof_62 (fun z' => G ((1 / 2 : ℂ) * z')) hD hDS (a := 2 * w) (c := 1)
      (hw2Impl.trans hSubMemPow) one_ne_zero
    have hD0 : G ((1 / 2 : ℂ) * 0) = c0 • A x := by
      rw [mul_zero, hG0Impl]
      simp [F, hClosedBallMembership]
    have hDa : (1 : ℂ) • G ((1 / 2 : ℂ) * (2 * w)) = padicIntDistinct • A (X w) := by
      rw [one_smul, show (1 / 2 : ℂ) * (2 * w) = w by ring, submoduleInProof_679]
    rw [hD0, hDa] at hch₂
    have hch := reflReflHc hch₁ hch₂
    have hlowImpl := hMvPolynomialIdentity_30 (X w) hPtsIdentity_5 hwt padicIntDistinct algebraMapInProof_149 _ hch
    have differentiableOnEqExp := hHalfPos_6 ‖(2 : ℂ) * w‖ (norm_nonneg _) hw2Impl
    linarith
  have hXs : DifferentiableOn ℂ X (ball 0 (ε / 2)) := hX.1.mono (ball_subset_ball (by linarith))
  have := hK X (ε / 2) (by positivity) hXs hinImpl
  rwa [hClosedBallMembership] at this

end Arithmetic.Hyperbolic.Log
