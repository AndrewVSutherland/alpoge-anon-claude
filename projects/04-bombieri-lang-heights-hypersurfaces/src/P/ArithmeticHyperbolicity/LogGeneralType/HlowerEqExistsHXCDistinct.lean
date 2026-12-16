import P.ArithmeticHyperbolicity.LogGeneralType.ConeConditionPtsConditionCondition
import P.ArithmeticHyperbolicity.HolomorphicCurveEstimates.StrictMonoGtAtTop2
import P.ArithmeticHyperbolicity.PlurisubharmonicWeights.ClosedBallBound
import P.ArithmeticHyperbolicity.LogGeneralType.ExistsHXCDistinct
import P.ArithmeticHyperbolicity.LogGeneralType.AtTopGt

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace Arithmetic.Hyperbolic.Log

variable {N n : ℕ}

private lemma detIdentityNonneg (v : Space N) : 0 ≤ detIdentity v := Finset.sum_nonneg fun i _ => by positivity

private lemma normLeSqrt (v : Space N) : ‖v‖ ≤ Real.sqrt (detIdentity v) := by
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
  have h : ‖v i‖ ^ 2 ≤ detIdentity v :=
    Finset.single_le_sum (f := fun i => ‖v i‖ ^ 2) (fun i _ => by positivity) (Finset.mem_univ i)
  simpa [abs_of_nonneg (norm_nonneg (v i))] using Real.abs_le_sqrt h

private lemma normIdentity_3 (c : ℂ) (v : Space N) : detIdentity (c • v) = ‖c‖ ^ 2 * detIdentity v := by
  simp only [detIdentity, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

private lemma detIdentityEqZero : detIdentity (0 : Space N) = 0 := by simp [detIdentity]

private lemma valueNonneg_145 (X : ℂ → Space N) : 0 ≤ ballDetIdentity X :=
  setIntegral_nonneg measurableSet_ball fun _ _ => div_nonneg (detIdentityNonneg _) (detIdentityNonneg _)

private lemma arithmeticHyperbolicEq (hG : DepLamAllDepData) {y : Space N} (hy : y ≠ 0) (V : Space N) {c : ℂ} (hc : c ≠ 0) :
    measurableEqCons (c • y) (c • V) = measurableEqCons y V := by
  simpa using (((hG N 0).2 y hy).2 V).2.2.2 c 0 hc

private lemma derivIdentity_6 {X : ℂ → Space N} (hX : DifferentiableOn ℂ X (ball 0 1)) (c : ℂ) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) : deriv (fun w => c • X w) z = c • deriv X z :=
  deriv_const_smul c ((hX z hz).differentiableAt (isOpen_ball.mem_nhds hz))

section ConeSpaceToConeEqnData
variable (C : ConeSpaceToConeEqnData N n) (δ : ℝ) (φ : Space N → ℝ)

private lemma constSmulToConeGt (hP : PairPtsCondition) {x : Space N} {X : ℂ → Space N} (hX : C.NatAbsMinCondition x X)
    {c : ℂ} (hc : c ≠ 0) : C.NatAbsMinCondition x fun z => c • X z := by
  obtain ⟨⟨hd, hp⟩, ⟨c₀, h₀⟩, hi⟩ := hX
  refine ⟨⟨hd.const_smul c, fun z hz => ((hP N n C.toPair _ (hp z hz).1).2.2.1 (hp z hz)).1 c hc⟩,
    ⟨c * c₀, by simp [h₀, smul_smul]⟩, ?_⟩
  refine hi.congr_fun (fun z hz => ?_) measurableSet_ball
  have hNeInProof : detIdentity (X z) ≠ 0 := by
    intro h0
    have : X z = 0 := by
      funext i
      have h := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by positivity)).1 h0 i (Finset.mem_univ i)
      simpa using h
    exact (hp z hz).1.1 this
  have hc2Impl : ‖c‖ ^ 2 ≠ 0 := by positivity
  simp only [derivIdentity_6 hd c hz, normIdentity_3]
  field_simp

private lemma setIntegralCongrFunMeasurableSetGt {X : ℂ → Space N} (hX : C.toPair.DifferentiableOnBallCondition X) {c : ℂ} (hc : c ≠ 0) :
    ballDetIdentity (fun z => c • X z) = ballDetIdentity X := by
  refine setIntegral_congr_fun measurableSet_ball fun z hz => ?_
  have hNeInProof : detIdentity (X z) ≠ 0 := by
    intro h0
    have : X z = 0 := by
      funext i
      have h := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by positivity)).1 h0 i (Finset.mem_univ i)
      simpa using h
    exact (hX.2 z hz).1.1 this
  have hc2Impl : ‖c‖ ^ 2 ≠ 0 := by positivity
  simp only [derivIdentity_6 hX.1 c hz, normIdentity_3]
  field_simp

private lemma unfoldSetIntegralCongrFunGt (hF : SpaceContinuousOnCondition) (hφ : ContDiffOnCondition φ) {X : ℂ → Space N} (hX : C.toPair.DifferentiableOnBallCondition X)
    {c : ℂ} (hc : c ≠ 0) : C.ballLog δ φ (fun z => c • X z) = C.ballLog δ φ X := by
  obtain ⟨b, hb⟩ := (hF N n C δ φ hφ).2.1
  refine setIntegral_congr_fun measurableSet_ball fun z hz => ?_
  simp only [derivIdentity_6 hX.1 c hz]
  congr 1
  simpa using ((hb _ (hX.2 z hz).1).2 (deriv X z)).2.2 c 0 hc

private lemma mvPolynomialIdentity_267 (hG : DepLamAllDepData) (hF : SpaceContinuousOnCondition) (hφ : ContDiffOnCondition φ) (ε : ℝ) {X : ℂ → Space N}
    (hX : C.toPair.DifferentiableOnBallCondition X) {c : ℂ} (hc : c ≠ 0) : C.mvPolynomialInProof_4 δ φ ε (fun z => c • X z) = C.mvPolynomialInProof_4 δ φ ε X := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  simp only [ConeSpaceToConeEqnData.mvPolynomialInProof_4, unfoldSetIntegralCongrFunGt C δ φ hF hφ hX hc, setIntegralCongrFunMeasurableSetGt C hX hc, derivIdentity_6 hX.1 c h0,
    arithmeticHyperbolicEq hG (hX.2 0 h0).1.1 _ hc]

private lemma xGt_3 {x : Space N} (hx : x ∈ C.valuationBound_6) : C.NatAbsMinCondition x fun _ => x :=
  ⟨⟨differentiableOn_const x, fun _ _ => hx⟩, ⟨1, (one_smul ℂ x).symm⟩, by simp [detIdentity]⟩

private lemma mvPolynomialEqZero_53 (hF : SpaceContinuousOnCondition) (hφ : ContDiffOnCondition φ) (ε : ℝ) {x : Space N} (hx : x ∈ C.pts) :
    C.mvPolynomialInProof_4 δ φ ε (fun _ => x) = 0 := by
  obtain ⟨H, -, hH⟩ := (hF N n C δ φ hφ).1
  have hform : C.natDegreeIdentity δ φ x 0 = 0 := by rw [((hH x hx).2 0)]; simp [distBound_4]
  simp [ConeSpaceToConeEqnData.mvPolynomialInProof_4, ConeSpaceToConeEqnData.ballLog, ballDetIdentity, measurableEqCons, detIdentity, hform]

private lemma derivLeD (hG : DepLamAllDepData) (hP : PairPtsCondition) {x : Space N} {D : ℝ} (hbal : C.toPair.DerivCondition x D)
    {X : ℂ → Space N} (hX : C.NatAbsMinCondition x X) : measurableEqCons (X 0) (deriv X 0) ≤ D := by
  obtain ⟨hd, ⟨c, hc⟩, -⟩ := id hX
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hClosedBallMembership : X 0 ≠ 0 := (hd.2 0 h0).1.1
  have hc0 : c ≠ 0 := by rintro rfl; simp at hc; exact hClosedBallMembership hc
  have hdisc : C.toPair.DifferentiableOnBallCondition fun z => c⁻¹ • X z := (constSmulToConeGt C hP hX (inv_ne_zero hc0)).1
  have h := hbal _ hdisc (by simp [hc, smul_smul, inv_mul_cancel₀ hc0])
  rw [derivIdentity_6 hd.1 _ h0] at h
  have he : measurableEqCons (X 0) (deriv X 0) = measurableEqCons x (c⁻¹ • deriv X 0) := by
    rw [← arithmeticHyperbolicEq hG hClosedBallMembership (deriv X 0) (inv_ne_zero hc0)]
    simp [hc, smul_smul, inv_mul_cancel₀ hc0]
  rw [he]; exact h

end ConeSpaceToConeEqnData

section ConeSpaceToConeEqnData
variable (C : ConeSpaceToConeEqnData N n) (δ : ℝ) (φ : Space N → ℝ)

private lemma subBound_2 (hG : DepLamAllDepData) (hP : PairPtsCondition) {x : Space N} {D A ε : ℝ} (hbal : C.toPair.DerivCondition x D)
    (hA : ∀ X, C.NatAbsMinCondition x X → -A ≤ C.ballLog δ φ X) {X : ℂ → Space N} (hX : C.NatAbsMinCondition x X) :
    C.mvPolynomialInProof_4 δ φ ε X ≤ D + A - ε * ballDetIdentity X := by
  have h1 := derivLeD C hG hP hbal hX
  have h2 := hA X hX
  simp only [ConeSpaceToConeEqnData.mvPolynomialInProof_4]
  linarith

private lemma existsMvPolynomialXGt (hH : SpaceIsOpenCondition) (hG : DepLamAllDepData) (hP : PairPtsCondition) (hF : SpaceContinuousOnCondition)
    (hE : SpaceDifferentiableOnCondition) (hD : SpaceIooCondition) (valuationAeval : PairSpaceCondition_2) (hφ : ContDiffOnCondition φ) {x : Space N} {D A : ℝ} (hx : x ∈ C.valuationBound_6)
    (hbal : C.toPair.DerivCondition x D) (hA : ∀ X, C.NatAbsMinCondition x X → -A ≤ C.ballLog δ φ X) {ε : ℝ} (hε : 0 < ε) :
    ∃ X, C.MvPolynomialCondition_5 δ φ ε x X := by
  set S := {g | ∃ X, C.NatAbsMinCondition x X ∧ C.mvPolynomialInProof_4 δ φ ε X = g} with hS
  have hNeInProof : S.Nonempty := ⟨_, fun _ => x, xGt_3 C hx, rfl⟩
  have hbdd : BddAbove S := by
    refine ⟨D + A, ?_⟩
    rintro g ⟨X, hX, rfl⟩
    have := subBound_2 C δ φ (ε := ε) hG hP hbal hA hX
    nlinarith [valueNonneg_145 X]
  set M := sSup S with hM
  have hseq : ∀ k : ℕ, ∃ X, C.NatAbsMinCondition x X ∧ X 0 = x ∧ M - 1 / (k + 1) < C.mvPolynomialInProof_4 δ φ ε X := by
    intro k
    have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    obtain ⟨g, ⟨X, hX, rfl⟩, hg⟩ := exists_lt_of_lt_csSup hNeInProof (show M - 1 / ((k : ℝ) + 1) < M by linarith)
    obtain ⟨c, hc⟩ := hX.2.1
    have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
    have hc0 : c ≠ 0 := by rintro rfl; simp at hc; exact (hX.1.2 0 h0).1.1 hc
    refine ⟨fun z => c⁻¹ • X z, constSmulToConeGt C hP hX (inv_ne_zero hc0), ?_, ?_⟩
    · simp [hc, smul_smul, inv_mul_cancel₀ hc0]
    · rwa [mvPolynomialIdentity_267 C δ φ hG hF hφ ε hX.1 (inv_ne_zero hc0)]
  choose X hOneStrictBound_4 hClosedBallMembership hGDivisibility using hseq
  set L := (D + A - M + 1) / ε with hL
  have liminfInProof : ∀ k, ballDetIdentity (X k) ≤ L := by
    intro k
    have h1 := subBound_2 C δ φ (ε := ε) hG hP hbal hA (hOneStrictBound_4 k)
    have h2 := hGDivisibility k
    have h3 : 1 / ((k : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    rw [hL, le_div_iff₀ hε]
    nlinarith
  have hxpos : 0 < detIdentity x := by
    rcases (detIdentityNonneg x).lt_or_eq with h | h
    · exact h
    · exfalso
      have : x = 0 := by
        funext i
        have h' := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by positivity)).1 h.symm i (Finset.mem_univ i)
        simpa using h'
      exact hx.1.1 this
  have hbdImpl : ∀ r < 1, ∃ κ : ℝ, ∀ k, ∀ z ∈ closedBall (0 : ℂ) r,
      Real.exp (-κ) * detIdentity x ≤ detIdentity (X k z) ∧ detIdentity (X k z) ≤ Real.exp κ * detIdentity x := by
    intro r hr
    obtain ⟨κ, hκ⟩ := NormImageSubLeOfNormDerivLeSegmentTheory.closedBallBound (N := N) hE L r hr
    refine ⟨κ, fun k z hz => ?_⟩
    have := hκ (X k) (hOneStrictBound_4 k).1.1 (fun z hz => ((hOneStrictBound_4 k).1.2 z hz).1.1) (hOneStrictBound_4 k).2.2 (liminfInProof k) z hz
    rwa [hClosedBallMembership k] at this
  have hb : ∀ r < 1, ∃ K, ∀ k, ∀ z ∈ closedBall (0 : ℂ) r, ‖X k z‖ ≤ K := by
    intro r hr
    obtain ⟨κ, hκ⟩ := hbdImpl r hr
    exact ⟨Real.sqrt (Real.exp κ * detIdentity x), fun k z hz =>
      (normLeSqrt _).trans (Real.sqrt_le_sqrt (hκ k z hz).2)⟩
  obtain ⟨Y, σ, hσ, differentiableOnBall_3, hconv⟩ :=
    IInterMemTendstoLocallyUniformlyOnTheory.strictMonoGtAtTop hH X (fun k => (hOneStrictBound_4 k).1.1) hb
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hYne : ∀ z ∈ ball (0 : ℂ) 1, Y z ≠ 0 := by
    intro z hz filterUpwardsInProof_6
    have ht : Tendsto (fun k => X (σ k) z) atTop (𝓝 (Y z)) := hconv.tendsto_at hz
    obtain ⟨κ, hκ⟩ := hbdImpl ‖z‖ (by simpa using hz)
    have hContDiffEqContDiffId : Continuous (detIdentity : Space N → ℝ) := by unfold detIdentity; fun_prop
    have hlowImpl : Real.exp (-κ) * detIdentity x ≤ detIdentity (Y z) :=
      ge_of_tendsto ((hContDiffEqContDiffId.tendsto _).comp ht)
        (Eventually.of_forall fun k => (hκ (σ k) z (by simp)).1)
    rw [filterUpwardsInProof_6, detIdentityEqZero] at hlowImpl
    have : 0 < Real.exp (-κ) * detIdentity x := by positivity
    linarith
  have hY0Impl : Y 0 = x := by
    have ht : Tendsto (fun k => X (σ k) 0) atTop (𝓝 (Y 0)) := hconv.tendsto_at h0
    simp only [hClosedBallMembership] at ht
    exact (tendsto_nhds_unique tendsto_const_nhds ht).symm
  have hToPairIdentity_3 : C.toPair.DifferentiableOnBallCondition Y :=
    valuationAeval N n C.toPair (fun k => X (σ k)) Y (fun k => (hOneStrictBound_4 (σ k)).1) hconv hYne (hY0Impl ▸ hx)
  obtain ⟨hLamIdentity, evalIdentity_510⟩ := EventuallyLtOfLtLiminfAestronglyTheory_2.atTopGt hF hD C δ φ hφ x ε L hε
    (fun k => X (σ k)) (fun k => hOneStrictBound_4 (σ k)) (fun k => hClosedBallMembership (σ k)) (fun k => liminfInProof (σ k)) Y hToPairIdentity_3 hconv
  have hMLeY : M ≤ C.mvPolynomialInProof_4 δ φ ε Y := by
    refine le_of_forall_pos_lt_add fun θ hθ => ?_
    obtain ⟨K, hK⟩ := exists_nat_gt (2 / θ)
    obtain ⟨k, hk, hKBound⟩ := ((evalIdentity_510 (θ / 2) (half_pos hθ)).and_eventually (eventually_ge_atTop K)).exists
    have h1 := hGDivisibility (σ k)
    have hPowEqPowSucc : (K : ℝ) ≤ σ k := by exact_mod_cast hKBound.trans (hσ.id_le k)
    have h2 : 1 / ((σ k : ℝ) + 1) < θ / 2 := by
      rw [div_lt_iff₀ (by positivity)]
      have : 2 / θ < (σ k : ℝ) + 1 := by linarith
      rw [div_lt_iff₀ hθ] at this
      linarith
    linarith
  exact ⟨Y, hLamIdentity, fun Z hZImpl => (le_csSup hbdd ⟨Z, hZImpl, rfl⟩).trans hMLeY⟩

end ConeSpaceToConeEqnData

theorem hlowerEqExistsHXCDistinct : ArithmeticHyperbolicCondition_13 := by
  intro hH hG _ hE hP hF hD hT valuationAeval N n C δ φ x D hφ hx hbal hlowerEq η hη
  obtain ⟨A, hA⟩ :=
    CircleAverageFunAddCircleAverageTheory_2.existsHXCDistinct hG hP hF hD hT C δ φ hφ x hlowerEq
  have fIdentity : ∀ ε : ℝ, 0 < ε → ∃ X, C.MvPolynomialCondition_5 δ φ ε x X := fun ε hε =>
    existsMvPolynomialXGt C δ φ hH hG hP hF hE hD valuationAeval hφ hx hbal hA hε
  choose! hInterOfIsOpenLeft hXe using fIdentity
  set e : ℕ → ℝ := fun k => η / 2 / 2 ^ k with measurableEquivPiFinSuccAbove
  have he : ∀ k, 0 < e k := fun k => by positivity
  have hesucc : ∀ k, e (k + 1) = e k / 2 := fun k => by simp only [measurableEquivPiFinSuccAbove, pow_succ]; ring
  set a : ℕ → ℝ := fun k => C.mvPolynomialInProof_4 δ φ (e k) (hInterOfIsOpenLeft (e k)) with mvPowerSeriesSlice
  have ha0 : ∀ k, 0 ≤ a k := fun k => by
    have := (hXe (e k) (he k)).2 _ (xGt_3 C hx)
    rwa [mvPolynomialEqZero_53 C δ φ hF hφ _ hx.1] at this
  have hPowBound_85 : ∀ k, a k ≤ D + A := fun k => by
    have := subBound_2 C δ φ (ε := e k) hG hP hbal hA (hXe (e k) (he k)).1
    nlinarith [valueNonneg_145 (hInterOfIsOpenLeft (e k)), he k]
  have hstepImpl : ∀ k, a k + e k / 2 * ballDetIdentity (hInterOfIsOpenLeft (e k)) ≤ a (k + 1) := fun k => by
    have := (hXe (e (k + 1)) (he (k + 1))).2 _ (hXe (e k) (he k)).1
    simp only [mvPowerSeriesSlice, ConeSpaceToConeEqnData.mvPolynomialInProof_4, hesucc] at this ⊢
    linarith
  have hk : ∃ k, a (k + 1) - a k ≤ η / 4 := by
    by_contra hcon
    push Not at hcon
    have hValueNonneg_35 : ∀ m : ℕ, a 0 + m * (η / 4) ≤ a m := by
      intro m
      induction m with
      | zero => simp
      | succ m ih => push_cast; linarith [hcon m]
    obtain ⟨m, hm⟩ := exists_nat_gt ((D + A) / (η / 4))
    rw [div_lt_iff₀ (by positivity)] at hm
    linarith [hValueNonneg_35 m, hPowBound_85 m, ha0 0]
  obtain ⟨k, hk⟩ := hk
  have mvPolynomialOptionEquivPolynomial : e k ≤ η / 2 := by
    simp only [measurableEquivPiFinSuccAbove]
    rw [div_le_iff₀ (by positivity)]
    have : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    nlinarith
  refine ⟨e k, he k, hInterOfIsOpenLeft (e k), hXe (e k) (he k), ?_, ?_⟩
  · have := hstepImpl k
    nlinarith
  · have h1 := derivLeD C hG hP hbal (hXe (e k) (he k)).1
    have h2 := ha0 k
    have h3 := mul_nonneg (he k).le (valueNonneg_145 (hInterOfIsOpenLeft (e k)))
    simp only [mvPowerSeriesSlice, ConeSpaceToConeEqnData.mvPolynomialInProof_4] at h2
    linarith

end Arithmetic.Hyperbolic.Log
