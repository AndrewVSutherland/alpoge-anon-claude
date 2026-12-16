import P.ArithmeticHyperbolicity.PlurisubharmonicWeights.ConeConditionPtsConditionCondition
import P.ArithmeticHyperbolicity.HyperbolicCones.FderivEqSum
import P.ArithmeticHyperbolicity.HyperbolicCones.HasDerivAtGtMvPolynomial
import P.ArithmeticHyperbolicity.HyperbolicCones.ArithmeticHyperbolic

noncomputable section

open Metric Complex Set Filter Topology MeasureTheory Arithmetic.Hyperbolic.StepProofs.EtaleCoordinatesCondition_5

namespace Arithmetic.Hyperbolic

variable {N n : ℕ}

private def imLmEqReLm (L : ℂ → Fin (n + 1) → Space N) (V : ℂ → Space N) (z : ℂ) : Space (n + 1) :=
  fun a => L z a ⬝ᵥ V z

private theorem analyticAtInProof_32 {L : ℂ → Fin (n + 1) → Space N} {V : ℂ → Space N} {z : ℂ}
    (hL : AnalyticAt ℂ L z) (hV : AnalyticAt ℂ V z) : AnalyticAt ℂ (imLmEqReLm L V) z := by
  rw [analyticAt_pi_iff]
  intro a
  have lamInProof_78 : AnalyticAt ℂ (fun w => L w a) z := analyticAt_pi_iff.1 hL a
  simp only [imLmEqReLm, dotProduct]
  have h := Finset.analyticAt_sum (f := fun i w => L w a i * V w i) Finset.univ
    (fun i _ => (analyticAt_pi_iff.1 lamInProof_78 i).mul (analyticAt_pi_iff.1 hV i))
  convert h using 1
  ext w
  simp

private theorem hasDerivAtGtDeriv_2 {L : ℂ → Fin (n + 1) → Space N} {V : ℂ → Space N} {z : ℂ}
    (hL : DifferentiableAt ℂ L z) (hV : DifferentiableAt ℂ V z) :
    HasDerivAt (imLmEqReLm L V) (fun a => deriv L z a ⬝ᵥ V z + L z a ⬝ᵥ deriv V z) z := by
  rw [hasDerivAt_pi]
  intro a
  have lamInProof_78 : HasDerivAt (fun w => L w a) (deriv L z a) z := hasDerivAt_pi.1 hL.hasDerivAt a
  have hV' := hV.hasDerivAt
  simp only [imLmEqReLm, dotProduct]
  rw [← Finset.sum_add_distrib]
  apply HasDerivAt.fun_sum
  intro i _
  have h1 : HasDerivAt (fun w => L w a i) (deriv L z a i) z := hasDerivAt_pi.1 lamInProof_78 i
  have h2 : HasDerivAt (fun w => V w i) (deriv V z i) z := hasDerivAt_pi.1 hV' i
  convert h1.mul h2 using 1

private theorem derivBound {L : ℂ → Fin (n + 1) → Space N} {V : ℂ → Space N} {z : ℂ}
    (hL : DifferentiableAt ℂ L z) (hV : DifferentiableAt ℂ V z) :
    ‖deriv (imLmEqReLm L V) z‖ ≤ N * (‖deriv L z‖ * ‖V z‖ + ‖L z‖ * ‖deriv V z‖) := by
  rw [(hasDerivAtGtDeriv_2 hL hV).deriv]
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun a => ?_
  calc ‖deriv L z a ⬝ᵥ V z + L z a ⬝ᵥ deriv V z‖
      ≤ ‖deriv L z a ⬝ᵥ V z‖ + ‖L z a ⬝ᵥ deriv V z‖ := norm_add_le _ _
    _ ≤ N * ‖deriv L z a‖ * ‖V z‖ + N * ‖L z a‖ * ‖deriv V z‖ :=
        add_le_add (StepProofs.EtaleCoordinatesCondition_5.IsBoundedIffSubsetClosedBallIsOpenTheory.starLeNorm _ _)
          (StepProofs.EtaleCoordinatesCondition_5.IsBoundedIffSubsetClosedBallIsOpenTheory.starLeNorm _ _)
    _ ≤ N * ‖deriv L z‖ * ‖V z‖ + N * ‖L z‖ * ‖deriv V z‖ := by
        gcongr
        · exact norm_le_pi_norm (deriv L z) a
        · exact norm_le_pi_norm (L z) a
    _ = N * (‖deriv L z‖ * ‖V z‖ + ‖L z‖ * ‖deriv V z‖) := by ring

private theorem analyticAtGt_27 {E : Space N × (Fin (n + 1) → Space N) × Space (n + 1) → Space N}
    {X V : ℂ → Space N} {L : ℂ → Fin (n + 1) → Space N} {s z : ℂ}
    (hX : AnalyticAt ℂ X z) (hL : AnalyticAt ℂ L z) (hV : AnalyticAt ℂ V z)
    (hE : AnalyticAt ℂ E (X z, L z, s • imLmEqReLm L V z)) :
    AnalyticAt ℂ (fun p : ℂ × ℂ => E (X p.2, L p.2, p.1 • imLmEqReLm L V p.2)) (s, z) := by
  have hc2Impl : AnalyticAt ℂ (fun p : ℂ × ℂ => imLmEqReLm L V p.2) (s, z) :=
    AnalyticAt.comp (g := imLmEqReLm L V) (f := fun p : ℂ × ℂ => p.2) (analyticAtInProof_32 hL hV) analyticAt_snd
  have hX2 : AnalyticAt ℂ (fun p : ℂ × ℂ => X p.2) (s, z) := hX.comp analyticAt_snd
  have hL2 : AnalyticAt ℂ (fun p : ℂ × ℂ => L p.2) (s, z) := hL.comp analyticAt_snd
  have hg : AnalyticAt ℂ (fun p : ℂ × ℂ => (X p.2, L p.2, p.1 • imLmEqReLm L V p.2)) (s, z) :=
    hX2.prod (hL2.prod (analyticAt_fst.smul hc2Impl))
  exact AnalyticAt.comp (g := E) (f := fun p : ℂ × ℂ => (X p.2, L p.2, p.1 • imLmEqReLm L V p.2)) hE hg

private theorem derivLeFderiv_2 {E : Space N × (Fin (n + 1) → Space N) × Space (n + 1) → Space N}
    {X V : ℂ → Space N} {L : ℂ → Fin (n + 1) → Space N} {s z : ℂ}
    (hX : DifferentiableAt ℂ X z) (hL : DifferentiableAt ℂ L z) (hV : DifferentiableAt ℂ V z)
    (hE : DifferentiableAt ℂ E (X z, L z, s • imLmEqReLm L V z)) :
    ‖deriv (fun w => E (X w, L w, s • imLmEqReLm L V w)) z‖ ≤
      ‖fderiv ℂ E (X z, L z, s • imLmEqReLm L V z)‖ * (‖deriv X z‖ + ‖deriv L z‖ + ‖s‖ * ‖deriv (imLmEqReLm L V) z‖) := by
  have hc := hasDerivAtGtDeriv_2 hL hV
  have hg : HasDerivAt (fun w => (X w, L w, s • imLmEqReLm L V w))
      (deriv X z, deriv L z, s • deriv (imLmEqReLm L V) z) z :=
    hX.hasDerivAt.prodMk (hL.hasDerivAt.prodMk (hc.differentiableAt.hasDerivAt.const_smul s))
  have h := hE.hasFDerivAt.comp_hasDerivAt z hg
  rw [show deriv (fun w => E (X w, L w, s • imLmEqReLm L V w)) z = _ from h.deriv]
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  gcongr
  simp only [Prod.norm_def, norm_smul]
  refine max_le ?_ (max_le ?_ ?_)
  · have := norm_nonneg (deriv L z); have := norm_nonneg (deriv (imLmEqReLm L V) z); nlinarith [norm_nonneg s]
  · have := norm_nonneg (deriv X z); have := norm_nonneg (deriv (imLmEqReLm L V) z); nlinarith [norm_nonneg s]
  · have := norm_nonneg (deriv X z); have := norm_nonneg (deriv L z); linarith


private theorem hasDerivAtGtStar {k : ℕ} {f g : ℂ → Space k} {f' g' : Space k} {z : ℂ}
    (hf : HasDerivAt f f' z) (hg : HasDerivAt g g' z) :
    HasDerivAt (fun w => f w ⬝ᵥ g w) (f' ⬝ᵥ g z + f z ⬝ᵥ g') z := by
  have hf' := hasDerivAt_pi.1 hf
  have hg' := hasDerivAt_pi.1 hg
  have := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => (hf' i).mul (hg' i))
  simpa [dotProduct, Finset.sum_add_distrib] using this

private theorem derivEqV (C : Cone N n) {y : Space N} {B L : Fin (n + 1) → Space N} {ρ : ℝ}
    {E : Space N × (Fin (n + 1) → Space N) × Space (n + 1) → Space N} {V : Space N}
    (hspanImpl : ∀ V, C.EqnCondition y V → V ∈ Submodule.span ℂ (Set.range B))
    (hSpanGtWithLp : ∀ a b, L a ⬝ᵥ B b = if a = b then 1 else 0) (hρ : 0 < ρ) (hE0 : E (y, L, 0) = y)
    (hE : ∀ v ∈ closedBall (0 : Space (n + 1)) ρ, AnalyticAt ℂ E (y, L, v) ∧ E (y, L, v) ∈ C.pts ∧
      ∀ a, L a ⬝ᵥ (E (y, L, v) - y) = v a) (hV : C.EqnCondition y V) :
    deriv (fun s : ℂ => E (y, L, s • fun a => L a ⬝ᵥ V)) 0 = V := by
  have hd : DifferentiableAt ℂ E (y, L, 0) := (hE 0 (mem_closedBall_self hρ.le)).1.differentiableAt
  have hLogBound_36 : HasDerivAt (fun s : ℂ => ((y, L, s • fun a => L a ⬝ᵥ V) :
      Space N × (Fin (n + 1) → Space N) × Space (n + 1)))
      ((0 : Space N), (0 : Fin (n + 1) → Space N), fun a => L a ⬝ᵥ V) 0 := by
    refine (hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk ?_)
    simpa using (hasDerivAt_id (0 : ℂ)).smul_const (fun a => L a ⬝ᵥ V)
  have hd' : HasFDerivAt E (fderiv ℂ E (y, L, 0)) (y, L, (0 : ℂ) • fun a => L a ⬝ᵥ V) := by
    simpa using hd.hasFDerivAt
  have h := hd'.comp_hasDerivAt (0 : ℂ) hLogBound_36
  refine h.deriv.trans ?_
  rw [StepProofs.EtaleCoordinatesCondition_5.IsBoundedIffSubsetClosedBallIsOpenTheory.fderivEqSum_2 C hspanImpl hSpanGtWithLp hρ hE0 hE]
  exact (StepProofs.EtaleCoordinatesCondition_5.IsBoundedIffSubsetClosedBallIsOpenTheory.vEqSum hSpanGtWithLp (hspanImpl V hV)).symm

private theorem derivIdentity_3 (C : Cone N n) {X V : ℂ → Space N} {L : ℂ → Fin (n + 1) → Space N}
    {B : Fin (n + 1) → Space N} {ρ : ℝ} {E : Space N × (Fin (n + 1) → Space N) × Space (n + 1) → Space N}
    (hX : AnalyticAt ℂ X 0) (hL : AnalyticAt ℂ L 0) (hV : AnalyticAt ℂ V 0) (hV0 : V 0 = 0)
    (htan : ∀ᶠ z in 𝓝 0, C.EqnCondition (X z) (V z)) (derivInProof_3 : ∀ᶠ z in 𝓝 0, E (X z, L z, 0) = X z)
    (hspanImpl : ∀ V, C.EqnCondition (X 0) V → V ∈ Submodule.span ℂ (Set.range B))
    (hSpanGtWithLp : ∀ a b, L 0 a ⬝ᵥ B b = if a = b then 1 else 0) (hρ : 0 < ρ) (hE0 : E (X 0, L 0, 0) = X 0)
    (hE : ∀ v ∈ closedBall (0 : Space (n + 1)) ρ, AnalyticAt ℂ E (X 0, L 0, v) ∧ E (X 0, L 0, v) ∈ C.pts ∧
      ∀ a, L 0 a ⬝ᵥ (E (X 0, L 0, v) - X 0) = v a) (t : ℂ) :
    deriv (fun z => E (X z, L z, t • imLmEqReLm L V z)) 0 = deriv X 0 + t • deriv V 0 := by
  have hd : DifferentiableAt ℂ E (X 0, L 0, 0) := (hE 0 (mem_closedBall_self hρ.le)).1.differentiableAt
  have hX' := hX.differentiableAt.hasDerivAt
  have hL' := hL.differentiableAt.hasDerivAt
  have hV' := hV.differentiableAt.hasDerivAt
  have hc : HasDerivAt (imLmEqReLm L V) (fun a => L 0 a ⬝ᵥ deriv V 0) 0 := by
    refine hasDerivAt_pi.2 fun a => ?_
    have h := hasDerivAtGtStar (hasDerivAt_pi.1 hL' a) hV'
    simpa [imLmEqReLm, hV0] using h
  have hc0 : imLmEqReLm L V 0 = 0 := by funext a; simp [imLmEqReLm, hV0]
  have h1 : fderiv ℂ E (X 0, L 0, 0) (deriv X 0, deriv L 0, 0) = deriv X 0 := by
    have hg : HasDerivAt (fun z => ((X z, L z, (0 : Space (n + 1))) :
        Space N × (Fin (n + 1) → Space N) × Space (n + 1))) (deriv X 0, deriv L 0, 0) 0 :=
      hX'.prodMk (hL'.prodMk (hasDerivAt_const _ _))
    have h := hd.hasFDerivAt.comp_hasDerivAt (0 : ℂ) hg
    have h2 : HasDerivAt X (fderiv ℂ E (X 0, L 0, 0) (deriv X 0, deriv L 0, 0)) 0 :=
      h.congr_of_eventuallyEq (by filter_upwards [derivInProof_3] with z hz; exact hz.symm)
    exact h2.unique hX'
  have hEqnConditionEqBy : C.EqnCondition (X 0) (deriv V 0) := by
    intro j
    have hgr : HasDerivAt (fun z => evalLeUniv (C.eqn j) (X z))
        (fun i => ∑ k, MvPolynomial.eval (X 0) (MvPolynomial.pderiv k (MvPolynomial.pderiv i (C.eqn j))) *
          deriv X 0 k) 0 :=
      hasDerivAt_pi.2 fun i => StepProofs.EtaleCoordinatesCondition_5.HasDerivAtPiHasDerivAtConstTheory.hasDerivAtGtMvPolynomial_2 _ hX'
    have h := hasDerivAtGtStar hgr hV'
    rw [hV0, dotProduct_zero, zero_add] at h
    have h0 : HasDerivAt (fun z => evalLeUniv (C.eqn j) (X z) ⬝ᵥ V z) 0 0 :=
      (hasDerivAt_const (0 : ℂ) (0 : ℂ)).congr_of_eventuallyEq
        (by filter_upwards [htan] with z hz; exact hz j)
    exact h.unique h0
  have h3 : fderiv ℂ E (X 0, L 0, 0) (0, 0, fun a => L 0 a ⬝ᵥ deriv V 0) = deriv V 0 := by
    rw [StepProofs.EtaleCoordinatesCondition_5.IsBoundedIffSubsetClosedBallIsOpenTheory.fderivEqSum_2 C hspanImpl hSpanGtWithLp hρ hE0 hE]
    exact (StepProofs.EtaleCoordinatesCondition_5.IsBoundedIffSubsetClosedBallIsOpenTheory.vEqSum hSpanGtWithLp (hspanImpl _ hEqnConditionEqBy)).symm
  have hg : HasDerivAt (fun z => ((X z, L z, t • imLmEqReLm L V z) :
      Space N × (Fin (n + 1) → Space N) × Space (n + 1)))
      (deriv X 0, deriv L 0, t • fun a => L 0 a ⬝ᵥ deriv V 0) 0 :=
    hX'.prodMk (hL'.prodMk (hc.const_smul t))
  have hEImpl : HasFDerivAt E (fderiv ℂ E (X 0, L 0, 0)) (X 0, L 0, t • imLmEqReLm L V 0) := by
    rw [hc0, smul_zero]; exact hd.hasFDerivAt
  have h := hEImpl.comp_hasDerivAt (0 : ℂ) hg
  refine h.deriv.trans ?_
  have hsplit : ((deriv X 0, deriv L 0, t • fun a => L 0 a ⬝ᵥ deriv V 0) :
      Space N × (Fin (n + 1) → Space N) × Space (n + 1)) =
      (deriv X 0, deriv L 0, 0) + t • ((0 : Space N), (0 : Fin (n + 1) → Space N),
        fun a => L 0 a ⬝ᵥ deriv V 0) := by
    simp
  rw [hsplit, map_add, map_smul, h1, h3]


private theorem spaceIdentity_10 {C : Cone N n} {T : ℝ} {X : ℂ → Space N} {B : ℂ → Fin n → Space N}
    {L : ℂ → Fin (n + 1) → Space N} (h : C.EqnCondition_2 T X B L) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    C.OrthonormalCondition (X z) (Fin.cons (X z) (B z)) ∧ ‖X z‖ ≤ max T (N * T) ∧ 1 ≤ max T (N * T) * ‖X z‖ ∧
      ‖(Fin.cons (X z) (B z) : Fin (n + 1) → Space N)‖ ≤ max T (N * T) ∧ ‖L z‖ ≤ max T (N * T) ∧
      ∀ a b, L z a ⬝ᵥ (Fin.cons (X z) (B z) : Fin (n + 1) → Space N) b = if a = b then 1 else 0 := by
  obtain ⟨hfr, hX, hB, hL⟩ := h
  obtain ⟨hfz, hDistStrictBound⟩ := hfr z hz
  have hValueEqZero_22 := hX.2.1 z hz
  have hunitInProof_5 := hB.2.1 z hz
  have hLz := hL.2.1 z hz
  have hT : 0 ≤ T := (norm_nonneg _).trans hValueEqZero_22
  have h1 : L z 0 ⬝ᵥ X z = 1 := by simpa using hDistStrictBound 0 0
  have h2 : (1 : ℝ) ≤ N * ‖L z 0‖ * ‖X z‖ := by
    have := IsBoundedIffSubsetClosedBallIsOpenTheory.starLeNorm (L z 0) (X z)
    rwa [h1, norm_one] at this
  have h3 : ‖L z 0‖ ≤ T := (norm_le_pi_norm (L z) 0).trans hLz
  refine ⟨hfz, hValueEqZero_22.trans (le_max_left _ _), ?_, ?_, hLz.trans (le_max_left _ _), hDistStrictBound⟩
  · calc (1 : ℝ) ≤ N * ‖L z 0‖ * ‖X z‖ := h2
      _ ≤ N * T * ‖X z‖ := by gcongr
      _ ≤ max T (N * T) * ‖X z‖ := by gcongr; exact le_max_right _ _
  · refine (pi_norm_le_iff_of_nonneg (hT.trans (le_max_left _ _))).2 fun i => ?_
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using hValueEqZero_22.trans (le_max_left _ _)
    · simpa using ((norm_le_pi_norm (B z) j).trans hunitInProof_5).trans (le_max_left _ _)

private theorem integrableOnGtDeriv {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {T : ℝ} {f : ℂ → E} (hf : AnalyticOnNhdClosedBallCondition T f) : IntegrableOn (fun z => ‖deriv f z‖ ^ 2) (ball 0 1) := by
  have hc : ContinuousOn (fun z => ‖deriv f z‖ ^ 2) (closedBall 0 1) :=
    (hf.1.deriv.continuousOn.norm).pow 2
  exact (hc.integrableOn_compact (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall

private theorem ballLePow_2 {E₁ E₂ E₃ E₄ : Type} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [CompleteSpace E₂] [NormedAddCommGroup E₃] [NormedSpace ℂ E₃]
    [CompleteSpace E₃] [NormedAddCommGroup E₄] [NormedSpace ℂ E₄] {f : ℂ → E₄} {X : ℂ → E₁} {L : ℂ → E₂} {V : ℂ → E₃}
    {T c : ℝ} (hX : AnalyticOnNhdClosedBallCondition T X) (hL : AnalyticOnNhdClosedBallCondition T L) (hV : AnalyticOnNhdClosedBallCondition T V)
    (hf : ∀ z ∈ ball (0 : ℂ) 1, ‖deriv f z‖ ≤ c * (‖deriv X z‖ + ‖deriv L z‖ + ‖deriv V z‖)) :
    ∫ z in ball (0 : ℂ) 1, ‖deriv f z‖ ^ 2 ≤ c ^ 2 * (9 * T) := by
  have iX := integrableOnGtDeriv hX
  have iL := integrableOnGtDeriv hL
  have iVImpl := integrableOnGtDeriv hV
  have hIntegrableOnIdentity_4 : IntegrableOn (fun z => ‖deriv X z‖ ^ 2 + ‖deriv L z‖ ^ 2) (ball 0 1) := iX.add iL
  have hsum : IntegrableOn (fun z => c ^ 2 * (3 * (‖deriv X z‖ ^ 2 + ‖deriv L z‖ ^ 2 + ‖deriv V z‖ ^ 2)))
      (ball 0 1) := ((iX.add iL).add iVImpl).const_mul 3 |>.const_mul (c ^ 2)
  calc ∫ z in ball (0 : ℂ) 1, ‖deriv f z‖ ^ 2
      ≤ ∫ z in ball (0 : ℂ) 1, c ^ 2 * (3 * (‖deriv X z‖ ^ 2 + ‖deriv L z‖ ^ 2 + ‖deriv V z‖ ^ 2)) := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ => by positivity) hsum ?_
        refine (ae_restrict_iff' measurableSet_ball).2 (Eventually.of_forall fun z hz => ?_)
        have h := hf z hz
        have h0 : 0 ≤ ‖deriv f z‖ := norm_nonneg _
        have hx := norm_nonneg (deriv X z)
        have hl := norm_nonneg (deriv L z)
        have hvImpl := norm_nonneg (deriv V z)
        calc ‖deriv f z‖ ^ 2 ≤ (c * (‖deriv X z‖ + ‖deriv L z‖ + ‖deriv V z‖)) ^ 2 := pow_le_pow_left₀ h0 h 2
          _ ≤ _ := by
            rw [mul_pow]
            refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg c)
            nlinarith [sq_nonneg (‖deriv X z‖ - ‖deriv L z‖), sq_nonneg (‖deriv X z‖ - ‖deriv V z‖),
              sq_nonneg (‖deriv L z‖ - ‖deriv V z‖)]
    _ = c ^ 2 * (3 * ((∫ z in ball (0 : ℂ) 1, ‖deriv X z‖ ^ 2) + (∫ z in ball (0 : ℂ) 1, ‖deriv L z‖ ^ 2) +
          ∫ z in ball (0 : ℂ) 1, ‖deriv V z‖ ^ 2)) := by
        rw [integral_const_mul, integral_const_mul]
        congr 2
        rw [integral_add (μ := volume.restrict (ball (0 : ℂ) 1)) (f := fun z => ‖deriv X z‖ ^ 2 + ‖deriv L z‖ ^ 2)
          (g := fun z => ‖deriv V z‖ ^ 2) hIntegrableOnIdentity_4 iVImpl,
          integral_add (μ := volume.restrict (ball (0 : ℂ) 1)) (f := fun z => ‖deriv X z‖ ^ 2)
          (g := fun z => ‖deriv L z‖ ^ 2) iX iL]
    _ ≤ c ^ 2 * (9 * T) := by
        have := hX.2.2
        have := hL.2.2
        have := hV.2.2
        have hs : ((∫ z in ball (0 : ℂ) 1, ‖deriv X z‖ ^ 2) + (∫ z in ball (0 : ℂ) 1, ‖deriv L z‖ ^ 2) +
            ∫ z in ball (0 : ℂ) 1, ‖deriv V z‖ ^ 2) * 3 ≤ 9 * T := by linarith
        have := sq_nonneg c
        nlinarith

theorem spaceField_2 : EtaleCoordinatesCondition_5 := by
  intro hcone hchart N n C T
  obtain ⟨ρ, hρ, E, hE⟩ := hchart N n C (max T (N * T))
  obtain ⟨ε, hε, M₀, M₁, hOneBound_23, hM₁, hbdImpl⟩ := IsBoundedIffSubsetClosedBallIsOpenTheory.distLeAnalyticAt C (E := E)
    fun y B L hB h1 h2 h3 h4 hd v hvImpl => ((hE y B L hB h1 h2 h3 h4 hd).2 v hvImpl).1
  have cardInProof_125 : (0 : ℝ) < N * T ^ 2 + 1 := by positivity
  set r : ℝ := ρ / (2 * (N * T ^ 2 + 1)) with aevalCoeff_6
  have hr : 0 < r := by positivity
  set K : ℝ := M₁ * (1 + r * N * |T|) with derivInProof_4
  have hK : 0 ≤ K := by positivity
  refine ⟨r, hr, 4 * M₀ / r ^ 2 + 8 * M₀ / r ^ 3 + (4 * K / r ^ 2) ^ 2 * (9 * |T|) + (8 * K / r ^ 3) ^ 2 * (9 * |T|),
    fun X B L V hF hVbImpl hV0 htan => ?_⟩
  have hvalImpl := fun z (hz : z ∈ closedBall (0 : ℂ) 1) => spaceIdentity_10 hF hz
  have hT : 0 ≤ T := (norm_nonneg _).trans (hF.2.1.2.1 0 (mem_closedBall_self zero_le_one))
  have hEqInProof_37 : |T| = T := abs_of_nonneg hT
  have hOneStrictBound_4 := hF.2.1.1
  have lamInProof_78 := hF.2.2.2.1
  have hVa := hVbImpl.1
  have hcb : ∀ z ∈ closedBall (0 : ℂ) 1, ‖imLmEqReLm L V z‖ ≤ N * T * T := fun z hz =>
    (pi_norm_le_iff_of_nonneg (by positivity)).2 fun a =>
      (IsBoundedIffSubsetClosedBallIsOpenTheory.starLeNorm (L z a) (V z)).trans (by
        gcongr
        · exact (norm_le_pi_norm (L z) a).trans (hF.2.2.2.2.1 z hz)
        · exact hVbImpl.2.1 z hz)
  have finsuppSingle_53 : ∀ s ∈ closedBall (0 : ℂ) (2 * r), ∀ z ∈ closedBall (0 : ℂ) 1, ‖s • imLmEqReLm L V z‖ ≤ ρ := by
    intro s hs z hz
    rw [norm_smul]
    have hs' : ‖s‖ ≤ 2 * r := by simpa using hs
    have hAddNeZero : 2 * r * (N * T * T) ≤ ρ := by
      rw [aevalCoeff_6, mul_div_assoc', div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith [hρ.le, sq_nonneg T]
    calc ‖s‖ * ‖imLmEqReLm L V z‖ ≤ 2 * r * (N * T * T) :=
          mul_le_mul hs' (hcb z hz) (norm_nonneg _) (by positivity)
      _ ≤ ρ := hAddNeZero
  have hptImpl : ∀ s ∈ closedBall (0 : ℂ) (2 * r), ∀ z ∈ closedBall (0 : ℂ) 1,
      AnalyticAt ℂ E (X z, L z, s • imLmEqReLm L V z) ∧ ‖E (X z, L z, s • imLmEqReLm L V z)‖ ≤ M₀ ∧
        ‖fderiv ℂ E (X z, L z, s • imLmEqReLm L V z)‖ ≤ M₁ := by
    intro s hs z hz
    obtain ⟨h1, h2, h3, h4, h5, h6Impl⟩ := hvalImpl z hz
    exact hbdImpl _ _ _ _ h1 h2 h3 h4 h5 h6Impl (finsuppSingle_53 s hs z hz) _ (by rw [dist_self]; exact hε.le)
  obtain ⟨W, R, hWa, hsizeInProof_2, hR⟩ := IsOpenAnalyticAtMemThickeningIffTheory.analyticOnNhdLeDeriv (F := fun s z => E (X z, L z, s • imLmEqReLm L V z)) hr
    (fun s hs z hz => analyticAtGt_27 (hOneStrictBound_4 z hz) (lamInProof_78 z hz) (hVa z hz) (hptImpl s hs z hz).1)
    (fun s hs z hz => (hptImpl s (closedBall_subset_closedBall (by linarith) hs) z hz).2.1)
  have hClosedBallIdentity_2 := fun z (hz : z ∈ closedBall (0 : ℂ) 1) =>
    hE _ _ _ (hvalImpl z hz).1 (hvalImpl z hz).2.1 (hvalImpl z hz).2.2.1 (hvalImpl z hz).2.2.2.1 (hvalImpl z hz).2.2.2.2.1
      (hvalImpl z hz).2.2.2.2.2
  have hClosedBallEqnCondition : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ U, C.EqnCondition (X z) U →
      U ∈ Submodule.span ℂ (Set.range (Fin.cons (X z) (B z) : Fin (n + 1) → Space N)) := fun z hz =>
    ((hcone N n C).2.2 (X z) (hvalImpl z hz).1.1).2.2.1 _ (hvalImpl z hz).1
  have hF0 : ∀ z ∈ closedBall (0 : ℂ) 1, E (X z, L z, (0 : ℂ) • imLmEqReLm L V z) = X z := fun z hz => by
    rw [zero_smul]; exact (hClosedBallIdentity_2 z hz).1
  have hF1Impl : ∀ z ∈ closedBall (0 : ℂ) 1, deriv (fun s : ℂ => E (X z, L z, s • imLmEqReLm L V z)) 0 = V z :=
    fun z hz => derivEqV C (hClosedBallEqnCondition z hz) (hvalImpl z hz).2.2.2.2.2 hρ (hClosedBallIdentity_2 z hz).1 (hClosedBallIdentity_2 z hz).2
      (htan z hz)
  have hderImpl : ∀ z ∈ ball (0 : ℂ) 1, ∀ s ∈ closedBall (0 : ℂ) r,
      ‖deriv (fun w => E (X w, L w, s • imLmEqReLm L V w)) z‖ ≤
        K * (‖deriv X z‖ + ‖deriv L z‖ + ‖deriv V z‖) := by
    intro z hz s hs
    have hz' := ball_subset_closedBall hz
    have hs2Impl : s ∈ closedBall (0 : ℂ) (2 * r) := closedBall_subset_closedBall (by linarith) hs
    have hs' : ‖s‖ ≤ r := by simpa using hs
    have h1 := derivLeFderiv_2 (E := E) (s := s) (hOneStrictBound_4 z hz').differentiableAt (lamInProof_78 z hz').differentiableAt
      (hVa z hz').differentiableAt (hptImpl s hs2Impl z hz').1.differentiableAt
    have h2 := derivBound (lamInProof_78 z hz').differentiableAt (hVa z hz').differentiableAt
    have hLz : ‖L z‖ ≤ T := hF.2.2.2.2.1 z hz'
    have hAevalEqInl : ‖V z‖ ≤ T := hVbImpl.2.1 z hz'
    have hx := norm_nonneg (deriv X z)
    have hl := norm_nonneg (deriv L z)
    have hvImpl := norm_nonneg (deriv V z)
    have h3 : ‖deriv (imLmEqReLm L V) z‖ ≤ N * T * (‖deriv L z‖ + ‖deriv V z‖) := by
      refine h2.trans ?_
      have : ‖deriv L z‖ * ‖V z‖ + ‖L z‖ * ‖deriv V z‖ ≤ T * (‖deriv L z‖ + ‖deriv V z‖) := by nlinarith
      calc (N : ℝ) * (‖deriv L z‖ * ‖V z‖ + ‖L z‖ * ‖deriv V z‖) ≤ N * (T * (‖deriv L z‖ + ‖deriv V z‖)) := by
            gcongr
        _ = _ := by ring
    have h4 : ‖s‖ * ‖deriv (imLmEqReLm L V) z‖ ≤ r * N * T * (‖deriv L z‖ + ‖deriv V z‖) := by
      calc ‖s‖ * ‖deriv (imLmEqReLm L V) z‖ ≤ r * (N * T * (‖deriv L z‖ + ‖deriv V z‖)) :=
            mul_le_mul hs' h3 (norm_nonneg _) hr.le
        _ = _ := by ring
    have hMulIdentity_163 : 0 ≤ r * N * T := by positivity
    calc ‖deriv (fun w => E (X w, L w, s • imLmEqReLm L V w)) z‖
        ≤ ‖fderiv ℂ E (X z, L z, s • imLmEqReLm L V z)‖ *
          (‖deriv X z‖ + ‖deriv L z‖ + ‖s‖ * ‖deriv (imLmEqReLm L V) z‖) := h1
      _ ≤ M₁ * (‖deriv X z‖ + ‖deriv L z‖ + r * N * T * (‖deriv L z‖ + ‖deriv V z‖)) := by
          gcongr
          exact (hptImpl s hs2Impl z hz').2.2
      _ ≤ K * (‖deriv X z‖ + ‖deriv L z‖ + ‖deriv V z‖) := by
          rw [derivInProof_4, hEqInProof_37]
          calc M₁ * (‖deriv X z‖ + ‖deriv L z‖ + r * N * T * (‖deriv L z‖ + ‖deriv V z‖))
              ≤ M₁ * ((1 + r * N * T) * (‖deriv X z‖ + ‖deriv L z‖ + ‖deriv V z‖)) :=
                mul_le_mul_of_nonneg_left (by nlinarith) hM₁
            _ = M₁ * (1 + r * N * T) * (‖deriv X z‖ + ‖deriv L z‖ + ‖deriv V z‖) := by ring
  have hbT : ∀ c : ℝ, 0 ≤ c → 0 ≤ c ^ 2 * (9 * |T|) := fun c _ => by positivity
  have hAckIdentity : 0 ≤ 4 * M₀ / r ^ 2 := by positivity
  have hPowIdentity_164 : 0 ≤ 8 * M₀ / r ^ 3 := by positivity
  have realInProof_35 := hbT (4 * K / r ^ 2) (by positivity)
  have hPowIdentity_15 := hbT (8 * K / r ^ 3) (by positivity)
  have hW' : 4 * M₀ / r ^ 2 ≤ 4 * M₀ / r ^ 2 + 8 * M₀ / r ^ 3 + (4 * K / r ^ 2) ^ 2 * (9 * |T|) +
      (8 * K / r ^ 3) ^ 2 * (9 * |T|) := by linarith
  have hR' : 8 * M₀ / r ^ 3 ≤ 4 * M₀ / r ^ 2 + 8 * M₀ / r ^ 3 + (4 * K / r ^ 2) ^ 2 * (9 * |T|) +
      (8 * K / r ^ 3) ^ 2 * (9 * |T|) := by linarith
  refine ⟨fun s z => E (X z, L z, s • imLmEqReLm L V z), fun t ht z hz => ⟨analyticAtGt_27 (hOneStrictBound_4 z hz) (lamInProof_78 z hz) (hVa z hz)
      (hptImpl t (closedBall_subset_closedBall (by linarith) (ball_subset_closedBall ht)) z hz).1, ?_⟩,
    W, R, ⟨hWa, fun z hz => (hsizeInProof_2 z hz).trans hW', ?_⟩, fun t ht => ?_⟩
  · obtain ⟨h1, h2, h3, h4, h5, h6Impl⟩ := hvalImpl z hz
    exact ((hE _ _ _ h1 h2 h3 h4 h5 h6Impl).2 _ (by
      simpa using finsuppSingle_53 t (closedBall_subset_closedBall (by linarith) (ball_subset_closedBall ht)) z hz)).2.1
  · have := ballLePow_2 (f := W) (c := 4 * K / r ^ 2) hF.2.1 hF.2.2.2 hVbImpl fun z hz => by
      have := (hR 0 (mem_ball_self hr)).2.2 z hz _ (hderImpl z hz)
      calc ‖deriv W z‖ ≤ 4 * (K * (‖deriv X z‖ + ‖deriv L z‖ + ‖deriv V z‖)) / r ^ 2 := this.1
        _ = _ := by ring
    rw [← hEqInProof_37] at this
    linarith
  obtain ⟨hRLeA, toExtInProof_20, hInsertNotMem⟩ := hR t ht
  refine ⟨⟨hRLeA, fun z hz => (toExtInProof_20 z hz).1.trans hR', ?_⟩, fun z hz => ?_, ?_, ?_⟩
  · have := ballLePow_2 (f := R t) (c := 8 * K / r ^ 3) hF.2.1 hF.2.2.2 hVbImpl fun z hz => by
      have := hInsertNotMem z hz _ (hderImpl z hz)
      calc ‖deriv (R t) z‖ ≤ 8 * (K * (‖deriv X z‖ + ‖deriv L z‖ + ‖deriv V z‖)) / r ^ 3 := this.2
        _ = _ := by ring
    rw [← hEqInProof_37] at this
    linarith
  · have := (toExtInProof_20 z hz).2
    rw [hF0 z hz, hF1Impl z hz] at this
    exact this
  · have h0 : imLmEqReLm L V 0 = 0 := by
      funext a
      simp [imLmEqReLm, hV0]
    simp only [h0, smul_zero]
    exact (hClosedBallIdentity_2 0 (mem_closedBall_self zero_le_one)).1
  · have h0 := mem_closedBall_self (zero_le_one : (0 : ℝ) ≤ 1) (x := (0 : ℂ))
    have hnhds : closedBall (0 : ℂ) 1 ∈ 𝓝 0 := closedBall_mem_nhds 0 one_pos
    exact derivIdentity_3 C (hOneStrictBound_4 0 h0) (lamInProof_78 0 h0) (hVa 0 h0) hV0
      (Filter.mem_of_superset hnhds fun z hz => htan z hz)
      (Filter.mem_of_superset hnhds fun z hz => (hClosedBallIdentity_2 z hz).1) (hClosedBallEqnCondition 0 h0) (hvalImpl 0 h0).2.2.2.2.2 hρ
      (hClosedBallIdentity_2 0 h0).1 (hClosedBallIdentity_2 0 h0).2 t

end Arithmetic.Hyperbolic
