import P.MilnorWoodMethod.GoodReductionHeights.Target

noncomputable section

open Metric Set Topology
open scoped NNReal

namespace Arithmetic.HeightTransfer

open MilnorWood MilnorWood.Cone MilnorWood.CoversAndRothBounds
open Hyperbolic (Space)

theorem isEvenlyCoveredToIsEvenlyCovered {X : Type} [TopologicalSpace X] {n : ℕ} (U : SpaceMvPolynomialIsCoveringMapOnData X n) : U.ChartMvPolynomialChartAtSourceData id 1 := by
  refine ⟨fun x _ => ?_, fun x _ => by simp⟩
  have : Subsingleton (id ⁻¹' {x} : Set X) := ⟨fun a b => Subtype.ext (a.2.trans b.2.symm)⟩
  refine ⟨inferInstance, univ, mem_univ x, isOpen_univ, isOpen_univ, ?_, ?_⟩
  · exact
    { toFun := fun e => (⟨e.1, mem_univ _⟩, ⟨x, rfl⟩)
      invFun := fun z => ⟨z.1.1, mem_univ _⟩
      left_inv := fun _ => rfl
      right_inv := fun z => Prod.ext rfl (Subsingleton.elim _ _)
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  · intro _
    rfl

variable {X : Type} [TopologicalSpace X] {n N : ℕ} {U : SpaceMvPolynomialIsCoveringMapOnData X n}

theorem ptsLeEval (bound : TopologicalSpaceContinuousOn_2) {T : ValuationAlgebraMapNatTraceDualData X n} {κ Λ : X → ℝ} {a : Fin n → ℕ} (hU : U.IsConnectedCondition)
    (hT : T.MonoMonotoneFiniteSetoidData U) (hΛ : ContinuousOn Λ U.Ω) (principal : T.CharZeroSchemeCondition Λ)
    (hκ : T.IsomorphicImpl_2 κ fun ζ => T.J (T.ι ζ) / divNatInProof a ζ) {f : X → ℂ} (hf : f ∈ U.countableLeIntermediateField Λ) :
    ∃ C ≥ (0 : ℝ), ∀ ζ ∈ T.mvPolynomialEqAdjoin, ζ ∈ ball T.c T.r → ‖f (T.ι ζ)‖ ^ 2 ≤ C * Real.exp ((κ + Λ) (T.ι ζ)) := by
  obtain ⟨C, C₀, hC⟩ := bound n X U T Λ hU hT hΛ principal
  obtain ⟨E, hE⟩ := hκ
  have hr := hT.2.1
  obtain ⟨M, hM⟩ : ∃ M : ℝ≥0, U.eNNRealLeMetric (fun x => ‖f x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-Λ x))) ≤ M :=
    ⟨_, (ENNReal.coe_toNNReal hf.2.2.ne).ge⟩
  refine ⟨C * M * Real.exp E * ((‖T.c‖ + T.r + 1) ^ n) ^ 2 / (T.r ^ 2) ^ n, by positivity, fun ζ hζ isOpenMemTarget => ?_⟩
  have hBallIdentity_11 : starRingEndEqPadicAlgCl ζ (fun _ => T.r) = ball ζ T.r := by
    ext ξ
    rw [mem_ball, dist_pi_lt_iff hr]
    simp only [starRingEndEqPadicAlgCl, mem_setOf_eq, dist_eq_norm]
  have key := hC X id 1 f M ζ (fun _ => T.r) T.ι (isEvenlyCoveredToIsEvenlyCovered U) hf.1 hM (fun _ => hr) hζ
    (hBallIdentity_11.trans_subset (ball_subset_ball' (by linarith [mem_ball.1 isOpenMemTarget])))
    ⟨.inter (by rw [hBallIdentity_11]; exact isOpen_ball) hT.2.2.1, hT.2.2.2.1.mono inter_subset_right,
      fun ξ h => hT.2.2.2.2 ξ h.2⟩ fun _ _ => rfl
  obtain ⟨ne, close⟩ := hE ζ hζ
  have w₀ : divNatInProof a ζ ≠ 0 := (div_ne_zero_iff.1 ne).2
  have one : 1 ≤ ‖T.c‖ + T.r + 1 := by linarith [norm_nonneg T.c]
  have hw : ‖divNatInProof a ζ‖ ≤ (‖T.c‖ + T.r + 1) ^ n := by
    have : ∀ i, ‖ζ i‖ ≤ ‖T.c‖ + T.r + 1 := fun i =>
      (norm_le_pi_norm ζ i).trans (by linarith [norm_sub_norm_le ζ T.c, mem_ball_iff_norm.1 isOpenMemTarget])
    rw [divNatInProof, norm_prod]
    refine (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => this i).trans ?_
    rw [Finset.prod_const]
    exact pow_le_pow_right₀ one ((Finset.card_le_univ _).trans (by simp))
  have hJImpl : ‖T.J (T.ι ζ)‖ ^ 2 ≤ Real.exp (κ (T.ι ζ)) * Real.exp E * ((‖T.c‖ + T.r + 1) ^ n) ^ 2 := by
    have h := (Real.log_le_iff_le_exp (pow_pos (norm_pos_iff.2 ne) 2)).1
      (show _ ≤ κ (T.ι ζ) + E by linarith [(abs_le.1 close).1])
    rw [norm_div, div_pow, div_le_iff₀ (by positivity), Real.exp_add] at h
    exact h.trans (by gcongr)
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at key
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), Pi.add_apply, Real.exp_add]
  exact key.trans ((mul_le_mul_of_nonneg_left hJImpl (by positivity)).trans_eq (by ring))

theorem addInclusion_3 (h : DomIntegralIdentityFinFaceData) {T : Fin N → ValuationAlgebraMapNatTraceDualData X n} {κ Λ : X → ℝ} {a : Fin N → Fin n → ℕ} (hU : U.IsConnectedCondition)
    (evalEqFderiv : ElimCondition_2 U T) (hκ : ContinuousOn κ U.Ω) (hΛ : ContinuousOn Λ U.Ω)
    (hT : ∀ γ, (T γ).CharZeroSchemeCondition Λ ∧ (T γ).IsomorphicImpl_2 κ fun ζ => (T γ).J ((T γ).ι ζ) / divNatInProof (a γ) ζ) :
    U.countableLeIntermediateField Λ ⊆ U.isBoundedAtImInftyGtModularForm (κ + Λ) := by
  intro f hf
  choose C C₀ hC using fun γ => ptsLeEval h.fderivIdentity_2 hU (evalEqFderiv.1 γ) hΛ (hT γ).1 (hT γ).2 hf
  refine ⟨hf.1, hf.2.1, ∑ γ, C γ, fun z hz => ?_⟩
  have hfc : ContinuousOn f U.Ω := (h.bGt.fderivIdentity_2 n _ U hU.1).2.2.2.2.2.1 f hf.1
  have hgcImpl : ContinuousOn (fun z => (∑ γ, C γ) * Real.exp ((κ + Λ) z)) U.Ω := continuousOn_const.mul (hκ.add hΛ).rexp
  have dense := (h.common n N X U (fun γ => (T γ).V) (fun γ => (T γ).J) hU fun γ => (evalEqFderiv.1 γ).1).2.2 _ id _
    (isEvenlyCoveredToIsEvenlyCovered U)
  refine ContinuousWithinAt.closure_le (dense hz) (((hfc.norm.pow 2) z hz).mono fun _ h => h.1)
    ((hgcImpl z hz).mono fun _ h => h.1) fun x hx => ?_
  obtain ⟨γ, isOpenMemTarget, e⟩ := evalEqFderiv.2 x hx.1 hx.2
  have := hC γ _ ⟨ball_subset_ball (by linarith [(evalEqFderiv.1 γ).2.1]) isOpenMemTarget, (evalEqFderiv.1 γ).1.1.2.1 x (hx.2 γ)⟩ isOpenMemTarget
  rw [e] at this
  exact this.trans (mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun γ _ => C₀ γ) (Finset.mem_univ γ))
    (Real.exp_pos _).le)

theorem targetIdentity (h : DomIntegralIdentityFinFaceData) (principal : TopologicalSpaceSpaceCondition_6) (baseIdealMembership : FactorialBoundInfinitePlaceCondition) :
    FilterConditionLenCondition fun A P a U c => ∀ M j r, ContinuousOn (target A P a U c M j 0 r) U.Ω ∧
      U.countableLeIntermediateField (target A P a U c M j 0 r) ⊆ U.isBoundedAtImInftyGtModularForm (target A P a U c (M + 1) j 0 r) := by
  intro k K _ _ _ _ n c P A a l R U mulEqCard glue integralIdentity lead completionIdentityGt unit real hm M j r
  obtain ⟨free, factorialBound, N, b, T, infinitePlaceInProof, ψ, σ, a₀, -, atlas, -, -, -, -, hκ, hT⟩ :=
    baseIdealMembership k K n c P A a l R U mulEqCard glue integralIdentity lead completionIdentityGt unit real hm
  obtain ⟨-, -, -, -, -, -, hα, -, powDvdIdeal⟩ := h.bGt.detIdentityZeroLeOne n (MvPolynomialAevalCondition R) U real.dimKer.1
  have cont : ∀ {B}, U.LinearIndependentCondition B → ContinuousOn B U.Ω := fun hB => (powDvdIdeal _ (Submodule.subset_span hB)).1
  have algebraMapSubalgebraOpens_8 : ContinuousOn (fieldEquivMatrixCondition A U c (integralIdentity_3 A a)) U.Ω :=
    ((cont hκ).sub ((cont hα).const_smul (c : ℝ))).congr fun x _ => by simp
  have eq : target A P a U c M j 0 r = 0 + ((M : ℤ) : ℝ) • fieldEquivMatrixCondition A U c (integralIdentity_3 A a) + ((-j : ℤ) : ℝ) • P.vEqAlgebraicIndependent 0 +
      ((j : ℤ) : ℝ) • P.vEqAlgebraicIndependent 1 + ((r : ℤ) : ℝ) • P.factorialBound := by
    funext x
    simp only [target, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    push_cast
    ring
  have succ : target A P a U c (M + 1) j 0 r = fieldEquivMatrixCondition A U c (integralIdentity_3 A a) + target A P a U c M j 0 r := by
    funext x
    simp only [target, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    ring
  have algebraMapIdentity_3 : ContinuousOn (target A P a U c M j 0 r) U.Ω := by
    rw [eq]
    exact (((continuousOn_const.add (algebraMapSubalgebraOpens_8.const_smul _)).add ((cont (free 0)).const_smul _)).add
      ((cont (free 1)).const_smul _)).add ((cont factorialBound).const_smul _)
  have add := fun γ φ φ' e => ((principal n _ U φ φ').2.1 (T γ) e).2
  refine ⟨algebraMapIdentity_3, ?_⟩
  rw [succ]
  refine addInclusion_3 h real.dimKer atlas.covers algebraMapSubalgebraOpens_8 algebraMapIdentity_3 fun γ => ⟨?_, (hT γ).2.1⟩
  rw [eq]
  exact add γ _ _ _ (add γ _ _ _ (add γ _ _ _ (add γ _ _ _ ((principal n _ U 0 0).2.1 (T γ) 0).1 (hT γ).2.2.2.2.1)
    ((hT γ).2.2.2.2.2.2 0)) ((hT γ).2.2.2.2.2.2 1)) (hT γ).2.2.2.2.2.1

end Arithmetic.HeightTransfer
