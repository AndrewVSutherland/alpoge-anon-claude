import P.EffectiveAbelianVarieties.TraceHeightBounds.FinrankEqForm
import P.EffectiveAbelianVarieties.RationalPeriodLattices.ValuationIdentityNeForm

namespace ExplicitAbelianVarieties

open ThetaCharacteristics.K GaloisIsCommMonObjOfIsProperOfTheory Matrix CategoryTheory

variable {K : snocLast} {A : OverSpecGrpGaloisData K} {σ : K →+* ℂ} {g k N m : ℕ} (X : ChartOpensParameterLinearData A σ g k N m)

namespace ChartOpensParameterLinearData

noncomputable def valuationIdentity_6 : V (Fin g) →+ Pt A σ :=
  .mk' (fun x => X.exp (X.linear *ᵥ mapsToIdentity X.Ω x)) fun a b => by rw [addIdentity_23, mulVec_add, map_add]

private def coordImpl : ChartsAndUniformization.OverSpecOpensData A.X (Fin m) :=
  let c := X.valuationConditionIff
  ⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8⟩

theorem surjectiveValuationIdentity : Function.Surjective X.valuationIdentity_6 := fun Q => by
  obtain ⟨v, rfl⟩ := X.parameterExp.surj Q
  obtain ⟨w, rfl⟩ := mulVec_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 X.det_ne_zero.isUnit) v
  obtain ⟨R, hR⟩ := X.pNeEval.algebraMapEqAeval
  obtain ⟨x, rfl⟩ := R.surjective w
  exact ⟨x, by rw [hR]; rfl⟩

theorem valuationIdentityEqZero_13 (l) : X.valuationIdentity_6 ((k : ℝ) • weierstrassPIdentity l) = 0 := by
  rw [Nat.cast_smul_eq_nsmul, map_nsmul]
  exact X.exponent _ ⟨Sum.elim l.1 l.2, (ThetaConstants.repEqZero.inlEqFromCols X.Ω (Sum.elim l.1 l.2)).symm⟩

theorem formInProof (l) : WittVectorMvPolynomialCondition (2 * k) X.Ω (N ^ 2) (X.form l) :=
  ⟨X.subalgebraBall l, fun v => X.periodic l _ (Eq.trans (congrArg X.valuationIdentity_6 (by ext <;> simp [weierstrassPIdentity] <;> ring))
    (X.valuationIdentityEqZero_13 (2 • v)))⟩

theorem valuationIdentityIffForm {R : Type} [Field R] (ψ : R →+* ℂ) {i : K →+* R} (hi : ψ.comp i = σ) {P : Pt A i} {y : Fin m → R}
    (h : X.valuationConditionIff.AevalIdentityCondition P.xIdentity_2 y) (x) : Pt.map A ψ hi P = X.valuationIdentity_6 x ↔ IdealSpanCondition ψ y (X.form · x) := by
  have k : X.coordImpl.IsHomogeneousCoordsOf (Pt.map A ψ hi P).hom.left fun l => ψ (y l) := ChartsAndUniformization.OverSpecOpensData.IsHomogeneousCoordsOf.map X.coordImpl ψ h
  refine ⟨fun e => ?_, fun ⟨κ, infinitePlaceInProof, e⟩ => ChartsAndUniformization.OverSpecOpensData.IsHomogeneousCoordsOf.ext X.coordImpl
    ((ChartsAndUniformization.OverSpecOpensData.IsHomogeneousCoordsOf.smul X.coordImpl k).2 ⟨Units.mk0 κ infinitePlaceInProof, e⟩) (X.valueIdentity x)⟩
  rw [e] at k
  obtain ⟨u, hu⟩ := (ChartsAndUniformization.OverSpecOpensData.IsHomogeneousCoordsOf.smul X.coordImpl k).1 (X.valueIdentity x)
  exact ⟨u, u.ne_zero, hu⟩

theorem factorialBound_3 {R : Type} [Field R] {i : K →+* R} (P : Pt A i) : ∃ y, X.valuationConditionIff.AevalIdentityCondition P.xIdentity_2 y :=
  X.coordImpl.existsRelativeInequalityAt P.xIdentity_2

private theorem formNeZero (x) : (X.form · x) ≠ 0 := fun z => by
  obtain ⟨l, -, u, -⟩ := X.valueIdentity x
  exact u.ne_zero (congrFun z l)

private theorem valuationIdentityIffForm_2 (x y) : X.valuationIdentity_6 x = X.valuationIdentity_6 y ↔ ∃ c : ℂ, (X.form · x) = c • (X.form · y) := by
  have k : X.coordImpl.IsHomogeneousCoordsOf (X.valuationIdentity_6 y).hom.left (X.form · y) := X.valueIdentity y
  refine ⟨fun e => ?_, fun ⟨c, e⟩ => ChartsAndUniformization.OverSpecOpensData.IsHomogeneousCoordsOf.ext X.coordImpl (X.valueIdentity x) ((ChartsAndUniformization.OverSpecOpensData.IsHomogeneousCoordsOf.smul X.coordImpl k).2
    ⟨Units.mk0 c (left_ne_zero_of_smul (e ▸ X.formNeZero x)), e⟩)⟩
  rw [← e] at k
  obtain ⟨u, hu⟩ := (ChartsAndUniformization.OverSpecOpensData.IsHomogeneousCoordsOf.smul X.coordImpl k).1 (X.valueIdentity x)
  exact ⟨u, hu⟩

theorem valuationIdentityNeForm (N₀ : N ≠ 0) (hN : Even N) : ∃ f Λ, AddSubgroupDifferentiableData f Λ ∧ (∀ x, mapsToIdentity X.Ω x ∈ Λ ↔ X.valuationIdentity_6 x = 0) ∧
    ∀ x, ∃ κ : ℂ, κ ≠ 0 ∧ (X.form · x) = κ • f (mapsToIdentity X.Ω x) := by
  choose f hf e using X.subalgebraBall
  obtain ⟨R, hR⟩ := X.pNeEval.algebraMapEqAeval
  have value (x) : (X.form · x) = ex ((N : ℂ) ^ 2 * (ofRealIdentity x.1 ⬝ᵥ mapsToIdentity X.Ω x)) • fun l => f l (mapsToIdentity X.Ω x) :=
    funext fun l => by simpa using e l x
  have diff : Differentiable ℂ fun z l => f l z := differentiable_pi.2 hf
  choose C hC using fun b => (Submodule.mem_span_range_iff_exists_fun ℂ).1 (X.genInProof b)
  let B : (Fin m → ℂ) →L[ℂ] (toLexInProof (Fin g) N → ℂ) := (of C).mulVecLin.toContinuousLinearMap
  have comp : periodPair N X.Ω = B ∘ fun z l => f l z := funext fun z => by
    obtain ⟨x, rfl⟩ := hR ▸ R.surjective z
    refine smul_right_injective _ (SpanBoundArithmeticActionCondition.valueNeZero ((N : ℂ) ^ 2 * (ofRealIdentity x.1 ⬝ᵥ mapsToIdentity X.Ω x))) ?_
    beta_reduce
    rw [← X.pNeEval.inlIdentityEqPow, Function.comp_apply, ← map_smul, ← value]
    funext b
    rw [ThetaCharacteristics.K.inlIdentity, ← valuationIdentityEqIntermediate X.pNeEval, ← congrFun (hC b) x]
    simp [B, mulVec, dotProduct]
  refine ⟨fun z l => f l z, (X.exp.comp X.linear.mulVecLin.toAddMonoidHom).ker, ⟨diff, fun z o => ?_, fun z t c h => ?_,
    fun z w => ?_, R '' Metric.closedBall 0 k, (isCompact_closedBall _ _).image R.continuous, fun z => ?_⟩,
    fun _ => Iff.rfl, fun x => ⟨_, SpanBoundArithmeticActionCondition.valueNeZero _, value x⟩⟩
  · obtain ⟨x, rfl⟩ := hR ▸ R.surjective z
    exact X.formNeZero x (by rw [value, o, smul_zero])
  · refine (addSubgroupInProof_9 X.pNeEval hN N₀).matrixIsSymm z t c ?_
    rw [comp, fderiv_comp z B.differentiableAt (diff z), B.fderiv, ContinuousLinearMap.comp_apply, h, map_smul]
    rfl
  · obtain ⟨x, rfl⟩ := hR ▸ R.surjective z
    obtain ⟨y, rfl⟩ := hR ▸ R.surjective w
    rw [AddMonoidHom.mem_ker, map_sub, sub_eq_zero]
    refine Iff.trans ⟨fun ⟨c, h⟩ => ?_, fun ⟨c, h⟩ => ?_⟩ (X.valuationIdentityIffForm_2 x y).symm
    · exact ⟨_, by rw [value, value y, h, smul_smul, smul_smul, div_mul_cancel₀ _ (SpanBoundArithmeticActionCondition.valueNeZero _)]⟩
    · rw [value, value y, smul_smul, ← eq_inv_smul_iff₀ (SpanBoundArithmeticActionCondition.valueNeZero _), smul_smul] at h
      exact ⟨_, h⟩
  · obtain ⟨a, rfl⟩ := R.surjective z
    have p : (0 : ℝ) < k := Nat.cast_pos.2 (Nat.pos_of_ne_zero X.ne_zero)
    obtain ⟨a, rfl⟩ : ∃ a', (k : ℝ) • a' = a := ⟨_, smul_inv_smul₀ p.ne' a⟩
    refine ⟨R ((k : ℝ) • (fun i => Int.fract (a.1 i), fun i => Int.fract (a.2 i))), ⟨_, ?_, rfl⟩, ?_⟩
    · have hx : ∀ x : Fin g → ℝ, ‖fun i => Int.fract (x i)‖ ≤ 1 := fun x =>
        (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by
          rw [Real.norm_of_nonneg (Int.fract_nonneg _)]
          exact (Int.fract_lt_one _).le
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg p.le]
      exact mul_le_of_le_one_right p.le (max_le (hx _) (hx _))
    · rw [← map_sub, hR, ← smul_sub]
      refine Eq.trans (congrArg (fun y => X.valuationIdentity_6 ((k : ℝ) • y)) ?_) (X.valuationIdentityEqZero_13 (fun i => ⌊a.1 i⌋, fun i => ⌊a.2 i⌋))
      ext i <;> simp [weierstrassPIdentity]

end ChartOpensParameterLinearData

end ExplicitAbelianVarieties
