module

public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.ShiftLastCoord
public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.AlgebraMapMapRingHom
public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.SubmoduleMemSubring
public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.RangeFilter
public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.SubalgebraBound2

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ArtinLSeries.IPosFlatTheory

open ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace MonoFunMeasurableExpTheory

theorem measurablePoly (η : ℝ) (ψ : ℕ → ℝ) (s : ℕ) : Measurable (polyInProof η ψ s) := by
  unfold polyInProof
  refine Measurable.ite (measurableSet_le measurable_const measurable_id) ?_ measurable_const
  exact measurable_from_nat.comp (Nat.measurable_floor.comp ((measurable_id.sub_const _).div_const _))

theorem intervalIntegrableGtExp_5 {f : ℝ → ℝ} (hf : Measurable f) {n : ℝ} (h0 : ∀ u, 0 ≤ f u)
    (hn : ∀ u, f u ≤ n) (k : ℕ) (a b : ℝ) :
    IntervalIntegrable (fun u => f u ^ k * Real.exp (-u)) MeasureTheory.volume a b := by
  have hc : IntervalIntegrable (fun u => n ^ k * Real.exp (-u)) MeasureTheory.volume a b :=
    (continuous_const.mul (Real.continuous_exp.comp continuous_neg)).intervalIntegrable a b
  refine hc.mono_fun' ((hf.pow_const k).mul (Real.measurable_exp.comp measurable_neg)).aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun u => ?_
  show ‖f u ^ k * Real.exp (-u)‖ ≤ n ^ k * Real.exp (-u)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg (h0 u) k) (Real.exp_pos _).le)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (h0 u) (hn u) k) (Real.exp_pos _).le

theorem expIdentity_240 {f : ℝ → ℝ} (hf : Measurable f) {n : ℝ} (h0 : ∀ u, 0 ≤ f u) (hn : ∀ u, f u ≤ n)
    (a₀ r l : ℝ) :
    a₀ * ∫ u in (0 : ℝ)..l, (r * f u - f u ^ 2 / 2) * Real.exp (-u) =
      r * a₀ * (∫ u in (0 : ℝ)..l, f u * Real.exp (-u)) - a₀ / 2 * ∫ u in (0 : ℝ)..l, f u ^ 2 * Real.exp (-u) := by
  have i1Impl := intervalIntegrableGtExp_5 hf h0 hn 1 0 l
  have i2Impl := intervalIntegrableGtExp_5 hf h0 hn 2 0 l
  simp only [pow_one] at i1Impl
  have e1 : (fun u => (r * f u - f u ^ 2 / 2) * Real.exp (-u)) =
      fun u => r * (f u * Real.exp (-u)) - (1 / 2) * (f u ^ 2 * Real.exp (-u)) := by
    funext u; ring
  rw [e1, intervalIntegral.integral_sub (i1Impl.const_mul _) (i2Impl.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  ring

end MonoFunMeasurableExpTheory

theorem subalgebraBound_10 :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ gamPrimitiveElementConstant_8 : ℕ, c₀ ≤ gamPrimitiveElementConstant_8 → ∀ (gam_2 primitiveElementConstantImpl c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (subalgebraInProof : QuantitativeNeZeroStartScData L β₀ A a c B) (R : SubalgebraGamPrimitiveElementData subalgebraInProof K₀ Q cH gam_2 gamPrimitiveElementConstant_8 primitiveElementConstantImpl), x₀ ≤ subalgebraInProof.x →
    ∀ p ∈ R.suppInProof_2, ∀ ν : Fin subalgebraInProof.N,
      (R.r' * subalgebraInProof.a₀ * rexpInProof (Real.log subalgebraInProof.x) (R.S (.inl ν)) -
          subalgebraInProof.a₀ / 2 * ∑ τ, ∫ u in (0 : ℝ)..Real.log subalgebraInProof.x, R.S (.inl ν) τ u ^ 2 * Real.exp (-u)) - subalgebraInProof.I * subalgebraInProof.a₀ * subalgebraInProof.x ^ (-8 : ℝ) / (4 * (Fintype.card R.cardCharZero : ℝ)) ≤
        ∑ τ, ∑ j ∈ Finset.range (R.L' p).intermediateFieldAlgebraicClosure, (R.L' p).localResolutionData_2 * (R.L' p).expInProof_12 j *
          ((R.r' : ℝ) * ((R.L' p).flat subalgebraInProof.a₀ (R.S (.inl ν)) τ j : ℝ) - ((R.L' p).flat subalgebraInProof.a₀ (R.S (.inl ν)) τ j : ℝ) * (((R.L' p).flat subalgebraInProof.a₀ (R.S (.inl ν)) τ j : ℝ) - 1) / 2) := by
  intro β₀ A a K₀ Q cH
  obtain ⟨c₁, hF⟩ := SubalgebraGamPrimitiveElementData.algebraMapMapRingHom (L := L) β₀ A a K₀ Q cH
  obtain ⟨c₂, hS⟩ := Y'EqIPosTheory.submoduleMemSubring (L := L) β₀ A a K₀ Q cH
  obtain ⟨c₃, hN⟩ := IsLittleOConstIdAtTopIPosTheory_2.subalgebraBound (L := L) β₀ A a K₀ Q cH
  refine ⟨max c₁ (max c₂ c₃), fun gamPrimitiveElementConstant_8 hOneBound_41 gam_2 primitiveElementConstantImpl c B => ?_⟩
  have h1 : c₁ ≤ gamPrimitiveElementConstant_8 := le_of_max_le_left hOneBound_41
  have h2 : c₂ ≤ gamPrimitiveElementConstant_8 := le_of_max_le_left (le_of_max_le_right hOneBound_41)
  have h3 : c₃ ≤ gamPrimitiveElementConstant_8 := le_of_max_le_right (le_of_max_le_right hOneBound_41)
  obtain ⟨x₁, hF'⟩ := hF gamPrimitiveElementConstant_8 h1 gam_2 primitiveElementConstantImpl c B
  obtain ⟨x₂, hS'⟩ := hS gamPrimitiveElementConstant_8 h2 gam_2 primitiveElementConstantImpl c B
  obtain ⟨x₃, hN'⟩ := hN gamPrimitiveElementConstant_8 h3 gam_2 primitiveElementConstantImpl c B
  refine ⟨max (max x₁ x₂) (max x₃ 1), fun subalgebraInProof R hx p hp ν => ?_⟩
  have hx₁ : x₁ ≤ subalgebraInProof.x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx₂ : x₂ ≤ subalgebraInProof.x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hx₃ : x₃ ≤ subalgebraInProof.x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hx1 : (1 : ℝ) ≤ subalgebraInProof.x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  have hfl := (hF' subalgebraInProof R hx₁).1 p (subalgebraInProof.detEqFromCols ν)
  have hnr : (subalgebraInProof.sc.n : ℝ) ≤ R.r' := by exact_mod_cast (hS' subalgebraInProof R hx₂).1
  have hnum := hN' subalgebraInProof R hx₃ p hp
  have hl : 0 ≤ Real.log subalgebraInProof.x := Real.log_nonneg hx1
  set E := R.L' p
  set k : {k : R.cardCharZero // R.subalgebraInProof_18 k = subalgebraInProof.detEqFromCols ν} := ⟨.inl ν, rfl⟩
  have hmeas : ∀ τ, Measurable (R.S (.inl ν) τ) := fun τ =>
    MonoFunMeasurableExpTheory.measurablePoly subalgebraInProof.η (fun j => (subalgebraInProof.ψ ν τ j : ℝ)) (subalgebraInProof.start ν)
  have h0 : ∀ τ u, 0 ≤ R.S (.inl ν) τ u := fun τ u => hfl.nonneg k τ u
  have hle : ∀ τ u, R.S (.inl ν) τ u ≤ subalgebraInProof.sc.n := fun τ u => by
    have hs := hfl.sum_le τ u
    have hk' : R.S (.inl ν) τ u ≤ ∑ k' : {k : R.cardCharZero // R.subalgebraInProof_18 k = subalgebraInProof.detEqFromCols ν}, R.S k'.1 τ u :=
      Finset.single_le_sum (f := fun k' : {k : R.cardCharZero // R.subalgebraInProof_18 k = subalgebraInProof.detEqFromCols ν} => R.S k'.1 τ u)
        (fun k' _ => hfl.nonneg k' τ u) (Finset.mem_univ k)
    linarith
  have hcell : ∀ τ, subalgebraInProof.a₀ * ∫ u in (0 : ℝ)..Real.log subalgebraInProof.x,
        ((R.r' : ℝ) * R.S (.inl ν) τ u - R.S (.inl ν) τ u ^ 2 / 2) * Real.exp (-u) ≤
      ∑ j ∈ Finset.range E.intermediateFieldAlgebraicClosure, E.localResolutionData_2 * E.expInProof_12 j *
          ((R.r' : ℝ) * (E.flat subalgebraInProof.a₀ (R.S (.inl ν)) τ j : ℝ) -
            (E.flat subalgebraInProof.a₀ (R.S (.inl ν)) τ j : ℝ) * ((E.flat subalgebraInProof.a₀ (R.S (.inl ν)) τ j : ℝ) - 1) / 2) +
        R.r' * subalgebraInProof.sc.n * subalgebraInProof.a₀ * (2 * (E.N₁ * E.g.η) * Real.log subalgebraInProof.x + (⌈subalgebraInProof.x ^ (a + 3)⌉₊ : ℝ) * E.localResolutionData_2 +
          E.intermediateFieldAlgebraicClosure * E.g.η) := fun τ =>
    IntervalIntegrableIffIntegrableOnTheory.expLeRange hfl k τ hnr hl (hmeas τ)
  have hsplit : ∀ τ, subalgebraInProof.a₀ * ∫ u in (0 : ℝ)..Real.log subalgebraInProof.x,
        ((R.r' : ℝ) * R.S (.inl ν) τ u - R.S (.inl ν) τ u ^ 2 / 2) * Real.exp (-u) =
      R.r' * subalgebraInProof.a₀ * (∫ u in (0 : ℝ)..Real.log subalgebraInProof.x, R.S (.inl ν) τ u * Real.exp (-u)) -
        subalgebraInProof.a₀ / 2 * ∫ u in (0 : ℝ)..Real.log subalgebraInProof.x, R.S (.inl ν) τ u ^ 2 * Real.exp (-u) := fun τ =>
    MonoFunMeasurableExpTheory.expIdentity_240 (hmeas τ) (h0 τ) (hle τ) subalgebraInProof.a₀ R.r' (Real.log subalgebraInProof.x)
  clear hF hS hN hF' hS' hN'
  have hsum := Finset.sum_le_sum fun τ (_ : τ ∈ (Finset.univ : Finset (L ≃ₐ[ℚ] L))) => hcell τ
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  have hlhs : ∑ τ, subalgebraInProof.a₀ * ∫ u in (0 : ℝ)..Real.log subalgebraInProof.x,
        ((R.r' : ℝ) * R.S (.inl ν) τ u - R.S (.inl ν) τ u ^ 2 / 2) * Real.exp (-u) =
      R.r' * subalgebraInProof.a₀ * rexpInProof (Real.log subalgebraInProof.x) (R.S (.inl ν)) -
        subalgebraInProof.a₀ / 2 * ∑ τ, ∫ u in (0 : ℝ)..Real.log subalgebraInProof.x, R.S (.inl ν) τ u ^ 2 * Real.exp (-u) := by
    rw [Finset.sum_congr rfl fun τ _ => hsplit τ, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    rfl
  rw [hlhs] at hsum
  linarith

end ArtinLSeries.IPosFlatTheory

end
