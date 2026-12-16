module
public import P.GaloisGeometryBaseChange.RestrictionOfScalars.MatrixEvalIdentity
public import P.GaloisGeometryBaseChange.RestrictionOfScalars.AevalIdentity
public import P.GaloisGeometryBaseChange.IntegralBasisCoordinates.HouseBound

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework NumberField

namespace NumberFieldBasisFinrankActData
variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  {b : Module.Basis D ℚ L} {A : ArithmeticGaussianGeometry} (evalIdentity_4 : NumberFieldBasisFinrankActData L b A) (ω : Module.Basis D ℤ (𝓞 L))
  {κ : Type} [Fintype κ] [DecidableEq κ]

theorem matrixDistinct_5 (hb : ∀ j, b j = (ω j : L)) (deg : ArakelovDegree A) (S : evalIdentity_4.W.M.Sub κ) (hS : evalIdentity_4.W.IsStepGenerated S) :
    ∃ C : ℝ, ∀ a : 𝓞 L, a ≠ 0 →
      A.globalImageDefect (idealMemAdjoin ω (a • (1 : Matrix κ κ (𝓞 L)))) (evalIdentity_4.e κ S) ≤
        (Fintype.card D * FiniteMassSubmoduleSystem.rank S) * Real.log (NumberField.house (a : L)) + C := by
  classical
  obtain ⟨c₀, hc₀, hrep⟩ := reprNonneg ω
  set H : ℝ := ∑ j, house ((ω j : 𝓞 L) : L)
  have hH0 : 0 ≤ H := Finset.sum_nonneg fun j _ => house_nonneg _
  set M : ℝ := c₀ * (H + 1) with hM
  have hlg : 0 ≤ (Fintype.card D : ℝ) * FiniteMassSubmoduleSystem.rank S := mul_nonneg (Nat.cast_nonneg _) (FiniteMassSubmoduleSystem.valueNonneg_5 S)
  refine ⟨(Fintype.card D * FiniteMassSubmoduleSystem.rank S) * Real.log M +
      Fintype.card (κ × D) * Real.log (1 + Fintype.card (κ × D)), fun a ha => ?_⟩
  set g := idealMemAdjoin ω (a • (1 : Matrix κ κ (𝓞 L)))
  have hinj : Function.Injective g.mulVec := by
    refine injectiveMulVec ω ?_
    intro v w hvw
    have h1 : (a • (1 : Matrix κ κ (𝓞 L))).mulVec v = a • v := by
      rw [Matrix.smul_mulVec, Matrix.one_mulVec]
    have h2 : (a • (1 : Matrix κ κ (𝓞 L))).mulVec w = a • w := by
      rw [Matrix.smul_mulVec, Matrix.one_mulVec]
    rw [h1, h2] at hvw
    exact smul_right_injective _ ha hvw
  have himgImpl := deg.rationalImage g (evalIdentity_4.e κ S) (evalIdentity_4.submoduleSystemFinrank S hS) hinj
  rw [evalIdentity_4.evalDistinctEqEvalIdentity ω hb a ha S] at himgImpl
  have hUnfoldIdentity : A.globalImageDefect g (evalIdentity_4.e κ S) ≤ FiniteMassSubmoduleSystem.rank (evalIdentity_4.e κ S) * Real.log (maxEntryNatAbs g) + logRowSupportCost g := by
    linarith only [himgImpl]
  rw [evalIdentity_4.hCardIdentity] at hUnfoldIdentity
  have hmgImpl : logRowSupportCost g ≤ Fintype.card (κ × D) * Real.log (1 + Fintype.card (κ × D)) := by
    unfold logRowSupportCost
    calc _ ≤ ∑ _k : κ × D, Real.log (1 + Fintype.card (κ × D)) := by
          refine Finset.sum_le_sum fun k _ => Real.log_le_log (by positivity) ?_
          have : ((Finset.univ.filter fun i => g k i ≠ 0).card : ℝ) ≤ Fintype.card (κ × D) := by
            exact_mod_cast Finset.card_filter_le _ _
          linarith
      _ = _ := by simp
  have hlowImpl : 1 ≤ c₀ * house (a : L) := by
    have hr : ω.repr a ≠ 0 := by simpa using ha
    obtain ⟨j, hj⟩ : ∃ j, ω.repr a j ≠ 0 := by
      by_contra h
      push_neg at h
      exact hr (Finsupp.ext h)
    calc (1 : ℝ) ≤ |(ω.repr a j : ℝ)| := by
          rw [← Int.cast_abs]
          exact_mod_cast Int.one_le_abs hj
      _ ≤ c₀ * house (a : L) := hrep a j
  have ha0 : 0 ≤ house (a : L) := house_nonneg _
  have hMLtA : 1 ≤ M * house (a : L) := by
    have : c₀ * house (a : L) ≤ M * house (a : L) := by
      rw [hM]
      apply mul_le_mul_of_nonneg_right _ ha0
      nlinarith
    linarith
  have hNormLeX : ∀ p q, |((g p q : ℤ) : ℝ)| ≤ M * house (a : L) := by
    intro p q
    have hx : house ((((a • (1 : Matrix κ κ (𝓞 L))) p.1 q.1 : 𝓞 L)) : L) ≤ house (a : L) := by
      by_cases h : p.1 = q.1
      · simp [h]
      · have h0 : house (0 : L) = 0 := by
          have := (house_intCast (0 : ℤ) : house ((0 : ℤ) : L) = _)
          simpa using this
        simpa [Matrix.one_apply_ne h, h0] using ha0
    have hCoeffEqBy_2 : house ((ω q.2 : 𝓞 L) : L) ≤ H :=
      Finset.single_le_sum (f := fun j => house ((ω j : 𝓞 L) : L)) (fun j _ => house_nonneg _)
        (Finset.mem_univ q.2)
    calc |((g p q : ℤ) : ℝ)|
        ≤ c₀ * house ((((a • (1 : Matrix κ κ (𝓞 L))) p.1 q.1 * ω q.2 : 𝓞 L)) : L) := hrep _ _
      _ ≤ c₀ * (house (a : L) * H) := by
          apply mul_le_mul_of_nonneg_left _ hc₀
          push_cast
          exact (house_mul_le _ _).trans (mul_le_mul hx hCoeffEqBy_2 (house_nonneg _) ha0)
      _ ≤ M * house (a : L) := by
          rw [hM]
          nlinarith [mul_nonneg hc₀ ha0]
  have hsup : (maxEntryNatAbs g : ℝ) ≤ M * house (a : L) := by
    have : maxEntryNatAbs g ≤ ⌊M * house (a : L)⌋₊ := by
      unfold maxEntryNatAbs
      refine Finset.sup_le fun p _ => Nat.le_floor ?_
      rw [Nat.cast_natAbs, Int.cast_abs]
      exact hNormLeX p.1 p.2
    exact (Nat.cast_le.2 this).trans (Nat.floor_le (by linarith))
  have differentiableOnEqExp : Real.log (maxEntryNatAbs g) ≤ Real.log M + Real.log (house (a : L)) := by
    have hM0Impl : M ≠ 0 := by
      rintro h
      rw [h, zero_mul] at hMLtA
      linarith
    have hIdealEqHa : house (a : L) ≠ 0 := by
      rintro h
      rw [h, mul_zero] at hMLtA
      linarith
    rw [← Real.log_mul hM0Impl hIdealEqHa]
    rcases (Nat.cast_nonneg (maxEntryNatAbs g) : (0 : ℝ) ≤ _).eq_or_lt with h0 | hpos
    · rw [← h0, Real.log_zero]
      exact Real.log_nonneg hMLtA
    · exact Real.log_le_log hpos hsup
  calc A.globalImageDefect g (evalIdentity_4.e κ S)
      ≤ (Fintype.card D * FiniteMassSubmoduleSystem.rank S) * Real.log (maxEntryNatAbs g) + logRowSupportCost g := hUnfoldIdentity
    _ ≤ (Fintype.card D * FiniteMassSubmoduleSystem.rank S) * (Real.log M + Real.log (house (a : L))) +
          Fintype.card (κ × D) * Real.log (1 + Fintype.card (κ × D)) :=
        add_le_add (mul_le_mul_of_nonneg_left differentiableOnEqExp hlg) hmgImpl
    _ = _ := by ring

end NumberFieldBasisFinrankActData

end ZeroFreeHalfPlane.Field
