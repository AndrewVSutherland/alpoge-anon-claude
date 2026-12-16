module

public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.MvPolynomialLog
public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.GaussianReal
public import P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.SubHI
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.DoubleFactorialLePow

@[expose] public section

open MeasureTheory
open scoped NNReal
noncomputable section
namespace ZeroFreeHalfPlane.ModelCondition
open ArithmeticProofFramework ArithmeticProofFramework.ArithmeticGaussianGeometry

theorem gaussianRealIdentity_10 : gaussianRealInProof = 3 := by
  unfold gaussianRealInProof
  show ∫ z, z ^ (2 * 2) ∂ProbabilityTheory.gaussianReal 0 1 = 3
  rw [gaussianRealEqDoubleFactorial]
  norm_num [Nat.doubleFactorial]

theorem gaussianRealBound_2 : (3 + 4 * √gaussianRealInProof) * Real.pi ≤ 2000 := by
  rw [gaussianRealIdentity_10]
  have hs : √(3 : ℝ) ≤ 2 := by
    have h0 := Real.sqrt_nonneg (3 : ℝ)
    have h1 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
    nlinarith
  have hp := Real.pi_le_four
  have hp0 := Real.pi_pos
  nlinarith

variable {A : ArithmeticGaussianGeometry} (d : ArakelovDegree A)

theorem degEqZero_5 : d.deg (⊤ : A.M.Sub Unit) = 0 := by
  have := d.subEqZero_11 (CharZeroInjectiveCondition.triv A) (ι := Unit); rwa [d.trivEqDeg] at this

theorem degEqZero_6 : d.deg (⊥ : A.M.Sub Unit) = 0 := by
  have := d.subEqZero_9 (CharZeroInjectiveCondition.triv A) (ι := Unit); rwa [d.trivEqDeg] at this

theorem inlBoundEqStep_3 (y : A.M.F) {δ : ℝ} (θ : ℝ) (h : 0 < δ) (a : ℝ≥0) (b : ℝ) :
    ((y.discretize δ θ h).truncate a).step b =
      if b ≤ -(a : ℝ) then ⊤ else if b ≤ a then y.step (θ + δ * ⌈(b - θ) / δ⌉) else ⊥ := rfl

theorem addBound_489 {δ : ℝ} (θ b : ℝ) (h : 0 < δ) : |θ + δ * ⌈(b - θ) / δ⌉ - b| ≤ δ := by
  have ht : δ * ((b - θ) / δ) = b - θ := by field_simp
  have h1 : δ * ((b - θ) / δ) ≤ δ * ⌈(b - θ) / δ⌉ :=
    mul_le_mul_of_nonneg_left (Int.le_ceil _) h.le
  have h2 : δ * (⌈(b - θ) / δ⌉ : ℝ) ≤ δ * ((b - θ) / δ + 1) :=
    mul_le_mul_of_nonneg_left (Int.ceil_lt_add_one _).le h.le
  rw [abs_le]; constructor <;> nlinarith

open Classical in
theorem inlBound_11 {x : PartitionPath MixedAlphabetIndex} (hx : x.IsFinitelySupportedFiltration) {δ : ℝ} (θ : ℝ) (h : 0 < δ) (a : ℝ≥0) :
    A.IsFiniteStepGenerated (((A.F x).discretize δ θ h).truncate a) := by
  constructor
  · apply Set.Finite.subset (insert ⊤ (insert ⊥ ((Finset.Icc ⌈(-(a : ℝ) - θ) / δ⌉ ⌈((a : ℝ) - θ) / δ⌉).image
      fun n : ℤ => (A.F x).step (θ + δ * n))) : Finset (A.M.Sub Unit)).finite_toSet
    rintro _ ⟨b, rfl⟩
    rw [inlBoundEqStep_3]
    split_ifs with h1 h2
    · simp
    · simp only [Finset.coe_insert, Finset.coe_image, Set.mem_insert_iff, Set.mem_image, Finset.mem_coe,
        Finset.mem_Icc]
      right; right
      refine ⟨⌈(b - θ) / δ⌉, ⟨Int.ceil_mono ?_, Int.ceil_mono ?_⟩, rfl⟩
      · have : -(a : ℝ) - θ ≤ b - θ := by linarith
        exact div_le_div_of_nonneg_right this h.le
      · have : b - θ ≤ (a : ℝ) - θ := by linarith
        exact div_le_div_of_nonneg_right this h.le
    · simp
  · intro b
    rw [inlBoundEqStep_3]
    split_ifs
    · exact submoduleSystemGen (subMembership_2 A)
    · exact submoduleSystemGen ⟨x, _, hx, rfl⟩
    · exact submoduleSystemGen (subMembership_3 A)

theorem degLeGaussianReal {x : PartitionPath MixedAlphabetIndex} (hx : x.IsFinitelySupportedFiltration) {δ : ℝ} (θ : ℝ) (h : 0 < δ) (a : ℝ≥0)
    (b : ℝ) : -d.deg ((((A.F x).discretize δ θ h).truncate a).step b) ≤
      (3 + 4 * √gaussianRealInProof) * (1 + (b / (x.norm + δ)) ^ 2)⁻¹ := by
  have hK : 0 ≤ (3 + 4 * √gaussianRealInProof) * (1 + (b / (x.norm + δ)) ^ 2)⁻¹ := by positivity
  rw [inlBoundEqStep_3]
  split_ifs
  · rw [degEqZero_5]; linarith
  · have hst := d.step _ ⟨x, θ + δ * ⌈(b - θ) / δ⌉, hx, rfl⟩
    rw [A.toGaussianGeometry.stepEqNorm hx] at hst
    have hσ : 0 ≤ x.norm := by rw [← (A.toGaussianGeometry.normIdentity hx).2]; exact dist_nonneg
    have := binEntropyLeGaussianReal hσ h (addBound_489 θ b h)
    linarith
  · rw [degEqZero_6]; linarith

theorem inlBoundNorm {C : ℝ} (hC : (3 + 4 * √gaussianRealInProof) * Real.pi ≤ C) : d.InlBoundCondition C := by
  intro x δ θ h a hx
  have hfin := inlBound_11 (A := A) hx θ h a
  refine ⟨hfin, ?_⟩
  have hσ : 0 ≤ x.norm := by rw [← (A.toGaussianGeometry.normIdentity hx).2]; exact dist_nonneg
  have hs : 0 < x.norm + δ := by linarith
  have hint := d.integrableGtDeg hfin
  have hb := (integrableGtPow hs).const_mul (3 + 4 * √gaussianRealInProof)
  have hK : 0 ≤ 3 + 4 * √gaussianRealInProof := by positivity
  have key : d.D (((A.F x).discretize δ θ h).truncate a) ≤ (3 + 4 * √gaussianRealInProof) * ((x.norm + δ) * Real.pi) := by
    rw [ArakelovDegree.D, ← integral_neg, ← integralEqMul hs, ← integral_const_mul]
    exact integral_mono hint.neg hb fun b => degLeGaussianReal d hx θ h a b
  rw [(A.toGaussianGeometry.normIdentity hx).2]
  have : (3 + 4 * √gaussianRealInProof) * Real.pi * (x.norm + δ) ≤ C * (x.norm + δ) :=
    mul_le_mul_of_nonneg_right hC hs.le
  nlinarith

end ZeroFreeHalfPlane.ModelCondition
