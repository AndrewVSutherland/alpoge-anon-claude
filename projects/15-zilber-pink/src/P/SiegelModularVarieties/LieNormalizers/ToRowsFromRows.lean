import Mathlib

set_option autoImplicit false
noncomputable section
open Filter Topology Metric Set

namespace OptimalSubvarieties.InstHMulOfFintypeOfMulOfAddCommTheory

local notation:70 A:70 " ⬝ₘ " B:71 => @HMul.hMul _ _ _ Matrix.instHMulOfFintypeOfMulOfAddCommMonoid A B

variable {G : ℕ}

def normLeN (frameInProof : Matrix (Fin G ⊕ Fin G) (Fin G ⊕ Fin G) ℂ) (Δ : Matrix (Fin G) (Fin G) ℂ) : Matrix (Fin G) (Fin G) ℂ :=
  (frameInProof⁻¹ ⬝ₘ Matrix.fromRows Δ 0).toRows₂

theorem valueEqZero_956 (frameInProof : Matrix (Fin G ⊕ Fin G) (Fin G ⊕ Fin G) ℂ) (hLinearIndependentGt : frameInProof.det ≠ 0) (T₀ : Matrix (Fin G) (Fin G) ℂ)
    (hcol : ∀ a j, frameInProof a (Sum.inl j) = Matrix.fromRows T₀ 1 a j) (Δ : Matrix (Fin G) (Fin G) ℂ)
    (h : normLeN frameInProof Δ = 0) : Δ = 0 := by
  have hIsUnitEqIsUnitIffNeZero_2 : IsUnit frameInProof.det := isUnit_iff_ne_zero.2 hLinearIndependentGt
  set Y := frameInProof⁻¹ ⬝ₘ Matrix.fromRows Δ 0 with hY
  have hOneIdentity_12 : Y = Matrix.fromRows Y.toRows₁ 0 := by
    rw [← h, normLeN, ← hY, Matrix.fromRows_toRows]
  have e : Matrix.fromRows Δ 0 = frameInProof ⬝ₘ Y := by
    rw [hY, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hIsUnitEqIsUnitIffNeZero_2, Matrix.one_mul]
  rw [hOneIdentity_12] at e
  have e2 : frameInProof ⬝ₘ Matrix.fromRows Y.toRows₁ (0 : Matrix (Fin G) (Fin G) ℂ) = Matrix.fromRows T₀ 1 ⬝ₘ Y.toRows₁ := by
    ext a j
    simp only [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr,
      Matrix.zero_apply, mul_zero, Finset.sum_const_zero, add_zero, hcol]
  rw [e2] at e
  have e3Impl := congrArg Matrix.toRows₂ e
  simp only [Matrix.toRows₂_fromRows, Matrix.fromRows_mul, Matrix.one_mul] at e3Impl
  have e4 := congrArg Matrix.toRows₁ e
  simp only [Matrix.toRows₁_fromRows, Matrix.fromRows_mul] at e4
  rw [← e3Impl, Matrix.mul_zero] at e4
  exact e4

def Ab (frameInProof : Matrix (Fin G ⊕ Fin G) (Fin G ⊕ Fin G) ℂ) (T : Matrix (Fin G) (Fin G) ℂ) : Matrix (Fin G) (Fin G) ℂ :=
  (frameInProof⁻¹ ⬝ₘ Matrix.fromRows T 1).toRows₁
def BbImpl (frameInProof : Matrix (Fin G ⊕ Fin G) (Fin G ⊕ Fin G) ℂ) (T : Matrix (Fin G) (Fin G) ℂ) : Matrix (Fin G) (Fin G) ℂ :=
  (frameInProof⁻¹ ⬝ₘ Matrix.fromRows T 1).toRows₂

theorem centerInvariant (frameInProof : Matrix (Fin G ⊕ Fin G) (Fin G ⊕ Fin G) ℂ) (hLinearIndependentGt : frameInProof.det ≠ 0) (A k M : Matrix (Fin G) (Fin G) ℂ)
    (e : Matrix.fromRows A 1 ⬝ₘ k = frameInProof ⬝ₘ Matrix.fromRows 1 M) : Ab frameInProof A * k = 1 ∧ BbImpl frameInProof A * k = M := by
  have hIsUnitEqIsUnitIffNeZero_2 : IsUnit frameInProof.det := isUnit_iff_ne_zero.2 hLinearIndependentGt
  have e2 : (frameInProof⁻¹ ⬝ₘ Matrix.fromRows A 1) ⬝ₘ k = Matrix.fromRows 1 M := by
    rw [Matrix.mul_assoc, e, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hIsUnitEqIsUnitIffNeZero_2, Matrix.one_mul]
  rw [← Matrix.fromRows_toRows (frameInProof⁻¹ ⬝ₘ Matrix.fromRows A 1), Matrix.fromRows_mul] at e2
  exact ⟨by simpa [Ab] using congrArg Matrix.toRows₁ e2, by simpa [BbImpl] using congrArg Matrix.toRows₂ e2⟩

theorem frameIdentity_19 (frameInProof : Matrix (Fin G ⊕ Fin G) (Fin G ⊕ Fin G) ℂ) (T Δ : Matrix (Fin G) (Fin G) ℂ) (t : ℂ) :
    BbImpl frameInProof (T + t • Δ) = BbImpl frameInProof T + t • normLeN frameInProof Δ := by
  have e : Matrix.fromRows (T + t • Δ) (1 : Matrix (Fin G) (Fin G) ℂ) =
      Matrix.fromRows T 1 + t • Matrix.fromRows Δ 0 := by
    ext a j
    rcases a with a | a <;> simp
  simp only [BbImpl, normLeN, e, Matrix.mul_add, Matrix.mul_smul]
  ext i j
  simp

theorem frameIdentity_17 (frameInProof : Matrix (Fin G ⊕ Fin G) (Fin G ⊕ Fin G) ℂ) (T Δ : Matrix (Fin G) (Fin G) ℂ) (t : ℂ) :
    Ab frameInProof (T + t • Δ) = Ab frameInProof T + t • (frameInProof⁻¹ ⬝ₘ Matrix.fromRows Δ 0).toRows₁ := by
  have e : Matrix.fromRows (T + t • Δ) (1 : Matrix (Fin G) (Fin G) ℂ) =
      Matrix.fromRows T 1 + t • Matrix.fromRows Δ 0 := by
    ext a j
    rcases a with a | a <;> simp
  simp only [Ab, e, Matrix.mul_add, Matrix.mul_smul]
  ext i j
  simp

theorem hasDerivAtGtMul_4 {h : ℂ → ℂ} (hc : ContinuousAt h 0) : HasDerivAt (fun t => t * h t) (h 0) 0 := by
  rw [hasDerivAt_iff_tendsto_slope]
  have e : ∀ t ∈ ({0}ᶜ : Set ℂ), slope (fun t => t * h t) 0 t = h t := by
    intro t ht
    rw [slope_def_field]
    simp only [zero_mul, sub_zero]
    field_simp [show t ≠ 0 from ht]
  exact (tendsto_nhdsWithin_of_tendsto_nhds hc).congr' (eventually_nhdsWithin_of_forall fun t ht => (e t ht).symm)

open MvPolynomial in
def matrixMvPolynomial_3 (frameInProof : Matrix (Fin G ⊕ Fin G) (Fin G ⊕ Fin G) ℂ) :
    Matrix (Fin G ⊕ Fin G) (Fin G) (MvPolynomial (Fin G × Fin G) ℂ) :=
  (frameInProof⁻¹.map C) ⬝ₘ Matrix.fromRows (Matrix.of fun i j => (X (i, j) : MvPolynomial (Fin G × Fin G) ℂ)) 1

def matrixMvPolynomial_6 (frameInProof : Matrix (Fin G ⊕ Fin G) (Fin G ⊕ Fin G) ℂ) : Matrix (Fin G) (Fin G) (MvPolynomial (Fin G × Fin G) ℂ) :=
  (matrixMvPolynomial_3 frameInProof).toRows₂ * ((matrixMvPolynomial_3 frameInProof).toRows₁).adjugate

def mvPolynomialInProof_124 (T : Matrix (Fin G) (Fin G) ℂ) : MvPolynomial (Fin G × Fin G) ℂ →+* ℂ := MvPolynomial.eval fun p => T p.1 p.2

theorem frameIdentity_14 (frameInProof : Matrix (Fin G ⊕ Fin G) (Fin G ⊕ Fin G) ℂ) (T : Matrix (Fin G) (Fin G) ℂ) :
    (matrixMvPolynomial_3 frameInProof).map (mvPolynomialInProof_124 T) = frameInProof⁻¹ ⬝ₘ Matrix.fromRows T 1 := by
  ext a j
  simp only [matrixMvPolynomial_3, Matrix.map_apply, Matrix.mul_apply]
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul]
  rcases k with k | k <;> simp [mvPolynomialInProof_124, Matrix.one_apply, apply_ite]
  all_goals (split_ifs <;> simp_all)

theorem frameIdentity_20 (frameInProof : Matrix (Fin G ⊕ Fin G) (Fin G ⊕ Fin G) ℂ) (T : Matrix (Fin G) (Fin G) ℂ) :
    (matrixMvPolynomial_6 frameInProof).map (mvPolynomialInProof_124 T) = BbImpl frameInProof T * (Ab frameInProof T).adjugate := by
  have h1 : ((matrixMvPolynomial_3 frameInProof).toRows₁).map (mvPolynomialInProof_124 T) = Ab frameInProof T := by
    rw [Ab, ← frameIdentity_14]; rfl
  have h2 : ((matrixMvPolynomial_3 frameInProof).toRows₂).map (mvPolynomialInProof_124 T) = BbImpl frameInProof T := by
    rw [BbImpl, ← frameIdentity_14]; rfl
  rw [matrixMvPolynomial_6, Matrix.map_mul, ← h1, ← h2]
  congr 1
  exact (RingHom.map_adjugate (mvPolynomialInProof_124 T) _)

theorem matrixIdentity_1012 (φ : Matrix (Fin G) (Fin G) ℂ →ₗ[ℂ] ℂ) (M : Matrix (Fin G) (Fin G) ℂ) :
    φ M = ∑ i, ∑ j, M i j * φ (Matrix.single i j 1) := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single M]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← smul_eq_mul, ← map_smul, Matrix.smul_single, smul_eq_mul, mul_one]

def valuationSubringInProof (frameInProof : Matrix (Fin G ⊕ Fin G) (Fin G ⊕ Fin G) ℂ) (φ : Matrix (Fin G) (Fin G) ℂ →ₗ[ℂ] ℂ) :
    MvPolynomial (Fin G × Fin G) ℂ :=
  ∑ i, ∑ j, matrixMvPolynomial_6 frameInProof i j * MvPolynomial.C (φ (Matrix.single i j 1))

theorem mvPolynomialEqFrame_2 (frameInProof : Matrix (Fin G ⊕ Fin G) (Fin G ⊕ Fin G) ℂ) (φ : Matrix (Fin G) (Fin G) ℂ →ₗ[ℂ] ℂ)
    (T : Matrix (Fin G) (Fin G) ℂ) : mvPolynomialInProof_124 T (valuationSubringInProof frameInProof φ) = φ (BbImpl frameInProof T * (Ab frameInProof T).adjugate) := by
  rw [matrixIdentity_1012 φ, ← frameIdentity_20]
  simp only [valuationSubringInProof, map_sum, map_mul, Matrix.map_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp [mvPolynomialInProof_124]

theorem mulIdentity_497 (frameInProof : Matrix (Fin G ⊕ Fin G) (Fin G ⊕ Fin G) ℂ) (Δ Δ' : Matrix (Fin G) (Fin G) ℂ) :
    normLeN frameInProof (Δ - Δ') = normLeN frameInProof Δ - normLeN frameInProof Δ' := by
  have e : Matrix.fromRows (Δ - Δ') (0 : Matrix (Fin G) (Fin G) ℂ) = Matrix.fromRows Δ 0 - Matrix.fromRows Δ' 0 := by
    ext a j
    rcases a with a | a <;> simp
  simp only [normLeN, e, Matrix.mul_sub]
  ext i j
  simp

theorem frameIdentity_12 (frameInProof : Matrix (Fin G ⊕ Fin G) (Fin G ⊕ Fin G) ℂ) (X : Matrix (Fin G) (Fin G) ℂ) (i j : Fin G) :
    normLeN frameInProof X i j = ∑ k, frameInProof⁻¹ (Sum.inr i) (Sum.inl k) * X k j := by
  simp [normLeN, Matrix.mul_apply, Fintype.sum_sum_type]

theorem mulEqSub_6 {A k : Matrix (Fin G) (Fin G) ℂ} (h : A * k = 1) : k * A = 1 := by
  have hu : IsUnit A.det := by
    have := congrArg Matrix.det h
    rw [Matrix.det_mul, Matrix.det_one] at this
    exact isUnit_iff_ne_zero.2 (left_ne_zero_of_mul_eq_one this)
  rw [← Matrix.inv_eq_right_inv h]
  exact Matrix.nonsing_inv_mul _ hu

theorem continuousGtFrame (frameInProof : Matrix (Fin G ⊕ Fin G) (Fin G ⊕ Fin G) ℂ) : Continuous fun X : Matrix (Fin G) (Fin G) ℂ => Ab frameInProof X := by
  refine continuous_pi fun a => continuous_pi fun b => ?_
  simp only [Ab, Matrix.toRows₁, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.fromRows_apply_inl,
    Matrix.fromRows_apply_inr]
  fun_prop

theorem vMembership_22 {m : ℕ} (frameInProof : Matrix (Fin G ⊕ Fin G) (Fin G ⊕ Fin G) ℂ) (hLinearIndependentGt : frameInProof.det ≠ 0)
    (T₀ : Matrix (Fin G) (Fin G) ℂ) (hcol : ∀ a j, frameInProof a (Sum.inl j) = Matrix.fromRows T₀ 1 a j)
    {D' : Set (Fin m → ℂ)} (hD' : IsOpen D') (h0 : (0 : Fin m → ℂ) ∈ D')
    (Φ : (Fin m → ℂ) → Matrix (Fin G) (Fin G) ℂ) (Ξ : Fin m → Matrix (Fin G) (Fin G) ℂ)
    (powerSeriesCoeff_13 : LinearIndependent ℂ Ξ) (han : ∀ i j, AnalyticOnNhd ℂ (fun w => Φ w i j) D') (mvPowerSeriesConstantCoeff_4 : Φ 0 = T₀)
    (logHeightLeNum : ∀ c ∈ D', ∃ k : Matrix (Fin G) (Fin G) ℂ, k.det ≠ 0 ∧
      Matrix.fromRows (Φ c) 1 ⬝ₘ k = frameInProof ⬝ₘ Matrix.fromRows 1 (∑ i, c i • Ξ i))
    (V : Set (Matrix (Fin G) (Fin G) ℂ))
    (hV : ∀ Δ, Δ ∈ V ↔ ∃ y, Δ = Matrix.of (fderiv ℂ (fun w i j => Φ w i j) 0 y)) :
    ∃ 𝒬 : Set (MvPolynomial (Fin G × Fin G) ℂ),
      (∀ P ∈ 𝒬, ∀ T ∈ Φ '' D', MvPolynomial.eval (fun p => T p.1 p.2) P = 0) ∧
      ∀ Δ, (∀ P ∈ 𝒬, deriv (fun t : ℂ => MvPolynomial.eval (fun p => (T₀ + t • Δ) p.1 p.2) P) 0 = 0) → Δ ∈ V := by
  classical
  refine ⟨{P | ∃ φ : Matrix (Fin G) (Fin G) ℂ →ₗ[ℂ] ℂ, (∀ i, φ (Ξ i) = 0) ∧ P = valuationSubringInProof frameInProof φ}, ?_, ?_⟩
  · rintro P ⟨φ, hφ, rfl⟩ T ⟨c, hc, rfl⟩
    change mvPolynomialInProof_124 (Φ c) (valuationSubringInProof frameInProof φ) = 0
    rw [mvPolynomialEqFrame_2]
    obtain ⟨k, -, hk⟩ := logHeightLeNum c hc
    obtain ⟨h1, h2⟩ := centerInvariant frameInProof hLinearIndependentGt (Φ c) k _ hk
    have h3 : k * Ab frameInProof (Φ c) = 1 := mulEqSub_6 h1
    have e : BbImpl frameInProof (Φ c) * (Ab frameInProof (Φ c)).adjugate = (Ab frameInProof (Φ c)).det • ∑ i, c i • Ξ i := by
      calc BbImpl frameInProof (Φ c) * (Ab frameInProof (Φ c)).adjugate
          = BbImpl frameInProof (Φ c) * (k * Ab frameInProof (Φ c)) * (Ab frameInProof (Φ c)).adjugate := by rw [h3, Matrix.mul_one]
        _ = (BbImpl frameInProof (Φ c) * k) * (Ab frameInProof (Φ c) * (Ab frameInProof (Φ c)).adjugate) := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [h2, Matrix.mul_adjugate, Matrix.mul_smul, Matrix.mul_one]
    rw [e, map_smul, map_sum]
    simp [hφ]
  · intro Δ hΔ
    obtain ⟨mvPolynomialInProof, -, hk0Impl⟩ := logHeightLeNum 0 h0
    rw [mvPowerSeriesConstantCoeff_4] at hk0Impl
    obtain ⟨hA0Impl, hB0⟩ := centerInvariant frameInProof hLinearIndependentGt T₀ mvPolynomialInProof _ hk0Impl
    simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero] at hB0
    have hMvPolynomialIdentity_108 : mvPolynomialInProof * Ab frameInProof T₀ = 1 := mulEqSub_6 hA0Impl
    have hB0' : BbImpl frameInProof T₀ = 0 := by
      calc BbImpl frameInProof T₀ = BbImpl frameInProof T₀ * (mvPolynomialInProof * Ab frameInProof T₀) := by rw [hMvPolynomialIdentity_108, Matrix.mul_one]
        _ = (BbImpl frameInProof T₀ * mvPolynomialInProof) * Ab frameInProof T₀ := by rw [Matrix.mul_assoc]
        _ = 0 := by rw [hB0, Matrix.zero_mul]
    have gam_3 : (Ab frameInProof T₀).det ≠ 0 := by
      have := congrArg Matrix.det hA0Impl
      rw [Matrix.det_mul, Matrix.det_one] at this
      exact left_ne_zero_of_mul_eq_one this
    have hContinuousEqBy_8 : ∀ X : Matrix (Fin G) (Fin G) ℂ, Continuous fun t : ℂ => Ab frameInProof (T₀ + t • X) := by
      intro X
      simp only [frameIdentity_17]
      exact continuous_const.add (continuous_id.smul continuous_const)
    have hderImpl : ∀ φ : Matrix (Fin G) (Fin G) ℂ →ₗ[ℂ] ℂ,
        deriv (fun t : ℂ => mvPolynomialInProof_124 (T₀ + t • Δ) (valuationSubringInProof frameInProof φ)) 0 = φ (normLeN frameInProof Δ * (Ab frameInProof T₀).adjugate) := by
      intro φ
      have e : ∀ t : ℂ, mvPolynomialInProof_124 (T₀ + t • Δ) (valuationSubringInProof frameInProof φ) = t * φ (normLeN frameInProof Δ * (Ab frameInProof (T₀ + t • Δ)).adjugate) := by
        intro t
        rw [mvPolynomialEqFrame_2, frameIdentity_19, hB0', zero_add, Matrix.smul_mul, map_smul, smul_eq_mul]
      simp only [e]
      have hc : ContinuousAt (fun t : ℂ => φ (normLeN frameInProof Δ * (Ab frameInProof (T₀ + t • Δ)).adjugate)) 0 :=
        ((LinearMap.continuous_of_finiteDimensional φ).comp
          (continuous_const.matrix_mul (hContinuousEqBy_8 Δ).matrix_adjugate)).continuousAt
      have k := hasDerivAtGtMul_4 hc
      simp only [zero_smul, add_zero] at k
      exact k.deriv
    have htan : ∀ y : Fin m → ℂ, normLeN frameInProof (Matrix.of (fderiv ℂ (fun w i j => Φ w i j) 0 y)) =
        (∑ i, y i • Ξ i) * Ab frameInProof T₀ := by
      intro y
      have hdiff : DifferentiableAt ℂ (fun w i j => Φ w i j) 0 :=
        differentiableAt_pi.2 fun i => differentiableAt_pi.2 fun j => (han i j 0 h0).differentiableAt
      have hLogBound_36 : HasDerivAt (fun s : ℂ => fun i j => Φ (s • y) i j) (fderiv ℂ (fun w i j => Φ w i j) 0 y) 0 := by
        have k1Impl : HasDerivAt (fun s : ℂ => s • y) ((1 : ℂ) • y) 0 := (hasDerivAt_id (0 : ℂ)).smul_const y
        rw [one_smul] at k1Impl
        have k2Impl : HasFDerivAt (fun w i j => Φ w i j) (fderiv ℂ (fun w i j => Φ w i j) 0) ((0 : ℂ) • y) := by
          rw [zero_smul]
          exact hdiff.hasFDerivAt
        exact k2Impl.comp_hasDerivAt (0 : ℂ) k1Impl
      have logHeightLeFinrank : ∀ᶠ s in 𝓝 (0 : ℂ), s • y ∈ D' := by
        have : Continuous fun s : ℂ => s • y := continuous_id.smul continuous_const
        exact this.continuousAt.preimage_mem_nhds (by rw [zero_smul]; exact hD'.mem_nhds h0)
      ext i j
      have hL : HasDerivAt (fun s : ℂ => ∑ k, frameInProof⁻¹ (Sum.inr i) (Sum.inl k) * (Φ (s • y) k j - T₀ k j))
          (normLeN frameInProof (Matrix.of (fderiv ℂ (fun w i j => Φ w i j) 0 y)) i j) 0 := by
        rw [frameIdentity_12]
        refine HasDerivAt.fun_sum fun k _ => ?_
        have := ((hasDerivAt_pi.1 ((hasDerivAt_pi.1 hLogBound_36) k)) j).sub_const (T₀ k j)
        simpa using this.const_mul (frameInProof⁻¹ (Sum.inr i) (Sum.inl k))
      have houseCoeff : ContinuousAt (fun s : ℂ => ((∑ i, y i • Ξ i) * Ab frameInProof (Φ (s • y))) i j) 0 := by
        have coeffInProof_58 : ContinuousAt (fun s : ℂ => Φ (s • y)) 0 :=
          continuousAt_pi.2 fun a => continuousAt_pi.2 fun b =>
            ((hasDerivAt_pi.1 ((hasDerivAt_pi.1 hLogBound_36) a)) b).continuousAt
        have h1 : ContinuousAt (fun s : ℂ => Ab frameInProof (Φ (s • y))) 0 :=
          (continuousGtFrame frameInProof).continuousAt.comp (f := fun s : ℂ => Φ (s • y)) coeffInProof_58
        have h2 : Continuous fun M : Matrix (Fin G) (Fin G) ℂ => (∑ i, y i • Ξ i) * M :=
          continuous_const.matrix_mul continuous_id
        have : ContinuousAt (fun s : ℂ => (∑ i, y i • Ξ i) * Ab frameInProof (Φ (s • y))) 0 :=
          h2.continuousAt.comp (f := fun s : ℂ => Ab frameInProof (Φ (s • y))) h1
        exact (continuousAt_pi.1 (continuousAt_pi.1 this i)) j
      have hR := hasDerivAtGtMul_4 houseCoeff
      have hEqImpl : (fun s : ℂ => ∑ k, frameInProof⁻¹ (Sum.inr i) (Sum.inl k) * (Φ (s • y) k j - T₀ k j)) =ᶠ[𝓝 0]
          fun s => s * ((∑ i, y i • Ξ i) * Ab frameInProof (Φ (s • y))) i j := by
        filter_upwards [logHeightLeFinrank] with s hs
        obtain ⟨k, -, hk⟩ := logHeightLeNum (s • y) hs
        obtain ⟨h1, h2⟩ := centerInvariant frameInProof hLinearIndependentGt (Φ (s • y)) k _ hk
        have h3 : k * Ab frameInProof (Φ (s • y)) = 1 := mulEqSub_6 h1
        have hB : BbImpl frameInProof (Φ (s • y)) = s • ((∑ i, y i • Ξ i) * Ab frameInProof (Φ (s • y))) := by
          calc BbImpl frameInProof (Φ (s • y)) = BbImpl frameInProof (Φ (s • y)) * (k * Ab frameInProof (Φ (s • y))) := by rw [h3, Matrix.mul_one]
            _ = (BbImpl frameInProof (Φ (s • y)) * k) * Ab frameInProof (Φ (s • y)) := by rw [Matrix.mul_assoc]
            _ = _ := by
              rw [h2]
              simp only [Pi.smul_apply, smul_eq_mul, ← smul_smul, ← Finset.smul_sum, Matrix.smul_mul]
        have hB2 : BbImpl frameInProof (Φ (s • y)) = normLeN frameInProof (Φ (s • y) - T₀) := by
          have := frameIdentity_19 frameInProof T₀ (Φ (s • y) - T₀) 1
          rw [one_smul, add_sub_cancel, hB0', zero_add, one_smul] at this
          exact this
        have := congrFun (congrFun (hB2.symm.trans hB) i) j
        rw [frameIdentity_12] at this
        simpa [Matrix.smul_apply, smul_eq_mul] using this
      have k1Impl := hL.congr_of_eventuallyEq hEqImpl.symm
      rw [k1Impl.unique hR]
      simp [mvPowerSeriesConstantCoeff_4]
    set S : Submodule ℂ (Matrix (Fin G) (Fin G) ℂ) := Submodule.span ℂ (Set.range Ξ) with hS
    set ψ : Matrix (Fin G) (Fin G) ℂ → Matrix (Fin G) (Fin G) ℂ := fun X => normLeN frameInProof X * (Ab frameInProof T₀).adjugate with hψ
    set L : (Fin m → ℂ) →ₗ[ℂ] Matrix (Fin G) (Fin G) ℂ := Fintype.linearCombination ℂ Ξ with hDifferentiableOnStrictBound
    have hL : ∀ c, L c = ∑ i, c i • Ξ i := fun c => Fintype.linearCombination_apply ℂ Ξ c
    have hInjectiveEqBy_4 : LinearMap.ker L = ⊥ := by
      rw [LinearMap.ker_eq_bot']
      intro c hc
      rw [hL] at hc
      funext i
      exact Fintype.linearIndependent_iff.1 powerSeriesCoeff_13 c hc i
    obtain ⟨π, hπ⟩ := LinearMap.exists_leftInverse_of_injective L hInjectiveEqBy_4
    have hSpanEqBy : ∀ c, π (L c) = c := fun c => by simpa using LinearMap.congr_fun hπ c
    have hPolynomialDistinct_3 : ψ Δ ∈ S := by
      by_contra hn
      have hvImpl : ψ Δ - L (π (ψ Δ)) ≠ 0 := by
        intro e
        apply hn
        rw [sub_eq_zero] at e
        rw [e, hL]
        exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
      obtain ⟨i, j, hij⟩ : ∃ i j, (ψ Δ - L (π (ψ Δ))) i j ≠ 0 := by
        by_contra hc
        push_neg at hc
        exact hvImpl (Matrix.ext hc)
      let φ : Matrix (Fin G) (Fin G) ℂ →ₗ[ℂ] ℂ :=
        { toFun := fun M => (M - L (π M)) i j
          map_add' := by intro x y; simp only [map_add, Matrix.sub_apply, Matrix.add_apply]; ring
          map_smul' := by intro c x; simp only [map_smul, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
            RingHom.id_apply]; ring }
      have hToRows : ∀ k, φ (Ξ k) = 0 := by
        intro k
        have e : Ξ k = L (Pi.single k 1) := by
          rw [hL]
          simp [Pi.single_apply]
        simp only [φ, LinearMap.coe_mk, AddHom.coe_mk]
        rw [e, hSpanEqBy, sub_self, Matrix.zero_apply]
      have k := hΔ (valuationSubringInProof frameInProof φ) ⟨φ, hToRows, rfl⟩
      change deriv (fun t : ℂ => mvPolynomialInProof_124 (T₀ + t • Δ) (valuationSubringInProof frameInProof φ)) 0 = 0 at k
      rw [hderImpl] at k
      exact hij k
    obtain ⟨y', hy'⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hPolynomialDistinct_3
    set y : Fin m → ℂ := ((Ab frameInProof T₀).det)⁻¹ • y' with hy
    have hMatrixIdentity_18 : ψ (Matrix.of (fderiv ℂ (fun w i j => Φ w i j) 0 y)) = ψ Δ := by
      have hBaseChangeEqAdd : ∑ i, y' i • Ξ i = normLeN frameInProof Δ * (Ab frameInProof T₀).adjugate := hy'
      simp only [hψ]
      rw [htan, Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.mul_smul, Matrix.mul_one, ← hBaseChangeEqAdd, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [hy, Pi.smul_apply, smul_eq_mul, smul_smul]
      rw [← mul_assoc, mul_inv_cancel₀ gam_3, one_mul]
    have hinj : ∀ X X', ψ X = ψ X' → X = X' := by
      intro X X' h
      have hadj : IsUnit (Ab frameInProof T₀).adjugate.det := by
        rw [Matrix.det_adjugate]
        exact isUnit_iff_ne_zero.2 (pow_ne_zero _ gam_3)
      have h2 : normLeN frameInProof X = normLeN frameInProof X' := by
        have k := congrArg (· * ((Ab frameInProof T₀).adjugate)⁻¹) h
        simpa [hψ, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hadj] using k
      have h3 : normLeN frameInProof (X - X') = 0 := by rw [mulIdentity_497, h2, sub_self]
      exact sub_eq_zero.1 (valueEqZero_956 frameInProof hLinearIndependentGt T₀ hcol _ h3)
    rw [hV]
    exact ⟨y, (hinj _ _ hMatrixIdentity_18).symm⟩


end OptimalSubvarieties.InstHMulOfFintypeOfMulOfAddCommTheory
