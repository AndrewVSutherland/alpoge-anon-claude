import P.PureShimuraVarieties.GaloisActionOnPoints.GrindMatchScalars

set_option autoImplicit false
noncomputable section
namespace PureShimura.N.MatchScalarsInterMemTheory
open Matrix Complex Filter Topology PureShimura.Dt SymplecticEmbeddingZilberPink.B PureShimura.N.AddEqOfEqSubTransposePowTheory
variable {D : Dt}

theorem mulEqComapIdentity {y : MatrixMvPolynomialCondition D.n ℝ} (h : y ∈ D.X) {ξ : MatrixMvPolynomialCondition D.n ℂ} (e : D.pm y *ᵥ ξ = ξ) :
    D.e2 ξ * D.pm y = D.pm y ∧ D.e2 ξ *ᵥ comapIdentity y = comapIdentity y + I • ξ := by
  have a : ad D.L ℂ ξ * D.pm y = 0 := idealSpanEqZero_2 (expIdentity h) e
  have b : ad D.L ℂ ξ *ᵥ comapIdentity y = I • ξ := by rw [mulVecDotProductEq, mulVecMulVecSmulMulVecEq_2 (expIdentity h) e, neg_smul, neg_neg]
  constructor
  · rw [e2, add_mul, add_mul, one_mul, smul_mul_assoc, pow_two, mul_assoc, a, mul_zero, smul_zero, add_zero, add_zero]
  · rw [e2, add_mulVec, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, b, mulVec_smul, valueEqZero_5, smul_zero,
      smul_zero, add_zero]

variable (y₀ y₁ : MatrixMvPolynomialCondition D.n ℝ)
def prodMemF (g : FlipCondition D.n ℂ) : FlipCondition D.n ℂ := (isKillingDistinct D.L ℂ)⁻¹ * gᵀ * isKillingDistinct D.L ℂ
def M (g : FlipCondition D.n ℂ) : FlipCondition D.n ℂ := D.pm y₁ * prodMemF g * D.pm y₀ + (1 - D.pm y₁) * (1 - D.pm y₀)
def Φ (g : FlipCondition D.n ℂ) : MatrixMvPolynomialCondition D.n ℂ := I • ((M y₀ y₁ g)⁻¹ *ᵥ ((D.pm y₁ * prodMemF g) *ᵥ comapIdentity y₀))
theorem condInrFilterGt : (isKillingDistinct D.L ℂ)⁻¹ * isKillingDistinct D.L ℂ = 1 := nonsing_inv_mul _ (detNeZero (R := ℂ) D.mem).isUnit
theorem affineHeightEqLogHeight : prodMemF (1 : FlipCondition D.n ℂ) = 1 := by rw [prodMemF, transpose_one, mul_one, condInrFilterGt]
theorem differentiableAtGtIntegral {g : FlipCondition D.n ℂ} (a : IsUnitCondition D g) : g * prodMemF g = 1 := mul_eq_one_comm.1 (by
  rw [prodMemF, mul_assoc, mul_assoc, ← mul_assoc gᵀ, mulIdentity_149 a, condInrFilterGt])
theorem ht (t : ℂ) (Z : MatrixMvPolynomialCondition D.n ℂ) : prodMemF (1 + t • ad D.L ℂ Z) = 1 - t • ad D.L ℂ Z := by
  rw [prodMemF, transpose_add, transpose_one, transpose_smul, mul_assoc, add_mul, one_mul, smul_mul_assoc,
    eq_neg_of_add_eq_zero_left (addEqZero Z), mul_add, mul_smul_comm, mul_neg, ← mul_assoc, condInrFilterGt, one_mul, smul_neg,
    sub_eq_add_neg]
theorem decreasingByInProof (x : submoduleInProof_4 D.n) : submonoidInProof_3 (subalgebraInProof_14 x) fun g : submoduleInProof_4 D.n => D.pm y₁ * prodMemF g :=
  (submonoidInProof_3.const _).mul (((submonoidInProof_3.const _).mul (submonoidInProof_3.algebraicIndependentEqZero (A := fun g : submoduleInProof_4 D.n => g) fun i j =>
    SymplecticEmbeddingZilberPink.MapContinuousIsBoundedSMulTheory.existsNeZeroInjective (Φ := fun g : submoduleInProof_4 D.n => g) analyticAt_id i j)).mul (submonoidInProof_3.const _))
theorem elimInProof_8 (x : submoduleInProof_4 D.n) : submonoidInProof_3 (subalgebraInProof_14 x) fun g : submoduleInProof_4 D.n => M y₀ y₁ g := ((decreasingByInProof y₁ x).mul (submonoidInProof_3.const _)).add (submonoidInProof_3.const _)
variable {y₀ y₁}
theorem matrixInProof_63 {x : submoduleInProof_4 D.n} (d : (M y₀ y₁ x).det ≠ 0) : submonoidInProof_3 (subalgebraInProof_14 x) fun g : submoduleInProof_4 D.n => (M y₀ y₁ g)⁻¹ :=
  fun i j => SymplecticEmbeddingZilberPink.MapContinuousIsBoundedSMulTheory.analyticAtGt_9 (F := fun g : submoduleInProof_4 D.n => M y₀ y₁ g) (elimInProof_8 y₀ y₁ x) d i j
theorem analyticAtInProof_2 {x : submoduleInProof_4 D.n} (d : (M y₀ y₁ x).det ≠ 0) : AnalyticAt ℂ (E := submoduleInProof_4 D.n) (Φ y₀ y₁) x :=
  subalgebraIffAnalyticAt.1 (((matrixInProof_63 d).valuationStrictBound ((decreasingByInProof y₁ x).valuationStrictBound (ElimSubmonoidCondition.const _))).smul I)

variable (h₀ : y₀ ∈ D.X)
include h₀
theorem M1Impl : M y₀ y₀ 1 = 1 := by
  have s₀ : D.pm y₀ * D.pm y₀ = D.pm y₀ := idealSpanIdentity_2 (expIdentity h₀)
  rw [M, affineHeightEqLogHeight]
  linear_combination (norm := noncomm_ring) s₀ + s₀
theorem addIdentity_521 (t : ℂ) (Z : MatrixMvPolynomialCondition D.n ℂ) :
    Φ y₀ y₀ (1 + t • ad D.L ℂ Z) = 0 + t • (M y₀ y₀ (1 + t • ad D.L ℂ Z))⁻¹ *ᵥ D.pm y₀ *ᵥ Z := by
  have p : D.pm y₀ * ad D.L ℂ (comapIdentity y₀) = -I • D.pm y₀ := idealSpanIdentity (expIdentity h₀)
  have p' : D.pm y₀ *ᵥ comapIdentity y₀ = 0 := idealSpanEqZero (valueEqZero_5 _)
  have := I_mul_I
  rw [Φ, ht, ← mulVec_mulVec, sub_mulVec, one_mulVec, smul_mulVec, mulVecDotProductEq Z, mulVec_sub, p', mulVec_smul, mulVec_neg,
    mulVec_mulVec Z, p, smul_mulVec, zero_sub, smul_neg, neg_neg, mulVec_smul, mulVec_smul]
  match_scalars
  grind
theorem fderivInProof_4 (Z : MatrixMvPolynomialCondition D.n ℂ) : fderiv ℂ (E := submoduleInProof_4 D.n) (Φ y₀ y₀) (1 : FlipCondition D.n ℂ) (ad D.L ℂ Z) = D.pm y₀ *ᵥ Z := by
  have d : (M y₀ y₀ 1).det ≠ 0 := by rw [M1Impl h₀, det_one]; exact one_ne_zero
  have l : ∀ A B : submoduleInProof_4 D.n, (M y₀ y₀ A).det ≠ 0 →
      DifferentiableAt ℂ (fun t : ℂ => (M y₀ y₀ (A + t • B))⁻¹ *ᵥ D.pm y₀ *ᵥ Z) 0 := fun A B d =>
    DifferentiableAt.comp 0 (g := fun g : submoduleInProof_4 D.n => (M y₀ y₀ g)⁻¹ *ᵥ D.pm y₀ *ᵥ Z) (f := fun t : ℂ => A + t • B) (by
      rw [zero_smul, add_zero]
      exact (subalgebraIffAnalyticAt.1 ((matrixInProof_63 d).valuationStrictBound (ElimSubmonoidCondition.const _))).differentiableAt) (by fun_prop)
  refine (fderivIdentity_3 (analyticAtInProof_2 d).differentiableAt (l (1 : FlipCondition D.n ℂ) (ad D.L ℂ Z) d) fun t => addIdentity_521 h₀ t Z).trans ?_
  change (M y₀ y₀ (1 + (0 : ℂ) • ad D.L ℂ Z))⁻¹ *ᵥ D.pm y₀ *ᵥ Z = _
  rw [zero_smul, add_zero, M1Impl h₀, inv_one, one_mulVec]
theorem centerInvariant (h₁ : y₁ ∈ D.X) {g : FlipCondition D.n ℂ} (d : (M y₀ y₁ g).det ≠ 0) :
    D.pm y₀ *ᵥ Φ y₀ y₁ g = Φ y₀ y₁ g ∧ D.pm y₁ *ᵥ prodMemF g *ᵥ (comapIdentity y₀ + I • Φ y₀ y₁ g) = 0 := by
  have s₀ : D.pm y₀ * D.pm y₀ = D.pm y₀ := idealSpanIdentity_2 (expIdentity h₀)
  have s₁ : D.pm y₁ * D.pm y₁ = D.pm y₁ := idealSpanIdentity_2 (expIdentity h₁)
  have e : M y₀ y₁ g *ᵥ Φ y₀ y₁ g = I • D.pm y₁ *ᵥ prodMemF g *ᵥ comapIdentity y₀ := by
    rw [Φ, mulVec_smul, mulVec_mulVec, mul_nonsing_inv _ d.isUnit, one_mulVec, mulVec_mulVec]
  have c : M y₀ y₁ g * D.pm y₀ = D.pm y₁ * M y₀ y₁ g := by
    rw [M]
    linear_combination (norm := noncomm_ring) (D.pm y₁ * prodMemF g - (1 - D.pm y₁)) * s₀ - s₁ * (prodMemF g * D.pm y₀ - (1 - D.pm y₀))
  have a : D.pm y₀ *ᵥ Φ y₀ y₁ g = Φ y₀ y₁ g := sub_eq_zero.1 (eq_zero_of_mulVec_eq_zero d (by
    rw [mulVec_sub, mulVec_mulVec, c, ← mulVec_mulVec, e, mulVec_smul, mulVec_mulVec, s₁, sub_self]))
  refine ⟨a, ?_⟩
  rw [M, add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, sub_mulVec 1 (D.pm y₀), a, one_mulVec, sub_self,
    mulVec_zero, add_zero] at e
  rw [mulVec_add, mulVec_add, mulVec_smul, mulVec_smul, e, smul_smul, I_mul_I, neg_one_smul, add_neg_cancel]
theorem valuationStrictBound (auImpl : SubfieldCountableCondition) (h₁ : y₁ ∈ D.X) {g : FlipCondition D.n ℂ} (d : (M y₀ y₁ g).det ≠ 0) (a : IsUnitCondition D g) {y : MatrixMvPolynomialCondition D.n ℝ}
    (t : D.subringInProof_7 (Φ y₀ y₁ g) y₀ y) : ComapIdentitySubmoduleCondition D g y₁ y := by
  obtain ⟨k1Impl, k2Impl⟩ := centerInvariant h₀ h₁ d
  obtain ⟨m1, prodEqMul⟩ := mulEqComapIdentity h₀ k1Impl
  obtain ⟨-, n, -, c⟩ := (auImpl D).2.2 y₀ h₀
  have b := mulAssocMulNonsingInvCancelLeft (mulEqLie a (differentiableAtGtIntegral a)) ((auImpl D).1 _ (n _ k1Impl))
  refine ((c _ _ b (expOfReal h₀ h₁ b (by rw [mul_assoc, mul_assoc, m1, ← mul_assoc]; exact d)
    (by rwa [← mulVec_mulVec, prodEqMul]))).2.1 g y a).2 ?_
  rw [← mul_assoc, differentiableAtGtIntegral a, one_mul]
  exact t

omit h₀
theorem fixedFieldMemIcc : IsProbabilityMeasureCondition := fun ch auImpl D y₀ h₀ y₁ h₁ => by
  obtain ⟨-, -, d1, op⟩ := ((ch D).1 y₀ h₀).2 y₁ h₁
  have d : (M y₀ y₁ 1).det ≠ 0 := by rwa [M, affineHeightEqLogHeight, mul_one]
  refine ⟨Φ y₀ y₁, analyticAtInProof_2 d, fun Z e => e ▸ fderivInProof_4 h₀ Z, fun O hO => ?_⟩
  have ev : ∀ᶠ g in 𝓝 (1 : FlipCondition D.n ℂ), (M y₀ y₁ g).det ≠ 0 :=
    (SymplecticEmbeddingZilberPink.MapContinuousIsBoundedSMulTheory.analyticOnNhdGtDet (F := fun g : submoduleInProof_4 D.n => M y₀ y₁ g) (elimInProof_8 y₀ y₁ (1 : FlipCondition D.n ℂ))).continuousAt.eventually_ne d
  have e1 : Φ y₀ y₁ 1 = D.co y₀ y₁ := by rw [Φ, M, affineHeightEqLogHeight, mul_one, co]
  have T : Tendsto (Φ y₀ y₁) (𝓝 1) (𝓝[{ξ | D.pm y₀ *ᵥ ξ = ξ}] D.co y₀ y₁) :=
    tendsto_nhdsWithin_iff.2 ⟨by rw [← e1]; exact (analyticAtInProof_2 d).continuousAt, ev.mono fun g d => (centerInvariant h₀ h₁ d).1⟩
  filter_upwards [ev, T (op _ (inter_mem hO self_mem_nhdsWithin))] with g d m a
  obtain ⟨y, ⟨o, hy⟩, e⟩ := m
  exact ⟨y, o, valuationStrictBound h₀ auImpl h₁ d a (e ▸ (((ch D).1 y₀ h₀).2 y hy).2.1), e⟩

end PureShimura.N.MatchScalarsInterMemTheory
