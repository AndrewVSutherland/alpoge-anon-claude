import P.PadicFrobeniusMethod.TorusFrobeniusComparison.DiagonalMapToLoc
import P.PadicFrobeniusMethod.EffectiveSizeLevels.AnalyticAtFderivCondition
import P.PadicFrobeniusMethod.LocalFrobeniusData.MvPolynomialTopCondition7
import P.PadicFrobeniusMethod.EffectiveSizeLevels.PrimeSubalgebraCondition
import P.PadicFrobeniusMethod.TorusFrobeniusComparison.TwoIsRegular
import P.PadicFrobeniusMethod.FrobeniusDeformations.MvPolynomialTop
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.EffectiveWitnesses.MvPolynomialCarrier_2]
set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicEtaleCharts.CommuteDiagonalDiagonalMapTheory
open Matrix PadicFrobenius PadicFrobenius.FrobeniusMatrices PadicFrobenius.K PadicFrobenius.X GMemOfEqOfMemTheory IsLocalRing
open Lie (IsUnitCondition)
open matrixInProof_3 (DenEqvCondition algebraicIndependentEqZero idealEqFinrank Over)
open ChevalleyGroups (G T)
open ChevalleyGroups.TwoValMulTheory (supLeMaxBoundMem)
variable {D : Dt} {𝒞 : D.BaseBaseIsAlgebraicYData} {p : ℕ} [Fact p.Prime] {e : padicAlgCl D 𝒞 p} {A : Type} [CommRing A] {L L' L'' M : ℕ} {a : MvPolynomialTotalDegreeCondition e L} {b : MvPolynomialTotalDegreeCondition e L'}
  {c : MvPolynomialTotalDegreeCondition e L''} {α β θ : FlipCondition D.n ℚ} {y : MatrixMvPolynomialCondition D.n ℝ} {E E' : subringInProof_4 e} {ξ : a.R →+* e.w.V}
theorem mvPolynomialTop_7 (k : ExponentiationCondition (naturalInProof_36 := (PureShimuraBounds.Y.mvPolynomialInProof_3 4)) (Sₜ := PureShimuraBounds.Y.EncArrTopEncData.top) submoduleSubmonoidEnd) (aut : ChevalleyGroups.MvPolynomialTopCondition_3) : ExponentiationCondition (naturalInProof_36 := (PureShimuraBounds.Y.mvPolynomialInProof_3 5)) (Sₜ := PureShimuraBounds.Y.EncArrTopEncData.top) MatrixLogIsOfFinAddOrderCondition := PureShimura.PadicFrobenius.X.ExponentiationCondition.up ( (k.depGt (mvPolynomialInProof_252 (naturalInProof_58 := PureShimuraBounds.Y.mvPolynomialInProof_3 3) (toLocInProof_3 := .top) (Q := fun H c _ => polynomialInProof_3 H c) fun _ _ _ σ =>
  (matrixGtPolynomial aut σ).instMaxInProof fun _ h => ⟨h.1, fun _ => h.2⟩)).mono fun _ ⟨κ, c, l, u⟩ => ⟨κ, c, isUnitFactorial_2 mvPolynomialIsHomogeneous l (GMemOfEqOfMemTheory.arithmeticEqMvPolynomial κ.pW), u⟩)
namespace MatrixLogIsOfFinAddOrderCondition
variable (κ : MatrixLogIsOfFinAddOrderCondition e)
include κ
end MatrixLogIsOfFinAddOrderCondition
theorem mvPolynomialTop_19 (k : ExponentiationCondition (naturalInProof_36 := (PureShimuraBounds.Y.mvPolynomialInProof_3 4)) (Sₜ := PureShimuraBounds.Y.EncArrTopEncData.top) submoduleSubmonoidEnd) (aut : ChevalleyGroups.MvPolynomialTopCondition_3) (lb : ChevalleyGroups.MvPolynomialTopCondition_67) (reg : ChevalleyGroups.MvPolynomialTopCondition_24) (minAnalyticAt : SpecialPointFrobenius.MvPolynomialTopCondition_56) : MvPolynomialTopCondition_81 := PureShimura.PadicFrobenius.SubgroupTopCondition.up ( ((mvPolynomialTop_7 k aut).depGt ((mvPolynomialInProof_252 lb).depGt
    ((mvPolynomialInProof_252 reg).depGt minAnalyticAt))).mono fun {D _ p _} e ⟨κ, ⟨_, l₁, lb⟩, ⟨_, l₂, reg⟩, minAnalyticAt⟩ M countableMvPolynomial a ha θ y E l ξ g hg o ⟨pp, fx, fr, dg, sp, oneMemPow, pm⟩ => by
  obtain ⟨M', -, c, hc, η, g₁, η', g₂, ζ, E', o₁, o₂, rfl, e₂, optionEquivLeftEqPolynomial⟩ := κ.isUnitGtElim countableMvPolynomial ha o pp fx
  obtain ⟨_, u₀, infinitePlaceInProof⟩ := κ.mulIdentity_5
  have v1 : ∀ i, e.H.wt i ≠ 0 → IsUnit (l i - 1) := fun i h => let ⟨j, z⟩ := valueEqZero_376 e.hH.1 h; oneMemPow j z ▸ sp i j (z ▸ h)
  have v2 : ∀ i, e.H.wt i ≠ 0 → IsUnit (e.ι (l i) - 1) := fun i h => by simpa using (v1 i h).map e.ι
  have auImpl := addMemIsUnitNonsingInvIff (isUnitOneSmul o₂) (inv_eq_right_inv g₁.mul_inv ▸ isAlgebraicValuation (isUnitOneSmul o₁))
  obtain ⟨t, ht, k, hk, e₃, e₄⟩ := subringEqDiagonal infinitePlaceInProof (isUnitFactorial_3 u₀ e.ι) (fun η h u g a k b f => by
    simpa using lb ℂ e.w.V (subringInProof_56 κ.elimBound l₁ (evalInProof e) fun w => (e.ι w).2) 1 (one_mem _) η h (fun i z _ => u i z) g a k b f) hg (aevalIdentity_7 auImpl ζ).1 v2
    (overEqLift o (by rw [Matrix.mul_assoc, Matrix.mul_assoc, ← κ.algebraMapLeMul expLeNorm expLeNorm o₁ o₂ optionEquivLeftEqPolynomial fx e₂ o, ← Matrix.mul_assoc g, dg, ← diagonal_map (map_zero _)]; rfl))
  have fg : ∀ t ∈ T e.H (⊤ : Subring ℂ), AddSubgroupMonoEqZeroOfNegEqZeroOf e.H e.μ (t * g) := fun t h => let ⟨_, z⟩ := ChevalleyGroups.tEqDiagonal h; mulEqSubmodule (z ▸ diagonalInProof _) ((matrixIff_15 e.tosubmoduleInProof_7).1
    (matrixInProof_416 e.tosubmoduleInProof_7 (a.fr _ _ _ o).2.1 ((adjoinIff y).symm ▸ fr) mvPowerSeriesIdentity_3 (c := 1) (by rw [one_smul, singleIdentity_4, Matrix.mul_one])))
  obtain ⟨z, rfl⟩ := minAnalyticAt _ c hc ζ (fun j => η' (a.t j) - η (a.t j)) (by
    have h₁ := congrArg ζ.mapMatrix (κ.matrixIdentityEqToP o₁)
    have h₂ := congrArg ζ.mapMatrix (κ.matrixIdentityEqToP o₂)
    simp only [map_mul, RingHom.mapMatrix_apply, Matrix.map_map, ← RingHom.coe_comp, e₂] at h₁ h₂
    have h := congrArg det (congrArg₂ (· - ·) h₂ h₁)
    simp only [← sub_mul, ← mul_sub, det_mul, transpose_map, ← transpose_sub, det_transpose] at h
    have u₁ := c.flipCondition.map ζ
    rw [RingHom.map_det] at u₁
    have u := (u₁.mul (isUnitSubmatrix MatrixLogIsOfFinAddOrderCondition.linearIndependentAdjoin (fun c => (abs_le.1 (finsuppLeN e.tosubmoduleInProof_7 c)).1) MatrixLogIsOfFinAddOrderCondition.prodIdentity_5
      (g' := g₂.1.map ζ) (fun i j h => Subtype.ext ((congrFun₂ e₃ i j).trans (fg t ht i j h))) (kerRange (matrixIffOver o₁) ζ)
      (((κ.mvPolynomialInProof_10 e.ι).1.lieInProof_4 hk).1.mul (g₁.isUnit.map ζ.mapMatrix)) v2 (by
        rw [← mul_assoc, e₄, mul_assoc, ← Matrix.map_mul, Units.inv_mul_cancel_right])))
    rw [RingHom.map_det]
    convert isUnit_of_mul_isUnit_left (h.symm ▸ u :) using 2
    ext; simp) fun j => ⟨0, by rw [map_zero, map_sub, ← RingHom.comp_apply, e₂, RingHom.comp_apply, sub_self]⟩
  obtain ⟨ρ, r⟩ := κ.matrixZMod
  have := κ.pW.2
  obtain ⟨natDegreeLeIffCoeffEqZeroCoeffEq, ε, hε, s, hs, e₅⟩ := diagonalEqMul infinitePlaceInProof u₀ κ.valuationBound (injectiveInProof_4 e.toLoc) r (fun t h u => (reg _ _ (subringInProof_56 κ.elimBound l₂ (.id _) fun _ => trivial)).1 t h
    fun i z _ => u i z) (aevalIdentity_7 auImpl z).1 v1 sp hk ((congrArg (· * k) (diagonal_map (map_zero _))).trans e₄)
  have hTMembership : s.map e.w.V.subtype * t ∈ T e.H ⊤ := mul_mem (tor (κ.mvPolynomialInProof_10 (evalInProof e)).2 (mapMatrixInProof_2 ((κ.mvPolynomialInProof_10 e.ι).1.lieInProof_4 (Λ := ⊤) (ChevalleyGroups.gMembership hs)) _) (by
    obtain ⟨_, rfl⟩ := ChevalleyGroups.tEqDiagonal hs
    rw [diagonal_map (map_zero _)]; exact cardPolynomialIdentity)) ht
  have e₆ : padicIntDistinct e ε = s.map e.w.V.subtype * t * g := by rw [mul_assoc, ← e₃, ← Matrix.map_mul, ← e₅]; rfl
  have hInjectiveEvalIdentity : AddSubgroupMonoEqZeroOfNegEqZeroOf e.H e.μ ε := fun i j h => injectiveEval (((congrFun₂ e₆ i j).trans (fg _ hTMembership i j h)).trans (map_zero _).symm)
  refine ⟨z.comp η, ε, _, hTMembership, rfl, κ.matrixFull hε, hInjectiveEvalIdentity, e₆, fun P hP => ?_⟩
  obtain ⟨d, cd, hθ⟩ := pp
  obtain ⟨Q, hQ⟩ := κ.existsSubmodulePhiReplace hc κ.pW κ.liftInProof z
  have cm := gInProof (mulNonsingInvCancelRightMulAssoc (mulEqOne_23 z) (κ.matrixNat hc κ.pW κ.liftInProof ha cd (mulOneMatrix hθ.1) o₁ hQ hP))
    (κ.matrixNat hc κ.pW κ.liftInProof ha cd hθ o₂ hQ ((xIdentity_39 e₂ : z.comp η' = z.comp η) ▸ hP))
  have e₇ : ε * (g₂.1.map z * g₁⁻¹.1.map z) = diagonal l * ε := Matrix.map_injective (injectiveInProof_4 e.toLoc) (by
    obtain ⟨_, rfl⟩ := ChevalleyGroups.tEqDiagonal hs
    simp only [← Matrix.map_mul (f := z), Matrix.map_mul (f := e.ι), e₅, diagonal_map (map_zero e.ι)]
    rw [← mul_assoc, commute_diagonal, mul_assoc, mul_assoc, e₄]; rfl)
  obtain ⟨g₀, a₀, rfl⟩ := κ.submoduleInProof_116 ha κ.pW κ.liftInProof hP
  have hDiagonalMap := lieSubmoduleIff κ.subInProof_6 hε
  have γ := κ.valuationLtOne κ.pW
  have sq := γ.mvPolynomialEq (p := p) (kerRange hInjectiveEvalIdentity e.toRingHomSubtype)
  have c₁ : CommuteIsHomogeneousCondition e.toRingHomSubtype (derivationSubmodule p e.H e.μ _ * g₀) (derivationSubmodule p e.H e.μ _ * (mvPolynomialPolynomial_2 p e.H e.μ (ε.map e.toRingHomSubtype) * g₀ * ε⁻¹)) ε := by
    rw [CommuteIsHomogeneousCondition, mul_assoc, nonsing_inv_mul_cancel_right _ _ (analyticAtGtDet hDiagonalMap), ← mul_assoc, ← sq, mul_assoc]
  have hInjectiveIffKerEqBot := addMemIsUnitNonsingInvIff (addMemIsUnitNonsingInvIff (γ.detDetMul κ.pW.1 (aevalIdentity_7 hDiagonalMap _) sq) a₀) (isAlgebraicValuation hDiagonalMap)
  generalize mvPolynomialPolynomial_2 p e.H e.μ _ * g₀ * ε⁻¹ = u at c₁ hInjectiveIffKerEqBot
  have e₈ : diagonal (e.toRingHomSubtype ∘ l) * u = u * diagonal l := gIdentity_3 (H := e.H) (μ := e.μ) κ.pW.1 (hDiagonalMap.1.1.mul_right_cancel (by
    have := gInProof cm c₁
    rw [e₇, CommuteIsHomogeneousCondition, Matrix.map_mul, mul_assoc _ _ (_ * g₀), ← c₁, diagonal_map (map_zero _)] at this
    rw [← mul_assoc, derivationSubmodule, commute_diagonal, ← derivationSubmodule, ← mul_assoc, mul_assoc _ _ ε, mul_assoc _ _ ε, this]
    simp only [mul_assoc]; rfl))
  refine ⟨u, ⟨hInjectiveIffKerEqBot.1, fun i j h => subalgebraIff.2 ?_⟩, c₁, e₈⟩
  obtain ⟨j', s₁, s₂⟩ := pm i
  have : e.H.wt j' = e.H.wt j := by_contra fun f => (sp _ _ f).ne_zero (sub_eq_zero.2 (mul_left_cancel₀ h (by
    simpa [s₁, mul_comm] using congrFun₂ e₈ i j)))
  have h₁ := e.hH.2.2 i
  rw [s₂, ← e.hH.2.2, this] at h₁
  rw [sub_dotProduct]; omega)
end PureShimura.PadicEtaleCharts.CommuteDiagonalDiagonalMapTheory
