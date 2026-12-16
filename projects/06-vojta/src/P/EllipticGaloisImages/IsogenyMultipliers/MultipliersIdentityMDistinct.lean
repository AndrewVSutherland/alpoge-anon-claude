module
public import P.EllipticGaloisImages.IsogenyMultipliers.MatrixZModIdentity2
public import P.EllipticGaloisImages.LatticeIsogenies.ZModIdentity
public import P.EllipticGaloisImages.IsogenyMultipliers.RangeMembership
public import P.EllipticGaloisImages.IsogenyMultipliers.EqOrNeIsAlgebraicZero
public import P.EllipticGaloisImages.IsogenyMultipliers.MulIdentity
public import P.EllipticGaloisImages.AuxiliaryFunctions.ModularGroupRangeFilterCondition
public import P.EllipticGaloisImages.FrickeFunctions.PrimeZModCondition
public import P.EllipticGaloisImages.IsogenyMultipliers.MDistinct
public import P.EllipticGaloisImages.LatticeIsogenies.MultipliersEqAdd
public import P.EllipticGaloisImages.IsogenyMultipliers.PowEqMultipliers
public import P.EllipticGaloisImages.IsogenyMultipliers.ZModToAffineNe
public import P.EllipticGaloisImages.IsogenyMultipliers.Multipliers
public import P.EllipticGaloisImages.IsogenyMultipliers.ExistsZMod
public import P.EllipticGaloisImages.IsogenyMultipliers.XIdentity
public import P.EllipticGaloisImages.IsogenyMultipliers.IsIntegralJInv
public import P.EllipticGaloisImages.IsogenyMultipliers.FiniteDimensionalLeFinrank
public import P.EllipticGaloisImages.LatticeIsogenies.AlgebraicClosureToAlgebra
public import P.EllipticGaloisImages.IsogenyMultipliers.PLeFinrank

@[expose] public section

namespace Corollaries

open Module

private theorem weierstrassCurveMapMapEq {F : Type} [Field F] (W : WeierstrassCurve F) {σ : F →+* ℂ}
    {τ : ℂ ≃+* ℂ} (hτ : (τ : ℂ →+* ℂ).comp σ = σ) : (W.map σ).map (τ : ℂ →+* ℂ) = W.map σ := by
  rw [WeierstrassCurve.map_map, hτ]

private theorem ringHomCongrFunEq_2 {F : Type} [Field F] {σ : F →+* ℂ} {τ : ℂ ≃+* ℂ}
    (hτ : (τ : ℂ →+* ℂ).comp σ = σ) : (τ.symm : ℂ →+* ℂ).comp σ = σ := by
  ext x
  have hx : τ (σ x) = σ x := RingHom.congr_fun hτ x
  simp only [RingHom.coe_comp, RingHom.coe_coe, Function.comp_apply]
  rw [← hx, RingEquiv.symm_apply_apply, hx]

private theorem jInvIdentity_2 {K K' : Type} [Field K] [Field K'] (W : WeierstrassCurve K)
    (f : K →+* K') :
    jInv (W.map f) = f (jInv W) := by
  simp only [jInv, WeierstrassCurve.map_c₄, WeierstrassCurve.map_Δ, map_div₀, map_pow]

theorem multipliersIdentityMDistinct (hU : WeierstrassCurvePeriodPairCondition) (hF : PeriodPairLatticeCondition)
    (hS : NumberFieldWeierstrassCurveCondition_48) (hFPImpl : MatrixIsSquareCondition) (hJImpl : PeriodPairCondition) {F : Type} [Field F]
    [NumberField F] (W₁ W₂ : WeierstrassCurve F) (hΔ₁ : W₁.Δ ≠ 0) (hValueNeZero_20 : W₂.Δ ≠ 0) {p : ℕ}
    (hp : p.Prime) (expInProof_151 : 144 * 480 * finrank ℚ F + 1 < p) (hcong : IhCondition W₁ W₂ p)
    (σ : F →+* ℂ) {L₁ L₂ : PeriodPair} (hL₁ : CorollariesCondition_2 (W₁.map σ) L₁)
    (hL₂ : CorollariesCondition_2 (W₂.map σ) L₂) {α : ℂ} (hα : α ∈ multipliersInProof L₁ L₂) (hα0 : α ≠ 0)
    (hcmImpl : ¬ PeriodPairLatticeCondition_4 W₁ σ) : PeriodPairLatticeCondition_9 W₁ W₂ := by
  have := Fact.mk hp
  obtain ⟨ω, t, n, hMultipliersMembership, hPowEqMul_2, ht, hAddIdentity_23⟩ :=
    multipliersIdentity (mDistinct_2 hL₁ hcmImpl)
  have hMulMemMultipliers : ∀ β ∈ multipliersInProof L₁ L₂, β * ω ∈ multipliersInProof L₁ L₂ := fun β hβ z hz ↦ by
    rw [mul_assoc]
    exact hβ _ (hMultipliersMembership z hz)
  obtain ⟨e₁, e₂, he₁, he₂, hc⟩ := zModIdentity_97 hU hF W₁ W₂ hΔ₁ hValueNeZero_20 σ hp hcong
  have hH : ∀ τ : ℂ ≃+* ℂ, (τ : ℂ →+* ℂ).comp σ = σ →
      ∀ β ∈ multipliersInProof L₁ L₂, τ β ∈ multipliersInProof L₁ L₂ := fun τ hτ β hβ ↦
    mulMemLattice_2 (τ := τ) hF (weierstrassCurveMapMapEq W₁ hτ) (weierstrassCurveMapMapEq W₂ hτ) hL₁ hL₂ hβ
  have hω : ∀ τ : ℂ ≃+* ℂ, (τ : ℂ →+* ℂ).comp σ = σ → τ ω = ω ∨ τ ω = t - ω := by
    intro τ hτ
    have h2 : τ ω ^ 2 = t * τ ω - n := by
      have := congrArg τ hPowEqMul_2
      simpa only [map_pow, map_sub, map_mul, map_intCast] using this
    have h0 : (τ ω - ω) * (τ ω - (t - ω)) = 0 := by linear_combination h2 - hPowEqMul_2
    rcases mul_eq_zero.mp h0 with h | h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (sub_eq_zero.mp h)
  obtain ⟨N, inlInr, infinitePlaceInProof_41⟩ := multipliersEqAdd hAddIdentity_23 hα hα0
  have oneLeExpExp : ∀ τ : ℂ ≃+* ℂ, (τ : ℂ →+* ℂ).comp σ = σ → τ ω = ω →
      ∃ u : ℂ, u ^ 12 = 1 ∧ ∀ β ∈ multipliersInProof L₁ L₂, τ β = u * β := fun τ hτ hEqInProof_55 ↦
    powEqMultipliers hα hα0 inlInr infinitePlaceInProof_41 τ hEqInProof_55 (hH τ hτ)
      (hH τ.symm (ringHomCongrFunEq_2 hτ))
  obtain ⟨toAffinePoint_52, toAffineInProof_7⟩ := mulIdentity_203 hF hL₁ hL₁ hMultipliersMembership
  have hN := zModToAffineNe hF hL₁ he₁ hPowEqMul_2 ht hAddIdentity_23 toAffineInProof_7
  have hd : 0 < finrank ℚ F := Module.finrank_pos
  by_cases hA : ∀ β ∈ multipliersInProof L₁ L₂,
      ∀ Ψ : (W₁.map σ).toAffine.Point →+ (W₂.map σ).toAffine.Point,
      (∀ z, Ψ (toAffinePoint_3 _ L₁ z) = toAffinePoint_3 _ L₂ (β * z)) →
        ∃ a b : ZMod p, matrixZMod_9 e₁ e₂ Ψ = a • 1 + b • matrixZMod_9 e₁ e₁ toAffinePoint_52
  ·
    have hp3 : 3 ≤ p := by omega
    have htrivImpl : ∀ τ : ℂ ≃+* ℂ, (τ : ℂ →+* ℂ).comp σ = σ → τ ω = ω →
        ∀ β ∈ multipliersInProof L₁ L₂, τ β = β := by
      intro τ hτ hEqInProof_55
      obtain ⟨u, hu, huH⟩ := oneLeExpExp τ hτ hEqInProof_55
      exact multipliersInProof_2 hF hL₁ hL₂ hp3 he₁ he₂ hMultipliersMembership toAffineInProof_7 hA τ
        (weierstrassCurveMapMapEq W₁ hτ) (weierstrassCurveMapMapEq W₂ hτ) (hc τ _ _ hτ) hEqInProof_55 hα hα0 hu huH
    obtain ⟨x, hx, hx0, hSubmoduleMatrixIdentity_2⟩ := xIdentity_105 σ hPowEqMul_2 ht hMulMemMultipliers hα hα0 hH hω htrivImpl
    have halg : IsAlgebraic ℚ x :=
      eqOrNeIsAlgebraicZero hU hF F W₁ W₂ σ x hΔ₁ hValueNeZero_20 ⟨L₁, L₂, hL₁, hL₂, hx⟩
    obtain ⟨a, rfl⟩ := RingHom.mem_range.mp (rangeMembership_8 σ halg hSubmoduleMatrixIdentity_2)
    refine ⟨σ, L₁, L₂, a, hL₁, hL₂, ?_, hx⟩
    rintro rfl
    exact hx0 (map_zero σ)
  ·
    push Not at hA
    obtain ⟨β₁, hβ₁, Ψ₁, toAffineInProof_6, hX⟩ := hA
    have hIsAlgebraicIdentity_5 : IsAlgebraic ℚ α :=
      eqOrNeIsAlgebraicZero hU hF F W₁ W₂ σ α hΔ₁ hValueNeZero_20 ⟨L₁, L₂, hL₁, hL₂, hα⟩
    have h12 : ∀ τ : ℂ ≃+* ℂ, (τ : ℂ →+* ℂ).comp σ = σ → τ ω = ω → τ (α ^ 12) = α ^ 12 := by
      intro τ hτ hEqInProof_55
      obtain ⟨u, hu, huH⟩ := oneLeExpExp τ hτ hEqInProof_55
      rw [map_pow, huH α hα, mul_pow, hu, one_mul]
    obtain ⟨K, hFiniteDimensionalIdentity_2, hTwoTorsionPolynomial, hRingHomIdentity_4, hAlgebraMapIdentity_66, hDegreeEqLeTrans⟩ := finiteDimensionalLeFinrank σ hPowEqMul_2 hIsAlgebraicIdentity_5 h12
    have : NumberField K := @NumberField.mk _ _ inferInstance hFiniteDimensionalIdentity_2
    let f : F →+* K := σ.codRestrict K hRingHomIdentity_4
    have hf : (algebraMap K ℂ).comp f = σ := RingHom.ext fun _ ↦ rfl
    have hfix : ∀ τ : ℂ ≃+* ℂ, (∀ x : K, τ (algebraMap K ℂ x) = algebraMap K ℂ x) →
        (τ : ℂ →+* ℂ).comp σ = σ ∧ τ ω = ω ∧ ∀ β ∈ multipliersInProof L₁ L₂, τ β = β := by
      intro τ hK
      have hτ : (τ : ℂ →+* ℂ).comp σ = σ := RingHom.ext fun x ↦ hK ⟨σ x, hRingHomIdentity_4 x⟩
      have hEqInProof_55 : τ ω = ω := hK ⟨ω, hAlgebraMapIdentity_66⟩
      have hEqInProof_51 : τ α = α := hK ⟨α, hDegreeEqLeTrans⟩
      obtain ⟨u, -, huH⟩ := oneLeExpExp τ hτ hEqInProof_55
      have hu1 : u = 1 :=
        mul_right_cancel₀ hα0 ((huH α hα).symm.trans (hEqInProof_51.trans (one_mul α).symm))
      exact ⟨hτ, hEqInProof_55, fun β hβ ↦ by rw [huH β hβ, hu1, one_mul]⟩
    have himgImpl : ZModCondition_4 (W₁.map f) p :=
      algebraicClosureToAlgebra hU hF W₁ hΔ₁ σ (algebraMap K ℂ) f hf hp he₁ fun τ h hK ↦ by
        obtain ⟨hτ, hEqInProof_55, hArithmeticActionIff⟩ := hfix τ hK
        exact existsZMod_5 hF hL₁ hL₂ he₁ he₂ hMultipliersMembership toAffineInProof_7 hN hβ₁ toAffineInProof_6 hX τ h
          (weierstrassCurveMapMapEq W₂ hτ) (hc τ _ _ hτ) hEqInProof_55 (hArithmeticActionIff β₁ hβ₁)
    have hahnSeriesSingle_10 : (W₁.map f).Δ ≠ 0 := by
      rw [WeierstrassCurve.map_Δ]
      exact (map_ne_zero f).mpr hΔ₁
    have hj : IsIntegral ℤ (jInv (W₁.map f)) := by
      rw [jInvIdentity_2]
      exact (isIntegralJInv hFPImpl hJImpl W₁ σ hL₁ hcmImpl).map f.toIntAlgHom
    have hle := pLeFinrank hS (W₁.map f) hahnSeriesSingle_10 hp hj himgImpl
    omega

end Corollaries
