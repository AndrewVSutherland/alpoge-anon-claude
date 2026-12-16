module
public import P.EllipticGaloisImages.LatticeIsogenies.XIdentity
public import P.EllipticGaloisImages.FrameGaloisAction.JInvInvariantNe
public import P.EllipticGaloisImages.LatticeIsogenies.WeierstrassCurveMap
public import P.EllipticGaloisImages.LatticeIsogenies.ExistsToAlgebraFaithfulSMul
public import P.EllipticGaloisImages.LatticeIsogenies.LatticeIdentity
public import P.SzpiroConjecture.MinimalDiscriminants.CRelationLinearCombination
public import P.SerreUniformityBounds.WeierstrassPFunction.DerivWeierstrassPDerivWeierstrass

@[expose] public section

namespace Corollaries.LargeModPImage

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

variable {F : Type} [Field F] [NumberField F] {W : WeierstrassCurve F} {p : ℕ} [Fact p.Prime] {L : Type}
  [Field L] [NumberField L]

omit [NumberField F] in
theorem existsNullCondition_8 (f : Frame W p L) (hΔ : W.Δ ≠ 0) (s : L ≃ₐ[ℚ] L) (a b : F →+* L)
    (h : ∃ X, NullCondition X (f.τ a) (f.τ b)) :
    ∃ X', NullCondition X' (f.τ ((s : L →+* L).comp a)) (f.τ ((s : L →+* L).comp b)) := by
  obtain ⟨X, hX⟩ := h
  have filterInProof_54 := valueNeZero_58 hX
  have hβ := multipliersMembership hX
  obtain ⟨hLatticeIff_6, caImpl, hAnalyticAtEqBy, hca, hTransIdentity_2⟩ := latticeIff_5 f hΔ a
  obtain ⟨hMulEqMulLeMulLeft, cbImpl, hPairConditionIdentity, hcb, hResidueIdentity⟩ := latticeIff_5 f hΔ b
  have hQExpansionEqPowerSeries : ∀ c : F →+* L, (W.map c).Δ ≠ 0 := fun c => by
    rw [WeierstrassCurve.map_Δ]; exact (map_ne_zero _).2 hΔ
  have hmul : ValuationSubringIsDivisorial_2 (W.map a) (W.map b) f.ι (cbImpl * detInProof_2 X (f.τ a) / caImpl) := by
    refine ⟨hLatticeIff_6, hMulEqMulLeMulLeft, by rwa [WeierstrassCurve.map_map], by rwa [WeierstrassCurve.map_map], ?_⟩
    intro z hz
    obtain ⟨ω, hω, rfl⟩ := (hTransIdentity_2 z).1 hz
    refine (hResidueIdentity _).2 ⟨detInProof_2 X (f.τ a) * ω, hβ ω hω, ?_⟩
    field_simp
  obtain ⟨σ, hσ⟩ := existsToAlgebraFaithfulSMul f.ι (f.ι.comp (s : L →+* L))
  obtain ⟨M₁, M₂, hM₁, hM₂, hM⟩ :=
    weierstrassCurveMap cRelationLinearCombination derivWeierstrassPDerivWeierstrass L (W.map a) (W.map b) f.ι _ σ
      (hQExpansionEqPowerSeries a) (hQExpansionEqPowerSeries b) hmul
  have hcomp : ∀ c : F →+* L,
      (W.map c).map ((σ : ℂ →+* ℂ).comp f.ι) = W.map (f.ι.comp ((s : L →+* L).comp c)) := fun c => by
    rw [WeierstrassCurve.map_map]
    congr 1
    ext x
    exact hσ (c x)
  rw [hcomp] at hM₁ hM₂
  obtain ⟨Λ₁, c₁, cardInProof_133, hc₁, hCoordMemMaxContactIdeal⟩ := latticeIff_5 f hΔ ((s : L →+* L).comp a)
  obtain ⟨Λ₂, c₂, cardInProof_135, hc₂, hCoordMemMaxContactIdeal_2⟩ := latticeIff_5 f hΔ ((s : L →+* L).comp b)
  have h₁ : M₁.lattice = Λ₁.lattice :=
    latticeIdentity (hM₁.1.trans cardInProof_133.1.symm) (hM₁.2.trans cardInProof_133.2.symm)
  have h₂ : M₂.lattice = Λ₂.lattice :=
    latticeIdentity (hM₂.1.trans cardInProof_135.1.symm) (hM₂.2.trans cardInProof_135.2.symm)
  set α := σ (cbImpl * detInProof_2 X (f.τ a) / caImpl)
  have hα : α ≠ 0 := (map_ne_zero _).2 (div_ne_zero (mul_ne_zero hcb filterInProof_54) hca)
  have hγ : α * c₁ / c₂ ∈ multipliersInProof (periodPair_3 (f.τ ((s : L →+* L).comp a)))
      (periodPair_3 (f.τ ((s : L →+* L).comp b))) := by
    intro ω hω
    have hz : c₁ * ω ∈ M₁.lattice := h₁ ▸ (hCoordMemMaxContactIdeal _).2 ⟨ω, hω, rfl⟩
    have hw := hM _ hz
    rw [h₂] at hw
    obtain ⟨ω', hScIdentity_4, heq⟩ := (hCoordMemMaxContactIdeal_2 _).1 hw
    have : α * c₁ / c₂ * ω = ω' := by
      rw [div_mul_eq_mul_div, div_eq_iff hc₂, mul_assoc, heq, mul_comm]
    rwa [this]
  obtain ⟨X', hX', -⟩ := nullConditionIdentity_2 hγ (div_ne_zero (mul_ne_zero hα hc₁) hc₂)
  exact ⟨X', hX'⟩

end Corollaries.LargeModPImage
