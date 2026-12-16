module
public import P.EllipticGaloisImages.LatticeIsogenies.WeierstrassCurveMap
public import P.EllipticGaloisImages.LatticeIsogenies.ExistsToAlgebraFaithfulSMul
public import P.EllipticGaloisImages.LatticeIsogenies.LatticeIdentity

@[expose] public section

namespace Corollaries

theorem hcompRingHom (hU : WeierstrassCurvePeriodPairCondition) (hF : PeriodPairLatticeCondition) {F : Type} [Field F]
    [NumberField F] (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0) (σ : F →+* ℂ)
    (h : PeriodPairLatticeCondition_4 W σ) : PeriodPairLatticeCondition_2 W := by
  intro σ' L hL α hα
  obtain ⟨τ, hτ⟩ := existsToAlgebraFaithfulSMul σ' σ
  have hcomp : (τ : ℂ →+* ℂ).comp σ' = σ := RingHom.ext hτ
  have hm := weierstrassCurveMap hU hF F W W σ' α τ hΔ hΔ ⟨L, L, hL, hL, hα⟩
  rw [hcomp] at hm
  obtain ⟨L₁, L₂, h₁, h₂, hmul⟩ := hm
  have submoduleSpanInProof_52 : L₂.lattice = L₁.lattice :=
    latticeIdentity (h₂.1.trans h₁.1.symm) (h₂.2.trans h₁.2.symm)
  obtain ⟨n, hn⟩ := h L₁ h₁ (τ α) fun ω hω => submoduleSpanInProof_52 ▸ hmul ω hω
  refine ⟨n, ?_⟩
  have := congrArg τ.symm hn
  simpa using this

end Corollaries
