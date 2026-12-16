import P.AbcPolynomialMethod.AbcNullCertificates.MvPolynomialMvPolynomialCondition

noncomputable section
namespace Arithmetic.A
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.modularFormCard

theorem qMemDep_6 {p : ℕ} {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K] {ω : ι → ℝ} {γ γ' : ℝ}
    {Q : idealMvPowerSeries K dep} (hQ : Q ∈ submoduleDep p dep K ω γ) (h : γ ≤ γ') : Q ∈ submoduleDep p dep K ω γ' :=
  fun _ ha => le_trans (hQ ha) h

theorem hcertSubfield (depInProof_135 : SubmoduleUnivCondition_2) (hR : PrimeCharPCondition_15) (depInProof_139 : PrimeSubmoduleCondition_2) (depInProof_134 : PrimeSubfieldCondition_19) (depInProof_136 : PrimeSubfieldCondition_24)
    (hS1 : PrimeLocalResolutionDataCondition) (hL0Impl : MvPolynomialIsHomogeneousCondition_16) (hSt : PrimeMvPolynomialCondition_41) (lKCondition : PrimeMvPolynomialCondition_48) (pderivInProof_11 : PrimeSubfieldCondition_28) (hOrderOfEqP : MvPolynomialMvPolynomialCondition) : CardPrimeCondition := by
  intro s l m κ d r k hC hd hr hl hk p _ hp τ hτ
  obtain ⟨h1, h2, -⟩ := depInProof_135 s l m κ d r hd hr
  obtain ⟨h, δ, h0, hh, hδ, hcert⟩ := hC p (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) (r ^ 2) (by omega) (by omega)
  refine ⟨univErase_4 d κ δ, arithmeticInProof_115 d κ, ?_⟩
  rw [← hOrderOfEqP (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) d r κ δ h]
  exact pderivInProof_11 p d r m k (powEqMul d r s l m κ / 2) τ (gam d r s l m κ τ) (germFilter d s l m κ)
    (fun j => grpOver p (arithmeticInProof_59 d r m) _ (mvPolynomialInProof_43 (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) d r h κ δ j)) hd (by omega)
    (hS1 depInProof_135 hR depInProof_139 depInProof_134 depInProof_136 s l m κ d r k hd hr hl hk p hp h δ h0 hh hδ hcert τ hτ)
    (fun j hj => hSt hR depInProof_139 hL0Impl s l m κ d r k hd hr hl hk p hp h δ h0 hh hδ j hj)
    (fun j hj1 hj2 => ⟨qMemDep_6 (lKCondition s l m κ d r hd hr p h δ hh hδ τ hτ j hj1 hj2).1 (by exact_mod_cast hk),
      (lKCondition s l m κ d r hd hr p h δ hh hδ τ hτ j hj1 hj2).2⟩)

end Arithmetic.A
