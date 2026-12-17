import P.AbcPolynomialMethod.GeneralPosition.ArithmeticAllDegreesFormCondition
import P.AbcPolynomialMethod.GeneralPosition.DepDepIdentity

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.MixedDepthWittComparison.DepFrobeniusTheory
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits ArithmeticProofFramework.PrimePowerModules ArithmeticProofFramework.PrimePowerModules.WittCellGeometry ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials Arithmetic.AllDegreesForm
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure ResidueGaussianGeometry)

theorem depMemFilter : DepPrimeCondition_5 := by
  intro ι _ _ dep p _ _ W n ζ ξ κ l E d P ok hCutEqMin D m h s σ k V y a hZImpl hM hC hDepPos_3 hA hN hΔ ha hY
  cases a with
  | t v T θ =>
    obtain ⟨i, hi⟩ := ha.1
    have hT : (aevalEqZero_3 dep T).Nonempty := ⟨⟨(i, 0), (hDepPos_3 i).1⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩
    refine .inl ⟨y v, T, subInProof_105 ξ E (fun j => (WittVector.frobenius)^[dep j - 1] (y v j)) T, θ * P.N, hT,
      hY v T θ rfl hT, ?_, rfl⟩
    exact hM dep p W n ζ ξ κ l E d P s σ hC ⟨⟨(i, 0), (hDepPos_3 i).1⟩⟩ hA hN hΔ _ T θ
  | c ω γ =>
    obtain ⟨i, hi⟩ := ha.2.1
    refine .inr (.inr ⟨ω, γ * P.N, ha.1, ⟨⟨(i, 0), (hDepPos_3 i).1⟩, hi⟩, ?_, rfl⟩)
    rw [G.pointInProof, (hZImpl dep p W n ζ ξ κ l E hC d.valuationIdentity_2 σ s).2.2.2 ω γ]
    exact G.AtomsMeasurableSetBiInterTheory.valAlgebraMap d ⟨⟨(i, 0), (hDepPos_3 i).1⟩⟩ hA hN hΔ ω γ

end Arithmetic.AllDegreesForm.MixedDepthWittComparison.DepFrobeniusTheory
