import P.ResidueGeometry.WittVectorReduction.ArithmeticAllDegreesFormCondition4

noncomputable section
namespace Arithmetic.AllDegreesForm.ModFibreTransportBotData
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction ArithmeticProofFramework.PrimePowerModules
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure)

def PrimeSubfieldCondition_4 : Prop := ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (x : WittVectorSubfieldCarrier p), ∃ t : ℕ → PrimeFieldClosure p,
  (p : WittVectorSubfieldCarrier p) ^ n ∣ x - ∑ c ∈ Finset.range n, (p : WittVectorSubfieldCarrier p) ^ c * WittVector.teichmuller p (t c)

end Arithmetic.AllDegreesForm.ModFibreTransportBotData
