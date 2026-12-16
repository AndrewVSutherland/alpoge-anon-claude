module
public import P.Framework.ArakelovDegreeBounds.MapDegreeDefects.ScalarColumnImage
public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.MvPolynomialLog
public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.LogDegCondition
public import P.GaloisGaussianGeometry.MassAdditivity.EEqMass
public import P.LocalDegreesAtPrimes.FinrankAndSaturationBounds.LamTendstoAtTopMono
import P.LocalDegreesAtPrimes.PrimeWeightedDegrees.AtTop3
import P.LocalDegreesAtPrimes.PrimeWeightedDegrees.AtTop
import P.Framework.ArakelovDegreeBounds.FiltrationHeights.PrimesIsCoprimeCondition
import P.LocalDegreesAtPrimes.PrimeWeightedDegrees.AtTop4
import P.LocalDegreesAtPrimes.PrimeWeightedDegrees.AtTop2

@[expose] public section

open Filter
namespace ArithmeticProofFramework.ArakelovDegree
variable {A : ArithmeticGaussianGeometry} (d : ArakelovDegree A)

theorem existsAtTopFilterUpwards : ∃ C, d.NumberFieldAlgebraMapCondition C := by
  have h : ∀ᶠ C in atTop, d.NumberFieldAlgebraMapCondition C := by
    filter_upwards [eventually_ge_atTop 0, d.atTopInProof_17, d.measureInProof_4, d.atTopInProof_11,
      d.atTopInProof_9, d.atTopInProof_14, d.atTopInProof_10, d.atTopInProof_15, d.atTopInProof_19,
      d.atTopInProof_7] with C h0 hp hb eqnCutSubIff hfh htf hgr hn hc ha
    exact ⟨h0, hp, hb, eqnCutSubIff, hfh, htf, hgr, hn, hc, ha⟩
  exact h.exists

end ArithmeticProofFramework.ArakelovDegree
