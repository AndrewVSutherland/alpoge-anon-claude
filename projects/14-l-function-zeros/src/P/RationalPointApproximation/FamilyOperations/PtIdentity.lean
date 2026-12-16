module

public import P.ResidueBoxFamilies.FamilyOperations.Restrict
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MidLeDist
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.LimUnderLeMatrix
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.ValueEqZero
public import P.GaussianGeometryEstimates.BoundedFiltrationIntegrals.IsRat

@[expose] public section

open scoped NNReal

noncomputable section

namespace ArtinLSeries.BoxShearEstimates.PowLeftInjInjectiveTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations

theorem valueNeZero_524 {k : ℕ} {ν : Fin k → ℤ} {q : ℤ × ℤ} (hq : GcdCondition ν q) :
    (((q.1 : ℚ), (q.2 : ℚ)) : ℚ × ℚ) ≠ 0 := by
  intro h
  have h1 : (q.1 : ℚ) = 0 := congrArg Prod.fst h
  have h2 : (q.2 : ℚ) = 0 := congrArg Prod.snd h
  have e1 : q.1 = 0 := by exact_mod_cast h1
  have e2 : q.2 = 0 := by exact_mod_cast h2
  have := hq.1
  rw [e1, e2] at this
  simp at this

theorem ptIdentity_2 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {Γ : Type} [Fintype Γ] {k : ℕ} {ν : Fin k → ℤ}
    (hν : Function.Injective ν) {pt pt' : ℤ × ℤ} (hptImpl : GcdCondition ν pt) (hpt' : GcdCondition ν pt')
    (t : ℝ≥0) (R : ℕ) (z : Fin k → FamImpl w Γ) (X : MixedSampleSpace → Γ) :
    radius ((supportMonomialData_2 hν t R z X).saturatedFiltration.fiber ((pt.1 : ℚ), (pt.2 : ℚ))).shiftByNegFirstMoment =
      radius ((supportMonomialData_2 hν t R z X).saturatedFiltration.fiber ((pt'.1 : ℚ), (pt'.2 : ℚ))).shiftByNegFirstMoment := by
  have hm : totalRank (w.A.M.Sub Unit) = 1 := subEqOne w.A
  set D := supportMonomialData_2 hν t R z X
  have s1 := L2Filtration.powIdentity_3 hm (D.saturatedFiltration.fiber ((pt.1 : ℚ), (pt.2 : ℚ)))
  have s2 := L2Filtration.powIdentity_3 hm (D.saturatedFiltration.fiber ((pt'.1 : ℚ), (pt'.2 : ℚ)))
  rw [← BinaryForms.SaturatedFiltration.powIdentity_8 _ (valueNeZero_524 hptImpl), BinaryForms.Data.sumIdentity_3 D (valueNeZero_524 hptImpl)] at s1
  rw [← BinaryForms.SaturatedFiltration.powIdentity_8 _ (valueNeZero_524 hpt'), BinaryForms.Data.sumIdentity_3 D (valueNeZero_524 hpt')] at s2
  have hsq : radius (D.saturatedFiltration.fiber ((pt.1 : ℚ), (pt.2 : ℚ))).shiftByNegFirstMoment ^ 2 =
      radius (D.saturatedFiltration.fiber ((pt'.1 : ℚ), (pt'.2 : ℚ))).shiftByNegFirstMoment ^ 2 := by rw [s1, s2]
  exact (pow_left_inj₀ (valueNonneg _) (valueNonneg _) two_ne_zero).1 hsq

end ArtinLSeries.BoxShearEstimates.PowLeftInjInjectiveTheory
