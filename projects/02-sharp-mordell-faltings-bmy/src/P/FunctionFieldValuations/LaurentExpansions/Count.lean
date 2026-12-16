import P.FunctionFieldValuations.LaurentExpansions.Points
import P.FunctionFieldValuations.ProperModelCharts.RedIdentity

noncomputable section
namespace Arithmetic.FunctionFieldValuations.LaurentExpansions
open AlgebraicFunctionFields.V IsLocalRing
open scoped Classical

namespace FilterApplyFinsumEqSingleTheory

theorem orderBound {K L : Type} [Field K] [IsAlgClosed K] [Field L] [Algebra K L] [submoduleInProof_4 K L] {W : ValuationSubring K}
    {f z : L} (hdegImpl : ∀ c : SubringResidueFieldUnitData W f, c.D.degree = ∑ᶠ V ∈ isReducedCompleteOrthogonal W f, (c.E V).degree) (b : AnalyticOnNhdSubfieldCondition L W)
    (on : b.1 ∈ isReducedCompleteOrthogonal W f) (only : ∀ b' : AnalyticOnNhdSubfieldCondition L W, b'.1 ∈ isReducedCompleteOrthogonal W f → b'.detLog f = b.detLog f → b' = b)
    {D : Dv K L} (hz : z ∈ pImpl D) (v1 : b.1.V.valuation z = 1)
    (hD : ∀ P, detLog W f (bijectiveKer W P) = b.detLog f → D P = 0) : b.2.valuationIdentity (b.1.polynomialIdentity z) ≤ D.degree := by
  have z0 : z ≠ 0 := fun e => by simp [e] at v1
  let c : SubringResidueFieldUnitData W f :=
    { t := fun O => if O = b.detLog f then z⁻¹ else 1
      D := (natDegreeBound K z).filter fun P => detLog W f (bijectiveKer W P) = b.detLog f
      E := Pi.single b.1 (Finsupp.single b.2 (b.2.valuationIdentity (b.1.polynomialIdentity z)))
      unit := fun b' hcovInProof => by
        split_ifs with e
        · rw [only b' hcovInProof e, map_inv₀, v1, inv_one]
        · exact map_one _
      specIdentity := fun P => by
        rw [Finsupp.filter_apply, valuationIdentityIdentity_3]
        split_ifs <;> simp [valuationSubringInProof.valuationIdentity]
      closed := fun b' hcovInProof => by
        split_ifs with e
        · rw [only b' hcovInProof e, Pi.single_eq_same, Finsupp.single_eq_same, b.1.redIdentity_2 v1]
          simp [valuationSubringInProof.valuationIdentity]
        · rw [OrderEmbOfFinCondition.redEqOne, show b'.2.valuationIdentity 1 = 0 by simp [valuationSubringInProof.valuationIdentity], neg_zero]
          obtain ⟨V, P⟩ := b
          obtain ⟨V', P'⟩ := b'
          by_cases s : V' = V
          · subst s
            rw [Pi.single_eq_same]
            exact Finsupp.single_eq_of_ne fun e' : P' = P => e (by rw [e'])
          · rw [Pi.single_eq_of_ne s]
            rfl }
  have continuousGtFderiv : ∀ P, c.D P = if detLog W f (bijectiveKer W P) = b.detLog f then P.valuationIdentity z else 0 := fun P => by
    rw [← valuationIdentityIdentity_3]; rfl
  have c1 : c.E b.1 = Finsupp.single b.2 (b.2.valuationIdentity (b.1.polynomialIdentity z)) := by simp only [c, Pi.single_eq_same]
  have c0 : ∀ V ≠ b.1, c.E V = 0 := fun V ne => Pi.single_eq_of_ne ne _
  have deg : c.D.degree = b.2.valuationIdentity (b.1.polynomialIdentity z) := by
    rw [hdegImpl c, finsum_eq_single _ b.1 fun V ne => by simp [c0 V ne], c1]
    simp [on]
  have le : 0 ≤ D + natDegreeBound K z - c.D := fun P => by
    have := (valuationIdentityIff_3 z0).1 hz P
    rw [Finsupp.sub_apply, Finsupp.add_apply, valuationIdentityIdentity_3, continuousGtFderiv, Finsupp.zero_apply]
    split_ifs with e
    · rw [hD P e]
      omega
    · omega
  have nn : 0 ≤ (D + natDegreeBound K z - c.D).degree := Finset.sum_nonneg fun P _ => le P
  rw [map_sub, map_add, pderivLeTotalDegree, deg] at nn
  omega

end FilterApplyFinsumEqSingleTheory

theorem countInProof_8 (h : ValuationSubringData_4) : LaurentExpansions.CountImpl := fun K L _ _ _ _ _ _ W hW f m Q ν powDvdIdeal i _ _ hz v1 hD =>
  FilterApplyFinsumEqSingleTheory.orderBound (h.exact K L W hW f m Q ν).2.2.1 _ (ν.hMem_4 i) (h.valuationSubringInProof_24 K L W hW f m Q ν powDvdIdeal i).2.1 hz v1 hD

end Arithmetic.FunctionFieldValuations.LaurentExpansions
