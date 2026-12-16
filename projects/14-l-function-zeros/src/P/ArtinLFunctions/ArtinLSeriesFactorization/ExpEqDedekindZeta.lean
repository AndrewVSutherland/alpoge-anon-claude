module

public import P.ArtinLFunctions.ArtinLSeriesFactorization.ArtinLSeriesCondition
public import P.ArtinLFunctions.GaloisRepresentations.AlgEquivRestrictNormalHom
public import P.ArtinLFunctions.ArtinLSeriesFactorization.ExpEqDedekindZeta2
public import P.ArtinLFunctions.ArtinLSeriesFactorization.GalFinrank
public import Mathlib.FieldTheory.Galois.Basic

@[expose] public section

namespace ArtinLSeries.FiniteDimensionalSubalgebraCondition.NormalAutEquivQuotientRestrictTheory

open NumberField

open scoped Classical in
theorem expEqDedekindZeta_3 {F M : Type} [Field F] [NumberField F] [Field M]
    [NumberField M] [Algebra F M] [IsGalois F M] (H : Subgroup Gal(M/F)) [H.Normal] {s : ℂ}
    (hs : 1 < s.re) :
    Complex.exp (artinLSeries_6 (fun g : Gal(M/F) => if g ∈ H then (H.index : ℂ) else 0) s) =
      dedekindZeta (IntermediateField.fixedField H) s := by
  have hmem : ∀ g : Gal(M/F),
      g ∈ H ↔ AlgEquiv.restrictNormalHom (IntermediateField.fixedField H) g = 1 := by
    intro g
    rw [← MonoidHom.mem_ker, IntermediateField.restrictNormalHom_ker,
      IntermediateField.fixingSubgroup_fixedField]
  have hidx : (H.index : ℂ) = (Module.finrank F (IntermediateField.fixedField H) : ℂ) := by
    have h1 : H.index = Nat.card Gal(IntermediateField.fixedField H/F) :=
      Nat.card_congr (IsGalois.normalAutEquivQuotient H).toEquiv
    rw [h1, IsGalois.card_aut_eq_finrank]
  have hfunImpl : (fun g : Gal(M/F) => if g ∈ H then (H.index : ℂ) else 0) =
      fun g => (fun x : Gal(IntermediateField.fixedField H/F) =>
        if x = 1 then (Module.finrank F (IntermediateField.fixedField H) : ℂ) else 0)
        (AlgEquiv.restrictNormalHom (IntermediateField.fixedField H) g) := by
    funext g
    simp only [hmem g, hidx]
  have differentiableOnEqExp : artinLSeries_6 (fun g : Gal(M/F) => if g ∈ H then (H.index : ℂ) else 0) s =
      artinLSeries_6 (L := IntermediateField.fixedField H) (fun x : Gal(IntermediateField.fixedField H/F) =>
        if x = 1 then (Module.finrank F (IntermediateField.fixedField H) : ℂ) else 0) s := by
    rw [hfunImpl]
    unfold artinLSeries_6
    congr 1
    funext vj
    unfold idealAbsNorm_4
    rw [GalIsDedekindDomainTheory.algEquivRestrictNormalHom (L := IntermediateField.fixedField H)
      (fun x : Gal(IntermediateField.fixedField H/F) =>
        if x = 1 then (Module.finrank F (IntermediateField.fixedField H) : ℂ) else 0)
      vj.1 (vj.2 + 1) (by omega)]
  rw [differentiableOnEqExp, AbsNormEqPowInertiaDeg'OfLiesOverTheory.galFinrank_2 hs,
    GalIsDedekindDomainTheory.expEqDedekindZeta (K := IntermediateField.fixedField H) (L := IntermediateField.fixedField H) hs]

end ArtinLSeries.FiniteDimensionalSubalgebraCondition.NormalAutEquivQuotientRestrictTheory
