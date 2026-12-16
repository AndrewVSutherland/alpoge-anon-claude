module

public import P.ArtinLFunctions.GaloisRepresentations.GalRestrictNormalHom

@[expose] public section

namespace ArtinLSeries.MulLeMulOfNonnegLeftCeilMonoTheory

open NumberField IntermediateField

theorem isAlgebraicIdentity (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] :
    ∃ (M : Type) (_ : Field M) (_ : NumberField M) (_ : Algebra K M) (_ : Algebra L M)
      (_ : IsScalarTower K L M) (_ : IsGalois ℚ M), IsGalois K M := by
  let A := AlgebraicClosure L
  haveI : Algebra.IsAlgebraic ℚ A := Algebra.IsAlgebraic.trans ℚ L A
  haveI : IsAlgClosure ℚ A := ⟨inferInstance, inferInstance⟩
  haveI : Normal ℚ A := IsAlgClosure.normal ℚ A
  let M := normalClosure ℚ L A
  haveI hfin : FiniteDimensional ℚ M := inferInstance
  haveI hnorm : Normal ℚ M := inferInstance
  haveI hMem_20 : IsGalois ℚ M := ⟨⟩
  letI isAlgebraicInProof_8 : Algebra K M := ((algebraMap L M).comp (algebraMap K L)).toAlgebra
  haveI tow : IsScalarTower K L M := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : IsScalarTower ℚ K M := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  haveI hnfImpl : NumberField M := ⟨⟩
  refine ⟨M, inferInstance, hnfImpl, isAlgebraicInProof_8, inferInstance, tow, ?_, ?_⟩
  · convert hMem_20
  · exact IsGalois.tower_top_of_isGalois ℚ K M

end ArtinLSeries.MulLeMulOfNonnegLeftCeilMonoTheory
