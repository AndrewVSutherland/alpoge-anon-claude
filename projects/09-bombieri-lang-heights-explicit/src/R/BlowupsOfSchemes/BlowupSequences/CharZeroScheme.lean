import Mathlib
import R.BlowupsOfSchemes.BlowupSequences.BlowupSequenceRelations
import R.BlowupsOfSchemes.AffineSpaceCharts.AffineResolutionRule
import R.BlowupsOfSchemes.BlowupSequences.BlowupSequenceFlatDescent
import R.BlowupsOfSchemes.BlowupSequences.DisjointUnionOfOpens
import R.BlowupsOfSchemes.BlowupSequences.SequenceOfBlowups

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace FunctorialResolution

theorem charZeroScheme_2 (R : AffineResolutionRule.{u}) :
    ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
      (p : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType p]
      [AlgebraicGeometry.QuasiCompact p] [AlgebraicGeometry.IsReduced Y]
      (B B' : SequenceOfBlowups Y),
      IsInducedByAffineRule R k Y p B → IsInducedByAffineRule R k Y p B' → B.IsomorphicImpl_2 B' := by
  intro k hk hk0Impl Y p hft hqc hred B B' hB hB'
  obtain ⟨W, q, g, haffine, hRed, onePointZMod_41, hqcImpl, hEt, interInProof_9, hcomp⟩ :=
    exists_affine_etale_cover_of_isReduced Y p
  have : AlgebraicGeometry.IsAffine W := haffine
  have : AlgebraicGeometry.IsReduced W := hRed
  have : AlgebraicGeometry.LocallyOfFiniteType q := onePointZMod_41
  have : AlgebraicGeometry.QuasiCompact q := hqcImpl
  have : AlgebraicGeometry.Etale g := hEt
  have : AlgebraicGeometry.Surjective g := interInProof_9
  have : AlgebraicGeometry.Flat g := inferInstance
  have hs : ∀ y : ↥Y, ∃ w : ↥W, g.base w = y := fun y => interInProof_9.surj y
  exact (hB W q g hcomp hs).sizeBound (hB' W q g hcomp hs) (SequenceOfBlowups.isomorphic_refl _)

end FunctorialResolution

end
