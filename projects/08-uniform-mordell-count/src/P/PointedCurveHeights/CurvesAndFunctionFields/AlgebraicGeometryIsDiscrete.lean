import P.PointedCurveHeights.CurvesAndFunctionFields.DimensionSections

noncomputable section

namespace Arithmetic.SmoothCurve

open MilnorWood

theorem algebraicGeometryIsDiscrete : BirationalCMFieldPropertiesCondition_5 := open CategoryTheory AlgebraicGeometry in by
  intro hRed submoduleFrame_2 hAtlasIdentity conjInProof_2 algebraMapInProof_159 birationalInProof_70 iffInProof_3 errInProof_16 errInProof_15 conjInProof ihxInProof_4 F _ _ C w O hO
  have : IsDiscreteValuationRing O := (hRed F C.field w O ∅ C.genus hO).1.1
  have hgen : AlgebraMapRangeCondition F C.field C.genus := (ihxInProof_4 F C).2.2.1
  constructor
  · rintro ⟨𝒳, t, i, hs, hp, hpb⟩
    obtain ⟨-, hint, e, he⟩ := conjInProof_2 F C O 𝒳 t i hs hpb
    have := hint
    have := hp
    have : SmoothOfRelativeDimension 1 t := algebraMapInProof_159 F C O 𝒳 t i hs hpb
    obtain ⟨𝒜, h𝒜⟩ := hAtlasIdentity O C.field 𝒳 t e (fun a => by rw [he a]; rfl)
    exact (hRed F C.field w O 𝒜 C.genus hO).2 h𝒜 hgen
  · intro hw
    obtain ⟨φ, hφ, hsmImpl⟩ := submoduleFrame_2 F C.field w O C.genus hO hgen hw
    have hConstantCoeffEqZero : φ ≠ 0 := fun h => hφ (h ▸ isAlgebraic_zero)
    obtain ⟨G⟩ := iffInProof_3 O C.field φ hConstantCoeffEqZero
    obtain ⟨hprop, hsmooth⟩ := errInProof_16 O C.field φ G hConstantCoeffEqZero
    obtain ⟨G', i', hpb'⟩ := errInProof_15 F C.field O φ G hConstantCoeffEqZero
    obtain ⟨C', e, he, ⟨f⟩, -⟩ := conjInProof F C.field φ G' (ihxInProof_4 F C).1 hφ
    obtain ⟨e2, he2Impl⟩ := (birationalInProof_70 F C C').2 ⟨f.symm⟩
    refine ⟨G.X, G.t, CategoryStruct.comp e2.hom (CategoryStruct.comp e.hom i'),
      hsmooth (fun ψ hψ => (hsmImpl ψ hψ).1), hprop (fun ψ hψ => (hsmImpl ψ hψ).2), ?_⟩
    have sq : IsPullback (CategoryStruct.comp e2.hom e.hom) C.hom G'.t (CategoryStruct.id _) :=
      IsPullback.of_horiz_isIso ⟨by rw [Category.comp_id, Category.assoc, he, he2Impl]⟩
    simpa using sq.paste_horiz hpb'

end Arithmetic.SmoothCurve
