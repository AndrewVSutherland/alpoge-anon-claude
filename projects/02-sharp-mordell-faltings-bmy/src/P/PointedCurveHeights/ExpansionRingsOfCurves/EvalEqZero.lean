import P.PointedCurveHeights.ExpansionRingsOfCurves.DimensionBounded

noncomputable section

namespace Arithmetic.SmoothCurve

open MilnorWood

namespace filterTopFilter_2

theorem formallyUnramifiedInProof {R S : Type} [CommRing R] [CommRing S] [Algebra R S] [Subsingleton S] :
    Module.Finite R S ∧ Algebra.FormallyUnramified R S :=
  ⟨⟨⟨∅, Subsingleton.elim _ _⟩⟩, ⟨Module.subsingleton S _⟩⟩

abbrev evalEqZero {F : Type} [Field F] (C : SmoothCurve F) (x : C.Point) : Pair F :=
  ⟨C, x, ∅, by simp, by simp⟩

theorem finitePlaceIffField {F : Type} [Field F] (C : SmoothCurve F) (x : C.Point) (O : ValuationSubring F) :
    (evalEqZero C x).SpaceDetIdentityCondition O ↔ C.SchemeSpecCondition_5 {x.valuationLtOne_4} O := by
  simp [Pair.SpaceDetIdentityCondition]

end filterTopFilter_2

open filterTopFilter_2 in
theorem filterTopFilter_2 : GenusConditionCondition_22 := by
  intro b filterInProof_3 filterTopFilter_3 topFilter_4 F _ _ C x w O hO
  have first : C.GrpOverCondition O ↔ C.SchemeSpecCondition_5 {x.valuationLtOne_4} O := by
    constructor
    · intro h
      obtain ⟨V, κ, L, _, _, _, ρ, φ, hk⟩ := (b.dimensionInProof_53 F C w O hO).1 h
      obtain ⟨j, hj⟩ := (b.dimensionInProof_6 F C).1 x
      have hg := (b.words' F C).2.2.1
      obtain ⟨μ, Φ, -, -, hn⟩ :=
        filterInProof_3 F C.field C.genus w O j hO hg hj.1 V φ ⟨κ, L, _, _, _, ρ, hk⟩
      obtain ⟨f, -, -, -, hf⟩ := hn (2 * C.genus + 1) (by omega)
      have hw : ValuationSubringOrderCondition_3 C.genus w.1 O j (valuationSubringFunctionField ((evalEqZero C x).Δ : Set C.X)) := by
        have : Subsingleton (existsCharZeroIsAlgClosed_2 O f.1 ⧸ (⊤ : Ideal (existsCharZeroIsAlgClosed_2 O f.1))) :=
          Ideal.Quotient.subsingleton_iff.2 rfl
        refine ⟨V, f, hf (by omega), ⊤, fun _ => ?_, formallyUnramifiedInProof.1, formallyUnramifiedInProof.2⟩
        simp [valuationSubringFunctionField]
      exact (finitePlaceIffField C x O).1 (filterTopFilter_3 F (evalEqZero C x) w O j hO hj hw)
    · rintro ⟨𝒳, Z, t, i, z, hs, hp, hpb, -, -, -⟩
      exact ⟨𝒳, t, i, hs, hp, hpb⟩
  refine ⟨first, fun j hg hj => ?_⟩
  have hI : (evalEqZero C x).SubalgebraCondition_2 j ⊤ := by
    intro f a _
    simp
  rw [first, ← finitePlaceIffField, (topFilter_4 F (evalEqZero C x) w O hO).1 j ⊤ hg hj hI]
  constructor
  · rintro ⟨ι, μ, O', B, h1, h2, h3, h4, h5, -, -⟩
    exact ⟨ι, μ, O', B, h1, h2, h3, h4, h5⟩
  · rintro ⟨ι, μ, O', B, h1, h2, h3, h4, h5⟩
    have : Subsingleton (B ⧸ (⊤ : Ideal (regularOff j)).comap B.val) :=
      Ideal.Quotient.subsingleton_iff.2 (Ideal.comap_top)
    exact ⟨ι, μ, O', B, h1, h2, h3, h4, h5, formallyUnramifiedInProof.1, formallyUnramifiedInProof.2⟩

end Arithmetic.SmoothCurve
