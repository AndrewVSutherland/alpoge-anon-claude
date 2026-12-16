module
public import P.EffectiveFaltingsCosets.GroupSchemeLogForms.AevalEqLogValue

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open MvPolynomial

theorem hgoodMono : LiftPairCondition := by
  intro hF hC hL k _ r ι ρ hρ T hT
  obtain ⟨o, e, h0⟩ := T.cover (0 : T.Pt k)
  obtain ⟨ht, M, c, hhom, hradImpl, groupInProof_3⟩ := hF k r ι ρ T o e h0
  obtain ⟨n, law, hPowEqMatrix⟩ := hL k r ι ρ T
  let ω : LogForms ρ :=
    { M := M, g := r + 1, c := c, Λ := fun _ => ∅, homogeneous := hhom
      unit := fun L _ _ x _ _ b _ l hl => absurd hl (Finset.notMem_empty l)
      radial := fun L _ _ x _ _ a b hb => by
        have h1 : ∑ l, aeval x (c a b l) * x l = 0 := by simpa using congrArg (aeval x) (hradImpl a b)
        simp [logValue, h1]
      glue := fun L _ _ x y hxy _ a b b' hb hb' => by
        rw [← LiftPairCondition.aevalEqLogValue (hhom a b) (hradImpl a b) hb,
          ← LiftPairCondition.aevalEqLogValue (hhom a b') (hradImpl a b') hb']
        exact LiftPairCondition.linearIndependentIdentity T hρ hT groupInProof_3 hxy hb hb' a }
  have hΛ : ∀ b, ω.Λ b = ∅ := fun _ => rfl
  let E : ∀ (L : Type) [Field L] [Algebra k L], T.Pt L ≃ ω.Point L := fun L _ _ =>
    LiftPairCondition.toAffinePoint_23 T hρ hΛ hT
  have hE : ∀ (L : Type) [Field L] [Algebra k L] (P : T.Pt L) x, (E L P).SrcCompatAevalIffTgtData x ↔ T.SrcCompatAevalIffTgtData P x := fun L _ _ P x =>
    LiftPairCondition.iffHj T hρ hΛ hT P x
  have hEImpl : ∀ (L : Type) [Field L] [Algebra k L] (P : ω.Point L) x, P.SrcCompatAevalIffTgtData x → T.SrcCompatAevalIffTgtData ((E L).symm P) x :=
    fun L _ _ P x h => (hE L _ x).mp (by rwa [Equiv.apply_symm_apply])
  have hat : ∀ (L : Type) [Field L] [Algebra k L] (P : T.Pt L) (b : Fin (r + 1)) x, T.SrcCompatAevalIffTgtData P x → ω.AevalCondition b x →
      T.RelativeInequalityAt P b x := fun L _ _ P b x h hb => by
    simpa [hb.2.1] using MvPolynomialLawCondition.relativeInequalityAt_4 T h (hT b) (by simp [hb.2.1])
  let grp : ∀ (L : Type) [Field L] [Algebra k L], AddCommGroup (ω.Point L) := fun L _ _ => (E L).symm.addCommGroup
  have hsub : ∀ (L : Type) [Field L] [Algebra k L] (P Q : ω.Point L),
      (grp L).sub P Q = E L ((E L).symm P - (E L).symm Q) := fun _ _ _ _ _ => rfl
  let G : ω.GroupLaw :=
    { group := grp, n := n, law := law
      complete := fun L _ _ P Q x y hP hQ => (hPowEqMatrix L _ _ x y (hEImpl L P x hP) (hEImpl L Q y hQ)).1
      sound := fun L _ _ P Q x y hP hQ j l h => by
        rw [hsub]
        exact (hE L _ _).mpr ((hPowEqMatrix L _ _ x y (hEImpl L P x hP) (hEImpl L Q y hQ)).2 j l h)
      invariant := fun L _ _ P Q x y z o₁ o₂ curInProof hP hQ hz h₁ h₂ h₃ a D => by
        rw [hsub] at hz
        exact LiftPairCondition.aevalIdentity_88 T h0 ht groupInProof_3 (hat L _ o₁ x (hEImpl L P x hP) h₁) (hat L _ o₂ y (hEImpl L Q y hQ) h₂)
          (hat L _ curInProof z ((hE L _ z).mp hz) h₃) a D }
  refine ⟨ω, G, fun L _ _ b x hx D hD l => ?_, fun L _ _ b x hx a D D' => ?_, hΛ, fun L _ _ => ?_⟩
  · obtain ⟨P, hP⟩ := T.existsRelativeInequalityAt (hT b) hx.2.1 hx.2.2
    exact LiftPairCondition.dEqZero T h0 groupInProof_3 hP D hD l
  · exact hC k r ι ρ T o e c h0 ht groupInProof_3 L b x (hT b) hx.2.1 hx.2.2 a D D'
  · refine ⟨{ E L with map_add' := fun P Q => ?_ }, fun P x => hE L P x⟩
    show E L (P + Q) = E L ((E L).symm (E L P) + (E L).symm (E L Q))
    simp

end Corollaries.LogCotangent
