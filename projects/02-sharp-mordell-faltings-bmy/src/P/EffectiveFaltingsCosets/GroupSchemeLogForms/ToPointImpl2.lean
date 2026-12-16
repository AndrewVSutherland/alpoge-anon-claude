module
public import P.EffectiveFaltingsCosets.GroupSchemeLogForms.HgoodMono
public import P.EffectiveFaltingsCosets.GroupSchemeLogForms.CorollariesLogCotangentCondition

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open MvPolynomial

namespace CorollariesLogCotangentCondition_31
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} (T : MvPolynomialGroupMapIdDualNumberData ρ)
  {L : Type} [Field L] [Algebra k L] {ω : LogForms ρ}

theorem mvPolynomialIdentity_10 (hρ : Homogeneous ρ) (hΛ : ∀ b, ω.Λ b = ∅ ↔ T.CommGroupTopologicalSpaceOpenData b) (P : T.Pt L) :
    ∃ (P' : ω.Point L) (x : Fin (r + 1) → L), P'.SrcCompatAevalIffTgtData x ∧ T.SrcCompatAevalIffTgtData P x := by
  obtain ⟨j, x, hx⟩ := T.cover P
  have h1 := T.relativeInequalityAtIff hx
  obtain ⟨P', hP'⟩ := LogForms.Point.existsPoint (ω := ω) hρ h1.2 ⟨j, (hΛ j).mpr (T.rangeInProof hx), by simp [h1.1]⟩
  exact ⟨P', x, hP', LiftPairCondition.oneNeZeroInProof_3 T hx⟩

def toPointImpl (hρ : Homogeneous ρ) (hΛ : ∀ b, ω.Λ b = ∅ ↔ T.CommGroupTopologicalSpaceOpenData b) (P : T.Pt L) : ω.Point L :=
  (mvPolynomialIdentity_10 T hρ hΛ P).choose

theorem iffPointConst (hρ : Homogeneous ρ) (hΛ : ∀ b, ω.Λ b = ∅ ↔ T.CommGroupTopologicalSpaceOpenData b) (P : T.Pt L)
    (x : Fin (r + 1) → L) : (toPointImpl T hρ hΛ P).SrcCompatAevalIffTgtData x ↔ T.SrcCompatAevalIffTgtData P x := by
  obtain ⟨x₀, h1, h2⟩ := (mvPolynomialIdentity_10 T hρ hΛ P).choose_spec
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨u, hu, rfl⟩ := LogForms.Point.SrcCompatAevalIffTgtData.existsAlgebraMapRange h1 h
    exact LiftPairCondition.constInProof_3 T h2 hu
  · obtain ⟨u, hu, rfl⟩ := LiftPairCondition.uDistinct_2 T h2 h
    exact h1.smul hu

theorem bijectiveInProof_8 (hρ : Homogeneous ρ) (hΛ : ∀ b, ω.Λ b = ∅ ↔ T.CommGroupTopologicalSpaceOpenData b) :
    Function.Bijective (toPointImpl (L := L) T hρ hΛ) := by
  refine ⟨fun P Q hPQ => ?_, fun P' => ?_⟩
  · obtain ⟨x, h1, h2⟩ := (mvPolynomialIdentity_10 T hρ hΛ P).choose_spec
    have h3 : (toPointImpl T hρ hΛ Q).SrcCompatAevalIffTgtData x := hPQ ▸ h1
    exact LiftPairCondition.pEqQ_7 T h2 ((iffPointConst T hρ hΛ Q x).mp h3)
  · have hrep := LogForms.Point.repInProof P'
    obtain ⟨j, hj, hj'⟩ := P'.2.2
    have hvImpl := hrep.smul (inv_ne_zero hj')
    obtain ⟨P, hP⟩ := T.existsRelativeInequalityAt ((hΛ j).mp hj) (by simp [hj']) (hvImpl.aevalIffEval hρ)
    exact ⟨P, LogForms.Point.SrcCompatAevalIffTgtData.ext ((iffPointConst T hρ hΛ P _).mpr (LiftPairCondition.oneNeZeroInProof_3 T hP)) hvImpl⟩

def toAffinePoint_23 (hρ : Homogeneous ρ) (hΛ : ∀ b, ω.Λ b = ∅ ↔ T.CommGroupTopologicalSpaceOpenData b) : T.Pt L ≃ ω.Point L :=
  Equiv.ofBijective _ (bijectiveInProof_8 T hρ hΛ)

end CorollariesLogCotangentCondition_31

theorem mvPolynomialCast_2 : CorollariesLogCotangentCondition_31 := by
  intro hF hC hL k _ r ι ρ hρ T o e h0 ω h hΛ groupInProof_3
  set c : Fin (r + 1) → Fin (r + 1) → Fin (r + 1) → MvPolynomial (Fin (r + 1)) k := fun a => ω.c (a.cast h.symm)
  have hc : ∀ (L : Type) [Field L] [Algebra k L] a b (x : Fin (r + 1) → L) (D : L → L),
      ω.value a b x D = ∑ l, aeval x (c (a.cast h) b l) * D (x l) := fun _ _ _ _ _ _ _ => by
    simp [c, LogForms.value]
  have hValueNonneg_27 := hΛ
  have ht := (hF k r ι ρ T o e h0).1
  obtain ⟨n, law, hPowEqMatrix⟩ := hL k r ι ρ T
  let E : ∀ (L : Type) [Field L] [Algebra k L], T.Pt L ≃ ω.Point L := fun L _ _ =>
    CorollariesLogCotangentCondition_31.toAffinePoint_23 T hρ hValueNonneg_27
  have hE : ∀ (L : Type) [Field L] [Algebra k L] (P : T.Pt L) x, (E L P).SrcCompatAevalIffTgtData x ↔ T.SrcCompatAevalIffTgtData P x := fun L _ _ P x =>
    CorollariesLogCotangentCondition_31.iffPointConst T hρ hValueNonneg_27 P x
  have hEImpl : ∀ (L : Type) [Field L] [Algebra k L] (P : ω.Point L) x, P.SrcCompatAevalIffTgtData x → T.SrcCompatAevalIffTgtData ((E L).symm P) x :=
    fun L _ _ P x h => (hE L _ x).mp (by rwa [Equiv.apply_symm_apply])
  have hat : ∀ (L : Type) [Field L] [Algebra k L] (P : T.Pt L) (b : Fin (r + 1)) x, T.SrcCompatAevalIffTgtData P x → ω.AevalCondition b x →
      T.RelativeInequalityAt P b x := fun L _ _ P b x h hb => by
    simpa [hb.2.1] using MvPolynomialLawCondition.relativeInequalityAt_4 T h ((hValueNonneg_27 b).mp hb.1) (by simp [hb.2.1])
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
        simp only [hc]
        exact LiftPairCondition.aevalIdentity_88 T h0 ht groupInProof_3 (hat L _ o₁ x (hEImpl L P x hP) h₁) (hat L _ o₂ y (hEImpl L Q y hQ) h₂)
          (hat L _ curInProof z ((hE L _ z).mp hz) h₃) _ D }
  refine ⟨G, fun L _ _ b x hx D hD l => ?_, fun L _ _ b x hx a D D' => ?_, fun L _ _ => ?_⟩
  · obtain ⟨P, hP⟩ := T.existsRelativeInequalityAt ((hValueNonneg_27 b).mp hx.1) hx.2.1 hx.2.2
    refine LiftPairCondition.dEqZero T h0 groupInProof_3 hP D (fun a => ?_) l
    simpa [hc] using hD (a.cast h.symm)
  · simp only [hc]
    exact hC k r ι ρ T o e c h0 ht groupInProof_3 L b x ((hValueNonneg_27 b).mp hx.1) hx.2.1 hx.2.2 _ D D'
  · refine ⟨{ E L with map_add' := fun P Q => ?_ }, fun P x => hE L P x⟩
    show E L (P + Q) = E L ((E L).symm (E L P) + (E L).symm (E L Q))
    simp

end Corollaries.LogCotangent
