import P.FixedDegreeWittMethod.BoundedDegreePolynomials.CardConditionEvalCondition

noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial Arithmetic.V Arithmetic.V.GrowthSteps Arithmetic.V.EffectiveForm SumAssocPolyTheory

theorem cardCondition_15 (hcard : CardCondition_27) (hfb : MvPolynomialBoundedDegreeCondition_9)
    (hubImpl : CardConditionBoundedDegreeCondition) (hdb : CardConditionBoundedDegreeCondition_8) (hln : CardConditionBoundedDegreeCondition_4)
    (hcnImpl : CardConditionBoundedDegreeCondition_2) (hgn : CardConditionBoundedDegreeCondition_5) (depGt_2 : CardConditionBoundedDegreeCondition_7) (getDInProof_2 : BoundedDegreeValuationIdentity)
    (hfe : ArithmeticFixedDegreeCondition_3) (hfr : DerivationPolyCondition) (hje : EvalDerivationCondition) (hreImpl : DerivationCoordCondition)
    (hul : CardConditionDerivationCondition) (huf : CardConditionDerivationCondition_2) (hugImpl : CardConditionDerivationCondition_3)
    (hIdealGtElim : CardConditionBoundedDegreeCondition_3) (maxInProof_112 : CardConditionBoundedDegreeCondition_6) (hunImpl : CardConditionDerivationCondition_4) (hfp : IterateClassCondition)
    (hfd : CardConditionEvalCondition_2) (hfl : CardConditionEvalCondition) (hfc : CardConditionEvalCondition_3) : CardConditionLenConditionCondition_2 := by
  intro hL s r D W T θ e t g φ _ P 𝓛 hN hS hg
  classical
  have hsetImpl : CardCondition_19 D W T θ e t g P 𝓛 := ⟨hN, hS, hg⟩
  obtain ⟨hD, hValuationIdentity⟩ := hdb hL hfb hubImpl s r D W T θ e t g φ P 𝓛 hsetImpl
  obtain ⟨-, -, hu, hvImpl, htriImpl, hradImpl, hloc, hinv, hend⟩ := hln hL s r D W T θ e t g φ P 𝓛 hsetImpl
  obtain ⟨hNormLeX, hSphereMembership⟩ := getDInProof_2 s r D W T θ e t g φ P 𝓛 hValuationIdentity hu hvImpl htriImpl hradImpl hloc hinv hend
    (hcnImpl hL s r D W T θ e t g φ P 𝓛 hsetImpl) (hgn hL s r D W T θ e t g φ P 𝓛 hsetImpl)
  refine ⟨ArithmeticFixedDegreeCarrier s r φ, inferInstance, subInProof_9 P 𝓛 D W T e t g, hcard s r φ,
    ⟨hD, fun j f i => hNormLeX _ _ _, fun j f => hSphereMembership _ _, depGt_2 hL s r D W T θ e t g φ P 𝓛 hsetImpl⟩,
    ?_, ?_⟩
  · intro R _ c x E hE q q'
    have hl := hul hfe s r D W T θ e t g φ P 𝓛 hsetImpl R c x E hE
    have hf := huf hfe hfr s r D W T θ e t g φ P 𝓛 hsetImpl R c x E hE
    have hCastLeIdentity_3 := hugImpl hfe s r D W T θ e t g φ P 𝓛 hsetImpl R c x E hE
    have hu' := hIdealGtElim hfe hfr hje s r D W T θ e t g φ P 𝓛 hsetImpl hValuationIdentity R c x E hE
    refine ⟨derivationCoord P 𝓛 D W T e t g c x E,
      ⟨hl.1, fun f => ⟨(hl.2 f).1, (hl.2 f).2, fun j => ⟨(hf f j).1, (hf f j).2.1, (hf f j).2.2,
        hCastLeIdentity_3 f j⟩⟩⟩, hu'.1, hu'.2,
      maxInProof_112 hfe s r D W T θ e t g φ P 𝓛 hsetImpl hValuationIdentity hNormLeX R c x E hE,
      hunImpl hfe s r D W T θ e t g φ P 𝓛 hsetImpl R c x E hE,
      hreImpl s r φ R 𝓛 c x _ (fun _ => rfl) (fun _ _ => rfl)⟩
  · intro F _ c z q hF hU hJImpl hE
    have hδ := hfd hfr hje s r D W T θ e t g φ P 𝓛 hsetImpl F c z hU hJImpl
    have hLogGt := hfl hfe hfr hje hfd s r D W T θ e t g φ P 𝓛 hsetImpl F c z hF hU hJImpl
    have hcol := hfc hfe hfr hje hfd s r D W T θ e t g φ P 𝓛 hsetImpl F c z hF hU hJImpl
    refine ⟨algHomLiftEquiv z, hfp s r φ F P z q hE, hδ, fun j f => ⟨(hLogGt (j.getD 0) f).2.2.2.2 j, ?_⟩,
      fun i => (hreImpl s r φ F 𝓛 c (algHomLiftEquiv z) z (fun l => ?_) (fun l k => ?_) i).symm⟩
    · rintro (((o | l) | ⟨_ | l, i⟩) | o)
      · exact (hLogGt (j.getD 0) f).1 o
      · exact (hLogGt (j.getD 0) f).2.1 l
      · exact (hLogGt (j.getD 0) f).2.2.1 i
      · exact hcol (j.getD 0) f l i
      · exact (hLogGt (j.getD 0) f).2.2.2.1 o
    · simp [coordImpl, algHomLiftEquiv, derivationInProof_2]
    · simp [polyInProof, algHomLiftEquiv, derivationInProof_2]

end Arithmetic.FixedDegree
