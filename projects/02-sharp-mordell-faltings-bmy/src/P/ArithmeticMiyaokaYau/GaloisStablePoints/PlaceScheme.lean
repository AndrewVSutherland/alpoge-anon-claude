import P.ArithmeticMiyaokaYau.GaloisStablePoints.ArithmeticEffectiveFormCondition
import P.ArithmeticMiyaokaYau.PlaceIntegrality.ConeFintypeDecEqLabelDataDone

noncomputable section

namespace Arithmetic.Parshin.ConeFintypeDecEqLabelData.SubResPrimesWordData

open Module FunctionFieldCurves IntermediateField NumberField DynamicalSetting PluricanonicalDegree Polynomial EffectiveFormImpl
open SmoothCurve (embeddingInProof IsPullbackSpecCondition CoeffConditionCondition supportLogHeight)
open scoped Classical

theorem funPropOnePos (smoothCurve_4 : SmoothCurve.PerfectFieldIsAlgebraicCondition) (hPL : NumberFieldPlaceCondition) (cardFinset_2 : LamFrameCondition) (hTr : ArithmeticAbelianHeightsCondition_23)
    (sumElimInProof_5 : EtaleCoordinatesCoordConstPrimesData) : LamFrameCondition_3 := by
  obtain ⟨c₁, t₁, cardFinset_2⟩ := cardFinset_2
  refine ⟨fun p => c₁ (p.1, (p.1 + 1) ^ 2, 1, p.2.1, p.2.2), by fun_prop, fun N₀ g ε hε => ?_⟩
  obtain ⟨A, e₁, hA⟩ := cardFinset_2 N₀ ((N₀ + 1) ^ 2) 1 g ε hε (by nlinarith) one_pos
  refine ⟨A, e₁, ?_⟩
  clear e₁
  intro F K _ _ _ _ _ _ C j hcongInProof_4 n P X s b V toSInProof hspanFinrank_4 hFormHeightIdentity_2 h hh
  obtain ⟨f, Z, hf, hspanImpl, hV⟩ := hFormHeightIdentity_2
  obtain ⟨Z', hZ'⟩ := hA F K n P X s b f hspanFinrank_4 hf hspanImpl
  obtain ⟨E, _, _, _, hFE, hZE⟩ := (hPL.plain F).2.1 (Z ∪ Z')
  obtain ⟨T, -⟩ := hPL.ext E
  obtain ⟨γ, γ', hHZ_3, hlowImpl⟩ := hZ' E hFE (fun a ha => hZE a (by simp [ha])) T
  have hupImpl := hV E T (fun a ha => hZE a (by simp [ha]))
  let _ : Algebra F E := (onePosHspan.supIdentity hFE).toAlgebra
  have hcomp : ∀ a : F, up (algebraMap F E a) = up a := onePosHspan.algebraMapIdentity_67 hFE
  obtain ⟨⟨C', p, hp⟩, -⟩ := smoothCurve_4 F E C
  obtain ⟨j', hHcomp_2, hPowIdentity_96⟩ := sumElimInProof_5 F K C j hcongInProof_4 n P toSInProof E C' p hcomp hp
  have hXE : P.RationalPointInProof E X.x := by
    intro σ hσ
    apply hspanFinrank_4.rat σ
    intro a
    obtain ⟨c, hc⟩ := hFE _ ⟨a, rfl⟩
    rw [← hc, hσ c]
  have hX : X.x ∈ Set.range j' := (hPowIdentity_96 _).1 hXE
  have hvol := (hTr E K C' j' hHcomp_2 X 1 (finrank F E * h) hX one_pos).1 (hh E C' p hp)
  have hsetImpl : {y | P.RationalPointInProof E y} = Set.range j' := Set.ext hPowIdentity_96
  rw [hsetImpl] at hHZ_3
  have hle := hvol g f γ γ' hHZ_3
  have hmul : (finrank ℚ E : ℝ) = finrank ℚ F * finrank F E := by
    rw [← Module.finrank_mul_finrank ℚ F E]; push_cast; ring
  have hpos : (0 : ℝ) < finrank F E := by exact_mod_cast Module.finrank_pos
  have key : (finrank F E : ℝ) * (finrank ℚ F * V) ≤
      (finrank F E : ℝ) * (h + finrank ℚ F * (ε * ht b + A)) := by
    rw [hmul] at hupImpl hlowImpl
    nlinarith
  exact le_of_mul_le_mul_left key hpos

end Arithmetic.Parshin.ConeFintypeDecEqLabelData.SubResPrimesWordData

namespace Arithmetic.EffectiveFormImpl

open Parshin Parshin.ConeFintypeDecEqLabelData

theorem placeScheme_2 : LocConditionSubmoduleCondition := fun g l =>
  SubResPrimesWordData.funPropOnePos g.change g.place l (letIField g.aevalEqAlgebraMap g.place g.schemeInProof g.schemeInProof_5 g.detIdentityLeM g.schemeInProof_8 g.schemeInProof_3 g.schemeInProof_4
    g.schemeInProof_9 (schemeCondition_2 g.schemeInProof)) (hcompOfAlgebraMapEq g.schemeInProof g.place)

end Arithmetic.EffectiveFormImpl
