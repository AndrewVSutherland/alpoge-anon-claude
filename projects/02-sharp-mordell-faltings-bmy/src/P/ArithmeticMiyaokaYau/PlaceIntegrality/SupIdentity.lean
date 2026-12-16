import P.ArithmeticMiyaokaYau.PlaceIntegrality.SchemeFrame

noncomputable section

namespace Arithmetic.Parshin.ConeFintypeDecEqLabelData

open Module FunctionFieldCurves IntermediateField NumberField DynamicalSetting PluricanonicalDegree Polynomial
open SmoothCurve (embeddingInProof IsPullbackSpecCondition CoeffConditionCondition supportLogHeight)
open scoped Classical

namespace onePosHspan

variable {F E : Type} [Field F] [Field E] [Algebra F AlgebraicClosureCarrier] [Algebra E AlgebraicClosureCarrier]

def comapEqValuation (hFE : subalgebraInProof F ≤ subalgebraInProof E) (a : F) : E := (hFE _ ⟨a, rfl⟩ : subalgebraInProof E (up a)).choose

theorem algebraMapIdentity_341 (hFE : subalgebraInProof F ≤ subalgebraInProof E) (a : F) :
    algebraMap E AlgebraicClosureCarrier (comapEqValuation hFE a) = algebraMap F AlgebraicClosureCarrier a :=
  (hFE _ ⟨a, rfl⟩ : subalgebraInProof E (up a)).choose_spec

def supIdentity (hFE : subalgebraInProof F ≤ subalgebraInProof E) : F →+* E where
  toFun := comapEqValuation hFE
  map_one' := (algebraMap E AlgebraicClosureCarrier).injective (by rw [algebraMapIdentity_341, map_one, map_one])
  map_mul' a b := (algebraMap E AlgebraicClosureCarrier).injective (by
    rw [map_mul, algebraMapIdentity_341, algebraMapIdentity_341, algebraMapIdentity_341, map_mul])
  map_zero' := (algebraMap E AlgebraicClosureCarrier).injective (by rw [algebraMapIdentity_341, map_zero, map_zero])
  map_add' a b := (algebraMap E AlgebraicClosureCarrier).injective (by
    rw [map_add, algebraMapIdentity_341, algebraMapIdentity_341, algebraMapIdentity_341, map_add])

theorem algebraMapIdentity_67 (hFE : subalgebraInProof F ≤ subalgebraInProof E) (a : F) : up (supIdentity hFE a) = up a := algebraMapIdentity_341 hFE a

end onePosHspan

theorem onePosHspan : FilterConditionCondition := by
  intro smoothCurve_4 hPL cardFinset_2 hTr sumElimInProof_5 N₀ g ε hε
  obtain ⟨A, hA⟩ := cardFinset_2 N₀ ((N₀ + 1) ^ 2) 1 g ε hε (by nlinarith) one_pos
  refine ⟨A, ?_⟩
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

end Arithmetic.Parshin.ConeFintypeDecEqLabelData
