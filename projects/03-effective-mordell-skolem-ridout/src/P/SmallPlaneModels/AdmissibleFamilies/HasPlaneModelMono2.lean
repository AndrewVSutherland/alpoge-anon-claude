module
public import P.SmallPlaneModels.AdmissibleFamilies.SubmoduleReductionDataMono
public import P.SmallPlaneModels.AdmissibleFamilies.ExistsMax

@[expose] public section

noncomputable section

namespace Arithmetic.CurveReduction

open NumberField IsDedekindDomain AbcStatement Module

private lemma HasPlaneModel.mono {F : Type} [Field F] [NumberField F] {K : Type} [Field K] [Algebra F K] {n : ℕ}
    {B B' : ℝ} (h : HasPlaneModel F K n B) (hB : B ≤ B') : HasPlaneModel F K n B' := by
  obtain ⟨z, G, hz, hG, hzG, hdegImpl, hFinrankIdentity⟩ := h
  exact ⟨z, G, hz, hG, hzG, hdegImpl, hFinrankIdentity.trans hB⟩

theorem existsSizeHC (h : SizeCondition) : ArithmeticCondition_180 := by
  intro g d hg
  obtain ⟨c, C, -, hadm⟩ := h.existsSize (d := d) hg
  obtain ⟨C', hC', hpmImpl⟩ := existsMax hg d
  refine ⟨C' * max 1 C * (1 + Real.log c.factorial), ?_⟩
  intro F _ _ hd K L _ _ _ _ _ _ _ _ _ _ hgen S hS
  obtain ⟨S', hMaxIdentity_7, hCardDistinct, hsize⟩ := asIdealLeLog c S
  obtain ⟨x, hx, r, J, e, he⟩ :=
    existsTranscendentalAlgebraicClosure hg F hd K L hgen S' fun l hl => hS l fun h => hl (hMaxIdentity_7 h)
  obtain ⟨e', heImpl⟩ := hadm (BaseRedAlgebraMapOnFunData.mk F K L hd hgen x hx S' r) hCardDistinct ⟨J, e, he⟩
  refine (hpmImpl _ _ e' heImpl.toSpanEqSubmoduleSpanReductionData).mono ?_
  have h1 := oneBound_74 S'
  have hmax : max 1 (C * conductorSize F S') ≤ max 1 C * conductorSize F S' :=
    max_le (by nlinarith [le_max_left 1 C]) (by nlinarith [le_max_right 1 C])
  calc C' * max 1 (C * conductorSize F S') ≤ C' * (max 1 C * conductorSize F S') :=
        mul_le_mul_of_nonneg_left hmax hC'
    _ ≤ C' * (max 1 C * ((1 + Real.log c.factorial) * conductorSize F S)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsize (by positivity)) hC'
    _ = C' * max 1 C * (1 + Real.log c.factorial) * conductorSize F S := by ring

end Arithmetic.CurveReduction
