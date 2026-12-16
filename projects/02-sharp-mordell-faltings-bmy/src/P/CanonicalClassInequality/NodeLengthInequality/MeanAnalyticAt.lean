import P.CanonicalClassInequality.NodeLengthInequality.Uniform
import P.CanonicalClassInequality.NodeLengthInequality.ToFunMatrixZMod

noncomputable section

namespace Arithmetic.Parshin.CanonicalClassInequality

open Module FunctionFieldCurves IntermediateField Parshin.NodalReduction
open scoped NNReal Classical Matrix

theorem meanAnalyticAt : PrimeConditionCondition_20 := by
  intro k hC hH hD hN hV L Ω F _ _ _ _ _ _ t hb hg ρ r E η ξ hE K _ _ _ _ hK B hI n d z e hd hz hInlIdentityIdentity m1 prodEqMul maxLeMaxRightMap
  have aevalEqZero := k.meanInProof hb
  obtain ⟨⟨analyticAtInProof, l1⟩, hh⟩ := hH L Ω F t hb hg ρ r E η ξ hE
  obtain ⟨⟨s0, s1⟩, ⟨g0Impl, g1⟩, -⟩ := hh n d hd
  obtain ⟨c1, c2, c3Impl⟩ := hN L Ω F t hb hg ρ r E η ξ hE K hK B hI
  have hn : (0 : ℝ) < finrank Ω⟮E.X.x⟯ F := by exact_mod_cast (hC L Ω F t hb hg ρ r E η ξ hE).2.1
  have dot := hD L Ω F t hb hg ρ r E η ξ hE K hK B hI n d hd
  have d1 := dot _ _ _ z g0Impl g1 hz m1
  have d2 := dot _ _ _ 0 s0 s1 oneNeZeroMap prodEqMul
  have d3 := dot _ _ _ 0 analyticAtInProof l1 oneNeZeroMap maxLeMaxRightMap
  rw [aevalEqZero.vInProof.aevalIff] at d2 d3
  have finInProof_2 : ∀ (ι : Type) [Fintype ι] (s : ι → K), s ≠ 0 → EffectiveFormCondition L Ω B (idealInclusion s) := fun ι _ s hs => by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hs
    rw [idealInclusion, dif_pos ⟨s i, by simp, hi⟩]
    exact hI.finInProof_2 _
  have hIdealInclusionIdentity_11 : ∀ (ι : Type) [Fintype ι] (s : ι → F), s ≠ 0 → EffectiveFormCondition L Ω B (idealInclusion (algebraMap F K ∘ s)) := fun ι _ s hs =>
    finInProof_2 _ _ fun h => hs (funext fun i => by simpa using congrFun h i)
  have hf : EffectiveFormCondition L Ω B (ringHomBound K t) := finInProof_2 _ _ (Function.ne_iff.2 ⟨0, by simp⟩)
  have MatrixDetCondition_4 : B (continuousGtFderiv K d) (polynomialInProof_5 t K E d) = 0 :=
    le_antisymm (hI.symm _ _ ▸ nonpos_of_mul_nonpos_right d2 hn) (hIdealInclusionIdentity_11 _ _ s0 _ hInlIdentityIdentity)
  have lF : B (idealInclusion (algebraMap F K ∘ fun q : E.l => q.1)) (polynomialInProof_5 t K E d) = 0 :=
    le_antisymm (hI.symm _ _ ▸ nonpos_of_mul_nonpos_right d3 hn) (hIdealInclusionIdentity_11 _ _ analyticAtInProof _ hInlIdentityIdentity)
  have submoduleZMod_2 : B (ringHomBound K t) (polynomialInProof_5 t K E d) = 0 := by
    have f1 := (hI.aevalEqAlgebraMap F _ rfl _ _ s0).fibre
    have f2 := (hI.aevalEqAlgebraMap F _ rfl _ _ g0Impl).fibre
    rw [s1, EqnLocallyOpensToBaseData.minpolyLeNatDegree, k.aevalEqAlgebraMap.ratFunc_7] at f1
    rw [g1, EqnLocallyOpensToBaseData.minpolyLeNatDegree, k.aevalEqAlgebraMap.ratFunc_7] at f2
    refine mul_left_cancel₀ hn.ne' ?_
    rw [polynomialInProof_5, map_sub, map_add, mul_sub, mul_add, c3Impl, continuousGtFderiv, f1, f2]
    push_cast
    ring
  have SubSubalgebraCondition : B (algebraMapInProof t K E) (polynomialInProof_5 t K E d) = 0 := by
    rw [algebraMapInProof, LinearMap.map_smul₂, LinearMap.map_sub₂, LinearMap.map_smul₂, lF, submoduleZMod_2]
    simp
  have hχ : (0 : ℝ) < 2 * genusImpl Ω F - 2 := by
    have : (2 : ℝ) ≤ genusImpl Ω F := by exact_mod_cast hg
    linarith
  obtain ⟨C, hC'⟩ := k.family L Ω F t hb E.X
  refine ⟨fun N hN' => ?_, c1, c2, (mul_pos_iff_of_pos_left hn).1 (c3Impl ▸ hχ), ?_, submoduleZMod_2, ?_, SubSubalgebraCondition, ?_⟩
  · rw [LinearMap.map_add₂, LinearMap.map_smul₂]
    exact add_nonneg (hIdealInclusionIdentity_11 _ _ s0 _ hN') (smul_nonneg (Nat.cast_nonneg e) (hf _ hN'))
  · exact nonneg_of_mul_nonneg_right
      ((k.positivity L Ω F t hb hg C).1.trans (hV L Ω F t hb hg ρ r E η ξ hE K hK B hI C hC')) hn
  · rw [LinearMap.map_add₂, LinearMap.map_smul₂, MatrixDetCondition_4, submoduleZMod_2]
    simp
  · have : B (polynomialInProof_5 t K E d) (polynomialInProof_5 t K E d) = -B (polynomialInProof_5 t K E d) (idealInclusion (algebraMap F K ∘ fun i : d => i.1.g.2)) := by
      nth_rewrite 2 [polynomialInProof_5]
      rw [map_sub, map_add, hI.symm _ (continuousGtFderiv K d), hI.symm _ (algebraMapInProof t K E), MatrixDetCondition_4, SubSubalgebraCondition]
      ring
    rw [this, neg_le_neg_iff, le_div_iff₀' hn]
    exact d1

end Arithmetic.Parshin.CanonicalClassInequality
