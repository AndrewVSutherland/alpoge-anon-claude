import P.FunctionFieldValuations.UltraproductFunctionFields.BoundedDegree
import P.FunctionFieldValuations.UltraproductFunctionFields.UltrafilterFunctionField

noncomputable section
namespace Arithmetic.FunctionFieldValuations.SubringMapsCondition
open CategoryTheory AlgebraicGeometry Module IntermediateField Filter KaehlerDifferential
open SmoothCurve SmoothCurve.NodalFamilyLemmas SmoothCurve.FamilyHeightBounds

namespace PresentationCancelEpiTheory
open FunctionFieldEqInvOfMulEqOneRightTheory

theorem fieldIdentity {Φ : WeilFamily} {y : Φ.X} (h : Φ.LocalRingCondition_2 y) (h' : y ∉ Set.range Φ.z) : ∃ u f g : Φ.K,
    D (Base Φ.π) Φ.K f = g • Φ.θ ∧ f ∈ localRing y ∧ IsFrame y Φ.s u ∧ IsFrame y Φ.r (u * g ^ Φ.k) := by
  obtain ⟨f, m, e, s, valuationIdentity_15⟩ := h
  obtain ⟨u, u1, primrecGtUnpair, j, wittVector⟩ := Φ.presentation y
  have isUnitMemMaximalIdeal := ((filterUpwardsMemNhds locInProof_2 Φ.toPointedFamily).2.2 _).2.2 h'
  have un := valuationIdentity_14 valuationIdentity_15 isUnitMemMaximalIdeal
  have up : IsUnitAt y ((e * Φ.f y) ^ Φ.k) :=
    ⟨pow_ne_zero _ un.1, pow_mem un.2.1 _, inv_pow (e * Φ.f y) Φ.k ▸ pow_mem un.2.2 _⟩
  have eq : ∀ j, u * (e * Φ.c y) ^ Φ.k * Φ.r j = (e * Φ.f y) ^ Φ.k * (u * Φ.valuationBound_8 y ^ Φ.k * Φ.r j) := fun j => by
    have := isUnitMemMaximalIdeal.1
    simp only [PointedFamily.valuationBound_8, mul_pow, div_pow]
    field_simp
  exact ⟨u, f, _, s, m, u1, fun j => eq j ▸ mul_mem up.2.1 (primrecGtUnpair j), j, eq j ▸ valuationIdentity_14 up wittVector⟩

end PresentationCancelEpiTheory

open FunctionFieldEqInvOfMulEqOneRightTheory in
theorem locAlgebraMap (_ : ValuationData_3) : PrimeCharPCondition := by
  intro K Ω _ _ _ _ Φ δ S L d μ hvImpl hd
  obtain ⟨epImpl, fa⟩ := flatEpiOfFlatOfSurjective locInProof_2 L Ω (algebraMap L Ω)
  obtain ⟨q, hq⟩ := fa _ S.q fun w v => ⟨⟨w, hvImpl v⟩, rfl⟩
  obtain ⟨un, polynomialMvPolynomial_3⟩ := (locInProof_2.restrictInProof _ _ q).2.2 Ω (algebraMap L Ω)
  rw [hq] at un polynomialMvPolynomial_3
  have up : ∀ {f z}, Value q f z → Value S.q f z := fun v => (polynomialMvPolynomial_3 _ _).2 ⟨_, v, rfl⟩
  obtain ⟨u, f, g, s, m, ⟨a1, i, a2⟩, b1Impl, j, b2Impl⟩ := PresentationCancelEpiTheory.fieldIdentity (un ▸ S.smooth) (un ▸ S.off)
  choose a ha using fun i => ex (a1 i)
  choose b hb using fun i => ex (b1Impl i)
  obtain ⟨x, hx⟩ := ex m
  have a0 : (a i : Ω) ≠ 0 := by simpa using (evalIff_8 (ha i)).2 a2
  have b0Impl : (b j : Ω) ≠ 0 := by simpa using (evalIff_8 (hb j)).2 b2Impl
  have cr := fun i j => S.cross u f g _ _ _ i j s (up hx) (up (ha i)) (up (hb j))
  have eA : ∀ i, S.A i = μ ^ Φ.k * (S.B j / b j) * ((d x ^ Φ.k * a i : L) : Ω) := fun i => by
    have := cr i j
    rw [hd, mul_pow] at this
    push_cast
    field_simp
    linear_combination this
  obtain ⟨i', hi⟩ := Function.ne_iff.1 S.hANeZero
  rw [eA] at hi
  obtain ⟨⟨m0, n0⟩, x0⟩ := (mul_ne_zero_iff.1 hi).imp_left mul_ne_zero_iff.1
  have eB : ∀ j', S.B j' = S.B j / b j * b j' := fun j' => by
    have := cr i j'
    rw [eA, hd, mul_pow] at this
    push_cast at this x0
    refine mul_left_cancel₀ (mul_ne_zero (mul_ne_zero m0 (left_ne_zero_of_mul x0)) a0) ?_
    linear_combination -this
  refine ⟨⟨q, S.p, fun i => d x ^ Φ.k * a i, b, (cancel_epi (spec (algebraMap L Ω))).1 ?_, un ▸ S.smooth, un ▸ S.off,
    fun z => x0 (congrArg Subtype.val (congrFun z i')), fun z => b0Impl (congrArg Subtype.val (congrFun z j)), ?_⟩, _, n0,
    eA, eB⟩
  · rw [← Category.assoc, hq, S.base, ← Category.assoc _ (spec _), ← Spec.map_comp]
    rfl
  · intro u f g f' a' b' i₁ j₁ s v1 v2 v3
    have := S.cross u f g _ _ _ i₁ j₁ s (up v1) (up v2) (up v3)
    rw [eA, eB j₁, hd, mul_pow] at this
    refine Subtype.ext (mul_left_cancel₀ (mul_ne_zero m0 n0) ?_)
    push_cast at this ⊢
    linear_combination this

end Arithmetic.FunctionFieldValuations.SubringMapsCondition
