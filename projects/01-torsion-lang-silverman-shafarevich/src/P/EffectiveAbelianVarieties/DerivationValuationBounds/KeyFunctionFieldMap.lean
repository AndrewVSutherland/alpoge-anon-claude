module
public import P.EffectiveAbelianVarieties.DerivationValuationBounds.Tangent2

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.RelativeForm
open _root_.Arithmetic.AbelianHeights.Dual _root_.Arithmetic.AbelianHeights.SmoothPlaces IntermediateField

namespace MemRestrictScalarsExtendScalarsTheory

theorem isAlgebraicAdjoin_7 [Algebra AlgebraicClosureCarrier ℂ] {X Y : Set ℂ} (h : X ⊆ Y) {y : ℂ}
    (hy : IsAlgebraic (adjoin AlgebraicClosureCarrier X) y) : IsAlgebraic (adjoin AlgebraicClosureCarrier Y) y := by
  have hle : adjoin AlgebraicClosureCarrier X ≤ adjoin AlgebraicClosureCarrier Y := adjoin.mono _ _ _ h
  let : Algebra (adjoin AlgebraicClosureCarrier X) (adjoin AlgebraicClosureCarrier Y) := (IntermediateField.inclusion hle).toRingHom.toAlgebra
  have : IsScalarTower (adjoin AlgebraicClosureCarrier X) (adjoin AlgebraicClosureCarrier Y) ℂ := .of_algebraMap_eq fun _ => rfl
  exact hy.extendScalars (IntermediateField.inclusion hle).injective

theorem isAlgebraicGtAlgebraMap [Algebra AlgebraicClosureCarrier ℂ] {X S : Set ℂ} (h : ∀ s ∈ S, IsAlgebraic (adjoin AlgebraicClosureCarrier X) s)
    {y : ℂ} (hy : y ∈ adjoin AlgebraicClosureCarrier S) : IsAlgebraic (adjoin AlgebraicClosureCarrier X) y := by
  have hle : adjoin AlgebraicClosureCarrier S ≤ (algebraicClosure (adjoin AlgebraicClosureCarrier X) ℂ).restrictScalars AlgebraicClosureCarrier :=
    adjoin_le_iff.2 fun s hs => (mem_restrictScalars _).2 (mem_algebraicClosure_iff.2 (h s hs))
  exact mem_algebraicClosure_iff.1 ((mem_restrictScalars _).1 (hle hy))

theorem algebraicIndependent_56 [Algebra AlgebraicClosureCarrier ℂ] (k : DualDualConditionExpansionData) {K : GroundImpl} {A : AbelianVariety K} {g : ℕ}
    {x : Fin g → A.functionField} (hx : BijectiveOfRealCondition K x) {P : A.points (algebraMapIdentity K)} {χ : A.functionField →+* ℂ}
    (hP : AdditiveToMulCondition P χ) : AlgebraicIndependent AlgebraicClosureCarrier (χ ∘ x) := by
  have hc : χ.comp (algebraMap K A.functionField) = algebraMapIdentity K := ((k.freeRingFilterCondition K ℂ A (algebraMapIdentity K)).2.1 P χ hP).1
  let χ' : A.functionField →ₐ[K] ℂ := { χ with commutes' := fun c => RingHom.congr_fun hc c }
  have h1 : AlgebraicIndependent K (χ' ∘ x) := hx.1.map' χ'.toRingHom.injective
  exact h1.extendScalars AlgebraicClosureCarrier

end MemRestrictScalarsExtendScalarsTheory

public theorem keyFunctionFieldMap : DualDualConditionExpansionData → IntermediateFieldAlgebraicCondition → IntermediateFieldAlgebraicCondition_2 → GroundNumberFieldCondition_15 := by
  intro k hderImpl hex _ K _ A g φ x R I _ _ t P χ hx htrImpl hind hP
  classical
  have key : ∀ s : Finset R, ∃ ζ : A.functionField →+* ℂ, AdditiveToMulCondition (P none + ∑ r ∈ s, P (some r)) ζ ∧
      (∀ y, MvPolynomialBoundedDegreeCondition_4 (fun p : {p : Option R × I // p.1 = none ∨ ∃ r ∈ s, p.1 = some r} => t p.1.1 p.1.2)
        (ζ y)) ∧ ∀ D : Fin g → Derivation AlgebraicClosureCarrier ℂ ℂ, (∀ k, ∀ r ∈ s, ∀ i, D k (t (some r) i) = 0) →
          valueImpl φ x ζ D = valueImpl φ x (χ none) D ∨ valueImpl φ x ζ D = -valueImpl φ x (χ none) D := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨χ none, by simpa using (hP none).1, fun y => ?_, fun D _ => Or.inl rfl⟩
      refine MemRestrictScalarsExtendScalarsTheory.isAlgebraicAdjoin_7 ?_ ((hP none).2 y)
      rintro _ ⟨i, rfl⟩
      exact ⟨⟨(none, i), Or.inl rfl⟩, rfl⟩
    | insert r₀ s hr₀ ih =>
      obtain ⟨ζ, hAevalIdentity_48, hSome, hMemInsertOfMemStrictBound⟩ := ih
      have hB : ∀ y ∈ adjoin AlgebraicClosureCarrier (Set.range (χ (some r₀))), MvPolynomialBoundedDegreeCondition_4 (t (some r₀)) y := fun y hy =>
        MemRestrictScalarsExtendScalarsTheory.isAlgebraicGtAlgebraMap (by rintro _ ⟨z, rfl⟩; exact (hP (some r₀)).2 z) hy
      have hinj : Function.Injective (Sum.elim (fun i : I => (some r₀, i))
          (fun p : {p : Option R × I // p.1 = none ∨ ∃ r ∈ s, p.1 = some r} => p.1)) := by
        have hout : ∀ i : I, ¬((some r₀, i).1 = none ∨ ∃ r ∈ s, (some r₀, i).1 = some r) := by
          rintro i (hq | ⟨r, hr, hq⟩)
          · simp at hq
          · simp only [Option.some.injEq] at hq
            subst hq
            exact hr₀ hr
        rintro (i | ⟨p, hp⟩) (j | ⟨q, hq⟩) h
        · simp only [Sum.elim_inl, Prod.mk.injEq, true_and] at h
          rw [h]
        · simp only [Sum.elim_inl, Sum.elim_inr] at h
          subst h
          exact absurd hq (hout i)
        · simp only [Sum.elim_inl, Sum.elim_inr] at h
          subst h
          exact absurd hp (hout j)
        · simp only [Sum.elim_inr] at h
          subst h
          rfl
      have hsum : AlgebraicIndependent AlgebraicClosureCarrier (Sum.elim (t (some r₀))
          (fun p : {p : Option R × I // p.1 = none ∨ ∃ r ∈ s, p.1 = some r} => t p.1.1 p.1.2)) := by
        convert hind.comp _ hinj using 1
        funext z
        cases z <;> rfl
      have transcendentalAlgebraMap_9 : AlgebraicIndependent (adjoin AlgebraicClosureCarrier (Set.range (χ (some r₀)))) (ζ ∘ x) :=
        (hex I _ (t (some r₀)) _ _ hsum).1 hB (Fin g) (ζ ∘ x)
          (MemRestrictScalarsExtendScalarsTheory.algebraicIndependent_56 k hx hAevalIdentity_48) fun j => hSome (x j)
      obtain ⟨ζ', hAdjoinRange_5, hAdjoinRange_6, hLtInProof_19⟩ := htrImpl.2 _ _ ζ (χ (some r₀)) (adjoin AlgebraicClosureCarrier (Set.range (χ (some r₀)))) hAevalIdentity_48 (hP (some r₀)).1
        (fun y => subset_adjoin _ _ ⟨y, rfl⟩) transcendentalAlgebraMap_9
      refine ⟨ζ', ?_, fun y => ?_, fun D hD => ?_⟩
      · rw [Finset.sum_insert hr₀]
        convert hAdjoinRange_5 using 1
        abel
      · refine MemRestrictScalarsExtendScalarsTheory.isAlgebraicGtAlgebraMap ?_ (hAdjoinRange_6 y)
        rintro _ (⟨z, rfl⟩ | ⟨z, rfl⟩)
        · refine MemRestrictScalarsExtendScalarsTheory.isAlgebraicAdjoin_7 ?_ (hSome z)
          rintro _ ⟨⟨p, hp⟩, rfl⟩
          exact ⟨⟨p, hp.imp id fun ⟨r, hr, h⟩ => ⟨r, Finset.mem_insert_of_mem hr, h⟩⟩, rfl⟩
        · refine MemRestrictScalarsExtendScalarsTheory.isAlgebraicAdjoin_7 ?_ ((hP (some r₀)).2 z)
          rintro _ ⟨i, rfl⟩
          exact ⟨⟨(some r₀, i), Or.inr ⟨r₀, Finset.mem_insert_self _ _, rfl⟩⟩, rfl⟩
      · have h1 : ∀ k y, D k (χ (some r₀) y) = 0 := fun k y =>
          ((hderImpl I (t (some r₀))).2 (D k) _ ((hP (some r₀)).2 y)).1 (hD k r₀ (Finset.mem_insert_self _ _))
        rcases hLtInProof_19 D h1 with h | h <;>
          rcases hMemInsertOfMemStrictBound D (fun k r hr i => hD k r (Finset.mem_insert_of_mem hr) i) with h' | h' <;>
          simp [h, h']
  obtain ⟨ζ, hAevalIdentity_48, -, hMemInsertOfMemStrictBound⟩ := key Finset.univ
  exact ⟨ζ, by rwa [Fintype.sum_option], fun D hD => hMemInsertOfMemStrictBound D fun k r _ i => hD k r i⟩

end Arithmetic.AbelianHeights.RelativeForm
