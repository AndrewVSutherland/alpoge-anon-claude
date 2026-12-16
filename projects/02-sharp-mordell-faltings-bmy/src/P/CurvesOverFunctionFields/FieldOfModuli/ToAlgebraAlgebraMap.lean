import P.CurvesOverFunctionFields.FieldOfModuli.ProductLeftAlgHomOfId
import P.CurvesOverFunctionFields.AdelicNormedSpaces.ValuationIdentityIdentity

noncomputable section

namespace Arithmetic.FunctionFieldCurves.FieldOfModuli.FinBasisLinearIndependentPowersIffTheory

open IntermediateField

section

variable {k F k' F' : Type} [Field k] [Field F] [Algebra k F] [Field k'] [Field F']
  [Algebra k' F'] [Algebra k k'] [Algebra k F'] [Algebra F F'] [IsScalarTower k k' F']
  [IsScalarTower k F F'] [IrreducibleSubmoduleCondition k F] [IrreducibleSubmoduleCondition k' F']

theorem comapEqTop_3 (c : CardInjectiveSupportMonomialPrimes) (P' : PlaceImpl k' F') (h : ∀ f, P'.oneLeFinrank 0 (algebraMap F F' f)) :
    P'.R.comap (algebraMap F F') = ⊤ := by
  ext f
  simp only [ValuationSubring.mem_comap, ValuationSubring.mem_top, iff_true]
  exact (c.placeCondition_2 k' F' P' _).mpr (h f)


theorem specIff (c : CardInjectiveSupportMonomialPrimes) (hce : IntermediateFieldAdjoinCondition_13 k F k' F') (P : PlaceImpl k F) (P' : PlaceImpl k' F') :
    P'.R.comap (algebraMap F F') = P.R ↔ ∀ f, P'.valuationIdentity (algebraMap F F' f) = P.valuationIdentity f := by
  have hplImpl := c.ratFunc_44 k F k' F' ‹_› ‹_› hce
  constructor
  · intro h
    rcases hplImpl.1 P' with ⟨P0, h0, hordImpl⟩ | hreg
    · have : P0 = P := PlaceImpl.pEqQ (h0.symm.trans h)
      subst this
      exact hordImpl
    · exact absurd (h.symm.trans (comapEqTop_3 c P' hreg)) P.ne_top
  · intro h
    ext f
    rw [ValuationSubring.mem_comap, c.placeCondition_2 k' F' P', c.placeCondition_2 k F P]
    by_cases hf : f = 0
    · subst hf
      simp [PlaceImpl.oneLeFinrank]
    · have hf' : algebraMap F F' f ≠ 0 := (map_ne_zero _).mpr hf
      rw [PlaceImpl.valuationIdentityIff _ hf', PlaceImpl.valuationIdentityIff _ hf, h f]


theorem placeEqValuationIdentity_2 (c : CardInjectiveSupportMonomialPrimes) (hce : IntermediateFieldAdjoinCondition_13 k F k' F') (P' : PlaceImpl k' F') :
    (∃ P : PlaceImpl k F, ∀ f, P'.valuationIdentity (algebraMap F F' f) = P.valuationIdentity f) ∨
      ∀ f, P'.oneLeFinrank 0 (algebraMap F F' f) := by
  rcases (c.ratFunc_44 k F k' F' ‹_› ‹_› hce).1 P' with ⟨P0, -, hordImpl⟩ | hreg
  · exact Or.inl ⟨P0, hordImpl⟩
  · exact Or.inr hreg


theorem valuationIdentityIdentity_78 (c : CardInjectiveSupportMonomialPrimes) (hce : IntermediateFieldAdjoinCondition_13 k F k' F') (P : PlaceImpl k F) :
    ∃! P' : PlaceImpl k' F', ∀ f, P'.valuationIdentity (algebraMap F F' f) = P.valuationIdentity f := by
  obtain ⟨P', hP', huniq⟩ := (c.ratFunc_44 k F k' F' ‹_› ‹_› hce).2 P
  exact ⟨P', (specIff c hce P P').mp hP', fun Q hQ => huniq Q ((specIff c hce P Q).mpr hQ)⟩


theorem spanIdentity_169 (c : CardInjectiveSupportMonomialPrimes) (hce : IntermediateFieldAdjoinCondition_13 k F k' F')
    (hlinImpl : ∀ (ι : Type) (v : ι → F), LinearIndependent k v → LinearIndependent k' (algebraMap F F' ∘ v))
    (E : EqnLocallyOpensToBaseData k F) (E' : EqnLocallyOpensToBaseData k' F')
    (h1 : ∀ P P', (∀ f, P'.valuationIdentity (algebraMap F F' f) = P.valuationIdentity f) → E' P' = E P)
    (h2 : ∀ P', (∀ f, P'.oneLeFinrank 0 (algebraMap F F' f)) → E' P' = 0) :
    pImpl k' E' = .span k' (algebraMap F F' '' pImpl k E) := by
  have hplImpl := c.ratFunc_44 k F k' F' ‹_› ‹_› hce
  have := c.ratFunc_5 k F E
  have := c.ratFunc_5 k' F' E'
  have hrank := c.ratFunc_55 k F k' F' ‹_› ‹_› hce E E'
    (fun P P' h => h1 P P' ((specIff c hce P P').mp h))
    (fun P' h => by
      rcases hplImpl.1 P' with ⟨P0, h0, -⟩ | hreg
      · exact absurd h0 (h P0)
      · exact h2 P' hreg)
  have hle : Submodule.span k' (algebraMap F F' '' pImpl k E) ≤ pImpl k' E' := by
    rw [Submodule.span_le]
    rintro _ ⟨f, hf, rfl⟩
    rw [SetLike.mem_coe, c.placeCondition k' F' E']
    rw [SetLike.mem_coe, c.placeCondition k F E] at hf
    intro P'
    by_cases rEqZero : f = 0
    · subst rEqZero
      simp [PlaceImpl.oneLeFinrank]
    have hValueEqZero_26 : algebraMap F F' f ≠ 0 := (map_ne_zero _).mpr rEqZero
    rcases hplImpl.1 P' with ⟨P0, -, hordImpl⟩ | hreg
    · rw [h1 P0 P' hordImpl, PlaceImpl.valuationIdentityIff _ hValueEqZero_26, hordImpl]
      exact (PlaceImpl.valuationIdentityIff _ rEqZero).mp (hf P0)
    · rw [h2 P' hreg, neg_zero]
      exact hreg f
  let b := Module.finBasis k (pImpl k E)
  let v : Fin (Module.finrank k (pImpl k E)) → F := fun i => (b i : F)
  have hvImpl : LinearIndependent k v := b.linearIndependent.map' _ (Submodule.ker_subtype _)
  have hsmulImpl : ∀ (r : k) (g : F), algebraMap F F' (r • g) = algebraMap k k' r • algebraMap F F' g := by
    intro r g
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply,
      ← IsScalarTower.algebraMap_apply]
  have hspanImpl : Submodule.span k' (algebraMap F F' '' pImpl k E) =
      Submodule.span k' (Set.range (algebraMap F F' ∘ v)) := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨f, hf, rfl⟩
      have hsum : f = ∑ i, b.repr ⟨f, hf⟩ i • v i := by
        have h := congrArg (pImpl k E).subtype (b.sum_repr ⟨f, hf⟩)
        rw [map_sum] at h
        simp only [map_smul, Submodule.subtype_apply] at h
        exact h.symm
      rw [SetLike.mem_coe, hsum, map_sum]
      refine sum_mem fun i _ => ?_
      rw [hsmulImpl]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    · exact Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨v i, (b i).2, rfl⟩)
  refine (Submodule.eq_of_le_of_finrank_eq hle ?_).symm
  rw [hrank, hspanImpl, finrank_span_eq_card (hlinImpl _ v hvImpl), Fintype.card_fin]


theorem algebraMapIdentity_321 (c : CardInjectiveSupportMonomialPrimes) (hce : IntermediateFieldAdjoinCondition_13 k F k' F') (d : Derivation ℤ k k)
    (a : Derivation ℤ F F) (d' : Derivation ℤ k' k') (hl : RedAlgebraMapMapAlgebraMapOnFunData d a)
    (hd : ∀ x, d' (algebraMap k k' x) = algebraMap k k' (d x)) :
    ∃ a' : Derivation ℤ F' F', RedAlgebraMapMapAlgebraMapOnFunData d' a' ∧ ∀ f, a' (algebraMap F F' f) = algebraMap F F' (a f) := by
  obtain ⟨A, hA1, hA2⟩ := (c.ratFunc_45 k F k' F' ‹_› ‹_› hce).2 a d' d hl hd
  exact ⟨A, hA2, hA1⟩


end

end FinBasisLinearIndependentPowersIffTheory

open FinBasisLinearIndependentPowersIffTheory in
theorem toAlgebraAlgebraMap_4 : ArithmeticSubringConditionCondition_3 := by
  intro c k F k' F' _ _ _ _ _ _ _ _ i j hij
  let : Algebra k k' := i.toAlgebra
  let : Algebra F F' := j.toAlgebra
  let : Algebra k F' := (j.comp (algebraMap k F)).toAlgebra
  have : IsScalarTower k F F' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower k k' F' := IsScalarTower.of_algebraMap_eq hij.comm
  have hinj : Function.Injective (productLeftAlgHomOfId k F k' F') :=
    injectiveInProof_99 c.ratFunc_36 hij.free
  have hgen : IntermediateField.adjoin k' (Set.range (algebraMap F F')) = ⊤ := hij.gen
  have hF' : IrreducibleSubmoduleCondition k' F' := algebraMapAdjoin_2 hinj hgen
  have hce : IntermediateFieldAdjoinCondition_13 k F k' F' :=
    ⟨hgen, fun a b h => hinj (by rwa [productMapIdentity, productMapIdentity])⟩
  have hlinImpl : ∀ (ι : Type) (v : ι → F), LinearIndependent k v →
      LinearIndependent k' (algebraMap F F' ∘ v) := fun ι v hvImpl => linearIndependentAlgebraMap_2 hinj v hvImpl
  exact ⟨hF', c.ratFunc_49 k F k' F' ‹_› hF' hce, fun x hx => transcendentalAlgebraMap_2 hinj x hx, hlinImpl,
    placeEqValuationIdentity_2 c hce, valuationIdentityIdentity_78 c hce, fun E E' h1 h2 => spanIdentity_169 c hce hlinImpl E E' h1 h2,
    fun d a d' hl hd => algebraMapIdentity_321 c hce d a d' hl hd⟩


end Arithmetic.FunctionFieldCurves.FieldOfModuli
