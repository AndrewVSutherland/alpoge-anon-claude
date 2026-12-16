module
public import P.EffectiveVojtaInequality.VojtaBoundAssembly.GenEquivFin
public import P.EffectiveFaltingsCosets.GenericPointSpecialisation.CoeffConditionMemSubmodule
public import P.EffectiveFunctionFields.DivisorialForms.BoundedDegree

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.GPointConditionCondition
open MvPolynomial Module AbcStatement Arithmetic.V Arithmetic.V.EffectiveForm

variable {C : Type} [Field C] [CharZero C] {ι : Type} [Fintype ι]

private def valueImpl (W : ι → C) (i : ι) : gen W := ⟨W i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩

private def genInProof_10 (W : ι → C) (T₀ : Finset ι) (s : Fin T₀.card) : gen W := valueImpl W (T₀.equivFin.symm s)

private theorem genIdentity_24 (W : ι → C) (T₀ : Finset ι) (h0 : ∀ t : T₀, W t ≠ 0) (s : Fin T₀.card) :
    imLmEqReLm W (cardInProof_19 T₀ s) = genInProof_10 W T₀ s :=
  Subtype.ext (by simp [imLmEqReLm, cardInProof_20, cardInProof_19, genInProof_10, valueImpl, corollariesLogCotangent_2, h0 (T₀.equivFin.symm s)])

private theorem algebraicIndependentGen (W : ι → C) (T₀ : Finset ι) (hind : AlgebraicIndependent ℚ fun t : T₀ => W t) :
    AlgebraicIndependent ℚ (genInProof_10 W T₀) :=
  AlgebraicIndependent.of_comp (gen W).val (hind.comp _ T₀.equivFin.symm.injective)

private theorem intermediateFieldEqTop_29 (W : ι → C) : IntermediateField.adjoin ℚ (Set.range (valueImpl W)) = ⊤ := by
  refine eq_top_iff.2 fun z _ => ?_
  have hz : (z : C) ∈ (IntermediateField.adjoin ℚ (Set.range (valueImpl W))).map (gen W).val := by
    rw [IntermediateField.adjoin_map, ← Set.range_comp]
    exact z.2
  obtain ⟨z', hz', hzzImpl⟩ := hz
  exact (Subtype.ext hzzImpl : z' = z) ▸ hz'

private theorem isAlgebraicAdjoin_43 (W : ι → C) (T₀ : Finset ι) (hind : AlgebraicIndependent ℚ fun t : T₀ => W t)
    (halg : ∀ i, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range fun t : T₀ => W t)) (W i)) (i : ι) :
    IsAlgebraic (Algebra.adjoin ℚ (Set.range (genInProof_10 W T₀))) (valueImpl W i) := by
  have linearIndependentInProof_55 := hind.comp _ T₀.equivFin.symm.injective
  have hC : IsAlgebraic (Algebra.adjoin ℚ (Set.range ((fun t : T₀ => W t) ∘ T₀.equivFin.symm))) (W i) := by
    rw [EquivLike.range_comp]
    exact IntermediateField.isAlgebraic_adjoin_iff.1 (halg i)
  have hnCImpl : ¬AlgebraicIndependent ℚ fun o : Option (Fin T₀.card) =>
      o.elim (W i) ((fun t : T₀ => W t) ∘ T₀.equivFin.symm) := by
    rw [linearIndependentInProof_55.option_iff_transcendental]
    exact fun h => h hC
  have hn : ¬AlgebraicIndependent ℚ fun o : Option (Fin T₀.card) => o.elim (valueImpl W i) (genInProof_10 W T₀) := by
    intro h
    refine hnCImpl ?_
    have h' := h.map' (f := (gen W).val) Subtype.val_injective
    convert h' using 1
    funext o
    cases o <;> rfl
  rw [(algebraicIndependentGen W T₀ hind).option_iff_transcendental] at hn
  by_contra h
  exact hn h

private theorem isTranscendenceBasisGen_2 (W : ι → C) (T₀ : Finset ι)
    (hind : AlgebraicIndependent ℚ fun t : T₀ => W t)
    (halg : ∀ i, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range fun t : T₀ => W t)) (W i)) :
    IsTranscendenceBasis ℚ (genInProof_10 W T₀) := by
  refine (algebraicIndependentGen W T₀ hind).isTranscendenceBasis_iff_isAlgebraic.2 ?_
  rw [← IntermediateField.isAlgebraic_adjoin_iff_top]
  set K := IntermediateField.adjoin ℚ (Set.range (genInProof_10 W T₀))
  have hgen : IntermediateField.adjoin K (Set.range (valueImpl W)) = ⊤ := by
    refine eq_top_iff.2 fun z _ => ?_
    have hle : IntermediateField.adjoin ℚ (Set.range (valueImpl W)) ≤
        (IntermediateField.adjoin K (Set.range (valueImpl W))).restrictScalars ℚ :=
      IntermediateField.adjoin_le_iff.2 fun x hx => IntermediateField.subset_adjoin K _ hx
    rw [intermediateFieldEqTop_29] at hle
    exact hle (show z ∈ (⊤ : IntermediateField ℚ (gen W)) from trivial)
  have hA := IntermediateField.isAlgebraic_adjoin (K := K) (S := Set.range (valueImpl W)) (by
    rintro _ ⟨i, rfl⟩
    exact (IntermediateField.isAlgebraic_adjoin_iff.2 (isAlgebraicAdjoin_43 W T₀ hind halg i)).isIntegral)
  rw [hgen] at hA
  exact ⟨fun z => (hA.isAlgebraic ⟨z, trivial⟩).algHom (⊤ : IntermediateField K (gen W)).val⟩

theorem isIntegralDistinct_2 (W : ι → C) (T₀ : Finset ι) (hind : AlgebraicIndependent ℚ fun t : T₀ => W t)
    (halg : ∀ i, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range fun t : T₀ => W t)) (W i)) :
    ∃ aevalEqPolynomial : Basis (Fin T₀.card) (gen W) (Derivation ℚ (gen W) (gen W)),
      HeightBounds.ArithmeticEffectiveFormCondition (rootSharpMordellConjecture_2 W aevalEqPolynomial) (cardInProof_19 T₀) := by
  classical
  obtain ⟨b, hb⟩ := FiniteOfAlgebraicIndependentOreTheory.matrixIdentity_42 (E := ℚ) (C := gen W) (K := gen W)
    (isTranscendenceBasisGen_2 W T₀ hind halg)
  refine ⟨b, fun i j => ?_⟩
  refine (congrArg (b j) (genIdentity_24 W T₀ (fun t => hind.ne_zero t) i)).trans ((hb j i).trans ?_)
  split_ifs with h₁ h₂ h₂ <;> first | rfl | exact absurd h₁.symm h₂ | exact absurd h₂.symm h₁

private theorem algOfSize_5 {τ K : Type} [CommRing K] (y : τ → K) {g : ℕ} (hg : 2 ≤ g) : AlgOfSize g y 1 := by
  have hL := boundedDegree_2 (Option τ) (Option τ) 1 g (X none) (C (-1))
  have h2 : Bounded 2 (X none + C (-1) : MvPolynomial (Option τ) ℤ) :=
    hL.2.2.2.2.2.1 (hL.2.2.1 none) (hL.2.2.2.1 (-1) (by norm_num))
  have e : (X none - 1 : MvPolynomial (Option τ) ℤ) = X none + C (-1) := by simp [sub_eq_add_neg]
  refine ⟨X none - 1, fun h => ?_, ?_, by simp⟩
  · have := congrArg (eval fun _ => (0 : ℤ)) h
    simp at this
  · rw [e]
    exact (boundedDegree_2 (Option τ) (Option τ) 2 g (X none + C (-1)) 0).1 hg h2

private theorem mvPolynomialIdentity_3 (W : ι → C) {σ : Type} (f : σ → gen W) (p : MvPolynomial σ ℤ) :
    ((aeval f p : gen W) : C) = aeval (fun o => (f o : C)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p o hp => simp [hp]

private theorem algOfSizeGen_2 (W : ι → C) (T₀ : Finset ι) {m g : ℕ} (hmgImpl : m ≤ g) (i : ι)
    (h : AlgOfSize m (fun t : T₀ => W t) (W i)) : AlgOfSize g (genInProof_10 W T₀) (valueImpl W i) := by
  obtain ⟨H, hH0, boundedDegree_138, hH⟩ := h
  refine ⟨rename (Option.map T₀.equivFin) H, fun h0 => hH0 ?_, ?_, ?_⟩
  · exact rename_injective _ (Option.map_injective T₀.equivFin.injective) (by rw [h0, map_zero])
  · exact (boundedDegree_2 (Option (Fin T₀.card)) (Option (Fin T₀.card)) m g _ 0).1 hmgImpl
      ((boundedDegree_2 (Option T₀) (Option (Fin T₀.card)) m m H 0).2.2.2.2.2.2.2.2.2.1 boundedDegree_138 _)
  · apply Subtype.val_injective
    rw [aeval_rename, mvPolynomialIdentity_3]
    refine (congrArg (fun f => aeval f H) (funext fun o => ?_)).trans (hH.trans rfl)
    cases o <;> simp [genInProof_10, valueImpl]

private theorem algOfSize_36 (W : ι → C) (T₀ : Finset ι) {m g : ℕ} (hmgImpl : m ≤ g) (hg : 2 ≤ g)
    (heightLeFinrank : ∀ i, AlgOfSize m (fun t : T₀ => W t) (W i)) (b : Fin (Fintype.card ι + 1)) :
    AlgOfSize g (genInProof_10 W T₀) (imLmEqReLm W b) := by
  induction b using Fin.cases with
  | zero =>
    have h1 : imLmEqReLm W 0 = 1 := Subtype.ext (by simp [imLmEqReLm, cardInProof_20])
    rw [h1]
    exact algOfSize_5 _ hg
  | succ b =>
    by_cases hi : W ((Fintype.equivFin ι).symm b) = 0
    · have h1 : imLmEqReLm W b.succ = 1 := Subtype.ext (by simp [imLmEqReLm, cardInProof_20, corollariesLogCotangent_2, hi])
      rw [h1]
      exact algOfSize_5 _ hg
    · have h1 : imLmEqReLm W b.succ = valueImpl W ((Fintype.equivFin ι).symm b) :=
        Subtype.ext (by simp [imLmEqReLm, cardInProof_20, corollariesLogCotangent_2, hi, valueImpl])
      rw [h1]
      exact algOfSizeGen_2 W T₀ hmgImpl _ (heightLeFinrank _)

theorem genGenIdentity {G : ℕ → ℕ} (hL : SizeCalculus.ModelCondition G) (hG : ValuationCondition G) (W : ι → C) (T₀ : Finset ι)
    (aevalEqPolynomial : Basis (Fin T₀.card) (gen W) (Derivation ℚ (gen W) (gen W))) (m : ℕ) (hm : Fintype.card ι + 2 ≤ m)
    (hind : AlgebraicIndependent ℚ fun t : T₀ => W t) (heightLeFinrank : ∀ i, AlgOfSize m (fun t : T₀ => W t) (W i)) :
    AlgebraicIndependentAlgOfSize (G m) (rootSharpMordellConjecture_2 W aevalEqPolynomial) (cardInProof_19 T₀) := by
  have hx : (rootSharpMordellConjecture_2 W aevalEqPolynomial).x ∘ cardInProof_19 T₀ = genInProof_10 W T₀ :=
    funext (genIdentity_24 W T₀ fun t => hind.ne_zero t)
  have realInProof_59 : m ≤ G m := (Nat.le_add_right m 2).trans ((Nat.le_self_pow (by omega) _).trans (hG.2 m))
  refine ⟨show Fintype.card ι + 1 ≤ G m by omega, hx ▸ algebraicIndependentGen W T₀ hind,
    fun b => hx ▸ algOfSize_36 W T₀ realInProof_59 (by omega) heightLeFinrank b, fun _ => ?_⟩
  show Bounded (G m) (1 : MvPolynomial (Fin (Fintype.card ι + 1)) ℤ)
  simpa using (boundedDegree_2 (Fin (Fintype.card ι + 1)) (Fin (Fintype.card ι + 1)) (G m) (G m) 0 0).2.2.2.1 1
    (by simpa using Nat.one_le_two_pow)

end Corollaries.LogCotangent.GPointConditionCondition
