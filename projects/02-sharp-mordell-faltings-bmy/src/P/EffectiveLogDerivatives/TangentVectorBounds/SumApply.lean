import P.EffectiveLogDerivatives.TangentVectorBounds.Chart2
import P.EffectiveLogDerivatives.TangentVectorBounds.Indep
import P.EffectiveLogDerivatives.TangentVectorBounds.ElimInl

noncomputable section

namespace Arithmetic.TangentVectorBounds

open AbcStatement NumberField Height MvPolynomial Module Matrix Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveForm.Field Arithmetic.V.UltrafilterLogDerivatives
open Arithmetic.V.UltrafilterLogDerivatives.mvPolynomialMatrix Arithmetic.V.EffectiveLogDerivatives
open Fintype (card)

namespace EtaleCoordinatesChartCondition

open Arithmetic.Variants.LogDerivativeLemmas.Field.FieldCharZeroCharZeroContractionData.MemDisjSumInrMemDisjSumTheory (boundedDegreeRename algOfSize_21)

theorem exceptionalIff_2 {σ σ' F : Type} [CommRing F] {e : ℕ} (t : σ → F) (π : σ' ≃ σ) :
    Exceptional e (t ∘ π) ↔ Exceptional e t := by
  constructor
  · rintro ⟨H, hH, hb, hz⟩
    refine ⟨rename π H, fun h => hH (rename_injective _ π.injective (by rw [h, map_zero])),
      boundedDegreeRename π.injective hb, ?_⟩
    rw [aeval_rename]
    exact hz
  · rintro ⟨H, hH, hb, hz⟩
    refine ⟨rename π.symm H, fun h => hH (rename_injective _ π.symm.injective (by rw [h, map_zero])),
      boundedDegreeRename π.symm.injective hb, ?_⟩
    have hc : (t ∘ π) ∘ π.symm = t := by
      funext p
      simp
    rw [aeval_rename, hc]
    exact hz

theorem algOfSizeIff {σ σ' F : Type} [CommRing F] {e : ℕ} (t : σ → F) (π : σ' ≃ σ) (x : F) :
    AlgOfSize e (t ∘ π) x ↔ AlgOfSize e t x :=
  ⟨algOfSize_21 π.symm (fun p => by simp), algOfSize_21 π fun _ => rfl⟩

theorem isAlgebraicIntermediateField {K τ : Type} [Field K] [CharZero K] {y : τ → K} (hy : AlgebraicIndependent ℚ y)
    {g : ℕ} {x : K} (h : AlgOfSize g y x) : IsAlgebraic (Algebra.adjoin ℚ (Set.range y)) x := by
  obtain ⟨H, hH, -, hz⟩ := h
  have hn : ¬ AlgebraicIndependent ℚ fun o : Option τ => o.elim x y := by
    intro hi
    apply hH
    have h1 : MvPolynomial.map (algebraMap ℤ ℚ) H = 0 := by
      apply algebraicIndependent_iff.1 hi
      rw [MvPolynomial.aeval_map_algebraMap]
      exact hz
    exact MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int (h1.trans (map_zero _).symm)
  rw [AlgebraicIndependent.option_iff] at hn
  by_contra hx
  exact hn ⟨hy, hx⟩

theorem isAlgebraicGtAlgebraMap {K : Type} [Field K] [CharZero K] {S : Set K} {a : K}
    (ha : a ∈ IntermediateField.adjoin ℚ S) : IsAlgebraic (Algebra.adjoin ℚ S) a := by
  obtain ⟨r, hr, s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 ha
  by_cases h0 : s = 0
  · rw [h0, div_zero]
    exact isAlgebraic_zero
  · refine IsAlgebraic.of_mul (y := s) (mem_nonZeroDivisors_of_ne_zero h0)
      (isAlgebraic_algebraMap (⟨s, hs⟩ : Algebra.adjoin ℚ S)) ?_
    rw [show s * (r / s) = r by field_simp]
    exact isAlgebraic_algebraMap (⟨r, hr⟩ : Algebra.adjoin ℚ S)

variable (X : EtaleCoordinates) {g : ℕ}

theorem isTranscendenceBasisInProof_22 (hS : X.CardNatAbsCondition g) : IsTranscendenceBasis ℚ X.y := by
  refine hS.indep.isTranscendenceBasis_iff_isAlgebraic.2 ⟨fun a => ?_⟩
  have hgen : ∀ x ∈ Set.range (Sum.elim X.c X.w) \ Set.range X.y,
      IsAlgebraic (Algebra.adjoin ℚ (Set.range X.y)) x := by
    rintro _ ⟨⟨l, rfl⟩, -⟩
    cases l with
    | inl k => exact isAlgebraicIntermediateField hS.indep (hS.size.1 k)
    | inr l => exact isAlgebraicIntermediateField hS.indep (hS.size.2.1 l)
  have ha : a ∈ gen (Sum.elim X.c X.w) := by
    rw [hS.top]
    exact IntermediateField.mem_top
  exact IsAlgebraic.adjoin_of_forall_isAlgebraic hgen (isAlgebraicGtAlgebraMap ha)

theorem isTranscendenceBasisIntermediate_4 (hT : IsTranscendenceBasis ℚ X.y) :
    IsTranscendenceBasis (⊥ : IntermediateField ℚ X.K) (coordImpl X) := by
  have h2 : IsTranscendenceBasis ℚ (coordImpl X) := by
    show IsTranscendenceBasis ℚ (X.y ∘ finSumFinEquiv.symm)
    exact (isTranscendenceBasis_equiv _).2 hT
  haveI : Algebra.IsIntegral ℚ (⊥ : IntermediateField ℚ X.K) := Algebra.IsIntegral.of_finite ℚ _
  exact (Algebra.IsIntegral.isTranscendenceBasis_iff ℚ (⊥ : IntermediateField ℚ X.K)).1 h2

theorem intermediateFieldInProof_102 (hS : X.CardNatAbsCondition g) : (⊤ : IntermediateField (⊥ : IntermediateField ℚ X.K) X.K).FG := by
  rw [IntermediateField.fg_def]
  refine ⟨Set.range (Sum.elim X.c X.w), Set.finite_range _, ?_⟩
  apply IntermediateField.restrictScalars_injective ℚ
  rw [IntermediateField.restrictScalars_adjoin, IntermediateField.restrictScalars_top, eq_top_iff, ← hS.top]
  exact IntermediateField.adjoin_le_iff.2 fun x hx => IntermediateField.subset_adjoin _ _ (Set.mem_union_right _ hx)

theorem intermediateFieldGen (hS : X.CardNatAbsCondition g) : (⊤ : IntermediateField ℚ X.K).FG := by
  rw [IntermediateField.fg_def]
  exact ⟨_, Set.finite_range (Sum.elim X.c X.w), hS.top⟩

theorem valueEqZero_1430 (E : Derivation ℚ X.K X.K) {x : X.K} (hx : x ∈ (⊥ : IntermediateField ℚ X.K)) : E x = 0 := by
  obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.1 hx
  exact E.map_algebraMap q

theorem sum_apply' {ι : Type} (t : Finset ι) (f : ι → Derivation ℚ X.K X.K) (x : X.K) :
    (∑ i ∈ t, f i) x = ∑ i ∈ t, f i x := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => simp [Finset.sum_insert ha, ih]

theorem linearIndependentDual {n : ℕ} {T : Fin n → X.K} {D : Fin n → Derivation ℚ X.K X.K}
    (hSpanGtWithLp : ∀ i j, D i (T j) = if i = j then 1 else 0) : LinearIndependent X.K D := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have := congrArg (fun d : Derivation ℚ X.K X.K => d (T i)) hc
  simpa [sum_apply', hSpanGtWithLp] using this

theorem baseIntermediateFieldMem (hS : X.CardNatAbsCondition g) (k : Fin X.m) : X.c (X.j k) ∈ X.κ := by
  rw [hS.base]
  exact IntermediateField.subset_adjoin _ _ ⟨X.j k, rfl⟩

theorem coordEqNatAdd (hS : X.CardNatAbsCondition g) (a : Fin X.s) (j : Fin (X.m + X.s)) :
    X.D a (coordImpl X j) = if Fin.natAdd X.m a = j then 1 else 0 := by
  obtain ⟨p, rfl⟩ := finSumFinEquiv.surjective j
  rcases p with k | b
  · have hc : coordImpl X (finSumFinEquiv (Sum.inl k)) = X.c (X.j k) := by simp [coordImpl, EtaleCoordinates.y]
    rw [hc, X.vertical a _ (baseIntermediateFieldMem X hS k), if_neg]
    intro h
    have h1 := congrArg Fin.val h
    have h2 := k.isLt
    simp at h1
    omega
  · have hc : coordImpl X (finSumFinEquiv (Sum.inr b)) = X.T b := by simp [coordImpl, EtaleCoordinates.y]
    rw [hc, X.dual]
    rcases eq_or_ne a b with rfl | hab
    · simp
    · rw [if_neg hab, if_neg]
      intro h
      apply hab
      have h1 := congrArg Fin.val h
      simp at h1
      exact Fin.ext (by simpa using h1)

def equivEmptySum : Fin 0 ⊕ Fin (X.m + X.s) ≃ Fin X.m ⊕ Fin X.s :=
  (Equiv.emptySum (Fin 0) (Fin (X.m + X.s))).trans finSumFinEquiv.symm

theorem chartIdentity_11 (A : EtaleCoordinatesBasisDerivationData X) : A.chartImpl.y = X.y ∘ equivEmptySum X := by
  funext p
  rcases p with i | i
  · exact i.elim0
  · first | rfl | simp [equivEmptySum, coord, EtaleCoordinates.y]

theorem algOfSize_52 (hS : X.CardNatAbsCondition g) (p : Fin X.m ⊕ Fin X.s) : AlgOfSize g X.y (X.y p) := by
  rcases p with k | a
  · exact hS.size.1 (X.j k)
  · exact hS.size.2.2 a

theorem chartInProof_10 (A : EtaleCoordinatesBasisDerivationData X) (hS : X.CardNatAbsCondition g) : A.chartImpl.CardNatAbsCondition (2 * g) := by
  have hy : ∀ p, A.chartImpl.y p = X.y (equivEmptySum X p) := fun p => congrFun (chartIdentity_11 X A) p
  have hle : g ≤ 2 * g := by omega
  refine ⟨?_, ?_, ?_, ?_, ⟨fun j => j.elim, fun l => ?_, fun i => ?_⟩⟩
  · rw [chartIdentity_11 X A]
    exact (algebraicIndependent_equiv _).2 hS.indep
  · show (⊥ : IntermediateField ℚ X.K) = IntermediateField.adjoin ℚ (Set.range (Empty.elim : Empty → X.K))
    rw [Set.range_eq_empty, IntermediateField.adjoin_empty]
  · show IntermediateField.adjoin ℚ (Set.range (Sum.elim (Empty.elim : Empty → X.K) (Sum.elim X.c X.w))) = ⊤
    rw [Set.Sum.elim_range, Set.range_eq_empty, Set.empty_union]
    exact hS.top
  · have := hS.card_le
    simp only [Fintype.card_sum, Fintype.card_fin] at this
    show Fintype.card (Fin 0 ⊕ Fin (X.m + X.s)) + Fintype.card Empty + Fintype.card (X.γ ⊕ X.ι) + (X.m + X.s) ≤ 2 * g
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_empty]
    omega
  · rcases l with k | l
    · exact algOfSize_21 _ hy (Arithmetic.Variants.LogDerivativeLemmas.WronskianSimpleTheory.algOfSize (hS.size.1 k) hle)
    · exact algOfSize_21 _ hy (Arithmetic.Variants.LogDerivativeLemmas.WronskianSimpleTheory.algOfSize (hS.size.2.1 l) hle)
  · exact algOfSize_21 _ hy
      (Arithmetic.Variants.LogDerivativeLemmas.WronskianSimpleTheory.algOfSize (algOfSize_52 X hS (finSumFinEquiv.symm i)) hle)

end EtaleCoordinatesChartCondition

open EtaleCoordinatesChartCondition in
theorem vertHkill : DualConditionLiftCondition_7 := by
  intro vertInProof _ vert X g hS
  have hT := isTranscendenceBasisInProof_22 X hS
  have hB := isTranscendenceBasisIntermediate_4 X hT
  obtain ⟨D, hkill, hSpanGtWithLp⟩ := vertInProof X.K ⊥ (X.m + X.s) (coordImpl X) hB
  have hCoordEqHkill : DerivationCharZeroTheory.DetIdentityCondition ⊥ D (coordImpl X) := ⟨fun i => hkill i, hSpanGtWithLp⟩
  have hexpImpl : ∀ E : Derivation ℚ X.K X.K, E = ∑ j, E (coordImpl X j) • D j :=
    fun E => vert X.K ⊥ _ (coordImpl X) D hB hCoordEqHkill E fun x hx => valueEqZero_1430 X E hx
  let aevalEqPolynomial : Basis (Fin (X.m + X.s)) X.K (Derivation ℚ X.K X.K) :=
    Basis.mk (linearIndependentDual X hSpanGtWithLp) fun E _ => by
      rw [hexpImpl E]
      exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have hderImpl : ∀ i, aevalEqPolynomial i = D i := fun i => Basis.mk_apply _ _ _
  have isLeftInProof_7 : ∀ a, D (Fin.natAdd X.m a) = X.D a := by
    intro a
    rw [hexpImpl (X.D a)]
    simp only [coordEqNatAdd X hS, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  let A : EtaleCoordinatesBasisDerivationData X := ⟨aevalEqPolynomial, hB, intermediateFieldInProof_102 X hS, intermediateFieldGen X hS, fun i j => by rw [hderImpl]; exact hSpanGtWithLp i j,
    fun a => by rw [hderImpl]; exact isLeftInProof_7 a⟩
  refine ⟨A, chartInProof_10 X A hS, hT, fun R _ φ e => ?_⟩
  have hc : φ ∘ A.chartImpl.y = (φ ∘ X.y) ∘ equivEmptySum X := by rw [chartIdentity_11 X A]; rfl
  rw [hc]
  exact ⟨exceptionalIff_2 _ _, algOfSizeIff _ _⟩

end Arithmetic.TangentVectorBounds
