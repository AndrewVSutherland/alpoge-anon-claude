module
public import P.EffectiveFaltingsCosets.EffectiveSpecialisation.MvPolynomialNeAeval2
public import P.EffectiveFaltingsCosets.EffectiveSpecialisation.OptionElimBounded
public import P.EffectiveVojtaInequality.SizeCalculusRules.Count
public import P.EffectiveFaltingsCosets.EffectiveSpecialisation.LeSelfPowPowPos

@[expose] public section

noncomputable section
namespace Corollaries.GeneratedCotangent.AevalMvPowerSeriesTheory
open NumberField Height Module MvPolynomial Arithmetic.V.EffectiveForm

private theorem bStrictBound_3 {G : ℕ → ℕ} (hG : ValuationCondition G) (b : ℕ) : b < G b :=
  calc b < b + 2 := by omega
    _ ≤ (b + 2) ^ (b + 2) := Nat.le_self_pow (by omega) _
    _ ≤ G b := hG.2 b

private theorem algOfSizeEffectiveForm_2 {G : ℕ → ℕ} (hG : ValuationCondition G) (toSInProof : SizeCalculus.AlgOfSizeQuotOfSizeCondition G)
    (E : FieldCharZeroCharZeroQuotData) {ι κ : Type} (W : ι → E.K) (m : ℕ) (hW : ∀ l, AlgOfSize (G m) E.y (W l))
    (a : κ → E.K) (ha : ∀ j, QuotOfSize (EffectiveFormImpl.effectiveForm m) W (a j)) (j : κ) :
    AlgOfSize (G (G (EffectiveFormImpl.effectiveForm m))) E.y (a j) :=
  (toSInProof E (G (EffectiveFormImpl.effectiveForm m)) ι).1 W (a j) (fun l ↦ AlgOfSize.mono (hG.1 (EffectiveFormImpl.mBound_8 m)) (hW l))
    (QuotOfSize.mono (bStrictBound_3 hG _).le (ha j))

theorem algOfSizeEffectiveForm {G : ℕ → ℕ} (filterInProof_55 : ValuationCondition G) (toSInProof : SizeCalculus.AlgOfSizeQuotOfSizeCondition G) (E : FieldCharZeroCharZeroQuotData)
    {ι κ : Type} (W : ι → E.K) (m : ℕ) (hW : ∀ l, AlgOfSize (G m) E.y (W l))
    (a : κ → E.K) (ha : ∀ j, QuotOfSize (EffectiveFormImpl.effectiveForm m) W (a j)) (j : κ) :
    AlgOfSize (EffectiveFormImpl.effectiveForm_4 G m) E.y (a j) :=
  AlgOfSize.mono (filterInProof_55.1 (bStrictBound_3 filterInProof_55 _).le)
    (algOfSizeEffectiveForm_2 filterInProof_55 toSInProof E W m hW a ha j)

theorem mvPolynomialNeAeval_10 {G : ℕ → ℕ} (filterInProof_55 : ValuationCondition G) (toSInProof : SizeCalculus.AlgOfSizeQuotOfSizeCondition G)
    (integralNormalizationInProof : SizeCalculus.InrInlCarrier G) (E : FieldCharZeroCharZeroQuotData) {ι κ : Type} [Fintype κ] (W : ι → E.K)
    (m : ℕ) (hτ : Fintype.card E.τ ≤ m) (hW : ∀ l, AlgOfSize (G m) E.y (W l))
    (hκ : Fintype.card κ ≤ EffectiveFormImpl.effectiveForm m) (a : κ → E.K)
    (ha : ∀ j, QuotOfSize (EffectiveFormImpl.effectiveForm m) W (a j)) (y : E.K) (hyWImpl : AlgOfSize (G m) E.y y)
    (hy : IsAlgebraic (IntermediateField.adjoin ℚ (Set.range a)) y) :
    ∃ (L : ℕ) (A : Fin (L + 1) → MvPolynomial κ ℤ), L ≤ EffectiveFormImpl.effectiveForm_4 G m ∧
      (∀ j, Bounded (EffectiveFormImpl.effectiveForm_4 G m) (A j)) ∧
      aeval a (A (Fin.last L)) ≠ 0 ∧ ∑ j, aeval a (A j) * y ^ (j : ℕ) = 0 := by
  classical
  set g₂ := G (G (EffectiveFormImpl.effectiveForm m))
  have hf : EffectiveFormImpl.effectiveForm m < G (EffectiveFormImpl.effectiveForm m) := bStrictBound_3 filterInProof_55 _
  have hf₂ : G (EffectiveFormImpl.effectiveForm m) < g₂ := bStrictBound_3 filterInProof_55 _
  have hmgImpl : m ≤ g₂ := (EffectiveFormImpl.mBound_8 m).trans (hf.trans hf₂).le
  have monicInProof_33 : G m ≤ g₂ := (filterInProof_55.1 (EffectiveFormImpl.mBound_8 m)).trans hf₂.le
  obtain ⟨s, hs⟩ := (AlgebraicIndependent.matroid ℚ E.K).exists_isBasis (Set.range a)
  obtain ⟨hind, hsub, -⟩ := AlgebraicIndependent.matroid_isBasis_iff.mp hs
  have hIsAlgebraicEqBy : IsAlgebraic (Algebra.adjoin ℚ s) y :=
    (AlgebraicIndependent.isAlgebraic_adjoin_iff_of_matroid_isBasis hs).mpr
      (IntermediateField.isAlgebraic_adjoin_iff.mp hy)
  choose e he using fun x : s ↦ hsub x.2
  have hae : a ∘ e = ((↑) : s → E.K) := funext he
  have hInjectiveEqEquivFin_2 : Function.Injective e := fun x x' h ↦ Subtype.ext (by rw [← he x, ← he x', h])
  have : Fintype s := Fintype.ofInjective e hInjectiveEqEquivFin_2
  have hcard : Fintype.card s ≤ Fintype.card κ := Fintype.card_le_of_injective e hInjectiveEqEquivFin_2
  have linearIndependentInProof_55 : AlgebraicIndependent ℚ ((↑) : s → E.K) := hind
  have hDepPos_3 : ¬ AlgebraicIndependent ℚ (fun o : Option s ↦ o.elim y ((↑) : s → E.K)) := by
    rw [AlgebraicIndependent.option_iff, Subtype.range_coe]
    exact fun h ↦ h.2 hIsAlgebraicEqBy
  have hfam : E.FamImpl g₂ (fun o : Option s ↦ o.elim y ((↑) : s → E.K)) := by
    refine ⟨hτ.trans hmgImpl, ?_, ?_⟩
    · rw [Fintype.card_option]
      omega
    · rintro (_ | x)
      · exact AlgOfSize.mono monicInProof_33 hyWImpl
      · obtain ⟨j, hj⟩ := hsub x.2
        change AlgOfSize g₂ E.y (x : E.K)
        rw [← hj]
        exact algOfSizeEffectiveForm_2 filterInProof_55 toSInProof E W m hW a ha j
  obtain ⟨H, hH, boundedDegree_138, cardFinset⟩ := integralNormalizationInProof E g₂ (Option s) _ hfam hDepPos_3
  obtain ⟨L, A, hL, hA, hlast, hsum⟩ :=
    mvPolynomialNeAeval_12 _ linearIndependentInProof_55 y H hH cardFinset
  refine ⟨L, fun j ↦ rename e (A j), hL.trans boundedDegree_138.1, fun j ↦ ?_, ?_, ?_⟩
  · dsimp only
    rw [hA j]
    exact Bounded.rename e (Bounded.optionEquivLeftEqCoeff boundedDegree_138 j)
  · rwa [aeval_rename, hae]
  · simpa only [aeval_rename, hae] using hsum

end Corollaries.GeneratedCotangent.AevalMvPowerSeriesTheory
