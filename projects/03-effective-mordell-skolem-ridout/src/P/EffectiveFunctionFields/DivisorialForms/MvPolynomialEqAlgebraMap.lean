module
public import P.EffectiveFunctionFields.DivisorialForms.Sized

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.SizedThetaPresentations
open MvPolynomial Arithmetic.V.EffectiveForm Arithmetic.EffectiveAlgebra Fintype
open scoped Nat

variable {g M : ℕ}

private theorem dEqE_5 {d e : ℕ} {x : FractionRingSubalgebraOpensCarrier g} (hd : SubalgebraOpensAlgebraMapCondition d x)
    (he : SubalgebraOpensAlgebraMapCondition e x) (hx : x ≠ 0) : d = e := by
  by_contra hde
  have hs : ∀ k ∈ ({d, e} : Finset ℕ), SubalgebraOpensAlgebraMapCondition k (if k = d then x else -x) := by
    intro k hk
    rcases Finset.mem_insert.1 hk with rfl | hk
    · simpa using hd
    · rw [Finset.mem_singleton.1 hk]
      have h := he.subalgebraOpens_17 (-1)
      simpa [Ne.symm hde] using h
  have hsum : ∑ k ∈ ({d, e} : Finset ℕ), (if k = d then x else -x) = 0 := by
    simp [Finset.sum_pair hde, Ne.symm hde]
  have h := SubalgebraOpensAlgebraMapCondition.valueEqZero_56 hs hsum d (Finset.mem_insert_self _ _)
  simp only [↓reduceIte] at h
  exact hx h

private theorem oneLePow_9 {G : ℕ → ℕ} (hG : ValuationCondition G) (s : ℕ) : 1 ≤ G^[2] s ∧ s ≤ G^[2] s := by
  have hle : ∀ b, b + 2 ≤ G b := fun b => (Nat.le_self_pow (by omega) (b + 2)).trans (hG.2 b)
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, Function.id_def]
  constructor <;> linarith [hle s, hle (G s)]

private theorem boundedDegreeMvPolynomial {σ : Type} {b : ℕ} (hb : 1 ≤ b) (i : σ) : Bounded b (X i : MvPolynomial σ ℤ) := by
  classical
  refine ⟨by rw [totalDegree_X]; exact hb, ?_⟩
  rw [support_X, Finset.sum_singleton, coeff_X]
  simpa using Nat.one_le_two_pow

private theorem boundedDegreeMvPolynomial_3 {σ : Type} (b : ℕ) : Bounded b (0 : MvPolynomial σ ℤ) :=
  ⟨by rw [totalDegree_zero]; exact Nat.zero_le _, by simp⟩

private theorem isWeightedHomogeneousEqAlgebraMap_2 {P : GenRootAlgebraMapWeightedData g M} {d n : ℕ} (hn : 0 < n) {F : subalgebraOpens g}
    (hF : MatrixOpensCondition d F) {y : P.η} (hy : P.gen y = n * algebraMap (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g) F) :
    ∃ W : MvPolynomial P.CardCarrier ℤ, W.IsWeightedHomogeneous P.expBound d ∧ (W = 0 ∨ W = X (Sum.inr y)) ∧
      aeval P.cardCarrier W = n * algebraMap (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g) F := by
  by_cases h0 : algebraMap (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g) F = 0
  · exact ⟨0, isWeightedHomogeneous_zero _ _ _, Or.inl rfl, by rw [map_zero, h0, mul_zero]⟩
  · have hn' : (n : FractionRingSubalgebraOpensCarrier g) ≠ 0 := by
      rw [← map_natCast (algebraMap ℚ (FractionRingSubalgebraOpensCarrier g))]
      exact (map_ne_zero _).2 (Nat.cast_ne_zero.2 hn.ne')
    have hNeInProof : P.gen y ≠ 0 := by
      rw [hy]
      exact mul_ne_zero hn' h0
    have hfr : SubalgebraOpensAlgebraMapCondition d (P.gen y) := by
      rw [hy]
      exact_mod_cast (algebraMapSubalgebraOpens_3 hF).subalgebraOpens_17 n
    have hwt : P.wt y = d := dEqE_5 (P.genInProof_5 y) hfr hNeInProof
    refine ⟨X (Sum.inr y), ?_, Or.inr rfl, by rw [aeval_X]; exact hy⟩
    have h := isWeightedHomogeneous_X ℤ P.expBound (Sum.inr y : P.CardCarrier)
    rwa [show P.expBound (Sum.inr y) = d from hwt] at h

theorem mvPolynomialEqAlgebraMap_17 {G : ℕ → ℕ} (hG : ValuationCondition G) (hT : ArithmeticAbelianHeightsCondition_8 G) {P : GenRootAlgebraMapWeightedData g M} {s : ℕ}
    (hP : LevelSizedElimConeData P s) (hgood : ArithmeticAbelianHeightsCondition_13 g M) :
    ∃ c : ℕ, 0 < c ∧ c ≤ G^[2] s ∧ ∃ W : Frame g M → MvPolynomial P.CardCarrier ℤ,
      (∀ f, (W f).IsWeightedHomogeneous P.expBound (arithmeticAbelianHeights_2 g) ∧ Bounded (G^[2] s) (W f)) ∧
      (∀ f, aeval P.cardCarrier (W f) = c * algebraMap (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g) (subalgebraOpens_3 M f)) ∧
      ∃ D : (Fin g → CharZeroDerivationRankGermData g M) → MvPolynomial P.CardCarrier ℤ,
        (∀ E, (D E).IsWeightedHomogeneous P.expBound (g + 2) ∧ Bounded (G^[2] s) (D E)) ∧
        ∀ E, aeval P.cardCarrier (D E) = c * algebraMap (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g) (subalgebraOpens_4 M E) := by
  obtain ⟨n, hn, hns, hf, hE⟩ := hP.formsImpl
  choose depGtSubring hyf using hf
  choose normBoundInProof isAlgebraicInProof_148 using hE
  choose W hW using fun f => isWeightedHomogeneousEqAlgebraMap_2 hn (subalgebraOpens_18 M f) (hyf f)
  choose D hD using fun E => isWeightedHomogeneousEqAlgebraMap_2 hn (subalgebraOpens_16 M E) (isAlgebraicInProof_148 E)
  obtain ⟨h1, hs⟩ := oneLePow_9 hG s
  have hb : ∀ (V : MvPolynomial P.CardCarrier ℤ) (y : P.η), (V = 0 ∨ V = X (Sum.inr y)) → Bounded (G^[2] s) V := by
    rintro V y (rfl | rfl)
    · exact boundedDegreeMvPolynomial_3 _
    · exact boundedDegreeMvPolynomial h1 _
  exact ⟨n, hn, hns.trans hs, W, fun f => ⟨(hW f).1, hb _ _ (hW f).2.1⟩, fun f => (hW f).2.2,
    D, fun E => ⟨(hD E).1, hb _ _ (hD E).2.1⟩, fun E => (hD E).2.2⟩

end Arithmetic.AbelianHeights.SizedThetaPresentations
