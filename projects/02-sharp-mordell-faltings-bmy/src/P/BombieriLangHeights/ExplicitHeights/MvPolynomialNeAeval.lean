module
public import P.BombieriLangHeights.ExplicitHeights.MvPolynomialNeAeval2
public import P.BombieriLangHeights.ExplicitHeights.BoundedDegreeEqAeval
public import P.BombieriLangHeights.ExplicitHeights.Hframe

@[expose] public section

noncomputable section
namespace Arithmetic.ExplicitHeights.PairConditionValuationCondition

open AbcStatement MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm

theorem mvPolynomialNeAeval_5 (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k : ℕ) {N : ℕ}
    (f : Fin N → P.K) (g₀ g₁ : ℕ) (hb : QuotOfSizeMatrixDetCondition g₁ P T m k f) (hfr : TagMatrixIccData g₁ P m k f) :
    ∃ (g : ℕ) (q : MvPolynomial (Fin (P.M + 1)) ℤ) (p : Fin N → MvPolynomial (Fin (P.M + 1)) ℤ),
      g₀ ≤ g ∧ QuotOfSizeMatrixDetCondition g P T m k f ∧ TagMatrixIccData g P m k f ∧ (∀ i, Bounded g (p i)) ∧
        aeval P.x q ≠ 0 ∧ ∀ i, aeval P.x q * f i = aeval P.x (p i) := by
  obtain ⟨q, p, hq, hp⟩ := mvPolynomialNeAeval_7 P f
  choose s hs using fun i => boundedDegreeEqAeval (p i)
  have hle : ∀ i, s i ≤ ∑ j, s j := fun i =>
    Finset.single_le_sum (fun j _ => Nat.zero_le (s j)) (Finset.mem_univ i)
  refine ⟨g₀ + g₁ + ∑ j, s j, q, p, by omega, hsizeExceptional (by omega) hb,
    hframeInProof (by omega) hfr, fun i => boundedDegree ((hle i).trans (Nat.le_add_left _ _)) (hs i),
    hq, hp⟩

end Arithmetic.ExplicitHeights.PairConditionValuationCondition
