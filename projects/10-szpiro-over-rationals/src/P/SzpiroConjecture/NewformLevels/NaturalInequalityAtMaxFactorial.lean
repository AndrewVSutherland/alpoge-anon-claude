module
public import P.SzpiroConjecture.NewformLevels.AbcStatementNaturalInequalityAt
public import P.SzpiroConjecture.NewformLevels.Corollaries2

@[expose] public section

namespace Corollaries

open AbcStatement Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

open scoped Classical in
def NaturalInequalityAtWeierstrass_7 : Prop :=
  ∀ K : ℕ → ℕ, (∀ n : ℕ, NaturalInequalityAt (1 / ((n : ℝ) + 1)) (K n)) → ∀ m : ℕ, 5 ≤ m →
    ∀ (W : WeierstrassCurve ℤ) (L : PeriodPair) (M : ℕ) (f : CuspForm (Gamma0 M) 2) (G : ℂ → ℂ)
      (r k : ℕ) (B : ℝ), IsGloballyMinimalCastRingHom W L f → DifferentiableLSeriesCondition (W.baseChange ℚ).LFunction G →
      FactorialLogCondition f G r B → ∀ P : Fin k → (W.baseChange ℚ).toAffine.Point, LinearIndependent ℤ P →
        ‖iteratedDeriv r G 1‖ * (cardTorsion (W.baseChange ℚ) : ℝ) ^ 2 ≤
          3 * (maxFactorial_2 (K 49) : ℝ) ^ 2 * (4 / 3) ^ (k * k) *
            (2 / jumpVojtaConst (K 49)) ^ k * B *
            sizeRoot (1 / ((m : ℝ) + 1)) (K m) (corollariesInProof_3 W) *
            twoCubicInProof (W.map (Int.castRingHom ℝ)) * canonicalHeightsPoly (W.baseChange ℚ) P ∧
        ∃ Q : Fin k → (W.baseChange ℚ).toAffine.Point,
          Submodule.span ℤ (Set.range Q) = Submodule.span ℤ (Set.range P) ∧ ∀ i,
            limUnderAtTop_3 (W.baseChange ℚ) (Q i) ≤
              (4 / 3) ^ (k * k) * (2 / jumpVojtaConst (K 49)) ^ (k - 1) * canonicalHeightsPoly (W.baseChange ℚ) P

def NaturalInequalityAtMaxFactorial : Prop :=
  ∀ K : ℕ → ℕ, (∀ n : ℕ, NaturalInequalityAt (1 / ((n : ℝ) + 1)) (K n)) →
    WeierstrassCurveToAffineCondition_6 (jumpVojtaConst (K 49) / 2) (maxFactorial_2 (K 49))

theorem hmOneDivLtOneDivOfLt (argumentInProof_23 : NaturalInequalityAtPrimeCondition) (argumentInProof_11 : CorollariesCondition_40)
    (stdAddCharInProof_10 : MaxFactorialCondition) (hInt : NaturalInequalityAtCondition_2) (hCoeffInProof_8 : CorollariesCondition_15) :
    NaturalInequalityAtWeierstrass_7 := by
  intro K hK m hm W L M f G r k B hD hG hB P hP
  have hS := eqZeroOrPosOnePos hInt hCoeffInProof_8 hK
  obtain ⟨hc, hL⟩ := argumentInProof_11 _ hS
  have hm' : (5 : ℝ) ≤ m := by exact_mod_cast hm
  have hSubMemPow : 1 / ((m : ℝ) + 1) < 1 / 5 :=
    one_div_lt_one_div_of_lt (by norm_num) (by linarith)
  exact argumentInProof_23 _ _ _ _ (by positivity) hSubMemPow (kBound_7 (hK m)) (hK m) hc hL (stdAddCharInProof_10 _ hS)
    W L M f G r k B hD hG hB P hP

theorem corollariesInProof_279 (hEvalGtElim : PrimeConditionIsOfFinAddOrder_4) (argumentInProof_11 : CorollariesCondition_40)
    (stdAddCharInProof_10 : MaxFactorialCondition) (hInt : NaturalInequalityAtCondition_2) (hCoeffInProof_8 : CorollariesCondition_15) :
    NaturalInequalityAtMaxFactorial := by
  intro K hK
  have hS := eqZeroOrPosOnePos hInt hCoeffInProof_8 hK
  obtain ⟨hc, hL⟩ := argumentInProof_11 _ hS
  exact hEvalGtElim _ _ hc hL (stdAddCharInProof_10 _ hS)

end Corollaries
