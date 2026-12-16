import P.SiegelModularVarieties.LieNormalizers.ClsToC
import P.SiegelModularVarieties.LieNormalizers.NotInPrime

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.ThetaGaloisOrbits
open Matrix Complex SiegelModularVarieties NumberField
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

abbrev PrimrecConstCondition (r : ℕ) := {p : Fin r × Fin r // p.1 ≤ p.2}
def rtImpl {κ : Type} (x : κ → ℂ) (k : κ × κ) : ℂ := x k.1 / x k.2
def idealSpan_2 (S : Matrix (Fin r) (Fin r) ℚ) (m : PrimrecConstCondition r) : ℚ :=
  (fun j => if j = m.1.1 ∨ j = m.1.2 then (1 : ℚ) else 0) ⬝ᵥ S *ᵥ fun j => if j = m.1.1 ∨ j = m.1.2 then 1 else 0
def IsSymmSubCondition (𝔲 : Sub r) : Prop := ∀ S ∈ 𝔲, S.IsSymm
def LieTCondition (𝔲 : Sub r) (X : ℝ) (T T' : Pt (g + r)) : Prop := ∃ (𝔮 : Lie ((g + g) + (r + r))) (N : ℕ), (N : ℝ) ≤ X ∧
  OptimalSubvarieties.IntegralIdentityLogCondition 𝔮 (boundedDegreeMembership T T') ∧ TotalDegreeCondition 𝔮 N ∧
    ∀ T₀ ∈ OptimalSubvarieties.submoduleSubmodule (detNeAlgebraMap g 𝔲) T, ∀ T'' ∈ detEqUniv g r, OptimalSubvarieties.IntegralIdentityLogCondition 𝔮 (boundedDegreeMembership T₀ T'') → T'' ∈ OptimalSubvarieties.submoduleSubmodule (lieInProof_2 𝔲 T') T'
def SubValuationSubringCondition (𝔲 : Sub r) (B : ℕ) (T : Pt (g + r)) : Prop := ∃ 𝔫, OptimalSubvarieties.SubSubmoduleCondition 𝔫 T ∧ OptimalSubvarieties.submoduleSubmodule 𝔫 T ⊆ OptimalSubvarieties.submoduleSubmodule (lieInProof_2 𝔲 T) T ∧
  ¬ OptimalSubvarieties.submoduleSubmodule 𝔫 T ⊆ OptimalSubvarieties.submoduleSubmodule (detNeAlgebraMap g 𝔲) T ∧ TotalDegreeCondition 𝔫 B
def DimFinrankCondition (M : ℕ) (𝔲 : Sub r) (T : Pt (g + r)) (O : ValuationSubring ℂ) : Prop :=
  ∃ (χ : PrimrecConstCondition r → ℤ) (c : Option (PrimrecConstCondition r) → toLexInProof g M), (∀ S ∈ 𝔲, ∑ m, (χ m : ℚ) * idealSpan_2 S m = 0) ∧
    (∀ o c', O.valuation (OptimalSubvarieties.co M T (o, c')) ≤ O.valuation (OptimalSubvarieties.co M T (o, c o))) ∧
    O.valuation (∏ m, (OptimalSubvarieties.co M T (some m, c (some m)) / OptimalSubvarieties.co M T (none, c none)) ^ χ m) ≠ 1
def matrixInProof_2 (M : ℕ) (𝔲 : Sub r) (T : Pt (g + r)) : Prop := ∃ (s : Finset (PrimrecConstCondition r)) (c : Option (PrimrecConstCondition r) → toLexInProof g M),
  Function.Bijective (fun (S : 𝔲) (m : s) => idealSpan_2 S.1 m.1) ∧ OptimalSubvarieties.co M T (none, c none) ≠ 0 ∧
    ∀ m ∈ s, OptimalSubvarieties.co M T (some m, c (some m)) = OptimalSubvarieties.co M T (none, c none)
def MetricBallCondition_4 (𝔲 : Sub r) (V : Set (Pt (g + r))) (p : Pt (g + r)) : Prop := ∀ T : ℂ → Pt (g + r), MetricBallCondition_3 T → T 0 = p →
  (∀ t ∈ Metric.ball (0 : ℂ) 1, T t ∈ V) → MvPolynomialMetricCondition 1 (existsNeZeroInjective T) → ∀ t ∈ Metric.ball (0 : ℂ) 1, T t ∈ OptimalSubvarieties.submoduleSubmodule (detNeAlgebraMap g 𝔲) p
def MvPolynomialAevalCondition (M : ℕ) (T : Pt (g + r)) (k : snocLast) (y : elimAddCases g r M × elimAddCases g r M → k) : Prop :=
  T ∈ detEqUniv g r ∧ mvPolynomialInProof_7 M ∈ k ∧ ∀ i, (y i : ℂ) = rtImpl (OptimalSubvarieties.co M T) i

def SubringMatrixCondition_3 : Prop := subringInProof_10 fun g r M 𝔲 D => ∃ c : ℕ, ∀ p ∈ detEqUniv g r, ∃ T ∈ OptimalSubvarieties.submoduleSubmodule (detNeAlgebraMap g 𝔲) p, matrixInProof_2 M 𝔲 T ∧
  ∀ k : snocLast, mvPolynomialInProof_7 M ∈ k → (∀ i, rtImpl (D.θ p) i ∈ k) → F.IntermediateFieldFiniteDimensional k.toSubfield c (OptimalSubvarieties.co M T)
def SubringNumberFieldCondition_8 : Prop := subringInProof_10 fun g r M 𝔲 D => ∀ (E : snocLast) [NumberField E] V, F.ClosedImpl (detEqUniv g r) (F.mvPolynomialIsHomogeneous_3 D.θ E) V →
  ∃ C : ℝ, ∀ T ∈ V, ∀ (k k₁ : snocLast) [NumberField k] [NumberField k₁] y (t : ℝ), E ≤ k → mvPolynomialInProof_7 M ∈ k →
    (∀ i, rtImpl (D.θ T) i ∈ k) → MvPolynomialAevalCondition M T k₁ y → matrixInProof_2 M 𝔲 T → MetricBallCondition_4 𝔲 V T → submoduleInProof_3 k (DimFinrankCondition M 𝔲 T) t →
      ht y ≤ C * (logDiscr_2 k + t + Module.finrank ℚ k)
def SubNumberFieldCondition_2 (g r M : ℕ) (P : Pt (g + r) → Pt (g + r) → ValuationSubring ℂ → Prop) : Prop :=
  ∃ c : ℕ, ∀ A : ℝ, 2 ≤ A → ∃ B : ℕ, ∀ (𝔲 : Sub r) (T T' : Pt (g + r)) (k : snocLast) [NumberField k] y y', IsSymmSubCondition 𝔲 →
    MvPolynomialAevalCondition M T k y → MvPolynomialAevalCondition M T' k y' →
    (submoduleInProof_3 k (fun O => NotInPrimeSubalgebraCondition (rtImpl (OptimalSubvarieties.co M T)) (rtImpl (OptimalSubvarieties.co M T')) O ∧ P T T' O) (ht y / A + A ^ c) ∨ LieTCondition 𝔲 (A ^ c) T T') ∧
    (submoduleInProof_3 k (fun O => NotInPrimeSubalgebraCondition (rtImpl (OptimalSubvarieties.co M T)) (rtImpl (OptimalSubvarieties.co M T')) O ∧ P T T' O ∧
      (T' ∉ fixedFieldMemIcc (subgroupInProof_5 g r M) (OptimalSubvarieties.submoduleSubmodule (detNeAlgebraMap g 𝔲) T) ∨ DimFinrankCondition M 𝔲 T' O)) (ht y / A + A ^ c) ∨ SubValuationSubringCondition 𝔲 B T')
def NumberFieldLieCondition : Prop := ∀ g, PrimesPminLogPminData fun M => ∀ r, SubNumberFieldCondition_2 g r M fun _ _ _ => True
def NumberFieldLieCondition_2 : Prop := ∀ g, PrimesPminLogPminData fun M => ∀ r, ∃ c : ℕ, ∀ (T : Pt (g + r)) (k : snocLast) [NumberField k] y, MvPolynomialAevalCondition M T k y →
  ∃ (𝔥 : Lie (g + r)) (N : ℕ), OptimalSubvarieties.IntegralIdentityLogCondition 𝔥 T ∧ (∀ A ∈ 𝔥, ∀ B ∈ 𝔥, A * B - B * A ∈ OptimalSubvarieties.subDep T) ∧ TotalDegreeCondition 𝔥 N ∧
    (N : ℝ) ≤ (Module.finrank ℚ k + ht y + 2) ^ c
def SubringSubfieldCondition : Prop := subringInProof_10 fun g r M _ D => ∀ (E : Subfield ℂ) V σ p p', ex (1 / (2 * M ^ 2)) ∈ E →
  F.ClosedImpl (detEqUniv g r) (F.mvPolynomialIsHomogeneous_3 D.θ E) V → (∀ y ∈ E, σ y = y) → F.ClosedConditionDimCondition_2 (detEqUniv g r) D.θ σ p p' →
    D.ClosedConditionDimCondition V p' → D.ClosedConditionDimCondition V p
def ForAllDataCondition_10 : Prop :=
  FromBlocksUCondition → CoeffMembershipSingleCondition → SubIsSymmCondition → SubringSpecCondition → SubringClosedCondition_2 → SubringClosedCondition → SubringSubfieldCondition → SubringMatrixCondition_3 → SubsemiringDepCondition → SubringNumberFieldCondition_8 → NumberFieldLieCondition → NumberFieldLieCondition_2 → OptimalSubvarieties.NumberFieldMvPolynomialCondition_34 ForAllDataInProof

def ValuationCondition_3 (M : ℕ) (T : Pt (g + r)) (O : ValuationSubring ℂ) : Prop := ∀ a : idealMvPowerSeries_2 g → ℤ, ∃ c : toLexInProof g M,
  (∀ i, (2 * M : ℤ) ∣ 4 * ((c i : ℕ) : ℤ) - M * a i) ∧
    ∀ c', O.valuation (OptimalSubvarieties.co M T (none, c')) ≤ O.valuation (OptimalSubvarieties.co M T (none, c))
def ValuationConditionCondition_3 : Prop := ∀ g, PrimesPminLogPminData fun M => ∀ r, SubNumberFieldCondition_2 g r M fun _ T' O => ValuationCondition_3 M T' O ∧ ¬ DimFinrankCondition M ⊥ T' O
def ValuationConditionCondition_30 : Prop := ∀ g, PrimesPminLogPminData fun M => ∀ r, SubNumberFieldCondition_2 g r M fun _ T' O => ValuationCondition_3 M T' O

end OptimalSubvarieties.ThetaGaloisOrbits
