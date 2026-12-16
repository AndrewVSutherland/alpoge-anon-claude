module
public import P.DiophantineApplications.PlaneModelHeights.LiftCondition

@[expose] public section

noncomputable section
namespace Corollaries.Curves
open NumberField Module Polynomial IntermediateField Arithmetic.V Arithmetic.V.EffectiveForm AbcStatement Corollaries.ModelValuationSubringFieldAdjoinData

section Defs
variable {k K : Type} [Field k] [Field K] [Algebra k K]

def MatrixIsSymmHermiteHermiteData.elimInProof_71 (𝓑 : MatrixIsSymmHermiteHermiteData k K) (i : Option (Fin (𝓑.m + 1))) : K :=
  i.elim 1 fun l => 𝓑.D (𝓑.ω l)

def MatrixIsSymmHermiteHermiteData.elimInProof_50 (𝓑 : MatrixIsSymmHermiteHermiteData k K) (i : Option (Fin (𝓑.m + 1))) : K :=
  i.elim 1 fun l => 𝓑.t ^ 2 * 𝓑.D (𝓑.ω l / 𝓑.t ^ 𝓑.d l)

def corollariesCurves_4 {ι : Type} (v : ι → K) (i : ι × ι × ι) : K := v i.1 * v i.2.1 * v i.2.2

def MatrixIsSymmHermiteHermiteData.detInProof (𝓑 : MatrixIsSymmHermiteHermiteData k K) (a b : 𝓑.CardCarrier) : K := 𝓑.s a * 𝓑.D (𝓑.s b) - 𝓑.s b * 𝓑.D (𝓑.s a)
end Defs

section defsInProof_2
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

def MatrixIsSymmHermiteHermiteData.PrimeIsAlgClosedCondition (𝓑 : MatrixIsSymmHermiteHermiteData F K) (n : ℕ) (H : ℝ) {ι : Type} [Fintype ι] (v : ι → K) (f : K) : Prop :=
  ∃ c : Fin (𝓑.m + 1) → ι → F[X], (∀ l i, (c l i).natDegree ≤ n ∧ ∀ j, ht ((c l i).coeff j) ≤ H) ∧
    f = ∑ l, ∑ i, aeval 𝓑.t (c l i) * 𝓑.ω l * v i

def MatrixIsSymmHermiteHermiteData.NatDegreeCoeffCondition_8 (𝓑 : MatrixIsSymmHermiteHermiteData F K) (n : ℕ) (H : ℝ) {ι : Type} [Fintype ι] (v : ι → K) (f : K) : Prop :=
  ∃ c : Fin (𝓑.m + 1) → ι → F[X], (∀ l i, (c l i).natDegree ≤ n ∧ ∀ j, ht ((c l i).coeff j) ≤ H) ∧
    f = ∑ l, ∑ i, aeval 𝓑.t⁻¹ (c l i) * (𝓑.ω l / 𝓑.t ^ 𝓑.d l) * v i
end defsInProof_2

def CharZeroDerivationCondition_22 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (t : K) (m : ℕ)
  (ω : Fin (m + 1) → K) (D : Derivation k K K) (s : K), IsCurveFunctionField k K → Transcendental k t → D t = 1 →
  (∀ f : K, IsIntegral (Algebra.adjoin k {t}) f ↔ ∃ c : Fin (m + 1) → k[X], f = ∑ l, aeval t (c l) * ω l) →
  RelIndexCondition k t s → ∃ c : Fin (m + 1) → Option (Fin (m + 1)) → k[X],
    s = ∑ l, ∑ i, aeval t (c l i) * ω l * i.elim 1 fun l' => D (ω l')

def CharZeroDerivationCondition_25 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (t : K) (m : ℕ)
  (ω : Fin (m + 1) → K) (D : Derivation k K K) (s s' : K), IsCurveFunctionField k K → Transcendental k t → D t = 1 →
  (∀ f : K, IsIntegral (Algebra.adjoin k {t}) f ↔ ∃ c : Fin (m + 1) → k[X], f = ∑ l, aeval t (c l) * ω l) →
  RelIndexCondition k t s → RelIndexCondition k t s' →
    ∃ c : Fin (m + 1) → Option (Fin (m + 1)) × Option (Fin (m + 1)) × Option (Fin (m + 1)) → k[X],
      s * D s' - s' * D s = ∑ l, ∑ i, aeval t (c l i) * ω l *
        corollariesCurves_4 (fun j : Option (Fin (m + 1)) => j.elim 1 fun l' => D (ω l')) i

def NumberFieldSizedCondition_6 : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (𝓑 : MatrixIsSymmHermiteHermiteData F K)
  (P : F[X][X]) (y : K) (g : ℕ) (H : ℝ), SizedImpl 𝓑 P y g H → ∀ a b,
    (∃ n H', 𝓑.PrimeIsAlgClosedCondition n H' 𝓑.elimInProof_71 (𝓑.s a)) ∧
    (∃ n H', 𝓑.NatDegreeCoeffCondition_8 n H' 𝓑.elimInProof_50 (𝓑.t ^ 2 * 𝓑.s a)) ∧
    (∃ n H', 𝓑.PrimeIsAlgClosedCondition n H' (corollariesCurves_4 𝓑.elimInProof_71) (𝓑.detInProof a b)) ∧
    ∃ n H', 𝓑.NatDegreeCoeffCondition_8 n H' (corollariesCurves_4 𝓑.elimInProof_50) (𝓑.t ^ 6 * 𝓑.detInProof a b)

def NumberFieldMatrixCondition_22 : Prop := ∀ (F : Type) [Field F] [NumberField F] (p q : ℕ) (A : Matrix (Fin p) (Fin q) F)
  (b : Fin p → F) (H : ℝ), 0 ≤ H → (∀ i j, ht (A i j) ≤ H) → (∀ i, ht (b i) ≤ H) → (∃ x, A.mulVec x = b) →
    ∃ x, A.mulVec x = b ∧ ∀ j, ht (x j) ≤ (p + q + 2) ^ (p + q + 2) * (1 + H)

def NumberFieldSizedCondition_4 (G : ℕ → ℕ) : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K]
  [Algebra F K] (𝓑 : MatrixIsSymmHermiteHermiteData F K) (P : F[X][X]) (y : K) (g : ℕ) (H : ℝ), SizedImpl 𝓑 P y g H →
    ∃ q q' : F[X], q ≠ 0 ∧ q' ≠ 0 ∧ q.natDegree ≤ G g ∧ q'.natDegree ≤ G g ∧
      (∀ j, ht (q.coeff j) ≤ G g * (1 + H) ∧ ht (q'.coeff j) ≤ G g * (1 + H)) ∧
      (∀ i, 𝓑.PrimeIsAlgClosedCondition (G g) (G g * (1 + H)) (fun _ : Unit => (1 : K)) (aeval 𝓑.t q * 𝓑.elimInProof_71 i) ∧
        𝓑.NatDegreeCoeffCondition_8 (G g) (G g * (1 + H)) (fun _ : Unit => (1 : K)) (aeval 𝓑.t⁻¹ q' * 𝓑.elimInProof_50 i)) ∧
      ∀ a, 𝓑.PrimeIsAlgClosedCondition (G g) (G g * (1 + H)) (fun _ : Unit => (1 : K)) (aeval 𝓑.t q * 𝓑.s a) ∧
        𝓑.NatDegreeCoeffCondition_8 (G g) (G g * (1 + H)) (fun _ : Unit => (1 : K)) (aeval 𝓑.t⁻¹ q' * (𝓑.t ^ 2 * 𝓑.s a))

def NumberFieldSizedCondition_2 (G : ℕ → ℕ) : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (𝓑 : MatrixIsSymmHermiteHermiteData F K) (P : F[X][X]) (y : K) (g : ℕ) (H : ℝ), SizedImpl 𝓑 P y g H → ∀ a b,
    𝓑.PrimeIsAlgClosedCondition (G g) (G g * (1 + H)) 𝓑.elimInProof_71 (𝓑.s a) ∧
    𝓑.NatDegreeCoeffCondition_8 (G g) (G g * (1 + H)) 𝓑.elimInProof_50 (𝓑.t ^ 2 * 𝓑.s a) ∧
    𝓑.PrimeIsAlgClosedCondition (G g) (G g * (1 + H)) (corollariesCurves_4 𝓑.elimInProof_71) (𝓑.detInProof a b) ∧
    𝓑.NatDegreeCoeffCondition_8 (G g) (G g * (1 + H)) (corollariesCurves_4 𝓑.elimInProof_50) (𝓑.t ^ 6 * 𝓑.detInProof a b)

def NumberFieldSizedCondition_5 (G : ℕ → ℕ) : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (𝓑 : MatrixIsSymmHermiteHermiteData F K) (P : F[X][X]) (y : K) (g : ℕ) (H : ℝ), SizedImpl 𝓑 P y g H → ∀ (O : pointsImpl F K)
  (w : AbsoluteValue F ℝ) (ν : ℝ), 1 ≤ ν → (∀ l l' a j, w ((𝓑.table l l' a).coeff j) ≤ ν) → 𝓑.t ∈ O.1 →
    (∀ l, 𝓑.ω l ∈ O.1) →
      (w (valueImpl O 𝓑.t) ≤ 1 → ∀ l, IsNonarchimedeanCondition w (G g) (valueImpl O (𝓑.ω l)) (ν ^ G g)) ∧
      (1 ≤ w (valueImpl O 𝓑.t) → ∀ l, IsNonarchimedeanCondition w (G g) (valueImpl O (𝓑.ω l / 𝓑.t ^ 𝓑.d l)) (ν ^ G g))

def CorollariesCurvesCondition_8 : Prop := CharZeroDerivationCondition_22 → CharZeroDerivationCondition_25 → NumberFieldSizedCondition_6

def ValuationConditionCondition_24 : Prop := ValuationConditionJumpCondition → ∀ G, ValuationCondition G → NumberFieldSizedCondition_4 G^[3]

def ValuationConditionCondition_33 : Prop := ValuationConditionJumpCondition → NumberFieldSizedCondition_6 → NumberFieldMatrixCondition_22 → ∀ G, ValuationCondition G →
  NumberFieldSizedCondition_4 G → NumberFieldSizedCondition_2 G^[3]

def ValuationConditionCondition_28 : Prop := ValuationConditionJumpCondition → DerivationValuationCondition → ∀ G, ValuationCondition G → NumberFieldSizedCondition_5 G^[3]

def LiftCondition_186 : Prop := ValuationConditionJumpCondition → DerivationValuationCondition → CharZeroLinearIndependentCondition → ∀ G G', Lift G G' → SubmonoidConditionRepCondition G →
  NumberFieldSizedCondition_2 G^[9] → NumberFieldSizedCondition_5 G^[3] → NumberFieldSizedCondition G'

def LiftConditionCondition_22 : Prop := CharZeroDerivationCondition_22 → CharZeroDerivationCondition_25 → CorollariesCurvesCondition_8 → NumberFieldMatrixCondition_22 →
  ValuationConditionCondition_24 → ValuationConditionCondition_33 → ValuationConditionCondition_28 → LiftCondition_186 → ValuationConditionJumpCondition → LiftCondition_8

end Corollaries.Curves
