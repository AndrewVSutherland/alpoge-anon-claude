import P.AbcRelativeForms.EtaleCharts.ArithmeticOneCondition
import P.AbcRelativeForms.EtaleCharts.Height

noncomputable section
namespace Arithmetic.RelativeForm
open Polynomial NumberField Module Arithmetic.One Arithmetic.AllDegreesForm
open AbcStatement (ht logarithmicRadical)

section Defs
variable (k : Type) {F : Type} [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F]

def lmulCharpoly (d : ℕ) (x₀ : F) : Fin d → k := fun i => (Algebra.lmul k F x₀).charpoly.coeff i

def integralIdentityCoeffIdentity (x₀ : F) : ℝ := ht x₀ - logarithmicRadical x₀ - cfInProof F

variable {k} {d : ℕ}

def valuationIdentity_5 (x₀ : F) (u : Fin d → k) : F :=
  let μ := rootMultiplicity x₀ ((arithmeticOne_3 (lmulCharpoly k d x₀)).map (algebraMap k F)) - 1;
  -aeval x₀ (hasseDeriv μ (∑ i, C (u i) * X ^ (i : ℕ))) / aeval x₀ (derivative (hasseDeriv μ (arithmeticOne_3 (lmulCharpoly k d x₀))))

def PowerSeriesCoeffCondition (t u : Fin d → k) (γ : Fin d → PowerSeries k) : Prop :=
  (∀ l, PowerSeries.coeff 0 (γ l) = t l ∧ PowerSeries.coeff 1 (γ l) = u l) ∧
    ∀ f ∈ rangeCoeffSymbols γ, PowerSeries.coeff 0 f = 0 → f = 0

def valuationIdentity_9 (t u : Fin d → k) (f : MvPolynomial (Fin d) ℚ) : k :=
  (∑ l, MvPolynomial.aeval t (MvPolynomial.pderiv l f) * u l) / MvPolynomial.aeval t f

def PowerSeriesCoeffCondition_3 {σ ι : Type} [Fintype σ] (ξ : ι → MvPolynomial (Fin d) ℤ) (a : Fin d → k) (v : Matrix σ (Fin d) k) : Prop :=
  ∀ c : σ → k, ∃ γ : Fin d → PowerSeries k, (∀ l, PowerSeries.coeff 0 (γ l) = a l ∧
    PowerSeries.coeff 1 (γ l) = ∑ b, c b * v b l) ∧ ∀ i, MvPolynomial.aeval a (ξ i) = 0 → MvPolynomial.aeval γ (ξ i) = 0

def AlgebraMapDefsCondition (P : FinitePlace F) (w : FinitePlace k) : Prop := ∃ m : ℕ, 0 < m ∧ ∀ z, P (algebraMap k F z) = w z ^ m
end Defs

def MvPolynomialEffectiveFormCondition : Prop := ∀ d : ℕ, ∃ (N : ℕ) (ξ : Fin N → MvPolynomial (Fin d) ℤ), N ≤ factorialInProof_3 d ∧
  (∀ i, V.EffectiveForm.Bounded (factorialInProof_3 d) (ξ i)) ∧ ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F] (x₀ : F) (s : ℕ) (v : Matrix (Fin s) (Fin d) k), finrank k F = d → x₀ ≠ 0 → x₀ ≠ 1 →
    LinearIndependent k v.row → PowerSeriesCoeffCondition_3 ξ (lmulCharpoly k d x₀) v →
    FinitePlaceInfinitePlaceCondition (fun i : {i // MvPolynomial.aeval (lmulCharpoly k d x₀) (ξ i) ≠ 0} => MvPolynomial.aeval (lmulCharpoly k d x₀) (ξ i))
      (Matrix.of fun b i => ∑ l, MvPolynomial.aeval (lmulCharpoly k d x₀) (MvPolynomial.pderiv l (ξ i)) * v b l)
      (s * integralIdentityCoeffIdentity x₀ - factorialInProof_3 d)

def CharZeroIsAlgClosedCondition_57 : Prop := ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (w : AbsoluteValue L ℝ) (d n q : ℕ) (N : ℝ)
  (ρ : L) (g : (PowerSeries L)[X]) (x : PowerSeries L), n ≤ d → g.Monic → g.natDegree = n → g.eval x = 0 → x ≠ 0 →
  (∀ s ∈ rangeCoeff_2 n g, (PowerSeries.coeff 0 s = 0 → s = 0) ∧ w (powerSeriesCoeff s) ≤ 1) → q.Prime → d < q → IsNonarchimedean w →
  w q < 1 → 1 < N → w ρ ≤ 1 →
  (∀ s ∈ rangeCoeff_2 n g, s ≠ 0 → ∃ e : ℤ, w (PowerSeries.coeff 0 s) = N ^ (-e) ∧ w (powerSeriesCoeff s - ρ * e) < 1) →
    ∃ e : ℚ, ¬ q ∣ e.den ∧ w (PowerSeries.coeff 0 x) = N ^ (-(e : ℝ)) ∧ w (powerSeriesCoeff x - ρ * e) < 1

def NumberFieldCharZeroCondition_3 : Prop := ∀ (k F L : Type) [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F] [Field L]
  [CharZero L] [IsAlgClosed L] [Algebra k L] (d : ℕ) (x₀ : F) (σ : Fin d ≃ (F →ₐ[k] L)) (u : Fin d → k)
  (γ : Fin d → PowerSeries k), finrank k F = d → PowerSeriesCoeffCondition (lmulCharpoly k d x₀) u γ → ∃ η : Fin d → PowerSeries L,
    arithmeticOne_3 (fun l => PowerSeries.map (algebraMap k L) (γ l)) = ∏ i, (X - C (η i)) ∧
      ∀ i, PowerSeries.coeff 0 (η i) = σ i x₀ ∧ PowerSeries.coeff 1 (η i) = σ i (valuationIdentity_5 x₀ u)

def NumberFieldAbsoluteValueCondition : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F]
  (w : AbsoluteValue F ℝ) (d : ℕ) (x₀ : F) (u : Fin d → k) (γ : Fin d → PowerSeries k), finrank k F = d → x₀ ≠ 0 → x₀ ≠ 1 →
  PowerSeriesCoeffCondition (lmulCharpoly k d x₀) u γ → (IsNonarchimedean w ∨ ∃ τ : F →+* ℂ, ∀ z, w z = ‖τ z‖) →
  let 𝒮 := rangeCoeffSymbols (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ)
  (∀ f ∈ 𝒮, w (algebraMap k F (valuationIdentity_9 (lmulCharpoly k d x₀) u f)) ≤ 1) →
    w (valuationIdentity_5 x₀ u) ≤ (4 * d * 4 ^ d * max 1 (w (d.factorial : F))⁻¹) ^ d * min (w x₀) (w (1 - x₀)) ∧
    ∀ q : ℕ, q.Prime → d < q → w q < 1 → w (valuationIdentity_5 x₀ u) ≤ min (w x₀) (w (1 - x₀)) ∧
      ∀ (N : ℝ) (ρ : k), 1 < N → w (algebraMap k F ρ) ≤ 1 → (∀ f ∈ 𝒮, MvPolynomial.aeval (lmulCharpoly k d x₀) f ≠ 0 →
        ∃ e : ℤ, w (algebraMap k F (MvPolynomial.aeval (lmulCharpoly k d x₀) f)) = N ^ (-e) ∧
          w (algebraMap k F (valuationIdentity_9 (lmulCharpoly k d x₀) u f - ρ * e)) < 1) → w x₀ = 1 → w (valuationIdentity_5 x₀ u) < 1

def NumberFieldMatrixCondition_8 : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F] (d s : ℕ) (x₀ : F)
  (v : Matrix (Fin s) (Fin d) k), finrank k F = d → LinearIndependent k v.row → (∀ b, ∃ γ, PowerSeriesCoeffCondition (lmulCharpoly k d x₀) (v b) γ) →
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra k L) (ψ : Fin s → F →ₐ[k] L),
      (Matrix.of fun b a => ψ a (valuationIdentity_5 x₀ (v b))).det ≠ 0 ∧ ∀ C : Matrix (Fin s) (Fin s) k,
        (Matrix.of fun b a => ψ a (valuationIdentity_5 x₀ ((C * v) b))).det =
          algebraMap k L C.det * (Matrix.of fun b a => ψ a (valuationIdentity_5 x₀ (v b))).det

def NumberFieldBelowCondition : Prop := ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] (ι : K →+* L),
  (∃ (below : FinitePlace L → FinitePlace K) (m : FinitePlace L → ℕ), (∀ W, 0 < m W ∧ ∀ z, W (ι z) = below W z ^ m W) ∧
    ∀ w, ∃ s : Finset (FinitePlace L), (∀ W, W ∈ s ↔ below W = w) ∧ finrank ℚ K * ∑ W ∈ s, m W = finrank ℚ L) ∧
  ∀ f : InfinitePlace K → ℝ, (finrank ℚ K : ℝ) * ∑ W : InfinitePlace L, W.mult * f (W.comap ι) =
    finrank ℚ L * ∑ w : InfinitePlace K, w.mult * f w

def NumberFieldFinitePlaceCondition_5 : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F]
  (s : Finset (FinitePlace F)) (e : FinitePlace F → ℤ),
  (∀ P ∈ s, ∃ (w : FinitePlace k) (π : k), AlgebraMapDefsCondition P w ∧ order w π = 1 ∧ order P (algebraMap k F π) = e P) →
    ∑ P ∈ s, ((e P : ℝ) - 1) * Real.log (Ideal.absNorm P.maximalIdeal.asIdeal) ≤ finrank ℚ F * cfInProof F

def NumberFieldInfinitePlaceCondition_8 : Prop := ∀ (F : Type) [Field F] [NumberField F] (y : F), y ≠ 0 → y ≠ 1 →
  ∑ w : InfinitePlace F, w.mult * Real.log (min (w y) (w (1 - y))) +
    ∑ᶠ P : FinitePlace F, Real.log (min (P y) (P (1 - y))) ≤ finrank ℚ F * (2 - ht y)

def NumberFieldFinrankCondition_116 : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F] (d : ℕ) (x₀ : F),
  finrank k F = d → x₀ ≠ 0 → x₀ ≠ 1 → ∃ (s : Finset (FinitePlace F)) (logInProof : FinitePlace F → ℝ), (∀ P ∉ s, logInProof P = 0) ∧
    ∑ P ∈ s, logInProof P ≤ finrank ℚ F * (logarithmicRadical x₀ + cfInProof F + 10 * (d + 1) ^ 3) ∧
    ∀ (P : FinitePlace F) (w : FinitePlace k) (u : Fin d → k) (c : k) (e : ℕ), AlgebraMapDefsCondition P w →
      (∀ t : k, ∃ γ, PowerSeriesCoeffCondition (lmulCharpoly k d x₀) (t • u) γ) → w c ≤ Ideal.absNorm w.maximalIdeal.asIdeal →
      (∀ f ∈ rangeCoeffSymbols (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ), MvPolynomial.aeval (lmulCharpoly k d x₀) f ≠ 0 →
        w (valuationIdentity_9 (lmulCharpoly k d x₀) u f -
          c * order w ((d.factorial : k) ^ e * MvPolynomial.aeval (lmulCharpoly k d x₀) f)) ≤ 1) →
      P (valuationIdentity_5 x₀ u) ≤ Real.exp (logInProof P) * min (P x₀) (P (1 - x₀))

def NumberFieldMatrixCondition_9 : Prop := ∀ (k F ι : Type) [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F] (d s e : ℕ)
  (x₀ : F) (v : Matrix (Fin s) (Fin d) k) (x : ι → k) (V : Matrix (Fin s) ι k), finrank k F = d → x₀ ≠ 0 → x₀ ≠ 1 →
  LinearIndependent k v.row → (∀ c : Fin s → k, ∃ γ, PowerSeriesCoeffCondition (lmulCharpoly k d x₀) (fun l => ∑ b, c b * v b l) γ) →
  (∀ f ∈ rangeCoeffSymbols (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ), MvPolynomial.aeval (lmulCharpoly k d x₀) f ≠ 0 →
    ∃ l, x l = (d.factorial : k) ^ e * MvPolynomial.aeval (lmulCharpoly k d x₀) f ∧
      ∀ b, V b l / x l = valuationIdentity_9 (lmulCharpoly k d x₀) (v b) f) →
  FinitePlaceInfinitePlaceCondition x V (s * integralIdentityCoeffIdentity x₀ - factorialInProof_3 d)

def ArithmeticRelativeFormCondition_13 : Prop := IsDomainAevalCondition → CharZeroIsAlgClosedCondition_24 → CharZeroIsAlgClosedCondition_12 → CharZeroIsAlgClosedCondition_57
def ArithmeticRelativeFormCondition_4 : Prop := MvPolynomialFactorialCondition → CharZeroIsAlgClosedCondition_24 → NumberFieldCharZeroCondition_3
def ArithmeticRelativeFormCondition_10 : Prop := MvPolynomialFactorialCondition → NumberFieldCharZeroCondition_3 → CharZeroIsAlgClosedCondition_19 → CharZeroIsAlgClosedCondition_18 → CharZeroIsAlgClosedCondition_57 → NumberFieldAbsoluteValueCondition
def ArithmeticRelativeFormCondition_9 : Prop := NumberFieldCharZeroCondition_3 → NumberFieldMatrixCondition_8
def ArithmeticRelativeFormCondition_12 : Prop := NumberFieldAbsoluteValueCondition → NumberFieldFinitePlaceCondition_5 → NumberFieldFinrankCondition_116
def ArithmeticRelativeFormCondition_11 : Prop := NumberFieldAbsoluteValueCondition → NumberFieldMatrixCondition_8 → NumberFieldBelowCondition → NumberFieldInfinitePlaceCondition_8 → NumberFieldFinrankCondition_116 → NumberFieldMatrixCondition_9
def ArithmeticRelativeFormCondition_8 : Prop := MvPolynomialFactorialCondition → NumberFieldMatrixCondition_9 → MvPolynomialEffectiveFormCondition

end Arithmetic.RelativeForm
