module
public import P.FaltingsHeightBounds.CyclotomicThetaRelations.ArithmeticAbelianHeightsCondition9
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open MvPolynomial MeasureTheory

variable {ι : Type} {d : ℕ}

def mvPolynomialInProof_135 [Fintype ι] (a : Fin d → ι → ℂ) : Fin d → MvPolynomial ι ℂ :=
  fun j => ∑ i, C (a j i) * X i

def zeroLocusEval (P : Ideal (MvPolynomial ι ℂ)) (coord : Fin d → MvPolynomial ι ℂ)
    (s : Fin d → ℂ) : Set (ι → ℂ) :=
  {x | x ∈ zeroLocus ℂ P ∧ ∀ j, eval x (coord j) = s j}

def NhdsInjOnCondition (P : Ideal (MvPolynomial ι ℂ)) (coord : Fin d → MvPolynomial ι ℂ)
    (x : ι → ℂ) : Prop :=
  ∃ O ∈ nhds x, Set.InjOn (fun y j => eval y (coord j)) (zeroLocus ℂ P ∩ O)

def MvPolynomialAevalCondition_30 (P : Ideal (MvPolynomial ι ℂ)) (coord : Fin d → MvPolynomial ι ℂ) : Prop :=
  (∀ R : MvPolynomial (Fin d) ℂ, R ≠ 0 → aeval coord R ∉ P) ∧
    ∀ i, ∃ E : Polynomial (MvPolynomial (Fin d) ℂ), E.Monic ∧
      ∀ x ∈ zeroLocus ℂ P, mvPolynomialInProof_21 E (fun j => eval x (coord j)) (x i) = 0

def IdealMvPolynomialCondition_80 : Prop :=
  ∀ (ι : Type) [Fintype ι] (P : Ideal (MvPolynomial ι ℂ)), P.IsPrime →
    ∀ (h : MvPolynomial ι ℂ) (d : ℕ) (coord : Fin d → MvPolynomial ι ℂ) (sep : MvPolynomial ι ℂ)
      (p : ι → ℂ), MvPolynomialAevalCondition_30 P coord → p ∈ zeroLocus ℂ P →
      (∀ x ∈ zeroLocusEval P coord (fun j => eval p (coord j)), eval x h ≠ 0) →
      Set.InjOn (fun x => eval x sep) (zeroLocusEval P coord (fun j => eval p (coord j))) →
      (∀ᶠ s in nhds (fun j => eval p (coord j)), (zeroLocusEval P coord s).ncard ≤
        (zeroLocusEval P coord (fun j => eval p (coord j))).ncard) →
      ∃ 𝒢 : CoordMvPolynomialSepEqnData ι d, 𝒢.coord = coord ∧ 𝒢.sep = sep ∧ 𝒢.EqnMonicCondition P h ∧
        eval (𝒢.imLmEqReLm p) 𝒢.metricStrictBound ≠ 0

def IdealMvPolynomialCondition_67 : Prop :=
  ∀ (ι : Type) [Fintype ι] (P : Ideal (MvPolynomial ι ℂ)) (d : ℕ)
    (coord : Fin d → MvPolynomial ι ℂ) (p : ι → ℂ), MvPolynomialAevalCondition_30 P coord →
    p ∈ zeroLocus ℂ P →
    (∀ x ∈ zeroLocusEval P coord (fun j => eval p (coord j)), NhdsInjOnCondition P coord x) →
      ∀ᶠ s in nhds (fun j => eval p (coord j)), (zeroLocusEval P coord s).ncard ≤
        (zeroLocusEval P coord (fun j => eval p (coord j))).ncard

def IdealMvPolynomialCondition_65 : Prop :=
  ∀ (ι : Type) [Fintype ι] (P : Ideal (MvPolynomial ι ℂ)) (h : MvPolynomial ι ℂ) (d : ℕ)
    (𝒢 : CoordMvPolynomialSepEqnData ι d), P.IsPrime → 𝒢.EqnMonicCondition P h →
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
      (Φ : E → ι → ℂ) (V : Set E) (w₀ : E), IsOpen V → w₀ ∈ V → ContDiffOn ℂ 1 Φ V →
      Function.Injective (fderiv ℂ Φ w₀) → (∀ w ∈ V, Φ w ∈ zeroLocus ℂ P) →
      (∀ U ∈ nhds w₀, ∃ O ∈ nhds (Φ w₀), zeroLocus ℂ P ∩ O ⊆ Φ '' U) →
        Module.finrank ℂ E ≤ d

def IdealMvPolynomialCondition_56 : Prop :=
  ∀ (ι : Type) [Fintype ι] (P : Ideal (MvPolynomial ι ℂ)) (h : MvPolynomial ι ℂ) (d : ℕ)
    (𝒢 : CoordMvPolynomialSepEqnData ι d), P.IsPrime → 𝒢.EqnMonicCondition P h →
      ∀ᵐ a : Fin d → ι → ℂ, MvPolynomialAevalCondition_30 P (mvPolynomialInProof_135 a)

def IdealMvPolynomialCondition_63 : Prop :=
  ∀ (ι : Type) [Fintype ι] (P : Ideal (MvPolynomial ι ℂ)) (h : MvPolynomial ι ℂ) (d : ℕ)
    (𝒢 : CoordMvPolynomialSepEqnData ι d), P.IsPrime → 𝒢.EqnMonicCondition P h →
    ∀ (g : MvPolynomial ι ℂ) (p : ι → ℂ), g ∉ P → ∀ᵐ a : Fin d → ι → ℂ,
      ∀ x ∈ zeroLocusEval P (mvPolynomialInProof_135 a) (fun j => eval p (mvPolynomialInProof_135 a j)), eval x g = 0 →
        x = p

def IdealMvPolynomialCondition_76 : Prop :=
  ∀ (ι : Type) [Fintype ι] (P : Ideal (MvPolynomial ι ℂ)) (h : MvPolynomial ι ℂ) (d : ℕ)
    (𝒢 : CoordMvPolynomialSepEqnData ι d), P.IsPrime → 𝒢.EqnMonicCondition P h → ∀ p : ι → ℂ,
      ∀ᵐ a : Fin d → ι → ℂ, ∀ q ∈ zeroLocusEval P (mvPolynomialInProof_135 a) (fun j => eval p (mvPolynomialInProof_135 a j)),
        q ≠ p → eval (𝒢.imLmEqReLm q) 𝒢.metricStrictBound ≠ 0 → NhdsInjOnCondition P (mvPolynomialInProof_135 a) q

def IdealMvPolynomialCondition_74 : Prop :=
  ∀ (ι : Type) [Fintype ι] (P : Ideal (MvPolynomial ι ℂ)) (d : ℕ)
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (Φ : E → ι → ℂ) (V : Set E) (w₀ : E), IsOpen V → w₀ ∈ V → ContDiffOn ℂ 1 Φ V →
      Function.Injective (fderiv ℂ Φ w₀) → (∀ w ∈ V, Φ w ∈ zeroLocus ℂ P) →
      (∀ U ∈ nhds w₀, ∃ O ∈ nhds (Φ w₀), zeroLocus ℂ P ∩ O ⊆ Φ '' U) →
      Module.finrank ℂ E ≤ d →
        ∀ᵐ a : Fin d → ι → ℂ, NhdsInjOnCondition P (mvPolynomialInProof_135 a) (Φ w₀)

def ArithmeticAbelianHeightsCondition_216 : Prop :=
  IdealMvPolynomialCondition_20 → IdealMvPolynomialCondition_80 → IdealMvPolynomialCondition_67 →
    IdealMvPolynomialCondition_65 → IdealMvPolynomialCondition_56 → IdealMvPolynomialCondition_63 → IdealMvPolynomialCondition_76 →
    IdealMvPolynomialCondition_74 → IdealMvPolynomialCondition_50

end Arithmetic.AbelianHeights
