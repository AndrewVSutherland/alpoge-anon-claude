import Mathlib
import P.EllipticTranscendence.IsogenyEstimates.AffineHeight
import P.EllipticTranscendence.IsogenyEstimates.RatFuncDenom
import P.EllipticTranscendence.IsogenyEstimates.PeriodPairIsElliptic

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimates.TranscendenceMethod.A

open IsogenyEstimates.TranscendenceMethod
open scoped Polynomial

noncomputable section

structure OrderReductionHypotheses {l : ℂ} (Λ : PeriodPairMatrixPrimData l) (ℓ : ℕ) (K1 : Type) [Field K1] [NumberField K1]
    (ι : K1 →+* ℂ) (l1 : K1) (r : Fin 3 → K1) : Prop where
  hl : ι l1 = l
  hg : Λ.traceEqZero 2 = ∏ i : Fin 3, (Polynomial.X - Polynomial.C (ι (r i)))
  hh : Height.logHeight (periodPair l1 r) / (Module.finrank ℚ K1 : ℝ) ≤ canonicalHeights_2 l1 Λ.N
  hd : 1000 * (Module.finrank ℚ K1 : ℝ) * canonicalHeights_2 l1 Λ.N ≤ ℓ
  hLe_16 : 46000 ≤ ℓ

def matrixZMod (ℓ : ℕ) : ℝ := (ℓ : ℝ) ^ 2

def charpolyCarrier (ℓ : ℕ) : ℝ := (ℓ : ℝ) ^ 7

def rangeInclusion (ℓ : ℕ) : ℝ := Real.exp (-matrixZMod ℓ)

def inlEqOne (ℓ : ℕ) : ℝ := Real.exp (-(3 * matrixZMod ℓ * periodPair_4 ℓ))

def M1Impl (ℓ : ℕ) : ℝ := Real.exp (matrixZMod ℓ * periodPair_4 ℓ / 2)

def OddDifferentiableOnCondition : Prop :=
  ∀ (φ : ℂ → ℂ) (Y M ε : ℝ) (n : ℕ), Odd n → 1 / (n : ℝ) ≤ Y → 0 ≤ ε →
    DifferentiableOn ℂ φ {t : ℂ | |t.im| ≤ Y} →
    (∀ t : ℂ, |t.im| ≤ Y → φ (t + 1) = φ t) →
    (∀ t : ℂ, |t.im| ≤ Y → ‖φ t‖ ≤ M) →
    (∀ j : ℕ, j < n → ‖φ ((j : ℂ) / (n : ℂ))‖ ≤ ε) →
      ∀ t : ℂ, |t.im| ≤ 1 / (n : ℝ) →
        ‖φ t‖ ≤ 24 * n * ε +
          12 * (M + n * ε * Real.exp (Real.pi * n * Y)) / Real.sinh (Real.pi * n * Y)

def DifferentiableOnMetricCondition_5 : Prop :=
  ∀ (φ : ℂ → ℂ) (M ε r : ℝ) (n : ℕ), 0 < n → 0 < r → r ≤ 1 / 2 → 0 ≤ ε →
    DifferentiableOn ℂ φ (Metric.closedBall (0 : ℂ) 1) →
    (∀ s : ℂ, ‖s‖ ≤ 1 → ‖φ s‖ ≤ M) →
    (∀ j : ℕ, j < n →
      ‖φ ((r : ℂ) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (j : ℂ) / (n : ℂ)))‖ ≤ ε) →
      ∀ s : ℂ, ‖s‖ ≤ r → ‖φ s‖ ≤ 5 * n * ε + 4 * M * r ^ n

def InjectiveCardCondition_3 : Prop :=
  ∀ L : PeriodPair, MatrixIsSymmHermiteHermiteData L →
    (∀ m n : ℤ, Real.sqrt 3 / 2 * max |(m : ℝ)| |(n : ℝ)| * ‖L.ω₁‖ ≤
      ‖(m : ℂ) * L.ω₁ + (n : ℂ) * L.ω₂‖) ∧
    ∀ w ∈ L.lattice, w ≠ 0 → ‖L.ω₁‖ ≤ ‖w‖

def InjectiveCardCondition_2 : Prop :=
  ∀ L : PeriodPair, MatrixIsSymmHermiteHermiteData L →
    Summable (fun w : L.lattice => ‖(w : ℂ)‖⁻¹ ^ 3) ∧
      ∑' w : L.lattice, ‖(w : ℂ)‖⁻¹ ^ 3 ≤ 21 * ‖L.ω₁‖⁻¹ ^ 3

def PeriodPairLatticeCondition_21 : Prop :=
  ∀ L : PeriodPair, MatrixIsSymmHermiteHermiteData L → ∀ z : ℂ, z ≠ 0 → (∀ w ∈ L.lattice, ‖z‖ ≤ ‖z - w‖) →
    (∀ w ∈ L.lattice, ‖w‖ ≤ 2 * ‖w - z‖) ∧ ‖z / L.ω₁‖ ≤ ‖L.ω₂ / L.ω₁‖ ∧
      ‖PeriodPair.weierstrassP L z - 1 / z ^ 2‖ ≤
        252 * max ‖z / L.ω₁‖ (‖z / L.ω₁‖ ^ 2) * ‖L.ω₁‖⁻¹ ^ 2

def MaxCondition_24 : Prop :=
  ∀ (l : ℂ) (Λ : PeriodPairMatrixPrimData l), ‖Λ.L1.ω₁‖⁻¹ ^ 2 ≤ 21 * max 1 ‖l‖ ∧ ‖Λ.L1.ω₁‖ ≤ Λ.N * ‖Λ.L2.ω₁‖

def NumberFieldOrderReductionCondition_6 : Prop :=
  ∀ (l : ℂ) (Λ : PeriodPairMatrixPrimData l) (ℓ : ℕ) (K1 : Type) [Field K1] [NumberField K1] (ι : K1 →+* ℂ) (l1 : K1)
    (r : Fin 3 → K1), OrderReductionHypotheses Λ ℓ K1 ι l1 r →
      ‖Λ.L1.ω₁‖⁻¹ ≤ Real.exp (ℓ / 100) ∧ ‖Λ.L2.ω₁‖⁻¹ ≤ Real.exp (ℓ / 100)

def NumberFieldOrderReductionCondition_4 : Prop :=
  ∀ (l : ℂ) (Λ : PeriodPairMatrixPrimData l) (ℓ : ℕ) (K1 : Type) [Field K1] [NumberField K1] (ι : K1 →+* ℂ) (l1 : K1)
    (r : Fin 3 → K1), OrderReductionHypotheses Λ ℓ K1 ι l1 r →
      ‖Λ.L1.ω₂ / Λ.L1.ω₁‖ ≤ ℓ ∧ ‖Λ.L2.ω₂ / Λ.L2.ω₁‖ ≤ ℓ

def NumberFieldOrderReductionCondition_3 : Prop :=
  ∀ (l : ℂ) (Λ : PeriodPairMatrixPrimData l) (ℓ : ℕ) (K1 : Type) [Field K1] [NumberField K1] (ι : K1 →+* ℂ) (l1 : K1)
    (r : Fin 3 → K1), OrderReductionHypotheses Λ ℓ K1 ι l1 r →
      ∀ i j : Fin 2, |(Λ.M i j : ℝ)| ≤ 2 * Λ.N * ℓ

section Defs

variable {l : ℂ} (Λ : PeriodPairMatrixPrimData l)

def degreeOfInProof : Fin 4 → ℂ :=
  ![Λ.L1.ω₂ / Λ.L1.ω₁, Λ.L1.ω₁ / Λ.L1.ω₂, Λ.L2.ω₂ / Λ.L2.ω₁, Λ.L2.ω₁ / Λ.L2.ω₂]

def CutOutInWeightContainsSpecial (ℓ : ℕ) (i : Fin 4) : ℕ := ⌊(charpolyCarrier ℓ + 2) / |(degreeOfInProof Λ i).im|⌋₊

def iccSin (ℓ : ℕ) (i : Fin 4) (ζ : ℂ) : ℂ :=
  ∏ k ∈ Finset.Icc (-(CutOutInWeightContainsSpecial Λ ℓ i : ℤ)) (CutOutInWeightContainsSpecial Λ ℓ i),
    Complex.sin ((Real.pi : ℂ) * (ζ - (k : ℂ) * degreeOfInProof Λ i))

open Classical in
def toRingHomInProof (ℓ : ℕ) (i : Fin 4) (ζ : ℂ) : ℂ :=
  if Λ.periodPair_14 i * ζ ∈ (Λ.detEqFromCols i).lattice then deriv (iccSin Λ ℓ i) ζ ^ 2 / Λ.periodPair_14 i ^ 2
  else iccSin Λ ℓ i ζ ^ 2 * Λ.inlEqValueNonpos i (Λ.periodPair_14 i * ζ)

def subringMembership (ℓ : ℕ) : ℝ := ‖Λ.L2.ω₁‖ / (2 * Λ.N * ℓ)

def ev (ℓ : ℕ) : Fin 4 → ℂ := fun k => (subringMembership Λ ℓ : ℂ) * Λ.w2Impl k

def mvPolynomialInProof_7 (ℓ : ℕ) (i : Fin 4) (t s : ℂ) : ℂ := 1 / 2 + t + s * ev Λ ℓ i / Λ.periodPair_14 i

def supportCoeff_13 (ℓ : ℕ) (F : MvPolynomial (Fin 4) ℤ) (t s : ℂ) : ℂ :=
  ∑ m ∈ F.support, ((F.coeff m : ℤ) : ℂ) *
    ∏ i, iccSin Λ ℓ i (mvPolynomialInProof_7 Λ ℓ i t s) ^ (2 * (endInProof_3 ℓ - m i)) * toRingHomInProof Λ ℓ i (mvPolynomialInProof_7 Λ ℓ i t s) ^ (m i)

def gam (F : MvPolynomial (Fin 4) ℤ) (a k : ℕ) : ℂ :=
  MvPolynomial.aeval Λ.valuationBound_7 ((⇑(Λ.natDegreeBound (Λ.w1Impl + (a : ℂ) • Λ.w2Impl)))^[k]
    (mvPolynomialAddSubmonoid (MvPolynomial.map (Int.castRingHom ℂ) F)))

end Defs

def NumberFieldOrderReductionCondition_9 : Prop :=
  ∀ (l : ℂ) (Λ : PeriodPairMatrixPrimData l) (ℓ : ℕ) (K1 : Type) [Field K1] [NumberField K1] (ι : K1 →+* ℂ) (l1 : K1)
    (r : Fin 3 → K1), OrderReductionHypotheses Λ ℓ K1 ι l1 r → ∀ i : Fin 4,
      1 / (2 * (ℓ : ℝ)) ≤ |(degreeOfInProof Λ i).im| ∧ (2 * CutOutInWeightContainsSpecial Λ ℓ i + 1 : ℝ) ≤ 5 * ℓ * charpolyCarrier ℓ

def IccSinCondition : Prop :=
  ∀ (l : ℂ) (Λ : PeriodPairMatrixPrimData l) (ℓ : ℕ) (i : Fin 4) (ζ : ℂ),
    iccSin Λ ℓ i (ζ + 1) ^ 2 = iccSin Λ ℓ i ζ ^ 2 ∧ toRingHomInProof Λ ℓ i (ζ + 1) = toRingHomInProof Λ ℓ i ζ

def NumberFieldOrderReductionCondition_13 : Prop :=
  ∀ (l : ℂ) (Λ : PeriodPairMatrixPrimData l) (ℓ : ℕ) (K1 : Type) [Field K1] [NumberField K1] (ι : K1 →+* ℂ) (l1 : K1)
    (r : Fin 3 → K1), OrderReductionHypotheses Λ ℓ K1 ι l1 r → ∀ i : Fin 4,
      DifferentiableOn ℂ (toRingHomInProof Λ ℓ i) {ζ : ℂ | |ζ.im| ≤ charpolyCarrier ℓ + 1} ∧
      ∀ ζ : ℂ, |ζ.im| ≤ charpolyCarrier ℓ + 1 →
        ‖iccSin Λ ℓ i ζ‖ ^ 2 ≤ Real.exp (71 * ℓ * charpolyCarrier ℓ ^ 2) ∧
          ‖toRingHomInProof Λ ℓ i ζ‖ ≤ Real.exp (71 * ℓ * charpolyCarrier ℓ ^ 2)

def NumberFieldOrderReductionCondition_7 : Prop :=
  ∀ (l : ℂ) (Λ : PeriodPairMatrixPrimData l) (ℓ : ℕ) (K1 : Type) [Field K1] [NumberField K1] (ι : K1 →+* ℂ) (l1 : K1)
    (r : Fin 3 → K1), OrderReductionHypotheses Λ ℓ K1 ι l1 r → ∀ (i : Fin 4) (ζ : ℂ), ‖ζ - 1 / 2‖ ≤ 1 / (4 * (ℓ : ℝ)) →
      (4 * (ℓ : ℝ)) ^ (-(5 * (ℓ : ℝ) * charpolyCarrier ℓ)) ≤ ‖iccSin Λ ℓ i ζ‖

def MvPolynomialDegreeOfCondition_2 : Prop :=
  ∀ (l : ℂ) (Λ : PeriodPairMatrixPrimData l) (ℓ : ℕ) (F : MvPolynomial (Fin 4) ℤ) (t s : ℂ),
    (∀ i, F.degreeOf i < endInProof_3 ℓ) →
    (∀ i, Λ.periodPair_14 i * mvPolynomialInProof_7 Λ ℓ i t s ∉ (Λ.detEqFromCols i).lattice) →
      supportCoeff_13 Λ ℓ F t s = (∏ i, iccSin Λ ℓ i (mvPolynomialInProof_7 Λ ℓ i t s) ^ (2 * endInProof_3 ℓ)) *
        MvPolynomial.aeval (Λ.maxLeRange fun i => Λ.periodPair_14 i * mvPolynomialInProof_7 Λ ℓ i t s)
          (mvPolynomialAddSubmonoid (MvPolynomial.map (Int.castRingHom ℂ) F))

def NumberFieldOrderReductionCondition_5 : Prop :=
  ∀ (l : ℂ) (Λ : PeriodPairMatrixPrimData l) (ℓ : ℕ) (K1 : Type) [Field K1] [NumberField K1] (ι : K1 →+* ℂ) (l1 : K1)
    (r : Fin 3 → K1), OrderReductionHypotheses Λ ℓ K1 ι l1 r → ∀ F : MvPolynomial (Fin 4) ℤ,
      (∀ i, F.degreeOf i < endInProof_3 ℓ) → (∀ m, |F.coeff m| ≤ 2 ^ periodPair_4 ℓ) →
        (∀ s : ℂ, ‖s‖ ≤ 1 →
          DifferentiableOn ℂ (fun t => supportCoeff_13 Λ ℓ F t s) {t : ℂ | |t.im| ≤ charpolyCarrier ℓ}) ∧
        (∀ t : ℂ, |t.im| ≤ charpolyCarrier ℓ →
          DifferentiableOn ℂ (fun s => supportCoeff_13 Λ ℓ F t s) (Metric.closedBall (0 : ℂ) 1)) ∧
        (∀ t s : ℂ, supportCoeff_13 Λ ℓ F (t + 1) s = supportCoeff_13 Λ ℓ F t s) ∧
        ∀ t s : ℂ, |t.im| ≤ charpolyCarrier ℓ → ‖s‖ ≤ 1 → ‖supportCoeff_13 Λ ℓ F t s‖ ≤ M1Impl ℓ

def OddMatrixZModCondition : Prop :=
  ∀ ℓ : ℕ, 46000 ≤ ℓ → ∃ n1 : ℕ, Odd n1 ∧ 2 * matrixZMod ℓ * periodPair_4 ℓ / charpolyCarrier ℓ ≤ n1 ∧
    (n1 : ℝ) ≤ 3 * matrixZMod ℓ * periodPair_4 ℓ / charpolyCarrier ℓ

def MatrixZModCondition_7 : Prop :=
  ∀ ℓ n1 : ℕ, 46000 ≤ ℓ → (n1 : ℝ) ≤ 3 * matrixZMod ℓ * periodPair_4 ℓ / charpolyCarrier ℓ →
    (4 * M1Impl ℓ / inlEqOne ℓ) ^ (4 * periodPair_4 ℓ * n1) < (2 : ℝ) ^ (periodPair_4 ℓ * endInProof_3 ℓ ^ 4)

def BallSigCondition : Prop :=
  ∀ (l : ℂ) (Λ : PeriodPairMatrixPrimData l) (ℓ : ℕ) (K1 : Type) [Field K1] [NumberField K1] (ι : K1 →+* ℂ) (l1 : K1)
    (r : Fin 3 → K1), OrderReductionHypotheses Λ ℓ K1 ι l1 r → ∀ n1 : ℕ, Odd n1 →
      2 * matrixZMod ℓ * periodPair_4 ℓ / charpolyCarrier ℓ ≤ n1 → (n1 : ℝ) ≤ 3 * matrixZMod ℓ * periodPair_4 ℓ / charpolyCarrier ℓ →
        ∃ F : MvPolynomial (Fin 4) ℤ, F ≠ 0 ∧ (∀ i, F.degreeOf i < endInProof_3 ℓ) ∧
          (∀ m, |F.coeff m| ≤ 2 ^ periodPair_4 ℓ) ∧
          ∀ j : ℕ, j < n1 → ∀ k : ℕ, k < 2 * periodPair_4 ℓ →
            ‖supportCoeff_13 Λ ℓ F ((j : ℂ) / (n1 : ℂ))
              ((rangeInclusion ℓ : ℂ) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) /
                ((2 * periodPair_4 ℓ : ℕ) : ℂ)))‖ ≤ inlEqOne ℓ

def NumberFieldOrderReductionCondition_12 : Prop :=
  ∀ (l : ℂ) (Λ : PeriodPairMatrixPrimData l) (ℓ : ℕ) (K1 : Type) [Field K1] [NumberField K1] (ι : K1 →+* ℂ) (l1 : K1)
    (r : Fin 3 → K1), OrderReductionHypotheses Λ ℓ K1 ι l1 r → ∀ n1 : ℕ, Odd n1 →
      2 * matrixZMod ℓ * periodPair_4 ℓ / charpolyCarrier ℓ ≤ n1 → (n1 : ℝ) ≤ 3 * matrixZMod ℓ * periodPair_4 ℓ / charpolyCarrier ℓ →
        ∀ F : MvPolynomial (Fin 4) ℤ, (∀ i, F.degreeOf i < endInProof_3 ℓ) →
          (∀ m, |F.coeff m| ≤ 2 ^ periodPair_4 ℓ) →
          (∀ j : ℕ, j < n1 → ∀ k : ℕ, k < 2 * periodPair_4 ℓ →
            ‖supportCoeff_13 Λ ℓ F ((j : ℂ) / (n1 : ℂ))
              ((rangeInclusion ℓ : ℂ) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) /
                ((2 * periodPair_4 ℓ : ℕ) : ℂ)))‖ ≤ inlEqOne ℓ) →
            ∀ t s : ℂ, ‖t‖ ≤ rangeInclusion ℓ → ‖s‖ ≤ rangeInclusion ℓ →
              ‖supportCoeff_13 Λ ℓ F t s‖ ≤ Real.exp (-(14 / 10 * matrixZMod ℓ * periodPair_4 ℓ))

def NumberFieldOrderReductionCondition_11 : Prop :=
  ∀ (l : ℂ) (Λ : PeriodPairMatrixPrimData l) (ℓ : ℕ) (K1 : Type) [Field K1] [NumberField K1] (ι : K1 →+* ℂ) (l1 : K1)
    (r : Fin 3 → K1), OrderReductionHypotheses Λ ℓ K1 ι l1 r → ∀ F : MvPolynomial (Fin 4) ℤ,
      (∀ i, F.degreeOf i < endInProof_3 ℓ) →
      (∀ t s : ℂ, ‖t‖ ≤ rangeInclusion ℓ → ‖s‖ ≤ rangeInclusion ℓ →
        ‖supportCoeff_13 Λ ℓ F t s‖ ≤ Real.exp (-(14 / 10 * matrixZMod ℓ * periodPair_4 ℓ))) →
        ∀ a : ℕ, a ≤ periodPair_4 ℓ → ∀ k : ℕ, k < periodPair_4 ℓ → ‖gam Λ F a k‖ ≤ Real.exp (-(matrixZMod ℓ * periodPair_4 ℓ / 4))

def NumberFieldOrderReductionCondition_10 : Prop :=
  ∀ (l : ℂ) (Λ : PeriodPairMatrixPrimData l) (ℓ : ℕ) (K1 : Type) [Field K1] [NumberField K1] (ι : K1 →+* ℂ) (l1 : K1)
    (r : Fin 3 → K1), OrderReductionHypotheses Λ ℓ K1 ι l1 r → ∀ F : MvPolynomial (Fin 4) ℤ,
      (∀ i, F.degreeOf i < endInProof_3 ℓ) → (∀ m, |F.coeff m| ≤ 2 ^ periodPair_4 ℓ) →
        ∀ a : ℕ, a ≤ periodPair_4 ℓ → ∀ k : ℕ, k < periodPair_4 ℓ →
          ‖gam Λ F a k‖ ≤ Real.exp (-(matrixZMod ℓ * periodPair_4 ℓ / 4)) → gam Λ F a k = 0

def AddSubmonoidMvPolynomialCondition : Prop :=
  ∀ (l : ℂ) (Λ : PeriodPairMatrixPrimData l) (T : ℕ) (P : addSubmonoidInProof),
    (∀ a : ℕ, a ≤ T → ∀ k : ℕ, k < T →
      MvPolynomial.aeval Λ.valuationBound_7 ((⇑(Λ.natDegreeBound (Λ.w1Impl + (a : ℂ) • Λ.w2Impl)))^[k] P) = 0) →
      ∀ κ : Fin 2 → ℕ, κ 0 + κ 1 < T → MvPolynomial.aeval Λ.valuationBound_7 (Λ.addSubmonoidInProof_2 κ P) = 0

theorem orderReductionHypothesesHcoef (degreeOfInProof_2 : OddMatrixZModCondition) (h4 : BallSigCondition) (lamInProof_94 : NumberFieldOrderReductionCondition_12) (lamInProof_96 : NumberFieldOrderReductionCondition_11) (lamInProof_100 : NumberFieldOrderReductionCondition_10) (lamInProof_92 : AddSubmonoidMvPolynomialCondition) : NumberFieldPolynomialCondition_2 := by
  intro l Λ ℓ K1 _ _ ι l1 r hl hg hh hd hLe_16
  have H : OrderReductionHypotheses Λ ℓ K1 ι l1 r := ⟨hl, hg, hh, hd, hLe_16⟩
  obtain ⟨n1, hodd, hlo, hhi⟩ := degreeOfInProof_2 ℓ hLe_16
  obtain ⟨F, hF0, hdegImpl, hcoefImpl, hspecInProof⟩ := h4 l Λ ℓ K1 ι l1 r H n1 hodd hlo hhi
  refine ⟨F, hF0, hdegImpl, ?_⟩
  have finsuppSingle_53 := lamInProof_94 l Λ ℓ K1 ι l1 r H n1 hodd hlo hhi F hdegImpl hcoefImpl hspecInProof
  have hγ := lamInProof_96 l Λ ℓ K1 ι l1 r H F hdegImpl finsuppSingle_53
  exact lamInProof_92 l Λ (periodPair_4 ℓ) _ fun a ha k hk => lamInProof_100 l Λ ℓ K1 ι l1 r H F hdegImpl hcoefImpl a ha k hk (hγ a ha k hk)

end

end IsogenyEstimates.TranscendenceMethod.A
