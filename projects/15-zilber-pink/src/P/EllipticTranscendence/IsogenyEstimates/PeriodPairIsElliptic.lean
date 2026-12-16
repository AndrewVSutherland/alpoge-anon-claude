import Mathlib
import P.EllipticTranscendence.IsogenyEstimates.AffineHeight
import P.EllipticTranscendence.IsogenyEstimates.RatFuncDenom

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimates.TranscendenceMethod

open scoped Polynomial

noncomputable section

def SubmonoidEndWeierstrassCurve {K : Type} [Field K] [CharZero K] (W : WeierstrassCurve K) (l : AlgebraicClosure K) :
    Prop :=
  ∃ submonoidEnd_2 : WeierstrassCurve.VariableChange (AlgebraicClosure K),
    submonoidEnd_2 • W.baseChange (AlgebraicClosure K) = weierstrassCurveSubmodule l

def logInProof_39 (d : ℕ) (hl : ℝ) (N : ℕ) : ℕ :=
  ⌈36000 * (d : ℝ) * (3 * hl + 26 * Real.log (6 * (N : ℝ)))⌉₊

def NumberFieldWeierstrassCurveCondition_107 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ)
    (l : AlgebraicClosure K), SubmonoidEndWeierstrassCurve W l → ¬ AlgebraicClosureToAffineCondition W → AddOrderOfAlgebraicClosureCondition W N →
      N ≤ logInProof_39 (Module.finrank ℚ K) (affineHeightImpl l) N ^ 90

def MatrixIsSymmHermiteHermiteData (L : PeriodPair) : Prop :=
  0 < (L.ω₂ / L.ω₁).im ∧ |(L.ω₂ / L.ω₁).re| ≤ 1 / 2 ∧ 1 ≤ ‖L.ω₂ / L.ω₁‖

def lIdentity (L : PeriodPair) (c : ℂ) : ℂ[X] :=
  (Polynomial.X + Polynomial.C (c / 3)) ^ 3 -
    Polynomial.C (L.g₂ / 4) * (Polynomial.X + Polynomial.C (c / 3)) - Polynomial.C (L.g₃ / 4)

structure PeriodPairMatrixPrimData (l : ℂ) where
  L1 : PeriodPair
  L2 : PeriodPair
  M : Matrix (Fin 2) (Fin 2) ℤ
  yEqZero_4 : MatrixIsSymmHermiteHermiteData L1
  yEqZero_3 : MatrixIsSymmHermiteHermiteData L2
  hM0Impl : L1.ω₁ = (M 0 0 : ℂ) * L2.ω₁ + (M 0 1 : ℂ) * L2.ω₂
  hM1 : L1.ω₂ = (M 1 0 : ℂ) * L2.ω₁ + (M 1 1 : ℂ) * L2.ω₂
  prim : ∀ k : ℕ, (∀ i j, (k : ℤ) ∣ M i j) → k = 1
  sInfExp : lIdentity L1 (arrIdentity l) = f l

namespace PeriodPairMatrixPrimData

variable {l : ℂ} (Λ : PeriodPairMatrixPrimData l)

def N : ℕ := Λ.M.det.natAbs

def detEqFromCols (i : Fin 4) : PeriodPair := if (i : ℕ) < 2 then Λ.L1 else Λ.L2

def traceEqZero (i : Fin 4) : ℂ[X] := lIdentity (Λ.detEqFromCols i) (arrIdentity l)

def inlEqValueNonpos (i : Fin 4) (z : ℂ) : ℂ := PeriodPair.weierstrassP (Λ.detEqFromCols i) z - arrIdentity l / 3

def derivWeierstrassPInProof (i : Fin 4) (z : ℂ) : ℂ := PeriodPair.derivWeierstrassP (Λ.detEqFromCols i) z / 2

def maxLeRange (z : Fin 4 → ℂ) : Fin 8 → ℂ :=
  Fin.addCases (m := 4) (n := 4) (fun i => Λ.inlEqValueNonpos i (z i)) (fun i => Λ.derivWeierstrassPInProof i (z i))

def periodPair_14 : Fin 4 → ℂ := ![Λ.L1.ω₁, Λ.L1.ω₂, Λ.L2.ω₁, Λ.L2.ω₂]

def valuationBound_7 : Fin 8 → ℂ := Λ.maxLeRange fun i => Λ.periodPair_14 i / 2

def submoduleRatFunc : AddSubgroup (Fin 4 → ℂ) :=
  AddSubgroup.pi Set.univ fun i => (Λ.detEqFromCols i).lattice.toAddSubgroup

def continuousMultilinearMap : Matrix (Fin 4) (Fin 2) ℂ :=
  Matrix.of ![![(Λ.M 0 0 : ℂ), (Λ.M 0 1 : ℂ)], ![(Λ.M 1 0 : ℂ), (Λ.M 1 1 : ℂ)], ![1, 0], ![0, 1]]

def subgroupAdicCompletion : Submodule ℂ (Fin 4 → ℂ) := LinearMap.range (Matrix.toLin' Λ.continuousMultilinearMap)

def w1Impl : Fin 4 → ℂ := fun k => Λ.continuousMultilinearMap k 0

def w2Impl : Fin 4 → ℂ := fun k => Λ.continuousMultilinearMap k 1

end PeriodPairMatrixPrimData

abbrev addSubmonoidInProof : Type := MvPolynomial (Fin 8) ℂ

def nodeInProof (i : Fin 4) : addSubmonoidInProof := MvPolynomial.X (Fin.castAdd 4 i)

def eisensteinSeriesUpperHalfPlane (i : Fin 4) : addSubmonoidInProof := MvPolynomial.X (Fin.natAdd 4 i)

def mvPolynomialAddSubmonoid : MvPolynomial (Fin 4) ℂ →ₐ[ℂ] addSubmonoidInProof := MvPolynomial.rename (Fin.castAdd 4)

namespace PeriodPairMatrixPrimData

variable {l : ℂ} (Λ : PeriodPairMatrixPrimData l)

def derivationAddSubmonoid (i : Fin 4) : Derivation ℂ addSubmonoidInProof addSubmonoidInProof :=
  (2 * eisensteinSeriesUpperHalfPlane i) • MvPolynomial.pderiv (Fin.castAdd 4 i) +
    (Polynomial.aeval (nodeInProof i) (Polynomial.derivative (Λ.traceEqZero i))) • MvPolynomial.pderiv (Fin.natAdd 4 i)

def natDegreeBound (v : Fin 4 → ℂ) : Derivation ℂ addSubmonoidInProof addSubmonoidInProof := ∑ i, v i • Λ.derivationAddSubmonoid i

def addSubmonoidInProof_2 (κ : Fin 2 → ℕ) : addSubmonoidInProof → addSubmonoidInProof :=
  (⇑(Λ.natDegreeBound Λ.w1Impl))^[κ 0] ∘ (⇑(Λ.natDegreeBound Λ.w2Impl))^[κ 1]

end PeriodPairMatrixPrimData

def endInProof_3 (ℓ : ℕ) : ℕ := ℓ ^ 14

def periodPair_4 (ℓ : ℕ) : ℕ := 2 * 10 ^ 5 * endInProof_3 ℓ ^ 2

def periodPair {K1 : Type} [Field K1] (l1 : K1) (r : Fin 3 → K1) : Fin 9 → K1 :=
  ![1, l1, -(1 + l1), -(r 0 + r 1 + r 2), r 0 * r 1 + r 0 * r 2 + r 1 * r 2, -(r 0 * r 1 * r 2),
    r 0, r 1, r 2]

def canonicalHeights_2 {K1 : Type} [Field K1] [CharZero K1] (l1 : K1) (N : ℕ) : ℝ :=
  3 * affineHeightImpl l1 + 26 * Real.log (6 * (N : ℝ))

def NumberFieldPolynomialCondition_2 : Prop :=
  ∀ (l : ℂ) (Λ : PeriodPairMatrixPrimData l) (ℓ : ℕ) (K1 : Type) [Field K1] [NumberField K1] (ι : K1 →+* ℂ) (l1 : K1)
    (r : Fin 3 → K1), ι l1 = l →
    Λ.traceEqZero 2 = ∏ i : Fin 3, (Polynomial.X - Polynomial.C (ι (r i))) →
    Height.logHeight (periodPair l1 r) / (Module.finrank ℚ K1 : ℝ) ≤ canonicalHeights_2 l1 Λ.N →
    1000 * (Module.finrank ℚ K1 : ℝ) * canonicalHeights_2 l1 Λ.N ≤ ℓ → 46000 ≤ ℓ →
      ∃ F : MvPolynomial (Fin 4) ℤ, F ≠ 0 ∧ (∀ i, F.degreeOf i < endInProof_3 ℓ) ∧
        ∀ κ : Fin 2 → ℕ, κ 0 + κ 1 < periodPair_4 ℓ →
          MvPolynomial.aeval Λ.valuationBound_7 (Λ.addSubmonoidInProof_2 κ (mvPolynomialAddSubmonoid (MvPolynomial.map (Int.castRingHom ℂ) F))) = 0

def ValuationConditionDifferentiableOn : Prop :=
  ∀ (l : ℂ) (Λ : PeriodPairMatrixPrimData l) (D T : ℕ), 9 * ((144 * D) ^ 2 + 1) < T →
    ∀ F : MvPolynomial (Fin 4) ℂ, F ≠ 0 → (∀ i, F.degreeOf i < D) →
      (∀ κ : Fin 2 → ℕ, κ 0 + κ 1 < T → MvPolynomial.aeval Λ.valuationBound_7 (Λ.addSubmonoidInProof_2 κ (mvPolynomialAddSubmonoid F)) = 0) →
      (∀ β : ℂ, (∀ z ∈ Λ.L1.lattice, β * z ∈ Λ.L1.lattice) → ∃ n : ℤ, β = n) →
        Λ.N ≤ (144 * D) ^ 6

def NumberFieldWeierstrassCurveCondition_17 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic]
    (l : AlgebraicClosure K), SubmonoidEndWeierstrassCurve W l → affineHeightImpl l ≤ affineHeightImpl W.j + 10

def LogCondition_24 : Prop :=
  ∀ N : ℕ, 1 ≤ N → Real.log (6 * (N : ℝ)) ≤ 180 * (6 * (N : ℝ)) ^ ((1 : ℝ) / 180)

def MatrixTranslateIsSymmPhaseCases : Prop := NumberFieldWeierstrassCurveCondition_107 → NumberFieldWeierstrassCurveCondition_17 → LogCondition_24 → NumberFieldWeierstrassCurveCondition_53 (10 ^ 1800) 180

theorem powStrictBound_7 (ℓ : ℕ) (hℓ : 1 ≤ ℓ) : 9 * ((144 * endInProof_3 ℓ) ^ 2 + 1) < periodPair_4 ℓ := by
  have hD : 1 ≤ endInProof_3 ℓ ^ 2 := Nat.one_le_pow _ _ (Nat.one_le_pow _ _ hℓ)
  unfold periodPair_4
  rw [mul_pow]
  omega

theorem sizeLePow (ℓ : ℕ) (hℓ : 144 ≤ ℓ) : (144 * endInProof_3 ℓ) ^ 6 ≤ ℓ ^ 90 := by
  unfold endInProof_3
  calc (144 * ℓ ^ 14) ^ 6 = 144 ^ 6 * ℓ ^ 84 := by ring
    _ ≤ ℓ ^ 6 * ℓ ^ 84 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hℓ 6)
    _ = ℓ ^ 90 := by ring

theorem finCasesMatrixMem {l : ℂ} (Λ : PeriodPairMatrixPrimData l) : Λ.periodPair_14 ∈ Λ.subgroupAdicCompletion := by
  refine ⟨![Λ.L2.ω₁, Λ.L2.ω₂], ?_⟩
  ext k
  fin_cases k <;>
    simp [PeriodPairMatrixPrimData.periodPair_14, PeriodPairMatrixPrimData.continuousMultilinearMap, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Λ.hM0Impl, Λ.hM1]

theorem finCasesPeriodPairMem {l : ℂ} (Λ : PeriodPairMatrixPrimData l) : Λ.periodPair_14 ∈ Λ.submoduleRatFunc := by
  intro k _
  fin_cases k <;> simp [PeriodPairMatrixPrimData.periodPair_14, PeriodPairMatrixPrimData.detEqFromCols, PeriodPair.ω₁_mem_lattice, PeriodPair.ω₂_mem_lattice]

end

end IsogenyEstimates.TranscendenceMethod
