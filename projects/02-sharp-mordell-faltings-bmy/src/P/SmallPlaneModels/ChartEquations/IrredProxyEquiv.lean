module
public import P.SmallPlaneModels.ChartEquations.ArithmeticPolynomial
public import P.SmallPlaneModels.ChartEquations.Arithmetic

@[expose] public section

noncomputable section

open Polynomial
open scoped Polynomial.Bivariate

namespace Arithmetic.CurveReduction

structure DepTauCardDepData : Type 1 where
  g : ℕ
  two_le : 2 ≤ g
  Γ : Type
  [irredInProof_8 : Fintype Γ]
  base : Fin 2 → Γ
  mvPowerSeries_2 : Type
  [valuePosInf : Fintype mvPowerSeries_2]
  wt : mvPowerSeries_2 → ℕ
  valuePos_27 : ∀ s, 0 < wt s
  s : Γ → Fin 3 → mvPowerSeries_2
  hEqInProof_3 : ∀ c j, wt (s c j) = 4
  inf : Fin 2 → mvPowerSeries_2
  hInfIdentity : ∀ j, wt (inf j) = 40

attribute [instance] DepTauCardDepData.irredInProof_8 DepTauCardDepData.valuePosInf

namespace DepTauCardDepData

variable (σ : DepTauCardDepData)

def irredInProof : ℕ := 8 * σ.g - 8

abbrev chartSize : σ.Γ := σ.base 0

section DepStdCondition_2

variable {R : Type} [CommRing R] (G : σ.Γ → R[X][Y]) (N : σ.mvPowerSeries_2 → R[X][Y])

def irredInProof_2 (c : σ.Γ) (d : ℕ) (q : R[X][Y]) : R[X][Y] :=
  rangeNatDegree_3 d q (N (σ.s c 0)) (N (σ.s c 1)) (N (σ.s c 2))

def derivativeInProof_3 (c : σ.Γ) : R[X][Y] :=
  σ.irredInProof_2 N c (σ.irredInProof - 1) (derivative (G c))

def arithmeticGtChartSize (c : σ.Γ) : R[X][Y] :=
  arithmeticGt (G σ.chartSize) (N (σ.s c 0)) (N (σ.s c 1))

def ModelDerivationCondition (c : σ.Γ) (k : ℕ) (u u' : R[X][Y]) : Prop :=
  G σ.chartSize ∣ u * (N (σ.s c 0) ^ (σ.irredInProof + 2) * σ.derivativeInProof_3 G N c ^ σ.irredInProof) ^ k -
    σ.irredInProof_2 N c (k * σ.irredInProof ^ 2) u' *
      (σ.arithmeticGtChartSize G N c * derivative (G σ.chartSize) ^ (σ.irredInProof - 1)) ^ k

def ChartSizeBaseCondition : Prop :=
  G σ.chartSize ∣ N (σ.s (σ.base 1) 0) ^ 19 - (N (σ.inf 0) * N (σ.s σ.chartSize 0) ^ 9 +
    N (σ.inf 1) * (N (σ.s σ.chartSize 0) ^ 8 * derivative (G σ.chartSize) ^ (4 * σ.irredInProof)))

end DepStdCondition_2

inductive EqnNumUnitIrredCases : Type
  | eqn (c : σ.Γ) (q : ArithmeticCarrier_4 σ.irredInProof)
  | num (c : σ.Γ) (s : σ.mvPowerSeries_2) (q : ArithmeticCarrier_4 (σ.wt s * σ.irredInProof ^ 2))
  | unit (c : σ.Γ) (q : ArithmeticCarrier_4 (σ.irredInProof + 8))
  | cover (b : Fin 2) (j : Fin 3) (b' : Fin 2) (q : ArithmeticCarrier_4 (3 * σ.irredInProof + 1))
  | irred (c : σ.Γ) (a : Fin (σ.irredInProof + 1) × Fin (σ.irredInProof - 1)) (q : ArithmeticCarrier_4 (4 * σ.irredInProof))
  | nonzero (c : σ.Γ) (q : ArithmeticCarrier_4 (4 * σ.irredInProof ^ 3))

instance : Finite σ.EqnNumUnitIrredCases := by
  have : ∀ d, Finite (ArithmeticCarrier_4 d) := fun _ => inferInstance
  have : Finite σ.Γ := inferInstance
  have : Finite σ.mvPowerSeries_2 := inferInstance
  have : ∀ n, Finite (Fin n) := inferInstance
  refine @Finite.of_equiv _ _ ?_ (proxy_equiv% σ.EqnNumUnitIrredCases)
  infer_instance

variable {σ} {R : Type} [CommRing R] (x : σ.EqnNumUnitIrredCases → R)

def kerEqIdeal (c : σ.Γ) : R[X][Y] := arithmeticGt_6 fun q => x (.eqn c q)

def polynomialMvPolynomial_4 (c : σ.Γ) (s : σ.mvPowerSeries_2) : R[X][Y] := arithmeticGt_3 fun q => x (.num c s q)

abbrev chartSize_2 (s : σ.mvPowerSeries_2) : R[X][Y] := polynomialMvPolynomial_4 x σ.chartSize s

abbrev polynomialMvPolynomial_12 : R[X][Y] := kerEqIdeal x σ.chartSize

def arithmeticGtUnit (c : σ.Γ) : R[X][Y] := arithmeticGt_3 fun q => x (.unit c q)

def arithmeticGtCover (b : Fin 2) (j : Fin 3) (b' : Fin 2) : R[X][Y] := arithmeticGt_3 fun q => x (.cover b j b' q)

structure Core : Prop where
  irred : ∀ c, CoeffCondition_9 (fun a q => x (.irred c a q)) fun a =>
    arithmeticGt (kerEqIdeal x c) (derivative (kerEqIdeal x c)) (arithmeticPolynomial R σ.irredInProof a) %ₘ kerEqIdeal x c
  unit : ∀ c, kerEqIdeal x c ∣
    polynomialMvPolynomial_4 x c (σ.s c 0) * arithmeticGtUnit x c - derivative (kerEqIdeal x c) ^ (4 * σ.irredInProof + 1)
  nonzero : ∀ c, CoeffCondition_9 (fun (_ : Unit) q => x (.nonzero c q)) fun _ =>
    (chartSize_2 x (σ.s c 0) * σ.derivativeInProof_3 (kerEqIdeal x) (chartSize_2 x) c) %ₘ polynomialMvPolynomial_12 x
  hChartSizeDivisibility : polynomialMvPolynomial_12 x ∣ chartSize_2 x (σ.s σ.chartSize 1) - C X * chartSize_2 x (σ.s σ.chartSize 0)
  famMatrix_2 : polynomialMvPolynomial_12 x ∣ chartSize_2 x (σ.s σ.chartSize 2) - Y * chartSize_2 x (σ.s σ.chartSize 0)
  eqn : ∀ c, polynomialMvPolynomial_12 x ∣ σ.irredInProof_2 (chartSize_2 x) c σ.irredInProof (kerEqIdeal x c)
  transition : ∀ c s, σ.ModelDerivationCondition (kerEqIdeal x) (chartSize_2 x) c (σ.wt s) (chartSize_2 x s) (polynomialMvPolynomial_4 x c s)
  cover : ∀ b j, polynomialMvPolynomial_12 x ∣ chartSize_2 x (σ.s (σ.base b) j) ^ (4 * σ.irredInProof + 1) -
    ∑ b', σ.irredInProof_2 (chartSize_2 x) (σ.base b') (3 * σ.irredInProof + 1) (arithmeticGtCover x b j b') *
      (chartSize_2 x (σ.s (σ.base b') 0) * σ.derivativeInProof_3 (kerEqIdeal x) (chartSize_2 x) (σ.base b'))
  inf : σ.ChartSizeBaseCondition (kerEqIdeal x) (chartSize_2 x)

def LinearIndependentAdjoinCondition {α : Type} [DecidableEq α] {d : ℕ} (f : α → σ.mvPowerSeries_2) (L : α → ArithmeticCarrier_4 d → R) : Prop :=
  CoeffCondition_9 L fun a => chartSize_2 x (f a) %ₘ polynomialMvPolynomial_12 x

end DepTauCardDepData

structure DPosEtaTopIrredData (σ : DepTauCardDepData) : Type where
  r : ℕ
  d : ℕ
  d_pos : 0 < d
  m : ℕ
  M : ℕ
  eta : σ.mvPowerSeries_2
  hEtaEqMul : σ.wt eta + 1 = 4 * m
  top : Fin r → Fin (σ.irredInProof * d) → σ.mvPowerSeries_2
  bot : Fin r → Fin (σ.irredInProof * d) → σ.mvPowerSeries_2
  yEqZero_2 : ∀ i e, σ.wt (bot i e) = σ.wt (top i e) + (e.val + 1) * σ.wt eta
  finiteIndexInProof_3 : Fin r → σ.mvPowerSeries_2
  hFiniteIndexEqMul : ∀ i, σ.wt (finiteIndexInProof_3 i) = 4 * M
  irredInProof_4 : Fin r → Fin (σ.irredInProof * d) → σ.mvPowerSeries_2
  hTopEqMul : ∀ i e, σ.wt (irredInProof_4 i e) + σ.wt (top i e) + σ.wt (bot i e) = 4 * M

namespace DPosEtaTopIrredData

variable {σ : DepTauCardDepData} (β : DPosEtaTopIrredData σ)

inductive CoeffValueInverseIrredCases : Type
  | coeff (j : Fin β.d)
  | value (i : Fin β.r)
  | inverse (i j : Fin β.r)

instance : Finite β.CoeffValueInverseIrredCases := Finite.of_equiv _ (proxy_equiv% β.CoeffValueInverseIrredCases)

variable {R : Type} [CommRing R]

structure EvalDerivationPolynomialCondition (G : R[X][Y]) (N : σ.mvPowerSeries_2 → R[X][Y]) (π : R[X]) (a : Fin β.r → R) : Prop where
  eta : G ∣ (∏ i, C (π - C (a i))) * N (σ.s σ.chartSize 0) ^ β.m -
    N β.eta * (C (derivative π) * derivative G ^ σ.irredInProof)
  factor : ∀ i e, G ∣ C (π - C (a i)) * N (β.bot i e) - N (β.top i e) * N β.eta ^ (e.val + 1)
  normIdentity_2 : ∀ i, G ∣ N (σ.s σ.chartSize 0) ^ β.M -
    (C (π - C (a i)) * N (β.finiteIndexInProof_3 i) + ∑ e, N (β.irredInProof_4 i e) * (N (β.top i e) * N (β.bot i e)))

variable {β} (y : β.CoeffValueInverseIrredCases → R)

def monomialCoeff : R[X] := X ^ β.d + ∑ j : Fin β.d, monomial j.val (y (.coeff j))

def valueInProof (i : Fin β.r) : R := y (.value i)

structure AnalyticOnNhdSubfieldCondition (x : σ.EqnNumUnitIrredCases → R) : Prop where
  identities : β.EvalDerivationPolynomialCondition (DepTauCardDepData.polynomialMvPolynomial_12 x) (DepTauCardDepData.chartSize_2 x) (monomialCoeff y) (valueInProof y)
  inverse : ∀ i j, i ≠ j → (valueInProof y i - valueInProof y j) * y (.inverse i j) = 1

end DPosEtaTopIrredData

end Arithmetic.CurveReduction
