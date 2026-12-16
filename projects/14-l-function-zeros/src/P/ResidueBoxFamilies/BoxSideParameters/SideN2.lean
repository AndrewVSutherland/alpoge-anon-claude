module
public import Mathlib

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.RampProfiles.NSideTheory.NSideTheory_2

def artinLSeries_36 (T : ℝ) : ℝ := T ^ (-((1 / 3 : ℝ) ^ 9))

structure PowLeNamesEtaSideData (c : ℕ) (Θ T h Y η : ℝ) (n M : ℕ) : Prop where
  ge : 100 ≤ Θ
  pow_le : Θ ^ c ≤ T
  names : (M : ℝ) ≤ Θ
  eta : η⁻¹ ≤ Θ
  oneLeMulOfOneLeOfOneLe : n * Real.log Y ≤ Θ
  hT : Real.log (h * T) ≤ Θ
  subringMembershipIdentity : 0 < η
  arithmeticPos : η ≤ 1 / 10000
  hNBound : 2 ≤ n

def sqrtInProof_7 (N₀ κ : ℕ) (T o : ℝ) : ℝ := Real.sqrt (N₀ * κ) * o + T ^ (-(9 / 10 : ℝ))

def sqrtInProof (C : ℝ) (r N₀ κ : ℕ) (T o : ℝ) : ℝ := C * r ^ 2 * sqrtInProof_7 N₀ κ T o + T ^ (-(9 / 10 : ℝ))

def sqrtInProof_6 (C : ℝ) (r N₀ κ N' : ℕ) (T o : ℝ) : ℝ :=
  Real.sqrt N' * (sqrtInProof C r N₀ κ T o + 2 * T ^ (-(9 / 10 : ℝ)))

def toFunFinsupp (C A : ℝ) (r N₀ κ : ℕ) (hOneNeZero T o ε : ℝ) : ℝ :=
  C * (C * ε + artinLSeries_36 T) + C * r ^ 2 * sqrtInProof_7 N₀ κ T o + hOneNeZero ^ (-A)

def eSImpl (C A : ℝ) (r N₀ κ : ℕ) (hOneNeZero T o ε : ℝ) : ℝ := C * (toFunFinsupp C A r N₀ κ hOneNeZero T o ε + artinLSeries_36 T)

def zMod_16 (C A : ℝ) (r N₀ κ : ℕ) (hOneNeZero T o δ : ℝ) : ℝ :=
  C * (C * (C * δ + artinLSeries_36 T) + C * r ^ 2 * sqrtInProof_7 N₀ κ T o + hOneNeZero ^ (-A) + artinLSeries_36 T)

def sqrtInProof_12 (C A₁ : ℝ) (r N₀ κ : ℕ) (x T o : ℝ) : ℝ :=
  C * (C * r ^ 3 * Real.sqrt (x ^ (-A₁)) + C * r ^ 2 * sqrtInProof_7 N₀ κ T o + artinLSeries_36 T + C / T + artinLSeries_36 T)

def X₁ (C : ℝ) (n m r side : ℕ) (E ε : ℝ) : ℝ :=
  C * ((m + 1) / (r + 1)) * (E + n ^ 2 + ε * n * (side * Real.log 2) ^ 2 + 1)

def artinLSeries_9 (C : ℝ) (n : ℕ) (X : ℝ) : ℝ := C * (X + n ^ 2)


def ofNatCond (C : ℝ) : ℕ := ⌈Real.logb 2 C⌉₊ + 3

def prodGt (C cp : ℝ) : ℝ := 100 * C ^ 4 * (1 + 1 / cp) + ofNatCond C + 10

def hasDerivAtGtAeval (a : ℝ) : ℝ := max a 4 + 2

def kkImpl (C A₁ : ℝ) : ℕ := ⌈C⌉₊ + 2 * ⌈A₁⌉₊ + 30

def artinLSeries_33 (a x : ℝ) : ℝ := x ^ hasDerivAtGtAeval a

def artinLSeries_22 (C A₁ a x : ℝ) : ℝ := artinLSeries_33 a x ^ kkImpl C A₁

def aevalDistinct_6 (C A₁ a x : ℝ) : ℝ := artinLSeries_22 C A₁ a x ^ kkImpl C A₁

def aevalDistinct_8 (C A₁ a x : ℝ) : ℝ := aevalDistinct_6 C A₁ a x ^ (30 * kkImpl C A₁)

def zilberPinkHeightsIdentity (A₁ x : ℝ) : ℕ := ⌈(x ^ (-A₁))⁻¹ ^ 2⌉₊

def algebraMapNeZero (a x : ℝ) : ℕ := ⌈artinLSeries_33 a x ^ 25⌉₊

def matrixEqN (C A₁ a x : ℝ) : ℕ := ⌈aevalDistinct_6 C A₁ a x ^ (25 * C)⌉₊

def n2Impl (C A₁ a x : ℝ) : ℕ := ⌈(10 * (aevalDistinct_6 C A₁ a x ^ C * matrixEqN C A₁ a x) + aevalDistinct_8 C A₁ a x ^ C) ^ 2⌉₊

def depInProof_5 (C A₁ a : ℝ) : ℝ := 200 * C * hasDerivAtGtAeval a * (kkImpl C A₁ : ℝ) ^ 3 + 2 * A₁ + 20

structure SideAddBoundMGeSideData (C cp ϑ A₁ a x η : ℝ) (n m L side : ℕ) : Prop where
  hOneLeC : 1 ≤ C
  hCpPos : 0 < cp
  hValuePos_18 : 0 < ϑ
  hLe_31 : 20 ≤ A₁
  hOneLeX : 1 ≤ x
  hPowBound_8 : x ^ (-a) ≤ η
  hLe_3 : η ≤ x ^ (-(4 : ℝ))
  hNBound : x ^ ϑ ≤ n
  addBound_6 : (n : ℝ) ≤ x ^ (0.95 : ℝ)
  m_ge : cp * n ≤ m
  natAbsLeSubgroup : m ≤ n
  hOneLeL : 1 ≤ L
  hLe_5 : (L : ℝ) ≤ x ^ a
  hLogLeSide : n * Real.log x ^ 3 ≤ side
  distBoundBound : (side : ℝ) ≤ 2 * n * Real.log x ^ 3

structure LogAckBoundSideData (padicIntDistinct : ℕ) (B x a : ℝ) (n : ℕ) (T h Y E ρ o ε U δ : ℝ) : Prop where
  tEqLeSelfPowLe : x ^ padicIntDistinct ≤ T
  hPowLeH : T ^ padicIntDistinct ≤ h
  hLogBound_21 : padicIntDistinct * Real.log (h * T) ≤ B * Real.log x
  hLogBound_5 : Real.log Y ≤ B * Real.log x
  hMulLeY : 1 ≤ Y
  hENonneg : 0 ≤ E
  ackBound_10 : E ≤ (n : ℝ) ^ 3
  hTotalDegreeLeN : ρ ≤ x ^ a
  hONonneg : 0 ≤ o
  powBoundInProof_47 : o ≤ T ^ (-(7 / 10 : ℝ))
  hValueNonneg_6 : 0 ≤ ε
  cardDepLe : ε ≤ (n : ℝ) ^ (-(2 : ℝ))
  hValueNonneg_8 : 0 ≤ δ
  arithmeticAllDegreesFormLe : T ^ (1 / 1000 : ℝ) / 4 ≤ U
  monotoneLe : U ≤ T ^ (1 / 1000 : ℝ) / 2

structure SearchProcedureCarrier (C cp A₁ a x η : ℝ) (n m side : ℕ) (subringMvPolynomial_2 A : ℝ) (r : ℕ) (k₀ : ℤ)
    (N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ : ℕ) (carrierInProof_14 hOneNeZero hOrder_17 nEq_2 : ℝ) : Prop where
  hProdGtIdentity : subringMvPolynomial_2 = prodGt C cp
  singleIdentity_29 : A = A₁ + 4
  r_eq : r = ⌊cp * m / 2⌋₊
  k₀_eq : k₀ = ⌊Real.log (x ^ (-A₁)) / η⌋
  hProdIdentity : N₀ = algebraMapNeZero a x
  hPowIdentity : κ = zilberPinkHeightsIdentity A₁ x
  hEqInProof_25 : N' = matrixEqN C A₁ a x
  hNIdentity : N'' = n2Impl C A₁ a x
  eq_eq : eq' = side - 4 * n
  hPowLeEq : e₁ = eq' - ofNatCond C * n
  hEqIdentity : eq₂ = eq' - n
  hSubIdentity_2 : e₁' = e₁ - n
  hSubIdentity : e₃ = e₁' - n
  hArtinLSeriesIdentity : carrierInProof_14 = artinLSeries_33 a x
  hArtinLSeriesIdentity_2 : hOneNeZero = artinLSeries_22 C A₁ a x
  hAevalDistinctIdentity : hOrder_17 = aevalDistinct_6 C A₁ a x
  hAevalDistinctIdentity_2 : nEq_2 = aevalDistinct_8 C A₁ a x

end ArtinLSeries.RampProfiles.NSideTheory.NSideTheory_2
