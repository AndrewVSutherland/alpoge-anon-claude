module
public import Mathlib
public import P.ResidueBoxFamilies.BoxSideParameters.SideBound11
public import P.ResidueBoxFamilies.BoxSideParameters.SideBound8
public import P.ResidueBoxFamilies.BoxSideParameters.SideBound7
public import P.ResidueBoxFamilies.BoxSideParameters.SideBound12
public import P.ResidueBoxFamilies.BoxSideParameters.SideBound5
public import P.ResidueBoxFamilies.BoxSideParameters.SideBound9
public import P.ResidueBoxFamilies.BoxSideParameters.SideBound10
public import P.ResidueBoxFamilies.BoxSideParameters.SideBound6
public import P.ResidueBoxFamilies.BoxSideParameters.SideBound4
public import P.ResidueBoxFamilies.BoxSideParameters.SideBound
public import P.ResidueBoxFamilies.BoxSideParameters.SideBound3

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.RampProfiles.NSideTheory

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

structure SideEqNSideData (C subringMvPolynomial_2 A A₁ cp : ℝ) (c : ℕ) (x η : ℝ) (n m r L side eq' e₁ e₁' eq₂ e₃ N₀ κ N' N'' : ℕ)
    (k₀ : ℤ) (carrierInProof_14 hOneNeZero hOrder_17 nEq_2 T h Y E ρ o ε U δ : ℝ) : Prop where
  hOneLeX : 1 ≤ x
  tEqLeSelfPowLe : 100 ≤ T
  hPowLeH : 1 ≤ h
  clog : c * Real.log (h * T) ≤ n / 100
  hLogLePow_9 : c * Real.log T ≤ T ^ (1 / 1000 : ℝ) / 20
  hRBound : 1 ≤ r
  addBound_228 : r < m
  spanIffMapMul : cp * m ≤ 3 * r
  natAbsLeSubgroup : m ≤ n
  hPowBound_62 : x ^ (-A₁) ≤ 1 / 10
  hPowIdentity : κ = ⌈(x ^ (-A₁))⁻¹ ^ 2⌉₊
  hValueNonpos : k₀ ≤ 0
  hValuePos_11 : 1 ≤ N₀
  sideInProof_4 : PowLeNamesEtaSideData c carrierInProof_14 T h Y η n (L * (m + 1))
  posCardLe : carrierInProof_14 ^ 25 ≤ (N₀ * κ : ℕ)
  expBound_3 : ((N₀ * κ : ℕ) : ℝ) ≤ T ^ (1 / 2000 : ℝ)
  hSideBound_2 : side * Real.log 2 ≤ carrierInProof_14
  hPowLeSide_4 : Y ^ (3 * n) * (h * T) ^ c ≤ 2 ^ side
  hSideBound : η ≤ (side * Real.log 2) ^ (-3 : ℝ)
  depInProof_8 : ((N₀ * κ : ℕ) : ℝ) * (h * (L * (m + 1)) * (m * (side * Real.log 2)) + h * (L * (m + 1)) * E) ≤ h * T / 4
  hTotalDegreeLeN : ρ ≤ carrierInProof_14
  cardDepLe : ε ≤ 1 / 4
  powBoundInProof_47 : o ≤ T ^ (-(6 / 10 : ℝ))
  arithmeticAllDegreesFormLe : T ^ (1 / 1000 : ℝ) / 10 ≤ U
  monotoneLe : U ≤ T ^ (1 / 1000 : ℝ) / 2
  sideInProof_2 : PowLeNamesEtaSideData c hOneNeZero T h Y η n (L * (r + 1) * N₀ * κ)
  hCBound : C ≤ hOneNeZero
  hPowBound_52 : (x ^ (-A₁))⁻¹ ≤ hOneNeZero
  side_eq : side ≤ eq' + 4 * n
  hEqLeSide : (2 : ℝ) ^ eq' * 3 ^ r * (r + 1) * T ^ 10 ≤ 2 ^ side
  hSideBound_4 : side * Real.log 2 ≤ hOneNeZero
  hPowLeEq_3 : Y ^ (3 * n) * (h * T) ^ c ≤ 2 ^ eq'
  hPowLeEq : (2 : ℝ) ^ e₁ * C ^ (2 * r) * ((κ * r : ℕ) : ℝ) ^ (2 * C) * T ^ (2 * c) ≤ 2 ^ eq'
  hPowBound_53 : (C / x ^ (-A₁)) ^ (2 * r) * T ^ c ≤ 2 ^ e₁
  hPowBound_46 : Y ^ n * (h * T) ^ c ≤ 2 ^ e₁
  R₁ : carrierInProof_14 ^ C * (N₀ * κ : ℕ) ≤ hOneNeZero
  D₁ : h * (L * (r + 1) * N₀ * κ) * m * (side * Real.log 2) +
      h * (L * (r + 1) * N₀ * κ) * X₁ C n m r side E ε ≤ h * T
  hSqrtLePow_7 : sqrtInProof_7 N₀ κ T o ≤ T ^ (-(6 / 10 : ℝ))
  hArtinLSeriesLeOne : C * ε + artinLSeries_36 T ≤ 1
  hPowLeSide_3 : T ^ (1 / 1000 : ℝ) / 10 ≤ U - side * Real.log 2 - c * Real.log T
  sideInProof_3 : PowLeNamesEtaSideData c hOrder_17 T h Y η n (L * (r + 1) * N₀ * κ * (r + 1))
  hExpBound_6 : Real.exp (-(k₀ * η)) ≤ hOrder_17
  hPowBound_66 : hOrder_17 ^ (25 * C) ≤ N'
  N'_le : (N' : ℝ) ≤ T ^ (1 / 2000 : ℝ)
  hPowLeEq_2 : (2 : ℝ) ^ e₁ * T ^ 10 ≤ 2 ^ eq'
  hPowLeEq_4 : (2 : ℝ) ^ eq₂ * T ^ 10 ≤ 2 ^ eq'
  hPowBound_63 : (2 : ℝ) ^ e₁' * T ^ 10 ≤ 2 ^ e₁
  hPowBound_56 : (2 : ℝ) ^ e₁' * T ^ 10 ≤ 2 ^ eq₂
  hPowBound_59 : (2 : ℝ) ^ e₃ * T ^ 10 ≤ 2 ^ e₁'
  hPowBound_55 : Y ^ (3 * n) * (h * T) ^ c ≤ 2 ^ e₃
  hEqLeAdd : eq' ≤ eq₂ + n
  hEqBound_2 : eq' * Real.log 2 ≤ hOrder_17
  hEqBound : η ≤ (eq' * Real.log 2) ^ (-3 : ℝ)
  R₂ : hOneNeZero ^ C ≤ hOrder_17
  D₂ : (N' : ℝ) * (h * (L * (r + 1) * N₀ * κ * (r + 1)) * m * (eq' * Real.log 2) +
      h * (L * (r + 1) * N₀ * κ * (r + 1)) * artinLSeries_9 C n (X₁ C n m r side E ε) + T ^ c) ≤ h * T / 2
  hSqrtLePow_5 : sqrtInProof C r N₀ κ T o ≤ T ^ (-(6 / 10 : ℝ)) / 2
  totalDegreeBound_10 : toFunFinsupp C A r N₀ κ hOneNeZero T o ε ≤ 1 / 4
  hEqLePow : toFunFinsupp C A r N₀ κ hOneNeZero T o ε * n * (eq' * Real.log 2) ^ 2 ≤ n ^ 2
  hPowLeSide_2 : T ^ (1 / 1000 : ℝ) / 5 ≤ U - side * Real.log 2 - C * n - 2 * c * Real.log T
  hPowBound_57 : (120 : ℝ) ≤ T ^ (1 / 100 : ℝ)
  sideInProof_5 : PowLeNamesEtaSideData c nEq_2 T h Y η n (L * (r + 1) * N₀ * κ * N' * (r + 1))
  hExpBound_7 : Real.exp (-(k₀ * η)) ≤ nEq_2
  hPowBound_50 : (2 : ℝ) ^ e₃ * T ^ 10 ≤ 2 ^ eq₂
  hPowBound_69 : Y ^ n * (h * T) ^ c ≤ 2 ^ e₃
  hLogBound_32 : eq₂ * Real.log 2 ≤ nEq_2
  R₃ : hOrder_17 ^ C * N' ≤ nEq_2
  D₃ : h * (L * (r + 1) * N₀ * κ * N' * (r + 1)) * m * (eq₂ * Real.log 2) +
      h * (L * (r + 1) * N₀ * κ * N' * (r + 1)) * artinLSeries_9 C n (artinLSeries_9 C n (X₁ C n m r side E ε)) ≤ h * T
  hPowLeN : (10 * (hOrder_17 ^ C * N') + nEq_2 ^ C) ^ 2 ≤ N''
  hNLeT : (N'' : ℝ) ≤ T
  nLog : (N'' : ℝ) * (10 * (h * (L * (r + 1) * N₀ * κ * N' * (r + 1)) * m * (eq₂ * Real.log 2) +
      h * (L * (r + 1) * N₀ * κ * N' * (r + 1)) * artinLSeries_9 C n (artinLSeries_9 C n (X₁ C n m r side E ε)) + T ^ c)) ≤
      h * T ^ 2 / 10 ^ 9
  hSqrtLePow_6 : sqrtInProof_6 C r N₀ κ N' T o ≤ T ^ (-(6 / 10 : ℝ))
  hOneBound_18 : eSImpl C A r N₀ κ hOneNeZero T o ε ≤ 1
  hPowLeSide : T ^ (1 / 1000 : ℝ) / 10 ≤ U - side * Real.log 2 - C * n - eq' * Real.log 2 - 3 * c * Real.log T
  hPowBound_47 : C * N' * (100 + hOrder_17 ^ C) ≤ T ^ (1 / 100 : ℝ)
  hSideLePow : C * (artinLSeries_9 C n (artinLSeries_9 C n (X₁ C n m r side E ε)) + 1) ≤ subringMvPolynomial_2 * (E + n ^ 2)
  hSqrtLeX : C * Real.sqrt (r + 1) * Real.log T ≤ x
  hSqrtLePow_2 : 10 * Real.sqrt N'' * (sqrtInProof_6 C r N₀ κ N' T o + T ^ (-(9 / 10 : ℝ))) ≤ T ^ (-(13 / 20 : ℝ))
  hPowLeMul : C ^ 2 * (r + 1) ≤ subringMvPolynomial_2 * r
  hSideBound_3 : U / 2 ≤ U - side * Real.log 2 - C * n - eq' * Real.log 2 - C * r - 4 * c * Real.log T
  hZModLePow : 10 * zMod_16 C A r N₀ κ hOneNeZero T o δ + artinLSeries_36 T ≤ subringMvPolynomial_2 * δ + x ^ (-(A₁ / 3))
  hSqrtLePow_3 : C * sqrtInProof_12 C A₁ r N₀ κ x T o + C * (C * N' * (C / T)) + artinLSeries_36 T ≤ x ^ (-(A₁ / 3))
  hNLePow_2 : N'' * (10 * (C * N' * (100 + hOrder_17 ^ C)) + 300) ≤ T ^ (1 / 100 : ℝ)
  hNLePow : 10 * N'' * (C * N' * (C / T)) ≤ T ^ (-(1 / 2 : ℝ))
  hArtinLSeriesLePow : 10 * eSImpl C A r N₀ κ hOneNeZero T o ε + artinLSeries_36 T ≤ subringMvPolynomial_2 * ε + x ^ (-(A₁ / 3))

theorem PowLeNamesEtaSideData.factsHprod {c : ℕ} {Θ T h Y η : ℝ} {n M : ℕ} (hS : NSideTheory_2.PowLeNamesEtaSideData c Θ T h Y η n M) :
    PowLeNamesEtaSideData c Θ T h Y η n M :=
  ⟨hS.ge, hS.pow_le, hS.names, hS.eta, hS.oneLeMulOfOneLeOfOneLe, hS.hT, hS.subringMembershipIdentity, hS.arithmeticPos, hS.hNBound⟩

theorem sideLeLog : ∀ C : ℝ, 1 ≤ C → ∀ cp : ℝ, 0 < cp → ∃ subringMvPolynomial_2 : ℝ, 1 ≤ subringMvPolynomial_2 ∧
    ∀ ϑ A₁ : ℝ, 0 < ϑ → 20 ≤ A₁ → ∀ c₀ : ℕ, ∀ a : ℝ, ∃ (a' : ℝ) (c : ℕ), c₀ ≤ c ∧ ∀ B : ℝ, ∃ x₀ : ℝ, 1 ≤ x₀ ∧
    ∀ x : ℝ, x₀ ≤ x → ∀ η : ℝ, x ^ (-a) ≤ η → η ≤ x ^ (-(4 : ℝ)) →
    ∀ n : ℕ, x ^ ϑ ≤ n → (n : ℝ) ≤ x ^ (0.95 : ℝ) → ∀ m : ℕ, cp * n ≤ m → m ≤ n →
    ∀ L : ℕ, 1 ≤ L → (L : ℝ) ≤ x ^ a → ∀ side : ℕ, n * Real.log x ^ 3 ≤ side → (side : ℝ) ≤ 2 * n * Real.log x ^ 3 →
    ∃ (N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ : ℕ) (carrierInProof_14 hOneNeZero hOrder_17 nEq_2 : ℝ),
      1 ≤ N₀ * κ * N' * N'' ∧ ((N₀ * κ * N' * N'' : ℕ) : ℝ) ≤ x ^ a' ∧ e₃ ≤ eq₂ ∧ eq₂ ≤ side ∧
      (side : ℝ) - eq₂ ≤ subringMvPolynomial_2 * n ∧ (eq₂ : ℝ) - e₃ ≤ subringMvPolynomial_2 * n ∧
    ∀ T h Y E ρ o ε U δ : ℝ, x ^ c ≤ T → T ^ c ≤ h → c * Real.log (h * T) ≤ B * Real.log x →
      Real.log Y ≤ B * Real.log x → 1 ≤ Y → 0 ≤ E → E ≤ (n : ℝ) ^ 3 → ρ ≤ x ^ a →
      0 ≤ o → o ≤ T ^ (-(7 / 10 : ℝ)) → 0 ≤ ε → ε ≤ (n : ℝ) ^ (-(2 : ℝ)) → 0 ≤ δ →
      T ^ (1 / 1000 : ℝ) / 4 ≤ U → U ≤ T ^ (1 / 1000 : ℝ) / 2 →
      SideEqNSideData C subringMvPolynomial_2 (A₁ + 4) A₁ cp c₀ x η n m ⌊cp * m / 2⌋₊ L side eq' e₁ e₁' eq₂ e₃ N₀ κ N' N''
        ⌊Real.log (x ^ (-A₁)) / η⌋ carrierInProof_14 hOneNeZero hOrder_17 nEq_2 T h Y E ρ o ε U δ := by
  intro C hC cp hcp
  have hc4Impl : (0 : ℝ) ≤ NSideTheory_2.ofNatCond C := Nat.cast_nonneg _
  have hMinPosIdentity : 0 ≤ 100 * C ^ 4 * (1 + 1 / cp) := by positivity
  refine ⟨NSideTheory_2.prodGt C cp, by unfold NSideTheory_2.prodGt; linarith, ?_⟩
  intro ϑ A₁ hValuePos_4 hA₁ c₀ a
  obtain ⟨hSideBound_23, cardFinset_3⟩ := NSideTheory_2.sideBound_6 C cp ϑ A₁ a c₀
  obtain ⟨hSideBound_13, hSideBound_12⟩ := NSideTheory_2.sideBound_2 C cp ϑ A₁ a c₀
  obtain ⟨hSideBound_17, hSideBound_25⟩ := NSideTheory_2.sideBound_12 C cp ϑ A₁ a c₀
  obtain ⟨hSideBound_14, hSideBound_8⟩ := NSideTheory_2.sideBound_11 C cp ϑ A₁ a c₀
  obtain ⟨hSideBound_10, hSideBound_18⟩ := NSideTheory_2.sideBound_8 C cp ϑ A₁ a c₀
  obtain ⟨hSideBound_15, hSideBound_5⟩ := NSideTheory_2.sideBound_10 C cp ϑ A₁ a c₀
  obtain ⟨hSideBound_16, hSideBound_6⟩ := NSideTheory_2.sideBound_9 C cp ϑ A₁ a c₀
  obtain ⟨hSideBound_21, invLeInv⟩ := NSideTheory_2.sideBound_13 C cp ϑ A₁ a c₀
  obtain ⟨hSideBound_26, hSideBound_9⟩ := NSideTheory_2.sideBound_5 C cp ϑ A₁ a c₀
  obtain ⟨hSideBound_19, hSideBound_20⟩ := NSideTheory_2.sideBound_7 C cp ϑ A₁ a c₀
  obtain ⟨hSideBound_24, hSideBound_7⟩ := NSideTheory_2.sideBound_4 C cp ϑ A₁ a
  refine ⟨NSideTheory_2.depInProof_5 C A₁ a, c₀ + hSideBound_23 + hSideBound_13 + hSideBound_17 + hSideBound_14 + hSideBound_10 + hSideBound_15 + hSideBound_16 + hSideBound_21 + hSideBound_26 + hSideBound_19, by omega, ?_⟩
  intro B
  obtain ⟨hSide_38, hSide_43⟩ := cardFinset_3 (c₀ + hSideBound_23 + hSideBound_13 + hSideBound_17 + hSideBound_14 + hSideBound_10 + hSideBound_15 + hSideBound_16 + hSideBound_21 + hSideBound_26 + hSideBound_19) (by omega) B
  obtain ⟨hSide_20, hSide_15⟩ := hSideBound_12 (c₀ + hSideBound_23 + hSideBound_13 + hSideBound_17 + hSideBound_14 + hSideBound_10 + hSideBound_15 + hSideBound_16 + hSideBound_21 + hSideBound_26 + hSideBound_19) (by omega) B
  obtain ⟨hSide_31, hSide_21⟩ := hSideBound_25 (c₀ + hSideBound_23 + hSideBound_13 + hSideBound_17 + hSideBound_14 + hSideBound_10 + hSideBound_15 + hSideBound_16 + hSideBound_21 + hSideBound_26 + hSideBound_19) (by omega) B
  obtain ⟨hSide_35, hSide_19⟩ := hSideBound_8 (c₀ + hSideBound_23 + hSideBound_13 + hSideBound_17 + hSideBound_14 + hSideBound_10 + hSideBound_15 + hSideBound_16 + hSideBound_21 + hSideBound_26 + hSideBound_19) (by omega) B
  obtain ⟨hSide_36, hSide_45⟩ := hSideBound_18 (c₀ + hSideBound_23 + hSideBound_13 + hSideBound_17 + hSideBound_14 + hSideBound_10 + hSideBound_15 + hSideBound_16 + hSideBound_21 + hSideBound_26 + hSideBound_19) (by omega) B
  obtain ⟨hSide_24, hSide_22⟩ := hSideBound_5 (c₀ + hSideBound_23 + hSideBound_13 + hSideBound_17 + hSideBound_14 + hSideBound_10 + hSideBound_15 + hSideBound_16 + hSideBound_21 + hSideBound_26 + hSideBound_19) (by omega) B
  obtain ⟨hSide_30, hSide_29⟩ := hSideBound_6 (c₀ + hSideBound_23 + hSideBound_13 + hSideBound_17 + hSideBound_14 + hSideBound_10 + hSideBound_15 + hSideBound_16 + hSideBound_21 + hSideBound_26 + hSideBound_19) (by omega) B
  obtain ⟨hSide_34, hSide_32⟩ := invLeInv (c₀ + hSideBound_23 + hSideBound_13 + hSideBound_17 + hSideBound_14 + hSideBound_10 + hSideBound_15 + hSideBound_16 + hSideBound_21 + hSideBound_26 + hSideBound_19) (by omega) B
  obtain ⟨hSide_26, hSide_41⟩ := hSideBound_9 (c₀ + hSideBound_23 + hSideBound_13 + hSideBound_17 + hSideBound_14 + hSideBound_10 + hSideBound_15 + hSideBound_16 + hSideBound_21 + hSideBound_26 + hSideBound_19) (by omega) B
  obtain ⟨hSide_23, hSide_33⟩ := hSideBound_20 (c₀ + hSideBound_23 + hSideBound_13 + hSideBound_17 + hSideBound_14 + hSideBound_10 + hSideBound_15 + hSideBound_16 + hSideBound_21 + hSideBound_26 + hSideBound_19) (by omega) B
  refine ⟨1 + |hSideBound_24| + |hSide_38| + |hSide_20| + |hSide_31| + |hSide_35| + |hSide_36| + |hSide_24| + |hSide_30| + |hSide_34| + |hSide_26| + |hSide_23|, ?_, ?_⟩
  · linarith [abs_nonneg hSideBound_24, abs_nonneg hSide_38, abs_nonneg hSide_20, abs_nonneg hSide_31, abs_nonneg hSide_35, abs_nonneg hSide_36, abs_nonneg hSide_24, abs_nonneg hSide_30, abs_nonneg hSide_34, abs_nonneg hSide_26, abs_nonneg hSide_23]
  intro x hx η hη₁ hη₂ n hn₁ hn₂ m hm₁ hm₂ L hL₁ hL₂ side hs₁ hs₂
  have habs : ∀ y : ℝ, 0 ≤ |y| := fun y => abs_nonneg y
  have hx' : 1 + |hSideBound_24| + |hSide_38| + |hSide_20| + |hSide_31| + |hSide_35| + |hSide_36| + |hSide_24| + |hSide_30| + |hSide_34| + |hSide_26| + |hSide_23| ≤ x := hx
  have hx1 : 1 ≤ x := by linarith [habs hSideBound_24, habs hSide_38, habs hSide_20, habs hSide_31, habs hSide_35, habs hSide_36, habs hSide_24, habs hSide_30, habs hSide_34, habs hSide_26, habs hSide_23]
  have H0 : NSideTheory_2.SideAddBoundMGeSideData C cp ϑ A₁ a x η n m L side :=
    ⟨hC, hcp, hValuePos_4, hA₁, hx1, hη₁, hη₂, hn₁, hn₂, hm₁, hm₂, hL₁, hL₂, hs₁, hs₂⟩
  obtain ⟨hP1, hP2⟩ := hSideBound_7 x (by linarith [le_abs_self hSideBound_24, habs hSideBound_24, habs hSide_38, habs hSide_20, habs hSide_31, habs hSide_35, habs hSide_36, habs hSide_24, habs hSide_30, habs hSide_34, habs hSide_26, habs hSide_23]) η n m L side H0
  refine ⟨NSideTheory_2.algebraMapNeZero a x, NSideTheory_2.zilberPinkHeightsIdentity A₁ x, NSideTheory_2.matrixEqN C A₁ a x, NSideTheory_2.n2Impl C A₁ a x, side - 4 * n,
    side - 4 * n - NSideTheory_2.ofNatCond C * n, side - 4 * n - NSideTheory_2.ofNatCond C * n - n, side - 4 * n - n,
    side - 4 * n - NSideTheory_2.ofNatCond C * n - n - n, NSideTheory_2.artinLSeries_33 a x, NSideTheory_2.artinLSeries_22 C A₁ a x, NSideTheory_2.aevalDistinct_6 C A₁ a x,
    NSideTheory_2.aevalDistinct_8 C A₁ a x, hP1, hP2, ?_, ?_, ?_, ?_, ?_⟩
  · generalize NSideTheory_2.ofNatCond C * n = k
    omega
  · omega
  · have hle : side ≤ side - 4 * n - n + 5 * n := by omega
    have hle' : (side : ℝ) ≤ ((side - 4 * n - n : ℕ) : ℝ) + 5 * n := by exact_mod_cast hle
    have hn0Impl : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    have hcf : (5 : ℝ) ≤ NSideTheory_2.prodGt C cp := by unfold NSideTheory_2.prodGt; linarith
    nlinarith
  · have hle : side - 4 * n - n ≤ side - 4 * n - NSideTheory_2.ofNatCond C * n - n - n + (NSideTheory_2.ofNatCond C * n + n) := by
      generalize NSideTheory_2.ofNatCond C * n = k
      omega
    have hle' : ((side - 4 * n - n : ℕ) : ℝ) ≤ ((side - 4 * n - NSideTheory_2.ofNatCond C * n - n - n : ℕ) : ℝ) +
        (NSideTheory_2.ofNatCond C * n + n) := by exact_mod_cast hle
    have hn0Impl : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    have hcf : (NSideTheory_2.ofNatCond C : ℝ) + 1 ≤ NSideTheory_2.prodGt C cp := by unfold NSideTheory_2.prodGt; linarith
    nlinarith
  intro T h Y E ρ o ε U δ hT hh hhT hY hCoeffMemExpBound_2 distInProof_12 hE hρ hONonneg_3 ho hε₀ hε hδ hU₁ hU₂
  have W : NSideTheory_2.SearchProcedureCarrier C cp A₁ a x η n m side (NSideTheory_2.prodGt C cp) (A₁ + 4) ⌊cp * m / 2⌋₊
      ⌊Real.log (x ^ (-A₁)) / η⌋ (NSideTheory_2.algebraMapNeZero a x) (NSideTheory_2.zilberPinkHeightsIdentity A₁ x) (NSideTheory_2.matrixEqN C A₁ a x)
      (NSideTheory_2.n2Impl C A₁ a x) (side - 4 * n) (side - 4 * n - NSideTheory_2.ofNatCond C * n)
      (side - 4 * n - NSideTheory_2.ofNatCond C * n - n) (side - 4 * n - n) (side - 4 * n - NSideTheory_2.ofNatCond C * n - n - n)
      (NSideTheory_2.artinLSeries_33 a x) (NSideTheory_2.artinLSeries_22 C A₁ a x) (NSideTheory_2.aevalDistinct_6 C A₁ a x) (NSideTheory_2.aevalDistinct_8 C A₁ a x) :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have valuationConditionInsertUniv : NSideTheory_2.LogAckBoundSideData (c₀ + hSideBound_23 + hSideBound_13 + hSideBound_17 + hSideBound_14 + hSideBound_10 + hSideBound_15 + hSideBound_16 + hSideBound_21 + hSideBound_26 + hSideBound_19) B x a n T h Y E ρ o ε U δ :=
    ⟨hT, hh, hhT, hY, hCoeffMemExpBound_2, distInProof_12, hE, hρ, hONonneg_3, ho, hε₀, hε, hδ, hU₁, hU₂⟩
  have hle : ∀ y : ℝ, y ≤ 1 + |hSideBound_24| + |hSide_38| + |hSide_20| + |hSide_31| + |hSide_35| + |hSide_36| + |hSide_24| + |hSide_30| + |hSide_34| + |hSide_26| + |hSide_23| → y ≤ x := fun y hy => hy.trans hx'
  clear hx
  obtain ⟨hLeAbsSelfSide_31, hLeAbsSelfSide_53, hLeAbsSelfSide_41, hLeAbsSelfSide_76, hLeAbsSelfSide_77, hLeAbsSelfSide_16, hLeAbsSelfSide_36, hLeAbsSelfSide_39, hLeAbsSelfSide_14, hLeAbsSelfSide_25, hLeAbsSelfSide_45, hLeAbsSelfSide_24, hLeAbsSelfSide_6, hLeAbsSelfSide_69, hLeAbsSelfSide_67, hLeAbsSelfSide_78, hLeAbsSelfSide_64, hLeAbsSelfSide_32, hLeAbsSelfSide_63, hLeAbsSelfSide_48, hLeAbsSelfSide_35, hLeAbsSelfSide_5⟩ := hSide_43 x (hle _ (by linarith [habs hSideBound_24, habs hSide_38, habs hSide_20, habs hSide_31, habs hSide_35, habs hSide_36, habs hSide_24, habs hSide_30, habs hSide_34, habs hSide_26, habs hSide_23, le_abs_self hSide_38])) η n m L side H0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ W T h Y E ρ o ε U δ valuationConditionInsertUniv
  obtain ⟨hLeAbsSelfSide_37, hLeAbsSelfSide_23, hLeAbsSelfSide_10, hLeAbsSelfSide_22⟩ := hSide_15 x (hle _ (by linarith [habs hSideBound_24, habs hSide_38, habs hSide_20, habs hSide_31, habs hSide_35, habs hSide_36, habs hSide_24, habs hSide_30, habs hSide_34, habs hSide_26, habs hSide_23, le_abs_self hSide_20])) η n m L side H0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ W T h Y E ρ o ε U δ valuationConditionInsertUniv
  obtain ⟨hLeAbsSelfSide_83, hLeAbsSelfSide_11, hLeAbsSelfSide_56, hLeAbsSelfSide_70, hLeAbsSelfSide_61, hLeAbsSelfSide_30, hLeAbsSelfSide_58, hLeAbsSelfSide_28, hLeAbsSelfSide_55, hLeAbsSelfSide_29, hLeAbsSelfSide_42, hLeAbsSelfSide_18, hLeAbsSelfSide_81, hLeAbsSelfSide_3⟩ := hSide_21 x (hle _ (by linarith [habs hSideBound_24, habs hSide_38, habs hSide_20, habs hSide_31, habs hSide_35, habs hSide_36, habs hSide_24, habs hSide_30, habs hSide_34, habs hSide_26, habs hSide_23, le_abs_self hSide_31])) η n m L side H0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ W T h Y E ρ o ε U δ valuationConditionInsertUniv
  obtain ⟨hLeAbsSelfSide_50, hLeAbsSelfSide_38, hLeAbsSelfSide_68, hLeAbsSelfSide_57, hLeAbsSelfSide_47, hLeAbsSelfSide_15, hLeAbsSelfSide_33, hLeAbsSelfSide_84, hLeAbsSelfSide_44⟩ := hSide_19 x (hle _ (by linarith [habs hSideBound_24, habs hSide_38, habs hSide_20, habs hSide_31, habs hSide_35, habs hSide_36, habs hSide_24, habs hSide_30, habs hSide_34, habs hSide_26, habs hSide_23, le_abs_self hSide_35])) η n m L side H0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ W T h Y E ρ o ε U δ valuationConditionInsertUniv
  obtain ⟨hLeAbsSelfSide_74, hLeAbsSelfSide_59, hLeAbsSelfSide_79, hLeAbsSelfSide_9, hLeAbsSelfSide_34, hLeAbsSelfSide_43, hLeAbsSelfSide_27, hLeAbsSelfSide_17, hLeAbsSelfSide_52⟩ := hSide_45 x (hle _ (by linarith [habs hSideBound_24, habs hSide_38, habs hSide_20, habs hSide_31, habs hSide_35, habs hSide_36, habs hSide_24, habs hSide_30, habs hSide_34, habs hSide_26, habs hSide_23, le_abs_self hSide_36])) η n m L side H0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ W T h Y E ρ o ε U δ valuationConditionInsertUniv
  obtain ⟨hLeAbsSelfSide_65, hLeAbsSelfSide_80, hLeAbsSelfSide_4, hLeAbsSelfSide_12, hLeAbsSelfSide_19, hLeAbsSelfSide_60, hLeAbsSelfSide, hLeAbsSelfSide_13⟩ := hSide_22 x (hle _ (by linarith [habs hSideBound_24, habs hSide_38, habs hSide_20, habs hSide_31, habs hSide_35, habs hSide_36, habs hSide_24, habs hSide_30, habs hSide_34, habs hSide_26, habs hSide_23, le_abs_self hSide_24])) η n m L side H0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ W T h Y E ρ o ε U δ valuationConditionInsertUniv
  obtain ⟨hLeAbsSelfSide_8, hLeAbsSelfSide_7, hLeAbsSelfSide_66⟩ := hSide_29 x (hle _ (by linarith [habs hSideBound_24, habs hSide_38, habs hSide_20, habs hSide_31, habs hSide_35, habs hSide_36, habs hSide_24, habs hSide_30, habs hSide_34, habs hSide_26, habs hSide_23, le_abs_self hSide_30])) η n m L side H0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ W T h Y E ρ o ε U δ valuationConditionInsertUniv
  obtain ⟨hLeAbsSelfSide_82, hLeAbsSelfSide_40, hLeAbsSelfSide_46, hLeAbsSelfSide_20, hLeAbsSelfSide_26⟩ := hSide_32 x (hle _ (by linarith [habs hSideBound_24, habs hSide_38, habs hSide_20, habs hSide_31, habs hSide_35, habs hSide_36, habs hSide_24, habs hSide_30, habs hSide_34, habs hSide_26, habs hSide_23, le_abs_self hSide_34])) η n m L side H0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ W T h Y E ρ o ε U δ valuationConditionInsertUniv
  obtain ⟨hLeAbsSelfSide_49, hLeAbsSelfSide_2, hLeAbsSelfSide_73, hLeAbsSelfSide_21⟩ := hSide_41 x (hle _ (by linarith [habs hSideBound_24, habs hSide_38, habs hSide_20, habs hSide_31, habs hSide_35, habs hSide_36, habs hSide_24, habs hSide_30, habs hSide_34, habs hSide_26, habs hSide_23, le_abs_self hSide_26])) η n m L side H0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ W T h Y E ρ o ε U δ valuationConditionInsertUniv
  obtain ⟨hLeAbsSelfSide_62, hLeAbsSelfSide_75, hLeAbsSelfSide_71, hLeAbsSelfSide_51, hLeAbsSelfSide_54, hLeAbsSelfSide_72⟩ := hSide_33 x (hle _ (by linarith [habs hSideBound_24, habs hSide_38, habs hSide_20, habs hSide_31, habs hSide_35, habs hSide_36, habs hSide_24, habs hSide_30, habs hSide_34, habs hSide_26, habs hSide_23, le_abs_self hSide_23])) η n m L side H0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ W T h Y E ρ o ε U δ valuationConditionInsertUniv

  exact
    { hOneLeX := hLeAbsSelfSide_31
      tEqLeSelfPowLe := hLeAbsSelfSide_53
      hPowLeH := hLeAbsSelfSide_41
      clog := hLeAbsSelfSide_76
      hLogLePow_9 := hLeAbsSelfSide_77
      hRBound := hLeAbsSelfSide_16
      addBound_228 := hLeAbsSelfSide_36
      spanIffMapMul := hLeAbsSelfSide_39
      natAbsLeSubgroup := hLeAbsSelfSide_14
      hPowBound_62 := hLeAbsSelfSide_25
      hPowIdentity := hLeAbsSelfSide_45
      hValueNonpos := hLeAbsSelfSide_24
      hValuePos_11 := hLeAbsSelfSide_6
      sideInProof_4 := PowLeNamesEtaSideData.factsHprod hLeAbsSelfSide_37
      posCardLe := hLeAbsSelfSide_83
      expBound_3 := hLeAbsSelfSide_65
      hSideBound_2 := hLeAbsSelfSide_11
      hPowLeSide_4 := hLeAbsSelfSide_50
      hSideBound := hLeAbsSelfSide_38
      depInProof_8 := hLeAbsSelfSide_12
      hTotalDegreeLeN := hLeAbsSelfSide_69
      cardDepLe := hLeAbsSelfSide_67
      powBoundInProof_47 := hLeAbsSelfSide_78
      arithmeticAllDegreesFormLe := hLeAbsSelfSide_64
      monotoneLe := hLeAbsSelfSide_32
      sideInProof_2 := PowLeNamesEtaSideData.factsHprod hLeAbsSelfSide_23
      hCBound := hLeAbsSelfSide_56
      hPowBound_52 := hLeAbsSelfSide_70
      side_eq := hLeAbsSelfSide_68
      hEqLeSide := hLeAbsSelfSide_57
      hSideBound_4 := hLeAbsSelfSide_61
      hPowLeEq_3 := hLeAbsSelfSide_47
      hPowLeEq := hLeAbsSelfSide_15
      hPowBound_53 := hLeAbsSelfSide_33
      hPowBound_46 := hLeAbsSelfSide_84
      R₁ := hLeAbsSelfSide_30
      D₁ := hLeAbsSelfSide_19
      hSqrtLePow_7 := hLeAbsSelfSide_49
      hArtinLSeriesLeOne := hLeAbsSelfSide_63
      hPowLeSide_3 := hLeAbsSelfSide_82
      sideInProof_3 := PowLeNamesEtaSideData.factsHprod hLeAbsSelfSide_10
      hExpBound_6 := hLeAbsSelfSide_58
      hPowBound_66 := hLeAbsSelfSide_28
      N'_le := hLeAbsSelfSide_80
      hPowLeEq_2 := hLeAbsSelfSide_74
      hPowLeEq_4 := hLeAbsSelfSide_59
      hPowBound_63 := hLeAbsSelfSide_79
      hPowBound_56 := hLeAbsSelfSide_9
      hPowBound_59 := hLeAbsSelfSide_34
      hPowBound_55 := hLeAbsSelfSide_43
      hEqLeAdd := hLeAbsSelfSide_27
      hEqBound_2 := hLeAbsSelfSide_55
      hEqBound := hLeAbsSelfSide_44
      R₂ := hLeAbsSelfSide_29
      D₂ := hLeAbsSelfSide_8
      hSqrtLePow_5 := hLeAbsSelfSide_2
      totalDegreeBound_10 := hLeAbsSelfSide_62
      hEqLePow := hLeAbsSelfSide_75
      hPowLeSide_2 := hLeAbsSelfSide_40
      hPowBound_57 := hLeAbsSelfSide_48
      sideInProof_5 := PowLeNamesEtaSideData.factsHprod hLeAbsSelfSide_22
      hExpBound_7 := hLeAbsSelfSide_42
      hPowBound_50 := hLeAbsSelfSide_17
      hPowBound_69 := hLeAbsSelfSide_52
      hLogBound_32 := hLeAbsSelfSide_18
      R₃ := hLeAbsSelfSide_81
      D₃ := hLeAbsSelfSide_7
      hPowLeN := hLeAbsSelfSide_3
      hNLeT := hLeAbsSelfSide_4
      nLog := hLeAbsSelfSide_66
      hSqrtLePow_6 := hLeAbsSelfSide_73
      hOneBound_18 := hLeAbsSelfSide_71
      hPowLeSide := hLeAbsSelfSide_46
      hPowBound_47 := hLeAbsSelfSide_60
      hSideLePow := hLeAbsSelfSide_26
      hSqrtLeX := hLeAbsSelfSide_5
      hSqrtLePow_2 := hLeAbsSelfSide_21
      hPowLeMul := hLeAbsSelfSide_35
      hSideBound_3 := hLeAbsSelfSide_20
      hZModLePow := hLeAbsSelfSide_54
      hSqrtLePow_3 := hLeAbsSelfSide_72
      hNLePow_2 := hLeAbsSelfSide
      hNLePow := hLeAbsSelfSide_13
      hArtinLSeriesLePow := hLeAbsSelfSide_51 }

end ArtinLSeries.RampProfiles.NSideTheory
