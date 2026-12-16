module
public import P.EffectiveHeightBounds.WittVectorHeights.ComputableCondition
public import P.EffectiveHeightBounds.WittVectorHeights.ComputableLogHeight
public import P.EffectiveHeightBounds.WittVectorHeights.ArithmeticAbelianHeights

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

def arithmeticAbelianHeights_71 (N : ℕ) : ℕ :=
  1 + N * (N + 1) ^ (2 * N) * (1 + N * (N * (N + 1) ^ (2 * N))) ^ N

def arithmeticAbelianHeights_62 (N : ℕ) : ℕ := 1 + N ^ 2 * (N + 1) ^ N

def arithmeticAbelianHeights_58 (N : ℕ) : ℕ := 1 + N ^ 3 * arithmeticAbelianHeights_62 N

def arithmeticAbelianHeights_26 (N : ℕ) : ℕ :=
  2 * N ^ 2 * (1 + arithmeticAbelianHeights_58 N + N * (N ^ 2 + 1))

def arithmeticAbelianHeights_72 (N : ℕ) : ℕ := N + (N + 2) * (N + 2) + 1

def arithmeticAbelianHeights_82 (N : ℕ) : ℕ := 3 * ((N + 2) * (N + 2))

def arithmeticAbelianHeights_98 (d : ℕ) : ℕ := 2 * d * (d + 1)

def factorialInProof_130 (N : ℕ) : ℕ := ((N * (N - 1) / 2).factorial ^ N) ^ N

def factorialInProof_127 (N : ℕ) : ℕ :=
  N * arithmeticAbelianHeights_98 N + 2 * ((N * (N - 1) / 2).factorial ^ N + 1) + arithmeticAbelianHeights_98 N + 1

def arithmeticAbelianHeights_64 (N : ℕ) : ℕ := arithmeticAbelianHeights_98 N + N + 3

def arithmeticAbelianHeights_76 (N : ℕ) : ℕ := N * N + 5 * N

def arithmeticAbelianHeights_50 (N : ℕ) : ℕ := N ^ 3 * (N + 1) ^ N + N + 1

def arithmeticAbelianHeights_110 (N : ℕ) : ℕ := 2 * N * (N + 1)

def arithmeticAbelianHeights_47 (N : ℕ) : ℕ :=
  3 * (N + 1) + 39 * ((N + 1) * (N + 1) * (N + 1) * (N + 1))

def arithmeticAbelianHeights_31 (N : ℕ) : ℕ := (N + 1) ^ N

def arithmeticAbelianHeights_142 (N : ℕ) : ℕ := 3 * N + N * N

def arithmeticAbelianHeights_56 (N : ℕ) : ℕ :=
  N * arithmeticAbelianHeights_142 N + N * (4 * arithmeticAbelianHeights_142 N)

def arithmeticAbelianHeights_67 (N a : ℕ) : ℕ := a * (N + 1) + (arithmeticAbelianHeights_56 N + N + 1)

def arithmeticAbelianHeights_51 (N a : ℕ) : ℕ := 2 * arithmeticAbelianHeights_40 N N N N a * N

def arithmeticAbelianHeights_59 (b h : ℕ → ℕ) (N : ℕ) : ℕ :=
  (1 + (4 + 3 * N) * N) * (h N * (2 * (N * N) + 1)) +
    (N * N + (N * (2 * N + 2) + N * N) + N + b N)

def arithmeticAbelianHeights_115 (N : ℕ) : ℕ := (N + 1) ^ (2 * N)

def arithmeticAbelianHeights_139 (N : ℕ) : ℕ := arithmeticAbelianHeights_115 N * (1 + N + N * N)

def arithmeticAbelianHeights_120 (c N : ℕ) : ℕ :=
  (N + 1) + (N + 1) * (2 * (c * (N * N + 1) + (N + 1)) + N * N)

def arithmeticAbelianHeights_127 (c N : ℕ) : ℕ := N + arithmeticAbelianHeights_139 N + arithmeticAbelianHeights_120 c N

def arithmeticAbelianHeights_91 (c N : ℕ) : ℕ := N + N * arithmeticAbelianHeights_127 c N * (3 * N + 6)

def arithmeticAbelianHeights_118 (N r : ℕ) : ℕ := 2 * N + r + 1

def arithmeticAbelianHeights_124 (N p r : ℕ) : ℕ := p * (N * N + 2 * arithmeticAbelianHeights_118 N r)

def arithmeticAbelianHeights_134 (N p r : ℕ) : ℕ := (1 + N) * arithmeticAbelianHeights_124 N p r + N

def arithmeticAbelianHeights_101 (N p r : ℕ) : ℕ :=
  N * (N + 1) ^ (2 * N) + N * (2 * N * arithmeticAbelianHeights_134 N p r)

def arithmeticAbelianHeights_132 (N p r : ℕ) : ℕ :=
  p * (N * arithmeticAbelianHeights_101 N p r + 2 * arithmeticAbelianHeights_118 N r)

def arithmeticAbelianHeights_143 (N p b r : ℕ) : ℕ :=
  b * (N * (arithmeticAbelianHeights_132 N p r + arithmeticAbelianHeights_101 N p r) + 2 * arithmeticAbelianHeights_118 N r)

def arithmeticAbelianHeights_96 (N m p b r : ℕ) : ℕ :=
  m * (0 + 2 * arithmeticAbelianHeights_118 N r) + arithmeticAbelianHeights_124 N p r + arithmeticAbelianHeights_134 N p r +
    arithmeticAbelianHeights_132 N p r + arithmeticAbelianHeights_143 N p b r

def arithmeticAbelianHeights_130 (FC : ℕ → ℕ) (N : ℕ) : ℕ :=
  ((4 + 3 * N) * (N + 1) + 1) * (FC N * (2 * N * N + 1))

def arithmeticAbelianHeights_73 (F : ℕ → ℕ) (N : ℕ) : ℕ := (3 * N + 1) * (F N * (2 * N * N + 1))

def arithmeticAbelianHeights_52 (x : ℕ × ℕ) : ℕ :=
  (2 + 2 * x.1 * ((2 * x.1 + 1) *
    (((x.1 + 1) * (x.1 * (x.2 + x.1) + x.1) + x.1 * x.1) * x.1 + x.1)) +
    2 * ((x.1 + x.1 * x.1 + 1) * ((2 * x.1 + 1) * x.1))) * (x.1 + 1)

def arithmeticAbelianHeights_43 (N c₀ : ℕ) : ℕ :=
  (N * N * (N + 1) + N * N + N) * N + (2 * N * N + 1) * c₀

def maxInProof_56 (F : ℕ → ℕ) (M : ℕ) : ℕ := max M (F M)

def maxInProof_49 (naturalInProof_55 F₁ F₂ F₃ c₀ F₄ naturalInProof_61 naturalInProof_64 : ℕ → ℕ) (naturalInProof_67 naturalInProof_77 : ℕ → ℕ → ℕ)
    (N a a' : ℕ) : ℕ :=
  let M₁ := maxInProof_56 F₁ (maxInProof_56 naturalInProof_55 N)
  let M₃ := maxInProof_56 F₃ (maxInProof_56 F₂ M₁)
  let M₄ := maxInProof_56 F₄ M₃
  let M₅ := max M₄ (naturalInProof_67 M₄ (c₀ M₃))
  2 * F₂ M₁ + naturalInProof_67 M₄ (c₀ M₃) + naturalInProof_61 M₅ + (2 * naturalInProof_64 M₅ * (a + a' + 1) + 1) +
    naturalInProof_77 M₅ (c₀ M₃) * (a + a' + 1)

def ArithmeticAbelianHeightsCondition_320 : Prop := ConeNumberFieldCondition_5 arithmeticAbelianHeights_71

def ArithmeticAbelianHeightsCondition_409 : Prop :=
  ConeNumberFieldCondition arithmeticAbelianHeights_26

def ArithmeticAbelianHeightsCondition_369 : Prop := CardNumberFieldCondition_7 arithmeticAbelianHeights_72

def ArithmeticAbelianHeightsCondition_233 : Prop := CardNumberFieldCondition_5 arithmeticAbelianHeights_82

def FactorialCondition_19 : Prop :=
  NumberFieldFinrankCondition_138 factorialInProof_130 factorialInProof_127

def ArithmeticAbelianHeightsCondition_330 : Prop :=
  NumberFieldFinrankCondition_122 arithmeticAbelianHeights_64

def ArithmeticAbelianHeightsCondition_368 : Prop := CardNumberFieldCondition_9 arithmeticAbelianHeights_76

def ArithmeticAbelianHeightsCondition_402 : Prop := ConeNumberFieldCondition_2 arithmeticAbelianHeights_50

def ArithmeticAbelianHeightsCondition_365 : Prop := NumberFieldFinrankCondition_252 arithmeticAbelianHeights_110

def ArithmeticAbelianHeightsCondition_240 : Prop := NumberFieldFinrankCondition_141 arithmeticAbelianHeights_47

def ArithmeticAbelianHeightsCondition_300 : Prop := ConeMatrixCondition arithmeticAbelianHeights_31

def ArithmeticAbelianHeightsCondition_315 : Prop :=
  PrimeMaxCondition arithmeticAbelianHeights_56 (fun _ => 0) arithmeticAbelianHeights_67

def ArithmeticAbelianHeightsCondition_234 : Prop := ConePrimeCondition_4 arithmeticAbelianHeights_51 (fun _ _ => 0)

def BoundCondition_3 : Prop :=
  ∀ FP MvPolynomialSubringCondition_2 IdealMvPolynomialCondition submoduleFrame RelAevalAllRelData : ℕ → ℕ, NumberFieldFinrankCondition_122 FP → CardNumberFieldCondition_7 MvPolynomialSubringCondition_2 →
    CardNumberFieldCondition_9 IdealMvPolynomialCondition → ConeNumberFieldCondition_2 submoduleFrame → ConeNumberFieldCondition RelAevalAllRelData →
    ConeNumberFieldCondition_17 (LtAddOneIffLogHeightSwapTheory.bound FP MvPolynomialSubringCondition_2 IdealMvPolynomialCondition submoduleFrame RelAevalAllRelData)

def ArithmeticAbelianHeightsCondition_231 : Prop :=
  ∀ b h : ℕ → ℕ, NumberFieldFinrankCondition_252 b → NumberFieldFinrankCondition_141 h →
    ConeNumberFieldCondition_12 (arithmeticAbelianHeights_59 b h)

def ArithmeticAbelianHeightsCondition_213 : Prop :=
  ∀ h : ℕ → ℕ, NumberFieldFinrankCondition_141 h → ConeNumberFieldCondition_19 fun N => arithmeticAbelianHeights_91 (h N) N

def SubmoduleFrameCondition : Prop :=
  ∀ c₀ submoduleFrame FP MvPolynomialSubringCondition_2 FS RelAevalAllRelData : ℕ → ℕ, NumberFieldFinrankCondition_138 c₀ submoduleFrame → CardNumberFieldCondition_5 FP →
    CardNumberFieldCondition_6 MvPolynomialSubringCondition_2 → ConeNumberFieldCondition_2 FS → ConeNumberFieldCondition RelAevalAllRelData →
    ConeNumberFieldCondition_13 c₀ fun N => arithmeticAbelianHeights_96 N (submoduleFrame N) (FP N) (MvPolynomialSubringCondition_2 N) (RelAevalAllRelData N)

def ArithmeticAbelianHeightsCondition_293 : Prop :=
  ∀ b h : ℕ → ℕ, NumberFieldFinrankCondition_252 b → NumberFieldFinrankCondition_141 h →
    ConeNumberFieldCondition_10 fun N _ => arithmeticAbelianHeights_130 h N

def ArithmeticAbelianHeightsCondition_282 : Prop :=
  ∀ h : ℕ → ℕ, NumberFieldFinrankCondition_141 h → ConeNumberFieldCondition_18 (arithmeticAbelianHeights_73 h)

def ArithmeticAbelianHeightsCondition_286 : Prop :=
  ∀ h : ℕ → ℕ, NumberFieldFinrankCondition_141 h →
    ConeNumberFieldCondition_14 fun N => arithmeticAbelianHeights_52 (N, h N)

def ArithmeticAbelianHeightsCondition_324 : Prop := ConeNumberFieldCondition_15 arithmeticAbelianHeights_43

def ArithmeticAbelianHeightsCondition_319 : Prop :=
  ∀ (naturalInProof_55 F₁ F₂ F₃ c₀ F₄ naturalInProof_61 naturalInProof_64 : ℕ → ℕ) (naturalInProof_67 naturalInProof_77 : ℕ → ℕ → ℕ),
    ConeNumberFieldCondition_5 naturalInProof_55 → ConeNumberFieldCondition_17 F₁ → ConeNumberFieldCondition_12 F₂ →
    ConeNumberFieldCondition_19 F₃ → ConeNumberFieldCondition_13 c₀ F₄ → ConeNumberFieldCondition_10 naturalInProof_67 →
    ConeNumberFieldCondition_18 naturalInProof_61 → ConePrimeCondition_6 → ConeNumberFieldCondition_14 naturalInProof_64 → ConeNumberFieldCondition_15 naturalInProof_77 →
    ConeNumberFieldCondition_7 →
    ConeNumberFieldCondition_4 (fun n => 2 * (n + 1))
      (fun N _ a a' => maxInProof_49 naturalInProof_55 F₁ F₂ F₃ c₀ F₄ naturalInProof_61 naturalInProof_64 naturalInProof_67 naturalInProof_77 N a a')

end Arithmetic.AbelianHeights
