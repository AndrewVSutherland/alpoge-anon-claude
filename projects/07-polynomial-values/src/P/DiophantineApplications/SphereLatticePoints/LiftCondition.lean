module
public import P.DiophantineApplications.SphereLatticePoints.FactorialCardConditionCondition
public import P.DiophantineApplications.SphereLatticePoints.ArithmeticCondition2
public import P.DiophantineApplications.SphereLatticePoints.GraphRelationIdeal

@[expose] public section

noncomputable section
namespace Arithmetic.IntegerPointCounting.OrderLinearOrderCondition
open MvPolynomial Arithmetic.V.EffectiveForm Corollaries.ModelValuationSubringFieldAdjoinData Arithmetic.IntegerPointCounting.FramesImpl Arithmetic.IntegerPointCounting.TopIntSmulSubData

def memMap : Fin 3 → Fin 2 → Fin 3 := ![![1, 2], ![0, 2], ![0, 1]]

def mvPolynomialInProof_208 : Fin 3 → Fin 3 → Fin 2 ⊕ Fin 10 :=
  ![![.inr 0, .inl 0, .inl 1], ![.inl 0, .inr 0, .inl 1], ![.inl 0, .inl 1, .inr 0]]

def mvPolynomialInProof_239 (c : Fin 3) : Fin 10 → MvPolynomial (Fin 4 ⊕ (Fin 2 ⊕ Fin 10)) ℤ :=
  let y : Fin 3 → MvPolynomial (Fin 4 ⊕ (Fin 2 ⊕ Fin 10)) ℤ := fun i => X (.inr (mvPolynomialInProof_208 c i))
  let w : Fin 10 → MvPolynomial (Fin 4 ⊕ (Fin 2 ⊕ Fin 10)) ℤ := fun k => X (.inr (.inr k))
  let z : Fin 4 → MvPolynomial (Fin 4 ⊕ (Fin 2 ⊕ Fin 10)) ℤ := fun j => X (.inl j)
  ![y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 - z 0,
    w 1 - y 0 + z 1, w 2 - y 1 + z 2, w 3 - y 2 + z 3,
    w 4 - y 0 - 1, w 5 - y 1 - 1, w 6 - y 2 - 1,
    w 7 - y 0 + z 1 - 1, w 8 - y 1 + z 2 - 1, w 9 - y 2 + z 3 - 1]

def arithmeticInProof_106 (m : ℕ) (x₀ : Fin 3 → ℤ) : Fin 4 → ℚ := ![(m : ℚ), x₀ 0, x₀ 1, x₀ 2]

def elimMemMap (c : Fin 3) (x x₀ : Fin 3 → ℤ) : Fin 2 ⊕ Fin 10 → ℤ :=
  Sum.elim (fun a => x (memMap c a))
    ![x c, x 0 - x₀ 0, x 1 - x₀ 1, x 2 - x₀ 2, x 0 + 1, x 1 + 1, x 2 + 1,
      x 0 - x₀ 0 + 1, x 1 - x₀ 1 + 1, x 2 - x₀ 2 + 1]

def EndConditionMvPolynomialCondition_2 : Prop := ∀ (c : Fin 3) (m : ℕ) (x x₀ : Fin 3 → ℤ), arithmeticInProof_14 x = m → x c ≠ 0 →
  ∃ v, EndCondition (mvPolynomialInProof_239 c) (arithmeticInProof_106 m x₀) (fun l => (elimMemMap c x x₀ l : ℚ)) v

def EndConditionMvPolynomialCondition : Prop := ∀ (c : Fin 3) (m : ℕ) (x x₀ : Fin 3 → ℤ) (ρ : ℝ), 0 < m → 1 ≤ ρ → arithmeticInProof_14 x = m →
  univGcd x = 1 → (∀ i, |x i| ≤ |x c|) → (∀ i, |((x i - x₀ i : ℤ) : ℝ)| ≤ ρ) →
    ∀ v, EndCondition (mvPolynomialInProof_239 c) (arithmeticInProof_106 m x₀) (fun l => (elimMemMap c x x₀ l : ℚ)) v →
      ∃ (I : Fin 2 → Fin 2 ⊕ Fin 10) (b : Nat.Primes → Fin 2 → Fin 2 ⊕ Fin 10),
        matrixDet_3 (fun l => (elimMemMap c x x₀ l : ℚ)) v I ≠ 0 ∧
        (∀ q, matrixDet_3 (fun l => (elimMemMap c x x₀ l : ℚ)) v (b q) ≠ 0) ∧
        Real.log m / 2 - 2 * Real.log ρ - 1 ≤ logMatrixDet (arithmeticInProof_106 m x₀) (fun l => (elimMemMap c x x₀ l : ℚ)) v I b

def MvPolynomialMvPolynomialCondition_9 : Prop := ∀ (c : Fin 3) (m : ℕ) (x₀ : Fin 3 → ℤ) (H : MvPolynomial (Fin 2) ℚ)
  (y : Fin (2 + 10) → ℤ), ¬ NatDegreeEvalCondition (idealMvPolynomial_14 (mvPolynomialInProof_239 c) (arithmeticInProof_106 m x₀) H) y

def MvPolynomialRingKrullDimCondition : Prop := ∀ (c : Fin 3) (m : ℕ) (x₀ : Fin 3 → ℤ) (H : MvPolynomial (Fin 2) ℚ), H ≠ 0 →
  ringKrullDim (MvPolynomial (Fin (2 + 10)) ℚ ⧸ Ideal.span (idealMvPolynomial_14 (mvPolynomialInProof_239 c) (arithmeticInProof_106 m x₀) H)) ≤ 1

def minInProof_8 (δ : ℝ) : ℕ := ⌈40 / min δ (1 / 4)⌉₊ + 40

def expMin (G : ℕ → ℕ) (δ : ℝ) : ℕ :=
  ⌈Real.exp ((4 + 4 * G (minInProof_8 δ + 1)) / min δ (1 / 4))⌉₊ +
    ⌈((6 * G (G (minInProof_8 δ) + minInProof_8 δ) + 6 : ℕ) : ℝ) ^ (2 / δ)⌉₊

def ValuationConditionExpMinCondition : Prop := ∀ G : ℕ → ℕ, ValuationCondition G → CorollariesCondition_4 G → MvPolynomialTotalDegreeCondition_16 G → MvPolynomialCardCondition_19 → EndConditionMvPolynomialCondition_2 →
  EndConditionMvPolynomialCondition → MvPolynomialMvPolynomialCondition_9 → MvPolynomialRingKrullDimCondition → CardCondition_47 (expMin G)

def LiftExpMinCondition : Prop := ∀ G G' : ℕ → ℕ, Lift G G' → ∀ n : ℕ, ⌈factorialInProof_91 (expMin G) (1 / (n + 1))⌉₊ ≤ G' n

def CardConditionCondition_33 : Prop := ∀ K K' : ℕ → ℕ, (∀ n, K n ≤ K' n) → CardCondition_40 K → CardCondition_40 K'

def LiftCondition_240 : Prop := ∀ G G' : ℕ → ℕ, Lift G G' → CorollariesCondition_4 G → MvPolynomialTotalDegreeCondition_16 G → CardCondition_40 G'

theorem liftCondition_178 (divisors : Pair.DivisorsCardCondition_2) (measurableSetLeVolume : IteratedPreimageCondition) (jumpGt : CardConditionFactorialCondition_3)
    (relativeInequalityAt : FactorialCardConditionCondition) (count : MvPolynomialCardCondition_19) (vertical : EndConditionMvPolynomialCondition_2) (score : EndConditionMvPolynomialCondition)
    (fieldEqCorollaries : MvPolynomialMvPolynomialCondition_9) (isIntegralEqMul : MvPolynomialRingKrullDimCondition) (mvPolynomialLeFinrank : ValuationConditionExpMinCondition) (le : LiftExpMinCondition)
    (mono : CardConditionCondition_33) : LiftCondition_240 := fun G G' lift fibre aevalEqAlgebraMap =>
  mono _ G' (le G G' lift) (cardConditionGtFactorial divisors measurableSetLeVolume (expMin G)
    (mvPolynomialLeFinrank G lift.1 fibre aevalEqAlgebraMap count vertical score fieldEqCorollaries isIntegralEqMul) jumpGt relativeInequalityAt)

end Arithmetic.IntegerPointCounting.OrderLinearOrderCondition
