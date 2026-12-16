import Mathlib
import P.EllipticTranscendence.IsogenyEstimates.RatFuncDenom
import P.EllipticTranscendence.IsogenyEstimates.TaylorExpansion
import P.EllipticTranscendence.IsogenyEstimates.AddValuationWithTop

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimates.E

open MvPolynomial IsogenyEstimates.G

noncomputable section

def finitePlaceEqFinrank {n : ℕ} (j : Fin n) : Finset (Fin n) := Finset.univ.filter fun i => i ≤ j

def univFilter_8 {n : ℕ} (z : ℕ) : Finset (Fin n) := Finset.univ.filter fun i => z ≤ i.val

def univFilter_4 (z : ℕ) : Finset (Fin 10) := Finset.univ.filter fun i => i.val < z

def relInProof_2 (z : ℕ) : Set (Fin 10) := {i | i.val < z}

def matrixZMod (δ : ℕ) : ℕ := δ ^ 10

@[irreducible] def AddSubmonoidIsFormCondition (δ : ℕ) : ℕ := δ ^ 20000

def relInProof (δ : ℕ) : ℕ := δ ^ 28

def relInProof_6 (δ : ℕ) : ℕ := δ ^ 27

def matrixZMod_7 (δ : ℕ) : ℕ := 11 ^ 10 * matrixZMod δ

def VarsCoeffCondition {R : Type*} [CommSemiring R] {n : ℕ} (j : Fin n) (m : MvPolynomial (Fin n) R) : Prop :=
  m.vars ⊆ finitePlaceEqFinrank j ∧ m.coeff (Finsupp.single j m.totalDegree) ≠ 0

def TotalDegreeCondition_2 {R : Type*} [CommSemiring R] {n : ℕ} (j : Fin n) (m : MvPolynomial (Fin n) R) : Prop :=
  VarsCoeffCondition j m ∧ 0 < m.totalDegree

def mvPolynomialDvdAeval {n : ℕ} (j : Fin n) (c : Fin n → ℕ) : Fin n → MvPolynomial (Fin n) ℤ :=
  fun i => if i < j then X i + C (c i : ℤ) * X j else X i

def mvPolynomialInProof_72 {n : ℕ} (j : Fin n) (c : Fin n → ℕ) : Fin n → MvPolynomial (Fin n) ℤ :=
  fun i => if i < j then X i - C (c i : ℤ) * X j else X i

def appendInProof {F : Type*} (y q : Fin 5 → F) : Fin 10 → F := Fin.append y q

def ConstVarSaturationData (z δ : ℕ) (m : Fin 10 → MvPolynomial (Fin 10) ℤ) : Prop :=
  ∀ j : Fin 10, z ≤ j.val → TotalDegreeCondition_2 j (m j) ∧ (m j).totalDegree ≤ δ ∧ l1InProof_2 (m j) ≤ 2 ^ (δ ^ 2)

def LamIsHomogeneousCondition (δ : ℕ) (lam mu : Fin 10 → MvPolynomial (Fin 10) ℤ) : Prop :=
  (∀ i, (lam i).IsHomogeneous 1 ∧ l1InProof_2 (lam i) ≤ 2 ^ (δ ^ 2)) ∧
    (∀ i, (mu i).IsHomogeneous 1 ∧ l1InProof_2 (mu i) ≤ 2 ^ (δ ^ 2)) ∧
    (∀ i, bind₁ lam (mu i) = X i) ∧ (∀ i, bind₁ mu (lam i) = X i)

def LamAevalCondition {F : Type*} [Field F] (x : Fin 10 → F) (z δ : ℕ) (ξ : Fin 10 → F)
    (lam mu m : Fin 10 → MvPolynomial (Fin 10) ℤ) : Prop :=
  z ≤ 10 ∧ LamIsHomogeneousCondition δ lam mu ∧ (∀ i, aeval ξ (lam i) = x i) ∧ ConstVarSaturationData z δ m ∧
    ∀ j : Fin 10, z ≤ j.val → aeval ξ (m j) = 0 ∧ aeval ξ (pderiv j (m j)) ≠ 0

def FilterCondition {F : Type*} [Field F] (z δ : ℕ) (ξ : Fin 10 → F) : Prop :=
  ∀ G : MvPolynomial (Fin 10) ℤ, G ≠ 0 → G.vars ⊆ univFilter_4 z → EncArrTopEncData G (AddSubmonoidIsFormCondition δ) → aeval ξ G ≠ 0

section PrimeWittVectorCondition

variable {FractionRingMvPolynomialCarrier : Type*} [Field FractionRingMvPolynomialCarrier] [CharZero FractionRingMvPolynomialCarrier]

def subalgebraInProof_75 (z : ℕ) (η : Fin 10 → FractionRingMvPolynomialCarrier) : Subalgebra ℚ FractionRingMvPolynomialCarrier := Algebra.adjoin ℚ (η '' relInProof_2 z)

def intermediateFieldInProof_28 (z : ℕ) (η : Fin 10 → FractionRingMvPolynomialCarrier) : IntermediateField ℚ FractionRingMvPolynomialCarrier :=
  IntermediateField.adjoin ℚ (η '' relInProof_2 z)

def intermediateFieldInProof_26 (z : ℕ) (η : Fin 10 → FractionRingMvPolynomialCarrier) : IntermediateField ℚ FractionRingMvPolynomialCarrier :=
  IntermediateField.adjoin ℚ (η '' {i | i.val + 1 < z})

def aevalLam (lam : Fin 10 → MvPolynomial (Fin 10) ℤ) (η : Fin 10 → FractionRingMvPolynomialCarrier) : Fin 5 → FractionRingMvPolynomialCarrier :=
  fun i => aeval η (lam (Fin.castAdd 5 i))

def aevalLam_2 (lam : Fin 10 → MvPolynomial (Fin 10) ℤ) (η : Fin 10 → FractionRingMvPolynomialCarrier) : Fin 5 → FractionRingMvPolynomialCarrier :=
  fun i => aeval η (lam (Fin.natAdd 5 i))

def aevalLamLam (lam : Fin 10 → MvPolynomial (Fin 10) ℤ) (η : Fin 10 → FractionRingMvPolynomialCarrier) : FractionRingMvPolynomialCarrier :=
  aevalLam_2 lam η 0 - aevalLam lam η 0

def IntermediateFieldAdjoinCondition_8 {F : Type*} [Field F] [CharZero F] (z δ : ℕ) (ξ : Fin 10 → F)
    (m : Fin 10 → MvPolynomial (Fin 10) ℤ) (η : Fin 10 → FractionRingMvPolynomialCarrier) : Prop :=
  IntermediateField.adjoin ℚ (Set.range η) = ⊤ ∧
    AlgebraicIndependent ℚ (fun i : {i : Fin 10 // i.val < z} => η i.1) ∧
    (∀ i, IsIntegral (subalgebraInProof_75 z η) (η i)) ∧
    (∀ j : Fin 10, z ≤ j.val → aeval η (m j) = 0) ∧
    FiniteDimensional (intermediateFieldInProof_28 z η) FractionRingMvPolynomialCarrier ∧ Module.finrank (intermediateFieldInProof_28 z η) FractionRingMvPolynomialCarrier ≤ matrixZMod δ ∧
    ∀ G : MvPolynomial (Fin 10) ℚ, aeval η G = 0 → aeval ξ G = 0

def DetIdentityCondition (z : ℕ) (η : Fin 10 → FractionRingMvPolynomialCarrier) (d : Derivation ℚ FractionRingMvPolynomialCarrier FractionRingMvPolynomialCarrier) (i : Fin 10) : Prop :=
  ∀ j : Fin 10, j.val < z → d (η j) = if j = i then 1 else 0

def mvPolynomialInProof_54 (z : ℕ) (m : Fin 10 → MvPolynomial (Fin 10) ℤ) : MvPolynomial (Fin 10) ℤ :=
  ∏ j ∈ univFilter_8 z, pderiv j (m j)

def mvPolynomialEqDet (z : ℕ) (lam m : Fin 10 → MvPolynomial (Fin 10) ℤ) (η : Fin 10 → FractionRingMvPolynomialCarrier) : FractionRingMvPolynomialCarrier :=
  aeval η (mvPolynomialInProof_54 z m) * aeval (aevalLam lam η) (HasDerivAtCondition_2 ℤ) * aeval (aevalLam_2 lam η) (HasDerivAtCondition_2 ℤ)

def frameInProof (z δ : ℕ) (lam m : Fin 10 → MvPolynomial (Fin 10) ℤ) (η : Fin 10 → FractionRingMvPolynomialCarrier) (k : ℕ) : Set FractionRingMvPolynomialCarrier :=
  {φ | ∃ G : MvPolynomial (Fin 10) ℚ, G.totalDegree ≤ 30 * δ * k ∧ φ = aeval η G / mvPolynomialEqDet z lam m η ^ k}

end PrimeWittVectorCondition

def mvPolynomialInProof_74 (i : Fin 5) : MvPolynomial (Fin 10) ℤ := X (Fin.castAdd 5 i)

def mvPolynomialInProof_173 (i : Fin 5) : MvPolynomial (Fin 10) ℤ := X (Fin.natAdd 5 i)

def mvPolynomialInProof_156 (μ : ℕ) (i : Fin 5) : MvPolynomial (Fin 10) ℤ :=
  (μ.factorial : MvPolynomial (Fin 10) ℤ) * mvPolynomialInProof_173 i -
    ∑ j ∈ Finset.range (μ + 1), ((μ.factorial / j.factorial : ℕ) : MvPolynomial (Fin 10) ℤ) *
      bind₁ mvPolynomialInProof_74 ((D ℤ)^[j] (X i)) * (mvPolynomialInProof_173 0 - mvPolynomialInProof_74 0) ^ j

def MvPolynomialVarsCondition : Prop :=
  ∀ (n : ℕ) (j : Fin n) (G : MvPolynomial (Fin n) ℤ), G ≠ 0 → G.vars ⊆ finitePlaceEqFinrank j →
    ∀ (L : Type) [Field L] [CharZero L] (analyticAtInProof : L) (l1 : Fin n → L),
      (analyticAtInProof ≠ 0 ∨ ∃ i, i < j ∧ l1 i ≠ 0) →
        ∃ c : Fin n → ℕ, (∀ i, c i ≤ G.totalDegree + 1) ∧ (∀ i, j ≤ i → c i = 0) ∧
          analyticAtInProof + ∑ i ∈ Finset.univ.filter (fun i => i < j), l1 i * (c i : L) ≠ 0 ∧
          VarsCoeffCondition j (bind₁ (mvPolynomialDvdAeval j c) G)

def MvPolynomialBindCondition : Prop :=
  ∀ (n : ℕ) (j : Fin n) (c : Fin n → ℕ) (b : ℕ), (∀ i, c i ≤ b) → ∀ H : MvPolynomial (Fin n) ℤ,
    (bind₁ (mvPolynomialDvdAeval j c) H).totalDegree = H.totalDegree ∧
    (bind₁ (mvPolynomialInProof_72 j c) H).totalDegree = H.totalDegree ∧
    l1InProof_2 (bind₁ (mvPolynomialDvdAeval j c) H) ≤ l1InProof_2 H * (b + 1) ^ H.totalDegree ∧
    l1InProof_2 (bind₁ (mvPolynomialInProof_72 j c) H) ≤ l1InProof_2 H * (b + 1) ^ H.totalDegree ∧
    bind₁ (mvPolynomialDvdAeval j c) (bind₁ (mvPolynomialInProof_72 j c) H) = H ∧
    bind₁ (mvPolynomialInProof_72 j c) (bind₁ (mvPolynomialDvdAeval j c) H) = H ∧
    ∀ j' : Fin n, j < j' →
      (VarsCoeffCondition j' H → VarsCoeffCondition j' (bind₁ (mvPolynomialDvdAeval j c) H)) ∧
        pderiv j' (bind₁ (mvPolynomialDvdAeval j c) H) = bind₁ (mvPolynomialDvdAeval j c) (pderiv j' H)

def AlgebraicNumbersCondition : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (x : Fin 10 → F) (K : ℕ), 1024 ≤ K →
    ∃ z δ : ℕ, K ≤ δ ∧ δ ≤ K ^ (50000 ^ 10) ∧
      ∃ (ξ : Fin 10 → F) (lam mu m : Fin 10 → MvPolynomial (Fin 10) ℤ),
        LamAevalCondition x z δ ξ lam mu m ∧ FilterCondition z δ ξ ∧
          (∀ j : Fin 10, z ≤ j.val → l1InProof_2 (m j) ≤ 2 ^ δ) ∧
          ∀ i, l1InProof_2 (lam i) ≤ 2 ^ δ ∧ l1InProof_2 (mu i) ≤ 2 ^ δ

def CharZeroLamCondition_6 : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (x : Fin 10 → F) (z δ : ℕ) (ξ : Fin 10 → F)
    (lam mu m : Fin 10 → MvPolynomial (Fin 10) ℤ), 1024 ≤ δ → LamAevalCondition x z δ ξ lam mu m →
      ∃ (FractionRingMvPolynomialCarrier : Type) (_ : Field FractionRingMvPolynomialCarrier) (_ : CharZero FractionRingMvPolynomialCarrier) (η : Fin 10 → FractionRingMvPolynomialCarrier), IntermediateFieldAdjoinCondition_8 z δ ξ m η

def CharZeroMvPolynomialCondition_38 : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (FractionRingMvPolynomialCarrier : Type) [Field FractionRingMvPolynomialCarrier] [CharZero FractionRingMvPolynomialCarrier] (z δ : ℕ)
    (ξ : Fin 10 → F) (m : Fin 10 → MvPolynomial (Fin 10) ℤ) (η : Fin 10 → FractionRingMvPolynomialCarrier)
    (j : Fin 10) (c : Fin 10 → ℕ), j.val < z → IntermediateFieldAdjoinCondition_8 z δ ξ m η →
      IntermediateFieldAdjoinCondition_8 z δ (fun i => aeval ξ (mvPolynomialInProof_72 j c i)) (fun i => bind₁ (mvPolynomialDvdAeval j c) (m i))
        (fun i => aeval η (mvPolynomialInProof_72 j c i))

def RelPolynomialCondition : Prop :=
  ∀ (n z0 T' ω D0Impl : ℕ) (Rel : Fin n → Polynomial (MvPolynomial (Fin n) ℚ)) (I : Type) [Fintype I]
    (Ψ : I → MvPolynomial (Fin n) ℚ),
    (∀ j : Fin n, z0 ≤ j.val → TotalDegreeCondition_2 j ((Rel j).coeff 0)) →
    (∀ j : Fin n, z0 ≤ j.val → ∀ i, 1 ≤ i → ((Rel j).coeff i).totalDegree ≤ ω * i) →
    (∀ ι, (Ψ ι).totalDegree ≤ D0Impl) →
    T' * (∏ j ∈ univFilter_8 (n := n) z0, ((Rel j).coeff 0).totalDegree) * (D0Impl + ω * T' + 1) ^ z0 <
      Fintype.card I →
    ∃ v : I → ℚ, v ≠ 0 ∧ ∃ A : Fin n → Polynomial (MvPolynomial (Fin n) ℚ),
      (∀ j i, ((A j).coeff i).totalDegree ≤ D0Impl + ω * i) ∧
      ∀ i < T', (Polynomial.C (∑ ι, v ι • Ψ ι) - ∑ j ∈ univFilter_8 (n := n) z0, A j * Rel j).coeff i = 0

def RelPolynomialCondition_2 : Prop :=
  ∀ (n z0 T' ω D0Impl h : ℕ) (Rel : Fin n → Polynomial (MvPolynomial (Fin n) ℤ)) (I : Type) [Fintype I]
    (Ψ : I → MvPolynomial (Fin n) ℤ),
    (∀ j : Fin n, z0 ≤ j.val → TotalDegreeCondition_2 j ((Rel j).coeff 0)) →
    (∀ j : Fin n, z0 ≤ j.val → ∀ i, 1 ≤ i → ((Rel j).coeff i).totalDegree ≤ ω * i) →
    (∀ ι, (Ψ ι).totalDegree ≤ D0Impl) →
    (∀ ι, l1InProof_2 (Ψ ι) ≤ 2 ^ h) →
    (∀ j : Fin n, z0 ≤ j.val → ∑ i ∈ (Rel j).support, l1InProof_2 ((Rel j).coeff i) ≤ 2 ^ h) →
    T' * (∏ j ∈ univFilter_8 (n := n) z0, ((Rel j).coeff 0).totalDegree) * (D0Impl + ω * T' + 1) ^ z0 <
      Fintype.card I →
    let ArithmeticSubmoduleMatrixCarrier := Fintype.card I + n * T' * (D0Impl + ω * T' + 1) ^ n
    ∃ v : I → ℤ, v ≠ 0 ∧ (∀ ι, |v ι| ≤ 2 ^ (ArithmeticSubmoduleMatrixCarrier * (2 * h + ArithmeticSubmoduleMatrixCarrier))) ∧
      ∃ A : Fin n → Polynomial (MvPolynomial (Fin n) ℤ),
        (∀ j i, ((A j).coeff i).totalDegree ≤ D0Impl + ω * i) ∧
        (∀ j i mon, |((A j).coeff i).coeff mon| ≤ 2 ^ (ArithmeticSubmoduleMatrixCarrier * (2 * h + ArithmeticSubmoduleMatrixCarrier))) ∧
        ∀ i < T', (Polynomial.C (∑ ι, v ι • Ψ ι) - ∑ j ∈ univFilter_8 (n := n) z0, A j * Rel j).coeff i = 0

@[irreducible] def matrixZMod_18 (z δ γ : ℕ) : ℕ := (matrixZMod_7 δ * γ + 1) ^ z * (matrixZMod_7 δ + 1) + 10 * (δ ^ 14 * γ + 1) ^ 10

@[irreducible] def OutEqCondition (z δ γ β : ℕ) : ℕ := 2 ^ (matrixZMod_18 z δ γ * (2 * (β * matrixZMod_7 δ) + matrixZMod_18 z δ γ))

def MvPolynomialTotalDegreeCondition_29 : Prop :=
  ∀ (z δ γ β : ℕ) (m : Fin 10 → MvPolynomial (Fin 10) ℤ) (u v : MvPolynomial (Fin 10) ℤ),
    z ≤ 10 → 1024 ≤ δ → 1 ≤ γ → 1 ≤ β → ConstVarSaturationData z δ m →
    u.totalDegree ≤ γ → v.totalDegree ≤ γ → l1InProof_2 u ≤ 2 ^ β → l1InProof_2 v ≤ 2 ^ β →
      ∃ b : Fin (matrixZMod_7 δ + 1) → MvPolynomial (Fin 10) ℤ, (∃ i, b i ≠ 0) ∧
        (∀ i, (b i).vars ⊆ univFilter_4 z ∧ (b i).totalDegree ≤ δ ^ 14 * γ ∧
          ∀ mon, |(b i).coeff mon| ≤ (OutEqCondition z δ γ β : ℤ)) ∧
        ∃ A : Fin 10 → MvPolynomial (Fin 10) ℤ, (∀ j, (A j).totalDegree ≤ δ ^ 14 * γ) ∧
          ∑ i : Fin (matrixZMod_7 δ + 1), b i * u ^ (matrixZMod_7 δ - i.val) * v ^ i.val = ∑ j ∈ univFilter_8 z, A j * m j

def CharZeroMvPolynomialCondition_24 : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (FractionRingMvPolynomialCarrier : Type) [Field FractionRingMvPolynomialCarrier] [CharZero FractionRingMvPolynomialCarrier] (z δ γ β : ℕ)
    (ξ : Fin 10 → F) (m : Fin 10 → MvPolynomial (Fin 10) ℤ) (η : Fin 10 → FractionRingMvPolynomialCarrier)
    (v : MvPolynomial (Fin 10) ℤ),
    z ≤ 10 → 1024 ≤ δ → 1 ≤ γ → 1 ≤ β → ConstVarSaturationData z δ m → IntermediateFieldAdjoinCondition_8 z δ ξ m η →
    v.totalDegree ≤ γ → l1InProof_2 v ≤ 2 ^ β → aeval η v ≠ 0 →
      ∃ b : Fin (matrixZMod_7 δ + 1) → MvPolynomial (Fin 10) ℤ, b 0 ≠ 0 ∧
        (∀ i, (b i).vars ⊆ univFilter_4 z ∧ (b i).totalDegree ≤ δ ^ 14 * γ ∧
          ∀ mon, |(b i).coeff mon| ≤ (OutEqCondition z δ γ β : ℤ)) ∧
        ∑ i : Fin (matrixZMod_7 δ + 1), aeval η (b i) * aeval η v ^ i.val = 0

def CharZeroMvPolynomialCondition_29 : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (FractionRingMvPolynomialCarrier : Type) [Field FractionRingMvPolynomialCarrier] [CharZero FractionRingMvPolynomialCarrier] (z δ γ : ℕ)
    (ξ : Fin 10 → F) (m : Fin 10 → MvPolynomial (Fin 10) ℤ) (η : Fin 10 → FractionRingMvPolynomialCarrier)
    (v : MvPolynomial (Fin 10) ℤ) (w : Fin 10), w.val + 1 = z →
    1024 ≤ δ → 1 ≤ γ → ConstVarSaturationData z δ m → IntermediateFieldAdjoinCondition_8 z δ ξ m η →
    v.totalDegree ≤ γ → aeval η v ≠ 0 →
    ∀ (nu : AddValuation FractionRingMvPolynomialCarrier (WithTop ℤ)) (π : FractionRingMvPolynomialCarrier), AlgebraMapCondition_10 (κ := intermediateFieldInProof_26 z η) (η w) nu π →
      nu (aeval η v) ≤ (((δ ^ 24 * γ : ℕ) : ℤ) : WithTop ℤ)

def CharZeroTranscendentalCondition_17 : Prop :=
  ∀ (κ K : Type) [Field κ] [CharZero κ] [Field K] [Algebra κ K] (s : K), Transcendental κ s →
    FiniteDimensional (IntermediateField.adjoin κ {s}) K →
    ∀ (v : AddValuation K (WithTop ℤ)) (π : K), AlgebraMapCondition_10 (κ := κ) s v π →
    ∀ p : Polynomial κ, Irreducible p → 0 < v (Polynomial.aeval s p) →
      v (Polynomial.aeval s p) ≤
        ((Module.finrank (IntermediateField.adjoin κ {s}) K : ℤ) : WithTop ℤ)

def CharZeroValuationConditionCondition : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (y q : Fin 5 → F), ValuationCondition y → ValuationCondition q → q 0 - y 0 ≠ 0 →
    ∀ (z δ : ℕ) (ξ : Fin 10 → F) (lam mu m : Fin 10 → MvPolynomial (Fin 10) ℤ),
    1024 ≤ δ → LamAevalCondition (appendInProof y q) z δ ξ lam mu m → FilterCondition z δ ξ →
    ∀ (FractionRingMvPolynomialCarrier : Type) [Field FractionRingMvPolynomialCarrier] [CharZero FractionRingMvPolynomialCarrier] (η : Fin 10 → FractionRingMvPolynomialCarrier), IntermediateFieldAdjoinCondition_8 z δ ξ m η →
      aeval (aevalLam lam η) (tendstoGtAtTop ℤ) = 0 ∧ aeval (aevalLam_2 lam η) (tendstoGtAtTop ℤ) = 0 ∧ aevalLamLam lam η ≠ 0 ∧
        aeval (aevalLam lam η) (HasDerivAtCondition_2 ℤ) ≠ 0 ∧ aeval (aevalLam_2 lam η) (HasDerivAtCondition_2 ℤ) ≠ 0 ∧ aeval η (mvPolynomialInProof_54 z m) ≠ 0

def CharZeroMvPolynomialCondition_25 : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (FractionRingMvPolynomialCarrier : Type) [Field FractionRingMvPolynomialCarrier] [CharZero FractionRingMvPolynomialCarrier] (z δ : ℕ)
    (ξ : Fin 10 → F) (m : Fin 10 → MvPolynomial (Fin 10) ℤ) (η : Fin 10 → FractionRingMvPolynomialCarrier),
    IntermediateFieldAdjoinCondition_8 z δ ξ m η → ∀ i : Fin 10, i.val < z → ∃! d : Derivation ℚ FractionRingMvPolynomialCarrier FractionRingMvPolynomialCarrier, DetIdentityCondition z η d i

def CharZeroMvPolynomialCondition_34 : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (FractionRingMvPolynomialCarrier : Type) [Field FractionRingMvPolynomialCarrier] [CharZero FractionRingMvPolynomialCarrier] (z δ : ℕ)
    (ξ : Fin 10 → F) (m : Fin 10 → MvPolynomial (Fin 10) ℤ) (η : Fin 10 → FractionRingMvPolynomialCarrier)
    (d : Derivation ℚ FractionRingMvPolynomialCarrier FractionRingMvPolynomialCarrier) (i : Fin 10),
    1 ≤ δ → ConstVarSaturationData z δ m → IntermediateFieldAdjoinCondition_8 z δ ξ m η → aeval η (mvPolynomialInProof_54 z m) ≠ 0 → i.val < z → DetIdentityCondition z η d i →
      ∀ j : Fin 10, ∃ G : MvPolynomial (Fin 10) ℚ, G.totalDegree ≤ 10 * δ ∧
        aeval η (mvPolynomialInProof_54 z m) * d (η j) = aeval η G

def CharZeroLamCondition_5 : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (FractionRingMvPolynomialCarrier : Type) [Field FractionRingMvPolynomialCarrier] [CharZero FractionRingMvPolynomialCarrier] (z δ : ℕ)
    (ξ : Fin 10 → F) (lam mu m : Fin 10 → MvPolynomial (Fin 10) ℤ) (η : Fin 10 → FractionRingMvPolynomialCarrier),
    1 ≤ δ → LamIsHomogeneousCondition δ lam mu → ConstVarSaturationData z δ m → IntermediateFieldAdjoinCondition_8 z δ ξ m η → mvPolynomialEqDet z lam m η ≠ 0 →
      (∀ k, (0 : FractionRingMvPolynomialCarrier) ∈ frameInProof z δ lam m η k ∧
        ∀ φ ψ, φ ∈ frameInProof z δ lam m η k → ψ ∈ frameInProof z δ lam m η k →
          φ + ψ ∈ frameInProof z δ lam m η k ∧ -φ ∈ frameInProof z δ lam m η k) ∧
      (∀ k k' φ ψ, φ ∈ frameInProof z δ lam m η k → ψ ∈ frameInProof z δ lam m η k' → φ * ψ ∈ frameInProof z δ lam m η (k + k')) ∧
      (∀ k k', k ≤ k' → frameInProof z δ lam m η k ⊆ frameInProof z δ lam m η k') ∧
      (∀ (d : Derivation ℚ FractionRingMvPolynomialCarrier FractionRingMvPolynomialCarrier) (i : Fin 10), i.val < z → DetIdentityCondition z η d i →
        ∀ k φ, φ ∈ frameInProof z δ lam m η k → d φ ∈ frameInProof z δ lam m η (k + 2))

def CharZeroLamCondition_2 : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (FractionRingMvPolynomialCarrier : Type) [Field FractionRingMvPolynomialCarrier] [CharZero FractionRingMvPolynomialCarrier] (z δ : ℕ)
    (ξ : Fin 10 → F) (lam mu m : Fin 10 → MvPolynomial (Fin 10) ℤ) (η : Fin 10 → FractionRingMvPolynomialCarrier) (w : Fin 10),
    w.val + 1 = z → 1024 ≤ δ → LamIsHomogeneousCondition δ lam mu → ConstVarSaturationData z δ m → IntermediateFieldAdjoinCondition_8 z δ ξ m η →
    mvPolynomialEqDet z lam m η ≠ 0 →
    ∀ (nu : AddValuation FractionRingMvPolynomialCarrier (WithTop ℤ)) (π : FractionRingMvPolynomialCarrier), AlgebraMapCondition_10 (κ := intermediateFieldInProof_26 z η) (η w) nu π →
      ∀ φ ∈ frameInProof z δ lam m η 20, φ ≠ 0 →
        ((-(relInProof_6 δ : ℤ) : ℤ) : WithTop ℤ) ≤ nu φ ∧ nu φ ≤ (((relInProof_6 δ : ℕ) : ℤ) : WithTop ℤ)

def NumberFieldLamCondition_5 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (y q : Fin 5 → F) (z δ : ℕ) (ξ : Fin 10 → F)
    (lam mu m : Fin 10 → MvPolynomial (Fin 10) ℤ) (FractionRingMvPolynomialCarrier : Type) [Field FractionRingMvPolynomialCarrier] [CharZero FractionRingMvPolynomialCarrier]
    (η : Fin 10 → FractionRingMvPolynomialCarrier) (d : Fin 10 → Derivation ℚ FractionRingMvPolynomialCarrier FractionRingMvPolynomialCarrier),
    1024 ≤ δ → LamAevalCondition (appendInProof y q) z δ ξ lam mu m → IntermediateFieldAdjoinCondition_8 z δ ξ m η →
    (∀ i : Fin 10, i.val < z → DetIdentityCondition z η (d i) i) →
    (∀ i : Fin 10, i.val < z → d i (aevalLam lam η 0) = 0) →
      affineHeightImpl (y 0) ≤ (AddSubmonoidIsFormCondition δ : ℝ)

end

end IsogenyEstimates.E
