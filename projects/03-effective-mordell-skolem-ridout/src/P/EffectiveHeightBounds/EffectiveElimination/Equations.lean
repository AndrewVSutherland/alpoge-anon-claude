module
public import P.EffectiveHeightBounds.PrimrecPolynomials.OthersZip
public import P.EffectiveHeightBounds.EffectiveElimination.ArithmeticAbelianHeightsCondition

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open MvPolynomial

def mvPolynomialInProof_262 {n : ℕ} (lam : Fin n → ℤ) :
    MvPolynomial (Fin (n + 1)) ℤ →ₐ[ℤ] MvPolynomial (Fin n) ℤ :=
  aeval (Fin.lastCases (∑ l, C (lam l) * X l) X)

structure MvPolynomialOthersDegreeOfListData (n : ℕ) where
  mvPolynomialInProof_60 : Fin n → ℤ
  others : Finset (Fin n)
  degree : ℕ
  leading : MvPolynomial (Fin (n + 1)) ℤ
  remainder : MvPolynomial (Fin (n + 1)) ℤ
  denominator : MvPolynomial (Fin (n + 1)) ℤ
  aevalDistinct_3 : Fin n → MvPolynomial (Fin (n + 1)) ℤ
  discriminant : MvPolynomial (Fin (n + 1)) ℤ
  gcdAInProof : MvPolynomial (Fin (n + 1)) ℤ
  gcdBGcdA : MvPolynomial (Fin (n + 1)) ℤ

namespace MvPolynomialOthersDegreeOfListData

variable {n : ℕ} (s : MvPolynomialOthersDegreeOfListData n)

def LastOthersCondition (v : Fin (n + 1)) : Prop := v ≠ Fin.last n ∧ ∀ x ∈ s.others, v ≠ x.castSucc

def OthersCastSuccCondition (v : Fin (n + 1)) : Prop := ∀ x ∈ s.others, v ≠ x.castSucc

def mvPolynomialInProof_165 : MvPolynomial (Fin (n + 1)) ℤ :=
  s.leading * X (Fin.last n) ^ s.degree + s.remainder

def mvPolynomialInProof_270 (x : Fin n) : MvPolynomial (Fin (n + 1)) ℤ :=
  s.denominator * X x.castSucc - s.aevalDistinct_3 x

def equations : Set (MvPolynomial (Fin (n + 1)) ℤ) :=
  insert s.mvPolynomialInProof_165 (s.mvPolynomialInProof_270 '' s.others)

def SubfieldWittVectorCondition : Prop :=
  0 < s.degree ∧ (∀ v ∈ s.leading.vars, s.LastOthersCondition v) ∧
    (∀ v ∈ s.remainder.vars, s.OthersCastSuccCondition v) ∧ s.remainder.degreeOf (Fin.last n) < s.degree ∧
    (∀ v ∈ s.denominator.vars, s.LastOthersCondition v) ∧
    (∀ x ∈ s.others, ∀ v ∈ (s.aevalDistinct_3 x).vars, s.OthersCastSuccCondition v) ∧
    (∀ v ∈ s.discriminant.vars, s.LastOthersCondition v) ∧
    s.gcdAInProof * s.mvPolynomialInProof_165 +
      s.gcdBGcdA * pderiv (Fin.last n) s.mvPolynomialInProof_165 = s.discriminant

def DepTauCardDepData (P : Ideal (MvPolynomial (Fin n) ℤ)) : Prop :=
  s.SubfieldWittVectorCondition ∧ mvPolynomialInProof_262 s.mvPolynomialInProof_60 s.mvPolynomialInProof_165 ∈ P ∧
    (∀ x ∈ s.others, mvPolynomialInProof_262 s.mvPolynomialInProof_60 (s.mvPolynomialInProof_270 x) ∈ P) ∧
    mvPolynomialInProof_262 s.mvPolynomialInProof_60 s.leading ∉ P ∧ mvPolynomialInProof_262 s.mvPolynomialInProof_60 s.denominator ∉ P ∧
    mvPolynomialInProof_262 s.mvPolynomialInProof_60 s.discriminant ∉ P ∧
    ∀ f : MvPolynomial (Fin (n + 1)) ℤ, (∀ v ∈ f.vars, s.OthersCastSuccCondition v) →
      f.degreeOf (Fin.last n) < s.degree → mvPolynomialInProof_262 s.mvPolynomialInProof_60 f ∈ P → f = 0

def LeadingDenominatorCondition (Δ : MvPolynomial (Fin (n + 1)) ℤ) (ρ coreInProof_3 : List (MvPolynomial (Fin n) ℤ)) :
    Prop :=
  s.SubfieldWittVectorCondition ∧ s.leading ∣ Δ ∧ s.denominator ∣ Δ ∧ s.discriminant ∣ Δ ∧
    pderiv (Fin.last n) s.mvPolynomialInProof_165 * s.denominator ^ s.others.card ∣ Δ ∧
    (∀ f ∈ ρ, Δ * rename Fin.castSucc f ∈ Ideal.span s.equations) ∧
    (∃ N : ℕ, ∀ e ∈ s.equations,
      mvPolynomialInProof_262 s.mvPolynomialInProof_60 Δ ^ N * mvPolynomialInProof_262 s.mvPolynomialInProof_60 e ^ N ∈ Ideal.ofList (ρ ++ coreInProof_3)) ∧
    mvPolynomialInProof_262 s.mvPolynomialInProof_60 Δ ∉ Ideal.ofList (ρ ++ coreInProof_3)

end MvPolynomialOthersDegreeOfListData

def MvPolynomialAevalIdentityCondition : Prop :=
  AevalIdentityCondition_4 →
    (∀ (n : ℕ) (f : MvPolynomial (Fin n) ℤ), ∃ c : othersInProof_2, c.aevalIdentity_20 n = f ∧
      ∀ t ∈ c, ∃ m ∈ f.support, ∀ i : Fin n, t.1.getD i 0 = m i) ∧
    ∀ (n : ℕ) (l : List othersInProof_2) (f : MvPolynomial (Fin n) ℤ),
      f ∈ Ideal.ofList (l.map (othersInProof_2.aevalIdentity_20 n)) →
      ∃ cs : List othersInProof_2, cs.length = l.length ∧ (othersInProof_2.foldrInProof (cs.zip l)).aevalIdentity_20 n = f

def IsNoetherianRingIdealCondition : Prop :=
  ∀ (R : Type) [CommRing R] [IsNoetherianRing R] (I P : Ideal R), P ∈ I.minimalPrimes →
    ∃ σ ∉ P, ∀ f ∈ P, ∃ N : ℕ, (σ * f) ^ N ∈ I

def IdealMvPolynomialCondition_42 : Prop :=
  ∀ (n : ℕ) (I : Ideal (MvPolynomial (Fin n) ℤ)), (∀ c : ℤ, C c ∈ I → c = 0) →
    ∃ P ∈ I.minimalPrimes, ∀ c : ℤ, C c ∈ P → c = 0

def CharZeroLamCondition_3 : Prop :=
  ∀ (L : Type) [Field L] [CharZero L] (n : ℕ) (x : Fin n → L),
    ∃ (S : Finset (Fin n)) (lam : Fin n → ℤ), AlgebraicIndependent ℤ (fun i : S => x i) ∧
      IsAlgebraic (IntermediateField.adjoin ℚ (x '' S)) (∑ i, (lam i : L) * x i) ∧
      ∀ i, x i ∈ IntermediateField.adjoin (IntermediateField.adjoin ℚ (x '' S))
        {∑ i, (lam i : L) * x i}

def IsDomainCharZeroCondition_6 : Prop :=
  ∀ (A L : Type) [CommRing A] [IsDomain A] [CharZero A] [Field L] [Algebra A L],
    Function.Injective (algebraMap A L) → ∀ w : L, IsAlgebraic A w → ∀ (k : ℕ) (z : Fin k → L),
    (∀ i, z i ∈ Subfield.closure (Set.range (algebraMap A L) ∪ {w})) →
    ∃ g : Polynomial A, 0 < g.natDegree ∧ Polynomial.aeval w g = 0 ∧
      (∀ r : Polynomial A, Polynomial.aeval w r = 0 → r.natDegree < g.natDegree → r = 0) ∧
      ∃ (δ : A) (h : Fin k → Polynomial A), δ ≠ 0 ∧
        (∀ i, algebraMap A L δ * z i = Polynomial.aeval w (h i)) ∧
        ∃ (D : A) (U B : Polynomial A), D ≠ 0 ∧
          U * g + B * Polynomial.derivative g = Polynomial.C D

def IdealMvPolynomialCondition_88 : Prop :=
  ∀ (n : ℕ) (P : Ideal (MvPolynomial (Fin n) ℤ)), P.IsPrime → (∀ c : ℤ, C c ∈ P → c = 0) →
    ∃ s : MvPolynomialOthersDegreeOfListData n, s.DepTauCardDepData P

def OfListCondition_2 : Prop :=
  CharZeroLamCondition_3 → IsDomainCharZeroCondition_6 → IdealMvPolynomialCondition_88

def IdealMvPolynomialCondition_104 : Prop :=
  ∀ (n : ℕ) (P : Ideal (MvPolynomial (Fin n) ℤ)) (s : MvPolynomialOthersDegreeOfListData n), s.DepTauCardDepData P →
    ∀ f ∈ P, ∃ k : ℕ, (s.leading * s.denominator) ^ k * rename Fin.castSucc f ∈
      Ideal.span s.equations

def OfListCondition_5 : Prop :=
  MvPolynomialVarsCondition_2 → MvPolynomialDegreeOfCondition → IdealMvPolynomialCondition_104

def CoreMvPolynomialCondition : Prop :=
  ∀ (n : ℕ) (ρ coreInProof_3 : List (MvPolynomial (Fin n) ℤ)),
    (∀ c : ℤ, C c ∈ Ideal.ofList (ρ ++ coreInProof_3) → c = 0) →
    ∃ (s : MvPolynomialOthersDegreeOfListData n) (Δ : MvPolynomial (Fin (n + 1)) ℤ), s.LeadingDenominatorCondition Δ ρ coreInProof_3

def OfListCondition_3 : Prop :=
  IsNoetherianRingIdealCondition → IdealMvPolynomialCondition_42 → IdealMvPolynomialCondition_88 → IdealMvPolynomialCondition_104 →
    CoreMvPolynomialCondition

def CoreIdealCondition : Prop :=
  ∀ (n : ℕ) (ρ coreInProof_3 : List othersInProof_2),
    (∀ c : ℤ, C c ∈ Ideal.ofList ((ρ ++ coreInProof_3).map (othersInProof_2.aevalIdentity_20 n)) → c = 0) →
    ∃ s : OthersDegreeLeadingOthersData, s.check n ρ coreInProof_3 = true ∧
      (s.deltaInProof n).aevalIdentity_20 n ∉ Ideal.ofList ((ρ ++ coreInProof_3).map (othersInProof_2.aevalIdentity_20 n))

def OfListCondition_4 : Prop :=
  AevalIdentityCondition_4 → MvPolynomialAevalIdentityCondition → CoreMvPolynomialCondition → CoreIdealCondition

def OfListCondition : Prop :=
  AevalIdentityCondition_4 → MvPolynomialAevalIdentityCondition → CoreIdealCondition → DeltaFoldrCondition

end Arithmetic.AbelianHeights
