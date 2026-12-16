import Mathlib
import P.EllipticTranscendence.DifferentialElimination.PowerSeriesDerivation
import P.EllipticTranscendence.IsogenyEstimates.AddValuationWithTop
import P.EllipticTranscendence.ModularGroupAction.OverLinearEquiv
import P.EllipticTranscendence.UnlikelyIntersections.SetTrdeg

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace UnlikelyIntersections.S

noncomputable section

def colIdentity {R : Type} [CommRing R] (p q : Fin 3 → R) : Fin 3 → R :=
  ![p 0 * q 1 - p 1 * q 0, 2 * (p 0 * q 2 - p 2 * q 0), p 1 * q 2 - p 2 * q 1]

def colIdentity_4 {R ι : Type} [CommRing R] (u v : ι → Fin 3 → R) : ι → Fin 3 → R :=
  fun i => colIdentity (u i) (v i)

def matrixInProof_491 {R : Type} [CommRing R] (p : Fin 3 → R) : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of fun j m => colIdentity p (Pi.single m 1) j

def omega {C K : Type} [Field C] [Field K] [CharZero K] [Algebra C K] (t l s r : K)
    (δ : Derivation C K K) : Fin 3 → K :=
  ![(δ t - IsogenyEstimates.a l * s * δ l) - (δ s + 2 * IsogenyEstimates.a l * r * s * δ l) / s * t +
      (-(δ r + (1 / 2 + IsogenyEstimates.a l * r ^ 2) * δ l) / s) * t ^ 2,
    (δ s + 2 * IsogenyEstimates.a l * r * s * δ l) / s - 2 * (-(δ r + (1 / 2 + IsogenyEstimates.a l * r ^ 2) * δ l) / s) * t,
    -(δ r + (1 / 2 + IsogenyEstimates.a l * r ^ 2) * δ l) / s]

def stdInProof_3 {C K ι : Type} [Field C] [Field K] [CharZero K] [Algebra C K] (t l s r : ι → K)
    (δ : Derivation C K K) : ι → Fin 3 → K :=
  fun i => omega (t i) (l i) (s i) (r i) δ

def submoduleInProof_358 (C : Type) {K ι : Type} [Field C] [Field K] [CharZero K] [Algebra C K]
    (t l s r : ι → K) : Submodule K (ι → Fin 3 → K) :=
  Submodule.span K (Set.range (stdInProof_3 (C := C) t l s r))

def supIdentity (C K ι : Type) [Field C] [Field K] [Algebra C K] : (ι → Fin 3 → C) →ₗ[C] (ι → Fin 3 → K) :=
  ((Algebra.linearMap C K).compLeft (Fin 3)).compLeft ι

def submoduleInProof_34 (C : Type) {K ι : Type} [Field C] [Field K] [CharZero K] [Algebra C K]
    (t l s r : ι → K) : Submodule C (ι → Fin 3 → C) :=
  ((submoduleInProof_358 C t l s r).restrictScalars C).comap (supIdentity C K ι)

def matrixInProof_454 {K : Type} [Field K] (t s r : K) : Matrix (Fin 3) (Fin 3) K :=
  !![1 / s, t / s, t ^ 2 / s;
     r / s, r * t / s + 1 / 2, r * t ^ 2 / s + t;
     r ^ 2 / s, r ^ 2 * t / s + r, r ^ 2 * t ^ 2 / s + 2 * r * t + s]

def matrixMulVec_4 {K : Type} [Field K] (t s r : K) (q : Fin 3 → K) : Fin 3 → K := (matrixInProof_454 t s r).mulVec q

def stdInProof {F : Type} [Field F] (e0 e1 : F) : F := 1 / (e1 - e0)

def stdInProof_4 {F : Type} [Field F] (e0 e1 e2 : F) : F := stdInProof e0 e1 * (e2 - e0)

def stdInProof_2 {F : Type} [Field F] (P e0 e1 e2 : F) : F := stdInProof e0 e1 * P - (2 * stdInProof_4 e0 e1 e2 - 1) / 3

def symInProof {F : Type} [Field F] (l : F) : F := 256 * (l ^ 2 - l + 1) ^ 3 / (l ^ 2 * (l - 1) ^ 2)

def derivationInProof_50 {C F : Type} [Field C] [Field F] [Algebra C F] (D : Derivation C F F)
    (L : IntermediateField C F) (lam : F →ₗ[L] L) : Derivation C L L :=
  lam.compDer (D.compAlgebraMap L)

structure Std (C K : Type) [Field C] [Field K] [CharZero K] [Algebra C K] (ι : Type)
    (t l s r : ι → K) (DsImpl : Set (Derivation C K K)) : Prop where
  valueNeZero_33 : ∀ i, s i ≠ 0
  hValueNeZero_13 : ∀ i, l i ≠ 0
  hOneDistinct : ∀ i, l i ≠ 1
  transcendentalInProof_33 : ∀ i, Transcendental C (t i)
  transcendentalInProof_29 : ∀ i, Transcendental C (l i)
  fg : (⊤ : IntermediateField C K).FG
  aevalNeEval : ∀ D ∈ DsImpl, ∀ i, D (t i) = IsogenyEstimates.a (l i) * s i * D (l i) ∧
    D (s i) = -2 * IsogenyEstimates.a (l i) * r i * s i * D (l i) ∧
    D (r i) = -(1 / 2 + IsogenyEstimates.a (l i) * r i ^ 2) * D (l i)
  ne : ∃ D ∈ DsImpl, D ≠ 0
  ker : ∀ f : K, (∀ D ∈ DsImpl, D f = 0) → ∃ c : C, algebraMap C K c = f

def StdCondition_2 : Prop :=
  ∀ (C F : Type) [Field C] [Field F] [Algebra C F] (A B : Set F), setTrdeg C (A ∪ B) ≤ setTrdeg C A + setTrdeg C B

def valuationEqExp_2 : Prop :=
  ∀ (C F : Type) [Field C] [Field F] [Algebra C F] (A B : Set F),
    (∀ a ∈ A, IsAlgebraic (IntermediateField.adjoin C B) a) → setTrdeg C (A ∪ B) = setTrdeg C B

def IntermediateFieldAdjoinCondition_10 : Prop :=
  ∀ (C F : Type) [Field C] [Field F] [Algebra C F] (A B : Set F),
    setTrdeg C (A ∪ B) = setTrdeg C B + setTrdeg (IntermediateField.adjoin C B) A

def StdCondition : Prop :=
  ∀ (C C' F : Type) [Field C] [Field C'] [Field F] [Algebra C C'] [Algebra C' F] [Algebra C F]
    [IsScalarTower C C' F] (A : Set F), setTrdeg C' A ≤ setTrdeg C A

def MvPolynomialAevalCondition_26 : Prop :=
  ∀ (C F F' : Type) [Field C] [Field F] [Field F'] [Algebra C F] [Algebra C F'] (ι : Type)
    (x : ι → F) (y : ι → F'),
    (∀ p : MvPolynomial ι C, MvPolynomial.aeval x p = 0 ↔ MvPolynomial.aeval y p = 0) →
      ∀ S : Set ι, setTrdeg C (x '' S) = setTrdeg C (y '' S)

def IdealMvPolynomialCondition_70 : Prop :=
  ∀ (n : ℕ) (q : Ideal (MvPolynomial (Fin n) ℂ)) [q.IsPrime],
    ((trdegMvPolynomial q : ℕ) : ℕ∞) = setTrdeg ℂ (Set.range fun i : Fin n =>
      algebraMap (MvPolynomial (Fin n) ℂ ⧸ q) (FractionRing (MvPolynomial (Fin n) ℂ ⧸ q))
        (Ideal.Quotient.mk q (MvPolynomial.X i)))

def CharZeroIntermediateFieldCondition_34 : Prop :=
  ∀ (K F : Type) [Field K] [Field F] [CharZero K] [Algebra K F], (⊤ : IntermediateField K F).FG →
    ∀ y : F, Transcendental K y → ∃ δ : Derivation K F F, δ y = 1

def CharZeroDerivationCondition_34 : Prop :=
  ∀ (K F : Type) [Field K] [Field F] [CharZero K] [Algebra K F] (δ : Derivation K F F) (y : F),
    IsAlgebraic K y → δ y = 0

def CharZeroIntermediateFieldCondition_32 : Prop :=
  ∀ (K F : Type) [Field K] [Field F] [CharZero K] [Algebra K F], (⊤ : IntermediateField K F).FG →
    Module.Finite F (Derivation K F F) ∧
      (Module.finrank F (Derivation K F F) : ℕ∞) ≤ setTrdeg K (Set.univ : Set F)

def DerivationIntermediateFieldCondition_3 : Prop :=
  ∀ (C F : Type) [Field C] [Field F] [Algebra C F] (δ : Derivation C F F) (S : Set F),
    (∀ y ∈ S, δ y ∈ IntermediateField.adjoin C S) →
      ∃ δ' : Derivation C (IntermediateField.adjoin C S) (IntermediateField.adjoin C S),
        ∀ f : IntermediateField.adjoin C S, (δ' f : F) = δ f

def CharZeroDerivationCondition_29 : Prop :=
  ∀ (C F : Type) [Field C] [Field F] [CharZero F] [Algebra C F] (δ : Derivation C F F)
    (L : IntermediateField C F), (∀ f ∈ L, δ f ∈ L) →
      ∀ y : F, IsAlgebraic L y → δ y ∈ IntermediateField.adjoin L {y}

def IsAlgClosedCharZeroCondition_17 : Prop :=
  ∀ (C F F' : Type) [Field C] [Field F] [Field F'] [IsAlgClosed C] [CharZero C] [Algebra C F]
    [Algebra C F'] [Algebra F F'] [IsScalarTower C F F'] [FiniteDimensional F F']
    (D : Derivation C F F), (∀ f : F, D f = 0 → ∃ c : C, algebraMap C F c = f) →
      ∃ D' : Derivation C F' F', (∀ f : F, D' (algebraMap F F' f) = algebraMap F F' (D f)) ∧
        ∀ f' : F', D' f' = 0 → ∃ c : C, algebraMap C F' c = f'

def CharZeroDerivationCondition_32 : Prop :=
  ∀ (C F : Type) [Field C] [Field F] [CharZero F] [Algebra C F] (D : Derivation C F F)
    (t P Q R e : F), Q ^ 3 ≠ R ^ 2 → D P = D t * (P ^ 2 - Q) → D Q = D t * (4 * (P * Q - R)) →
      D R = D t * (6 * (P * R - Q ^ 2)) → e ^ 3 - 3 * Q * e + 2 * R = 0 →
        D e = D t * (2 * P * e + 2 * e ^ 2 - 4 * Q)

def CharZeroDerivationCondition_31 : Prop :=
  ∀ (C F : Type) [Field C] [Field F] [CharZero F] [Algebra C F] (D : Derivation C F F)
    (t P Q R e0 e1 e2 : F), Q ^ 3 ≠ R ^ 2 → D P = D t * (P ^ 2 - Q) →
      D Q = D t * (4 * (P * Q - R)) → D R = D t * (6 * (P * R - Q ^ 2)) →
      e0 ^ 3 - 3 * Q * e0 + 2 * R = 0 → e1 ^ 3 - 3 * Q * e1 + 2 * R = 0 →
      e2 ^ 3 - 3 * Q * e2 + 2 * R = 0 → e0 ≠ e1 → e0 ≠ e2 → e1 ≠ e2 →
        stdInProof e0 e1 ≠ 0 ∧ stdInProof_4 e0 e1 e2 ≠ 0 ∧ stdInProof_4 e0 e1 e2 ≠ 1 ∧
        D t = IsogenyEstimates.a (stdInProof_4 e0 e1 e2) * stdInProof e0 e1 * D (stdInProof_4 e0 e1 e2) ∧
        D (stdInProof e0 e1) =
          -2 * IsogenyEstimates.a (stdInProof_4 e0 e1 e2) * stdInProof_2 P e0 e1 e2 * stdInProof e0 e1 * D (stdInProof_4 e0 e1 e2) ∧
        D (stdInProof_2 P e0 e1 e2) =
          -(1 / 2 + IsogenyEstimates.a (stdInProof_4 e0 e1 e2) * stdInProof_2 P e0 e1 e2 ^ 2) * D (stdInProof_4 e0 e1 e2) ∧
        1728 * Q ^ 3 / (Q ^ 3 - R ^ 2) = symInProof (stdInProof_4 e0 e1 e2)

def CharZeroSymCondition : Prop :=
  ∀ (C F : Type) [Field C] [Field F] [CharZero F] [Algebra C F] (ι : Type) [Fintype ι]
    (t l s r x : ι → F), (∀ i, l i ≠ 0) → (∀ i, l i ≠ 1) → (∀ i, x i = symInProof (l i)) →
      setTrdeg C (Set.range t ∪ Set.range l ∪ Set.range s ∪ Set.range r) ≤
        setTrdeg C (Set.range t) + setTrdeg C (Set.range x) + 2 * (Fintype.card ι : ℕ∞)

def DerivationAlgebraMapCondition_4 : Prop :=
  ∀ (C F : Type) [Field C] [Field F] [Algebra C F] (D : Derivation C F F),
    (∀ f : F, D f = 0 → ∃ c : C, algebraMap C F c = f) → ∀ L : IntermediateField C F,
      (∃ f ∈ L, D f ≠ 0) →
        (∃ lam : F →ₗ[L] L, derivationInProof_50 D L lam ≠ 0) ∧
          ∀ f : L, (∀ lam : F →ₗ[L] L, derivationInProof_50 D L lam f = 0) → ∃ c : C, algebraMap C L c = f

def IsAlgClosedCharZeroCondition_20 : Prop :=
  ∀ (C F : Type) [Field C] [Field F] [Algebra C F] [IsAlgClosed C] [CharZero C]
    (D : Derivation C F F), (∀ f : F, D f = 0 → ∃ c : C, algebraMap C F c = f) →
    ∀ (ι : Type) [Fintype ι] [Nonempty ι] (t P Q R : ι → F),
      (∀ i, D (t i) ≠ 0) → (∀ i, Q i ^ 3 ≠ R i ^ 2) →
      (∀ i, D (P i) = D (t i) * (P i ^ 2 - Q i) ∧ D (Q i) = D (t i) * (4 * (P i * Q i - R i)) ∧
        D (R i) = D (t i) * (6 * (P i * R i - Q i ^ 2))) →
      ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : Algebra C K) (t' l s r : ι → K)
        (DsImpl : Set (Derivation C K K)),
        Std C K ι t' l s r DsImpl ∧
        setTrdeg C (Set.univ : Set K) ≤
          setTrdeg C (Set.range t) + setTrdeg C (Set.range (jInvariant Q R)) + 2 * (Fintype.card ι : ℕ∞) ∧
        (∀ i k : ι, setTrdeg C ({t' i, t' k} : Set K) = setTrdeg C ({t i, t k} : Set F)) ∧
        (∀ i k : ι, setTrdeg C ({jInvariant Q R i, jInvariant Q R k} : Set F) ≤ setTrdeg C ({l i, l k} : Set K))

def CharZeroDerivationCondition_18 : Prop :=
  ∀ (C K : Type) [Field C] [Field K] [CharZero K] [Algebra C K] (t l s r : K)
    (δ : Derivation C K K), s ≠ 0 → δ t = IsogenyEstimates.a l * s * δ l →
      δ s = -2 * IsogenyEstimates.a l * r * s * δ l → δ r = -(1 / 2 + IsogenyEstimates.a l * r ^ 2) * δ l →
        omega t l s r δ = 0

def CharZeroDerivationCondition_17 : Prop :=
  ∀ (C K : Type) [Field C] [Field K] [CharZero K] [Algebra C K] (t l s r : K)
    (δ δ' : Derivation C K K), s ≠ 0 → l ≠ 0 → l ≠ 1 →
      omega t l s r ⁅δ, δ'⁆ = (fun j => δ (omega t l s r δ' j)) - (fun j => δ' (omega t l s r δ j)) +
        colIdentity (omega t l s r δ) (omega t l s r δ')

def CharZeroMatrixCondition_6 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (t s r : K), s ≠ 0 → (matrixInProof_454 t s r).det = 1 / 2

def CharZeroCondition_10 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (t s r : K), s ≠ 0 → matrixMulVec_4 t s r ![t ^ 2, -2 * t, 1] = ![0, 0, s]

def CharZeroDerivationCondition_21 : Prop :=
  ∀ (C K : Type) [Field C] [Field K] [CharZero K] [Algebra C K] (t l s r : K)
    (δ : Derivation C K K), s ≠ 0 → l ≠ 0 → l ≠ 1 →
      (matrixInProof_454 t s r).map δ = δ l • (IsogenyEstimates.M.matrixInProof_135 l * matrixInProof_454 t s r) + matrixInProof_454 t s r * matrixInProof_491 (omega t l s r δ)

def CharZeroDerivationCondition_23 : Prop :=
  ∀ (C K : Type) [Field C] [Field K] [CharZero K] [Algebra C K] (t l s r : K) (f : K)
    (δ δ' : Derivation C K K), omega t l s r (f • δ + δ') = f • omega t l s r δ + omega t l s r δ'

def CharZeroIsAlgClosedCondition_84 : Prop :=
  ∀ (C K : Type) [Field C] [Field K] [CharZero C] [IsAlgClosed C] [CharZero K] [Algebra C K]
    (ι : Type) [Fintype ι] (t l s r : ι → K) (DsImpl : Set (Derivation C K K)),
    Std C K ι t l s r DsImpl → setTrdeg C (Set.univ : Set K) ≤ 3 * (Fintype.card ι : ℕ∞) →
      submoduleInProof_358 C t l s r ≠ ⊤

def CharZeroIsAlgClosedCondition_81 : Prop :=
  ∀ (C K : Type) [Field C] [Field K] [CharZero C] [IsAlgClosed C] [CharZero K] [Algebra C K]
    (ι : Type) [Fintype ι] (t l s r : ι → K) (DsImpl : Set (Derivation C K K)),
    Std C K ι t l s r DsImpl →
      submoduleInProof_358 C t l s r = Submodule.span K (supIdentity C K ι '' (submoduleInProof_34 C t l s r : Set (ι → Fin 3 → C)))

def CharZeroIsAlgClosedCondition_89 : Prop :=
  ∀ (C K : Type) [Field C] [Field K] [CharZero C] [IsAlgClosed C] [CharZero K] [Algebra C K]
    (ι : Type) [Fintype ι] (t l s r : ι → K) (DsImpl : Set (Derivation C K K)),
    Std C K ι t l s r DsImpl → ∀ u ∈ submoduleInProof_34 C t l s r, ∀ v ∈ submoduleInProof_34 C t l s r, colIdentity_4 u v ∈ submoduleInProof_34 C t l s r

def CharZeroIsAlgClosedCondition_93 : Prop :=
  ∀ (C K : Type) [Field C] [Field K] [CharZero C] [IsAlgClosed C] [CharZero K] [Algebra C K]
    (ι : Type) [Fintype ι] (t l s r : ι → K) (DsImpl : Set (Derivation C K K)),
    Std C K ι t l s r DsImpl → setTrdeg C (Set.univ : Set K) ≤ 3 * (Fintype.card ι : ℕ∞) →
      submoduleInProof_34 C t l s r ≠ ⊤

def NumberFieldFinrankCondition_7 : Prop :=
  ∀ (C K : Type) [Field C] [Field K] [CharZero C] [IsAlgClosed C] [CharZero K] [Algebra C K]
    (ι : Type) [Fintype ι] (t l s r : ι → K) (DsImpl : Set (Derivation C K K)),
    Std C K ι t l s r DsImpl →
    submoduleInProof_358 C t l s r = Submodule.span K (supIdentity C K ι '' (submoduleInProof_34 C t l s r : Set (ι → Fin 3 → C))) →
      ∀ (i : ι) (q : Fin 3 → C), ∃ h ∈ submoduleInProof_34 C t l s r, h i = q

def CharZeroSubmoduleCondition : Prop :=
  ∀ (C : Type) [Field C] [CharZero C] (ι : Type) [Fintype ι] (h : Submodule C (ι → Fin 3 → C)),
    (∀ u ∈ h, ∀ v ∈ h, colIdentity_4 u v ∈ h) → h ≠ ⊤ → (∀ (i : ι) (q : Fin 3 → C), ∃ u ∈ h, u i = q) →
      ∃ i k : ι, i ≠ k ∧ ∃ θ : (Fin 3 → C) ≃ₗ[C] (Fin 3 → C),
        (∀ p q, θ (colIdentity p q) = colIdentity (θ p) (θ q)) ∧ ∀ u ∈ h, u k = θ (u i)

def SubmoduleCondition_9 : Prop :=
  ∀ (C K : Type) [Field C] [Field K] [CharZero C] [IsAlgClosed C] [CharZero K] [Algebra C K]
    (ι : Type) [Fintype ι] (t l s r : ι → K) (DsImpl : Set (Derivation C K K)),
    Std C K ι t l s r DsImpl →
    submoduleInProof_358 C t l s r = Submodule.span K (supIdentity C K ι '' (submoduleInProof_34 C t l s r : Set (ι → Fin 3 → C))) →
      ∀ i k : ι, i ≠ k → ∀ θ : (Fin 3 → C) ≃ₗ[C] (Fin 3 → C),
        (∀ p q, θ (colIdentity p q) = colIdentity (θ p) (θ q)) → (∀ u ∈ submoduleInProof_34 C t l s r, u k = θ (u i)) →
          setTrdeg C ({t i, t k} : Set K) ≤ 1 ∧ setTrdeg C ({l i, l k} : Set K) ≤ 1

def MvPowerSeriesCondition : Prop :=
  StdCondition_2 → valuationEqExp_2 → IntermediateFieldAdjoinCondition_10 → StdCondition → MvPolynomialAevalCondition_26 → IdealMvPolynomialCondition_70 → CharZeroIntermediateFieldCondition_34 → CharZeroDerivationCondition_34 → CharZeroIntermediateFieldCondition_32 → DerivationIntermediateFieldCondition_3 → CharZeroDerivationCondition_29 → IsAlgClosedCharZeroCondition_17 →
    CharZeroDerivationCondition_32 → CharZeroDerivationCondition_31 → CharZeroSymCondition → DerivationAlgebraMapCondition_4 → IsAlgClosedCharZeroCondition_20 → CharZeroDerivationCondition_18 → CharZeroDerivationCondition_17 → CharZeroMatrixCondition_6 → CharZeroCondition_10 → CharZeroDerivationCondition_21 → CharZeroDerivationCondition_23 →
      CharZeroIsAlgClosedCondition_84 → CharZeroIsAlgClosedCondition_81 → CharZeroIsAlgClosedCondition_89 → CharZeroIsAlgClosedCondition_93 → NumberFieldFinrankCondition_7 → CharZeroSubmoduleCondition → SubmoduleCondition_9 → UnlikelyIntersections.RamanujanTrdegSum

theorem colIdentityIdentity_21 (p q : Fin 3 → ℚ) : colIdentity p q = JInvariantUnlikelyIntersections.I.colIdentity p q := rfl

theorem colIdentity_17 : colIdentity (![1, 0, 0] : Fin 3 → ℚ) ![0, 1, 0] = ![1, 0, 0] ∧
    colIdentity (![1, 0, 0] : Fin 3 → ℚ) ![0, 0, 1] = ![0, 2, 0] ∧
    colIdentity (![0, 1, 0] : Fin 3 → ℚ) ![0, 0, 1] = ![0, 0, 1] := by
  refine ⟨?_, ?_, ?_⟩ <;> ext j <;> fin_cases j <;> simp [colIdentity]

example : Prop := IsogenyEstimates.M.AlgebraicNumbersIsCMCondition ∧ IsogenyEstimates.M.M3Impl ∧ IsogenyEstimates.G.SubmonoidIsLocalizationCondition_2 ∧ IsogenyEstimates.G.CharZeroFiniteDimensionalCondition_4

end

end UnlikelyIntersections.S
