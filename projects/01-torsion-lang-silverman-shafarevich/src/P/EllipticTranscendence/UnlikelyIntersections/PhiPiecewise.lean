import Mathlib
import P.EllipticTranscendence.UnlikelyIntersections.IdealIsPrime
import P.EllipticTranscendence.UnlikelyIntersections.Model
import P.EllipticTranscendence.PeriodLattices.Hyp
import P.EllipticTranscendence.UnlikelyIntersections.BinaryPolynomial
import P.EllipticTranscendence.PfaffianZeroCounting.GcdCondition

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularOptimalSubvarieties

open JInvariantUnlikelyIntersections UnlikelyIntersections ModularRelationBounds MvPolynomial Filter Topology
open UnlikelyIntersections.Z (OfFunCondition_3 DepTauCardDepData mvPolynomialInProof_169)
open DimFinrankCondition_2 (aevalLeMul)

noncomputable section

section
variable (K : Type) {F F' ι I : Type} [Field K] [Field F] [Field F'] [Algebra K F] [Algebra K F']
def subalgebraInProof_9 (δ : ℕ) (y : ι → F) (S : Finset ι) : Prop :=
  ∃ G : MvPolynomial ι K, G ≠ 0 ∧ G.totalDegree ≤ δ ∧ (∀ i ∈ G.vars, i ∈ S) ∧ aeval y G = 0
def mvPolynomialInProof_2 (δ z : ℕ) (y : ι → F) : Prop := ∀ S : Finset ι, S.card = z + 1 → subalgebraInProof_9 K δ y S
def MvPolynomialAevalCondition_37 (δ e : ℕ) (η : ι → F) (y : ι → F') : Prop :=
  (∀ G : MvPolynomial ι K, aeval η G = 0 → aeval y G = 0) ∧
  (∀ G : MvPolynomial ι K, G.totalDegree ≤ e → aeval y G = 0 → aeval η G = 0) ∧
  ∀ S : Finset ι, AlgebraicIndependent K (fun i : S => η i) ∨ subalgebraInProof_9 K δ η S
variable {K}
def polynomialEval (t : I → F) (u : F) (m : Polynomial (MvPolynomial I K)) : F :=
  Polynomial.eval₂ (aeval t : MvPolynomial I K →ₐ[K] F).toRingHom u m
end

def MvPolynomialCardCondition : Prop :=
  ∀ (K F I ι : Type) [Field K] [Field F] [Algebra K F] [Fintype I] [Fintype ι] (M δ : ℕ) (t : I → F) (η : ι → F)
    (m : ι → Polynomial (MvPolynomial I K)) (G : MvPolynomial ι K), Fintype.card I ≤ M → Fintype.card ι ≤ M → M ≤ δ →
    2 ≤ δ → (∀ j, (m j).natDegree ≤ δ ∧ (∀ k, ((m j).coeff k).totalDegree ≤ δ) ∧ aeval t (m j).leadingCoeff ≠ 0 ∧
      polynomialEval t (η j) (m j) = 0) → G.totalDegree ≤ δ → aeval η G ≠ 0 → ∃ R : Polynomial (MvPolynomial I K),
        R.coeff 0 ≠ 0 ∧ (R.coeff 0).totalDegree ≤ δ ^ (2 * M + 4) ∧ polynomialEval t (aeval η G) R = 0

def SubringMatrixCondition_3 : Prop :=
  ∀ (K Ω F I ι : Type) [Field K] [Field Ω] [IsAlgClosed Ω] [Field F] [Algebra K Ω] [Algebra K F] [Fintype ι]
    (t : I → Ω) (z : I → F) (y : ι → F) (m : ι → Polynomial (MvPolynomial I K)), AlgebraicIndependent K t →
    (∀ j, aeval z (m j).leadingCoeff ≠ 0 ∧ polynomialEval z (y j) (m j) = 0) → ∃ η : ι → Ω, (∀ j, polynomialEval t (η j) (m j) = 0) ∧
      ∀ G : MvPolynomial (I ⊕ ι) K, aeval (Sum.elim t η) G = 0 → aeval (Sum.elim z y) G = 0

def IntermediateFieldCountableCondition : Prop :=
  ∀ (K : IntermediateField ℚ ℂ) (ι : Type) [Fintype ι] (M δ : ℕ) (y : ι → ℂ), Countable K → Fintype.card ι ≤ M → M ≤ δ →
    2 ≤ δ → ∃ (naturalInProof_38 : ℕ) (η : ι → ℂ), δ ≤ naturalInProof_38 ∧ naturalInProof_38 ≤ δ ^ (4 * M + 8) ^ 2 ^ M ∧ MvPolynomialAevalCondition_37 K naturalInProof_38 (naturalInProof_38 ^ 2) η y

def MvPolynomialSpanBoundCondition : Prop :=
  ∀ (K F ι : Type) [Field K] [CharZero K] [Field F] [Algebra K F] [Fintype ι] (δ : ℕ) (η l : ι → F),
    (∀ S : Finset ι, AlgebraicIndependent K (fun i : S => η i) ∨ subalgebraInProof_9 K δ η S) → (∀ G : MvPolynomial ι K, G.totalDegree ≤ δ →
      aeval η G = 0 → ∑ j, aeval η (pderiv j G) * l j = 0) → ∃ D : Derivation K F F, ∀ j, D (η j) = l j

def IsAlgClosedAlgCondition : Prop :=
  ∀ (K : IntermediateField ℚ ℂ) (F ι κ : Type) [Field F] [Algebra K F] [Fintype ι] [Fintype κ] (y l : ι → F) (w : κ → F),
    Countable K → (∀ G : MvPolynomial ι K, aeval y G = 0 → ∑ j, aeval y (pderiv j G) * l j = 0) →
    ∃ (E : IntermediateField K F) (φ : E →ₐ[K] ℂ) (D : Derivation K ℂ ℂ) (y' l' : ι → E) (w' : κ → E),
      (∀ j, y' j = y j ∧ l' j = l j ∧ D (φ (y' j)) = φ (l' j)) ∧ ∀ k, w' k = w k

def IntermediateFieldDerivationCondition : Prop :=
  ∀ (K : IntermediateField ℚ ℂ) (ι : Type) [Fintype ι] (M δ : ℕ) (y : ι → ℂ) (D : Derivation K ℂ ℂ), Countable K →
    2 * Fintype.card ι ≤ M → M ≤ δ → 2 ≤ δ → ∃ (naturalInProof_38 : ℕ) (η : ι → ℂ) (D' : Derivation K ℂ ℂ), δ ≤ naturalInProof_38 ∧
      naturalInProof_38 ≤ δ ^ (4 * M + 8) ^ 2 ^ M ∧ MvPolynomialAevalCondition_37 K naturalInProof_38 naturalInProof_38 (Sum.elim η fun i => D' (η i)) (Sum.elim y fun i => D (y i))

def SubalgebraInsertCondition_2 (D : ℂ → ℂ) (t P Q R : ℂ) : Prop :=
  Q ^ 3 ≠ R ^ 2 ∧ D P = D t * (P ^ 2 - Q) ∧ D Q = D t * (4 * (P * Q - R)) ∧ D R = D t * (6 * (P * R - Q ^ 2))

def AlgebrCondition : Prop :=
  ∀ (C : IntermediateField ℚ ℂ) (D : Derivation C ℂ ℂ) (ι : Type) (f : ι → ℂ → ℂ) (A B : ι → MvPolynomial ι C),
    (∀ i, AnalyticAt ℂ (f i) 0 ∧ aeval (fun k => f k 0) (B i) ≠ 0 ∧ D (f i 0) = deriv (f i) 0 ∧
      ∀ᶠ s in 𝓝 (0 : ℂ), deriv (f i) s * aeval (fun k => f k s) (B i) = aeval (fun k => f k s) (A i)) →
    ∀ H : MvPolynomial ι C, aeval (fun k => f k 0) H = 0 → ∀ᶠ s in 𝓝 (0 : ℂ), aeval (fun k => f k s) H = 0

def MvPolynomialAnalyticOnNhdCondition : Prop :=
  ∀ (C : IntermediateField ℚ ℂ) (D : Derivation C ℂ ℂ) (t P Q R : Fin 2 → ℂ) (H G : MvPolynomial (Fin 2) C),
    (∀ i, D (t i) ≠ 0 ∧ SubalgebraInsertCondition_2 D (t i) (P i) (Q i) (R i)) → H ≠ 0 → G ≠ 0 → aeval t H = 0 → aeval (jInvariant Q R) G = 0 →
      ∃ N ≤ G.totalDegree, DiscriminantCondition N (jInvariant Q R 0) (jInvariant Q R 1)

structure ElimInrCondition_2 {n : ℕ} (k : IntermediateField ℚ ℂ) (x : Fin n → ℂ) (J T1 I : Finset (Fin n)) : Prop where
  logLeFinrank : Countable k
  rNeEval : algebraicClosure ℚ ℂ ≤ k
  mem : ∀ i, i ∈ J ↔ IsAlgebraic k (x i)
  sub : I ⊆ T1
  ne : I.Nonempty
  ind : AlgebraicIndependent k fun i : I => x i
  alg : ∀ i, IsAlgebraic (IntermediateField.adjoin k (x '' (I : Set (Fin n)))) (x i)
  ackGt : ∀ i, i ∉ J → ∃ a ∈ T1, ∃ N, DiscriminantCondition N (x i) (x a)

def EncArrCondition : Prop :=
  ∀ (n : ℕ) (k : IntermediateField ℚ ℂ) (x : Fin n → ℂ) (J T1 I : Finset (Fin n)), ElimInrCondition_2 k x J T1 I →
    ∃ (D : Derivation k ℂ ℂ) (t P Q R : Fin n → ℂ) (w : Option (Fin n) → ℂ) (a : Fin n → Option (Fin n))
      (g : Fin n → Fin 4 → ℂ), (∀ G : MvPolynomial (Fin n) k, aeval (jInvariant Q R) G = 0 ↔ aeval x G = 0) ∧
      ∀ i, SubalgebraInsertCondition_2 D (t i) (P i) (Q i) (R i) ∧ (D (t i) = 0 ↔ i ∈ J) ∧ (∀ e, D (g i e) = 0) ∧ (i ∉ J →
        (∀ b, a i = some b → b ∈ T1 \ I) ∧ g i 2 * w (a i) + g i 3 ≠ 0 ∧
          t i * (g i 2 * w (a i) + g i 3) = g i 0 * w (a i) + g i 1)

def MvPolynomialAevalCondition_5 : Prop :=
  ∀ N : ℕ, 1 ≤ N → ∃ Φ : MvPolynomial (Fin 2) ℚ, Φ.totalDegree ≤ 2 * N ^ 4 ∧
    ∀ x y : ℂ, aeval ![x, y] Φ = 0 ↔ DiscriminantCondition N x y

def IntermediateFieldDisjointCondition : Prop :=
  ∀ (n δ : ℕ) (K k : IntermediateField ℚ ℂ) (x : Fin n → ℂ) (J T1 I : Finset (Fin n)), K ≤ k → ElimInrCondition_2 k x J T1 I → 2 ≤ δ →
    ∃ ξ : Fin n → ℂ, MvPolynomialAevalCondition_37 K (δ ^ ex n) δ ξ x ∧ (∀ i a N, i ∉ J → DiscriminantCondition N (ξ i) (ξ a) → N ≤ δ ^ ex n) ∧
      ∀ S : Finset (Fin n), Disjoint S J → (∀ i ∈ S, ∀ a ∈ S, i ≠ a → ∀ N, ¬ DiscriminantCondition N (ξ i) (ξ a)) →
        S.card + aevalLeMul K (fun i : J => ξ i) + I.card ≤ T1.card + aevalLeMul K ξ

def IntermediateFieldAdjoinCondition (D : ℕ) (K : IntermediateField ℚ ℂ) : Prop :=
  ∃ (r : ℕ) (t : Fin r → ℂ) (K₀ : IntermediateField (JInvariantUnlikelyIntersections.C.intermediateFieldInProof_8 t) ℂ), AlgebraicIndependent ℚ t ∧
    FiniteDimensional (JInvariantUnlikelyIntersections.C.intermediateFieldInProof_8 t) K₀ ∧ Module.finrank (JInvariantUnlikelyIntersections.C.intermediateFieldInProof_8 t) K₀ ≤ D ∧ K₀.restrictScalars ℚ = K

def PolynomialSubgroupCondition {n : ℕ} (subgroupInProof_8 : Finset (MvPolynomial (Fin n) ℂ)) (a : Fin n → Fin n) (subgroupEquiv_3 : Finset (Fin n)) (p : Fin n → ℂ) : Prop :=
  ∃ H : Fin n → Fin 2 → Fin 2 → Polynomial (Polynomial ℂ), ∃ᶠ z in 𝓝[≠] p, UnlikelyIntersections.ballInProof z ∈ UnlikelyIntersections.mvPolynomialEval_6 subgroupInProof_8 ∧
    ∃ (g : Fin n → Matrix (Fin 2) (Fin 2) ℂ) (t : ℂ), ∀ i, (g i).det ≠ 0 ∧
      g i 0 0 * z (a i) + g i 0 1 = z i * (g i 1 0 * z (a i) + g i 1 1) ∧ (i ∈ subgroupEquiv_3 → g i 1 0 ≠ 0) ∧
      ∀ r s, (H i r s).map (Polynomial.evalRingHom t) ≠ 0 ∧ (H i r s).evalEval t (g i r s) = 0

def SubgroupMvPolynomialCondition_15 (ν : ℕ → ℕ) (h n₀ : ℕ) : Prop :=
  ∀ n ≤ n₀, ∀ (δ : ℕ) (subgroupInProof_8 : Finset (MvPolynomial (Fin n) ℂ)) (a : Fin n → Fin n) (subgroupEquiv_3 : Finset (Fin n)) (T : ℝ)
    (subringMvPolynomial : Finset (Fin n → ℂ)), (∀ G ∈ subgroupInProof_8, G.totalDegree ≤ δ) → 1 ≤ T →
    (∀ z ∈ subringMvPolynomial, ∃ g : Fin n → Matrix (Fin 2) (Fin 2) ℝ,
      (∀ (i : Fin n) (r s : Fin 2), (∃ m : ℤ, g i r s = m) ∧ |g i r s| ≤ T) ∧ SubgroupDetCondition subgroupInProof_8 a subgroupEquiv_3 g z) →
    (ν δ : ℝ) * T ^ ((1 : ℝ) / h) < (subringMvPolynomial.card : ℝ) → ∃ p ∈ subringMvPolynomial, PolynomialSubgroupCondition subgroupInProof_8 a subgroupEquiv_3 p

def eisensteinSeriesUpperHalfPlane (z : ℂ) : Fin 4 → ℂ := ![2 * Real.pi * Complex.I * z / 12, EisensteinSeries.E2 (UpperHalfPlane.ofComplex z),
  ModularForm.E₄ (UpperHalfPlane.ofComplex z), ModularForm.E₆ (UpperHalfPlane.ofComplex z)]
def zMod_7 {F : Type} [CommRing F] (y : Fin 4 → F) : Fin 4 → F :=
  ![1, y 1 ^ 2 - y 2, 4 * (y 1 * y 2 - y 3), 6 * (y 1 * y 3 - y 2 ^ 2)]

def MvPolynomialEvalCondition_4 : Prop :=
  ∀ (n : ℕ) (F : Fin n → MvPolynomial (Fin n × Fin 4) ℂ) (p : Fin n → ℂ), (∀ i, 0 < (p i).im) → ∀ᶠ z in 𝓝[≠] p,
    (∀ j, eval (fun k => eisensteinSeriesUpperHalfPlane (z k.1) k.2) (F j) = 0) → (Matrix.of fun j i => ∑ e,
      eval (fun k => eisensteinSeriesUpperHalfPlane (z k.1) k.2) (pderiv (i, e) (F j)) * zMod_7 (eisensteinSeriesUpperHalfPlane (z i)) e).det = 0

def PolynomialEvalRingHomCondition {ι : Type} [Fintype ι] (g : MaxSynthPendingDepthDifferentiableTheory.submoduleInProof_4 ι) (Λ : Finset ι) (p : ι → ℝ) : Prop :=
  ∀ H : ι → Polynomial (Polynomial ℝ), ∀ᶠ x in 𝓝 p, g x = 0 → (∃ t, ∀ l ∈ Λ,
    (H l).map (Polynomial.evalRingHom t) ≠ 0 ∧ (H l).evalEval t (x l) = 0) → ∀ i, i ∉ Λ → x i = p i

def CardSubMembershipCondition {ι : Type} [Fintype ι] [DecidableEq ι] {c : ℕ} (K : MaxSynthPendingDepthDifferentiableTheory.MvPolynomialSubringCondition c) (S : ℕ) (L : List (MaxSynthPendingDepthDifferentiableTheory.submoduleInProof_4 ι)) (g : MaxSynthPendingDepthDifferentiableTheory.submoduleInProof_4 ι)
    (Λ : Finset ι) (T : ℝ) (P : Finset (ι → ℝ)) : Prop :=
  K.ok S L ∧ g ∈ MaxSynthPendingDepthDifferentiableTheory.W L ^ S ∧ 1 ≤ T ∧
    (∀ p, ∃ F : MvPolynomial ι ℝ, F.totalDegree ≤ S ∧ ∀ x, eval x F = g (Λ.piecewise x p)) ∧
    ∀ p ∈ P, g p = 0 ∧ (∀ l ∈ Λ, |p l| ≤ T ∧ ∃ k : ℤ, p l = k) ∧ ∀ p' ∈ P,
      (g (Λ.piecewise p' p) = 0 → PolynomialEvalRingHomCondition g Λ (Λ.piecewise p' p)) ∧ ((∀ i, i ∉ Λ → p i = p' i) → p = p')

def SubmodulePiecewiseCondition : Prop :=
  ∀ (c : ℕ) (K : MaxSynthPendingDepthDifferentiableTheory.MvPolynomialSubringCondition c) (ι : Type) [Fintype ι] [DecidableEq ι] (S : ℕ) (L : List (MaxSynthPendingDepthDifferentiableTheory.submoduleInProof_4 ι)) (g : MaxSynthPendingDepthDifferentiableTheory.submoduleInProof_4 ι)
    (Λ : Finset ι) (T : ℝ) (P : Finset (ι → ℝ)), CardSubMembershipCondition K S L g Λ T P → ∀ p' ∈ P, (∀ p ∈ P, g (Λ.piecewise p' p) = 0) →
      P.card ≤ MaxSynthPendingDepthDifferentiableTheory.iteratedTower (c + 1) S

def SubringSubCondition_3 : Prop :=
  ∀ (c : ℕ) (K : MaxSynthPendingDepthDifferentiableTheory.MvPolynomialSubringCondition c) (ι : Type) [Fintype ι] [DecidableEq ι] (S e : ℕ) (L : List (MaxSynthPendingDepthDifferentiableTheory.submoduleInProof_4 ι)) (g : MaxSynthPendingDepthDifferentiableTheory.submoduleInProof_4 ι)
    (Λ J : Finset ι) (T : ℝ) (P : Finset (ι → ℝ)), CardSubMembershipCondition K S L g Λ T P → S ≤ e → e ≤ 2 ^ (2 * S) → J ⊆ Λ →
    (∀ j ∈ Λ, j ∉ J → MaxSynthPendingDepthDifferentiableTheory.MvPolynomialTotalDegreeCondition_21 ((2 * e) ^ S) (insert j J) P) → P.Nonempty →
      ∃ P', MaxSynthPendingDepthDifferentiableTheory.CardSubmoduleCondition_3 (MaxSynthPendingDepthDifferentiableTheory.iteratedTower (Λ.card + c + 8) S * T ^ (8 * (S : ℝ) ^ 2 / e)) P P' ∧
        (MaxSynthPendingDepthDifferentiableTheory.MvPolynomialTotalDegreeCondition_21 ((2 * e) ^ S) J P' ∨ ∃ p' ∈ P', ∀ p ∈ P', g (Λ.piecewise p' p) = 0)

def SubmoduleCardCondition_6 : Prop :=
  ∀ (c : ℕ) (K : MaxSynthPendingDepthDifferentiableTheory.MvPolynomialSubringCondition c) (ι : Type) [Fintype ι] [DecidableEq ι] (S : ℕ) (L : List (MaxSynthPendingDepthDifferentiableTheory.submoduleInProof_4 ι)) (g : MaxSynthPendingDepthDifferentiableTheory.submoduleInProof_4 ι)
    (Λ : Finset ι) (T : ℝ) (P : Finset (ι → ℝ)), CardSubMembershipCondition K S L g Λ T P →
      (P.card : ℝ) ≤ MaxSynthPendingDepthDifferentiableTheory.iteratedTower (Λ.card + c + 11) S * T ^ (1 / (S : ℝ))

def isUnitIffEval (n h δ : ℕ) : ℕ := iteratedTower (4 * n + 19) (8 * δ + h + 6 * n + 16)
def submoduleBinaryPolynomial : Prop := ∀ n h : ℕ, 1 ≤ h → SubgroupMvPolynomialCondition_15 (isUnitIffEval n h) h n

def IntermediateFieldSubgroupCondition : Prop :=
  ∀ (n : ℕ) (K : IntermediateField ℚ ℂ) (subgroupInProof_8 : Finset (MvPolynomial (Fin n) K)) (T subgroupEquiv_3 : Finset (Fin n)) (a : Fin n → Fin n)
    (p : Fin n → ℂ), Countable K → (∀ i, 0 < (p i).im) → (∀ i ∈ subgroupEquiv_3, a i = i) → (∀ i, i ∉ subgroupEquiv_3 → a i ∈ T) →
    PolynomialSubgroupCondition (mvPolynomialInProof_169 subgroupInProof_8) a subgroupEquiv_3 p → ∃ (k : IntermediateField ℚ ℂ) (x : Fin n → ℂ) (J T1 I : Finset (Fin n)), K ≤ k ∧
      ElimInrCondition_2 k x J T1 I ∧ T1.card + ((J \ subgroupEquiv_3).image a).card ≤ I.card + T.card ∧ (∀ G ∈ subgroupInProof_8, aeval x G = 0) ∧
      ∀ G : MvPolynomial (Fin n) K, aeval x G = 0 → aeval (UnlikelyIntersections.ballInProof p) G = 0

structure OrderReductionHypotheses (A B : ℕ) (ν : ℕ → ℕ) (n : ℕ) : Prop where
  one : 1 ≤ A
  abc : IsogenyEstimates.NumberFieldAffineHeightCondition A B
  mono : Monotone ν
  le : ∀ x, x ≤ ν x
  finrankEqSubmodule : SubgroupMvPolynomialCondition_15 ν (4 * zilberPinkHeightsIdentity B) n

def Xb (ν : ℕ → ℕ) (A B D n δ : ℕ) : ℕ := (4 * A * D * ν (δ ^ ex n ^ (n + 1))) ^ (2 * zilberPinkHeightsIdentity B)
def IsNeronIsProperCondition {n : ℕ} (X : ℕ) (x : Fin n → ℂ) : Prop := ∃ i k, ∃ N ≤ X, JInvariantUnlikelyIntersections.ValuationSubmonoidCondition N x i k

def ModelClosedConditionCondition_2 : Prop :=
  ∀ (A B : ℕ) (ν : ℕ → ℕ) (n δ D r : ℕ) (K : IntermediateField ℚ ℂ) (x : Fin n → ℂ) (subgroupInProof_8 : Finset (MvPolynomial (Fin n) K)),
    OrderReductionHypotheses A B ν n → IntermediateFieldAdjoinCondition D K → 2 ≤ δ → (∀ i, IsAlgebraic K (x i)) → OfFunCondition_3 x r → r < n →
    (∀ G ∈ subgroupInProof_8, G.totalDegree ≤ δ ∧ aeval x G = 0) → IsNeronIsProperCondition ((4 * A * D * ν δ) ^ (2 * zilberPinkHeightsIdentity B)) x ∨
      ∃ (σ : ℂ →ₐ[K] ℂ) (T subgroupEquiv_3 : Finset (Fin n)) (a : Fin n → Fin n) (p : Fin n → ℂ), T.card ≤ r ∧ DepTauCardDepData T subgroupEquiv_3 a x ∧
        (∀ i, 0 < (p i).im) ∧ PolynomialSubgroupCondition (mvPolynomialInProof_169 subgroupInProof_8) a subgroupEquiv_3 p ∧ UnlikelyIntersections.ballInProof p = fun i => σ (x i)

def Core (al : Prop) : Prop :=
  ∀ (A B : ℕ) (ν : ℕ → ℕ) (n δ D r v : ℕ) (K : IntermediateField ℚ ℂ) (x : Fin n → ℂ), OrderReductionHypotheses A B ν n → IntermediateFieldAdjoinCondition D K → 2 ≤ δ →
    (al → ∀ i, IsAlgebraic K (x i)) → mvPolynomialInProof_2 K δ v x → OfFunCondition_3 x r → r + v < n + aevalLeMul K x → IsNeronIsProperCondition (Xb ν A B D n δ) x

def IdealMvPolynomialCondition_5 : Prop :=
  ∀ (A B : ℕ) (ν : ℕ → ℕ) (n δ D : ℕ) (K : IntermediateField ℚ ℂ) (p q : Ideal (MvPolynomial (Fin n) ℂ)), OrderReductionHypotheses A B ν n →
    IntermediateFieldAdjoinCondition D K → 2 ≤ δ → p.IsPrime → q.IsPrime → p ≤ q → MvPolynomialEvalCondition_10 K δ p → polynomialMvPolynomial_2 q < polynomialMvPolynomial_2 p →
      ∃ i k, ∃ N ≤ Xb ν A B D n δ, (∀ y ∈ mvPolynomialAeval_3 q, DiscriminantCondition N (y i) (y k)) ∧ ¬ ∀ y ∈ mvPolynomialAeval_3 p, DiscriminantCondition N (y i) (y k)

def subringInProof_3 {k ι : Type} [Field k] (K : Set k) (δ : ℕ) (S : Finset ι) (G : MvPolynomial ι k) : Prop :=
  G ≠ 0 ∧ G.totalDegree ≤ δ ∧ G.vars ⊆ S ∧ ∀ m, G.coeff m ∈ K

def SubfieldMvPolynomialCondition_3 : Prop :=
  ∀ (k ι : Type) [Field k] [Fintype ι] [DecidableEq ι] (n δ : ℕ) (K : Subfield k) (I : Finset ι) (G : ι → MvPolynomial ι k),
    Fintype.card ι ≤ n → n ≤ δ → 2 ≤ δ → (∀ j, j ∉ I → subringInProof_3 K δ (insert j I) (G j)) →
    ∃ (R : ι → MvPolynomial ι k) (Qs : Finset (Ideal (MvPolynomial ι k))), Qs.card ≤ δ ^ n ∧
      (∀ j, subringInProof_3 K δ I (R j) ∧ (j ∉ I → ∀ x, eval x (R j) ≠ 0 → {u | eval (Function.update x j u) (G j) = 0}.Finite)) ∧
      (∀ q' ∈ Qs, q'.IsPrime ∧ (∀ j, j ∉ I → G j ∈ q') ∧ (∀ F ∈ q', F.vars ⊆ I → F = 0) ∧ ∀ e F, δ ≤ e →
        subringInProof_3 K e Finset.univ F → F ∉ q' → ∃ R' ∈ q' ⊔ Ideal.span {F}, subringInProof_3 K (e ^ (2 * n + 4)) I R') ∧
      ∀ q : Ideal (MvPolynomial ι k), q.IsPrime → (∀ j, j ∉ I → G j ∈ q) → (∃ j, R j ∈ q) ∨ ∃ q' ∈ Qs, q' ≤ q

def IntermediateFieldIdealCondition_3 : Prop :=
  ∀ (n δ : ℕ) (K : IntermediateField ℚ ℂ) (f : ℕ → ℕ) (𝒬 : Set (Ideal (MvPolynomial (Fin n) ℂ))), n ≤ δ → 2 ≤ δ →
    Monotone f → (∀ x, x ≤ f x) → (∀ q ∈ 𝒬, q.IsPrime) →
    (∀ e q', δ ≤ e → q'.IsPrime → MvPolynomialEvalCondition_10 K e q' → ∃ Fs : Finset (MvPolynomial (Fin n) ℂ), Fs.card ≤ f e ∧
      (∀ F ∈ Fs, subringInProof_3 (K : Set ℂ) (f e) Finset.univ F ∧ F ∉ q') ∧ ∀ q ∈ 𝒬, q' < q → ∃ F ∈ Fs, F ∈ q) →
    𝒬.Finite ∧ 𝒬.ncard ≤ ((fun e => f e ^ 2 ^ (n + 5))^[n + 1] δ) ^ (n + 1) ^ 2 ∧
      ∀ q ∈ 𝒬, MvPolynomialEvalCondition_10 K ((fun e => f e ^ 2 ^ (n + 5))^[n + 1] δ) q

def IntermediateFieldIdealCondition : Prop :=
  ∀ (A B n e D : ℕ) (K : IntermediateField ℚ ℂ) (q : Ideal (MvPolynomial (Fin n) ℂ)), 1 ≤ A → IsogenyEstimates.NumberFieldAffineHeightCondition A B → IntermediateFieldAdjoinCondition D K →
    1 ≤ e → q.IsPrime → MvPolynomialEvalCondition_10 K e q → (∀ i c, IsCMImpl c → (∀ x ∈ mvPolynomialAeval_3 q, x i = c) → DiscriminantCondition_3 ((2 * A * D * e) ^ zilberPinkHeightsIdentity B : ℕ) c) ∧
      ∀ (i k : Fin n) (N : ℕ), (∃ x ∈ mvPolynomialAeval_3 q, ¬ IsCMImpl (x i)) → (∀ x ∈ mvPolynomialAeval_3 q, DiscriminantCondition N (x i) (x k)) →
        N ≤ (2 * A * D * e) ^ zilberPinkHeightsIdentity B

def rangeEqD (ν : ℕ → ℕ) (A B D n δ : ℕ) : ℕ := (4 * A * D * ν (δ ^ ex n ^ (n + 1))) ^ (zilberPinkHeightsIdentity B * 2 ^ (n + 10))

def IntermediateFieldIdealCondition_2 : Prop :=
  ∀ (A B : ℕ) (ν : ℕ → ℕ) (n δ D : ℕ) (K : IntermediateField ℚ ℂ) (p : Ideal (MvPolynomial (Fin n) ℂ)), OrderReductionHypotheses A B ν n →
    IntermediateFieldAdjoinCondition D K → n ≤ δ → 2 ≤ δ → MvPolynomialEvalCondition_9 K δ p → FormsNcardCondition K ((rangeEqD ν A B D n)^[n + 2] δ) p

structure SubmoduleMatrixFrameData : Prop where
  rel : MvPolynomialCardCondition
  lift : SubringMatrixCondition_3
  hMap_212 : MvPolynomialCardCondition → SubringMatrixCondition_3 → IntermediateFieldCountableCondition
  supportMemIdeal : MvPolynomialSpanBoundCondition
  emb : MvPolynomialSpanBoundCondition → IsAlgClosedAlgCondition
  hMap_274 : MvPolynomialSpanBoundCondition → IntermediateFieldCountableCondition → IntermediateFieldDerivationCondition
  aevalIdentity_6 : AlgebrCondition
  rat : AlgebrCondition → MvPolynomialAnalyticOnNhdCondition
  log : IsAlgClosedAlgCondition → MvPolynomialAevalCondition_5 → EncArrCondition
  phi : MvPolynomialAevalCondition_5
  wz : IntermediateFieldDerivationCondition → MvPolynomialAnalyticOnNhdCondition → EncArrCondition → MvPolynomialAevalCondition_5 → IntermediateFieldDisjointCondition
  aMemIntermediateField : IntermediateFieldDisjointCondition → MvPolynomialAevalCondition_5 → IdealMvPolynomialCondition_13
  fork : MvPolynomialCardCondition → SubringMatrixCondition_3 → SubfieldMvPolynomialCondition_3
  coeffEqSupport : MaxSynthPendingDepthDifferentiableTheory.CharZeroFamCondition → MaxSynthPendingDepthDifferentiableTheory.IsOfFinAddOrderLinearIndependent → SubmodulePiecewiseCondition
  low : MaxSynthPendingDepthDifferentiableTheory.CharZeroFamCondition → MaxSynthPendingDepthDifferentiableTheory.CountUniformBoundsCondition → SubfieldMvPolynomialCondition_3 → SubringSubCondition_3
  logLeFinrank : MaxSynthPendingDepthDifferentiableTheory.CharZeroFamCondition → SubmodulePiecewiseCondition → SubringSubCondition_3 → SubmoduleCardCondition_6
  finrankEqSubmodule : MaxSynthPendingDepthDifferentiableTheory.CharZeroFamCondition → ModularRelationBounds.K.GcdCondition_2 → SubmoduleCardCondition_6 → submoduleBinaryPolynomial
  fin : MvPolynomialEvalCondition_4
  acc : IsAlgClosedAlgCondition → MvPolynomialAnalyticOnNhdCondition → MvPolynomialAevalCondition_5 → MvPolynomialEvalCondition_4 → IntermediateFieldSubgroupCondition
  k2Impl : MatrixDetCondition_15 → AlgebraicIndependentIsAlgebraic_2 → ModelClosedConditionCondition_2
  k4 : ModelClosedConditionCondition_2 → IntermediateFieldSubgroupCondition → IntermediateFieldDisjointCondition → MvPolynomialAevalCondition_5 → Core True
  k1Impl : Core True → Core False
  oneMemPow : Core False → IdealMvPolynomialCondition_5
  tree : SubfieldMvPolynomialCondition_3 → IntermediateFieldIdealCondition_3
  subMemU : AlgebraicIndependentIsAlgebraic_2 → IntermediateFieldIdealCondition
  top : IntermediateFieldIdealCondition_3 → IdealMvPolynomialCondition_5 → MvPolynomialAevalCondition_5 → IntermediateFieldIdealCondition → IntermediateFieldIdealCondition_2
  num : submoduleBinaryPolynomial → IntermediateFieldIdealCondition_2 → IntermediateFieldIntermediateField

theorem hyperbolicGtAck (l : SubmoduleMatrixFrameData) : IdealMvPolynomialCondition_13 ∧ (MaxSynthPendingDepthDifferentiableTheory.CharZeroFamCondition → MaxSynthPendingDepthDifferentiableTheory.IsOfFinAddOrderLinearIndependent → MaxSynthPendingDepthDifferentiableTheory.CountUniformBoundsCondition → ModularRelationBounds.K.GcdCondition_2 → MatrixDetCondition_15 → AlgebraicIndependentIsAlgebraic_2 → submoduleBinaryPolynomial ∧ IntermediateFieldIntermediateField) :=
  have e := l.emb l.supportMemIdeal
  have r := l.rat l.aevalIdentity_6
  have w := l.wz (l.hMap_274 l.supportMemIdeal (l.hMap_212 l.rel l.lift)) r (l.log e l.phi) l.phi
  have f := l.fork l.rel l.lift
  ⟨l.aMemIntermediateField w l.phi, fun al coeffIffRange hy evalInProof h7 lo =>
    have p := l.finrankEqSubmodule al evalInProof (l.logLeFinrank al (l.coeffEqSupport al coeffIffRange) (l.low al hy f))
    ⟨p, l.num p (l.top (l.tree f) (l.oneMemPow (l.k1Impl (l.k4 (l.k2Impl h7 lo) (l.acc e r l.phi l.fin) w l.phi))) l.phi (l.subMemU lo))⟩⟩

end

end ModularOptimalSubvarieties
