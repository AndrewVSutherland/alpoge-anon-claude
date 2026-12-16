import P.TranscendenceValuations.ProjectiveEndomorphisms.GeneralPosition
import P.TranscendenceValuations.ProjectiveEndomorphisms.BinaryPolynomial
import P.TranscendenceValuations.ProjectiveLineMaps.BinaryPolynomial2
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ProjectiveDynamics.K
open MvPolynomial Module
open FunctionFieldHeights (AlgebraicClosureCarrier)
open ValuationHeightToolkit (colLeSpan Over valueGroupInProof)

variable {N : ℕ}
instance existsNumberFieldFinrank {ι : Type} [Fintype ι] (x : ι → AlgebraicClosureCarrier) : NumberField (IntermediateField.adjoin ℚ (Set.range x)) :=
  { to_finiteDimensional :=
      IntermediateField.finiteDimensional_adjoin fun a _ => (Algebra.IsAlgebraic.isAlgebraic a).isIntegral }
def aevalIdentity_28 {ι : Type} [Fintype ι] (x : ι → AlgebraicClosureCarrier) : ℝ :=
  Height.logHeight (fun i => (⟨x i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩ :
    IntermediateField.adjoin ℚ (Set.range x))) / finrank ℚ (IntermediateField.adjoin ℚ (Set.range x))
def affineHeightEqLogHeight (u : AlgebraicClosureCarrier) : ℝ := aevalIdentity_28 ![u, 1]
def computableGt_8 (a : Fin N → AlgebraicClosureCarrier) : ℝ := aevalIdentity_28 (mvPolynomialIsHomogeneous_2 a)
structure CastMatrixCondition (E : IntermediateField ℚ AlgebraicClosureCarrier) (p₀ D : ℕ) (θ : ℝ) where
  X : Type
  v : X → AbsoluteValue AlgebraicClosureCarrier ℝ
  τ : X → AlgebraicClosureCarrier ≃+* AlgebraicClosureCarrier
  M : (X → ℝ) →ₗ[ℝ] ℝ
  sumLeMul : ∀ x, IsNonarchimedean (v x)
  int : ∀ x (n : ℕ), 1 ≤ n → n ≤ p₀ → v x n = 1
  law : ∀ x a, τ x a ∈ E → v x a ≤ 1 → v x (τ x a - a) < 1
  completionIdentity : ∀ x a, (minpoly ℚ a).natDegree ≤ D → v x a < 1 → v x a ≤ Real.exp (-1)
  valuationIdentity_2 : ∀ x, ∃ ϖ, v x ϖ = Real.exp (-1)
  one : M 1 = 1
  pos : ∀ f : X → ℝ, (∀ x, 0 ≤ f x) → (∃ C, ∀ x, f x ≤ C) → 0 ≤ M f
  addGtCard : ∀ (r : ℕ) (A : Matrix (Fin r) (Fin r) AlgebraicClosureCarrier) (f : X → ℝ), A.det ≠ 0 → (∃ C, ∀ x, |f x| ≤ C) →
    (∀ x, f x ≤ ProjectiveLineDynamics.polynomialMvPolynomial_2 (v x) A) → θ * M f ≤ ∑ i, aevalIdentity_28 (A i) + r * Real.log r
def bbImpl (v : AbsoluteValue AlgebraicClosureCarrier ℝ) (u u' : AlgebraicClosureCarrier) : ℝ :=
  Real.log (max 1 (Real.exp 1 * (v (u - u') / (max (v u) 1 * max (v u') 1))))
variable {E : IntermediateField ℚ AlgebraicClosureCarrier} {p₀ D : ℕ} {θ : ℝ}
def CastMatrixCondition.distIdentity_32 (μ : CastMatrixCondition E p₀ D θ) (a b : μ.X → AlgebraicClosureCarrier) : ℝ := μ.M fun x => bbImpl (μ.v x) (a x) (b x)
def CastMatrixCondition.equivPerm_2 (μ : CastMatrixCondition E p₀ D θ) (c : μ.X → AlgebraicClosureCarrier) (ψ : (Fin N → AlgebraicClosureCarrier) → AlgebraicClosureCarrier) (a b : Fin N → AlgebraicClosureCarrier) : ℝ :=
  μ.distIdentity_32 (fun x => (μ.τ x).symm (c x * ψ (μ.τ x ∘ a))) fun x => c x * ψ b
def ExpExpSymCondition (E : IntermediateField ℚ AlgebraicClosureCarrier) (T : ℕ) (ψ : (Fin N → AlgebraicClosureCarrier) → AlgebraicClosureCarrier) (B : colIdentityMemValuationSubring N) : Prop := ∃ A : colIdentityMemValuationSubring N, subringMvPolynomial_3 E A ∧ subringMvPolynomial_3 E B ∧
  A.totalDegree ≤ T ∧ B.totalDegree ≤ T ∧ ∀ y, eval y B ≠ 0 → ψ y = eval y A / eval y B
def BinaryPolynomialTotalDegreeCondition_2 {Ω : Type} [Field Ω] [Algebra AlgebraicClosureCarrier Ω] (ξ η : Fin N → Ω) (k : ℕ) (P : (Fin N → AlgebraicClosureCarrier) → (Fin N → AlgebraicClosureCarrier) → Prop) : Prop :=
  ∀ q : BinaryPolynomialImpl N, q.totalDegree ≤ k → aeval (Sum.elim ξ η) q ≠ 0 → ∃ a b, P a b ∧
    colLeSpan AlgebraicClosureCarrier (Sum.elim ξ η) ≤ colLeSpan AlgebraicClosureCarrier (Sum.elim a b) ∧ eval (Sum.elim a b) q ≠ 0
def subringInProof_5 (Φ : FunctionFieldHeights.EncPrimrecCondition AlgebraicClosureCarrier N) (H : ℝ) (a : Fin N → AlgebraicClosureCarrier) : Prop := den Φ a ≠ 0 ∧ computableGt_8 a ≤ H ∧ computableGt_8 (arithmeticActionImpl Φ a) ≤ H
def matrixInProof_24 (Φ : FunctionFieldHeights.EncPrimrecCondition AlgebraicClosureCarrier N) (U : ℝ) (a : Fin N → AlgebraicClosureCarrier) : Prop := den Φ a ≠ 0 ∧ computableGt_8 a ≤ computableGt_8 (arithmeticActionImpl Φ a) + U
def fderivEqAdd (f : FunctionFieldHeights.EncPrimrecCondition AlgebraicClosureCarrier N) (A : colIdentityMemValuationSubring N) (m : ℕ) (y : Fin N → AlgebraicClosureCarrier) : AlgebraicClosureCarrier := eval y A / den f y ^ m
def SubmoduleLiftCondition (f : FunctionFieldHeights.EncPrimrecCondition AlgebraicClosureCarrier N) (n₀ : ℕ) {n : ℕ} (A : Fin n → colIdentityMemValuationSubring N) (m : ℕ) : Prop := ∀ v : AbsoluteValue AlgebraicClosureCarrier ℝ,
  IsNonarchimedean v → (∀ j : ℕ, 1 ≤ j → j ≤ n₀ → v j = 1) → ∀ y y', den f y ≠ 0 → den f y' ≠ 0 → arithmeticActionImpl f y = arithmeticActionImpl f y' →
    (∀ i, ∃ u, v (fderivEqAdd f (A i) m y - u) < v u ∧ v (fderivEqAdd f (A i) m y' - u) < v u) → y = y'
def Lift {K : Type} [Field K] {e : ℕ} (σ : K →+* AlgebraicClosureCarrier) (f : EncPrimrecCondition K N e) (g : FunctionFieldHeights.EncPrimrecCondition AlgebraicClosureCarrier N) : Prop :=
  g.d = e ∧ ∀ i, g.F i = map σ (f.F i)

structure SubmoduleParSubalgebraMatrixBindData (L : Type) [Field L] [NumberField L] (p₀ : ℕ) where
  S : Finset (NumberField.FinitePlace L)
  p : NumberField.FinitePlace L → ℕ
  τ : NumberField.FinitePlace L → L ≃+* L
  prime : ∀ w ∈ S, (p w).Prime ∧ p₀ < p w ∧ w (p w : L) < 1
  law : ∀ w ∈ S, ∀ a, w (τ w a) = w a ∧ (w a ≤ 1 → w (τ w a - a) < 1)
def SecNilIsNilpotentSecData {K : Type} [Field K] (σ σ' : K →+* AlgebraicClosureCarrier) (p₀ : ℕ) (θ : ℝ) : Prop := ∀ Y : Finset AlgebraicClosureCarrier,
  ∃ (L : Type) (_ : Field L) (_ : NumberField L) (j : L →+* AlgebraicClosureCarrier) (s s' : K →+* L), j.comp s = σ ∧ j.comp s' = σ' ∧
    (∀ y ∈ Y, y ∈ j.range) ∧ ∃ Λ : SubmoduleParSubalgebraMatrixBindData L p₀, (∀ w ∈ Λ.S, ∀ a, Λ.τ w (s a) = s' a) ∧
      θ * finrank ℚ L ≤ ∑ w ∈ Λ.S, -Real.log (w (Λ.p w : L))

def NumberFieldCondition_11 : Prop := (∀ (L ι : Type) [Field L] [NumberField L] [Fintype ι] (j : L →+* AlgebraicClosureCarrier) (x : ι → L),
    aevalIdentity_28 (j ∘ x) = Height.logHeight x / finrank ℚ L) ∧
  (∀ N (a : Fin N → AlgebraicClosureCarrier), 0 ≤ computableGt_8 a ∧ (∀ l, affineHeightEqLogHeight (a l) ≤ computableGt_8 a) ∧ ∀ H : ℝ, (∀ l, affineHeightEqLogHeight (a l) ≤ H) → computableGt_8 a ≤ N * H) ∧
  ∀ (ι : Type) (s : Finset ι) (u : AlgebraicClosureCarrier) (t : ι → AlgebraicClosureCarrier) (H : ℝ), affineHeightEqLogHeight u ≤ H → (∀ i ∈ s, affineHeightEqLogHeight (t i) ≤ H) →
    affineHeightEqLogHeight (∑ i ∈ s, (u - t i)) ≤ s.card * (2 * H + 2)
def MvPolynomialSubgroupCondition_30 : Prop := ∀ (K : Type) [Field K] [NumberField K] (σ σ' : K →+* AlgebraicClosureCarrier) (p₀ D : ℕ) (θ : ℝ)
  (E : IntermediateField ℚ AlgebraicClosureCarrier) [FiniteDimensional ℚ E], 0 < θ → 1 ≤ D → SecNilIsNilpotentSecData σ σ' p₀ θ → ∃ μ : CastMatrixCondition E p₀ D (θ / D), ∀ x a, μ.τ x (σ a) = σ' a
def SubmoduleMvPolynomialCondition_2 : Prop := ∀ (K : Type) [Field K] (p₀ : ℕ) (θ : ℝ) (σ σ' : K →+* AlgebraicClosureCarrier), SecNilIsNilpotentSecData σ σ' p₀ θ → SecNilIsNilpotentSecData σ' σ p₀ θ
def SubsemiringDepCondition : Prop := ∀ (K : Type) [Field K] [NumberField K] (p₀ : ℕ) (θ : ℝ) (K₁ : IntermediateField ℚ K), 0 ≤ θ →
  (∀ σ σ' : K →+* AlgebraicClosureCarrier, SecNilIsNilpotentSecData σ σ' p₀ θ → ∀ a ∈ K₁, σ a = σ' a) →
    logNumberField K₁ ≤ (finrank ℚ K : ℝ) ^ 2 * ((finrank ℚ K : ℝ) ^ 2 * θ + 2 * p₀)
def DistIdentityFiniteDimensional : Prop := ∀ E p₀ D θ (μ : CastMatrixCondition E p₀ D θ), (∀ a b, μ.distIdentity_32 a b = μ.distIdentity_32 b a) ∧
  (∀ a b c, μ.distIdentity_32 a c ≤ μ.distIdentity_32 a b + μ.distIdentity_32 b c) ∧ ∀ [FiniteDimensional ℚ E],
    finrank ℚ E ^ 2 ≤ D → ∀ u : μ.X → AlgebraicClosureCarrier, (∀ x, u x ∈ E) → μ.distIdentity_32 (fun x => (μ.τ x).symm (u x)) u = 0
def ExceptionalGeneralPositionCondition : Prop := ∀ E p₀ D θ (μ : CastMatrixCondition E p₀ D θ) [FiniteDimensional ℚ E] (M : ℕ), 0 < θ → 1 ≤ M →
  finrank ℚ E ≤ D → ∃ c : Fin (2 * M + 1) → μ.X → AlgebraicClosureCarrier, (∀ i x, c i x ∈ E) ∧ ∀ (J : Type) (s : Finset J) (u t : J → AlgebraicClosureCarrier)
    (H ε : ℝ), (∀ j ∈ s, u j ∈ E ∧ u j ≠ 0 ∧ affineHeightEqLogHeight (u j) ≤ H ∧ ∀ i, μ.distIdentity_32 (fun x => c i x * u j) (fun x => c i x * t j) ≤ ε) →
    s.card * ((2 * M + 1) * ε + (2 * H + 4) / (θ * M)) < 1 → ∃ x, ∀ j ∈ s, μ.v x (t j - u j) < μ.v x (u j)
def MatrixDetCondition_7 : Prop := ∀ N, ∃ c : ℕ, ∀ E p₀ D θ (μ : CastMatrixCondition E p₀ D θ) [FiniteDimensional ℚ E]
  (Φ Φ' : FunctionFieldHeights.EncPrimrecCondition AlgebraicClosureCarrier N) (Ω : Type) [Field Ω] [Algebra AlgebraicClosureCarrier Ω] (ξ η : Fin N → Ω) (R : ℕ) (H β₀ : ℝ) (cc : μ.X → AlgebraicClosureCarrier) ψ B,
  2 ≤ R → R ^ c ≤ Φ.d → Φ'.d = Φ.d → finrank ℚ E ≤ R → 1 ≤ H → H ≤ θ * R → AlgebraicIndependentIntermediate ξ → ExpExpSymCondition E R ψ B → aeval η B ≠ 0 →
  BinaryPolynomialTotalDegreeCondition_2 ξ η (Φ.d ^ c) (fun a b => subringInProof_5 Φ H a ∧ subringInProof_5 Φ' H b ∧ μ.equivPerm_2 cc ψ a b ≤ β₀) → ∃ q : BinaryPolynomialImpl N, q.totalDegree ≤ Φ.d ^ c ∧
    aeval (Sum.elim ξ η) q ≠ 0 ∧ ∀ a b, colLeSpan AlgebraicClosureCarrier (Sum.elim ξ η) ≤ colLeSpan AlgebraicClosureCarrier (Sum.elim a b) → eval (Sum.elim a b) q ≠ 0 →
      subringInProof_5 Φ H a → subringInProof_5 Φ' H b → μ.equivPerm_2 cc ψ a b ≤ β₀ + 1 / R
def PlaceGenusCondition : Prop := ∀ N, ∃ c : ℕ, ∀ (S : Set (BinaryPolynomialImpl N)) (Φ Φ' : FunctionFieldHeights.EncPrimrecCondition AlgebraicClosureCarrier N) (Ω : Type) [Field Ω] [Algebra AlgebraicClosureCarrier Ω]
  (ξ η : Fin N → Ω) (R : ℕ) (U h₀ : ℝ), 2 ≤ R → R ^ c ≤ Φ.d → Φ'.d = Φ.d → 1 ≤ U → 0 ≤ h₀ → TotalDegreeTopCondition S R → Top S (Sum.elim ξ η) →
  AlgebraicIndependentIntermediate ξ → (∀ l, AlgImpl AlgebraicClosureCarrier ξ (η l)) →
  BinaryPolynomialTotalDegreeCondition_2 ξ η (Φ.d ^ c) (fun a b => matrixInProof_24 Φ U a ∧ matrixInProof_24 Φ' U b ∧ computableGt_8 (arithmeticActionImpl Φ a) ≤ U ∧ ∀ l, affineHeightEqLogHeight (arithmeticActionImpl Φ' b l) ≤ h₀) →
  ∃ q : BinaryPolynomialImpl N, q.totalDegree ≤ Φ.d ^ c ∧ aeval (Sum.elim ξ η) q ≠ 0 ∧ ∀ a b,
    colLeSpan AlgebraicClosureCarrier (Sum.elim ξ η) ≤ colLeSpan AlgebraicClosureCarrier (Sum.elim a b) → eval (Sum.elim a b) q ≠ 0 → matrixInProof_24 Φ U a → matrixInProof_24 Φ' U b →
      ∀ l, affineHeightEqLogHeight (arithmeticActionImpl Φ' b l) ≤ (1 + 1 / R) * h₀ + R ^ c * (U + computableGt_8 (arithmeticActionImpl Φ a))
def NumberFieldGeneralPositionCondition : Prop := ∀ N, ∃ c : ℕ, ∀ (K : Type) [Field K] [NumberField K] (e : ℕ) (f : EncPrimrecCondition K N e) (X Y : Set (MvPolynomialCarrier K N)) (U : ℝ),
  2 ≤ e → 1 ≤ U → f.IdealMvPolynomialBaseDenData X Y → SubmoduleCondition U X → SubmoduleCondition U Y → GeneralPositionImpl (e ^ c) X → ∀ σ g, Lift σ f g → ∀ a, den g a ≠ 0 →
    e * computableGt_8 a ≤ computableGt_8 (arithmeticActionImpl g a) + e ^ c * U
def PolynomialNatDegreeCondition : Prop := ∀ N, ∃ c : ℕ, ∀ (K : Type) [Field K] [NumberField K] (e : ℕ) (f : EncPrimrecCondition K N e) (X Y : Set (MvPolynomialCarrier K N)) (U : ℝ),
  2 ≤ e → 1 ≤ U → f.IdealMvPolynomialBaseDenData X Y → SubmoduleCondition U X → SubmoduleCondition U Y → GeneralPositionImpl (e ^ c) X → ∃ (n m : ℕ) (A : Fin n → MvPolynomial (Fin N) K),
    n ≤ e ^ c ∧ m ≤ e ^ c ∧ (∀ i, A i ≠ 0 ∧ (A i).totalDegree ≤ e ^ c) ∧ ∀ σ g, Lift σ f g →
      SubmoduleLiftCondition g (e ^ c) (fun i => map σ (A i)) m ∧ ∀ (a : Fin N → K) (t : K), t • mvPolynomialIsHomogeneous_2 a ∈ X → ∀ i,
        affineHeightEqLogHeight (fderivEqAdd g (map σ (A i)) m (σ ∘ a)) ≤ e ^ c * U

def fixedFieldMemIcc {Ω : Type} [Field Ω] [Algebra AlgebraicClosureCarrier Ω] (f : ℕ → FunctionFieldHeights.EncPrimrecCondition AlgebraicClosureCarrier N) (j : ℕ) (a : Fin N → Ω) (n : ℕ) : Fin N → Ω :=
  Nat.rec a (fun n b => arithmeticActionImpl (f (j + n)) b) n
def SubringLamCondition {Ω : Type} [Field Ω] [Algebra AlgebraicClosureCarrier Ω] (f : ℕ → FunctionFieldHeights.EncPrimrecCondition AlgebraicClosureCarrier N) (j n : ℕ) (a : Fin N → Ω) : Prop :=
  ∀ i < n, den (f (j + i)) (fixedFieldMemIcc f j a i) ≠ 0
structure AddMonoidAlgebraCondition (N L W c₀ p₀ : ℕ) where
  (D : ℕ) (θ U : ℝ)
  E : IntermediateField ℚ AlgebraicClosureCarrier
  μ : CastMatrixCondition E p₀ D θ
  fin : FiniteDimensional ℚ E
  (f f' : ℕ → FunctionFieldHeights.EncPrimrecCondition AlgebraicClosureCarrier N)
  Dg : (Fin N → AlgebraicClosureCarrier) → (Fin N → AlgebraicClosureCarrier) → Prop
  (n m : ℕ → ℕ)
  A : ∀ j, Fin (n j) → colIdentityMemValuationSubring N
  hFinrankBound_2 : finrank ℚ E ≤ W ∧ finrank ℚ E ^ 2 ≤ D
  hU : 1 ≤ U ∧ U ≤ θ * W ^ c₀
  deg : ∀ j < L, W ≤ (f j).d ∧ (f j).d ≤ W ^ 2 ∧ (f' j).d = (f j).d ∧ ∀ i, subringMvPolynomial_3 E ((f' j).F i)
  cr : ∀ j < L, ∀ a, (den (f j) a ≠ 0 → W * computableGt_8 a ≤ computableGt_8 (arithmeticActionImpl (f j) a) + U) ∧
    (den (f' j) a ≠ 0 → W * computableGt_8 a ≤ computableGt_8 (arithmeticActionImpl (f' j) a) + U)
  ringHomDFunLike : ∀ j < L, n j ≤ W ^ c₀ ∧ m j ≤ W ^ c₀ ∧ SubmoduleLiftCondition (f' j) (W ^ c₀) (A j) (m j) ∧
    ∀ i, subringMvPolynomial_3 E (A j i) ∧ (A j i).totalDegree ≤ W ^ c₀
  dg : ∀ a b, Dg a b → SubringLamCondition f 0 L a ∧ SubringLamCondition f' 0 L b ∧ ∀ j ≤ L, computableGt_8 (fixedFieldMemIcc f 0 a j) ≤ U ∧ computableGt_8 (fixedFieldMemIcc f' 0 b j) ≤ U ∧
    (∀ l, fixedFieldMemIcc f 0 a j l ∈ E ∧ fixedFieldMemIcc f' 0 b j l ∈ E) ∧ (∀ x, μ.τ x ∘ fixedFieldMemIcc f 0 a j = fixedFieldMemIcc f' 0 b j) ∧
    (j < L → ∀ i, eval (fixedFieldMemIcc f' 0 b j) (A j i) ≠ 0 ∧ affineHeightEqLogHeight (fderivEqAdd (f' j) (A j i) (m j) (fixedFieldMemIcc f' 0 b j)) ≤ U)
def SubringPullCondition : Prop := ∀ N c₀, ∃ L k : ℕ, ∀ W, k ≤ W → ∀ w : AddMonoidAlgebraCondition N L W c₀ (W ^ k), ∃ (q q' : colIdentityMemValuationSubring N) (G : Fin N → colIdentityMemValuationSubring N), q ≠ 0 ∧
  q' ≠ 0 ∧ q.totalDegree ≤ W ^ k ∧ q'.totalDegree ≤ W ^ k ∧ (∀ l, (G l).totalDegree ≤ W ^ k) ∧
    ∀ a b, w.Dg a b → eval a q ≠ 0 → eval b q' ≠ 0 → ∀ l, eval a q * b l = eval a (G l)
def SubmoduleSizeNumberFieldCondition : Prop := submonoidInProof → MvPolynomialTopCondition → BinaryPolynomialTopCondition → BinaryPolynomialTotalDegreeCondition → IsAlgClosedDenCondition → BinaryPolynomialIsAlgClosedCondition → CharZeroIsAlgClosedCondition → IntermediateFieldIsAlgClosed → IsAlgClosedAlgCondition → NumberFieldCondition_11 → DistIdentityFiniteDimensional → ExceptionalGeneralPositionCondition → MatrixDetCondition_7 → PlaceGenusCondition → SubringPullCondition
def subgroupInProof_44 : Prop := NumberFieldCondition_11 → MvPolynomialSubgroupCondition_30 → SubmoduleMvPolynomialCondition_2 → SubsemiringDepCondition → NumberFieldGeneralPositionCondition → PolynomialNatDegreeCondition → SubringPullCondition → ∀ N, ModelSequenceOfBlowupsCondition_2 N

end ProjectiveDynamics.K
