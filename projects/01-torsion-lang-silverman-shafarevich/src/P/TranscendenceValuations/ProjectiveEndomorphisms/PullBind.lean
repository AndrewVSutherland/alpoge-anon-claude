import P.TranscendenceValuations.ProjectiveEndomorphisms.UniformCondition
import P.TranscendenceValuations.ProjectiveEndomorphisms.NumberFieldCardCondition
import P.TranscendenceValuations.CurveOrbitPoints.PushNotPrePos
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace EffectiveElimination.C
open MvPolynomial Module Matrix ProjectiveDynamics.CurveOrbitUltraproduct
open FunctionFieldHeights (AlgebraicClosureCarrier addSubmonoidInProof SubfieldWittVectorCondition)
open ValuationHeightToolkit (affineHeightImpl)
noncomputable section

abbrev subringInProof_17 (N : ℕ) : Type := FunctionFieldHeights.EncPrimrecCondition AlgebraicClosureCarrier N
abbrev AddSubmonoidSubmoduleCarrier (N : ℕ) : Type := addSubmonoidInProof AlgebraicClosureCarrier N
abbrev SubmoduleSubringCarrier (N : ℕ) : Type := Fin (N + 1) → AlgebraicClosureCarrier
def submoduleInProof_22 (f : subringInProof_17 2) (y : SubmoduleSubringCarrier 2) : Prop := ∃ (m n : ℕ) (c : AlgebraicClosureCarrier), m < n ∧ f.eNNRealIdentity^[n] y = c • f.eNNRealIdentity^[m] y
def dualNumber (f : subringInProof_17 2) (g : GL (Fin 3) AlgebraicClosureCarrier) (U : ℝ) : Prop := ∀ y, submoduleInProof_22 f y → affineHeightImpl (g.1 *ᵥ y) ≤ U
def homogeneousComponentEqBind (A : AddSubmonoidSubmoduleCarrier 2) : ℝ := affineHeightImpl fun α : A.support => A.coeff α
def subringInProof_5 (f : subringInProof_17 2) (H : ℝ) : Prop := 2 ≤ f.d ∧ 1 ≤ H ∧ dualNumber f 1 H ∧ ∀ i α, affineHeightImpl ![1, (f.F i).coeff α] ≤ H
def intermediateFieldAlgebraicNumbers_2 (k : ℕ) (A : AddSubmonoidSubmoduleCarrier 2) : Prop := SubfieldWittVectorCondition A ∧ A.totalDegree ≤ k
def MvPolynomialIsHomogeneousCondition (e : ℕ) (A : Fin 2 → AddSubmonoidSubmoduleCarrier 2) : Prop := ∀ i, (A i).IsHomogeneous e
def PullBindCondition (f : subringInProof_17 2) (e : ℕ) (A : Fin 2 → AddSubmonoidSubmoduleCarrier 2) (ψ : subringInProof_17 1) : Prop := MvPolynomialIsHomogeneousCondition e A ∧ ψ.d = f.d ∧ ∀ i, f.pull (A i) = bind₁ A (ψ.F i)
def MvPolynomialInlCarrier {κ : Type} [Field κ] (A B : Fin 2 → addSubmonoidInProof κ 2) : Prop := ¬ AlgebraicIndependent κ ![finrankIdentity (A 0) (A 1), finrankIdentity (B 0) (B 1)]
def matrixInProof_16 (k : ℕ) (ι : Fin 3 → AddSubmonoidSubmoduleCarrier 1) (A : Fin 2 → AddSubmonoidSubmoduleCarrier 2) : Prop := ∃ (k' : ℕ) (a : Fin 2 → AddSubmonoidSubmoduleCarrier 1), k' ≤ k ∧ a ≠ 0 ∧
  (∀ i, (a i).IsHomogeneous k') ∧ ∑ i, a i * bind₁ ι (A i) = 0
def ZsImpl (ι : Fin 3 → AddSubmonoidSubmoduleCarrier 1) (A : AddSubmonoidSubmoduleCarrier 2) : Set colIdentityMemValuationSubring := {a | eval (mvPolynomialEqAeval ι a.rep) A = 0}
def IsCompactIndLinearIndependentYData (ι : Fin 3 → AddSubmonoidSubmoduleCarrier 1) (t : SubmoduleSubringCarrier 1) : Prop := ¬ LinearIndependent AlgebraicClosureCarrier fun (s : Fin 2) (i : Fin 3) => eval t (pderiv s (ι i))
def PrimePullCondition (f : subringInProof_17 2) (E : AddSubmonoidSubmoduleCarrier 2) (L : ℕ) : Prop := Prime E ∧ SubfieldWittVectorCondition E ∧
  ∀ s t, s < t → t ≤ L → ∀ V, Prime V → E ∣ (f.pow s).pull V → ¬ E ∣ (f.pow t).pull V
def SubIffFamCondition (β : ℕ) (E : Fin 4 → AddSubmonoidSubmoduleCarrier 2) : Prop := (∀ i, Prime (E i) ∧ intermediateFieldAlgebraicNumbers_2 β (E i)) ∧ ∀ i j, E i ∣ E j → i = j
def PullAddSubmonoidCondition (f : subringInProof_17 2) (J β : ℕ) (H : ℝ) : Prop := ∃ E V : Fin 4 → AddSubmonoidSubmoduleCarrier 2, SubIffFamCondition β E ∧
  ∀ i, intermediateFieldAlgebraicNumbers_2 β (V i) ∧ homogeneousComponentEqBind (V i) ≤ H ∧ E i ∣ (f.pow J).pull (V i)
def MvPolynomialCardCondition_2 {κ Ω : Type} [Field κ] [Field Ω] [Algebra κ Ω] (f : FunctionFieldHeights.EncPrimrecCondition κ 2) (b n : ℕ) (q : addSubmonoidInProof Ω 2) : Prop :=
  SubfieldWittVectorCondition q ∧ ∀ i ≤ n, ∃ r, SubfieldWittVectorCondition r ∧ r.totalDegree ≤ b ∧ q ∣ ProjectiveDynamics.CurveOrbitUltraproduct.up Ω (f.pow i) r
structure submoduleInProof_7 (E : Fin 4 → AddSubmonoidSubmoduleCarrier 2) (e r : ℕ) (M : Fin (r + 3) → AddSubmonoidSubmoduleCarrier 2) : Prop where
  mon : ∀ k, ∃ (c : AlgebraicClosureCarrier) (a : Fin 4 → ℕ), c ≠ 0 ∧ M k = C c * ∏ i, E i ^ a i
  hom : ∀ k, (M k).IsHomogeneous e
  sum : ∑ k, M k = 0
  ind : LinearIndependent AlgebraicClosureCarrier fun k : Fin (r + 2) => M k.succ
def starIdentity {r : ℕ} (M : Fin (r + 3) → AddSubmonoidSubmoduleCarrier 2) : Fin 2 → AddSubmonoidSubmoduleCarrier 2 := ![M 1, M 2]
def xiImpl (A : Fin 2 → AddSubmonoidSubmoduleCarrier 2) (G : AddSubmonoidSubmoduleCarrier 2) : AddSubmonoidSubmoduleCarrier 2 := (of fun i j : Fin 3 => pderiv j (![A 0, A 1, G] i)).det
def primeInProof (A H : Fin 2 → AddSubmonoidSubmoduleCarrier 2) : Fin 2 → AddSubmonoidSubmoduleCarrier 2 := ![xiImpl A (H 0) * H 1, xiImpl A (H 1) * H 0]
def PrimeCondition_16 (A : Fin 2 → AddSubmonoidSubmoduleCarrier 2) (E : AddSubmonoidSubmoduleCarrier 2) : Prop := ∃ c : Fin 2 → AlgebraicClosureCarrier, c ≠ 0 ∧ E ∣ ∑ i, c i • A i
def ValuationSubringIntermediateField (A H : Fin 2 → AddSubmonoidSubmoduleCarrier 2) : Prop := (∀ i, Prime (H i) ∧ SubfieldWittVectorCondition (H i) ∧ ¬ H i ∣ xiImpl A (H i)) ∧ ¬ H 0 ∣ H 1

def ex (δ : ℕ) : ℕ := T (220 * δ) δ
structure Dt (δ n : ℕ) : Type 1 where
  K : Type
  [detIdentity_2 : Field K]
  [existsNumberFieldFinrank : NumberField K]
  f : ProjectiveDynamics.MvPolynomialIsHomogeneousAlgebraic K δ
  σ : K →+* AlgebraicClosureCarrier
  (D J : ℕ)
  C : ProjectiveDynamics.StepBindBindData f σ n D (n * (finrank ℚ K * D) ^ ex δ) (3 * J)
  g : GL (Fin 3) AlgebraicClosureCarrier
  (U τ : ℝ)
  factorialBound : n * D ^ ex δ ≤ δ ^ J
  one : 1 ≤ τ ∧ 1 ≤ U
  flat : ProjectiveDynamics.Flat f σ g U
  low : ∀ j ≤ 3 * J, ProjectiveDynamics.SubmoduleCondition τ (C.X j)
  supportLeLog : ¬ ∃ g', ProjectiveDynamics.Flat f σ g' (n * (D : ℝ) ^ ex δ * (τ + U / (δ : ℝ) ^ J))
attribute [instance] Dt.detIdentity_2 Dt.existsNumberFieldFinrank
structure HasDerivAtCondition (f : subringInProof_17 2) (R : ℕ) where
  m : ℕ → ℕ
  ι : ℕ → Fin 3 → AddSubmonoidSubmoduleCarrier 1
  q : ℕ → AddSubmonoidSubmoduleCarrier 2
  φ : ℕ → subringInProof_17 1
  pr : ∀ j, PrImpl (m j) (ι j) (q j)
  step : ∀ j < R, (φ j).d * m (j + 1) = f.d * m j ∧ (φ j).d ≤ f.d ^ 2 ∧
    ∃ c : AlgebraicClosureCarrier, c ≠ 0 ∧ ∀ i, (φ j).pull (ι (j + 1) i) = C c * bind₁ (ι j) (f.F i)
  ne : ∀ i ≤ R, ∀ j ≤ R, q i ∣ q j → i = j
structure subringMvPolynomial_2 (f : subringInProof_17 2) (n J : ℕ) extends HasDerivAtCondition f (3 * J) where
  D : ℕ
  (U θ : ℝ)
  X : ℕ → Set (SubmoduleSubringCarrier 1)
  smImpl : subringInProof_5 f U
  le : ∀ j ≤ 3 * J, m j ≤ D
  factorialBound : n * D ^ ex f.d ≤ f.d ^ J
  pos : 1 ≤ θ
  gen : ∀ j ≤ 3 * J, ProjectiveDynamics.GeneralPositionImpl (n * D) (X j)
  maps : ∀ j < 3 * J, ∀ t ∈ X j, ∃ c : AlgebraicClosureCarrier, c ≠ 0 ∧ c • (φ j).eNNRealIdentity t ∈ X (j + 1)
  low : ∀ j ≤ 3 * J, ∀ t ∈ X j, affineHeightImpl t ≤ θ
  t1 : ∀ j ≤ 2 * J, ∀ (k : ℕ) V, intermediateFieldAlgebraicNumbers_2 k V → homogeneousComponentEqBind V ≤ k * U → ¬ q (j + J) ∣ V → ∀ t,
    eval (mvPolynomialEqAeval (ι j) t) ((f.pow J).pull V) = 0 → affineHeightImpl t ≤ (k + 2) ^ 3 * θ
  t2 : ∀ i ≤ 2 * J, ∀ j ≤ 2 * J, i ≠ j → ∀ t, eval (mvPolynomialEqAeval (ι j) t) (q i) = 0 → affineHeightImpl t ≤ θ
  t3Impl : ∀ j ≤ 2 * J, ∀ k ≤ J, ∀ t, IsCompactIndLinearIndependentYData (fun i => bind₁ (ι j) ((f.pow k).F i)) t → affineHeightImpl t ≤ θ
  one : ∀ j ≤ 3 * J, ∀ (l k : ℕ) (G : AddSubmonoidSubmoduleCarrier 2) (Z : Set (SubmoduleSubringCarrier 2)), 0 < l → intermediateFieldAlgebraicNumbers_2 k G → k * f.d ^ l ≤ n → (∀ y ∈ Z, eval y G = 0) →
    (∀ y ∈ Z, ∀ c : AlgebraicClosureCarrier, c • y ∈ Z) → (∀ y, y ∈ Z ↔ (f.pow l).eNNRealIdentity y ∈ Z) → {a : colIdentityMemValuationSubring | mvPolynomialEqAeval (ι j) a.rep ∈ Z}.Subsingleton
  fx : ∀ l e A ψ, 0 < l → T 40 (f.d + l + e) ≤ n → PullBindCondition (f.pow l) e A ψ → ∀ j ≤ 3 * J, matrixInProof_16 0 (ι j) A
  supportLeLog : ∀ g, ¬ dualNumber f g (n * D * θ)
def subringMvPolynomial_2.PrimrecPrimrecRelCondition {f n J} (c : subringMvPolynomial_2 f n J) (k : ℕ) (A : Fin 2 → AddSubmonoidSubmoduleCarrier 2) (j : ℕ) : Prop :=
  ProjectiveDynamics.subalgebraMvPolynomial k (c.X j) fun t => affineHeightImpl (fun i => eval (mvPolynomialEqAeval (c.ι j) t) (A i)) ≤ k * c.D * c.θ

def NumberFieldSubringCondition : Prop := ∀ (K : Type) [Field K] [NumberField K] (δ n D m l e : ℕ) (f : ProjectiveDynamics.MvPolynomialIsHomogeneousAlgebraic K δ) (σ : K →+* AlgebraicClosureCarrier) (C : ProjectiveDynamics.IdealIndRenameBindData σ m)
  (X : Set (ProjectiveDynamics.MvPolynomialCarrier K 1)) (F : subringInProof_17 2) A ψ, 2 ≤ δ → F.d = δ → (∀ i, F.F i = map σ (f.F i)) → m ≤ D →
  ProjectiveDynamics.GeneralPositionImpl (n * (finrank ℚ K * D) ^ 1100) X → (∀ t ∈ X, f.submoduleInProof_22 fun i => eval t (C.ι i)) → 0 < l → T 40 (δ + l + e) ≤ n →
  PullBindCondition (F.pow l) e A ψ → matrixInProof_16 0 (fun i => map σ (C.ι i)) A
def submoduleInProof_70 : Prop := ∀ δ n, 2 ≤ δ → T 30 δ ≤ n → ∀ d : Dt δ (n * n), ∃ f : subringInProof_17 2, f.d = δ ∧ Nonempty (subringMvPolynomial_2 f n d.J)
def IntermediateFieldGeneralType : Prop := ∀ f R (c : HasDerivAtCondition f R) j k, j + k ≤ R → (comp (fun i => c.φ (j + i)) k).d * c.m (j + k) = f.d ^ k * c.m j ∧
  ∃ a : AlgebraicClosureCarrier, a ≠ 0 ∧ ∀ i, (comp (fun i => c.φ (j + i)) k).pull (c.ι (j + k) i) = C a * bind₁ (c.ι j) ((f.pow k).F i)
def SubringPullCondition_2 : Prop := ∀ (F : subringInProof_17 2) (Φ : subringInProof_17 1) m ι q (ι' : Fin 3 → AddSubmonoidSubmoduleCarrier 1) (a : AlgebraicClosureCarrier), PrImpl m ι q → a ≠ 0 →
  (∀ i, Φ.pull (ι' i) = C a * bind₁ ι (F.F i)) → (ZsImpl ι F.arithmeticEqMvPolynomial).Subsingleton → Φ.d < 2 * m
def SubmoduleEvalCondition : Prop := ∀ (κ : Type) [Field κ] (e : ℕ) (A B : Fin 3 → addSubmonoidInProof κ 2) (d : Fin 3 → ℕ), (∀ i, d i ≤ e ∧ B i ≠ 0 ∧
  (A i).IsHomogeneous (d i) ∧ (B i).IsHomogeneous (d i)) → ∃ R : MvPolynomial (Fin 3) κ, R ≠ 0 ∧ R.totalDegree ≤ T 2 e ∧
    aeval (fun i => finrankIdentity (A i) (B i)) R = 0
def BallAlgebraicIndependentCondition : Prop := ∀ e d d' A B, d ≤ e → d' ≤ e → MvPolynomialIsHomogeneousCondition d A → MvPolynomialIsHomogeneousCondition d' B → ¬ MvPolynomialInlCarrier A B → ∃ G, intermediateFieldAlgebraicNumbers_2 (T 4 e) G ∧
  ∀ m ι q k, PrImpl m ι q → ¬ q ∣ G → matrixInProof_16 k ι A → matrixInProof_16 k ι B → m ≤ T 4 e * k
def SubringLinearIndependentCondition_3 : Prop := ∀ (f : subringInProof_17 2) e P, 2 ≤ f.d → MvPolynomialIsHomogeneousCondition e P → LinearIndependent AlgebraicClosureCarrier P → MvPolynomialInlCarrier P (fun i => f.pull (P i)) →
  (∃ e' ≤ e, ∃ A ψ, PullBindCondition f e' A ψ ∧ ∃ (ρ : subringInProof_17 1) (h : AddSubmonoidSubmoduleCarrier 2), ∀ i, P i = h * bind₁ A (ρ.F i)) ∧
    (Prime (P 0) → ∃ ψ, PullBindCondition f e P ψ)
def FamIsAlgClosedCondition : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (k₀ : Subfield k) (f : FunctionFieldHeights.EncPrimrecCondition k 2) (e : ℕ)
  (P : Fin 2 → addSubmonoidInProof k 2) (Y : Set (Fin 3 → k)), ProjectiveDynamics.FramePlaceDimDimData.IsAlgebraicSubfieldCondition k₀ → 2 ≤ f.d → (∀ i, (P i).IsHomogeneous e) →
  ¬ MvPolynomialInlCarrier P (fun i => f.pull (P i)) → ProjectiveDynamics.GeneralPositionImpl (T 4 (e + f.d)) Y →
  (∀ y ∈ Y, ∀ i ≤ 2, ∃ a ∈ k₀, eval (f.eNNRealIdentity^[i] y) (P 0) = a * eval (f.eNNRealIdentity^[i] y) (P 1)) → ProjectiveDynamics.FramePlaceDimDimData.CharZeroValuationSubringCondition_3 k₀ f.d f.F
def SubringAffineHeightCondition : Prop := ∀ (f : subringInProof_17 2) (H : ℝ), 2 ≤ f.d → 1 ≤ H → (∀ i α, affineHeightImpl ![1, (f.F i).coeff α] ≤ H) → dualNumber f 1 ((T 10 f.d : ℕ) * H)
def SubringPullCondition_5 : Prop := ∀ (f : subringInProof_17 2) e P (Y : Set (SubmoduleSubringCarrier 2)) (H : ℝ), 2 ≤ f.d → 1 ≤ H → MvPolynomialIsHomogeneousCondition e P → ¬ MvPolynomialInlCarrier P (fun i => f.pull (P i)) →
  ProjectiveDynamics.GeneralPositionImpl (T 6 (e + f.d)) Y → (∀ y ∈ Y, ∀ i ≤ 2, affineHeightImpl (fun s => eval (f.eNNRealIdentity^[i] y) (P s)) ≤ H) →
    ∃ g, dualNumber f g ((T 50 (e + f.d) : ℕ) * H)
def LinearIndependentPullCondition : Prop := ∀ f n J (c : subringMvPolynomial_2 f n J) l e P, 0 < l → T 40 (f.d + l + e) ≤ n → MvPolynomialIsHomogeneousCondition e P → LinearIndependent AlgebraicClosureCarrier P →
  MvPolynomialInlCarrier P (fun i => (f.pow l).pull (P i)) → ∀ j ≤ 3 * J, matrixInProof_16 0 (c.ι j) P
def LinearIndependentMatrixCondition : Prop := ∀ f n J (c : subringMvPolynomial_2 f n J) l e k P (S : Finset ℕ), 0 < l → T 60 (f.d + l + e + k) ≤ n → MvPolynomialIsHomogeneousCondition e P →
  LinearIndependent AlgebraicClosureCarrier P → T 10 (f.d + l + e) < ∑ j ∈ S, c.m j → (∀ j ∈ S, j + 2 * l ≤ 3 * J ∧ ∀ i ≤ 2, c.PrimrecPrimrecRelCondition k P (j + i * l)) →
    ∀ j ≤ 3 * J, matrixInProof_16 0 (c.ι j) P
def SubmoduleIsHomogeneousCondition_2 : Prop := ∀ β E, SubIffFamCondition β E → ∃ e r M, e + r ≤ T 4 β ∧ submoduleInProof_7 E e r M
def IsHomogeneousEvalCondition_5 : Prop := ∀ (τ : Type) [Fintype τ] (N : ℕ) (G : τ → AddSubmonoidSubmoduleCarrier 1) (H : ℝ), 0 ≤ H → (∀ k, G k ≠ 0 ∧ (G k).IsHomogeneous N ∧
  ∀ t, eval t (G k) = 0 → affineHeightImpl t ≤ H) → ∃ a : τ → AlgebraicClosureCarrier, (∀ k, a k ≠ 0 ∧ ∀ α, affineHeightImpl ![1, a k * (G k).coeff α] ≤ N * (H + 1)) ∧
    ∀ t, affineHeightImpl (fun k => a k * eval t (G k)) ≤ Fintype.card τ * N * (H + affineHeightImpl t + 1)
def SubmoduleGeneralPositionCondition : Prop := ∀ E e r M (Y : Set (SubmoduleSubringCarrier 2)) (a : Fin (r + 3) → AlgebraicClosureCarrier) (H : ℝ), submoduleInProof_7 E e r M → ProjectiveDynamics.GeneralPositionImpl e Y → 1 ≤ H → (∀ k, a k ≠ 0) →
  (∀ y ∈ Y, affineHeightImpl (fun k => a k * eval y (M k)) ≤ H) → ∀ y ∈ Y, affineHeightImpl (fun s => eval y (starIdentity M s)) ≤ (r + 5) ^ 3 * H
def IsRelPrimeEncardCondition : Prop := ∀ b m ι q, PrImpl m ι q → iteratedTower (T 20 b) 1 ≤ m → ∀ A, intermediateFieldAlgebraicNumbers_2 b A →
  (∀ B, intermediateFieldAlgebraicNumbers_2 b B → IsRelPrime A B → (ZsImpl ι A ∩ ZsImpl ι B).encard ≤ (8 * m : ℕ)) ∧
    (Squarefree A → {a : colIdentityMemValuationSubring | EvalPderivCondition_2 (bind₁ ι A) a.rep}.encard ≤ (8 * m : ℕ))
def HasDerivAtCondition.submoduleInProof_38 {f R} (c : HasDerivAtCondition f R) (L j₀ : ℕ) : Prop :=
  L ≤ j₀ ∧ j₀ + L ≤ R ∧ iteratedTower (T 25 L) 1 ≤ c.m j₀ ∧ ∀ i ≤ L, c.m (j₀ + i) ≤ f.d * c.m j₀
structure submoduleInProof_18 {f R} (c : HasDerivAtCondition f R) (j₀ w b u : ℕ) (N : ℕ → ℕ → Set colIdentityMemValuationSubring → Prop) (φ : ℕ → colIdentityMemValuationSubring → colIdentityMemValuationSubring) : Prop where
  app : ∀ j < j₀ + w, ∀ a, ∃ x : AlgebraicClosureCarrier, mvPolynomialEqAeval (c.ι (j + 1)) (φ j a).rep = x • f.eNNRealIdentity (mvPolynomialEqAeval (c.ι j) a.rep)
  mono : ∀ k k' j s s', k ≤ k' → s ⊆ s' → N k j s' → N k' j s
  union : ∀ k k' j s s', N k j s → N k' j s' → N (k + k') j (s ∪ s')
  pre : ∀ k, ∀ j < j₀ + w, ∀ s, N k (j + 1) s → N (f.d * k) j (φ j ⁻¹' s)
  evalDistinct : ∀ k, ∀ j < j₀ + w, ∀ s, N k j s → N (f.d * k) (j + 1) (φ j '' s)
  card : ∀ j < j₀ + w, j₀ ≤ j → N 1 (j + 1) {a | (φ j ⁻¹' {a}).ncard ≠ (c.φ j).d}
  inj : ∀ j < j₀ + w, ∀ a a', φ j a = φ j a' → (∃ x : AlgebraicClosureCarrier, mvPolynomialEqAeval (c.ι j) a'.rep = x • mvPolynomialEqAeval (c.ι j) a.rep) → a ∉ ZsImpl (c.ι j) f.arithmeticEqMvPolynomial → a = a'
  pull : ∀ j < j₀ + w, j₀ ≤ j → ∃ s, N 1 j s ∧ ∀ A, SubfieldWittVectorCondition A → ∀ a ∉ s,
    (EvalPderivCondition_2 (bind₁ (c.ι j) (f.pull A)) a.rep ↔ EvalPderivCondition_2 (bind₁ (c.ι (j + 1)) A) (φ j a).rep)
  isRelPrimeBind : ∀ j ≤ j₀ + w, j₀ ≤ j → ∀ A B, intermediateFieldAlgebraicNumbers_2 b A → intermediateFieldAlgebraicNumbers_2 b B → IsRelPrime A B → N 1 j (ZsImpl (c.ι j) A ∩ ZsImpl (c.ι j) B)
  sq : ∀ j ≤ j₀ + w, j₀ ≤ j → ∀ A, intermediateFieldAlgebraicNumbers_2 b A → Squarefree ((f.pow u).pull A) → N 1 j {a | EvalPderivCondition_2 (bind₁ (c.ι j) A) a.rep}
def ValuationSubringVolumeCondition : Prop := ∀ f R (c : HasDerivAtCondition f R) L j₀ w b ω, 2 ≤ f.d → c.submoduleInProof_38 L j₀ → f.d + w + b + ω + 5 ≤ L →
  ∃ φ, submoduleInProof_18 c j₀ w b (ω + 5) (fun k j s => ω * s.encard ≤ (k * c.m j : ℕ)) φ
def MvPowerSeriesSliceCondition : Prop := ∀ f R (c : HasDerivAtCondition f R) ω L j₀ j E, 2 ≤ f.d → T (200 * f.d) (f.d + ω) ≤ L → c.submoduleInProof_38 L j₀ → j₀ ≤ j → j ≤ j₀ + 4 →
  PrimePullCondition f E L → E ∣ f.arithmeticEqMvPolynomial → (c.m j : ℕ∞) < ω * (ZsImpl (c.ι j) E).encard → ∃ B, T 40 (B + f.d) ≤ L ∧ MvPolynomialCardCondition_2 f B (T 40 (B + f.d)) E
def LieVanishingIdealCondition : Prop := ∀ f R (c : HasDerivAtCondition f R) j E, 2 ≤ f.d → j + 4 ≤ R → PrimePullCondition f E 4 → E ∣ f.arithmeticEqMvPolynomial → T 30 f.d ≤ c.m j →
  (∀ i ≤ 4, (T 20 f.d : ℕ) * (ZsImpl (c.ι (j + i)) E).encard ≤ c.m (j + i)) →
    ∃ e ≤ T 10 f.d, ∃ P, MvPolynomialIsHomogeneousCondition e P ∧ LinearIndependent AlgebraicClosureCarrier P ∧ MvPolynomialInlCarrier P fun i => f.pull (P i)
def AddSubgroupRowCondition : Prop := submoduleMatrix_4 fun κ Ω _ _ _ f => ∀ b (q : addSubmonoidInProof Ω 2), Prime q → MvPolynomialCardCondition_2 f b (T 10 (b + f.d)) q →
  (∃ a ∈ prodGt q, Transcendental κ a) → SubalgebraCondition f b q
def SubringCondition_23 : Prop := ∀ f (H : ℝ) B E J, subringInProof_5 f H → PrimePullCondition f E (T 40 (B + f.d)) → MvPolynomialCardCondition_2 f B (T 40 (B + f.d)) E →
  PullAddSubmonoidCondition f J B ((T 50 (B + f.d) : ℕ) * H)
def SubringEvalCondition_4 : Prop := ∀ f (H : ℝ) L J, subringInProof_5 f H → 4 ≤ J → (∀ E, E ∣ f.arithmeticEqMvPolynomial → ¬ PrimePullCondition f E L) →
  PullAddSubmonoidCondition f J (T 5 (L + f.d)) ((T 32 (L + f.d) : ℕ) * H) ∨ ∃ G, intermediateFieldAlgebraicNumbers_2 (T 3 f.d) G ∧ f.arithmeticEqMvPolynomial ∣ G ∧ ∀ y, eval y G = 0 ↔ eval (f.eNNRealIdentity y) G = 0
def SubmoduleCondition_9 : Prop := ∀ f n J (c : subringMvPolynomial_2 f n J) β j, f.d ≤ β → T 80 β ≤ n → j + 15 * β ≤ 2 * J → PullAddSubmonoidCondition f J β (β * c.U) →
  T 20 β ≤ c.m j → False
def SubmoduleEvalCondition_2 : Prop := ∀ f n J (c : subringMvPolynomial_2 f n J) j₀, T (300 * f.d) f.d ≤ n → j₀ ≤ J → ¬ c.submoduleInProof_38 (T (220 * f.d) f.d) j₀
def HasDerivAtCondition.InrInlCondition_2 {f R} (c : HasDerivAtCondition f R) (G : AddSubmonoidSubmoduleCarrier 2) (i j : ℕ) : Prop := i ≠ j ∧ ∃ y, eval y (c.q i) = 0 ∧ eval y (c.q j) = 0 ∧ eval y G ≠ 0
def EvalSubmoduleCondition_2 : Prop := ∀ m (ι : Fin 3 → AddSubmonoidSubmoduleCarrier 1) q (y : SubmoduleSubringCarrier 2), PrImpl m ι q → eval y q = 0 → ∃ t, mvPolynomialEqAeval ι t = y
def NormedAddCommGroupNormedSpace_12 : Prop := ∀ f n J (c : subringMvPolynomial_2 f n J) (a : Fin 4 → ℕ) e r M j (S : Finset ℕ), submoduleInProof_7 (c.q ∘ a) e r M → e ≤ n → (∀ i, a i ≤ 2 * J) →
  j ≤ 2 * J → e < S.card → (∀ i ∈ S, i ≤ 2 * J ∧ c.InrInlCondition_2 (∏ k, c.q (a k)) i j) →
    c.PrimrecPrimrecRelCondition (T 5 (e + r)) (starIdentity M) j ∧ ¬ ∀ i ≤ 3 * J, matrixInProof_16 0 (c.ι i) (starIdentity M)
def CardNcardCondition_2 : Prop := ∀ f R (c : HasDerivAtCondition f R) Q j₀ w G (S : Finset ℕ), f.d ≤ Q → T 40 Q ≤ w → j₀ + w ≤ R → intermediateFieldAlgebraicNumbers_2 Q G → w ≤ Q * S.card →
  (∀ j ∈ S, j₀ ≤ j ∧ j < j₀ + w ∧ c.m j ≤ Q ∧ ¬ c.q j ∣ G ∧ {i | i ∈ S ∧ c.InrInlCondition_2 G i j}.ncard ≤ Q) →
  ∃ a ∈ S, ∃ a' ∈ S, ∃ l ≤ T 10 Q, 0 < l ∧ a ≠ a' ∧ c.m a = c.m a' ∧
    MvPolynomialInlCarrier ![c.q a, c.q a'] fun i => (f.pow l).pull (![c.q a, c.q a'] i)
def SubringIsRelPrimeCondition : Prop := ∀ (f : subringInProof_17 2) e A ψ, PullBindCondition f e A ψ → IsRelPrime (A 0) (A 1) → 0 < e → (∃ H, ValuationSubringIntermediateField A H ∧ ∀ i, H i ∣ (f.pow 2).arithmeticEqMvPolynomial) ∨
  ∃ H, intermediateFieldAlgebraicNumbers_2 (3 * f.d) H ∧ (∀ y, eval y H = 0 ↔ eval (f.eNNRealIdentity y) H = 0) ∧ ∀ k E, Prime E → E ∣ (f.pow k).arithmeticEqMvPolynomial → E ∣ H ∨ PrimeCondition_16 A E
def encodeBoundElim_2 : Prop := ∀ e A H, MvPolynomialIsHomogeneousCondition e A → ValuationSubringIntermediateField A H → LinearIndependent AlgebraicClosureCarrier (primeInProof A H) ∧ ¬ MvPolynomialInlCarrier A (primeInProof A H) ∧
  MvPolynomialIsHomogeneousCondition (2 * e + (H 0).totalDegree + (H 1).totalDegree - 3) (primeInProof A H)
def MatrixCondition_67 : Prop := ∀ f n J (c : subringMvPolynomial_2 f n J) l a a' ψ H β, l ≤ J → a' ≤ 2 * J → a ≤ 2 * J → a ≠ a' → f.d ^ l + c.m a ≤ β →
  PullBindCondition (f.pow l) (c.m a) ![c.q a, c.q a'] ψ → ValuationSubringIntermediateField ![c.q a, c.q a'] H → (∀ i, H i ∣ (f.pow l).arithmeticEqMvPolynomial) → ∃ G, intermediateFieldAlgebraicNumbers_2 (T 4 β) G ∧
    ∀ j ≤ 2 * J, matrixInProof_16 0 (c.ι j) ![c.q a, c.q a'] → ¬ c.q j ∣ G → c.PrimrecPrimrecRelCondition (T 8 β) (primeInProof ![c.q a, c.q a'] H) j
def IdealMvPolynomialCondition_3 : Prop := ∀ f n J (c : subringMvPolynomial_2 f n J) l a a' β, 0 < l → a ≤ 2 * J → a' ≤ 2 * J → a ≠ a' → c.m a = c.m a' →
  f.d + l + c.m a ≤ β → T 90 β ≤ n → ¬ MvPolynomialInlCarrier ![c.q a, c.q a'] fun i => (f.pow l).pull (![c.q a, c.q a'] i)
def IsAlgClosedMvPolynomialCondition : Prop := ∀ f n J (c : subringMvPolynomial_2 f n J) b j₀, f.d ≤ b → T 120 b ≤ n → j₀ + T 60 b ≤ 2 * J → ∃ i ≤ T 60 b, b < c.m (j₀ + i)
def IsEmptySubmoduleCondition : Prop := ∀ δ, 2 ≤ δ → ∃ n ≤ iteratedTower (T (220 * δ + 27) δ) 1, IsEmpty (Dt δ n)
def SubmoduleCondition_69 : Prop := submoduleInProof_70 → SubmoduleEvalCondition_2 → IsAlgClosedMvPolynomialCondition → IsEmptySubmoduleCondition

end
end EffectiveElimination.C
