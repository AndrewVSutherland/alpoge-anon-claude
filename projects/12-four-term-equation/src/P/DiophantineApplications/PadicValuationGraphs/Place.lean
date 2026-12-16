import P.DiophantineApplications.PadicValuationGraphs.Complex

noncomputable section
namespace Arithmetic.PadicValuationGraphs
open Classical Arithmetic.FourTermSeventhPowers Polynomial IntermediateField

section
variable {p : ℕ} (K : Type) {F : Type} [Field K] [Field F] [Algebra K F]

def PlaceImpl (u : Valuation F Γ) : Prop := (∀ g, logLeNatAbs (u g) = 0) ∧ ∀ c : K, primrecSucc (u (algebraMap K F c)) = 0

variable {K}
structure PairSpaceCondition (D : Derivation K F F) : Prop where
  ker : ∀ g, D g = 0 → ∃ c : K, g = algebraMap K F c
  reg : ∀ u, PlaceImpl K u → ∀ g, u g ≤ 1 → u (D g) ≤ 1
  const : ∀ g : F, (∀ u, PlaceImpl K u → u g ≤ 1) → ∃ c : K, g = algebraMap K F c

def generatorsCondition (p : ℕ) (K : Type) [Field K] [Algebra K F] (algebraMapIff : Set F) (w : Valuation F Γ) (δ : F → F)
    (u : Valuation F Γ) : Prop :=
  (∀ g ∈ algebraMapIff, (w g ≤ 1 → u g ≤ 1) ∧
    ∀ c : K, c ≠ 0 → u (g - algebraMap K F c) < 1 → w g = w (algebraMap K F c)) ∧
  ∀ g (c : K), c ≠ 0 → u (g - algebraMap K F c) < 1 → ∃ c' : K, u (δ g - algebraMap K F c') < 1 ∧
    w (algebraMap K F c' - δ (algebraMap K F c)) ≤ w p * w (algebraMap K F c)

variable {D : Derivation K F F}
def MeasureSubgroupEquivCondition (S : DualNumberInProof p K F D) (d : S.Dir) : Prop := ∃ c : K, c ≠ 0 ∧ ∀ g, g ≠ 0 →
  S.finsuppStrictBound (primrecSucc (S.w d g) * algebraMap K F c) ≤ S.finsuppStrictBound (D g / g) ∧
  ∀ κ : K, S.finsuppStrictBound (D g / g - algebraMap K F κ) < S.finsuppStrictBound (algebraMap K F κ) →
    S.finsuppStrictBound (primrecSucc (S.w d g) * algebraMap K F c) = S.finsuppStrictBound (algebraMap K F κ)

structure Core {base : Set F} {algebraMapIff : (F → F) → Set F} (C : Complex p K F D base algebraMapIff) where
  core : C.V → Prop
  up : ∀ x, (C.S x).Dir
  toFunInvFun : ∀ x, Bool → (C.S x).Dir
  height : C.V → ℕ
  side : ∀ e e', C.Edge e e' → (¬ core e'.1 ∧ e'.2 = up e'.1 ∧ height e'.1 < height e.1) ∨
    (¬ core e.1 ∧ e.2 = up e.1) ∨
    (core e.1 ∧ core e'.1 ∧ MeasureSubgroupEquivCondition (C.S e.1) e.2 ∧ ∃ b, e.2 = toFunInvFun e.1 b)
  full : ∀ g ∈ base, ∀ h ∈ base, D (g / h) ≠ 0 → ∃ x d, (C.S x).w d g < (C.S x).w d h
  marks : ∀ u, PlaceImpl K u → (∃ g ∈ base, primrecSucc (u g) ≠ 0) →
    ∃ x d, generatorsCondition p K (algebraMapIff ((C.S x).δ d)) ((C.S x).w d) ((C.S x).δ d) u

structure NumberFieldSmoothCurveCondition_2 (D : Derivation K F F) (α : K) (x y : F) : Prop where
  eq : y ^ 2 + algebraMap K F α * x * y + y = x ^ 3
  free : Transcendental K x
  gen : K⟮x, y⟯ = ⊤
  field : D x = 2 * y + algebraMap K F α * x + 1
end

section
variable (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Algebra (PadicAlgCl p) F]
  (l : PadicAlgCl p → PadicAlgCl p)
local notation "K" => PadicAlgCl p
local notation "ι" => algebraMap (PadicAlgCl p) F

def MaxCondition_5 : Prop := (∀ a b, a ≠ 0 → b ≠ 0 → ‖l (a * b) - l a - l b‖ ≤ ‖(p : K)‖) ∧
  (∀ a b, ‖(a + b) * l (a + b) - a * l a - b * l b‖ ≤ ‖(p : K)‖ * max ‖a‖ ‖b‖) ∧ ‖l p - 1‖ ≤ ‖(p : K)‖

variable {p}
def subalgebraInProof (c a : K) : Prop := ‖a‖ < 1 ∧ (c = 0 ∨ ‖c‖ < ‖a‖)
def IntegralIdentityLogCondition (c a ρ : K) : Prop := (subalgebraInProof c a ∨ a = 0) ∧ ρ ≠ 0 ∧ ‖ρ‖ < 1 ∧ ‖c‖ < max ‖a‖ ‖ρ‖

variable {F}
structure submoduleInProof_22 (D : Derivation K F F) (z : F) (c : K) where
  v : K → K → Valuation F Γ
  u : K → Valuation F Γ
  thin : ‖c‖ < 1
  real : ∀ a ρ g, primrecSucc (v a ρ g) = 0
  norm : ∀ a ρ (t : K), logLeNatAbs (v a ρ (ι t)) = Real.log ‖t‖
  algebraicIndependentIdentity : ∀ a ρ, IntegralIdentityLogCondition c a ρ → ∀ P : K[X],
    v a ρ (aeval ((z - ι a) / ι ρ) P) = P.support.sup fun n => v a ρ (ι (P.coeff n))
  statement_eq_proof_type : ∀ a ρ b σ, IntegralIdentityLogCondition c a ρ → IntegralIdentityLogCondition c b σ → ‖ρ‖ = ‖σ‖ → ‖a - b‖ ≤ ‖ρ‖ → v a ρ = v b σ
  place : ∀ a, subalgebraInProof c a → PlaceImpl K (u a) ∧ primrecSucc (u a (z - ι a)) = 1
  split : ∀ g, g ≠ 0 → ∃ P Q : K[X], (∀ a ρ, IntegralIdentityLogCondition c a ρ → v a ρ (g * aeval z Q / aeval z P - 1) < 1) ∧
    ∀ a, subalgebraInProof c a → ∃ t : K, ‖t‖ < 1 ∧ u a (g * aeval z Q / aeval z P - 1 - ι t) < 1
  dense : ∀ a ρ, IntegralIdentityLogCondition c a ρ → ∀ g (t : K), t ≠ 0 → ∃ P Q : K[X],
    v a ρ (g - aeval z P / aeval z Q) < v a ρ (ι t)
  evalBoundInProof : ∀ a ρ, IntegralIdentityLogCondition c a ρ → ∀ g, v a ρ (D g * ι ρ) ≤ v a ρ g * v a ρ (D z)

structure EtaleCoordinates (D : Derivation K F F) (z : F) (c : K) extends submoduleInProof_22 D z c where
  δ : K → F → F
  ap : ∀ a ρ, IntegralIdentityLogCondition c a ρ → IsHomogeneousSubalgebraCondition p (v a ρ) (δ a)
  coeffEqSupport : ∀ a (t : K), δ a (ι t) = ι (t * l t)
  compat : ∀ a b ρ, IntegralIdentityLogCondition c a ρ → IntegralIdentityLogCondition c b ρ → ‖a - b‖ ≤ ‖ρ‖ →
    ∃ φ : F, ∀ g, v a ρ (δ b g - δ a g - φ * D g) ≤ v a ρ p * v a ρ g
  fueterPolyaConjectureStatement : ∀ a b g, subalgebraInProof c b → u b g ≤ 1 → u b (δ a g) ≤ 1
  centre : ∀ a g, subalgebraInProof c a → u a (δ a g) ≤ u a g ∧ ∀ t : K, t ≠ 0 → u a (g - ι t) < 1 →
    ∃ t' : K, u a (δ a g - ι t') < 1 ∧ ‖t' - t * l t‖ ≤ ‖(p : K)‖ * ‖t‖

variable {l}
def EtaleCoordinates.Germ {D : Derivation K F F} {z : F} {c : K} (H : EtaleCoordinates l D z c) (b : Bool)
    (w : Valuation F Γ) : Prop := (b = false → c ≠ 0) ∧ ∀ g, g ≠ 0 → ∃ r : ℝ, r < 1 ∧ ∀ ρ, IntegralIdentityLogCondition c 0 ρ →
      r < ‖if b then ρ else c / ρ‖ →
      logLeNatAbs (H.v 0 ρ g) = logLeNatAbs (w g) + primrecSucc (w g) * Real.log ‖if b then ρ else c / ρ‖

def EtaleCoordinates.EtaleCoordinatesCondition_4 {D : Derivation K F F} {z : F} {c : K} (H : EtaleCoordinates l D z c) : Prop :=
  ∃ κ : K, κ ≠ 0 ∧ ∀ a ρ, IntegralIdentityLogCondition c a ρ → H.v a ρ (D z / (ι κ * if c = 0 then 1 else z) - 1) < 1

variable (l)
structure GenIndexLocRedData (D : Derivation K F F) where
  V : Type
  finite : Finite V
  root : V
  S : V → DualNumberInProof p K F D
  I : Type
  z : I → F
  c : I → K
  H : ∀ i, EtaleCoordinates l D (z i) (c i)
  polynomialInProof : (Σ x, (S x).Dir) → I × Bool
  inj : Function.Injective polynomialInProof
  gEqInl : ∀ i b, (b = false → c i ≠ 0) → ∃ e, polynomialInProof e = (i, b)
  germ : ∀ e, (H (polynomialInProof e).1).Germ (polynomialInProof e).2 ((S e.1).w e.2) ∧ (S e.1).δ e.2 = (H (polynomialInProof e).1).δ 0
  dirInProof : ∀ i, (H i).EtaleCoordinatesCondition_4
  two : ∀ x, ∃ t : Bool → (S x).Dir, ∀ d, c (polynomialInProof ⟨x, d⟩).1 ≠ 0 → ∃ b, d = t b
  conn : ∀ x, Relation.ReflTransGen (fun y y' => ∃ d d', (polynomialInProof ⟨y, d⟩).1 = (polynomialInProof ⟨y', d'⟩).1) root x
  mvPolynomialLeFinrank : ∀ g : F, {i | ∃ a, subalgebraInProof (c i) a ∧ primrecSucc ((H i).u a g) ≠ 0}.Finite
  all : ∀ u, PlaceImpl K u → (∃ g, primrecSucc (u g) ≠ 0) → ∃ i a, subalgebraInProof (c i) a ∧ ∀ g, u g ≤ 1 ↔ (H i).u a g ≤ 1

variable {l}
structure CharZeroMvPolynomialCondition_2 (z : F) (c : K) (η : F) (Φ : MvPolynomial (Fin 3) K) : Prop where
  thin : ‖c‖ < 1
  free : Transcendental K z
  gen : K⟮z, η⟯ = ⊤
  int : ∀ m, ‖Φ.coeff m‖ ≤ 1
  zero : ‖Φ.coeff 0‖ < 1
  one : ‖Φ.coeff (Finsupp.single 2 1)‖ < 1
  root : η = MvPolynomial.aeval ![z, ι c / z, η] Φ
  least : (X - MvPolynomial.aeval ![C z, C (ι c / z), X] Φ : F[X]).natDegree = Module.finrank K⟮z⟯ F

def detLog (z : F) (c : K) (η : F) : Set F := {g | ∃ A B : MvPolynomial (Fin 3) K, (∀ m, ‖A.coeff m‖ ≤ 1) ∧
  (∀ m, ‖B.coeff m‖ ≤ 1) ∧ ‖B.coeff 0‖ = 1 ∧
  g = MvPolynomial.aeval ![z, ι c / z, η] A / MvPolynomial.aeval ![z, ι c / z, η] B}

structure submoduleInProof_22.SignIdentityWittVectorCondition {D : Derivation K F F} {z : F} {c : K} (H : submoduleInProof_22 D z c) (η : F) : Prop where
  small : ∀ a ρ, IntegralIdentityLogCondition c a ρ → H.v a ρ η < 1
  value : ∀ a, subalgebraInProof c a → ∃ t : K, ‖t‖ < 1 ∧ H.u a (η - ι t) < 1
  only : ∀ a u (t : K), subalgebraInProof c a → PlaceImpl K u → u (z - ι a) < 1 → ‖t‖ < 1 → u (η - ι t) < 1 →
    ∀ g, u g ≤ 1 ↔ H.u a g ≤ 1
def SubElimCondition (z : F) (c : K) (η : F) : Prop := ∀ g : F, g ≠ 0 → ∃ P Q : K[X], IsCoprime P Q ∧ P ≠ 0 ∧ Q ≠ 0 ∧
  g * aeval z Q / aeval z P ∈ detLog z c η ∧ aeval z P / (g * aeval z Q) ∈ detLog z c η
def lamInProof (α : K) : Prop := (‖α‖ ≤ 1 ∧ ‖α ^ 3 - 27‖ = 1) ∨ 1 < ‖α‖
end

end Arithmetic.PadicValuationGraphs
