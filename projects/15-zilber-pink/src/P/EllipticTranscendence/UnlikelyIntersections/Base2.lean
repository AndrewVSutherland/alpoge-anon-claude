import Mathlib
import P.EllipticTranscendence.UnlikelyIntersections.Base
import P.EllipticTranscendence.UnlikelyIntersections.LatticeCastAdd
import P.EllipticTranscendence.IsogenyEstimates.RatFuncDenom
import P.EllipticTranscendence.IsogenyEstimates.Frame

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ExpConditionCondition_2

open Filter NumberField IsDedekindDomain JInvariantUnlikelyIntersections IsogenyEstimates
open UnlikelyIntersections.Z (hyp)
open DimFinrankCondition_2 (aevalLeMul mulEqDiagonal letIAlgS ringHomEqSupport evalIdentity_7)

noncomputable section

variable (E : PeriodPairAlgIsAlgebraicLatticeData)

def dEqAdd : Subring ℂ where
  carrier := {α | ∀ w ∈ E.L.lattice, α * w ∈ E.L.lattice}
  mul_mem' := fun {a b} ha hb w hw => by rw [mul_assoc]; exact ha _ (hb w hw)
  one_mem' := fun w hw => by rwa [one_mul]
  add_mem' := fun {a b} ha hb w hw => by rw [add_mul]; exact add_mem (ha w hw) (hb w hw)
  zero_mem' := fun w _ => by rw [zero_mul]; exact zero_mem _
  neg_mem' := fun {a} ha w hw => by rw [neg_mul]; exact neg_mem (ha w hw)

def submoduleInProof_376 : Submodule (dEqAdd E) ℂ where
  carrier := E.L.lattice
  add_mem' := fun ha hb => add_mem ha hb
  zero_mem' := zero_mem E.L.lattice
  smul_mem' := fun c _ hx => c.2 _ hx

abbrev submoduleInProof_26 : Type := ℂ ⧸ submoduleInProof_376 E

variable {E}

open Classical in
def sqrtInProof_3 (P : submoduleInProof_26 E) : ℂ := if P = 0 then 0 else inlEqValueNonpos E (Quotient.out P)
open Classical in
def sqrtInProof_4 (P : submoduleInProof_26 E) : ℂ := if P = 0 then 0 else derivWeierstrassPInProof E (Quotient.out P)
def co {ι : Type} (P : ι → submoduleInProof_26 E) : ι ⊕ ι → ℂ := Sum.elim (fun i => sqrtInProof_3 (P i)) fun i => sqrtInProof_4 (P i)
def inlIdentity_2 {ι : Type} [Fintype ι] (a : ι → dEqAdd E) (P : ι → submoduleInProof_26 E) : submoduleInProof_26 E := ∑ i, a i • P i
def submoduleInProof_475 {ι κ : Type} [Fintype ι] (b : κ → ι → dEqAdd E) (P : ι → submoduleInProof_26 E) : κ → submoduleInProof_26 E := fun l => inlIdentity_2 (b l) P
def SqrtAlgCondition (F : Set ℂ) (Q : submoduleInProof_26 E) : Prop := sqrtInProof_3 Q ∈ F ∧ sqrtInProof_4 Q ∈ F
def AlgImpl (Q : submoduleInProof_26 E) : Prop := IsAlgebraic ℚ (sqrtInProof_3 Q) ∧ IsAlgebraic ℚ (sqrtInProof_4 Q)
def submoduleRatFunc {ι : Type} [Fintype ι] (P : ι → submoduleInProof_26 E) : Submodule (dEqAdd E) (ι → dEqAdd E) :=
  Submodule.span (dEqAdd E) {a | inlIdentity_2 a P = 0}
def submoduleInProof_569 (F : Set ℂ) {ι : Type} [Fintype ι] (P : ι → submoduleInProof_26 E) : Submodule (dEqAdd E) (ι → dEqAdd E) :=
  Submodule.span (dEqAdd E) {a | SqrtAlgCondition F (inlIdentity_2 a P)}
def submoduleInProof_595 {ι : Type} [Fintype ι] (P : ι → submoduleInProof_26 E) : Submodule (dEqAdd E) (ι → dEqAdd E) :=
  Submodule.span (dEqAdd E) {a | AlgImpl (inlIdentity_2 a P)}
def submoduleInProof_308 {ι : Type} [Fintype ι] (P : ℕ → ι → submoduleInProof_26 E) : Submodule (dEqAdd E) (ι → dEqAdd E) :=
  Submodule.span (dEqAdd E) {a | ∀ᶠ m in hyp, inlIdentity_2 a (P m) = 0}
def submoduleInProof_232 {ι : Type} [Fintype ι] (P : ℕ → ι → submoduleInProof_26 E) : Submodule (dEqAdd E) (ι → dEqAdd E) :=
  Submodule.span (dEqAdd E) {a | ∀ᶠ m in hyp, AlgImpl (inlIdentity_2 a (P m))}
abbrev finrankIntermediateField {ι : Type} (L : Submodule (dEqAdd E) (ι → dEqAdd E)) : ℕ := Module.finrank (dEqAdd E) L
def mvPolynomialEqAlgebraMap_10 (C : IntermediateField AlgebraicNumbersImpl ℂ) {ι : Type} (L : Submodule (dEqAdd E) (ι → dEqAdd E)) :
    Submodule C (ι → ℂ) :=
  Submodule.span C ((fun (a : ι → dEqAdd E) (i : ι) => (a i : ℂ)) '' (L : Set (ι → dEqAdd E)))
def TotalDegreeCondition {ι : Type} (a : ι → dEqAdd E) (S : ℝ) : Prop := ∀ i, ‖(a i : ℂ)‖ ≤ S
def SubmoduleSubringIdentityCondition {ι : Type} [Fintype ι] (P : ι → submoduleInProof_26 E) (S : ℝ) : Prop :=
  ∀ e : ι → dEqAdd E, TotalDegreeCondition e S → (∀ a ∈ submoduleRatFunc P, a ⬝ᵥ e = 0) → e = 0
def subringIdentitySubmodule {ι : Type} (P : ℕ → ι → submoduleInProof_26 E) : ℕ := aevalLeMul ℚ (mulEqDiagonal fun m => co (P m))
def subringIdentity (δ : ℂ → ℂ) (P : submoduleInProof_26 E) : ℂ := δ (sqrtInProof_3 P) / sqrtInProof_4 P
def idealEqLog (P : submoduleInProof_26 E) : ℝ := Real.sqrt (limUnder atTop fun k : ℕ => affineHeightImpl (sqrtInProof_3 ((2 ^ k : ℕ) • P)) / 4 ^ k)
def computableGt_20 {ι : Type} [Fintype ι] (P : ι → submoduleInProof_26 E) : ℝ := ∑ i, idealEqLog (P i)

def ZetaCarrier (E : PeriodPairAlgIsAlgebraicLatticeData) {s : ℕ} (κ : Fin s → ℂ) : Prop :=
  (∀ i, IsAlgebraic ℚ (κ i)) ∧ E.l ∈ Set.range κ ∧ ∃ (ρ : dEqAdd E) (A B : Polynomial ℂ), ρ ≠ 0 ∧ IsCoprime A B ∧
    (ρ : ℂ) ∈ Set.range κ ∧ (∀ i, A.coeff i ∈ Set.range κ ∧ B.coeff i ∈ Set.range κ) ∧
    (∀ α : dEqAdd E, ∃ u v : ℤ, α = u + v * ρ ∧ ((ρ : ℂ).im = 0 → v = 0)) ∧ ∀ P : submoduleInProof_26 E, P ≠ 0 →
      (ρ • P = 0 ↔ B.eval (sqrtInProof_3 P) = 0) ∧ (ρ • P ≠ 0 → sqrtInProof_3 (ρ • P) * B.eval (sqrtInProof_3 P) = A.eval (sqrtInProof_3 P) ∧
        ρ * sqrtInProof_4 (ρ • P) * B.eval (sqrtInProof_3 P) ^ 2 =
          sqrtInProof_4 P * (Polynomial.derivative A * B - A * Polynomial.derivative B).eval (sqrtInProof_3 P))

abbrev EvalEvalCondition {s : ℕ} (κ : Fin s → ℂ) : Type := ℂ ≃ₐ[IntermediateField.adjoin ℚ (Set.range κ)] ℂ

open Classical in
def arithmeticActionImpl (σ : ℂ → ℂ) (P : submoduleInProof_26 E) : submoduleInProof_26 E :=
  if h : ∃ Q : submoduleInProof_26 E, (Q = 0 ↔ P = 0) ∧ sqrtInProof_3 Q = σ (sqrtInProof_3 P) ∧ sqrtInProof_4 Q = σ (sqrtInProof_4 P) then h.choose else 0
def repIdentity_3 {ι : Type} (σ : ℂ → ℂ) (P : ι → submoduleInProof_26 E) : ι → submoduleInProof_26 E := fun i => arithmeticActionImpl σ (P i)
def elimInProof_138 {s : ℕ} (κ : Fin s → ℂ) {ι : Type} (P : ι → submoduleInProof_26 E) : ℕ := ringHomEqSupport (Sum.elim κ (co P))

variable (E)

open Classical in
def LatticeSubmoduleCondition : Prop :=
  (∀ z : ℂ, z ∉ E.L.lattice → sqrtInProof_3 (Submodule.Quotient.mk z : submoduleInProof_26 E) = inlEqValueNonpos E z ∧
    sqrtInProof_4 (Submodule.Quotient.mk z : submoduleInProof_26 E) = derivWeierstrassPInProof E z) ∧
  (∀ P : submoduleInProof_26 E, sqrtInProof_4 P ^ 2 = sqrtInProof_3 P * (sqrtInProof_3 P - 1) * (sqrtInProof_3 P - E.l) ∧ (sqrtInProof_4 P = 0 ↔ (2 : ℕ) • P = 0) ∧
    sqrtInProof_3 (-P) = sqrtInProof_3 P ∧ sqrtInProof_4 (-P) = -sqrtInProof_4 P) ∧
  (∀ P Q : submoduleInProof_26 E, P ≠ 0 → Q ≠ 0 → sqrtInProof_3 P = sqrtInProof_3 Q → sqrtInProof_4 P = sqrtInProof_4 Q → P = Q) ∧
  (∀ x y : ℂ, y ^ 2 = x * (x - 1) * (x - E.l) → ∃ P : submoduleInProof_26 E, P ≠ 0 ∧ sqrtInProof_3 P = x ∧ sqrtInProof_4 P = y) ∧
  (∃ e : submoduleInProof_26 E ≃+ (weierstrassCurveSubmodule E.l).toAffine.Point, ∀ P, pointSubmodule (e P) = sqrtInProof_3 P ∧ IsogenyEstimates.F.pointSubmodule_2 (e P) = sqrtInProof_4 P) ∧
  (∀ r : ℕ, 0 < r → {P : submoduleInProof_26 E | r • P = 0}.Finite ∧ {P : submoduleInProof_26 E | r • P = 0}.ncard = r ^ 2 ∧
    ∀ P : submoduleInProof_26 E, r • P = 0 → AlgImpl P)

def IsNoetherianRingIsAlgebraicCondition : Prop :=
  Module.Finite ℤ (dEqAdd E) ∧ IsNoetherianRing (dEqAdd E) ∧
  (∀ α : dEqAdd E, IsAlgebraic ℚ (α : ℂ) ∧ (α ≠ 0 → 1 ≤ ‖(α : ℂ)‖) ∧ ∃ (β : dEqAdd E) (N : ℕ),
    (β : ℂ) = starRingEnd ℂ α ∧ β * α = N) ∧ (∀ S : ℝ, {α : dEqAdd E | ‖(α : ℂ)‖ ≤ S}.Finite) ∧
  (∃ c : ℝ, ∀ u v : ℤ, |(u : ℝ)| ≤ c * ‖u * E.L.ω₁ + v * E.L.ω₂‖ ∧ |(v : ℝ)| ≤ c * ‖u * E.L.ω₁ + v * E.L.ω₂‖) ∧
  ∃ c : ℝ, ∀ (n Q : ℕ) (a : Fin n → dEqAdd E) (j0Impl : Fin n), 1 ≤ Q → a j0Impl ≠ 0 → TotalDegreeCondition a ‖(a j0Impl : ℂ)‖ →
    ∃ (u : ℕ) (b : Fin n → dEqAdd E), b j0Impl ≠ 0 ∧ (∀ j, a j = 0 → b j = 0) ∧ TotalDegreeCondition b (c * (Q : ℝ) ^ (2 * n)) ∧
      TotalDegreeCondition (a j0Impl • b - (u : dEqAdd E) • a) (c * ‖(a j0Impl : ℂ)‖ / Q)

def ZetaCarrierCondition : Prop := ∃ (s : ℕ) (κ : Fin s → ℂ), ZetaCarrier E κ

def SubfieldCountableCondition : Prop :=
  (∀ (ι : Type) [Fintype ι] (u v : ι → ℂ), (∀ G : MvPolynomial ι ℤ,
    MvPolynomial.aeval u G = 0 ↔ MvPolynomial.aeval v G = 0) → ∃ σ : ℂ ≃+* ℂ, ∀ i, σ (u i) = v i) ∧
  (∀ (C A F : Type) [Field C] [CommRing A] [Field F] [CharZero C] [Algebra C A] [Algebra C F]
    [Algebra A F] [IsScalarTower C A F], Function.Injective (algebraMap A F) → ∀ D : Derivation C A F,
      ∃ D' : Derivation C F F, ∀ a, D' (algebraMap A F a) = D a) ∧
  ∃ θ : UnlikelyIntersections.Z.DualNumberInProof ℂ ≃+* ℂ, ∀ c : ℂ, IsAlgebraic ℚ c → θ (UnlikelyIntersections.Z.dualNumber_6 c) = c

def SubringCoreConditionCondition {s : ℕ} (κ : Fin s → ℂ) : Prop :=
  (∀ σ : ℂ →+* ℂ, (∀ i, σ (κ i) = κ i) → ∀ (P Q : submoduleInProof_26 E) (α : dEqAdd E), (arithmeticActionImpl σ P = 0 ↔ P = 0) ∧
    sqrtInProof_3 (arithmeticActionImpl σ P) = σ (sqrtInProof_3 P) ∧ sqrtInProof_4 (arithmeticActionImpl σ P) = σ (sqrtInProof_4 P) ∧ arithmeticActionImpl σ (P + Q) = arithmeticActionImpl σ P + arithmeticActionImpl σ Q ∧
    arithmeticActionImpl σ (α • P) = α • arithmeticActionImpl σ P) ∧
  (∀ (σ τ : EvalEvalCondition κ) (P : submoduleInProof_26 E), arithmeticActionImpl (σ * τ : EvalEvalCondition κ) P = arithmeticActionImpl σ (arithmeticActionImpl τ P) ∧ arithmeticActionImpl (1 : EvalEvalCondition κ) P = P) ∧
  (∀ F : Subfield ℂ, (∀ i, κ i ∈ F) → ∀ (P Q : submoduleInProof_26 E) (α : dEqAdd E), SqrtAlgCondition F (0 : submoduleInProof_26 E) ∧ (SqrtAlgCondition F P →
    SqrtAlgCondition F (α • P) ∧ (SqrtAlgCondition F Q → SqrtAlgCondition F (P + Q))) ∧ (α ≠ 0 → SqrtAlgCondition F (α • P) →
      IsAlgebraic F (sqrtInProof_3 P) ∧ IsAlgebraic F (sqrtInProof_4 P))) ∧
  (∀ (ι : Type) [Fintype ι], (∀ (P : ι → submoduleInProof_26 E) (a : ι → dEqAdd E), (a ∈ submoduleRatFunc P ↔ inlIdentity_2 a P = 0) ∧
      (a ∈ submoduleInProof_595 P ↔ AlgImpl (inlIdentity_2 a P)) ∧ ∀ C : IntermediateField AlgebraicNumbersImpl ℂ, a ∈ submoduleInProof_569 C P ↔ SqrtAlgCondition C (inlIdentity_2 a P)) ∧
    ∀ P : ℕ → ι → submoduleInProof_26 E, (∀ a, a ∈ submoduleInProof_308 P ↔ ∀ᶠ m in hyp, inlIdentity_2 a (P m) = 0) ∧
      (∀ a, a ∈ submoduleInProof_232 P ↔ ∀ᶠ m in hyp, AlgImpl (inlIdentity_2 a (P m))) ∧ (∀ᶠ m in hyp, submoduleInProof_308 P ≤ submoduleRatFunc (P m)) ∧
      ∀ᶠ m in hyp, submoduleInProof_232 P ≤ submoduleInProof_595 (P m)) ∧
  ∀ (ι : Type) [Fintype ι] (P : ι → submoduleInProof_26 E), (∀ i, AlgImpl (P i)) →
    (Set.range fun σ : EvalEvalCondition κ => repIdentity_3 σ P).Finite ∧ 1 ≤ elimInProof_138 κ P ∧
    (Set.range fun σ : EvalEvalCondition κ => repIdentity_3 σ P).ncard * ringHomEqSupport κ = elimInProof_138 κ P ∧
    ∀ σ : EvalEvalCondition κ, submoduleRatFunc (repIdentity_3 σ P) = submoduleRatFunc P ∧ elimInProof_138 κ (repIdentity_3 σ P) = elimInProof_138 κ P ∧ ∀ i, AlgImpl (repIdentity_3 σ P i)

def UniformBoundsGeneralPosition {s : ℕ} (κ : Fin s → ℂ) : Prop :=
  ∀ (ι : Type) [Fintype ι], ∃ c : ℕ, ∀ (S : ℕ) (a : ι → dEqAdd E) (P P' : ι → submoduleInProof_26 E), 2 ≤ S → TotalDegreeCondition a S →
    (∀ i, P i = 0 ↔ P' i = 0) → (∀ G : MvPolynomial (Fin s ⊕ (ι ⊕ ι)) ℤ, IsogenyEstimates.G.EncArrTopEncData G (S ^ c) →
      (MvPolynomial.aeval (Sum.elim κ (co P)) G = 0 ↔ MvPolynomial.aeval (Sum.elim κ (co P')) G = 0)) →
    (inlIdentity_2 a P = 0 ↔ inlIdentity_2 a P' = 0) ∧ ∃ X Y Z : MvPolynomial (Fin s ⊕ (ι ⊕ ι)) ℤ,
      IsogenyEstimates.G.EncArrTopEncData X (S ^ c) ∧ IsogenyEstimates.G.EncArrTopEncData Y (S ^ c) ∧ IsogenyEstimates.G.EncArrTopEncData Z (S ^ c) ∧ ∀ U ∈ ({P, P'} : Set (ι → submoduleInProof_26 E)),
        MvPolynomial.aeval (Sum.elim κ (co U)) Z ≠ 0 ∧
        sqrtInProof_3 (inlIdentity_2 a U) * MvPolynomial.aeval (Sum.elim κ (co U)) Z = MvPolynomial.aeval (Sum.elim κ (co U)) X ∧
        sqrtInProof_4 (inlIdentity_2 a U) * MvPolynomial.aeval (Sum.elim κ (co U)) Z = MvPolynomial.aeval (Sum.elim κ (co U)) Y

def DualNumberSubmoduleCondition : Prop :=
  ∃ (θ : UnlikelyIntersections.Z.DualNumberInProof ℂ ≃+* ℂ) (hat : (ℕ → submoduleInProof_26 E) →ₗ[dEqAdd E] submoduleInProof_26 E),
    (∀ c : ℂ, IsAlgebraic ℚ c → θ (UnlikelyIntersections.Z.dualNumber_6 c) = c) ∧ ∀ Q : ℕ → submoduleInProof_26 E,
      (hat Q = 0 ↔ ∀ᶠ m in hyp, Q m = 0) ∧ sqrtInProof_3 (hat Q) = θ (Germ.ofFun fun m => sqrtInProof_3 (Q m)) ∧
        sqrtInProof_4 (hat Q) = θ (Germ.ofFun fun m => sqrtInProof_4 (Q m))

def EvalElimCondition_2 : Prop :=
  ∀ (C : IntermediateField AlgebraicNumbersImpl ℂ) (δ δ' : Derivation C ℂ ℂ) (P Q : submoduleInProof_26 E) (α : dEqAdd E),
    subringIdentity δ (P + Q) = subringIdentity δ P + subringIdentity δ Q ∧ subringIdentity δ (α • P) = α * subringIdentity δ P ∧ δ (sqrtInProof_3 P) = subringIdentity δ P * sqrtInProof_4 P ∧
      subringIdentity (⁅δ, δ'⁆ : Derivation C ℂ ℂ) P = δ (subringIdentity δ' P) - δ' (subringIdentity δ P)

def IntermediateFieldAlgebraicNumbers : Prop :=
  ∀ (C : IntermediateField AlgebraicNumbersImpl ℂ) (δ : Derivation C ℂ ℂ) (P : submoduleInProof_26 E), δ (sqrtInProof_3 P) ≠ 0 →
    (∀ Q : submoduleInProof_26 E, SqrtAlgCondition (IntermediateField.adjoin C {sqrtInProof_3 P, sqrtInProof_4 P}) Q → ∃ α : dEqAdd E, subringIdentity δ Q = α * subringIdentity δ P) ∧
    ∀ w ∈ IntermediateField.adjoin C {sqrtInProof_3 P, sqrtInProof_4 P}, ∀ c ∈ C, δ w = c * subringIdentity δ P → c = 0

def AffineHeightInlIdentityCondition {s : ℕ} (κ : Fin s → ℂ) : Prop :=
  ∃ c : ℝ, 1 ≤ c ∧ (∀ P Q : submoduleInProof_26 E, AlgImpl P → AlgImpl Q → idealEqLog (P + Q) ≤ idealEqLog P + idealEqLog Q ∧
    (∀ k : ℤ, idealEqLog (k • P) = |(k : ℝ)| * idealEqLog P) ∧ (∀ α : dEqAdd E, idealEqLog (α • P) ≤ c * ‖(α : ℂ)‖ * idealEqLog P) ∧
    |idealEqLog P ^ 2 - affineHeightImpl (sqrtInProof_3 P)| ≤ c ∧ affineHeightImpl (sqrtInProof_4 P) ≤ 2 * affineHeightImpl (sqrtInProof_3 P) + c ∧ ∀ σ : EvalEvalCondition κ, idealEqLog (arithmeticActionImpl σ P) = idealEqLog P) ∧
    ∀ (n Q : ℕ) (y : Fin n → submoduleInProof_26 E) (a : Fin n → dEqAdd E), (∀ i, AlgImpl (y i)) → 1 ≤ Q → a ≠ 0 → inlIdentity_2 a y = 0 →
      ∃ b : Fin n → dEqAdd E, b ≠ 0 ∧ (∀ j, a j = 0 → b j = 0) ∧ TotalDegreeCondition b (c * (Q : ℝ) ^ (2 * n)) ∧
        idealEqLog (inlIdentity_2 b y) ≤ c * computableGt_20 y / Q

def CharZeroNumberFieldCondition_2 {s : ℕ} (κ : Fin s → ℂ) : Prop :=
  ∃ c : ℕ, ∀ (P : submoduleInProof_26 E) (d : ℕ), AlgImpl P → elimInProof_138 κ ![P] ≤ d → idealEqLog P * ((d : ℝ) + 1) ^ c ≤ 1 →
    ∃ k : ℕ, 0 < k ∧ k ≤ (d + 1) ^ c ∧ k • P = 0

def SubmoduleIsHomogeneousCondition : Prop :=
  ∀ (F Γ : Type) [Field F] [LinearOrderedCommGroupWithZero Γ] (v : Valuation F Γ) (φ : F →+* ℂ)
    (l x y x' y' t : F) (Q Q' : submoduleInProof_26 E), φ l = E.l → v 2 = 1 → v l = 1 → v (1 - l) = 1 → Q ≠ 0 → Q' ≠ 0 →
    Q ≠ Q' → φ x = sqrtInProof_3 Q → φ y = sqrtInProof_4 Q → φ x' = sqrtInProof_3 Q' → φ y' = sqrtInProof_4 Q' → φ t = sqrtInProof_3 (Q' - Q) →
    ((v x ≤ 1 ∧ v (x' - x) < 1 ∧ v (y' - y) < 1) ∨ (1 < v x ∧ 1 < v x')) → 1 < v t

def B2Impl : Prop :=
  (∀ (ι : Type) [Fintype ι] [DecidableEq ι] (B L : Submodule (dEqAdd E) (ι → dEqAdd E)),
    finrankIntermediateField (B ⊔ L) + finrankIntermediateField (B ⊓ L) = finrankIntermediateField B + finrankIntermediateField L ∧
    (∃ b : Fin (finrankIntermediateField B) → ι → dEqAdd E, LinearIndependent (dEqAdd E) b ∧ (∀ l, b l ∈ B) ∧
      ∃ r : ℕ, 0 < r ∧ ∀ a ∈ B, r • a ∈ Submodule.span (dEqAdd E) (Set.range b)) ∧
    (∃ J : Finset ι, J.card + finrankIntermediateField B = Fintype.card ι ∧ ∀ a ∈ B, (∀ i, i ∉ J → a i = 0) → a = 0) ∧
    (Fintype.card ι ≤ finrankIntermediateField B → ∃ r : ℕ, 0 < r ∧ ∀ a : ι → dEqAdd E, r • a ∈ B) ∧
    ((∀ a ∈ L, ∃ q : dEqAdd E, q ≠ 0 ∧ q • a ∈ B) → finrankIntermediateField L ≤ finrankIntermediateField B) ∧
    (∀ C : IntermediateField AlgebraicNumbersImpl ℂ, Module.finrank C (mvPolynomialEqAlgebraMap_10 C B) = finrankIntermediateField B) ∧
    ∀ (τ : Type) [Fintype τ] (a : τ → ι → dEqAdd E),
      (∀ v ∈ L, ∃ q : dEqAdd E, q ≠ 0 ∧ q • v ∈ Submodule.span (dEqAdd E) (Set.range a)) →
      ∃ T : Finset τ, finrankIntermediateField (B ⊔ L) ≤ T.card + finrankIntermediateField B ∧ ∀ (C : IntermediateField AlgebraicNumbersImpl ℂ) (lam : τ → C),
        (∑ l ∈ T, lam l • fun i => (a l i : ℂ)) ∈ mvPolynomialEqAlgebraMap_10 C B → ∀ l ∈ T, lam l = 0) ∧
  (∀ (k n : ℕ) (L : Submodule (dEqAdd E) (Fin k × Fin n → dEqAdd E)), ∃ fromBlocksIdentity : Fin k → Submodule (dEqAdd E) (Fin n → dEqAdd E),
    finrankIntermediateField L = ∑ i, finrankIntermediateField (fromBlocksIdentity i) ∧ ∀ i a, a ∈ fromBlocksIdentity i ↔
      ∃ v ∈ L, (∀ p : Fin k × Fin n, i < p.1 → v p = 0) ∧ a = fun l => v (i, l)) ∧
  ∀ (n : ℕ) (L : Submodule (dEqAdd E) (Fin n → dEqAdd E)) (S : ℝ), 1 ≤ S →
    (∀ a ∈ L, a ≠ 0 → ∃ b ∈ L, b ≠ 0 ∧ (∀ j, a j = 0 → b j = 0) ∧ TotalDegreeCondition b S) →
    (∃ b : Fin n → Fin n → dEqAdd E, (∀ l, b l ∈ L ∧ TotalDegreeCondition (b l) S) ∧
      ∀ v ∈ L, ∃ q : dEqAdd E, q ≠ 0 ∧ q • v ∈ Submodule.span (dEqAdd E) (Set.range b)) ∧
    (finrankIntermediateField L < n → ∃ e : Fin n → dEqAdd E, e ≠ 0 ∧ TotalDegreeCondition e (S ^ n) ∧ ∀ a ∈ L, a ⬝ᵥ e = 0)

structure Base {s : ℕ} (κ : Fin s → ℂ) : Prop where
  zilberPinkHeightsIdentity : ZetaCarrier E κ
  q0 : LatticeSubmoduleCondition E
  q1Impl : IsNoetherianRingIsAlgebraicCondition E
  aut : SubfieldCountableCondition
  act : SubringCoreConditionCondition E κ
  con : UniformBoundsGeneralPosition E κ
  hat : DualNumberSubmoduleCondition E
  om : EvalElimCondition_2 E
  ht : AffineHeightInlIdentityCondition E κ
  b2Impl : B2Impl E

def IntermediateFieldAlgebraicNumbers_3 : Prop :=
  ∀ (C : IntermediateField AlgebraicNumbersImpl ℂ) [IsAlgClosed C] (ι : Type) [Fintype ι] (P : ι → submoduleInProof_26 E) (γ : ι → C) (w : ℂ),
    (∀ δ : Derivation C ℂ ℂ, δ w = ∑ i, (γ i : ℂ) * subringIdentity δ (P i)) → (fun i => (γ i : ℂ)) ∈ mvPolynomialEqAlgebraMap_10 C (submoduleInProof_569 C P)

def IntermediateFieldAlgebraicNumbers_2 : Prop :=
  ∀ (C : IntermediateField AlgebraicNumbersImpl ℂ) [IsAlgClosed C] (ι L Z : Type) [Fintype ι] [Fintype L] [Fintype Z]
    (Δ : Set (Derivation C ℂ ℂ)) (P : ι → submoduleInProof_26 E) (c : L → ι → C) (w : L → ℂ) (D : Z → Derivation C ℂ ℂ)
    (ixImpl : Z → ι), (∀ f : ℂ, (∀ δ ∈ Δ, δ f = 0) → f ∈ C) →
    (∀ lam : L → C, (∑ l, lam l • fun i => (c l i : ℂ)) ∈ mvPolynomialEqAlgebraMap_10 C (submoduleInProof_569 C P) → lam = 0) →
    (∀ δ ∈ Δ, ∀ l, δ (w l) = ∑ i, (c l i : ℂ) * subringIdentity δ (P i)) →
    (∀ k, D k ∈ Δ) → (∀ k k', D k (sqrtInProof_3 (P (ixImpl k'))) = 0 ↔ k ≠ k') →
      Fintype.card L + Fintype.card Z ≤ aevalLeMul C (Sum.elim (co P) w)

def SubmoduleAlgebraicNumbersCondition : Prop :=
  ∀ (ι : Type) [Fintype ι] (P : ℕ → ι → submoduleInProof_26 E),
    ∀ᶠ m in hyp, finrankIntermediateField (submoduleInProof_595 (P m)) + aevalLeMul AlgebraicNumbersImpl (co (P m)) ≤ finrankIntermediateField (submoduleInProof_232 P) + letIAlgS AlgebraicNumbersImpl fun m => co (P m)

def DepConstantFamilyCondition (n : ℕ) : Prop :=
  ∀ P : ℕ → Fin n → submoduleInProof_26 E, (∀ m i, AlgImpl (P m i)) → submoduleInProof_308 P = ⊥ → ∀ᶠ m in hyp, finrankIntermediateField (submoduleRatFunc (P m)) ≤ subringIdentitySubmodule P

variable {E}

def notInPrime {n : ℕ} (P : ℕ → Fin n → submoduleInProof_26 E) : Prop :=
  0 < n ∧ (∀ m i, AlgImpl (P m i)) ∧ submoduleInProof_308 P = ⊥ ∧ ∀ (k : ℕ) (b : Fin k → Fin n → dEqAdd E), k < n →
    LinearIndependent (dEqAdd E) b → ∀ᶠ m in hyp, subringIdentitySubmodule P + k <
      subringIdentitySubmodule (fun m => submoduleInProof_475 b (P m)) + finrankIntermediateField (Submodule.span (dEqAdd E) (Set.range b) ⊔ submoduleRatFunc (P m))

def elimInProof_4 {s n : ℕ} (κ : Fin s → ℂ) (P : ℕ → Fin n → submoduleInProof_26 E) (m : ℕ) : ℕ := elimInProof_138 κ (P m) + 2

def MvPolynomialAlgebraicNumbers_3 {n : ℕ} (P η : Fin n → submoduleInProof_26 E) : Prop :=
  finrankIntermediateField (submoduleInProof_595 η) < n ∧ finrankIntermediateField (submoduleInProof_595 η ⊔ submoduleRatFunc P) ≤ finrankIntermediateField (submoduleInProof_595 η) + aevalLeMul AlgebraicNumbersImpl (co η) ∧ ∀ b ∈ submoduleInProof_595 η, inlIdentity_2 b η = inlIdentity_2 b P

def SubmoduleMvPolynomialCondition_3 {s n : ℕ} (κ : Fin s → ℂ) (P : ℕ → Fin n → submoduleInProof_26 E) : Prop :=
  ∃ (σ : ℕ → EvalEvalCondition κ) (η : ℕ → Fin n → submoduleInProof_26 E),
    (∀ G : MvPolynomial (Fin n ⊕ Fin n) ℚ, (∀ᶠ m in hyp, MvPolynomial.aeval (co (P m)) G = 0) →
      ∀ᶠ m in hyp, MvPolynomial.aeval (co (η m)) G = 0) ∧ ∀ᶠ m in hyp, MvPolynomialAlgebraicNumbers_3 (repIdentity_3 (σ m) (P m)) (η m)

def AnalyticAtNhdsCondition_3 {k c e : ℕ} (Z : Set (Fin k → ℂ)) (β : Fin e → ℂ) (a : Fin c → Fin k → ℂ) (p : Fin k → ℂ) : Prop :=
  ∃ (d : ℂ → Fin c × Fin e → ℂ) (ζ : ℂ → Fin k → ℂ), AnalyticAt ℂ d 0 ∧ AnalyticAt ℂ ζ 0 ∧ ζ 0 = p ∧
    ¬ (∀ᶠ t in nhds (0 : ℂ), ζ t = p) ∧
    (∀ᶠ t in nhds (0 : ℂ), ζ t ∈ Z ∧ ∀ l, ∑ j, a l j * ζ t j = ∑ r, β r * d t (l, r)) ∧
    ∀ u u' : Fin c × Fin e, ∃ H : MvPolynomial (Fin 2) ℂ, H ≠ 0 ∧
      ∀ᶠ t in nhds (0 : ℂ), MvPolynomial.eval ![d t u, d t u'] H = 0

def AnalyticAtNhdsCondition_2 {k : ℕ} (Z : Set (Fin k → ℂ)) : Prop :=
  ∀ p : Fin k → ℂ, ∃ (N : ℕ) (F : Fin N → (Fin k → ℂ) → ℂ), (∀ i, AnalyticAt ℂ (F i) p) ∧
    ∀ᶠ ζ in nhds p, ζ ∈ Z → (∀ i, F i ζ = 0) ∧ ∀ᶠ ζ' in nhds ζ, (∀ i, F i ζ' = 0) → ζ' ∈ Z

def BaseCondition_8 : Prop :=
  ∀ (k c e : ℕ) (Z : Set (Fin k → ℂ)) (β : Fin e → ℂ) (ρ ε : ℝ), AnalyticAtNhdsCondition_2 Z → 0 < ε → ∃ c0 : ℝ, ∀ T : ℝ,
    1 ≤ T → ∀ (a : Fin c → Fin k → ℂ) (subringMvPolynomial : Finset (Fin k → ℂ)),
      (∀ ζ ∈ subringMvPolynomial, ζ ∈ Z ∧ ‖ζ‖ ≤ ρ ∧ ∃ d : Fin c × Fin e → ℤ, (∀ u, |(d u : ℝ)| ≤ T) ∧
        ∀ l, ∑ j, a l j * ζ j = ∑ r, β r * (d (l, r) : ℂ)) →
      c0 * T ^ ε < (subringMvPolynomial.card : ℝ) → ∃ p ∈ subringMvPolynomial, AnalyticAtNhdsCondition_3 Z β a p

variable (E)

def latticeSubgroup {n : ℕ} (subgroupInProof_8 : Finset (MvPolynomial (Fin n ⊕ Fin n) ℚ)) : Set (Fin n → ℂ) :=
  {ζ | (∀ i, ζ i ∉ E.L.lattice) ∧ ∀ G ∈ subgroupInProof_8,
    MvPolynomial.aeval (Sum.elim (fun i => inlEqValueNonpos E (ζ i)) fun i => derivWeierstrassPInProof E (ζ i)) G = 0}

def M1Impl : Prop :=
  ∀ (n : ℕ) (P : ℕ → Fin n → submoduleInProof_26 E), (∀ k < n, DepConstantFamilyCondition E k) → (∀ m i, AlgImpl (P m i)) → submoduleInProof_308 P = ⊥ →
    (∀ᶠ m in hyp, subringIdentitySubmodule P < finrankIntermediateField (submoduleRatFunc (P m))) → notInPrime P

def AlgebraicNumbersIsCMCondition {s : ℕ} (κ : Fin s → ℂ) : Prop :=
  (∀ (n : ℕ) (P : ℕ → Fin n → submoduleInProof_26 E), notInPrime P → (∀ σ : ℕ → EvalEvalCondition κ, notInPrime fun m => repIdentity_3 (σ m) (P m)) ∧
    ∀ S : ℝ, ∀ᶠ m in hyp, SubmoduleSubringIdentityCondition (P m) S) ∧
  ∀ (ι τ : Type) [Fintype ι] [Fintype τ] (P P' : ℕ → ι → submoduleInProof_26 E) (b : τ → ι → dEqAdd E),
    (∀ᶠ m in hyp, ∀ i, P m i = 0 ↔ P' m i = 0) → (∀ G : MvPolynomial (Fin s ⊕ (ι ⊕ ι)) ℤ, ∀ᶠ m in hyp,
      MvPolynomial.aeval (Sum.elim κ (co (P m))) G = 0 ↔ MvPolynomial.aeval (Sum.elim κ (co (P' m))) G = 0) →
      subringIdentitySubmodule (fun m => submoduleInProof_475 b (P m)) = subringIdentitySubmodule (fun m => submoduleInProof_475 b (P' m)) ∧ subringIdentitySubmodule P = subringIdentitySubmodule P' ∧
        subringIdentitySubmodule (fun m => submoduleInProof_475 b (P m)) ≤ subringIdentitySubmodule P

def MvPolynomialAlgebraicNumbers : Prop := ∀ (n : ℕ) (subgroupInProof_8 : Finset (MvPolynomial (Fin n ⊕ Fin n) ℚ)), AnalyticAtNhdsCondition_2 (latticeSubgroup E subgroupInProof_8)

def C2Impl : Prop :=
  ∀ (n c : ℕ) (subgroupInProof_8 : Finset (MvPolynomial (Fin n ⊕ Fin n) ℚ)) (a : Fin c → Fin n → dEqAdd E) (p : Fin n → ℂ),
    AnalyticAtNhdsCondition_3 (latticeSubgroup E subgroupInProof_8) ![E.L.ω₁, E.L.ω₂] (fun l j => (a l j : ℂ)) p →
    (∀ i, AlgImpl (Submodule.Quotient.mk (p i) : submoduleInProof_26 E)) →
    (∀ v ∈ submoduleRatFunc fun i => (Submodule.Quotient.mk (p i) : submoduleInProof_26 E),
      ∃ q : dEqAdd E, q ≠ 0 ∧ q • v ∈ Submodule.span (dEqAdd E) (Set.range a)) →
      ∃ η : Fin n → submoduleInProof_26 E, (∀ G ∈ subgroupInProof_8, MvPolynomial.aeval (co η) G = 0) ∧
        MvPolynomialAlgebraicNumbers_3 (fun i => (Submodule.Quotient.mk (p i) : submoduleInProof_26 E)) η

def fEqFinrank {s : ℕ} (κ : Fin s → ℂ) : Prop :=
  ∀ (n : ℕ) (P : ℕ → Fin n → submoduleInProof_26 E), notInPrime P → (∃ j : ℕ, ∀ᶠ m in hyp, computableGt_20 (P m) ≤ (elimInProof_4 κ P m : ℝ) ^ j) → SubmoduleMvPolynomialCondition_3 κ P
def logHeightDistinct {s : ℕ} (κ : Fin s → ℂ) : Prop := ∀ (n : ℕ) (P : ℕ → Fin n → submoduleInProof_26 E), notInPrime P → SubmoduleMvPolynomialCondition_3 κ P → False

variable {E}

def lamInProof {s n : ℕ} (κ : Fin s → ℂ) (u : Fin n → submoduleInProof_26 E) (θ : ℝ) : Prop :=
  ∀ σ : EvalEvalCondition κ, repIdentity_3 σ u ≠ u → ∃ b : Fin n → dEqAdd E, inlIdentity_2 b (repIdentity_3 σ u - u) ≠ 0 ∧ idealEqLog (inlIdentity_2 b (repIdentity_3 σ u - u)) ≤ θ

def submoduleMatrix_2 {s n : ℕ} (κ : Fin s → ℂ) (P u : Fin n → submoduleInProof_26 E) (Y : ℝ) : Set (EvalEvalCondition κ) :=
  {σ | (∀ τ : EvalEvalCondition κ, repIdentity_3 σ (repIdentity_3 τ u) = repIdentity_3 τ u) ∧ ∀ τ τ' : EvalEvalCondition κ,
    (∀ k, idealEqLog (arithmeticActionImpl τ (P k) - arithmeticActionImpl τ' (P k)) ≤ Y) → repIdentity_3 σ (repIdentity_3 τ P - repIdentity_3 τ' P) = repIdentity_3 τ P - repIdentity_3 τ' P}

def SingleLieSubalgebraCases {s n : ℕ} (κ : Fin s → ℂ) (P u : Fin n → submoduleInProof_26 E) (Y : ℝ) : Set (Fin n → submoduleInProof_26 E) :=
  (fun σ : EvalEvalCondition κ => repIdentity_3 σ P) '' submoduleMatrix_2 κ P u Y

def snocLast {s n : ℕ} (κ : Fin s → ℂ) (P : Fin n → submoduleInProof_26 E) (B : ℝ) : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : NumberField K) (φ : K →+* ℂ), (∀ i, Sum.elim κ (co P) i ∈ Set.range φ) ∧
    Module.finrank ℚ K = elimInProof_138 κ P ∧ logNumberField_2 K ≤ B

def Proj {n : ℕ} (P : ℕ → Fin n → submoduleInProof_26 E) (X : ℕ → ℕ) (A : ℕ → Fin n → Fin n → dEqAdd E) : Prop :=
  ∃ j0Impl : ℕ, ∀ᶠ m in hyp, (∀ l, TotalDegreeCondition (A m l) ((X m : ℝ) ^ j0Impl)) ∧
    ∃ q : dEqAdd E, q ≠ 0 ∧ ∀ a ∈ submoduleRatFunc (P m), ∑ l, a l • A m l = q • a

variable (E)

def colIdentityMemValuationSubring {s : ℕ} (κ : Fin s → ℂ) : Prop :=
  ∃ c : ℝ, 1 ≤ c ∧ ∀ (n Q : ℕ) (u : Fin n → submoduleInProof_26 E), (∀ i, AlgImpl (u i)) → 1 ≤ Q →
    SubmoduleSubringIdentityCondition u ((c * (Q : ℝ) ^ (2 * n)) ^ n) → lamInProof κ u (c * computableGt_20 u / Q)

def subIff {s : ℕ} (κ : Fin s → ℂ) : Prop :=
  ∃ (c : ℝ) (inlInr_2 : ℕ), 0 < inlInr_2 ∧ ∀ (submoduleInProof : Type) [Field submoduleInProof] [NumberField submoduleInProof] [IsGalois ℚ submoduleInProof] (φ : submoduleInProof →+* ℂ)
    (F : IntermediateField ℚ submoduleInProof) (n μ : ℕ) (u : Fin n → submoduleInProof_26 E) (θ : ℝ) (H : Subgroup (submoduleInProof ≃ₐ[ℚ] submoduleInProof))
    (k : Fin s → F) (z : Fin n ⊕ Fin n → F), (∀ i, φ (k i) = κ i) → (∀ i, φ (z i) = co u i) → lamInProof κ u θ →
    F.fixingSubgroup ≤ H → (∀ σ ∈ H, ∀ i, σ (k i : submoduleInProof) = k i) →
    ((fun (σ : submoduleInProof ≃ₐ[ℚ] submoduleInProof) i => σ (z i : submoduleInProof)) '' (H : Set (submoduleInProof ≃ₐ[ℚ] submoduleInProof))).ncard ≤ μ →
    ∀ T : Finset (HeightOneSpectrum (𝓞 F)),
      (∀ v ∈ T, (inlInr_2 : 𝓞 F) ∉ v.asIdeal ∧ ∃ w : HeightOneSpectrum (𝓞 submoduleInProof), w.asIdeal.LiesOver v.asIdeal ∧
        ∃ σ ∈ H, σ ∈ Ideal.inertia (submoduleInProof ≃ₐ[ℚ] submoduleInProof) w.asIdeal ∧ ∃ i, σ (z i : submoduleInProof) ≠ z i) →
      ∑ v ∈ T, Real.log (Ideal.absNorm v.asIdeal : ℝ) ≤
        (Module.finrank ℚ F : ℝ) * (μ : ℝ) ^ 2 * (θ ^ 2 + c)

def AlgebraicNumbersSubgroupCondition {s : ℕ} (κ : Fin s → ℂ) : Prop :=
  ∀ n μ : ℕ, ∃ c : ℕ, ∀ (P : Fin n → submoduleInProof_26 E) (A : Fin n → Fin n → dEqAdd E) (Y hEMembership_2 hStarIdentity : ℝ), (∀ i, AlgImpl (P i)) →
    0 ≤ Y → lamInProof κ P hEMembership_2 → (∀ τ : EvalEvalCondition κ, lamInProof κ (repIdentity_3 τ (submoduleInProof_475 A P)) hStarIdentity) → (SingleLieSubalgebraCases κ P (submoduleInProof_475 A P) Y).ncard ≤ μ →
      snocLast κ P (((elimInProof_138 κ P : ℝ) + 2) ^ c * (Y ^ 2 + hStarIdentity ^ 2 + 1) + c * hEMembership_2 ^ 2)

def logLeFinrank_2 : Prop :=
  ∀ (n : ℕ) (P : ℕ → Fin n → submoduleInProof_26 E) (X : ℕ → ℕ), (∀ m, 2 ≤ X m) → ∃ A : ℕ → Fin n → Fin n → dEqAdd E,
    Proj P X A ∧ ∀ j : ℕ, ∀ᶠ m in hyp, SubmoduleSubringIdentityCondition (submoduleInProof_475 (A m) (P m)) ((X m : ℝ) ^ j)

def MvPolynomialAevalCondition_50 : Prop :=
  ∀ (ι : Type) [Fintype ι] (y : ℕ → ι → ℂ) (X : ℕ → ℕ), (∀ m, 2 ≤ X m) →
    ∃ η : ℕ → ι → ℂ, ∀ j : ℕ, ∃ j' : ℕ, ∀ᶠ m in hyp, ∀ G G' : MvPolynomial ι ℤ, IsogenyEstimates.G.EncArrTopEncData G (X m ^ j) →
      IsogenyEstimates.G.EncArrTopEncData G' (X m ^ j) → (MvPolynomial.aeval (η m) G = 0 ↔ MvPolynomial.aeval (y m) G = 0) ∧
      (IsAlgebraic ℚ (MvPolynomial.aeval (η m) G / MvPolynomial.aeval (η m) G') →
        affineHeightImpl (MvPolynomial.aeval (y m) G / MvPolynomial.aeval (y m) G') ≤ (X m : ℝ) ^ j')

def AlgebraicNumbersSubgroupCondition_2 {s : ℕ} (κ : Fin s → ℂ) : Prop :=
  ∀ (ι : Type) [Fintype ι] (P : ℕ → ι → submoduleInProof_26 E) (X : ℕ → ℕ), (∀ m, 2 ≤ X m) → (∀ m i, AlgImpl (P m i)) →
    ∃ η : ℕ → ι → submoduleInProof_26 E, (∀ᶠ m in hyp, ∀ i, P m i = 0 ↔ η m i = 0) ∧
      (∀ G : MvPolynomial (Fin s ⊕ (ι ⊕ ι)) ℤ, ∀ᶠ m in hyp, MvPolynomial.aeval (Sum.elim κ (co (P m))) G = 0 ↔
        MvPolynomial.aeval (Sum.elim κ (co (η m))) G = 0) ∧
      ∀ j : ℕ, ∃ j' : ℕ, ∀ᶠ m in hyp, ∀ a : ι → dEqAdd E, TotalDegreeCondition a ((X m : ℝ) ^ j) →
        (inlIdentity_2 a (P m) = 0 → inlIdentity_2 a (η m) = 0) ∧ (AlgImpl (inlIdentity_2 a (η m)) → idealEqLog (inlIdentity_2 a (P m)) ≤ (X m : ℝ) ^ j')

def AlgebraicNumbersProjCondition {s : ℕ} (κ : Fin s → ℂ) : Prop :=
  ∀ (n : ℕ) (P : ℕ → Fin n → submoduleInProof_26 E) (X : ℕ → ℕ) (A : ℕ → Fin n → Fin n → dEqAdd E) (σ : ℕ → ℕ → EvalEvalCondition κ), notInPrime P →
    (∀ m, 2 ≤ X m) → Proj P X A → (∀ k m, submoduleInProof_475 (A m) (repIdentity_3 (σ k m) (P m)) = submoduleInProof_475 (A m) (P m)) →
      ∃ i, 1 ≤ i ∧ i ≤ n + 1 ∧ ∃ (r j : ℕ) (φ : Fin n → Fin i → Fin n → dEqAdd E), 0 < r ∧ ∀ᶠ m in hyp, ∀ l,
        idealEqLog (r • arithmeticActionImpl (σ i m) (P m l) - ∑ k : Fin i, inlIdentity_2 (φ l k) (repIdentity_3 (σ k m) (P m))) ≤ (X m : ℝ) ^ j

def AlgebraicNumbersProjCondition_3 {s : ℕ} (κ : Fin s → ℂ) : Prop :=
  ∀ (n : ℕ) (P : ℕ → Fin n → submoduleInProof_26 E) (X : ℕ → ℕ) (A : ℕ → Fin n → Fin n → dEqAdd E), notInPrime P → (∀ m, 2 ≤ X m) →
    Proj P X A → ∃ t0 j : ℕ, ∀ᶠ m in hyp, ∃ cl : EvalEvalCondition κ → Fin (t0 + 1), ∀ σ τ : EvalEvalCondition κ,
      submoduleInProof_475 (A m) (repIdentity_3 σ (P m)) = submoduleInProof_475 (A m) (P m) → submoduleInProof_475 (A m) (repIdentity_3 τ (P m)) = submoduleInProof_475 (A m) (P m) →
        cl σ = cl τ → ∀ l, idealEqLog (arithmeticActionImpl σ (P m l) - arithmeticActionImpl τ (P m l)) ≤ (X m : ℝ) ^ j

def MvPolynomialEvalCondition_4 {s : ℕ} (κ : Fin s → ℂ) : Prop :=
  ∀ (n : ℕ) (P : ℕ → Fin n → submoduleInProof_26 E) (H : ℕ → Subgroup (EvalEvalCondition κ)), notInPrime P →
    (∀ m, ∀ σ ∈ H m, ∀ τ ∈ H m, repIdentity_3 τ (repIdentity_3 σ (P m) - P m) = repIdentity_3 σ (P m) - P m) →
      ∃ r : ℕ, 0 < r ∧ ∀ᶠ m in hyp, ∀ σ ∈ H m, r • (repIdentity_3 σ (P m) - P m) = 0

def AlgebraicNumbersProjCondition_2 {s : ℕ} (κ : Fin s → ℂ) : Prop :=
  ∀ (n : ℕ) (P : ℕ → Fin n → submoduleInProof_26 E) (X : ℕ → ℕ) (A : ℕ → Fin n → Fin n → dEqAdd E), notInPrime P → (∀ m, 2 ≤ X m) →
    Proj P X A → ∃ μ j : ℕ, ∀ᶠ m in hyp, (SingleLieSubalgebraCases κ (P m) (submoduleInProof_475 (A m) (P m)) ((X m : ℝ) ^ j)).ncard ≤ μ

variable {E}

def toAffinePoint_2 {s n : ℕ} (κ : Fin s → ℂ) (P : ℕ → Fin n → submoduleInProof_26 E) : Prop :=
  ∀ j : ℕ, ∀ᶠ m in hyp, (elimInProof_4 κ P m : ℝ) ^ j < computableGt_20 (P m)

def Bd {n : ℕ} (P : ℕ → Fin n → submoduleInProof_26 E) (PadEtaleLamMvPolynomialMvPowerData : ℕ → ℝ) (a : Fin n → dEqAdd E) : Prop :=
  ∃ C : ℝ, ∀ᶠ m in hyp, idealEqLog (inlIdentity_2 a (P m)) ^ 2 ≤ C * PadEtaleLamMvPolynomialMvPowerData m

def MvPolynomialAlgebraicIndependent_4 {n : ℕ} (P : ℕ → Fin n → submoduleInProof_26 E) (PadEtaleLamMvPolynomialMvPowerData : ℕ → ℝ) : Prop :=
  ∀ (σ : Type) [Fintype σ] (b : Option σ → Fin n → dEqAdd E) (F : MvPolynomial (Option σ) ℤ) (ε : ℝ), 0 < ε →
    AlgebraicIndependent ℚ (mulEqDiagonal fun m (i : σ) => sqrtInProof_3 (inlIdentity_2 (b (some i)) (P m))) →
    (∀ᶠ m in hyp, MvPolynomial.aeval (fun i => sqrtInProof_3 (inlIdentity_2 (b i) (P m))) F = 0 ∧ sqrtInProof_4 (inlIdentity_2 (b none) (P m)) *
      MvPolynomial.aeval (fun i => sqrtInProof_3 (inlIdentity_2 (b i) (P m))) (MvPolynomial.pderiv none F) ≠ 0) →
      ∃ C : ℝ, ∀ᶠ m in hyp, ∀ i, affineHeightImpl (aevalPderiv_2 F (fun i => sqrtInProof_3 (inlIdentity_2 (b i) (P m))) (fun i => sqrtInProof_4 (inlIdentity_2 (b i) (P m))) i) ≤
        ε * evalIdentity_7 (fun i => sqrtInProof_3 (inlIdentity_2 (b i) (P m))) + C * PadEtaleLamMvPolynomialMvPowerData m

variable (E)

def E1Impl {s : ℕ} (κ : Fin s → ℂ) : Prop :=
  ∀ (n : ℕ) (P : ℕ → Fin n → submoduleInProof_26 E), notInPrime P → toAffinePoint_2 κ P →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ m in hyp, snocLast κ (P m) (ε * computableGt_20 (P m) ^ 2)

def uniformPointsIffValuationSubring {s : ℕ} (κ : Fin s → ℂ) : Prop :=
  NumberFieldMvPolynomialCondition_127 → ∀ (n : ℕ) (P : ℕ → Fin n → submoduleInProof_26 E), toAffinePoint_2 κ P →
    (∀ ε : ℝ, 0 < ε → ∀ᶠ m in hyp, snocLast κ (P m) (ε * computableGt_20 (P m) ^ 2)) → ∃ PadEtaleLamMvPolynomialMvPowerData : ℕ → ℝ, (∀ m, 1 ≤ PadEtaleLamMvPolynomialMvPowerData m) ∧
      MvPolynomialAlgebraicIndependent_4 P PadEtaleLamMvPolynomialMvPowerData ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ m in hyp, PadEtaleLamMvPolynomialMvPowerData m ≤ ε * computableGt_20 (P m) ^ 2

def submoduleInProof_24 : Prop :=
  ∀ (ι : Type) [Fintype ι] (g : ℕ → ι → ℂ) (u : ℕ → ℂ), (∀ m i, IsAlgebraic ℚ (g m i)) →
    IsAlgebraic (IntermediateField.adjoin ℚ (Set.range (mulEqDiagonal g))) (Germ.ofFun u : UnlikelyIntersections.Z.DualNumberInProof ℂ) →
      ∃ C : ℝ, ∀ᶠ m in hyp, affineHeightImpl (u m) ≤ C * (1 + evalIdentity_7 (g m))

def MvPolynomialSubmoduleCondition_11 : Prop :=
  ∀ (σ τ : Type) [Fintype σ] [Fintype τ] (F : MvPolynomial (Option σ) ℤ) (U : Option σ → submoduleInProof_26 E)
    (b : τ → Option σ → dEqAdd E), MvPolynomial.aeval (fun i => sqrtInProof_3 (U i)) F = 0 →
    sqrtInProof_4 (U none) * MvPolynomial.aeval (fun i => sqrtInProof_3 (U i)) (MvPolynomial.pderiv none F) ≠ 0 →
    (∀ a : Option σ → dEqAdd E, IsAlgebraic (IntermediateField.adjoin ℚ
        (Set.range (aevalPderiv_2 F (fun i => sqrtInProof_3 (U i)) fun i => sqrtInProof_4 (U i)))) (sqrtInProof_3 (inlIdentity_2 a U)) →
      ∃ q : dEqAdd E, q ≠ 0 ∧ q • a ∈ Submodule.span (dEqAdd E) (Set.range b)) →
      ¬ AlgebraicIndependent ℚ fun k => sqrtInProof_3 (inlIdentity_2 (b k) U)

def IsOpenConvexCondition : Prop :=
  ∀ (n : ℕ) (P : ℕ → Fin n → submoduleInProof_26 E) (PadEtaleLamMvPolynomialMvPowerData : ℕ → ℝ), (∀ m i, AlgImpl (P m i)) → (∀ m, 1 ≤ PadEtaleLamMvPolynomialMvPowerData m) → MvPolynomialAlgebraicIndependent_4 P PadEtaleLamMvPolynomialMvPowerData →
    ∀ (τ : Type) [Fintype τ] (c : τ → Fin n → dEqAdd E), (∀ k, Bd P PadEtaleLamMvPolynomialMvPowerData (c k)) →
      AlgebraicIndependent ℚ (mulEqDiagonal fun m k => sqrtInProof_3 (inlIdentity_2 (c k) (P m))) → ∀ (r : ℕ) (z : Fin r → Fin n → dEqAdd E),
        (∀ lam : Fin r → dEqAdd E, Bd P PadEtaleLamMvPolynomialMvPowerData (∑ l, lam l • z l) → lam = 0) →
          AlgebraicIndependent ℚ (mulEqDiagonal fun m k => sqrtInProof_3 (inlIdentity_2 (Sum.elim c z k) (P m)))

def AlgebraicNumbersCondition : Prop :=
  ∀ (n : ℕ) (P : ℕ → Fin n → submoduleInProof_26 E) (PadEtaleLamMvPolynomialMvPowerData : ℕ → ℝ), notInPrime P → (∀ m, 1 ≤ PadEtaleLamMvPolynomialMvPowerData m) → MvPolynomialAlgebraicIndependent_4 P PadEtaleLamMvPolynomialMvPowerData →
    (∀ ε : ℝ, 0 < ε → ∀ᶠ m in hyp, PadEtaleLamMvPolynomialMvPowerData m ≤ ε * computableGt_20 (P m) ^ 2) → False

theorem coreSize {s : ℕ} {κ : Fin s → ℂ} (m1 : M1Impl E) (c3Impl : fEqFinrank E κ) (ofNatCond : logHeightDistinct E κ) (e1 : E1Impl E κ)
    (w1Impl : uniformPointsIffValuationSubring E κ) (e2 : AlgebraicNumbersCondition E) (h : NumberFieldMvPolynomialCondition_127) (n : ℕ) : DepConstantFamilyCondition E n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro P hP h0
    by_contra hc
    have hb : notInPrime P := m1 n P ih hP h0
      ((Ultrafilter.eventually_not.2 hc).mono fun m hm => Nat.lt_of_not_le hm)
    by_cases hs : ∃ j : ℕ, ∀ᶠ m in hyp, computableGt_20 (P m) ≤ (elimInProof_4 κ P m : ℝ) ^ j
    · exact ofNatCond n P hb (c3Impl n P hb hs)
    · have hl : toAffinePoint_2 κ P := fun j =>
        (Ultrafilter.eventually_not.2 fun hj => hs ⟨j, hj⟩).mono fun m hm => lt_of_not_ge hm
      obtain ⟨PadEtaleLamMvPolynomialMvPowerData, h1, h2, h3⟩ := w1Impl h n P hl (e1 n P hb hl)
      exact e2 n P PadEtaleLamMvPolynomialMvPowerData hb h1 h2 h3

def SubmoduleAlgCondition_2 : Prop :=
  ∀ (ι : Type) [Fintype ι] (P : ℕ → ι → submoduleInProof_26 E), (∀ m i, AlgImpl (P m i)) →
    ∀ᶠ m in hyp, finrankIntermediateField (submoduleRatFunc (P m)) ≤ finrankIntermediateField (submoduleInProof_308 P) + subringIdentitySubmodule P

def T2Impl {s : ℕ} (κ : Fin s → ℂ) : Prop :=
  ∀ (ι τ : Type) [Fintype ι] [Fintype τ] (P : ι → submoduleInProof_26 E) (U : τ → submoduleInProof_26 E) (S : ℝ),
    AlgebraicIndependent ℚ (fun k => sqrtInProof_3 (U k)) → ∃ (P' : ι ⊕ τ → submoduleInProof_26 E) (r : ℕ), 0 < r ∧ (∀ i, AlgImpl (P' i)) ∧
      (∀ k, r • P' (Sum.inr k) = 0) ∧
      (∀ a : ι ⊕ τ → dEqAdd E, TotalDegreeCondition a S → (inlIdentity_2 a (Sum.elim P U) = 0 ↔ inlIdentity_2 a P' = 0)) ∧
      (∀ i, P' i = 0 ↔ Sum.elim P U i = 0) ∧ ∀ G : MvPolynomial (Fin s ⊕ ((ι ⊕ τ) ⊕ (ι ⊕ τ))) ℤ,
        MvPolynomial.aeval (Sum.elim κ (co (Sum.elim P U))) G = 0 → MvPolynomial.aeval (Sum.elim κ (co P')) G = 0

def SpanBoundArithmeticActionCondition : Prop :=
  ∀ (ι τ : Type) [Fintype ι] [Fintype τ] (P : ι → submoduleInProof_26 E) (t : τ → ℂ), AlgebraicIndependent ℚ t →
    ∃ k : ℕ, ∀ U : τ → submoduleInProof_26 E, (∀ i, sqrtInProof_3 (U i) = t i + k) → ∀ (a : ι → dEqAdd E) (c : τ → dEqAdd E),
      inlIdentity_2 a P + inlIdentity_2 c U = 0 → c = 0

def SubmoduleAlgebraicIndependent : Prop :=
  ∀ (ι τ : Type) [Fintype ι] [Fintype τ] (P : ℕ → ι → submoduleInProof_26 E) (t : ℕ → τ → ℂ),
    (∀ᶠ m in hyp, AlgebraicIndependent ℚ (t m)) → ∀ᶠ m in hyp,
      finrankIntermediateField (submoduleRatFunc (P m)) + Fintype.card τ ≤ finrankIntermediateField (submoduleInProof_308 P) + aevalLeMul ℚ (Sum.elim (mulEqDiagonal fun m => co (P m)) (mulEqDiagonal t))

def submonoidInProof : Prop :=
  ∀ (n : ℕ) (q : Ideal (MvPolynomial (Fin (n + n)) ℂ)), Sub E n q → ∀ P : Fin n → submoduleInProof_26 E, (∀ i, P i ≠ 0) →
    Fin.append (fun i => sqrtInProof_3 (P i)) (fun i => sqrtInProof_4 (P i)) ∈ mvPolynomialAeval_3 q →
    (∀ F : MvPolynomial (Fin (n + n)) AlgebraicNumbersImpl,
      MvPolynomial.aeval (Fin.append (fun i => sqrtInProof_3 (P i)) fun i => sqrtInProof_4 (P i)) F = 0 →
        MvPolynomial.map (algebraMap AlgebraicNumbersImpl ℂ) F ∈ q) → finrankSubmodule_2 E (mvPolynomialAeval_3 q) = finrankIntermediateField (submoduleRatFunc P)

def IdealMvPolynomialCondition_5 : Prop :=
  ∀ (n : ℕ) (p : Ideal (MvPolynomial (Fin (n + n)) ℂ)), Sub E n p →
    ∃ S : Finset (MvPolynomial (Fin (n + n)) ℂ), (∀ F ∈ S, F ∉ p) ∧
      ∀ q, Sub E n q → p ≤ q → polynomialMvPolynomial_2 E n q < polynomialMvPolynomial_2 E n p → ∃ F ∈ S, F ∈ q

structure SubmoduleMatrixFrameData : Prop where
  q0 : ∀ E, LatticeSubmoduleCondition E
  q1Impl : ∀ E, IsNoetherianRingIsAlgebraicCondition E
  aut : SubfieldCountableCondition
  ex : IsAlgebraicCondition_8
  matrixZMod : ∀ E, LatticeSubmoduleCondition E → IsNoetherianRingIsAlgebraicCondition E → ZetaCarrierCondition E
  act : ∀ E {s} (κ : Fin s → ℂ), ZetaCarrier E κ → LatticeSubmoduleCondition E → IsNoetherianRingIsAlgebraicCondition E → SubfieldCountableCondition → SubringCoreConditionCondition E κ
  con : ∀ E {s} (κ : Fin s → ℂ), ZetaCarrier E κ → LatticeSubmoduleCondition E → IsNoetherianRingIsAlgebraicCondition E → UniformBoundsGeneralPosition E κ
  hat : ∀ E {s} (κ : Fin s → ℂ), ZetaCarrier E κ → LatticeSubmoduleCondition E → SubfieldCountableCondition → UniformBoundsGeneralPosition E κ → DualNumberSubmoduleCondition E
  om : ∀ E {s} (κ : Fin s → ℂ), ZetaCarrier E κ → LatticeSubmoduleCondition E → EvalElimCondition_2 E
  ht : ∀ E {s} (κ : Fin s → ℂ), ZetaCarrier E κ → LatticeSubmoduleCondition E → IsNoetherianRingIsAlgebraicCondition E → SubringCoreConditionCondition E κ → AffineHeightInlIdentityCondition E κ
  b2Impl : ∀ E, IsNoetherianRingIsAlgebraicCondition E → B2Impl E
  hMap_278 : ∀ E, LatticeSubmoduleCondition E → IntermediateFieldAlgebraicNumbers E
  red : ∀ E, LatticeSubmoduleCondition E → SubmoduleIsHomogeneousCondition E
  baseCondition_10 : BaseCondition_8
  baseInProof_24 : MvPolynomialAevalCondition_50
  finsuppStrictBound : submoduleInProof_24
  c1 : ∀ E, MvPolynomialAlgebraicNumbers E
  matrixLoc : ∀ E {s} (κ : Fin s → ℂ), Base E κ → CharZeroNumberFieldCondition_2 E κ
  res : ∀ E {s} (κ : Fin s → ℂ), Base E κ → IntermediateFieldAlgebraicNumbers E → IntermediateFieldAlgebraicNumbers_3 E
  axImpl : ∀ E {s} (κ : Fin s → ℂ), Base E κ → IntermediateFieldAlgebraicNumbers_3 E → IntermediateFieldAlgebraicNumbers_2 E
  wz : ∀ E {s} (κ : Fin s → ℂ), Base E κ → IntermediateFieldAlgebraicNumbers_2 E → SubmoduleAlgebraicNumbersCondition E
  m1 : ∀ E {s} (κ : Fin s → ℂ), Base E κ → M1Impl E
  prodEqMul : ∀ E {s} (κ : Fin s → ℂ), Base E κ → AlgebraicNumbersIsCMCondition E κ
  c2 : ∀ E {s} (κ : Fin s → ℂ), Base E κ → IntermediateFieldAlgebraicNumbers_2 E → C2Impl E
  c3Impl : ∀ E {s} (κ : Fin s → ℂ), Base E κ → CharZeroNumberFieldCondition_2 E κ → BaseCondition_8 → MvPolynomialAlgebraicNumbers E → C2Impl E → fEqFinrank E κ
  ofNatCond : ∀ E {s} (κ : Fin s → ℂ), Base E κ → AlgebraicNumbersIsCMCondition E κ → SubmoduleAlgebraicNumbersCondition E → logHeightDistinct E κ
  p1 : ∀ E {s} (κ : Fin s → ℂ), Base E κ → colIdentityMemValuationSubring E κ
  p3Impl : ∀ E {s} (κ : Fin s → ℂ), Base E κ → SubmoduleIsHomogeneousCondition E → subIff E κ
  mulVecAddMulVecSmul : ∀ E {s} (κ : Fin s → ℂ), Base E κ → SubmoduleDimCondition.SubmoduleNumberFieldCondition_3 → subIff E κ → AlgebraicNumbersSubgroupCondition E κ
  baseInProof_23 : SubmoduleDimCondition.SubmoduleNumberFieldCondition_3
  baseInProof : ∀ E {s} (κ : Fin s → ℂ), Base E κ → logLeFinrank_2 E
  baseInProof_11 : ∀ E {s} (κ : Fin s → ℂ), Base E κ → MvPolynomialAevalCondition_50 → AlgebraicNumbersSubgroupCondition_2 E κ
  hideal : ∀ E {s} (κ : Fin s → ℂ), Base E κ → AlgebraicNumbersIsCMCondition E κ → SubmoduleAlgebraicNumbersCondition E → AlgebraicNumbersSubgroupCondition_2 E κ → AlgebraicNumbersProjCondition E κ
  baseInProof_2 : ∀ E {s} (κ : Fin s → ℂ), Base E κ → AlgebraicNumbersProjCondition E κ → AlgebraicNumbersProjCondition_3 E κ
  fin : ∀ E {s} (κ : Fin s → ℂ), Base E κ → IntermediateFieldAlgebraicNumbers_3 E → MvPolynomialEvalCondition_4 E κ
  baseInProof_4 : ∀ E {s} (κ : Fin s → ℂ), Base E κ → AlgebraicNumbersProjCondition_3 E κ → MvPolynomialEvalCondition_4 E κ → AlgebraicNumbersProjCondition_2 E κ
  e1 : ∀ E {s} (κ : Fin s → ℂ), Base E κ → AlgebraicNumbersIsCMCondition E κ → colIdentityMemValuationSubring E κ → AlgebraicNumbersSubgroupCondition E κ → logLeFinrank_2 E → AlgebraicNumbersProjCondition_2 E κ → E1Impl E κ
  w1Impl : ∀ E {s} (κ : Fin s → ℂ), Base E κ → uniformPointsIffValuationSubring E κ
  baseInProof_22 : ∀ E {s} (κ : Fin s → ℂ), Base E κ → IntermediateFieldAlgebraicNumbers_3 E → MvPolynomialSubmoduleCondition_11 E
  w2Impl : ∀ E {s} (κ : Fin s → ℂ), Base E κ → submoduleInProof_24 → MvPolynomialSubmoduleCondition_11 E → IsOpenConvexCondition E
  e2 : ∀ E {s} (κ : Fin s → ℂ), Base E κ → IsOpenConvexCondition E → AlgebraicNumbersCondition E
  mvPolynomialInProof : ∀ E {s} (κ : Fin s → ℂ), Base E κ → (∀ n, DepConstantFamilyCondition E n) → SubmoduleAlgCondition_2 E
  t2 : ∀ E {s} (κ : Fin s → ℂ), Base E κ → T2Impl E κ
  t3Impl : ∀ E {s} (κ : Fin s → ℂ), Base E κ → SpanBoundArithmeticActionCondition E
  toSubringInProof : ∀ E {s} (κ : Fin s → ℂ), Base E κ → T2Impl E κ → SpanBoundArithmeticActionCondition E → SubmoduleAlgCondition_2 E → SubmoduleAlgebraicIndependent E
  g1 : ∀ E {s} (κ : Fin s → ℂ), Base E κ → SubmoduleIsHomogeneousCondition E → T2Impl E κ → submonoidInProof E
  oneMemPow : ∀ E {s} (κ : Fin s → ℂ), Base E κ → submonoidInProof E → SubmoduleAlgebraicIndependent E → IdealMvPolynomialCondition_5 E
  hMap_156 : (NumberFieldMvPolynomialCondition_127 → ∀ E, IdealMvPolynomialCondition_5 E) → IdealMvPolynomialCondition_25
  opt : IdealMvPolynomialCondition_25 → IdealMvPolynomialCondition_18

theorem hyperbolicGtAck (l : SubmoduleMatrixFrameData) : IdealMvPolynomialCondition_25 ∧ IdealMvPolynomialCondition_18 ∧ IsAlgebraicCondition_8 := by
  have hO : NumberFieldMvPolynomialCondition_127 → ∀ E, IdealMvPolynomialCondition_5 E := fun h E => by
    obtain ⟨s, κ, hk⟩ := l.matrixZMod E (l.q0 E) (l.q1Impl E)
    have ha := l.act E κ hk (l.q0 E) (l.q1Impl E) l.aut
    have hc := l.con E κ hk (l.q0 E) (l.q1Impl E)
    have b : Base E κ := ⟨hk, l.q0 E, l.q1Impl E, l.aut, ha, hc, l.hat E κ hk (l.q0 E) l.aut hc,
      l.om E κ hk (l.q0 E), l.ht E κ hk (l.q0 E) (l.q1Impl E) ha, l.b2Impl E (l.q1Impl E)⟩
    have hres := l.res E κ b (l.hMap_278 E (l.q0 E))
    have hax := l.axImpl E κ b hres
    have hwz := l.wz E κ b hax
    have hm2Impl := l.prodEqMul E κ b
    have hred := l.red E (l.q0 E)
    have hBaseIdentity_7 := l.baseInProof_4 E κ b (l.baseInProof_2 E κ b (l.hideal E κ b hm2Impl hwz (l.baseInProof_11 E κ b l.baseInProof_24))) (l.fin E κ b hres)
    exact l.oneMemPow E κ b (l.g1 E κ b hred (l.t2 E κ b)) (l.toSubringInProof E κ b (l.t2 E κ b) (l.t3Impl E κ b) (l.mvPolynomialInProof E κ b
      (coreSize E (l.m1 E κ b) (l.c3Impl E κ b (l.matrixLoc E κ b) l.baseCondition_10 (l.c1 E) (l.c2 E κ b hax))
        (l.ofNatCond E κ b hm2Impl hwz) (l.e1 E κ b hm2Impl (l.p1 E κ b) (l.mulVecAddMulVecSmul E κ b l.baseInProof_23 (l.p3Impl E κ b hred))
          (l.baseInProof E κ b) hBaseIdentity_7) (l.w1Impl E κ b) (l.e2 E κ b (l.w2Impl E κ b l.finsuppStrictBound (l.baseInProof_22 E κ b hres))) h)))
  exact ⟨l.hMap_156 hO, l.opt (l.hMap_156 hO), l.ex⟩

end

end ExpConditionCondition_2
