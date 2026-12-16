import P.CurvesOverFunctionFields.LieDerivativeTraces.OfSupportFiniteCoeEnd

noncomputable section

namespace Arithmetic.FunctionFieldCurves.LieDerivativeTraces

open Module
open scoped Classical

set_option linter.unusedVariables false

def EndCondition_3 : Prop := ∀ (k A V : Type) [Field k] [AddCommGroup A] [Module k A] [AddCommGroup V] [Module k V],
  (∀ E E' : A →ₗ[k] V, LinearMapRangeCondition_2 E → LinearMapRangeCondition_2 E' → LinearMapRangeCondition_2 (E + E') ∧ LinearMapRangeCondition_2 (E - E')) ∧
  (∀ (W : Type) [AddCommGroup W] [Module k W] (E : A →ₗ[k] V) (E' : V →ₗ[k] W),
    LinearMapRangeCondition_2 E ∨ LinearMapRangeCondition_2 E' → LinearMapRangeCondition_2 (E' ∘ₗ E)) ∧
  (∀ (E E' : End k A) (a : k), LinearMapRangeCondition_2 E → LinearMapRangeCondition_2 E' →
    linearMapTrace (E + E') = linearMapTrace E + linearMapTrace E' ∧ linearMapTrace (E - E') = linearMapTrace E - linearMapTrace E' ∧ linearMapTrace (a • E) = a * linearMapTrace E) ∧
  (∀ (u : A →ₗ[k] V) (v : V →ₗ[k] A), LinearMapRangeCondition_2 u → linearMapTrace (u ∘ₗ v) = linearMapTrace (v ∘ₗ u)) ∧
  (∀ (r : ℕ) (q : Fin r → A) (m : Matrix (Fin r) (Fin r) k) (E : End k A), LinearIndependent k q →
    (∀ f, E f ∈ Submodule.span k (Set.range q)) → (∀ i, E (q i) = ∑ j, m i j • q j) → LinearMapRangeCondition_2 E ∧ linearMapTrace E = m.trace) ∧
  ∀ (I : Type) (s : Finset I) (E : End k (I →₀ k)), (∀ v, (E v).support ⊆ s) →
    LinearMapRangeCondition_2 E ∧ linearMapTrace E = ∑ x ∈ s, E (Finsupp.single x 1) x

def EndCondition_4 : Prop := ∀ (k A V : Type) [Field k] [AddCommGroup A] [Module k A] [AddCommGroup V] [Module k V]
  (p : A →ₗ[k] V) (s : V →ₗ[k] A) (T T' : End k A) (U U' : End k V), OfSupportFiniteCoeCondition_2 p s →
    LinearMapRangeCondition_2 (p ∘ₗ T - U ∘ₗ p) → LinearMapRangeCondition_2 (p ∘ₗ T' - U' ∘ₗ p) →
    ofSupportFiniteCoe_2 p s (T * T' - T' * T) (U * U' - U' * U) = 0 ∧ LinearMapRangeCondition_2 (p ∘ₗ (T * T' - T' * T) - (U * U' - U' * U) ∘ₗ p) ∧
    ofSupportFiniteCoe_2 p s (T + T') (U + U') = ofSupportFiniteCoe_2 p s T U + ofSupportFiniteCoe_2 p s T' U' ∧
    ∀ hGt_10, LinearMapRangeCondition_2 (U - hGt_10) → ofSupportFiniteCoe_2 p s T hGt_10 = ofSupportFiniteCoe_2 p s T U + linearMapTrace (U - hGt_10)

def EndCondition_2 : Prop := ∀ (k A B : Type) [Field k] [AddCommGroup A] [Module k A] (Y : EvenAevalIdentityValuationData k A B),
  (∀ β f, ∃ i, Y.G β i f) ∧ (∀ T T', Y.detEqFromCols (T + T') = Y.detEqFromCols T + Y.detEqFromCols T') ∧
  ∀ (T : End k A) D N, Y.OfSupportFiniteCoeCondition T D N →
    (∀ D' N', D ⊆ D' → N ≤ N' → Y.OfSupportFiniteCoeCondition T D' N') ∧
    (∀ T', Y.OfSupportFiniteCoeCondition T' D N → Y.OfSupportFiniteCoeCondition (T * T' - T' * T) D (2 * N)) ∧
    (∀ β j lo hi f, Y.G β lo f → j + N < hi → Y.c β j (T f) = ∑ l ∈ Finset.Ico lo hi, Y.m T β j l * Y.c β l f) ∧
    ∀ f β (i : ℕ), (∀ f', Y.G β 0 f' → Y.c β (valuationSubringInProof_2 i) (T f') = 0) → Y.mNePolynomial (T f) (β, i) = Y.detEqFromCols T (Y.mNePolynomial f) (β, i)

def EtaleCoordinatesSourceCondition : Prop := ∀ (k A B : Type) [Field k] [AddCommGroup A] [Module k A] (Y : EvenAevalIdentityValuationData k A B) s
  (T T' : End k A) D N, OfSupportFiniteCoeCondition_2 Y.mNePolynomial s → Y.OfSupportFiniteCoeCondition T D N → Y.OfSupportFiniteCoeCondition T' D N →
    Y.rankLeMinpoly s (T + T') = Y.rankLeMinpoly s T + Y.rankLeMinpoly s T' ∧
    Y.rankLeMinpoly s (T * T' - T' * T) = ∑ β ∈ D, ∑ j ∈ Finset.range N, ∑ l ∈ Finset.range N,
      (Y.m T' β (valuationSubringInProof_2 j) l * Y.m T β l (valuationSubringInProof_2 j) - Y.m T β (valuationSubringInProof_2 j) l * Y.m T' β l (valuationSubringInProof_2 j))

def WittVectorSubfieldCarrier : Prop := ∀ (k A B : Type) [Field k] [AddCommGroup A] [Module k A] (Y : EvenAevalIdentityValuationData k A B) s (n : ℤ)
  (T T' : End k A) α α', OfSupportFiniteCoeCondition_2 Y.mNePolynomial s → Y.PermEquivPermData n T α → Y.PermEquivPermData n T' α' →
    6 * Y.rankLeMinpoly s (T * T' - T' * T) = (ofSupportFiniteCoe n : k) * castGtDistinct α α'

def NumberFieldSquarefreeCondition : Prop := ∀ (k A B ι : Type) [Field k] [AddCommGroup A] [Module k A] (Y : EvenAevalIdentityValuationData k A B) (n : ℤ) argInProof_2 Γ
  (π : ι → B) D e (r : ℕ) (q : Fin r → A), Y.MaxCandidateOrderCondition n argInProof_2 Γ π D e q → ∃ s : (B × ℕ →₀ k) →ₗ[k] A,
    (∀ f, f - s (Y.mNePolynomial f) ∈ Submodule.span k (Set.range q)) ∧
    (∀ v, ∀ y ∈ (v - Y.mNePolynomial (s v)).support, y.1 ∈ argInProof_2 ∧ (y.2 : ℤ) < n) ∧
    (∀ x ∈ D, ∀ j, s (Finsupp.single (π x, j) 1) = e x j) ∧
    ∀ β ∈ argInProof_2, ∀ j : ℕ, (j : ℤ) + 1 < n → s (Finsupp.single (β, j) 1) = 0

def EndImageCondition : Prop := ∀ (k A B ι : Type) [Field k] [AddCommGroup A] [Module k A] (Y : EvenAevalIdentityValuationData k A B) (n : ℤ) argInProof_2 Γ
  (π : ι → B) D e (r : ℕ) (q : Fin r → A) (T : End k A) (α : B → ℤ → k) (N : ℕ) (τ : k),
  Y.MaxCandidateOrderCondition n argInProof_2 Γ π D e q → Y.PermEquivPermData n T α →
  (∀ β i, i < (if β ∈ D.image π then 1 - (N : ℤ) else if β ∈ argInProof_2 then 1 else 0) → α β i = 0) →
  MatrixRangeCondition_2 (fun x i => Y.c (π x) i) T n (fun x => α (π x) 1) D N e q τ →
    ∃ s, OfSupportFiniteCoeCondition_2 Y.mNePolynomial s ∧ 2 * Y.rankLeMinpoly s T = 2 * τ - ((n * (n - 1) : ℤ) : k) * ∑ β ∈ argInProof_2, α β 1

def EndCondition : Prop := ∀ (k A B ι : Type) [Field k] [AddCommGroup A] [Module k A] (Y : EvenAevalIdentityValuationData k A B) (n : ℤ) argInProof_2 Γ
  (π : ι → B) D e (r : ℕ) (q : Fin r → A) (T T₀ T₁ T₂ : End k A) (α α₀ α₁ α₂ : B → ℤ → k) (N : ℕ) (τ : k),
  Y.MaxCandidateOrderCondition n argInProof_2 Γ π D e q → Y.PermEquivPermData n T α → Y.PermEquivPermData n T₀ α₀ → Y.PermEquivPermData n T₁ α₁ → Y.PermEquivPermData n T₂ α₂ →
  T + T = (T₀ * T₂ - T₂ * T₀) + (T * T₁ - T₁ * T) →
  (∀ β i, i < (if β ∈ D.image π then 1 - (N : ℤ) else if β ∈ argInProof_2 then 1 else 0) → α β i = 0) →
  MatrixRangeCondition_2 (fun x i => Y.c (π x) i) T n (fun x => α (π x) 1) D N e q τ →
    12 * τ = (ofSupportFiniteCoe n : k) * (castGtDistinct α₀ α₂ + castGtDistinct α α₁) + ((6 * n * (n - 1) : ℤ) : k) * ∑ β ∈ argInProof_2, α β 1

def MatrixPosDefCondition_7 : Prop := ∀ (k : Type) [Field k] (d : Derivation ℤ k k) (r : ℕ) (g : Matrix (Fin r) (Fin r) k),
  g.det ≠ 0 → (g.map d * g⁻¹).trace = d g.det / g.det

def EndConditionCondition_12 : Prop := EndCondition_3
def EndConditionCondition_7 : Prop := EndCondition_3 → EndCondition_4
def EndConditionCondition_6 : Prop := EndCondition_2
def IntegralPointsCondition : Prop := EndCondition_3 → EndCondition_4 → EndCondition_2 → EtaleCoordinatesSourceCondition
def EndConditionCondition_10 : Prop := EndCondition_2 → EtaleCoordinatesSourceCondition → WittVectorSubfieldCarrier
def ArithmeticSuperellipticCondition : Prop := NumberFieldSquarefreeCondition
def EndConditionCondition_2 : Prop := EndCondition_3 → EndCondition_2 → NumberFieldSquarefreeCondition → EndImageCondition
def EndConditionCondition : Prop := EndCondition_2 → EtaleCoordinatesSourceCondition → WittVectorSubfieldCarrier → EndImageCondition → EndCondition
def ArithmeticCondition_296 : Prop := MatrixPosDefCondition_7

end Arithmetic.FunctionFieldCurves.LieDerivativeTraces
