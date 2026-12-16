import P.TranscendenceValuations.ProjectiveEndomorphisms.AckSize
import P.ArithmeticDynamics.UniformPreperiodicity.ProjectiveSpaceStatements
set_option autoImplicit false

noncomputable section
namespace CanonicalHeights
open Module Filter Matrix
open Fintype (card)
abbrev Q := AlgebraicClosure ℚ
abbrev intermediateFieldAlgebraicNumbers_2 := IntermediateField ℚ Q
abbrev AlgebraicNumbersAddMonoidEndData := AbsoluteValue Q ℝ
def mapDomainEqDegree (k R : ℕ) : ℕ := (2 ^ ·)^[20 * k] (R + 65536)
section uniformMordellCountSharpEqRoot
variable {ι κ T D : Type}
def ht [Finite ι] (x : ι → Q) : ℝ :=
  sSup {r | ∃ (F : intermediateFieldAlgebraicNumbers_2) (_ : NumberField F) (y : ι → F), x = (fun i => (y i : Q)) ∧ r = Height.logHeight y / finrank ℚ F}
def ackMembership (x : ι → Q) : Option ι → Q := fun o => o.elim 1 x
def IdealIndRenameBindData (x y : ι → Q) : Prop := ∃ c : Q, c ≠ 0 ∧ x = c • y
def subalgebraInProof (k : intermediateFieldAlgebraicNumbers_2) (x : ι → Q) : Prop := ∀ i, x i ∈ k
def subringMvPolynomial_3 (k : intermediateFieldAlgebraicNumbers_2) (x : ι → Q) : Prop := ∃ y, subalgebraInProof k y ∧ IdealIndRenameBindData x y
def dNotMemAdjoin (v : AlgebraicNumbersAddMonoidEndData) (x : ι → Q) : ℝ := ⨆ i, v (x i)
open Classical in
def wt (v : AlgebraicNumbersAddMonoidEndData) (C : ℕ) : ℝ := if IsNonarchimedean v then 1 else C
def evalEqSum (x : ι → Q) (y : κ → Q) : ι × κ → Q := fun p => x p.1 * y p.2
def optionEquivLeftEqZero (e : ℕ) (x : ι → Q) : (Fin e → ι) → Q := fun w => ∏ s, x (w s)
abbrev subringInProof_4 (e : ℕ) (ι : Type) := (Fin e → ι) → Q
abbrev matrixInProof_18 (ι : Type) := Matrix (ι × ι) ((Fin 2 → ι) × (Fin 2 → ι)) Q
variable [Fintype ι] [Fintype κ] [AddCommGroup T] [AddCommGroup D]
def castGtNeSec (L : matrixInProof_18 ι) (x y : ι → Q) : ι × ι → Q := L *ᵥ evalEqSum (optionEquivLeftEqZero 2 x) (optionEquivLeftEqZero 2 y)
structure MatrixAckData (x : T → ι → Q) (L : matrixInProof_18 ι) : Prop where
  ne : ∀ a, x a ≠ 0
  add : ∀ a b, IdealIndRenameBindData (castGtNeSec L (x a) (x b)) (evalEqSum (x (a + b)) (x (a - b)))
def ValuationSubringMvPolynomial (ξ : D → ι → Q) (L : matrixInProof_18 ι) : Prop := ∀ a b, castGtNeSec L (ξ a) (ξ b) = evalEqSum (ξ (a + b)) (ξ (a - b))
omit [AddCommGroup T] in
def isAlgClosedIsLocalRing (x : T → ι → Q) (S : Set T) : Set T := {b | ∀ e (p : subringInProof_4 e ι), (∀ a ∈ S, p ⬝ᵥ optionEquivLeftEqZero e (x a) = 0) → p ⬝ᵥ optionEquivLeftEqZero e (x b) = 0}
def submoduleInProof_6 (S : Set T) (n : ℕ) : Set T := {a | ∃ l : List T, l.length ≤ n ∧ (∀ b ∈ l, b ∈ S ∨ -b ∈ S) ∧ l.sum = a}
def subringMonomial (h : T → ℝ) (a : T) : ℝ := limUnder atTop fun n : ℕ => h (n • a) / n ^ 2
def TendstoAtTopCondition_4 (q : T → ℝ) : Prop := (∀ a, 0 ≤ q a) ∧ ∀ a b, q (a + b) + q (a - b) = 2 * q a + 2 * q b
def arithmeticAbelianHeights_3 (h : T → ℝ) : Prop := (∀ a, Tendsto (fun n : ℕ => h (n • a) / n ^ 2) atTop (nhds (subringMonomial h a))) ∧ TendstoAtTopCondition_4 (subringMonomial h)
omit [AddCommGroup D] in
def mvPolynomialWittVector_2 (ξ : D → ι → Q) (H : ℝ) : Prop := ∀ n (a : Fin n → D), ht (fun p : Fin n × ι => ξ (a p.1) p.2) ≤ H
omit [AddCommGroup T] [Fintype ι] in
def AevalNormCondition (x : T → ι → Q) (P : MvPolynomial ι Q) : Prop := ∀ a (c : Q), P.eval (c • x a) = 0
omit [AddCommGroup T] [Fintype ι] in
structure addSubmonoidInProof (x : T → ι → Q) : Prop where
  vanishingIdealEqIdeal : ∀ P P', AevalNormCondition x (P * P') → AevalNormCondition x P ∨ AevalNormCondition x P'
  lin : ∀ P, AevalNormCondition x P → P.IsHomogeneous 1 → P = 0
  inlEqMvPolynomial : ∀ P P' n (c : Fin n → MvPolynomial ι Q), ¬ AevalNormCondition x P' → (∀ i, (c i).IsHomogeneous (n - i)) →
    AevalNormCondition x (P ^ n + ∑ i, c i * P ^ i.1 * P' ^ (n - i)) → ∃ L, L.IsHomogeneous 1 ∧ AevalNormCondition x (P - L * P')
omit [AddCommGroup T] in
def CutOutInWeightImpl (β : ℕ) (x : T → ι → Q) : Prop :=
  ∀ y ≠ 0, (∀ p : subringInProof_4 β ι, (∀ a, p ⬝ᵥ optionEquivLeftEqZero β (x a) = 0) → p ⬝ᵥ optionEquivLeftEqZero β y = 0) → ∃ a, IdealIndRenameBindData y (x a)
structure DimFinrankCondition (k : intermediateFieldAlgebraicNumbers_2) (R : ℕ) (ξ : D → ι → Q) : Prop where
  exact : ∃ L, ValuationSubringMvPolynomial ξ L
  fin : ∀ a, (Set.range fun n : ℕ => ξ (n • a)).Finite
  overSpec : ∀ (s : Q ≃ₐ[k] Q) (a b : D), ∃ U : D →+ D, ∀ m n : ℤ, s ∘ ξ (m • a + n • b) = ξ (U (m • a + n • b))
  heiImpl : ∃ (o : ι) (n : ℕ) (t : Fin n → D), 0 < n ∧ n ≤ R ∧ (∀ a i, ∃ a' ζ, IsOfFinOrder ζ ∧ ξ a i = ζ * ξ a' o) ∧
    ∀ a, ∃ ζ : Fin n → Q, (∀ j, IsOfFinOrder (ζ j)) ∧ ∑ j, ζ j * ξ (a + t j) o = n * ξ a o ∧
      ∀ i ≠ o, ∑ j, ζ j * ξ (a + t j) i = 0
structure FiniteDimensionalCardInjAckData (k : intermediateFieldAlgebraicNumbers_2) (R β : ℕ) (x : T → ι → Q) (ξ : D → ι → Q) (τ : D →+ T) : Prop where
  fd : FiniteDimensional ℚ k
  le : card ι + β + 5 ≤ R ∧ 0 < β ∧ 2 ≤ card ι
  inj : ∀ a b, IdealIndRenameBindData (x a) (x b) → a = b
  par : ∀ a, IdealIndRenameBindData (ξ a) (x (τ a))
  dense : ∀ b, b ∈ isAlgClosedIsLocalRing x (Set.range τ)
  ext : ∀ L, ValuationSubringMvPolynomial ξ L → MatrixAckData x L
  cut : CutOutInWeightImpl β x
  mNePolynomial : addSubmonoidInProof x
  tor : DimFinrankCondition k R ξ
structure MvPolynomialTotalDegreeCondition_2 (k : intermediateFieldAlgebraicNumbers_2) {β : ℕ} (x : T → ι → Q) (ξ : D → ι → Q) (L : matrixInProof_18 ι) (G : Matrix (Fin β → ι) (Fin β → ι) Q) : Prop where
  subalgebraInProof_26 : ∀ i, subalgebraInProof k (L i)
  subalgebraInProof_106 : ∀ i, subalgebraInProof k (G i)
  exact : ∃ c ∈ k, ValuationSubringMvPolynomial ξ (c • L)
  expIdentity : MatrixAckData x L
  cut : ∀ y ≠ 0, G *ᵥ optionEquivLeftEqZero β y = 0 ↔ ∃ a, IdealIndRenameBindData y (x a)
omit [Fintype ι] [Fintype κ] in
def co {α α' : Type} (F : Matrix ι α Q) (G : Matrix κ α' Q) : Option ((ι × α) ⊕ (κ × α')) → Q :=
  ackMembership (Sum.elim (fun p => F p.1 p.2) fun p => G p.1 p.2)
def numberFieldHeight (β : ℕ) (ξ : D → ι → Q) (H : ℝ) : Prop := ∃ (u : (ι → Q) ≃ₗ[Q] ι → Q) (r : ℕ) (F : Matrix ι (Fin 4 → ι) Q)
  (G : Matrix (Fin r) (Fin β → ι) Q), ht (co F G) ≤ H ∧ (∀ y, G *ᵥ optionEquivLeftEqZero β y = 0 → F *ᵥ optionEquivLeftEqZero 4 y = 0 → y = 0) ∧
    ∀ a, G *ᵥ optionEquivLeftEqZero β (u (ξ a)) = 0 ∧ F *ᵥ optionEquivLeftEqZero 4 (u (ξ a)) = u (ξ (2 • a))
omit [AddCommGroup T] in
def ValuationCondition (v : AlgebraicNumbersAddMonoidEndData) (x : T → ι → Q) (L : matrixInProof_18 ι) : Prop :=
  (∀ i j, v (L i j) ≤ 1) ∧ ∀ a, dNotMemAdjoin v (x a) ^ 4 ≤ dNotMemAdjoin v (castGtNeSec L (x a) (x a))
omit [Fintype ι] in
def CoreCondition (v : AlgebraicNumbersAddMonoidEndData) (x y : ι → Q) : Prop := ∀ i j, v (x i * y j - x j * y i) < dNotMemAdjoin v x * dNotMemAdjoin v y
def subalgebraMvPolynomial (H : ℝ) (P : AlgebraicNumbersAddMonoidEndData → Prop) : Prop := ∃ N : ℕ, 0 < N ∧ Real.log N ≤ H ∧ ∀ v : AlgebraicNumbersAddMonoidEndData, IsNonarchimedean v → v N = 1 → P v
def cardEqT {r : ℕ} (q : T → ℝ) (P : Fin r → T) : ℝ := (of fun i j => (q (P i + P j) - q (P i) - q (P j)) / 2).det
end uniformMordellCountSharpEqRoot
def IsTranscendenceBasisSubringCondition (P : ∀ {ι T D : Type} [Fintype ι] [AddCommGroup T] [AddCommGroup D], intermediateFieldAlgebraicNumbers_2 → ℕ → ℕ → (T → ι → Q) → (D → ι → Q) → Prop) :
    Prop := ∀ (ι T D : Type) [Fintype ι] [AddCommGroup T] [AddCommGroup D] k R β (x : T → ι → Q) (ξ : D → ι → Q) τ,
  FiniteDimensionalCardInjAckData k R β x ξ τ → P k R β x ξ

def FactorialAckCondition : Prop := (∀ k k' R R', k ≤ k' → R ≤ R' → mapDomainEqDegree k R ≤ mapDomainEqDegree k' R') ∧ (∀ k R, R + 65536 ≤ mapDomainEqDegree k R) ∧
  (∀ k R x, x ≤ mapDomainEqDegree k R → (x ^ x ^ x ^ x ^ x).factorial ≤ mapDomainEqDegree (k + 1) R) ∧ (∀ k k' R, mapDomainEqDegree k (mapDomainEqDegree k' R) ≤ mapDomainEqDegree (k + k' + 1) R) ∧
  (∀ k ≤ 99, ∀ R, 0 < R → mapDomainEqDegree k R ≤ ack 5 R) ∧ ∀ j R, 5 ≤ j → 2 ≤ R → ack j (ack j (ack j R)) ≤ ack (j + 1) (R + 3) ∧
    mapDomainEqDegree 9 (ack j (mapDomainEqDegree 9 R)) ≤ ack (j + 1) R
def supportMonomial_2 : Prop := ∀ (ι F : Type) [Finite ι] [Field F] [NumberField F] (i : F →+* Q) (y : ι → F),
  ht (i ∘ y) = Height.logHeight y / finrank ℚ F
def YPairCondition : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (x : ι → Q) (y : κ → Q), 0 ≤ ht x ∧ (∀ x', IdealIndRenameBindData x x' → ht x = ht x') ∧
  (∀ s : Q →+* Q, ht (s ∘ x) = ht x) ∧ (x ≠ 0 → y ≠ 0 → ht (evalEqSum x y) = ht x + ht y) ∧ (∀ e, ht (optionEquivLeftEqZero e x) = e * ht x) ∧
  ((∀ j, y j = 0 ∨ ∃ i ζ, IsOfFinOrder ζ ∧ y j = ζ * x i) → ht y ≤ ht x) ∧ ht (ackMembership (Sum.elim x y)) ≤ ht (ackMembership x) + ht (ackMembership y) ∧
  ∀ a : Matrix κ ι Q, ht (a *ᵥ x) ≤ ht (fun p : κ × ι => a p.1 p.2) + ht x + Real.log (card ι)
def LogCondition_5 : Prop := ∀ (ι κ μ : Type) [Fintype ι] [Fintype κ] [Fintype μ] (x : ι → Q) (y : κ → Q) (z : μ → Q) (Δ : Q) (a b C : ℕ),
  Δ ≠ 0 → y ≠ 0 → z ≠ 0 → 0 < C → (∀ v : AlgebraicNumbersAddMonoidEndData, v Δ * dNotMemAdjoin v x ^ a ≤ wt v C * dNotMemAdjoin v y ^ b * dNotMemAdjoin v z) → a * ht x ≤ Real.log C + b * ht y + ht z
def ValuationSubringComapCondition : Prop := ∀ (ι : Type) [Fintype ι] (k : intermediateFieldAlgebraicNumbers_2) (x : ι → Q), FiniteDimensional ℚ k → subalgebraInProof k x →
  subalgebraMvPolynomial (finrank ℚ k * ht (ackMembership x)) fun v => ∀ i, v (x i) ≤ 1
def MvPolynomialCardCondition_18 : Prop := ∀ (ι : Type) [Fintype ι] (R : ℕ) (S : Set (MvPolynomial ι Q)), card ι ≤ R →
  (∀ P ∈ S, ∃ e ≤ R, P.IsHomogeneous e) → (∀ y, (∀ P ∈ S, P.eval y = 0) → y = 0) →
    ∃ t ≤ mapDomainEqDegree 1 R, ∀ P : MvPolynomial ι Q, P.IsHomogeneous t → P ∈ Ideal.span S
def ValuationSubringVolumeCondition : Prop := ∀ (ι κ μ : Type) [Fintype ι] [Fintype κ] [Fintype μ] (R δ β : ℕ) (F : Matrix κ (Fin δ → ι) Q)
  (G : Matrix μ (Fin β → ι) Q), card ι + δ + β ≤ R → (∀ y, G *ᵥ optionEquivLeftEqZero β y = 0 → F *ᵥ optionEquivLeftEqZero δ y = 0 → y = 0) → ∃ Δ ≠ 0,
    (∀ k, subalgebraInProof k (co F G) → Δ ∈ k) ∧ ∀ v : AlgebraicNumbersAddMonoidEndData, v Δ ≤ wt v (mapDomainEqDegree 2 R) * dNotMemAdjoin v (co F G) ^ mapDomainEqDegree 2 R ∧ ∀ y ≠ 0, G *ᵥ optionEquivLeftEqZero β y = 0 →
      v Δ * dNotMemAdjoin v y ^ δ ≤ wt v (mapDomainEqDegree 2 R) * dNotMemAdjoin v (co F G) ^ mapDomainEqDegree 2 R * dNotMemAdjoin v (F *ᵥ optionEquivLeftEqZero δ y)
def CardCondition_2 : Prop := ∀ (α ι : Type) [Fintype ι] (k : intermediateFieldAlgebraicNumbers_2) (r : α → ι → Q), (∀ (s : Q ≃ₐ[k] Q) a, ∃ a', IdealIndRenameBindData (s ∘ r a) (r a')) →
  ∃ G : Matrix ι ι Q, (∀ i, subalgebraInProof k (G i)) ∧ (∀ p, (∀ a, p ⬝ᵥ r a = 0) ↔ p ∈ Submodule.span Q (Set.range G)) ∧
    ∀ H : ℝ, 0 ≤ H → (∀ a, ht (r a) ≤ H) → ∀ i, ht (ackMembership (G i)) ≤ card ι * (H + card ι)
def SubmonoidCondition : Prop := ∀ (α ι : Type) [Fintype ι] (k : intermediateFieldAlgebraicNumbers_2) (R : ℕ) (H : ℝ) (Y : α → ι → Q), FiniteDimensional ℚ k →
  card ι ≤ R → 0 ≤ H → (∀ a, subalgebraInProof k (Y a) ∧ ht (ackMembership (Y a)) ≤ H) → subalgebraMvPolynomial (finrank ℚ k * mapDomainEqDegree 1 R * (H + 1)) fun v => ∀ i j,
    (∀ a, (∀ l, v (Y a l) ≤ 1) → v (Y a i - Y a j) < 1) → ∀ y ∈ Submodule.span Q (Set.range Y), y ≠ 0 → v (y i - y j) < dNotMemAdjoin v y
def SubringCharZeroCondition_3 : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (e : Q →+* ℂ) (S : Set (MvPolynomial (ι ⊕ κ) ℂ)),
  (∀ P ∈ S, ∃ n, P.IsHomogeneous n) → (∀ y, (∀ P ∈ S, P.eval y = 0) → y ∘ Sum.inl = 0 ∨ y ∘ Sum.inr = 0 → y = 0) →
    ∃ C : ℝ, ∀ (a : ι → Q) (b : κ → Q) (s t : ℂ), s • (e ∘ a) ≠ 0 →
      (∀ P ∈ S, P.eval (Sum.elim (s • (e ∘ a)) (t • (e ∘ b))) = 0) → |ht a - ht b| ≤ C

def SubringMonomialIsOfFinAdCondition : Prop := ∀ (T : Type) [AddCommGroup T] (h : T → ℝ) (C : ℝ), (∀ a, 0 ≤ h a) →
  (∀ a b, |h (a + b) + h (a - b) - 2 * h a - h b - h (-b)| ≤ C) → arithmeticAbelianHeights_3 h ∧ ∀ a, |h a + h (-a) - 2 * subringMonomial h a| ≤ 4 * C
def IsOfFinAddOrderSubmoduleCondition : Prop := ∀ (T : Type) [AddCommGroup T] (q : T → ℝ), TendstoAtTopCondition_4 q → (∀ (n : ℤ) a, q (n • a) = n ^ 2 * q a) ∧
  (∀ a b, IsOfFinAddOrder b → q (a + b) = q a) ∧ ∀ S n (t : ℝ), 0 ≤ t → (∀ a ∈ S, q a ≤ t) → ∀ a ∈ submoduleInProof_6 S n, q a ≤ n ^ 2 * t
def SubmoduleFiniteDimensionalCondition : Prop := ∀ (T : Type) [AddCommGroup T] (U : Submodule Q (T → Q)) (Z S : Set T) (n : ℕ), FiniteDimensional Q U →
  finrank Q U ≤ n → (∀ b, ∃ E ⊆ (U : Set (T → Q)), ∀ a, a + b ∈ Z ↔ ∀ f ∈ E, f a = 0) → submoduleInProof_6 S n ⊆ Z →
    (AddSubgroup.closure S : Set T) ⊆ Z
def SubmoduleCardCondition_9 : Prop := ∀ (ι κ T : Type) [Fintype ι] [Fintype κ] [AddCommGroup T] (x : T → ι → Q) (y : T → κ → Q) L L' e e' p S,
  MatrixAckData x L → MatrixAckData y L' → (∀ a ∈ submoduleInProof_6 S ((2 * e + 1) ^ card ι * (2 * e' + 1) ^ card κ), p ⬝ᵥ evalEqSum (optionEquivLeftEqZero e (x a)) (optionEquivLeftEqZero e' (y a)) = 0) →
    ∀ a ∈ AddSubgroup.closure S, p ⬝ᵥ evalEqSum (optionEquivLeftEqZero e (x a)) (optionEquivLeftEqZero e' (y a)) = 0
def ValuationSubringCondition_2 : Prop := ∀ (ι T : Type) [Fintype ι] [AddCommGroup T] (x : T → ι → Q) L, MatrixAckData x L →
  (∀ Γ : AddSubgroup T, ∃ Γ' : AddSubgroup T, (Γ' : Set T) = isAlgClosedIsLocalRing x Γ) ∧
    ∀ k, (∀ i, subalgebraInProof k (L i)) → ∀ a b, subringMvPolynomial_3 k (x a) → subringMvPolynomial_3 k (x b) → subringMvPolynomial_3 k (x (a + b)) ∧ subringMvPolynomial_3 k (x (a - b))
def PolynomialNatDegreeCondition : Prop := ∀ (ι T : Type) [Fintype ι] [AddCommGroup T] (x : T → ι → Q) L (v : AlgebraicNumbersAddMonoidEndData) (n : ℕ) a b, MatrixAckData x L →
  IsNonarchimedean v → ValuationCondition v x L → v n = 1 → n • (a - b) = 0 → CoreCondition v (x a) (x b) → IdealIndRenameBindData (x (a - b)) (x 0)
def BinaryPolynomialTopCondition : Prop := ∀ (T : Type) [AddCommGroup T] (q : T → ℝ) (B : ℕ), TendstoAtTopCondition_4 q → {a | B * q a ≤ 1}.encard ≤ B →
  (∀ a, ¬ IsOfFinAddOrder a → 1 ≤ B ^ 3 * q a) ∧ ∀ (r t : ℕ) (Γ : AddSubgroup T), Module.rank ℤ Γ ≤ r →
    {a ∈ Γ | q a ≤ t}.encard ≤ (B * ((4 * B ^ 3 * t).sqrt + 1) ^ r : ℕ)
def LieSubCondition : Prop := ∀ (r : ℕ) (M : Matrix (Fin r) (Fin r) ℝ) (ε : ℝ), 0 < ε → M.IsSymm →
  (∀ n : Fin r → ℤ, n ≠ 0 → ε ≤ (fun i => (n i : ℝ)) ⬝ᵥ M *ᵥ fun i => (n i : ℝ)) → ∃ n : Matrix (Fin r) (Fin r) ℤ, n.det ≠ 0 ∧
    ∏ j, ((fun i => (n j i : ℝ)) ⬝ᵥ M *ᵥ fun i => (n j i : ℝ)) ≤ r ^ r * M.det
def IsOfFinAddOrderLinearIndependent : Prop := ∀ (T : Type) [AddCommGroup T] (q : T → ℝ) (B r : ℕ) (P : Fin r → T), TendstoAtTopCondition_4 q → 0 < B →
  (∀ a, ¬ IsOfFinAddOrder a → 1 ≤ B * q a) → LinearIndependent ℤ P → 1 ≤ (B * r) ^ r * cardEqT q P ∧
    ∃ (t : ℝ) (N : ℕ), N ≠ 0 ∧ B * t ≤ (B * r) ^ r * cardEqT q P ∧ ∀ i, N • P i ∈ AddSubgroup.closure {a | q a ≤ t}
def NormedAddCommGroupNormedSpace_12 : Prop := ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (Λ S : AddSubgroup E),
  DiscreteTopology Λ → Submodule.span ℝ (Λ : Set E) = ⊤ → Λ ≤ S → IsClosed (S : Set E) → ∃ (U : Submodule ℝ E) (N : ℕ), N ≠ 0 ∧
    (∀ z, z ∈ U ↔ ∀ t : ℝ, t • z ∈ S) ∧ U = Submodule.span ℝ (U ∩ Λ : Set E) ∧ ∀ z ∈ S, ∃ l ∈ Λ, N • z - l ∈ U
def DifferentiableContinuousCondition : Prop := ∀ (g : ℕ) (p q b : (Fin g → ℂ) → ℂ), Differentiable ℂ p → Differentiable ℂ q → q ≠ 0 → Continuous b →
  (∀ z, ‖p z‖ ≤ ‖b z‖ * ‖q z‖) → ∃ r, Differentiable ℂ r ∧ p = r * q

def CharZeroCardCondition : Prop := IsTranscendenceBasisSubringCondition fun {ι _ _} _ _ _ k R β x ξ => ∃ (L : matrixInProof_18 ι) (G : Matrix (Fin β → ι) _ Q), MvPolynomialTotalDegreeCondition_2 k x ξ L G ∧ subringMvPolynomial_3 k (x 0) ∧
  ∀ H, mvPolynomialWittVector_2 ξ H → ht (co L G) ≤ mapDomainEqDegree 1 R * (H + 1)
def MvPolynomialSubringCondition_3 (P : ∀ {ι T D : Type} [Fintype ι] [AddCommGroup T] [AddCommGroup D], intermediateFieldAlgebraicNumbers_2 → ℕ → ℕ → (T → ι → Q) → (D → ι → Q) →
    matrixInProof_18 ι → ℝ → Prop) : Prop := IsTranscendenceBasisSubringCondition fun {ι _ _} _ _ _ k R β x ξ =>
  ∀ (L : matrixInProof_18 ι) (G : Matrix (Fin β → ι) _ Q), MvPolynomialTotalDegreeCondition_2 k x ξ L G → P k R β x ξ L (ht (co L G))
def SubringMonomialFinrankCondition : Prop := MvPolynomialSubringCondition_3 fun _ R _ x _ _ H => arithmeticAbelianHeights_3 (ht ∘ x) ∧ ∀ a, ht (x a) ≤ subringMonomial (ht ∘ x) a + mapDomainEqDegree 3 R * (H + 1)
def FinrankValuationConditionCondition : Prop := MvPolynomialSubringCondition_3 fun k R _ x _ L H => subalgebraMvPolynomial (finrank ℚ k * mapDomainEqDegree 3 R * (H + 1)) fun v => ValuationCondition v x L
def Lw (R d B : ℕ) : Prop := ∀ M β r, 1 ≤ M → M + 4 + β ≤ R → ∀ (K : Type) [Field K] [NumberField K] (f : UniformBoundedness.Y.distLeAdd K M 4 β r),
  finrank ℚ K ≤ d → f.addSubmonoidInProof → ∃ (r' : ℕ) (u : GL (Fin (M + 1)) K) (g : UniformBoundedness.Y.distLeAdd K M 4 β r') (H : MvPolynomial (Fin (M + 1)) K),
    f.ClosedConditionDimCondition_2 u g ∧ (∃ e ≤ B, H.IsHomogeneous e) ∧ ¬ f.AevalNormCondition (H.map (algebraMap K _)) ∧
      ∀ x : Fin (M + 1) → K, x ≠ 0 → f.subringInProof_3 x → H.eval x ≠ 0 → ∃ B' ≤ B, 1 + g.size ≤ B' * f.canonInProof x
def SubringSubCondition_3 : Prop := MvPolynomialSubringCondition_3 fun {ι _ _} _ _ _ k R β x ξ _ _ => ∀ d B, finrank ℚ k ≤ d → Lw R d B → ∃ (H : ℝ) (e : ℕ) (p : subringInProof_4 e ι),
  numberFieldHeight β ξ H ∧ e ≤ B ∧ (∃ a, p ⬝ᵥ optionEquivLeftEqZero e (x a) ≠ 0) ∧ ∀ a, subringMvPolynomial_3 k (x a) → p ⬝ᵥ optionEquivLeftEqZero e (x a) ≠ 0 → 1 + H ≤ d * B * subringMonomial (ht ∘ x) a
def AckFinrankCondition : Prop := SmallPointsDescent.Small → IsTranscendenceBasisSubringCondition fun k R _ x _ =>
  {a | subringMvPolynomial_3 k (x a) ∧ (ack 8 (R + finrank ℚ k) : ℕ) * subringMonomial (ht ∘ x) a ≤ 1}.encard ≤ (ack 8 (R + finrank ℚ k) : ℕ)
def ValuationSubringIsHomogeneous_3 : Prop := IsTranscendenceBasisSubringCondition fun _ R β _ ξ => ∀ H, numberFieldHeight β ξ H → 0 ≤ H ∧ mvPolynomialWittVector_2 ξ (mapDomainEqDegree 3 R * (H + 1))
def LieFinrankCondition : Prop := IsTranscendenceBasisSubringCondition fun {_ T _} _ _ _ k R _ x ξ => (∀ Γ : AddSubgroup T, ∃ Γ' : AddSubgroup T, (Γ' : Set T) = isAlgClosedIsLocalRing x Γ) ∧
  ∀ d B S (t : ℝ), finrank ℚ k ≤ d → Lw R d B → 0 ≤ t → (∀ a ∈ S, subringMvPolynomial_3 k (x a) ∧ subringMonomial (ht ∘ x) a ≤ t) →
    (∀ b, b ∈ isAlgClosedIsLocalRing x (AddSubgroup.closure S)) → 1 ≤ (B + 2 * d) ^ mapDomainEqDegree 4 R * t ∧ mvPolynomialWittVector_2 ξ ((B + 2 * d) ^ mapDomainEqDegree 4 R * t)
def InjectiveSubringMonomialCondition : Prop := IsTranscendenceBasisSubringCondition fun {ι T _} _ _ _ k R _ x ξ => ∀ (K : intermediateFieldAlgebraicNumbers_2) (G : Type) [AddCommGroup G] (ρ : (Q ≃ₐ[K] Q) → G ≃+ G) (ψ : G →+ T)
  (S : Set G) (t H : ℝ), Function.Injective ψ → 0 ≤ t → mvPolynomialWittVector_2 ξ H → (∀ a ∈ S, (∀ s, ρ s a = a) ∧ subringMvPolynomial_3 k (x (ψ a)) ∧ subringMonomial (ht ∘ x) (ψ a) ≤ t) →
    subalgebraMvPolynomial (finrank ℚ k ^ 3 * mapDomainEqDegree 5 R * (H + t + 1)) fun v => ∀ (s : Q ≃ₐ[K] Q) (n : ℕ) b, (∀ z, v z ≤ 1 → v (s z - z) < 1) → v n = 1 → n • b = 0 →
      b ∈ isAlgClosedIsLocalRing (fun a => evalEqSum (x (ψ (ρ s a))) (s ∘ x (ψ a))) (AddSubgroup.closure S) → ρ s b = b
theorem ackInProof_19 (h : AckAddDivTheory.NumberFieldAddSubmonoidCondition) (R d : ℕ) : Lw R d (ack 7 (R + d)) := fun M β r m l K _ _ f k p =>
  have n := ack_mono_right 7 (Nat.add_le_add l k)
  let ⟨r', u, g, H, a, ⟨e, b, b'⟩, c, c'⟩ := h M 4 β r m (by norm_num) K f p
  ⟨r', u, g, H, a, ⟨e, b.trans n, b'⟩, c, fun x x0 x1 x2Impl => ⟨_, n, c' x x0 x1 x2Impl⟩⟩

end CanonicalHeights
