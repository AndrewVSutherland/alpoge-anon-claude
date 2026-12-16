import P.PureShimuraVarieties.LieLattices.UY

set_option autoImplicit false
noncomputable section
namespace PureShimura.W
open Matrix Complex
open SiegelModularVarieties (IdealIndRenameBindData)

def PowLePowRightOneLeTwoCondition (B : ℝ) (d : ℂ) : Prop := IsIntegral ℤ d ∧ ∀ σ : ℂ ≃+* ℂ, ‖σ d‖ ≤ Real.exp B
def SubmoduleMvPolynomialCondition {A κ : Type} [Fintype κ] (X : Set A) (B : ℝ) (k : ℕ) (a : A → ℂ) (b : A → κ → ℂ) : Prop :=
  ∃ P : Polynomial (MvPolynomial κ ℂ), P.Monic ∧
    (∀ m, (P.coeff m).IsHomogeneous ((P.natDegree - m) * k) ∧ ∀ μ, IsIntegral ℤ ((P.coeff m).coeff μ)) ∧
    (∀ y ∈ X, P.eval₂ (MvPolynomial.eval (b y)) (a y) = 0) ∧ ∀ (σ : ℂ ≃+* ℂ) x t,
      P.eval₂ (MvPolynomial.eval₂Hom σ.toRingHom x) t = 0 → ‖t‖ ≤ Real.exp B * ‖x‖ ^ k
def aevalIff_2 {m n : ℕ} (α : Matrix (Fin m) (Fin n) ℚ) (y : MatrixMvPolynomialCondition n ℝ) : MatrixMvPolynomialCondition m ℝ := α.map (Rat.cast : ℚ → ℝ) *ᵥ y
def DenMatrixCondition {m n : ℕ} (N : ℕ) (α : Matrix (Fin m) (Fin n) ℚ) : Prop := ∃ q, 0 < q ∧ q ≤ N ∧ ∀ i j, (α i j).den ∣ q
def PrimeMatrixCondition (D₀ D : Dt) (ι : Matrix (Fin D.n) (Fin D₀.n) ℚ) (N X : ℕ) : Prop := DenMatrixCondition N ι ∧ ι.rank = D₀.n ∧
  (∀ x, ι * ad D₀.L ℚ x = ad D.L ℚ (ι *ᵥ x) * ι) ∧ (∀ y ∈ D₀.X, aevalIff_2 ι y ∈ D.X) ∧ |(isKillingDistinct D.L ℤ).det| ≤ X ∧
  ⊤ ≤ Submodule.span ℚ {v | ∃ (ω : FlipCondition D.n ℚ) (x : MatrixMvPolynomialCondition D₀.n ℚ), (∀ z, ω * ad D.L ℚ z = ad D.L ℚ z * ω) ∧ v = ω *ᵥ ι *ᵥ x}
def matrixInProof_6 {m : ℕ} (A : FlipCondition m ℚ) : FlipCondition m ℝ := A.map (Rat.cast : ℚ → ℝ)
def TrdegOverCondition_2 (D : Dt) : Set (FlipCondition D.n ℚ) := {ω | ∀ z, ω * ad D.L ℚ z = ad D.L ℚ z * ω}
structure Pair (D : Dt) (m : ℕ) (ρ : Fin D.n → FlipCondition m ℚ) (ψ a : FlipCondition m ℚ) (z : FlipCondition m ℝ) (t : Fin 2 → FlipCondition D.n ℚ)
    (e : Fin 2 → FlipCondition m ℚ) : Prop where
  lie : ∀ i j, ρ i * ρ j - ρ j * ρ i = ∑ k, (D.L.c i k j : ℚ) • ρ k ∧ (ρ i)ᵀ * ψ + ψ * ρ i = 0 ∧ a * ρ i = ρ i * a
  cm : ψᵀ = -ψ ∧ ψ.det ≠ 0 ∧ aᵀ * ψ + ψ * a = 0 ∧ Irreducible (minpoly ℚ a) ∧ zᵀ * matrixInProof_6 ψ + matrixInProof_6 ψ * z = 0 ∧
    z ∈ Algebra.adjoin ℝ {matrixInProof_6 a} ∧ ∃ ω ∈ TrdegOverCondition_2 D, (∀ i, ∑ k, ω k i • ρ k = a * a * ρ i) ∧ TrdegOverCondition_2 D ⊆ Algebra.adjoin ℚ {ω}
  inv : ∀ i, D.subsemiringDep D (t i) ∧ t i * t i = 1 ∧ (∀ ω ∈ TrdegOverCondition_2 D, ω * t i = t i * ω) ∧ e i * e i = e i ∧ (e i)ᵀ * ψ = ψ * e i ∧
    a * e i = e i * a ∧ ∀ x, t i *ᵥ x = x ↔ (∑ k, x k • ρ k) * e i = e i * ∑ k, x k • ρ k
  two : ∀ i, ∀ y ∈ D.X, aevalIff_2 (t i) y = y → ((2 : ℝ) • ∑ k, y k • matrixInProof_6 (ρ k) + z) ^ 2 * matrixInProof_6 (e i) = -matrixInProof_6 (e i) ∧
    ∀ v, matrixInProof_6 (e i) *ᵥ v = v → v ≠ 0 → 0 < v ⬝ᵥ (matrixInProof_6 ψ * ((2 : ℝ) • ∑ k, y k • matrixInProof_6 (ρ k) + z)) *ᵥ v
  prop : ∃ q : ℝ, 0 < q ∧ ∀ i, ∀ y ∈ D.X, aevalIff_2 (t i) y = y → ∀ v ∈ D.pp y, aevalIff_2 (t i) v = v →
    ((∑ k, v k • matrixInProof_6 (ρ k)) ^ 2 * matrixInProof_6 (e i)).trace = q * (v ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ v)
  cross : (e 0).rank = (e 1).rank ∧ (e 0).rank ≤ (e 1 * e 0).rank + (minpoly ℚ a).natDegree ∧ ∃ y ∈ D.X,
    (∀ i, aevalIff_2 (t i) y = y) ∧ ∀ v ∈ D.pp y, (∀ i, aevalIff_2 (t i) v = -v) → v = 0
def PlaceValuationIdentityCondition (D : Dt) : Prop := ∃ m ρ ψ a z t e, Pair D m ρ ψ a z t e
def IsStarProjectionCondition (D : Dt) : Prop := D.y₀ ≠ 0 ∧ ∀ U : CoeffConstantZeroCondition D.n, (∀ x, ∀ y ∈ U, ad D.L ℚ x *ᵥ y ∈ U) → U = ⊥ ∨ U = ⊤
def PtsFullCondition : Prop := ∀ D : Dt, IsStarProjectionCondition D → ∃ D₀ ι X, IsStarProjectionCondition D₀ ∧ PrimeMatrixCondition D D₀ ι 1 X ∧ PlaceValuationIdentityCondition D₀
def SecNilIsNilpotentSecData (D : Dt) (Z : ℕ) (y : MatrixMvPolynomialCondition D.n ℝ) : Prop := y ∈ D.X ∧ ∀ a, a ≠ 0 → 1 ≤ Z * (isAdicCompleteIdeal (zeroLocusGt a) ⬝ᵥ D.summableGtExp y *ᵥ isAdicCompleteIdeal (zeroLocusGt a))
def ForAllDataMatrixCondition (D₀ : Dt) : Prop := ∀ n, ∃ c : ℕ, ∀ D ι X, IsStarProjectionCondition D → D.n ≤ n → PrimeMatrixCondition D₀ D ι X X → ∀ Z y, SecNilIsNilpotentSecData D Z y →
  ∃ α N, D.subsemiringDep D α ∧ DenMatrixCondition N α ∧ N ≤ (X + Z + 2) ^ c ∧
    Z * ((aevalIff_2 α (aevalIff_2 ι D₀.y₀) - y) ⬝ᵥ D.summableGtExp y *ᵥ (aevalIff_2 α (aevalIff_2 ι D₀.y₀) - y)) ≤ 1
def EtaleCoordinates (D : Dt) {κ : Type} [Fintype κ] (θ : MatrixMvPolynomialCondition D.n ℝ → κ → ℂ) (Ξ : Finset (MatrixMvPolynomialCondition D.n ℝ)) (B : ℝ)
    (s : MatrixMvPolynomialCondition D.n ℝ → Fin (complexDimension D.L D.y₀ + 1) → ℂ) (𝔇 : MvPolynomial (Fin (complexDimension D.L D.y₀ + 1)) ℂ) : Prop :=
  (∃ A : Matrix _ κ ℤ, (∀ i j, |(A i j : ℝ)| ≤ Real.exp B) ∧ ∀ y, s y = A.map (Int.cast : ℤ → ℂ) *ᵥ θ y) ∧
  (∃ d, d ≠ 0 ∧ PowLePowRightOneLeTwoCondition B d ∧ ∀ i, SubmoduleMvPolynomialCondition D.X B 1 (fun y => d * θ y i) s) ∧ (𝔇.totalDegree : ℝ) ≤ B ∧
  𝔇.IsHomogeneous 𝔇.totalDegree ∧ (∀ μ, PowLePowRightOneLeTwoCondition B (𝔇.coeff μ)) ∧ (∀ y ∈ Ξ, MvPolynomial.eval (s y) 𝔇 ≠ 0) ∧
  IsCoveringMapOn (fun p : D.X × ℂˣ => (p.2 : ℂ) • s p.1) {x | MvPolynomial.eval x 𝔇 ≠ 0}
def KeepKeepData {A κ κ' : Type} [Fintype κ] [Fintype κ'] (X : Set A) (B : ℝ) (d : ℂ) (w w' : ℕ) (a : A → κ → ℂ) (b : A → κ' → ℂ) :
    Prop := (∀ i, SubmoduleMvPolynomialCondition X B w' (fun y => d * a y i ^ w) b) ∧ ∀ i, SubmoduleMvPolynomialCondition X B w (fun y => d * b y i ^ w') a
def ZsImpl (D : Dt) (M w : ℕ) {κ κ' : Type} (θ : MatrixMvPolynomialCondition D.n ℝ → κ → ℂ) (z : MatrixMvPolynomialCondition D.n ℝ → κ' → ℂ) : Prop := 0 < w ∧
  (∀ f, D.subringInProof_4 M w f ↔ ∃ f' ∈ Submodule.span ℂ (Set.range fun i y => z y i), Set.EqOn f f' D.X) ∧
  ∃ (e : ℕ) (P : κ' → MvPolynomial κ ℂ), (∀ i, (P i).IsHomogeneous e ∧ ∀ μ, IsAlgebraic ℚ ((P i).coeff μ)) ∧
    (∃ y ∈ D.X, ∃ i, MvPolynomial.eval (θ y) (P i) ≠ 0) ∧
    ∀ y ∈ D.X, ∃ s : ℂ, (fun i => MvPolynomial.eval (θ y) (P i)) = s • z y
def EtaleCoordinatesCondition (S : EvenAevalIdentityValuationData) : Prop := ∀ D₀, IsStarProjectionCondition D₀ → PlaceValuationIdentityCondition D₀ → ForAllDataMatrixCondition D₀ → ∀ n, ∃ (c : ℕ) (r : Dt → ℕ → ℕ)
  (z : ∀ D M, MatrixMvPolynomialCondition D.n ℝ → Fin (r D M) → ℂ), ∀ D ι X M, IsStarProjectionCondition D → D.n ≤ n → PrimeMatrixCondition D₀ D ι X X → 0 < M → 3 ∣ M → M ≤ X →
  (∃ w, w + r D M ≤ (X + 2) ^ c ∧ ZsImpl D M w ((S.C D).θ M) (z D M)) ∧
  (∀ Ξ : Finset _, ↑Ξ ⊆ D.X → ∃ s 𝔇, EtaleCoordinates D (z D M) Ξ ((X + Real.log (1 + Ξ.card) + 2) ^ c) s 𝔇) ∧
  ∀ D' ι' M', IsStarProjectionCondition D' → PrimeMatrixCondition D₀ D' ι' X X → 0 < M' → 3 ∣ M' → M' ≤ X → ∃ w w' : ℕ, 0 < w ∧ 0 < w' ∧ w + w' ≤ (X + 2) ^ c ∧
    ∀ N : ℕ, 0 < N → ∃ d, d ≠ 0 ∧ PowLePowRightOneLeTwoCondition ((X + Real.log N + 2) ^ c) d ∧ ∀ α, PrimeMatrixCondition D' D α N X → (∀ i k, (α i k).den ∣ N) →
      ∃ j, D'.OpensDifferentiableAtToMulData j ∧ KeepKeepData D'.X ((X + Real.log N + 2) ^ c) d w w' (fun y => j y • z D M (aevalIff_2 α y)) (z D' M')
abbrev ColDetAbsoluteValueColData (e κ : ℕ) := {ν : Fin e → Fin κ // ∑ i, (ν i : ℕ) < κ}
def IsStarProjectionCondition_2 : Prop := ∀ e, ∃ c : ℕ, ∀ κ, 2 ≤ κ → ∃ a : ColDetAbsoluteValueColData e κ → Fin e → ℂ, (∀ j i, ‖a j i‖ = 1) ∧ ∀ a' : ColDetAbsoluteValueColData e κ → Fin e → ℂ,
  (κ : ℝ) ^ c * ‖a' - a‖ ≤ 1 → ∀ p : ColDetAbsoluteValueColData e κ → ℂ, ‖p‖ ≤ κ ^ c * ‖fun j => ∑ ν, p ν * ∏ i, a' j i ^ (ν.1 i : ℕ)‖
def PolynomialMvPolynomialCondition {A B ι : Type} [Fintype A] [Fintype B] (ρ : ℝ) (α : ι → (B → ℂ) → A → ℂ) (f : ι → (B → ℂ) → ℂ) : Prop :=
  (∀ i, DifferentiableOn ℂ (α i) (Metric.ball 0 100) ∧ DifferentiableOn ℂ (f i) (Metric.ball 0 100) ∧
    ∀ x ∈ Metric.ball 0 100, ‖α i x - α i 0‖ ≤ ρ ∧ ‖f i x‖ ≤ 1) ∧ ∀ a : A → ℂ, ‖a‖ ≤ 10 → ∃ i, ‖α i 0 - a‖ ≤ ρ
def IsCompactSpanBoundCondition : Prop := ∀ (A B C : Type) [Fintype A] [Fintype B] [Fintype C], ∃ c : ℕ, ∀ (κ : ℕ) (ρ : ℝ) (ι ι' : Type)
  (α : ι → (B ⊕ C → ℂ) → A → ℂ) f (β : ι' → (A ⊕ C → ℂ) → B → ℂ) f', c ≤ κ → 0 < ρ → (κ : ℝ) ^ c * ρ ≤ 1 →
  PolynomialMvPolynomialCondition ρ α f → PolynomialMvPolynomialCondition ρ β f' → (∀ i j, ‖α i 0‖ ≤ 11 → ‖β j 0‖ ≤ 11 → ∀ z : C → ℂ, ‖z‖ ≤ 1 → ∃ a b z', ‖z' - z‖ ≤ ρ ∧
    ‖a‖ ≤ 12 ∧ ‖b‖ ≤ 12 ∧ α i (Sum.elim b z') = a ∧ β j (Sum.elim a z') = b ∧ f i (Sum.elim b z') = f' j (Sum.elim a z')) →
  ∃ Φ : (A → ℂ) × (B → ℂ) × (C → ℂ) → ℂ, DifferentiableOn ℂ Φ (Metric.ball 0 1) ∧ (∀ p ∈ Metric.ball 0 1, ‖Φ p‖ ≤ κ ^ c) ∧
    ∀ a b z, ‖(a, b, z)‖ ≤ 1 / 8 → (∀ i, α i (Sum.elim b z) = a → ‖Φ (a, b, z) - f i (Sum.elim b z)‖ ≤ κ ^ c / 8 ^ κ) ∧
      ∀ j, β j (Sum.elim a z) = b → ‖Φ (a, b, z) - f' j (Sum.elim a z)‖ ≤ κ ^ c / 8 ^ κ
def CharZeroFiniteDimensionalCondition : Prop := ∀ (K L : Type) [Field K] [Field L] [CharZero K] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
  (O : ValuationSubring L) [IsDiscreteValuationRing O] (δ : Derivation ℤ L L),
  (∀ a : K, δ (algebraMap K L a) / algebraMap K L a ∈ O) → ∀ f : L, Module.finrank K L * (δ f / f) ∈ O
def NormedAddCommGroupInnerProduct_2 : Prop := ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (P : Fin 3 → H →L[ℂ] H)
  (Q : Fin 3 → Fin 3 → H →L[ℂ] H), (∀ i, IsStarProjection (P i)) → (∀ i j, i ≠ j → IsStarProjection (Q i j) ∧
    P i * Q i j = Q i j ∧ P j * Q i j = Q i j ∧ ‖P i * P j - Q i j‖ ≤ 1 / 4) → (∀ v, (∀ i, P i v = v) → v = 0) →
      ‖P 0 + P 1 + P 2‖ ≤ 5 / 2

end PureShimura.W
