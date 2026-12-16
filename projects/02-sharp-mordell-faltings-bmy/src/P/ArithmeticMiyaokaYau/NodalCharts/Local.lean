import P.CurvesOverFunctionFields.ChernInequality.MvPolynomialIsHomogeneousCondition

noncomputable section

namespace Arithmetic.Parshin

open Module FunctionFieldCurves IntermediateField Polynomial
open scoped NNReal Classical

variable {k K : Type} [Field k] [Field K] [Algebra k K] (v : k → ℝ) (X : Frame k K) {s r : ℕ} (b : Fin s → k)

def algebraicIndependentEqZero (φ : K) : k[X] := Classical.epsilon fun p => aeval (AdjoinSimple.gen k X.x) p = Algebra.trace k⟮X.x⟯ K φ

def asIdealEqP : ℕ := finrank k⟮X.x⟯ K

def endInProof_2 : K := ∏ i, (X.x - algebraMap k K (b i))

structure AnalyticOnNhdSubfieldCondition : Prop where
  inj : Function.Injective b
  two : 2 ≤ s
  hasDerivAtEqEta : ∀ y : PlaceImpl k K, y.oneLeFinrank 0 X.x → X.K y ≠ 0 → y.val X.x ∈ Set.range b
  inf : ∀ y : PlaceImpl k K, y.oneLeFinrank (-1) X.x

def algebraicIndependentIdentity (p : k[X]) (c : k) (ρ : ℝ) : ℝ := ⨆ j, v ((taylor c p).coeff j) * ρ ^ j

def valuationLtIsAlgebraic (w : ℕ) (φ : K) (c : k) (ρ : ℝ) : ℝ :=
  (⨆ i : Fin (asIdealEqP X), algebraicIndependentIdentity v (algebraicIndependentEqZero X ((φ * endInProof_2 X b ^ w) ^ (i.1 + 1))) c ρ ^ (1 / (i.1 + 1 : ℝ))) *
    (ρ / ∏ j, max ρ (v (c - b j))) ^ w

def matrixInProof_26 (w : ℕ) (φ : K) : ℝ := ⨆ π : Fin s × Fin s, valuationLtIsAlgebraic v X b w φ (b π.1) (v (b π.1 - b π.2))

def evalEqZero (u : Fin s → k) (φ : K) : k :=
  ∑ i, u i * (algebraicIndependentEqZero X (φ * endInProof_2 X b)).eval (b i) / ∏ j ∈ Finset.univ.erase i, (b i - b j)

def mvPolynomialInProof_3 (u : Fin s → k) (π : Fin s × Fin s) : k := (u π.1 - u π.2) / (b π.1 - b π.2)

def valuationEqOne_2 (u : Fin r → Fin s → k) (n : ℕ) : ℝ := Real.log (⨆ (q : Fin (n + 1)) (σ : (Fin q → Fin r) × (Fin q → Fin s × Fin s)),
  v (Matrix.of fun i j => mvPolynomialInProof_3 b (u (σ.1 i)) (σ.2 j)).det)

abbrev dim (g w : ℕ) : ℕ := (2 * w - 1) * (g - 1)

def CondSuccCondition (w : ℕ) {n : ℕ} (e : Fin n → K) (δ : ℝ) : Prop := Submodule.span k (.range e) = X.R w 0 ∧ ∀ a : Fin n → k,
  (⨆ i, v (a i)) ≤ Real.exp δ * matrixInProof_26 v X b w (∑ i, a i • e i) ∧ matrixInProof_26 v X b w (∑ i, a i • e i) ≤ Real.exp δ * ⨆ i, v (a i)

def gramEqDet (A : Set K) : Set K :=
  {φ | ∃ (n : ℕ) (c : Fin n → k) (q : Fin n → K), (∀ i, q i ∈ A ∧ v (c i) ≤ 1) ∧ φ = ∑ i, c i • q i}

def rankLeMinpoly (q : k) : ℝ := max 0 (-Real.log (v q))

section

variable {g : ℕ} (n₀ n₁ : ℕ) (G : ∀ w, Fin (dim g w) → K) (q : k) (ν : ℕ)

def mulEqCol : Set K := {η | η ∈ gramEqDet v (.range (G 2)) ∧ ∀ j, η * G (2 * n₀ + n₁ - 1) j ∈ gramEqDet v
  ({φ | ∃ i i' l, φ = (G n₀ i * X.D (G n₀ i') - G n₀ i' * X.D (G n₀ i)) * G n₁ l} ∪
    {φ | ∃ (i : Fin (dim g 2)) (l : _), ν ≤ i ∧ φ = G 2 i * G (2 * n₀ + n₁ - 1) l} ∪
    .range fun i => q • G (2 * n₀ + n₁ + 1) i)}

structure MonicCondition (u : Fin r → Fin s → k) (δ θ : ℝ) : Prop where
  ne : q ≠ 0
  isOpenMemTarget : ∀ w ∈ ({2, n₀, n₁, 2 * n₀ + n₁ - 1, 2 * n₀ + n₁ + 1} : Finset ℕ), CondSuccCondition v X b w (G w) δ
  op : ∀ η ∈ mulEqCol v X n₀ n₁ G q ν, ∀ a, v (evalEqZero X b (u a) η) ≤ Real.exp θ

end

def GenusCondition_2 (p : ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] (_ : Frame Ω F)
    (_ : Valuation Ω ℝ≥0) (s : ℕ), (Fin s → Ω) → Prop) : Prop :=
  FrameCondition_4 fun L Ω F _ _ _ _ _ _ X β => 2 ≤ genusImpl Ω F → ∀ (s : ℕ) (b : Fin s → Ω), AnalyticOnNhdSubfieldCondition X b → p L Ω F X β s b

def FrameDerivationCondition_3 : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] [IrreducibleSubmoduleCondition k K] (X : Frame k K) (s : ℕ)
  (b : Fin s → k), AnalyticOnNhdSubfieldCondition X b → (∀ u, ∃ ξ : K →ₗ[k] k, ∀ η ∈ X.R 2 0, ξ η = evalEqZero X b u η) ∧
    ∀ (d : Derivation ℤ k k) a, RedAlgebraMapMapAlgebraMapOnFunData d a → ∀ η ∈ X.R 2 0, flipCondition X a η = -evalEqZero X b (fun i => d (b i)) η

def GenusConditionMatrixCondition : Prop := GenusCondition_2 fun _ _ _ _ _ _ _ _ X β _ b => ∀ w : ℕ, 0 < w → ∀ φ ∈ X.R w 0,
  matrixInProof_26 (fun a => β a) X b w φ = sSupInProof X w β φ

def GenusConditionGenusCondition : Prop := GenusCondition_2 fun L Ω F _ _ _ _ _ X β s b => ∀ (r : ℕ) (u : Fin r → Fin s → Ω)
  (ξ : Fin r → F →ₗ[Ω] Ω), (∀ a, ∀ η ∈ X.R 2 0, ξ a η = evalEqZero X b (u a) η) →
    EtaleCoordinatesGenusCondition L X β ξ ((2 * genusImpl Ω F - 2) * valuationEqOne_2 (fun a => β a) b u r)

def OddGenusConditionCondition : Prop := ∀ g : ℕ, ∃ n₀ n₁ : ℕ, 2 ≤ n₀ ∧ 2 ≤ n₁ ∧ Odd n₁ ∧ ∃ A : ℝ,
  GenusCondition_2 fun L Ω F _ _ _ _ _ X β s b => genusImpl Ω F = g → ∀ (r ν : ℕ) (u : Fin r → Fin s → Ω)
    (ξ : Fin r → F →ₗ[Ω] Ω) (G : ∀ w, Fin (dim g w) → F) (q : Ω) (δ θ : ℝ), 0 ≤ δ → 0 ≤ θ →
    (∀ a, ∀ η ∈ X.R 2 0, ξ a η = evalEqZero X b (u a) η) → MonicCondition (fun a => β a) X b n₀ n₁ G q ν u δ θ →
      EtaleCoordinatesGenusCondition L X β ξ ((2 * g - 2) * (θ + valuationEqOne_2 (fun a => β a) b u r - valuationEqOne_2 (fun a => β a) b u 1) +
        3 * ν * rankLeMinpoly (fun a => β a) q + A * δ)

def LocalImpl : Prop := FrameDerivationCondition_3 ∧ GenusConditionMatrixCondition ∧ GenusConditionGenusCondition ∧ OddGenusConditionCondition

end Arithmetic.Parshin
