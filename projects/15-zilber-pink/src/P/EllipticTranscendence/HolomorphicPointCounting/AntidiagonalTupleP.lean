import Mathlib
import P.EllipticTranscendence.UnlikelyIntersections.RingKrullDimRingKrullDimEqOfRingEquiv
import P.EllipticTranscendence.UnlikelyIntersections.ArithmeticAction

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace JInvariantUnlikelyIntersections.H

open Metric Finset

noncomputable section

def mvPowerSeries_8 (x : Fin 8 → ℤ) (β : Fin 8 → ℕ) : ℂ := ∏ j, ((x j : ℂ)) ^ (β j)

def ω (δ : ℕ) (β : Fin 8 → ℕ) : ℕ := ∑ j, β j * (δ + 1) ^ (j : ℕ)

def KillingFormToSubmoduleCondition (y δ D : ℕ) : Finset (Fin 8 → ℕ) :=
  (Finset.Nat.antidiagonalTuple 8 D).filter
    (fun β => (Finset.univ.filter (fun j => δ ≤ β j)).card ≤ y)

def antidiagonalTupleFilter (J : Finset (Fin 8)) (D : ℕ) : Finset (Fin 8 → ℕ) :=
  (Finset.Nat.antidiagonalTuple 8 D).filter (fun β => ∀ j, j ∉ J → β j = 0)

def MvPolynomialSmallAevalIsLeftData (z δ : ℕ) (U : Set ℂ) (x : ℂ → Fin 8 → ℤ) : Prop :=
  ∀ J : Finset (Fin 8), J.card = z + 1 →
    ∃ G : MvPolynomial (Fin 8) ℂ, G ≠ 0 ∧ G.IsHomogeneous δ ∧
      G ∈ MvPolynomial.supported ℂ (J : Set (Fin 8)) ∧
        ∀ u ∈ U, MvPolynomial.eval (fun j => (x u j : ℂ)) G = 0

def mono {n : ℕ} (τ : ℂ → Fin n → ℂ) (x : ℂ → Fin 8 → ℤ) (β : Fin 8 → ℕ) (a : Fin n → ℕ)
    (u : ℂ) : ℂ :=
  mvPowerSeries_8 (x u) β * ∏ k, τ u k ^ a k

def submoduleInProof_238 {n : ℕ} (τ : ℂ → Fin n → ℂ) (subringMvPolynomial : Finset ℂ) (x : ℂ → Fin 8 → ℤ) (D E : ℕ)
    (S' : Finset (Fin n)) : Submodule ℂ (subringMvPolynomial → ℂ) :=
  Submodule.span ℂ {f | ∃ β ∈ Finset.Nat.antidiagonalTuple 8 D, ∃ a : Fin n → ℕ,
    (∀ k, k ∉ S' → a k = 0) ∧ (∀ k, a k ≤ E) ∧ f = fun u : subringMvPolynomial => mono τ x β a (u : ℂ)}

def matrixInProof_335 (s : Fin 2) (x : Fin 8 → ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun a b => x ⟨4 * s.val + 2 * a.val + b.val, by
    have := s.isLt; have := a.isLt; have := b.isLt; omega⟩

def MatrixScalarCondition (g : Matrix (Fin 2) (Fin 2) ℤ) : Prop := ¬ ∃ m : ℤ, g = Matrix.scalar (Fin 2) m

def PSubmoduleCondition {n : ℕ} (τ : ℂ → Fin n → ℂ) (subringMvPolynomial : Finset ℂ) (x : ℂ → Fin 8 → ℤ)
    (S' : Finset (Fin n)) (v : Fin n) : Prop :=
  ∃ p p' p'' : subringMvPolynomial → ℂ, p ∈ submoduleInProof_238 τ subringMvPolynomial x 1 1 S' ∧ p' ∈ submoduleInProof_238 τ subringMvPolynomial x 1 1 S' ∧
    p'' ∈ submoduleInProof_238 τ subringMvPolynomial x 1 1 S' ∧ (∀ u, p u ≠ 0) ∧
      ∀ u : subringMvPolynomial, p u * τ u v ^ 2 = p' u * τ u v + p'' u

def matrixInProof_121 {n : ℕ} (S : Finset (Fin n)) (i k i' k' : Fin n) : Finset (Fin n) := S ∩ {i, k, i', k'}

abbrev CardCarrier_4 (m : ℕ) : Type := {J : Finset (Fin 8) // J.card = m}

abbrev AntidiagonalTupleCarrier (J : Finset (Fin 8)) (d : ℕ) : Type := ↥(antidiagonalTupleFilter J d)

def MvPolynomialTotalDegreeCondition_21 (z δ' : ℕ) (c : (J' : CardCarrier_4 (z - 1)) → ℂ → AntidiagonalTupleCarrier J'.1 δ' → ℂ) (x : ℂ → Fin 8 → ℤ)
    (U : Set ℂ) : Prop :=
  ∀ J' : CardCarrier_4 (z - 1), ∀ u ∈ U, ∑ α : AntidiagonalTupleCarrier J'.1 δ', c J' u α * mvPowerSeries_8 (x u) α.1 = 0

def DifferentiableOnBallCondition_18 {ι : Type} [Fintype ι] {κ : ι → Type} [∀ a, Fintype (κ a)]
    (c : (a : ι) → ℂ → κ a → ℂ) (r η : ℝ) (U : Set ℂ) (t : ℂ → ℂ)
    (ch : (a : ι) → ℂ → κ a → ℂ) : Prop :=
  (∀ u ∈ U, ‖t u‖ ≤ r) ∧
    (∀ a, DifferentiableOn ℂ (ch a) (ball 0 1)) ∧
      (∀ a, ∀ q ∈ ball (0 : ℂ) 1, ‖ch a q‖ ≤ 2) ∧
        (∀ a, ‖ch a 0‖ = 1) ∧
          ∀ u ∈ U, ∀ a, ∃ l : ℂ, ‖l • c a u - ch a (t u)‖ ≤ η

def lamInProof_40 (x : ℂ → Fin 8 → ℤ) (lam : Fin 8 → ℝ) (u : ℂ) (β : Fin 8 → ℕ) : ℂ :=
  ∏ j, ((x u j : ℂ) / (lam j : ℂ)) ^ (β j)

def antidiagonalTupleInProof_2 (ε : ℝ) : ℕ := ⌈16 / ε⌉₊
def antidiagonalTupleInProof_3 (δ' : ℕ) (ε : ℝ) : ℕ := 2 ^ 26 * δ' ^ 8 * antidiagonalTupleInProof_2 ε - 1
def antidiagonalTupleInProof (δ' : ℕ) (ε : ℝ) : ℕ := 8 * antidiagonalTupleInProof_3 δ' ε

def matrixDet_19 {n : ℕ} (P : cardCharZero n) (i k i' k' : Fin n) (X : ℝ) : Set ℂ :=
  {u | u ∈ R ∧ ∃ g g' : Matrix (Fin 2) (Fin 2) ℤ, (g.det : ℝ) ≤ X ∧ (g'.det : ℝ) ≤ X ∧
    DetCondition g (P.β u i) (P.β u k) ∧ DetCondition g' (P.β u i') (P.β u k') ∧
      (i = k → MatrixScalarCondition g) ∧ (i' = k' → MatrixScalarCondition g')}

def AntidiagonalTupleCondition : Prop :=
  ∀ (δ : ℕ) (β β' : Fin 8 → ℕ), (∀ j, β j ≤ δ) → (∀ j, β' j ≤ δ) → ω δ β = ω δ β' → β = β'

def CardCondition_36 : Prop :=
  ∀ y δ D : ℕ, 1 ≤ y → y ≤ 8 → 1 ≤ δ → (KillingFormToSubmoduleCondition y δ D).card ≤ 2 ^ 8 * δ ^ 8 * (D + 1) ^ (y - 1)

def CardCondition_33 : Prop :=
  ∀ (J : Finset (Fin 8)) (E : ℕ), J.Nonempty → (E + 1) ^ (J.card - 1) ≤ (antidiagonalTupleFilter J (8 * E)).card

def IsAlgebraicAffineHeightCondition : Prop :=
  ∀ (n : ℕ) (τ : ℂ → Fin n → ℂ) (subringMvPolynomial : Finset ℂ) (x : ℂ → Fin 8 → ℤ) (z δ D : ℕ), 1 ≤ δ →
    MvPolynomialSmallAevalIsLeftData z δ (subringMvPolynomial : Set ℂ) x → Module.finrank ℂ (submoduleInProof_238 τ subringMvPolynomial x D 0 ∅) ≤ (KillingFormToSubmoduleCondition z δ D).card

def PSubmoduleConditionFinrankCondition : Prop :=
  ∀ (n : ℕ) (τ : ℂ → Fin n → ℂ) (subringMvPolynomial : Finset ℂ) (x : ℂ → Fin 8 → ℤ) (S' : Finset (Fin n))
    (v : Fin n) (D E : ℕ), PSubmoduleCondition τ subringMvPolynomial x S' v →
      Module.finrank ℂ (submoduleInProof_238 τ subringMvPolynomial x D E (insert v S')) ≤
        2 * Module.finrank ℂ (submoduleInProof_238 τ subringMvPolynomial x (D + E) (2 * E) S')

def DetConditionMatrixCondition : Prop :=
  ∀ (n : ℕ) (τ : ℂ → Fin n → ℂ) (subringMvPolynomial : Finset ℂ) (x : ℂ → Fin 8 → ℤ) (s : Fin 2)
    (i k v : Fin n) (S' : Finset (Fin n)),
    (v = i ∨ v = k) →
    (∀ u ∈ subringMvPolynomial, 0 < (τ u i).im ∧ 0 < (τ u k).im) →
    (∀ u ∈ subringMvPolynomial, DetCondition (matrixInProof_335 s (x u)) (τ u i) (τ u k)) →
    (i = k → ∀ u ∈ subringMvPolynomial, MatrixScalarCondition (matrixInProof_335 s (x u))) →
    (i ≠ k → v = k → i ∈ S' ∨ ∃ w : ℂ, ∀ u ∈ subringMvPolynomial, τ u i = w) →
    (i ≠ k → v = i → k ∈ S' ∨ ∃ w : ℂ, ∀ u ∈ subringMvPolynomial, τ u k = w) →
      PSubmoduleCondition τ subringMvPolynomial x S' v

def CharZeroIsAlgClosedCondition_2 : Prop :=
  ∀ (n : ℕ) (P : cardCharZero n) (S : Finset (Fin n)) (i k i' k' v1 v2 : Fin n) (subringMvPolynomial : Finset ℂ)
    (x : ℂ → Fin 8 → ℤ) (z δ : ℕ),
    (∀ k₀, k₀ ∉ S → ∃ w : ℂ, ∀ u ∈ HsInProof, P.β u k₀ = w) →
    v1 ∈ S → (v1 = i ∨ v1 = k) → v1 ≠ i' → v1 ≠ k' → v2 ∈ S → (v2 = i' ∨ v2 = k') →
    (subringMvPolynomial : Set ℂ) ⊆ HsInProof →
    (∀ u ∈ subringMvPolynomial, DetCondition (matrixInProof_335 0 (x u)) (P.β u i) (P.β u k)) →
    (∀ u ∈ subringMvPolynomial, DetCondition (matrixInProof_335 1 (x u)) (P.β u i') (P.β u k')) →
    (i = k → ∀ u ∈ subringMvPolynomial, MatrixScalarCondition (matrixInProof_335 0 (x u))) →
    (i' = k' → ∀ u ∈ subringMvPolynomial, MatrixScalarCondition (matrixInProof_335 1 (x u))) →
    2 ≤ z → z ≤ 8 → 1 ≤ δ → MvPolynomialSmallAevalIsLeftData z δ (subringMvPolynomial : Set ℂ) x →
    ∀ J' : Finset (Fin 8), J'.card = z - 1 →
      ∃ Q : (Fin 8 → ℕ) → MvPolynomial (matrixInProof_121 S i k i' k') ℂ,
        (∃ α ∈ antidiagonalTupleFilter J' (8 * (2 ^ 39 * δ ^ 8)), Q α ≠ 0) ∧
        (∀ α s, (Q α).degreeOf s ≤ 2 ^ 39 * δ ^ 8) ∧
        ∀ u ∈ subringMvPolynomial, ∑ α ∈ antidiagonalTupleFilter J' (8 * (2 ^ 39 * δ ^ 8)),
          MvPolynomial.eval (fun s : matrixInProof_121 S i k i' k' => P.β u s) (Q α) * mvPowerSeries_8 (x u) α = 0

def PolynomialIsAlgebraicCondition : Prop :=
  ∀ δ' m : ℕ, 1 ≤ δ' → ∃ Λ realInProof_37 : ℝ, 1 ≤ Λ ∧ 0 < realInProof_37 ∧
    ∀ (z : ℕ) (x : ℂ → Fin 8 → ℤ) (T : ℝ) (U : Set ℂ)
      (c : (J' : CardCarrier_4 (z - 1)) → ℂ → AntidiagonalTupleCarrier J'.1 δ' → ℂ) (r η : ℝ) (t : ℂ → ℂ)
      (ch : (J' : CardCarrier_4 (z - 1)) → ℂ → AntidiagonalTupleCarrier J'.1 δ' → ℂ),
      3 ≤ z → z ≤ 8 → (∀ J' : CardCarrier_4 (z - 1), Fintype.card (AntidiagonalTupleCarrier J'.1 δ') ≤ m) →
      (∀ u ∈ U, ∀ j, |(x u j : ℝ)| ≤ T) → MvPolynomialTotalDegreeCondition_21 z δ' c x U → DifferentiableOnBallCondition_18 c r η U t ch →
      r ≤ realInProof_37 / 2 →
        ∃ lam : Fin 8 → ℝ, (∀ j, 1 ≤ lam j ∧ lam j ≤ Λ) ∧
          ∀ (D n' : ℕ), ∀ β ∈ Finset.Nat.antidiagonalTuple 8 D,
            ∃ φ : (Fin 8 → ℕ) → ℂ → ℂ,
              (∀ γ, DifferentiableOn ℂ (φ γ) (ball 0 realInProof_37)) ∧
              (∀ w ∈ ball (0 : ℂ) realInProof_37, ∑ γ ∈ KillingFormToSubmoduleCondition (z - 2) δ' D, ‖φ γ w‖ ≤ 1) ∧
              ∀ u ∈ U, ‖lamInProof_40 x lam u β - ∑ γ ∈ KillingFormToSubmoduleCondition (z - 2) δ' D, φ γ (t u) * lamInProof_40 x lam u γ‖ ≤
                ((1 / 2 : ℝ) ^ n' + 4 * m * η) * T ^ D

def CharZeroIsAlgClosedCondition_6 : Prop :=
  ∀ δ' m : ℕ, ∀ ε : ℝ, 1 ≤ δ' → 0 < ε → ∃ realInProof_37 : ℝ, 0 < realInProof_37 ∧ ∃ powerSeries : ℕ,
    ∀ (z : ℕ) (x : ℂ → Fin 8 → ℤ) (T : ℕ) (U : Set ℂ)
      (c : (J' : CardCarrier_4 (z - 1)) → ℂ → AntidiagonalTupleCarrier J'.1 δ' → ℂ) (t : ℂ → ℂ)
      (ch : (J' : CardCarrier_4 (z - 1)) → ℂ → AntidiagonalTupleCarrier J'.1 δ' → ℂ),
      3 ≤ z → z ≤ 8 → (∀ J' : CardCarrier_4 (z - 1), Fintype.card (AntidiagonalTupleCarrier J'.1 δ') ≤ m) → powerSeries ≤ T →
      (∀ u ∈ U, ∀ j, |(x u j : ℝ)| ≤ (T : ℝ)) → MvPolynomialTotalDegreeCondition_21 z δ' c x U →
      DifferentiableOnBallCondition_18 c (realInProof_37 * (T : ℝ) ^ (-ε) / 2) ((T : ℝ) ^ (-(2 * (antidiagonalTupleInProof δ' ε : ℝ) + 2))) U t ch →
        MvPolynomialSmallAevalIsLeftData (z - 1) (antidiagonalTupleInProof δ' ε) U x

def MatrixDetConditionCondition_2 : Prop :=
  ∀ (n : ℕ) (P : cardCharZero n), ∃ C : ℝ, ∀ (X : ℝ) (u : ℂ) (g : Matrix (Fin 2) (Fin 2) ℤ) (i k : Fin n),
    1 ≤ X → u ∈ R → DetCondition g (P.β u i) (P.β u k) → (g.det : ℝ) ≤ X →
      ∀ a b, |(g a b : ℝ)| ≤ C * X ^ 2

def IndepMatrixCondition_2 : Prop :=
  ∀ (n : ℕ) (P : cardCharZero n) (S₀ : Finset (Fin n)) (i k : Fin n), Indep P S₀ →
    (i ∈ S₀ ∨ P.e i = 0) → (k ∈ S₀ ∨ P.e k = 0) → (0 < P.e i ∨ 0 < P.e k) →
      ∃ C : ℝ, ∀ X : ℝ, 1 ≤ X →
        {u | u ∈ R ∧ C * X < u.im ∧ ∃ g : Matrix (Fin 2) (Fin 2) ℤ,
            DetCondition g (P.β u i) (P.β u k) ∧ (g.det : ℝ) ≤ X ∧ (i = k → MatrixScalarCondition g)}.Finite ∧
        ({u | u ∈ R ∧ C * X < u.im ∧ ∃ g : Matrix (Fin 2) (Fin 2) ℤ,
            DetCondition g (P.β u i) (P.β u k) ∧ (g.det : ℝ) ≤ X ∧ (i = k → MatrixScalarCondition g)}.ncard : ℝ) ≤ C

def IndepMatrixCondition : Prop :=
  ∀ (n : ℕ) (P : cardCharZero n) (S : Finset (Fin n)) (i k i' k' v1 v2 : Fin n),
    (∀ k₀, k₀ ∉ S → ∃ w : ℂ, ∀ u ∈ HsInProof, P.β u k₀ = w) → Indep P (matrixInProof_121 S i k i' k') →
    v1 ∈ S → (v1 = i ∨ v1 = k) → v1 ≠ i' → v1 ≠ k' → v2 ∈ S → (v2 = i' ∨ v2 = k') →
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ X : ℝ, 1 ≤ X →
      (matrixDet_19 P i k i' k' X).Finite ∧ ((matrixDet_19 P i k i' k' X).ncard : ℝ) ≤ C * X ^ ε

theorem iffIff_13 {ι : Type} [Fintype ι] {κ : ι → Type} [∀ a, Fintype (κ a)]
    (c : (a : ι) → ℂ → κ a → ℂ) (r η : ℝ) (U : Set ℂ) :
    FrameTopSideSideData c r η U ↔ ∃ t ch, DifferentiableOnBallCondition_18 c r η U t ch := Iff.rfl

theorem cardPosMvPolynomial (z δ : ℕ) (x : ℂ → Fin 8 → ℤ) : MvPolynomialSmallAevalIsLeftData z δ ∅ x := by
  intro J hJImpl
  have hNeInProof : J.Nonempty := by
    rw [← Finset.card_pos, hJImpl]; omega
  obtain ⟨j, hj⟩ := hNeInProof
  refine ⟨MvPolynomial.X j ^ δ, ?_, ?_, ?_, ?_⟩
  · exact pow_ne_zero _ (MvPolynomial.X_ne_zero j)
  · simpa using (MvPolynomial.isHomogeneous_X ℂ j).pow δ
  · exact Subalgebra.pow_mem _ (MvPolynomial.X_mem_supported.2 (by simpa using hj)) _
  · intro u hu; exact absurd hu (Set.notMem_empty u)

theorem cardLeUniv (z δ : ℕ) (hz : 8 ≤ z) (U : Set ℂ) (x : ℂ → Fin 8 → ℤ) : MvPolynomialSmallAevalIsLeftData z δ U x := by
  intro J hJImpl
  have := J.card_le_univ
  simp at this
  omega

theorem singleMemFilter (J : Finset (Fin 8)) (hJImpl : J.Nonempty) (E : ℕ) :
    (antidiagonalTupleFilter J (8 * E)).Nonempty := by
  obtain ⟨j, hj⟩ := hJImpl
  refine ⟨Pi.single j (8 * E), ?_⟩
  simp only [antidiagonalTupleFilter, Finset.mem_filter, Finset.Nat.mem_antidiagonalTuple]
  refine ⟨by simp, fun i hi => ?_⟩
  have : i ≠ j := fun h => hi (h ▸ hj)
  simp [this]

example (x : Fin 8 → ℤ) : matrixInProof_335 1 x 1 0 = x 6 := rfl

end

end JInvariantUnlikelyIntersections.H
