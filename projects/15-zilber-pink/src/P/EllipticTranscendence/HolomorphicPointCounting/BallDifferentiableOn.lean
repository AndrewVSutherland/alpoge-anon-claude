import Mathlib
import P.EllipticTranscendence.UnlikelyIntersections.ArithmeticAction

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace JInvariantUnlikelyIntersections.A

open Complex Metric

noncomputable section

def DifferentiableOnBallCondition_3 (μ : ℕ) (κ ρ : ℝ) (f : ℂ → ℂ) (ζ : ℂ) : Prop :=
  1 ≤ κ ∧ DifferentiableOn ℂ f (ball ζ (2 * ρ)) ∧
    ∃ l ≤ μ, ofRealIdentity_2 l f ζ ≠ 0 ∧ ∀ t ∈ closedBall ζ ρ, ‖f t‖ ≤ κ * ‖ofRealIdentity_2 l f ζ‖ * ρ ^ l

def aevalIdentity_4 (μ : ℕ) (κ : ℝ) : ℝ := 1 / (16 * κ * 8 ^ (μ + 1))

def sig (μ : ℕ) : ℝ := ((4 * ((μ : ℝ) + 1)) ^ (3 * (μ + 1) ^ 2))⁻¹ / 2

def ValuationCondition {I : Type} (b : I → ℝ) (N : I → ℤ) (L s : ℝ) : Prop :=
  ∃ k, ∀ l, l ≠ k → L * b l * Real.exp ((N l : ℝ) * s) ≤ b k * Real.exp ((N k : ℝ) * s)

def ballInProof_5 {N δ : ℕ} (g : Fin N → ℂ → ℂ) (w : Fin (δ + 1) → Fin N → ℂ) (u : ℂ) : ℂ :=
  ∑ i : Fin (δ + 1), u ^ (i : ℕ) * ∑ j, w i j * g j (eeImpl u)

def subsemiringMvPolynomial : Set ℂ := {u | -1 ≤ u.re ∧ u.re ≤ 2 ∧ 3 / 4 ≤ u.im}

def DiffContOnClBallCondition : Prop :=
  ∀ (f : ℂ → ℂ) (ζ : ℂ) (ρ M : ℝ), 0 < ρ → DiffContOnCl ℂ f (ball ζ ρ) →
    (∀ t ∈ closedBall ζ ρ, ‖f t‖ ≤ M) → ∀ l : ℕ, ‖ofRealIdentity_2 l f ζ‖ * ρ ^ l ≤ M

def DiffContOnClBallCondition_2 : Prop :=
  ∀ (f : ℂ → ℂ) (ζ : ℂ) (ρ M : ℝ), 0 < ρ → DiffContOnCl ℂ f (ball ζ ρ) →
    (∀ t ∈ closedBall ζ ρ, ‖f t‖ ≤ M) → ∀ (n : ℕ) (t : ℂ), ‖t - ζ‖ ≤ ρ / 2 →
      ‖f t - ∑ j ∈ Finset.range n, ofRealIdentity_2 j f ζ * (t - ζ) ^ j‖ ≤ 2 * M * (‖t - ζ‖ / ρ) ^ n

def RangeCondition_11 : Prop :=
  ∀ (μ : ℕ) (κ ρ : ℝ) (f : ℂ → ℂ) (ζ : ℂ), 0 < ρ → DifferentiableOnBallCondition_3 μ κ ρ f ζ → ∀ t : ℂ, ‖t - ζ‖ ≤ ρ / 2 →
    ∃ l ≤ μ, ‖f t - ∑ j ∈ Finset.range (μ + 1), ofRealIdentity_2 j f ζ * (t - ζ) ^ j‖ ≤
      2 * κ * (‖t - ζ‖ / ρ) * (‖ofRealIdentity_2 l f ζ‖ * ‖t - ζ‖ ^ l)

def DifferentiableOnCountableCondition : Prop :=
  ∀ f : ℂ → ℂ, DifferentiableOn ℂ f HsInProof → (∃ u ∈ HsInProof, f u ≠ 0) → {u | u ∈ HsInProof ∧ f u = 0}.Countable

def IsOpenIsConnectedCondition_3 : Prop :=
  ∀ (N : ℕ) (g : Fin N → ℂ → ℂ) (Ω K : Set ℂ) (ρ : ℝ), IsOpen Ω → IsConnected Ω →
    (∀ j, DifferentiableOn ℂ (g j) Ω) → IsCompact K → 0 < ρ → ρ ≤ 1 →
    (∀ ζ ∈ K, ball ζ (2 * ρ) ⊆ Ω) →
    ∃ (μ : ℕ) (κ : ℝ), ∀ v : Fin N → ℂ, (∃ u ∈ Ω, ∑ j, v j * g j u ≠ 0) →
      ∀ ζ ∈ K, DifferentiableOnBallCondition_3 μ κ ρ (fun u => ∑ j, v j * g j u) ζ

def IsOpenIsConnectedCondition_4 : Prop :=
  ∀ (N : ℕ) (g : Fin N → ℂ → ℂ) (Ω K : Set ℂ) (ρ : ℝ), IsOpen Ω → IsConnected Ω →
    (∀ j, DifferentiableOn ℂ (g j) Ω) → IsCompact K → 0 < ρ → ρ ≤ 1 →
    (∀ ζ ∈ K, ball ζ (2 * ρ) ⊆ Ω) → LinearIndependent ℂ (fun j => fun u : Ω => g j u) →
    ∃ (μ : ℕ) (κ : ℝ), ∀ v : Fin N → ℂ, ∀ ζ ∈ K,
      (v ≠ 0 → DifferentiableOnBallCondition_3 μ κ ρ (fun u => ∑ j, v j * g j u) ζ) ∧
        ∃ l ≤ μ, ‖v‖ ≤ κ * ‖ofRealIdentity_2 l (fun u => ∑ j, v j * g j u) ζ‖

def InjectiveCardCondition_3 : Prop :=
  ∀ (I : Type) [Fintype I] [Nonempty I] (b : I → ℝ) (N : I → ℤ) (L : ℝ),
    (∀ i, 0 ≤ b i) → Function.Injective N → 1 < L →
    ∃ c : Fin (Fintype.card I ^ 2) → ℝ, ∀ s : ℝ, ¬ ValuationCondition b N L s → ∃ j, |s - c j| < Real.log L

def InjectiveCardCondition_2 : Prop :=
  ∀ (J : Type) [Fintype J] (I : J → Type) [∀ j, Fintype (I j)] [∀ j, Nonempty (I j)]
    (b : ∀ j, I j → ℝ) (N : ∀ j, I j → ℤ) (L : ℝ) (P : ℕ) (s0 : ℝ),
    (∀ j i, 0 ≤ b j i) → (∀ j, Function.Injective (N j)) → 1 < L →
    ∑ j, Fintype.card (I j) ^ 2 ≤ P →
    ∃ i : ℕ, i ≤ P ∧ ∀ j, ValuationCondition (b j) (N j) L (s0 + 3 * (i : ℝ) * Real.log L)

def BallEncardCondition : Prop :=
  ∀ (μ : ℕ) (κ ρ : ℝ) (f : ℂ → ℂ) (ζ : ℂ), 0 < ρ → DifferentiableOnBallCondition_3 μ κ ρ f ζ →
    {z | z ∈ ball ζ (aevalIdentity_4 μ κ * ρ) ∧ f z = 0}.encard ≤ μ

def BallSigCondition : Prop :=
  ∀ (μ : ℕ) (κ ρ : ℝ) (f : ℂ → ℂ) (t : ℂ) (s : ℝ), 0 < ρ → DifferentiableOnBallCondition_3 μ κ ρ f t → 0 < s →
    s ≤ aevalIdentity_4 μ κ * ρ → (∀ z ∈ ball t s, f z ≠ 0) →
    ∀ z ∈ ball t (sig μ * s), ‖f z‖ ≤ 2 * ‖f t‖

def BallDifferentiableOnCondition : Prop :=
  ∀ (ι : Type) [Fintype ι] (J : ι → Type) [∀ a, Fintype (J a)] (c F : ∀ a, ℂ → J a → ℂ)
    (U : Set ℂ) (ζ : ℂ) (h σ r η : ℝ), 0 < h → 0 < σ → 0 < r → 0 ≤ η → U ⊆ ball ζ (2 * h) →
    (∀ u0 ∈ U, ∀ a, DifferentiableOn ℂ (F a) (ball u0 (σ * h)) ∧ F a u0 ≠ 0 ∧
      ∀ z ∈ ball u0 (σ * h), ‖F a z‖ ≤ 2 * ‖F a u0‖) →
    (∀ u ∈ U, ∀ u0 ∈ U, ∀ a, ∃ lam : ℂ, ‖lam • c a u - F a u‖ ≤ η * ‖F a u0‖) →
    MvPolynomialSubmoduleSubgroupData c r η U ((8 / (r * σ) + 2) ^ 2)

def CardBallCondition : Prop :=
  ∀ (μ : ℕ) (κ : ℝ) (m p : ℕ), ∃ C : ℝ,
    ∀ (ι : Type) [Fintype ι] (J : ι → Type) [∀ a, Fintype (J a)] (c : ∀ a, ℂ → J a → ℂ)
      (naturalInProof_46 : ℂ) (ρ r η : ℝ), Fintype.card ι ≤ p → (∀ a, Fintype.card (J a) ≤ m) → 0 < ρ →
      (∀ a α, (∀ z ∈ ball naturalInProof_46 (3 * ρ), c a z α = 0) ∨
        ∀ ζ ∈ ball naturalInProof_46 (aevalIdentity_4 μ κ * ρ), DifferentiableOnBallCondition_3 μ κ ρ (fun z => c a z α) ζ) →
      (∀ a, ∃ α, ∃ z ∈ ball naturalInProof_46 (3 * ρ), c a z α ≠ 0) →
      0 < r → r ≤ 1 / 4 → 0 < η → η ≤ 1 / 4 →
      MvPolynomialSubmoduleSubgroupData c r η (ball naturalInProof_46 (aevalIdentity_4 μ κ * ρ / 2)) (C * r⁻¹ ^ 2 * Real.log (1 / η))

def BallCondition_10 : Prop :=
  ∀ (δ : ℕ) (φ : Fin (δ + 1) → ℂ → ℂ), (∀ u ∈ HsInProof, ∑ i : Fin (δ + 1), u ^ (i : ℕ) * φ i (eeImpl u) = 0) →
    ∀ i, ∀ u ∈ HsInProof, φ i (eeImpl u) = 0

def DifferentiableOnBallCondition_5 : Prop :=
  ∀ (N δ : ℕ) (g : Fin N → ℂ → ℂ), (∀ j, DifferentiableOn ℂ (g j) (ball 0 1)) →
    ∃ (μ : ℕ) (κ : ℝ), ∀ w : Fin (δ + 1) → Fin N → ℂ, (∃ u ∈ HsInProof, ballInProof_5 g w u ≠ 0) →
      ∀ ζ ∈ subsemiringMvPolynomial, DifferentiableOnBallCondition_3 μ κ (1 / 4) (ballInProof_5 g w) ζ

def DifferentiableOnBallCondition_10 : Prop :=
  ∀ (N : ℕ) (g : Fin N → ℂ → ℂ) (m p : ℕ), (∀ j, DifferentiableOn ℂ (g j) (ball 0 1)) →
    ∃ C : ℝ, ∀ (ι : Type) [Fintype ι] (J : ι → Type) [∀ a, Fintype (J a)]
      (c : ∀ a, ℂ → J a → ℂ) (w : ∀ a, J a → Fin N → ℂ) (r η : ℝ),
      Fintype.card ι ≤ p → (∀ a, Fintype.card (J a) ≤ m) →
      (∀ a α, ∀ q ∈ ball (0 : ℂ) 1, c a q α = ∑ j, w a α j * g j q) →
      (∀ a, ∃ α, ∃ q ∈ ball (0 : ℂ) 1, c a q α ≠ 0) →
      0 < r → r ≤ 1 / 4 → 0 < η → η ≤ 1 / 4 →
      MvPolynomialSubmoduleSubgroupData c r η (closedBall 0 (1 / 4)) (C * r⁻¹ ^ 2 * Real.log (1 / η))

def DifferentiableOnBallCondition_8 : Prop :=
  ∀ (N δ : ℕ) (g : Fin N → ℂ → ℂ) (m p : ℕ), (∀ j, DifferentiableOn ℂ (g j) (ball 0 1)) →
    ∃ C : ℝ, ∀ (ι : Type) [Fintype ι] (J : ι → Type) [∀ a, Fintype (J a)]
      (c : ∀ a, ℂ → J a → ℂ) (w : ∀ a, J a → Fin (δ + 1) → Fin N → ℂ) (r η Y : ℝ),
      Fintype.card ι ≤ p → (∀ a, Fintype.card (J a) ≤ m) →
      (∀ a α, ∀ u ∈ HsInProof, c a u α = ballInProof_5 g (w a α) u) →
      (∀ a, ∃ α, ∃ u ∈ HsInProof, c a u α ≠ 0) →
      0 < r → r ≤ 1 / 4 → 0 < η → η ≤ 1 / 4 → 2 ≤ Y →
      MvPolynomialSubmoduleSubgroupData c r η (R ∩ {u | u.im ≤ Y}) (C * r⁻¹ ^ 2 * Real.log (Y / η) ^ 2)

abbrev BallCondition_8 : Prop := DifferentiableOnBallCondition_8

theorem leRflDifferentiableOnConstGt : DifferentiableOnBallCondition_3 0 1 1 (fun _ => (1 : ℂ)) 0 := by
  refine ⟨le_rfl, differentiableOn_const _, 0, le_rfl, ?_, ?_⟩
  · simp [ofRealIdentity_2]
  · intro t _
    simp [ofRealIdentity_2]

theorem notBall (μ : ℕ) (κ ρ : ℝ) (ζ : ℂ) : ¬ DifferentiableOnBallCondition_3 μ κ ρ (fun _ => (0 : ℂ)) ζ := by
  rintro ⟨-, -, l, -, hl, -⟩
  apply hl
  simp [ofRealIdentity_2]

theorem valuationCondition_71 (b : Unit → ℝ) (N : Unit → ℤ) (L s : ℝ) : ValuationCondition b N L s :=
  ⟨(), fun l hl => absurd (Subsingleton.elim l ()) hl⟩

theorem valuationConditionGt_3 :
    ¬ ValuationCondition (fun _ : Bool => (1 : ℝ)) (fun i => if i then 1 else 0) 2 0 := by
  rintro ⟨k, hk⟩
  have h := hk (!k) (by cases k <;> simp)
  norm_num at h

theorem aevalIdentityPos (μ : ℕ) (κ : ℝ) (hκ : 1 ≤ κ) : 0 < aevalIdentity_4 μ κ := by
  unfold aevalIdentity_4
  have : 0 < κ := by linarith
  positivity

end

end JInvariantUnlikelyIntersections.A
