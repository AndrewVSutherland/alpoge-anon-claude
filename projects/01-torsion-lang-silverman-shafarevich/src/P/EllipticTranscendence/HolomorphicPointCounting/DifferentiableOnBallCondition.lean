import Mathlib
import P.EllipticTranscendence.HolomorphicPointCounting.BallDifferentiableOn

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace JInvariantUnlikelyIntersections.A

open Complex Metric

noncomputable section

def IteratedDerivEqIteratedFDeriv : Prop :=
  ∀ (μ μ' : ℕ) (κ κ' ρ : ℝ) (f : ℂ → ℂ) (ζ : ℂ),
    DifferentiableOnBallCondition_3 μ κ ρ f ζ → μ ≤ μ' → κ ≤ κ' → DifferentiableOnBallCondition_3 μ' κ' ρ f ζ

theorem leTransDistNonneg : IteratedDerivEqIteratedFDeriv := by
  intro μ μ' κ κ' ρ f ζ h hμ hκ
  obtain ⟨h1, hd, l, hl, ha, hb⟩ := h
  refine ⟨h1.trans hκ, hd, l, hl.trans hμ, ha, fun t ht => ?_⟩
  have hρ : 0 ≤ ρ := le_trans dist_nonneg (mem_closedBall.1 ht)
  calc ‖f t‖ ≤ κ * ‖ofRealIdentity_2 l f ζ‖ * ρ ^ l := hb t ht
    _ ≤ κ' * ‖ofRealIdentity_2 l f ζ‖ * ρ ^ l := by gcongr

theorem oneBound_317 {μ : ℕ} {κ ρ : ℝ} {f : ℂ → ℂ} {ζ : ℂ} (h : DifferentiableOnBallCondition_3 μ κ ρ f ζ) : 1 ≤ κ := h.1

def iteratedDerivEqIteratedFDeriv {N δ : ℕ} (g : Fin N → ℂ → ℂ) (w : Fin (δ + 1) → Fin N → ℂ) (i : Fin (δ + 1)) (q : ℂ) :
    ℂ :=
  ∑ j, w i j * g j q

def iteratedDerivEqIteratedFDeriv_2 {N δ : ℕ} (K : ℕ) (g : Fin N → ℂ → ℂ) (w : Fin (δ + 1) → Fin N → ℂ) :
    Fin (K + 1) → Fin (δ + 1) → ℂ :=
  fun k i => ofRealIdentity_2 (k : ℕ) (iteratedDerivEqIteratedFDeriv g w i) 0

def iteratedDerivEqIteratedFDeriv_3 {δ K : ℕ} (e : Fin (K + 1) → Fin (δ + 1) → ℂ) (u : ℂ) : ℂ :=
  ∑ k : Fin (K + 1), ∑ i : Fin (δ + 1), e k i * u ^ (i : ℕ) * eeImpl ((k : ℂ) * u)

def liftIdentity_5 {N δ : ℕ} (K : ℕ) (g : Fin N → ℂ → ℂ) (w : Fin (δ + 1) → Fin N → ℂ) (u : ℂ) : ℂ :=
  iteratedDerivEqIteratedFDeriv_3 (iteratedDerivEqIteratedFDeriv_2 K g w) u

def DifferentiableOnBallCondition_12 : Prop :=
  ∀ (N δ : ℕ) (g : Fin N → ℂ → ℂ), (∀ j, DifferentiableOn ℂ (g j) (ball 0 1)) →
    ∃ (K : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ w : Fin (δ + 1) → Fin N → ℂ,
      (∀ u : ℂ, ‖eeImpl u‖ ≤ 1 / 4 →
        ‖ballInProof_5 g w u - liftIdentity_5 K g w u‖ ≤
          C * ‖iteratedDerivEqIteratedFDeriv_2 K g w‖ * ‖eeImpl u‖ ^ (K + 1) * (1 + ‖u‖) ^ δ) ∧
      ((∃ u ∈ HsInProof, ballInProof_5 g w u ≠ 0) → iteratedDerivEqIteratedFDeriv_2 K g w ≠ 0)

theorem ballEqSum {N δ : ℕ} (g : Fin N → ℂ → ℂ) (w : Fin (δ + 1) → Fin N → ℂ) (u : ℂ) :
    ballInProof_5 g w u = ∑ i : Fin (δ + 1), u ^ (i : ℕ) * iteratedDerivEqIteratedFDeriv g w i (eeImpl u) := rfl

theorem mulEqPow_40 (k : ℕ) (u : ℂ) : eeImpl ((k : ℂ) * u) = eeImpl u ^ k := by
  unfold eeImpl
  rw [← Complex.exp_nat_mul]
  congr 1
  ring

theorem valueEqZero_1097 {N δ : ℕ} (K : ℕ) (g : Fin N → ℂ → ℂ) :
    iteratedDerivEqIteratedFDeriv_2 K g (0 : Fin (δ + 1) → Fin N → ℂ) = 0 := by
  funext k i
  have h0 : iteratedDerivEqIteratedFDeriv g (0 : Fin (δ + 1) → Fin N → ℂ) i = 0 := by
    funext q
    simp [iteratedDerivEqIteratedFDeriv]
  simp only [iteratedDerivEqIteratedFDeriv_2, h0, ofRealIdentity_2, Pi.zero_apply]
  rw [iteratedDeriv_eq_iteratedFDeriv]
  simp

theorem iteratedDerivEqIteratedFDerivGt :
    iteratedDerivEqIteratedFDeriv_2 0 (fun _ : Fin 1 => fun _ : ℂ => (1 : ℂ)) (fun _ _ => (1 : ℂ)) ≠ (0 : Fin 1 → Fin 1 → ℂ) := by
  intro h
  have h0 := congrFun (congrFun h 0) 0
  simp [iteratedDerivEqIteratedFDeriv_2, iteratedDerivEqIteratedFDeriv, ofRealIdentity_2] at h0

end

end JInvariantUnlikelyIntersections.A
