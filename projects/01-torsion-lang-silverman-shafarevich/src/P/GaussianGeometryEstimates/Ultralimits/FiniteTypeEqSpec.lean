module

public import P.GaussianGeometryEstimates.Ultralimits.ErrD

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace ArithmeticProofFramework.Ultralimits
open RadialMetricAction

variable {A : ArithmeticGaussianGeometry} {q l₁ l₂ ρ : ℕ} {l : ℝ≥0}
variable (A) in
abbrev finiteTypeEqSpec (l : ℝ≥0) (q l₁ l₂ ρ : ℕ) (v : Fin 3) : A.M.F := matrixInProof_12 ρ (filterInProof_4 A.toGaussianGeometry l q l₁ l₂ v)

theorem distLeLog_4 (hq : 2 ≤ q) (h : l₁ ≠ l₂) (hρ : 0 < ρ) (v : Fin 3) :
    dist (finiteTypeEqSpec A l q l₁ l₂ ρ v) (filterInProof_4 A.toGaussianGeometry l q l₁ l₂ v) ≤ 2 + 2 * (l ^ 2 * Real.log q) / ρ :=
  distLeLog_3 _ hq h hρ v

theorem distLeLog_5 {d : ArakelovDegree A} {C : ℝ} (hA : d.NumberFieldAlgebraMapCondition C) (hq : 3 ≤ q) (ho : Odd q) (h : l₁ ≠ l₂)
    (hρ : 0 < ρ) {δ : ℝ} (hδ : 2 + 2 * (l ^ 2 * Real.log q) / ρ ≤ δ) :
    dist (massOnePoint A (finiteTypeEqSpec A l q l₁ l₂ ρ)) (labSigma A.toGaussianGeometry l q l₁ l₂) ^ 2 ≤
      12 * δ * √(9 / 2 * (l ^ 2 * Real.log q)) + 9 * δ ^ 2 := by
  obtain ⟨hs, hvImpl⟩ := labSigmaEqLog A.toGaussianGeometry l (by omega : 2 ≤ q) h
  set u := labSigma A.toGaussianGeometry l q l₁ l₂
  have up : RadialMetricAction.radius (massOnePoint A (finiteTypeEqSpec A l q l₁ l₂ ρ)) ≤ RadialMetricAction.radius u + 3 * δ := by
    have := massLeLog hA l hq ho h hρ
    rw [← hs, Real.sqrt_sq (valueNonneg u)] at this
    exact this.trans (by linarith)
  have one : ∀ v, 3 / 2 * (l ^ 2 * Real.log q) - RadialMetricAction.radius u * δ ≤ RadialMetricAction.conePairing (finiteTypeEqSpec A l q l₁ l₂ ρ v) u := fun v => by
    have h₁ := matrixLeDist u (filterInProof_4 A.toGaussianGeometry l q l₁ l₂ v) (finiteTypeEqSpec A l q l₁ l₂ ρ v)
    have h₂ := mul_le_mul_of_nonneg_left ((distLeLog_4 (A := A) (l := l) (by omega : 2 ≤ q) h hρ v).trans hδ) (valueNonneg u)
    rw [RadialMetricAction.matrixIdentity u, RadialMetricAction.matrixIdentity u, (hvImpl v).2, dist_comm] at h₁
    linarith
  have low := matrixBound_76 (f := finiteTypeEqSpec A l q l₁ l₂ ρ) (fun v => supportMonomialMatrix ρ _) u
  rw [Fin.sum_univ_three] at low
  rw [← hs, Real.sqrt_sq (valueNonneg u), integrableOnEqIoi]
  have := pow_le_pow_left₀ (valueNonneg _) up 2
  nlinarith [one 0, one 1, one 2]

theorem distBound_139 (P : Nat.Primes) {y f f' : Fin 3 → A.M.F} {u : A.M.F} {w : Fin 3 → (A.res P).M.F} {δ : ℝ}
    (add : massOnePoint A (fun v => y v ⊞₂ f v) = massOnePoint A y ⊞₂ massOnePoint A f) (hδ : ∀ v, dist (f v) (f' v) ≤ δ)
    (h₁ : ∀ v, dist (A.reduceFiltration P (y v ⊞₂ f v)) (A.reduceFiltration P (y v) ⊞₂ A.reduceFiltration P (f v)) ≤ 1)
    (h₂ : dist (A.reduceFiltration P (massOnePoint A fun v => y v ⊞₂ f v)) (resInProof_9 A P fun v => A.reduceFiltration P (y v ⊞₂ f v)) ≤ 1)
    (h₃ : dist (A.reduceFiltration P (massOnePoint A y ⊞₂ massOnePoint A f)) (A.reduceFiltration P (massOnePoint A y) ⊞₂ A.reduceFiltration P (massOnePoint A f)) ≤ 1)
    (h₄ : dist (A.reduceFiltration P (massOnePoint A y)) (resInProof_9 A P fun v => A.reduceFiltration P (y v)) ≤ 1) :
    dist (resInProof_9 A P fun v => w v ⊞₂ A.reduceFiltration P (f' v)) (resInProof_9 A P w ⊞₂ A.reduceFiltration P u) ≤
      2 * ∑ v, dist (A.reduceFiltration P (y v)) (w v) + (6 + 3 * δ + dist (massOnePoint A f) u) := by
  have red : ∀ x x', dist (A.reduceFiltration P x) (A.reduceFiltration P x') ≤ dist x x' := fun x x' => by
    simpa using (ArithmeticGaussianGeometry.distBound_3 P).dist_le_mul x x'
  have evalBoundInProof : ∀ z z', dist (resInProof_9 A P z) (resInProof_9 A P z') ≤ ∑ v, dist (z v) (z' v) := fun z z' =>
    (distBound_22 (A.res P).mass P injectiveOnePoint z z' _).1
  have lab : ∀ v, dist (A.reduceFiltration P (y v ⊞₂ f v)) (w v ⊞₂ A.reduceFiltration P (f' v)) ≤
      dist (A.reduceFiltration P (y v)) (w v) + (1 + δ) := fun v => by
    have := dist_triangle (A.reduceFiltration P (y v ⊞₂ f v)) (A.reduceFiltration P (y v) ⊞₂ A.reduceFiltration P (f v)) (w v ⊞₂ A.reduceFiltration P (f' v))
    linarith [distBound (A.reduceFiltration P (y v)) (A.reduceFiltration P (f v)) (w v) (A.reduceFiltration P (f' v)), red (f v) (f' v), hδ v, h₁ v]
  have s₁ := evalBoundInProof (fun v => A.reduceFiltration P (y v ⊞₂ f v)) fun v => w v ⊞₂ A.reduceFiltration P (f' v)
  have s₂ := evalBoundInProof (fun v => A.reduceFiltration P (y v)) w
  have s₃ := distBound (A.reduceFiltration P (massOnePoint A y)) (A.reduceFiltration P (massOnePoint A f)) (resInProof_9 A P w) (A.reduceFiltration P u)
  have s₄ := dist_triangle (A.reduceFiltration P (massOnePoint A y)) (resInProof_9 A P fun v => A.reduceFiltration P (y v)) (resInProof_9 A P w)
  have s₅ := dist_triangle4 (resInProof_9 A P fun v => w v ⊞₂ A.reduceFiltration P (f' v)) (A.reduceFiltration P (massOnePoint A y ⊞₂ massOnePoint A f))
    (A.reduceFiltration P (massOnePoint A y) ⊞₂ A.reduceFiltration P (massOnePoint A f)) (resInProof_9 A P w ⊞₂ A.reduceFiltration P u)
  have s₆ := dist_triangle_left (resInProof_9 A P fun v => w v ⊞₂ A.reduceFiltration P (f' v)) (A.reduceFiltration P (massOnePoint A y ⊞₂ massOnePoint A f))
    (resInProof_9 A P fun v => A.reduceFiltration P (y v ⊞₂ f v))
  rw [add, dist_comm] at h₂
  rw [Fin.sum_univ_three] at s₁ s₂ ⊢
  linarith [lab 0, lab 1, lab 2, red (massOnePoint A f) u]

end ArithmeticProofFramework.Ultralimits
