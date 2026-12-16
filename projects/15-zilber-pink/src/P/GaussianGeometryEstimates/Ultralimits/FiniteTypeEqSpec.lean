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
  distLeLog_3 A.toGaussianGeometry hq h hρ v

theorem distLeLog_5 {d : ArakelovDegree A} {C : ℝ} (hA : d.NumberFieldAlgebraMapCondition C) (hq : 3 ≤ q) (ho : Odd q) (h : l₁ ≠ l₂)
    (hρ : 0 < ρ) {δ : ℝ} (hδ : 2 + 2 * (l ^ 2 * Real.log q) / ρ ≤ δ) :
    dist (massOnePoint A (finiteTypeEqSpec A l q l₁ l₂ ρ)) (labSigma A.toGaussianGeometry l q l₁ l₂) ^ 2 ≤
      12 * δ * √(9 / 2 * (l ^ 2 * Real.log q)) + 9 * δ ^ 2 := by
  obtain ⟨hLamEqLamSubmodule, normedFieldEqNorm⟩ := labSigmaEqLog A.toGaussianGeometry l (q := q) (by omega) h
  obtain ⟨S, hS⟩ : ∃ S, 9 / 2 * (l ^ 2 * Real.log q : ℝ) = S := ⟨_, rfl⟩
  rw [hS] at hLamEqLamSubmodule ⊢
  have S0 : 0 ≤ S := hLamEqLamSubmodule ▸ sq_nonneg _
  have hF : ArithmeticProofFramework.RadialMetricAction.radius (labSigma A.toGaussianGeometry l q l₁ l₂) = √S := by
    rw [← hLamEqLamSubmodule, Real.sqrt_sq (ArithmeticProofFramework.RadialMetricAction.valueNonneg _)]
  have δ0 : 0 ≤ δ := le_trans (by positivity) hδ
  have hx := (massLeLog hA l hq ho h hρ).trans (show _ ≤ √S + 3 * δ by rw [hS]; linarith)
  have hx2 := pow_le_pow_left₀ (ArithmeticProofFramework.RadialMetricAction.valueNonneg _) hx 2
  have powNeZero : ∀ v, S / 3 - √S * δ ≤ ArithmeticProofFramework.RadialMetricAction.conePairing (finiteTypeEqSpec A l q l₁ l₂ ρ v) (labSigma A.toGaussianGeometry l q l₁ l₂) :=
      fun v => by
    have e := ArithmeticProofFramework.RadialMetricAction.matrixLeDist_2 (labSigma A.toGaussianGeometry l q l₁ l₂) (filterInProof_4 A.toGaussianGeometry l q l₁ l₂ v)
      (finiteTypeEqSpec A l q l₁ l₂ ρ v)
    rw [dist_comm, hF, ArithmeticProofFramework.RadialMetricAction.matrixIdentity (labSigma _ _ _ _ _), ArithmeticProofFramework.RadialMetricAction.matrixIdentity (labSigma _ _ _ _ _), (normedFieldEqNorm v).2] at e
    have d := mul_le_mul_of_nonneg_left ((distLeLog_4 (A := A) (by omega) h hρ v).trans hδ) (Real.sqrt_nonneg S)
    have := (abs_le.1 e).2
    linarith
  have sum := (Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => powNeZero v).trans
    (matrixBound_76 (fun v => supportMonomialMatrix ρ _) (labSigma A.toGaussianGeometry l q l₁ l₂))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at sum
  rw [ArithmeticProofFramework.RadialMetricAction.conePairing, hLamEqLamSubmodule] at sum
  have sq := Real.sq_sqrt S0
  nlinarith

theorem distBound_139 (P : Nat.Primes) {y f f' : Fin 3 → A.M.F} {u : A.M.F} {w : Fin 3 → (A.res P).M.F} {δ : ℝ}
    (add : massOnePoint A (fun v => y v ⊞₂ f v) = massOnePoint A y ⊞₂ massOnePoint A f) (hδ : ∀ v, dist (f v) (f' v) ≤ δ)
    (h₁ : ∀ v, dist (A.reduceFiltration P (y v ⊞₂ f v)) (A.reduceFiltration P (y v) ⊞₂ A.reduceFiltration P (f v)) ≤ 1)
    (h₂ : dist (A.reduceFiltration P (massOnePoint A fun v => y v ⊞₂ f v)) (resInProof_9 A P fun v => A.reduceFiltration P (y v ⊞₂ f v)) ≤ 1)
    (h₃ : dist (A.reduceFiltration P (massOnePoint A y ⊞₂ massOnePoint A f)) (A.reduceFiltration P (massOnePoint A y) ⊞₂ A.reduceFiltration P (massOnePoint A f)) ≤ 1)
    (h₄ : dist (A.reduceFiltration P (massOnePoint A y)) (resInProof_9 A P fun v => A.reduceFiltration P (y v)) ≤ 1) :
    dist (resInProof_9 A P fun v => w v ⊞₂ A.reduceFiltration P (f' v)) (resInProof_9 A P w ⊞₂ A.reduceFiltration P u) ≤
      2 * ∑ v, dist (A.reduceFiltration P (y v)) (w v) + (6 + 3 * δ + dist (massOnePoint A f) u) := by
  have red : ∀ a b, dist (A.reduceFiltration P a) (A.reduceFiltration P b) ≤ dist a b := fun a b => by
    simpa using (A.distBound_3 P).dist_le_mul a b
  have evalBoundInProof := fun z z' => (distBound_22 (A.res P).mass P injectiveOnePoint z z' (0 : AlgebraicClosure (ZMod P))).1
  have isOpenMemTarget : ∀ v, dist (w v ⊞₂ A.reduceFiltration P (f' v)) (A.reduceFiltration P (y v ⊞₂ f v)) ≤
      dist (A.reduceFiltration P (y v)) (w v) + δ + 1 := fun v => by
    have b := ArithmeticProofFramework.RadialMetricAction.distBound (w v) (A.reduceFiltration P (f' v)) (A.reduceFiltration P (y v)) (A.reduceFiltration P (f v))
    have := (red (f' v) (f v)).trans (dist_comm (f' v) (f v) ▸ hδ v)
    have := dist_triangle (w v ⊞₂ A.reduceFiltration P (f' v)) (A.reduceFiltration P (y v) ⊞₂ A.reduceFiltration P (f v)) (A.reduceFiltration P (y v ⊞₂ f v))
    rw [dist_comm (w v)] at b
    linarith [h₁ v, dist_comm (A.reduceFiltration P (y v ⊞₂ f v)) (A.reduceFiltration P (y v) ⊞₂ A.reduceFiltration P (f v))]
  have s₁ : dist (resInProof_9 A P fun v => w v ⊞₂ A.reduceFiltration P (f' v)) (resInProof_9 A P fun v => A.reduceFiltration P (y v ⊞₂ f v)) ≤
      ∑ v, dist (w v ⊞₂ A.reduceFiltration P (f' v)) (A.reduceFiltration P (y v ⊞₂ f v)) := evalBoundInProof _ _
  have s₂ : dist (resInProof_9 A P fun v => A.reduceFiltration P (y v)) (resInProof_9 A P w) ≤ ∑ v, dist (A.reduceFiltration P (y v)) (w v) := evalBoundInProof _ _
  have b₂ := ArithmeticProofFramework.RadialMetricAction.distBound (A.reduceFiltration P (massOnePoint A y)) (A.reduceFiltration P (massOnePoint A f)) (resInProof_9 A P w) (A.reduceFiltration P u)
  have t₁ := dist_triangle (A.reduceFiltration P (massOnePoint A y)) (resInProof_9 A P fun v => A.reduceFiltration P (y v)) (resInProof_9 A P w)
  have t₂ := dist_triangle (A.reduceFiltration P (massOnePoint A y ⊞₂ massOnePoint A f)) (A.reduceFiltration P (massOnePoint A y) ⊞₂ A.reduceFiltration P (massOnePoint A f))
    (resInProof_9 A P w ⊞₂ A.reduceFiltration P u)
  have t₃ := dist_triangle (resInProof_9 A P fun v => A.reduceFiltration P (y v ⊞₂ f v)) (A.reduceFiltration P (massOnePoint A fun v => y v ⊞₂ f v))
    (resInProof_9 A P w ⊞₂ A.reduceFiltration P u)
  have t₄ := dist_triangle (resInProof_9 A P fun v => w v ⊞₂ A.reduceFiltration P (f' v)) (resInProof_9 A P fun v => A.reduceFiltration P (y v ⊞₂ f v))
    (resInProof_9 A P w ⊞₂ A.reduceFiltration P u)
  rw [add] at t₃ h₂
  rw [dist_comm] at h₂
  simp only [Fin.sum_univ_three] at s₁ s₂ ⊢
  linarith [isOpenMemTarget 0, isOpenMemTarget 1, isOpenMemTarget 2, red (massOnePoint A f) u]

end ArithmeticProofFramework.Ultralimits
