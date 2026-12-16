import P.MixedShimuraVarieties.MixedLieSubalgebras.Restrict

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties
open Matrix Complex SiegelModularVarieties Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial

namespace N
theorem differentialEqAevalAeval {κ : Type} [Fintype κ] {x : ℂ → κ → ℂ} {y : κ → ℂ} (h : ∀ k, HasDerivAt (x · k) (y k) 0) (P : MvPolynomial κ ℂ) :
    HasDerivAt (fun t => eval (x t) P) (∑ k, eval (x 0) (pderiv k P) * y k) 0 := by
  classical
  induction P using MvPolynomial.induction_on with
  | C c => simpa using hasDerivAt_const (0 : ℂ) c
  | add p q hp hq => simpa [add_mul, Finset.sum_add_distrib] using hp.fun_add hq
  | mul_X p i hp =>
    convert hp.fun_mul (h i) using 1
    · simp
    · simp [pderiv_X, Pi.single_apply, add_mul, Finset.sum_add_distrib, apply_ite, Finset.sum_mul, add_comm, mul_comm,
        mul_left_comm, Finset.mul_sum, mul_add]
theorem submoduleIdentity_23 {V W W' ι : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W']
    {f : V → W} (hf : IsLinearMap ℂ f) (ψ : W →ₗ[ℂ] W') (hψ : Function.Injective ψ) (H : ι → V) :
    (Submodule.span ℂ (f '' Submodule.span ℂ (Set.range H))).map ψ = Submodule.span ℂ (Set.range fun k => ψ (f (H k))) ∧
      Module.finrank ℂ (Submodule.span ℂ (f '' Submodule.span ℂ (Set.range H))) = (Set.range fun k => ψ (f (H k))).finrank ℂ := by
  refine (and_iff_left_of_imp fun e => ?_).2 ?_
  · rw [Set.finrank, ← e]
    exact (Submodule.equivMapOfInjective ψ hψ _).finrank_eq
  · rw [show f = hf.mk' f from rfl, Submodule.span_image, Submodule.span_eq, Submodule.map_span, Submodule.map_span,
      ← Set.range_comp, ← Set.range_comp]
    rfl
def existsMvPolynomialIdeal {n : ℕ} {K : Type} (d : K × idealMvPowerSeries_2 n × idealMvPowerSeries_2 n → ℂ) : Submodule ℂ (matrixSymplecticGroup n ℂ) :=
  Submodule.span ℂ (Set.range fun k => Matrix.of fun i j => d (k, i, j))
theorem valuationLePow_3 (k : ConjData) (n μ μ' : ℕ) (K : Type) [Fintype K] : ∃ (L : Type) (_ : Fintype L)
    (R : L → MvPolynomial ((K × idealMvPowerSeries_2 n × idealMvPowerSeries_2 n) ⊕ AlgebraicNumbersCondition n) ℂ), ∀ d T,
    ((∀ l, eval (Sum.elim d (padicIntIffValuation T)) (R l) = 0) ↔ bMemV (existsMvPolynomialIdeal d) T ≤ μ ∧ rNeDistBound (existsMvPolynomialIdeal d) T ≤ μ') ∧ (bMemV (existsMvPolynomialIdeal d) T = μ → ∀ Δ,
      (∀ l, deriv (fun e : ℂ => eval (Sum.elim d (padicIntIffValuation (T + e • Δ))) (R l)) 0 = 0) → ∀ Y ∈ existsMvPolynomialIdeal d, matrixInProof_36 T * Y * matrixInProof_37 T = 0 →
        (matrixInProof_36 Δ - matrixInProof_36 0) * Y * matrixInProof_37 T + matrixInProof_36 T * Y * (matrixInProof_37 Δ - matrixInProof_37 0) ∈
          Submodule.span ℂ ((fun A : matrixSymplecticGroup n ℂ => matrixInProof_36 T * A * matrixInProof_37 T) '' existsMvPolynomialIdeal d)) := by
  obtain ⟨n₀, P₀, h₀⟩ := k.conjInProof_59 K (AlgebraicNumbersCondition n) μ
  obtain ⟨n₁, P₁, h₁⟩ := k.conjInProof_59 K (Fin n × idealMvPowerSeries_2 n ⊕ idealMvPowerSeries_2 n × Fin n) μ'
  obtain ⟨L', R', H', e⟩ : ∃ (L' : Matrix (Fin n) (idealMvPowerSeries_2 n) _) (R' : Matrix (idealMvPowerSeries_2 n) (Fin n) _) (H' : K → matrixSymplecticGroup n _), ∀ d T,
      L'.map (eval (Sum.elim d (padicIntIffValuation T))) = matrixInProof_36 T ∧ R'.map (eval (Sum.elim d (padicIntIffValuation T))) = matrixInProof_37 T ∧
        ∀ k, (H' k).map (eval (Sum.elim d (padicIntIffValuation T))) = Matrix.of fun i j => d (k, i, j) :=
    ⟨fromCols 1 (Matrix.of fun i j => -X (.inr (i, j))), fromRows (Matrix.of fun i j => X (.inr (i, j))) 1,
      fun k => Matrix.of fun i j => X (.inl (k, i, j)), fun d T => ⟨by
        ext i (j | j) <;> simp [matrixInProof_36, padicIntIffValuation, one_apply, apply_ite (eval _)], by
        ext (i | i) j <;> simp [matrixInProof_37, padicIntIffValuation, one_apply, apply_ite (eval _)], fun k => by ext; simp⟩⟩
  let matrixInProof_953 : Pt n →ₗ[ℂ] AlgebraicNumbersCondition n → ℂ := ⟨⟨padicIntIffValuation, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  let ψ₁ : Matrix (Fin n) (idealMvPowerSeries_2 n) ℂ × Matrix (idealMvPowerSeries_2 n) (Fin n) ℂ →ₗ[ℂ] Fin n × idealMvPowerSeries_2 n ⊕ idealMvPowerSeries_2 n × Fin n → ℂ :=
    ⟨⟨fun A => Sum.elim (fun e => A.1 e.1 e.2) fun e => A.2 e.1 e.2, fun _ _ => funext (Sum.rec (fun _ => rfl) fun _ => rfl)⟩,
      fun _ _ => funext (Sum.rec (fun _ => rfl) fun _ => rfl)⟩
  have i0 : Function.Injective matrixInProof_953 := fun _ _ h => Matrix.ext fun i j => congrFun h (i, j)
  have e0 : ∀ d T l, eval (Sum.elim d (padicIntIffValuation T)) (bind₁ (fun p => (L' * H' p.1 * R') p.2.1 p.2.2) (P₀ l)) =
      eval (fun p => matrixInProof_953 (matrixInProof_36 T * (Matrix.of fun i j => d (p.1, i, j)) * matrixInProof_37 T) p.2) (P₀ l) := fun d T l => by
    rw [evalIdentity_8]
    simp only [← (e d T).1, ← (e d T).2.1, ← (e d T).2.2, ← Matrix.map_mul]
    rfl
  refine ⟨_, inferInstance, Sum.elim (fun l => bind₁ (fun p => (L' * H' p.1 * R') p.2.1 p.2.2) (P₀ l)) fun l => bind₁ (fun p =>
    p.2.elim (fun q => (L' * H' p.1) q.1 q.2) fun q => (H' p.1 * R') q.1 q.2) (P₁ l), fun d T => ?_⟩
  obtain ⟨r1, r2⟩ := submoduleIdentity_23 (f := fun A : matrixSymplecticGroup n ℂ => matrixInProof_36 T * A * matrixInProof_37 T) ⟨by simp [Matrix.mul_add, Matrix.add_mul], by simp⟩ matrixInProof_953 i0
    fun k => Matrix.of fun i j => d (k, i, j)
  obtain ⟨-, addBound⟩ := submoduleIdentity_23 (f := fun A : matrixSymplecticGroup n ℂ => (matrixInProof_36 T * A, A * matrixInProof_37 T)) ⟨by simp [Matrix.mul_add, Matrix.add_mul], by simp⟩ ψ₁
    (fun _ _ h => Prod.ext (Matrix.ext fun i j => congrFun h (.inl (i, j))) (Matrix.ext fun i j => congrFun h (.inr (i, j))))
    fun k => Matrix.of fun i j => d (k, i, j)
  rw [bMemV, rNeDistBound, existsMvPolynomialIdeal, r2, addBound, ← (h₀ _).1, ← (h₁ _).1, Sum.forall]
  refine ⟨and_congr (forall_congr' fun l => Eq.congr_left (e0 d T l)) (forall_congr' fun l => Eq.congr_left ?_),
    fun h Δ h' Y hY h0 => ?_⟩
  · rw [Sum.elim_inr, evalIdentity_8]
    simp only [← (e d T).1, ← (e d T).2.1, ← (e d T).2.2, ← Matrix.map_mul]
    exact congrArg (eval · _) (funext fun ⟨_, q⟩ => by cases q <;> rfl)
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hY
  have oneMemPow : ∀ t : ℂ, matrixInProof_36 (T + t • Δ) = matrixInProof_36 T + t • (matrixInProof_36 Δ - matrixInProof_36 0) := fun t => by ext i (j | j) <;> simp [matrixInProof_36, add_comm]
  have powBoundInProof : ∀ t : ℂ, matrixInProof_37 (T + t • Δ) = matrixInProof_37 T + t • (matrixInProof_37 Δ - matrixInProof_37 0) := fun t => by ext (i | i) j <;> simp [matrixInProof_37]
  replace h' := fun l => h' (.inl l)
  simp only [Sum.elim_inl, e0, oneMemPow, powBoundInProof] at h'
  generalize matrixInProof_36 Δ - matrixInProof_36 0 = A, matrixInProof_37 Δ - matrixInProof_37 0 = B, matrixInProof_36 T = A₀, matrixInProof_37 T = B₀ at *
  have natDegreeBound : ∀ (H : matrixSymplecticGroup n ℂ) p, HasDerivAt (fun t : ℂ => matrixInProof_953 ((A₀ + t • A) * H * (B₀ + t • B)) p)
      (matrixInProof_953 (A * H * B₀ + A₀ * H * B) p) 0 := fun H p => by
    convert (((hasDerivAt_id' (0 : ℂ)).mul_const (matrixInProof_953 (A * H * B₀ + A₀ * H * B) p)).fun_add (((hasDerivAt_id' (0 : ℂ)).fun_mul
      (hasDerivAt_id' (0 : ℂ))).mul_const (matrixInProof_953 (A * H * B) p))).const_add (matrixInProof_953 (A₀ * H * B₀) p) using 1
    · funext t
      simp [Matrix.add_mul, Matrix.mul_add]
      ring
    · simp
  obtain ⟨_, a1, a2⟩ := r1.ge ((h₀ _).2 h (fun k => matrixInProof_953 (A * (Matrix.of fun i j => d (k, i, j)) * B₀ +
    A₀ * (Matrix.of fun i j => d (k, i, j)) * B)) (fun l => by
      simpa only [zero_smul, add_zero] using (differentialEqAevalAeval (fun p : K × AlgebraicNumbersCondition n => natDegreeBound _ p.2) (P₀ l)).deriv.symm.trans (h' l)) a (by
        simpa only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, map_sum, map_smul, map_zero]
          using congrArg matrixInProof_953 h0))
  refine (congrArg (· ∈ _) (i0 (a2.trans ?_))).mp a1
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, map_sum, map_smul, map_add, smul_add,
    Finset.sum_add_distrib]
end N
end OptimalSubvarieties
