import P.ArithmeticHyperbolicity.ModelsAndBlowups.ExistsCommutingDualDerivations

noncomputable section

open Arithmetic.V.SchemeSetting

namespace Arithmetic.Hyperbolic.TprodPiTensorProductTheory

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ}

theorem exteriorPowerEqDet_2 {V : Type} [AddCommGroup V] [Module K V] (b : Module.Basis (Fin n) K V)
    (v : Fin n → V) : exteriorPower.ιMulti K n v = b.det v • exteriorPower.ιMulti K n b := by
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff K]
  intro φ
  have h := congrArg (fun f => f v)
    (AlternatingMap.eq_smul_basis_det b (φ.compAlternatingMap (exteriorPower.ιMulti K n)))
  simp only [AlternatingMap.smul_apply, LinearMap.compAlternatingMap_apply, smul_eq_mul] at h
  rw [map_sub, map_smul, h, smul_eq_mul, mul_comm, sub_self]

theorem detIdentity_33 {N : ℕ} (x : Fin N → K) (D : Fin n → Derivation k K K) (b : Fin N)
    (hb : x b ≠ 0) (α : Fin (n + 1) → Fin N) :
    adjugateEqPerm (consInProof x D) α = x b ^ (n + 1) * adjugateEqPerm (consInProof (fun i => x i / x b) D) α := by
  obtain ⟨y, hy⟩ : ∃ y : Fin N → K, y = fun i => x i / x b := ⟨_, rfl⟩
  rw [← hy]
  have hxy : ∀ i, x i = x b * y i := fun i => by rw [hy, mul_div_cancel₀ _ hb]
  let L : Matrix (Fin (n + 1)) (Fin (n + 1)) K := Matrix.of fun a c =>
    Fin.cases (Fin.cases (x b) (fun _ => 0) c)
      (fun j => Fin.cases (D j (x b)) (fun c' => if j = c' then x b else 0) c) a
  have hmul : (Matrix.of fun a c => consInProof x D a (α c)) =
      L * Matrix.of fun a c => consInProof y D a (α c) := by
    ext a c
    refine Fin.cases ?_ (fun j => ?_) a
    · simp [L, Matrix.mul_apply, Fin.sum_univ_succ, consInProof, ← hxy]
    · simp only [L, Matrix.mul_apply, Fin.sum_univ_succ, consInProof, Matrix.of_apply,
        Fin.cases_zero, Fin.cases_succ, Fin.cons_zero, Fin.cons_succ, ite_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      rw [hxy (α c), Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      ring
  have hL : L.det = x b ^ (n + 1) := by
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
    have hsub : L.submatrix Fin.succ Fin.succ = Matrix.diagonal fun _ => x b := by
      ext i j
      simp [L, Matrix.diagonal_apply]
    simp only [Fin.succAbove_zero, hsub, Matrix.det_diagonal, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    simp [L, pow_succ, mul_comm]
  rw [adjugateEqPerm, adjugateEqPerm, hmul, Matrix.det_mul, hL]

variable [CharZero k] {ξ : Fin n → K} {D : Fin n → Derivation k K K}

theorem wedgeDEqMatrix_2 (hξ : IsTranscendenceBasis k ξ)
    (hD : ∀ i j, D j (ξ i) = if i = j then 1 else 0)
    (z : Fin n → K) : wedgeD k n z = (Matrix.of fun i j => D i (z j)).det • wedgeD k n ξ := by
  obtain ⟨b, hb⟩ := kaehlerDifferentialIdentity hξ
  have hKaehlerDifferentialIdentity_4 : (fun i => KaehlerDifferential.D k K (ξ i)) = ⇑b := funext fun i => (hb i).symm
  unfold wedgeD
  rw [exteriorPowerEqDet_2 b (fun i => KaehlerDifferential.D k K (z i)), hKaehlerDifferentialIdentity_4, Module.Basis.det_apply]
  congr 2
  ext i j
  rw [Module.Basis.toMatrix_apply, kaehlerDifferentialIdentity_4 hξ hD]
  simp only [← hb, Module.Basis.repr_sum_self, Matrix.of_apply]

theorem piTensorProductNeZero (hξ : IsTranscendenceBasis k ξ) (m : ℕ) :
    (PiTensorProduct.tprod K fun _ : Fin m => wedgeD k n ξ : PluriForm k K n m) ≠ 0 := by
  obtain ⟨b, hb⟩ := kaehlerDifferentialIdentity hξ
  have hKaehlerDifferentialIdentity_4 : (fun i => KaehlerDifferential.D k K (ξ i)) = ⇑b := funext fun i => (hb i).symm
  let φ : ⋀[K]^n (Ω[K⁄k]) →ₗ[K] K := exteriorPower.alternatingMapLinearEquiv b.det
  have hφ : φ (wedgeD k n ξ) = 1 := by
    simp only [φ, wedgeD, hKaehlerDifferentialIdentity_4, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,
      Module.Basis.det_self]
  let ψ := PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra K (Fin m) K).compLinearMap fun _ => φ)
  intro h
  have h1 := congrArg ψ h
  simp only [ψ, PiTensorProduct.lift.tprod, MultilinearMap.compLinearMap_apply,
    MultilinearMap.mkPiAlgebra_apply, hφ, Finset.prod_const_one, map_zero] at h1
  exact one_ne_zero h1

theorem wedgeDIdentity (hξ : IsTranscendenceBasis k ξ)
    (hD : ∀ i j, D j (ξ i) = if i = j then 1 else 0)
    {N : ℕ} (y : Fin N → K) (α : Fin (n + 1) → Fin N) :
    adjugateEqPerm (consInProof y D) α • wedgeD k n ξ = ∑ c : Fin (n + 1),
      ((-1) ^ (c : ℕ) * y (α c)) • wedgeD k n (fun i => y (α (c.succAbove i))) := by
  rw [adjugateEqPerm, Matrix.det_succ_row_zero, Finset.sum_smul]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [wedgeDEqMatrix_2 hξ hD (fun i => y (α (c.succAbove i))), smul_smul]
  congr 2

end Arithmetic.Hyperbolic.TprodPiTensorProductTheory
