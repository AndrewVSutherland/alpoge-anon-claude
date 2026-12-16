import P.AbcPolynomialMethod.SubspaceTheoremHeights.FinitePlaceMult
section

noncomputable section
namespace ExplicitBounds.SubspaceTheorem
open Arithmetic Arithmetic.Roth Arithmetic.Roth.Subspace
open _root_.NumberField Matrix

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem logIdentity_73 (v : FinitePlace K) {y : K} (hy : y ≠ 0) (hyi : IsIntegral ℤ y) :
    (logInProof_38 v y : ℝ) * Real.log (idealAbsNorm_2 v) = -Real.log (v y) := by
  have hx : (⟨y, hyi⟩ : 𝓞 K) ≠ 0 := fun h => hy (by
    have h1 : y = ((0 : 𝓞 K) : K) := congrArg (fun z : 𝓞 K => (z : K)) h
    simpa using h1)
  obtain ⟨m, he⟩ : ∃ m : ℕ, v y * idealAbsNorm_2 v ^ m = 1 := ⟨_, by
    have h := FinitePlace.apply_mul_absNorm_pow_eq_one v hx
    push_cast at h
    exact h⟩
  have hN : 0 < Real.log (idealAbsNorm_2 v) := Real.log_pos (by linarith [idealAbsNormLe v])
  have inlInr : 0 < idealAbsNorm_2 v := by linarith [idealAbsNormLe v]
  have hValuationEqZeroLtIff_3 : 0 < v y := FinitePlace.pos_iff.mpr hy
  have hvImpl : Real.log (v y) = -((m : ℝ) * Real.log (idealAbsNorm_2 v)) := by
    have h1 := congrArg Real.log he
    rw [Real.log_mul hValuationEqZeroLtIff_3.ne' (pow_pos inlInr m).ne', Real.log_pow, Real.log_one] at h1
    linarith
  have hk : logInProof_38 v y = m := by
    unfold logInProof_38
    rw [hvImpl, neg_neg, mul_div_cancel_right₀ _ hN.ne']
    exact Nat.floor_natCast m
  rw [hk, hvImpl, neg_neg]

theorem infMatrixLeLog_2 {R : ℕ} (L L' : Fin R → Fin n → K) (m : Fin R → ℕ)
    (hL' : ∀ r j, L' r j = (m r : K) * L r j) (isIntegralInProof_190 : ∀ r j, IsIntegral ℤ (L' r j))
    (T : Finset (FinitePlace K))
    (infinitePlaceInProof_42 : InfinitePlace K → Fin n → Fin R) (submoduleZMod_2 : FinitePlace K → Fin n → Fin R) {x : Fin n → K}
    (hx : x ≠ 0) (hxi : ∀ j, IsIntegral ℤ (x j)) (hm : ∀ r, 0 < m r) {c : ℝ}
    (hc : ∀ r, Real.log (m r) ≤ c) (hI : ∀ w i, L (infinitePlaceInProof_42 w i) ⬝ᵥ x ≠ 0)
    (hT : ∀ v ∈ T, ∀ i, L (submoduleZMod_2 v i) ⬝ᵥ x ≠ 0) :
    infinitePlaceMult_3 (EvenAevalIdentityValuationData.infMatrix L' T infinitePlaceInProof_42 submoduleZMod_2) (fun v i => logInProof_38 v (L' (submoduleZMod_2 v i) ⬝ᵥ x))
        (fun (w : InfinitePlace K) i => Real.log (w (L' (infinitePlaceInProof_42 w i) ⬝ᵥ x))) ≤
      Real.log (lhs L T infinitePlaceInProof_42 submoduleZMod_2 x) + n * ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (infiniteNorm w x) +
        n * Module.finrank ℚ K * c := by
  have hAddBound_16 : ∀ v : FinitePlace K, 0 < finiteNorm v x := fun v => finiteNormPos v hx
  have hFiniteNormIdentity : ∀ v : FinitePlace K, finiteNorm v x ≤ 1 := fun v =>
    Real.iSup_le (fun j => oneBound_89 v (hxi j)) zero_le_one
  have hMinpolyIdentity : ∀ r, (m r : K) ≠ 0 := fun r => by exact_mod_cast (hm r).ne'
  have hElim : ∀ r, L' r ⬝ᵥ x = (m r : K) * (L r ⬝ᵥ x) := by
    intro r
    simp only [dotProduct, hL', Finset.mul_sum, mul_assoc]
  have finrankEqSubmodule : ∀ w : InfinitePlace K, (w.mult : ℝ) * ∑ i, Real.log (w (L' (infinitePlaceInProof_42 w i) ⬝ᵥ x)) ≤
      (w.mult : ℝ) * ∑ i, (Real.log (w (L (infinitePlaceInProof_42 w i) ⬝ᵥ x)) - Real.log (infiniteNorm w x)) +
        (w.mult : ℝ) * (n * (Real.log (infiniteNorm w x) + c)) := by
    intro w
    have h1 : ∑ i, Real.log (w (L' (infinitePlaceInProof_42 w i) ⬝ᵥ x)) ≤
        ∑ i, ((Real.log (w (L (infinitePlaceInProof_42 w i) ⬝ᵥ x)) - Real.log (infiniteNorm w x)) +
          (Real.log (infiniteNorm w x) + c)) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hm0 : (0 : ℝ) < m (infinitePlaceInProof_42 w i) := by exact_mod_cast hm _
      rw [hElim, map_mul, mIdentity_4,
        Real.log_mul hm0.ne' (InfinitePlace.pos_iff.mpr (hI w i)).ne']
      linarith [hc (infinitePlaceInProof_42 w i)]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at h1
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
  have idealSpan : ∀ v ∈ T, -∑ i, (logInProof_38 v (L' (submoduleZMod_2 v i) ⬝ᵥ x) : ℝ) * Real.log (idealAbsNorm_2 v) ≤
      ∑ i, (Real.log (v (L (submoduleZMod_2 v i) ⬝ᵥ x)) - Real.log (finiteNorm v x)) := by
    intro v hvImpl
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have hy : 0 < v (L (submoduleZMod_2 v i) ⬝ᵥ x) := FinitePlace.pos_iff.mpr (hT v hvImpl i)
    have hy0 : L' (submoduleZMod_2 v i) ⬝ᵥ x ≠ 0 := by
      rw [hElim]
      exact mul_ne_zero (hMinpolyIdentity _) (hT v hvImpl i)
    have hy' : 0 < v (L' (submoduleZMod_2 v i) ⬝ᵥ x) := FinitePlace.pos_iff.mpr hy0
    have hle : v (L' (submoduleZMod_2 v i) ⬝ᵥ x) ≤ v (L (submoduleZMod_2 v i) ⬝ᵥ x) := by
      rw [hElim, map_mul]
      exact mul_le_of_le_one_left (apply_nonneg v _)
        (oneBound_89 v (isIntegralInProof_35 _))
    have h2 := logIdentity_73 v hy0 (isIntegralInProof_40 (fun j => isIntegralInProof_190 _ j) hxi)
    have h3 := Real.log_le_log hy' hle
    have h4 := Real.log_nonpos (hAddBound_16 v).le (hFiniteNormIdentity v)
    linarith
  have equivPerm := Finset.sum_le_sum fun w (_ : w ∈ Finset.univ) => finrankEqSubmodule w
  have mvPolynomialInProof_9 := Finset.sum_le_sum idealSpan
  rw [Finset.sum_add_distrib] at equivPerm
  rw [Finset.sum_neg_distrib] at mvPolynomialInProof_9
  have e1 : ∑ w : InfinitePlace K, (w.mult : ℝ) * (n * (Real.log (infiniteNorm w x) + c)) =
      n * ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (infiniteNorm w x) +
        n * Module.finrank ℚ K * c := by
    have e2 : ∀ w : InfinitePlace K, (w.mult : ℝ) * (n * (Real.log (infiniteNorm w x) + c)) =
        n * ((w.mult : ℝ) * Real.log (infiniteNorm w x)) + n * c * (w.mult : ℝ) := fun w => by ring
    rw [Finset.sum_congr rfl fun w _ => e2 w, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, ← Nat.cast_sum, InfinitePlace.sum_mult_eq]
    ring
  have e4 := logEqInfinitePlace L T infinitePlaceInProof_42 submoduleZMod_2 hx hI hT
  simp only [infinitePlaceMult_3, EvenAevalIdentityValuationData.infMatrix]
  rw [e1] at equivPerm
  linarith

end ExplicitBounds.SubspaceTheorem
