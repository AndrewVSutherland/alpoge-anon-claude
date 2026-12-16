import P.PureShimuraVarieties.AdicGaloisImages.NoncommRingTwoSmul
import P.PureShimuraVarieties.LieLattices.BallX

set_option autoImplicit false
noncomputable section
namespace PureShimura.L
open Matrix Finset
variable {n : ℕ} {L : LieLattice n}

theorem depInProof_22 {R : Type} [CommRing R] {k u v : Fin n → R} {a b : R} (h : ad L R k *ᵥ u = a • u) (h' : ad L R k *ᵥ v = b • v) :
    ad L R k *ᵥ ad L R u *ᵥ v = (a + b) • ad L R u *ᵥ v := by
  rw [arithmeticEqMvPolynomial, h, h', matrixMapSmulEq, smul_mulVec, mulVec_smul, add_smul]

section
variable {e f k : Fin n → ℝ} (h0 : ad L ℝ e *ᵥ f = k) (h2 : ad L ℝ k *ᵥ f = (2 : ℝ)⁻¹ • f) (c2 : ad L ℝ f ^ 3 = 0)
include h0 h2 c2
theorem monicEqAlgebraMap {v : Fin n → ℝ} {ν : ℝ} (v0 : v ≠ 0) (a : ad L ℝ e *ᵥ v = 0) (b : ad L ℝ k *ᵥ v = ν • v) :
    ∃ z : ℤ, (0 : ℝ) ≤ z ∧ (z : ℝ) ≤ 2 ∧ -4 * ν = z := by
  have t1 := depInProof_22 h2 b
  have t2 := depInProof_22 h2 t1
  have s1 : ad L ℝ e *ᵥ ad L ℝ f *ᵥ v = ν • v := by rw [arithmeticEqMvPolynomial, h0, a, b, mulVec_zero, add_zero]
  have s2 : ad L ℝ e *ᵥ ad L ℝ f *ᵥ ad L ℝ f *ᵥ v = (2⁻¹ + ν + ν) • ad L ℝ f *ᵥ v := by
    rw [arithmeticEqMvPolynomial, h0, s1, t1, mulVec_smul, ← add_smul]
  have s3Impl : ad L ℝ e *ᵥ ad L ℝ f *ᵥ ad L ℝ f *ᵥ ad L ℝ f *ᵥ v =
      (2⁻¹ + (2⁻¹ + ν) + (2⁻¹ + ν + ν)) • ad L ℝ f *ᵥ ad L ℝ f *ᵥ v := by
    rw [arithmeticEqMvPolynomial, h0, s2, t2, mulVec_smul, ← add_smul]
  have z : ad L ℝ f *ᵥ ad L ℝ f *ᵥ ad L ℝ f *ᵥ v = 0 := by
    rw [mulVec_mulVec, mulVec_mulVec, ← pow_three', c2, zero_mulVec]
  have := congrArg (fun u => ad L ℝ e *ᵥ ad L ℝ e *ᵥ u) s3Impl
  simp only [z, mulVec_zero, mulVec_smul, s2, s1] at this
  rcases smul_eq_zero.1 this.symm with h | h
  · exact ⟨2, by norm_num, by norm_num, by push_cast; linarith⟩
  rcases smul_eq_zero.1 h with h | h
  · exact ⟨1, by norm_num, by norm_num, by push_cast; linarith⟩
  · exact ⟨0, by norm_num, by norm_num, by rw [(smul_eq_zero.1 h).resolve_right v0]; simp⟩
theorem impRightDepLe (h1 : ad L ℝ k *ᵥ e = -(2 : ℝ)⁻¹ • e) (c1 : ad L ℝ e ^ 3 = 0) {x : Fin n → ℝ} {m : ℝ} (x0 : x ≠ 0)
    (b : ad L ℝ k *ᵥ x = (-m / 4) • x) : m ≤ 2 ∧ (∃ z : ℤ, m = z) ∧ (m < 0 → ad L ℝ e *ᵥ x ≠ 0) := by
  by_cases a1 : ad L ℝ e *ᵥ x = 0
  · obtain ⟨z, z0, z2Impl, h⟩ := monicEqAlgebraMap h0 h2 c2 x0 a1 b
    exact ⟨by linarith, ⟨z, by linarith⟩, fun _ _ => by linarith⟩
  refine And.imp_right (fun h => ⟨h, fun _ => a1⟩) ?_
  by_cases a2 : ad L ℝ e *ᵥ ad L ℝ e *ᵥ x = 0
  · obtain ⟨z, z0, z2Impl, h⟩ := monicEqAlgebraMap h0 h2 c2 a1 a2 (depInProof_22 h1 b)
    exact ⟨by linarith, z - 2, by push_cast; linarith⟩
  · obtain ⟨z, z0, z2Impl, h⟩ := monicEqAlgebraMap h0 h2 c2 a2 (by rw [mulVec_mulVec, mulVec_mulVec, ← pow_three', c1, zero_mulVec])
      (depInProof_22 h1 (depInProof_22 h1 b))
    exact ⟨by linarith, z - 4, by push_cast; linarith⟩
end

theorem sumIdentity_409 {ι : Type} [Fintype ι] {u w : ι → Fin n → ℝ} (h : ∀ i j, i ≠ j → ad L ℝ (u i) *ᵥ w j = 0) :
    ad L ℝ (∑ i, u i) *ᵥ ∑ j, w j = ∑ i, ad L ℝ (u i) *ᵥ w i := by
  rw [sumIdentity_2, sum_mulVec]
  refine sum_congr rfl fun i _ => ?_
  rw [mulVec_sum]
  exact sum_eq_single i (fun j _ m => h i j m.symm) fun m => (m (mem_univ i)).elim
theorem colIdentityEqMul_2 {u w z : Fin n → ℝ} (h : ad L ℝ u *ᵥ z = 0) (h' : ad L ℝ w *ᵥ z = 0) : ad L ℝ (ad L ℝ u *ᵥ w) *ᵥ z = 0 := by
  have := arithmeticEqMvPolynomial (L := L) u w z
  rwa [h, h', mulVec_zero, mulVec_zero, add_zero, eq_comm] at this

theorem connectedComponentInSubsetMatrix : N.ColIdentityCondition := by
  classical
  intro D ι _ e y hy o m x x0 hm
  have isUnitComap : ad D.L ℝ y ^ 3 = -ad D.L ℝ y := (connectedComponentIn_subset _ _ hy).1
  have hθ : MvPolynomialIsHomogeneousCondition D.L (N.polynomialMvPolynomial D y) := matrixInProof_71 isUnitComap
  have sq : ∀ v, N.polynomialMvPolynomial D y *ᵥ N.polynomialMvPolynomial D y *ᵥ v = v := fun v => by
    rw [mulVec_mulVec, show N.polynomialMvPolynomial D y * N.polynomialMvPolynomial D y = 1 from matrixEqOne_6 isUnitComap, one_mulVec]
  obtain ⟨oneMemPow, -, oneBound, mulBoundInProof_4⟩ := o
  simp only [N.colIdentity] at oneMemPow oneBound hm
  generalize N.polynomialMvPolynomial D y = θ at *
  have rangeIdentity_3 : ∀ i j, ad D.L ℝ (θ *ᵥ e i) *ᵥ θ *ᵥ e j = 0 := fun i j => by rw [← hθ.colIdentity, (oneMemPow i j).1, mulVec_zero]
  have ringHomEqMatrix : ∀ i j, i ≠ j → ad D.L ℝ (θ *ᵥ e i) *ᵥ e j = 0 := fun i j h => by rw [mulVecDotProductEq, (oneMemPow j i).2 h.symm, neg_zero]
  have kf' : ∀ i, ad D.L ℝ (ad D.L ℝ (θ *ᵥ e i) *ᵥ e i) *ᵥ θ *ᵥ e i = -(2 : ℝ)⁻¹ • θ *ᵥ e i := fun i => by
    rw [← mulVec_smul, ← oneBound, hθ.colIdentity, hθ.colIdentity, sq]
  have valuationSubringInProof_2 : ∀ u w z : Fin D.n → ℝ, ad D.L ℝ (ad D.L ℝ u *ᵥ w) *ᵥ z = -(ad D.L ℝ (ad D.L ℝ w *ᵥ u) *ᵥ z) := fun u w z => by
    rw [mulVecDotProductEq u w, matrixMapNegEq, neg_mulVec]
  have kf : ∀ i, ad D.L ℝ (ad D.L ℝ (e i) *ᵥ θ *ᵥ e i) *ᵥ θ *ᵥ e i = (2 : ℝ)⁻¹ • θ *ᵥ e i := fun i => by
    rw [valuationSubringInProof_2, kf', neg_smul, neg_neg]
  have hKfInProof : ∀ i, ad D.L ℝ (ad D.L ℝ (θ *ᵥ e i) *ᵥ e i) *ᵥ e i = (2 : ℝ)⁻¹ • e i := fun i => by
    rw [valuationSubringInProof_2, oneBound, neg_smul, neg_neg]
  have cardBound_4 : ∀ i, ad D.L ℝ (ad D.L ℝ (e i) *ᵥ θ *ᵥ e i) *ᵥ x = (-m i / 4) • x := fun i => by
    have := hm i
    rw [matrixMapSmulEq, smul_mulVec] at this
    linear_combination (norm := module) (-(4 : ℝ)⁻¹) • this
  refine ⟨?_, fun i => (impRightDepLe rfl (kf i) (by simpa only [sum_empty, sum_singleton, zero_add] using mulBoundInProof_4 ∅ {i} (by simp))
    (oneBound i) (by simpa only [sum_empty, sum_singleton, add_zero] using mulBoundInProof_4 {i} ∅ (by simp)) x0 (cardBound_4 i)).2⟩
  let u : ι → Fin D.n → ℝ := fun i => if 0 ≤ m i then e i else θ *ᵥ e i
  let w : ι → Fin D.n → ℝ := fun i => if 0 ≤ m i then θ *ᵥ e i else e i
  have z : ∀ i j, i ≠ j → (ad D.L ℝ (u i) *ᵥ u j = 0 ∧ ad D.L ℝ (w i) *ᵥ u j = 0) ∧
      ad D.L ℝ (u i) *ᵥ w j = 0 ∧ ad D.L ℝ (w i) *ᵥ w j = 0 := fun i j h => by
    simp only [u, w]
    split_ifs <;> simp only [(oneMemPow i j).1, (oneMemPow i j).2 h, rangeIdentity_3 i j, ringHomEqMatrix i j h, and_self]
  have d := disjoint_filter_filter_not univ univ fun i => 0 ≤ m i
  refine (impRightDepLe (e := ∑ i, u i) (f := ∑ i, w i) (sumIdentity_409 fun i j h => (z i j h).2.1) ?_ ?_ ?_ ?_ x0 ?_).1
  · rw [sumIdentity_409 fun i j h => colIdentityEqMul_2 (z i j h).2.1 (z i j h).2.2, smul_sum]
    refine sum_congr rfl fun i _ => ?_
    simp only [u, w]
    split_ifs
    exacts [kf i, hKfInProof i]
  · rw [sum_ite, add_comm]; exact mulBoundInProof_4 _ _ d.symm
  · rw [sumIdentity_409 fun i j h => colIdentityEqMul_2 (z i j h).1.1 (z i j h).1.2, smul_sum]
    refine sum_congr rfl fun i _ => ?_
    simp only [u, w]
    split_ifs
    exacts [oneBound i, kf' i]
  · rw [sum_ite]; exact mulBoundInProof_4 _ _ d
  · rw [sumIdentity_2, sum_mulVec, ← sum_neg_distrib, sum_div, sum_smul]
    refine sum_congr rfl fun i _ => ?_
    simp only [u, w]
    split_ifs with h
    · rw [abs_of_nonneg h, cardBound_4]
    · rw [abs_of_neg (not_le.1 h), valuationSubringInProof_2, cardBound_4, ← neg_smul, neg_div 4 (-m i)]

end PureShimura.L
