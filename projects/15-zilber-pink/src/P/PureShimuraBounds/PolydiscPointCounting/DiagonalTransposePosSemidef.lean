import P.PureShimuraBounds.PolydiscPointCounting.RelativeForm
import P.PureShimuraBounds.PolydiscPointCounting.ContainsSpecialLinear
import P.SiegelSubdomainBounds.SiegelReductionTheory.ToRIsCompact
import P.PureShimuraVarieties.HermitianSymmetricDomains.SemiconjByMulVecMulVec
import P.PureShimuraVarieties.HermitianSymmetricDomains.SummableGtExp

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.PolydiscPointCounting.AntitoneLtAckRightTheory
open PureShimura PureShimura.Dt PureShimura.L Matrix Finset
open Complex (I ofReal)
variable {n a X k k' : ℕ}

theorem addIdentity_15 (j k x : ℕ) : iteratedTower (j + k) x = iteratedTower j (iteratedTower k x) := by
  induction j with
  | zero => rw [zero_add]; rfl
  | succ j ih => rw [Nat.succ_add, iteratedTower, ih, iteratedTower]
theorem recPowLePowRightLe (k : ℕ) {a b : ℕ} (l : a ≤ b) : iteratedTower k a ≤ iteratedTower k b := k.rec l fun _ => Nat.pow_le_pow_right two_pos
theorem xBound (k x : ℕ) : x ≤ iteratedTower k x := k.rec le_rfl fun _ h => h.trans Nat.lt_two_pow_self.le
theorem powBoundInProof_23 (b : ContainsSpecialLinearImpl X) : X ^ 8 ≤ 2 ^ X := by
  have h := @Nat.lt_two_pow_self (X / 16)
  refine (Nat.pow_le_pow_left (show X ≤ 2 ^ (X / 16) * 2 ^ (X / 16) from ?_) 8).trans ?_
  · generalize 2 ^ (X / 16) = y at h
    unfold ContainsSpecialLinearImpl at b
    exact le_trans (by omega : X ≤ 16 * y) (Nat.mul_le_mul_right _ (by omega))
  · rw [← pow_add, ← pow_mul]
    exact Nat.pow_le_pow_right two_pos (by omega)
theorem mulIdentity_5 (b : ContainsSpecialLinearImpl X) (h : k ≤ k') : X ^ k ≤ X ^ k' := Nat.pow_le_pow_right (lt_of_lt_of_le (by decide) b) h
theorem subInProof_7 (b : ContainsSpecialLinearImpl X) (h : k ≤ 9 * X ^ 2) : (X : ℝ) ^ k ≤ iteratedTower 2 X := by
  have : X * k ≤ 2 ^ X := le_trans (le_trans (Nat.mul_le_mul_left X (h.trans (Nat.mul_le_mul_right _ (le_trans (by decide) b))))
    ((show _ = X ^ 4 by ring).trans_le (mulIdentity_5 b (by decide)))) (powBoundInProof_23 b)
  exact_mod_cast ((Nat.pow_le_pow_left Nat.lt_two_pow_self.le k).trans_eq (pow_mul ..).symm).trans (Nat.pow_le_pow_right two_pos this)
theorem ackBound_17 (h : k ≤ 7 * X) : iteratedTower k X ≤ ack 6 X := by
  have t : ∀ k, iteratedTower k X ≤ ack 4 (X + k) := fun k => by
    induction k with
    | zero => exact (lt_ack_right 4 X).le
    | succ k ih =>
      rw [← add_assoc, show 4 = 3 + 1 from rfl, ack_succ_succ, ack_three, iteratedTower, pow_add]
      have h1 : 2 ^ iteratedTower k X ≤ 2 ^ ack (3 + 1) (X + k) := Nat.pow_le_pow_right two_pos ih
      have h2 := Nat.two_pow_pos (ack (3 + 1) (X + k))
      generalize 2 ^ ack (3 + 1) (X + k) = y at h1 h2 ⊢
      omega
  refine (t k).trans ((ack_mono_right 4 (show _ ≤ ack 3 X from ?_)).trans (ack_ack_lt_ack_max_add_two 4 3 X).le)
  have := @Nat.lt_two_pow_self X
  rw [ack_three, pow_add]
  omega

theorem finrankLeMinpoly {ι α : Type} [Fintype ι] [Preorder α] (μ : ι → α) {x : ι → ℝ} {C K : ℝ} (k : 1 ≤ K) (c : 0 ≤ C)
    (h : ∀ i M, C ≤ M → (∀ j, μ j < μ i → x j ≤ M) → x i ≤ K * M) (i : ι) : x i ≤ K ^ Fintype.card ι * C := by
  classical
  have : ∀ r i, (univ.filter fun j => μ j < μ i).card < r → x i ≤ K ^ r * C := fun r => by
    induction r with
    | zero => intro i l; omega
    | succ r ih =>
      intro i l
      rw [pow_succ', mul_assoc]
      refine h i _ (le_mul_of_one_le_left c (one_le_pow₀ k)) fun j e =>
        ih j (lt_of_lt_of_le (card_lt_card ((ssubset_iff_of_subset fun p m => ?_).2 ⟨j, by simpa using e, by simp⟩)) (Nat.le_of_lt_succ l))
      simp only [mem_filter, mem_univ, true_and] at m ⊢
      exact m.trans e
  exact this _ i (card_lt_card (filter_ssubset.2 ⟨i, mem_univ _, lt_irrefl _⟩))
theorem smImpl {b x : MatrixMvPolynomialCondition n ℝ} {S M : ℝ} (h : ∀ j, |b j| ≤ S) (h' : ∀ j, b j ≠ 0 → |x j| ≤ M) (m : 0 ≤ M) : |∑ j, b j * x j| ≤ n * (S * M) := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (S * M) fun j _ => ?_).trans_eq (by simp))
  have s := (abs_nonneg _).trans (h j)
  by_cases e : b j = 0
  · rw [e, zero_mul, abs_zero]; positivity
  · rw [abs_mul]; exact mul_le_mul (h j) (h' j e) (abs_nonneg _) s

def Bd (X k : ℕ) (M : FlipCondition n ℝ) : Prop := ∀ i j, |M i j| ≤ (X : ℝ) ^ k
def ElimInlCondition (X k : ℕ) (v : MatrixMvPolynomialCondition n ℝ) : Prop := ∀ i, |v i| ≤ (X : ℝ) ^ k
section
variable {M M' Q : FlipCondition n ℝ} {v v' : MatrixMvPolynomialCondition n ℝ}
theorem starIdentity (b : ContainsSpecialLinearImpl X) : (2 : ℝ) ≤ X := by exact_mod_cast le_trans (by decide) b
theorem degreeOfEqMinpoly (b : ContainsSpecialLinearImpl X) (h : k ≤ k') : (X : ℝ) ^ k ≤ X ^ k' := by exact_mod_cast mulIdentity_5 b h
theorem inlIdentity_2 (l : n ≤ X) (h : ElimInlCondition X k v) (h' : ElimInlCondition X k' v') : |v ⬝ᵥ v'| ≤ (X : ℝ) ^ (k + k' + 1) :=
  (smImpl h (fun j _ => h' j) (by positivity)).trans (by rw [pow_succ', pow_add]; gcongr)
theorem addLePow_6 (b : ContainsSpecialLinearImpl X) {x y : ℝ} (h : |x| ≤ (X : ℝ) ^ k) (h' : |y| ≤ (X : ℝ) ^ k) : |x| + |y| ≤ (X : ℝ) ^ (k + 1) := by
  have := mul_le_mul_of_nonneg_left (starIdentity b) (show 0 ≤ (X : ℝ) ^ k by positivity)
  rw [pow_succ]; linarith
theorem Bd.mul (l : n ≤ X) (h : Bd X k M) (h' : Bd X k' M') : Bd X (k + k' + 1) (M * M') := fun i j => inlIdentity_2 l (h i) fun r => h' r j
theorem Bd.valuationStrictBound (l : n ≤ X) (h : Bd X k M) (h' : ElimInlCondition X k' v) : ElimInlCondition X (k + k' + 1) (M *ᵥ v) := fun i => inlIdentity_2 l (h i) h'
theorem Bd.algebraicIndependentEqZero (h : Bd X k M) : Bd X k Mᵀ := fun i j => h j i
theorem Bd.add (b : ContainsSpecialLinearImpl X) (h : Bd X k M) (h' : Bd X k M') : Bd X (k + 1) (M + M') := fun i j => (abs_add_le _ _).trans (addLePow_6 b (h i j) (h' i j))
theorem Bd.up {Y : ℕ} (h : Bd X k M) (l : (X : ℝ) ^ k ≤ Y) : Bd Y 1 M := fun i j => (h i j).trans (l.trans_eq (pow_one _).symm)
theorem toSubmoduleAlg (h : ‖v‖ ≤ X) : ElimInlCondition X 1 v := fun i => (norm_le_pi_norm v i).trans (h.trans_eq (pow_one _).symm)
theorem Bd.fderivIdentity {P : FlipCondition n ℤ} (b : ContainsSpecialLinearImpl X) (l : n ≤ X) (d : P.det ≠ 0) (h : Bd X k (SiegelModularVarieties.matrixInProof_33 P)) : Bd X (n + k * n) (SiegelModularVarieties.matrixInProof_33 P)⁻¹ := fun i j => by
  have d1 : 1 ≤ |(SiegelModularVarieties.matrixInProof_33 P).det| := by
    rw [show (SiegelModularVarieties.matrixInProof_33 P).det = P.det from ((Int.castRingHom ℝ).map_det P).symm]
    exact_mod_cast Int.one_le_abs d
  have := det_le (A := (SiegelModularVarieties.matrixInProof_33 P).updateRow j (Pi.single i 1)) (abv := AbsoluteValue.abs) (x := (X : ℝ) ^ k) fun r s => by
    have := degreeOfEqMinpoly b k.zero_le
    rw [updateRow_apply, Pi.single_apply]
    split_ifs
    exacts [by simpa using this, by simp, h r s]
  rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, abs_mul, Ring.inverse_eq_inv', abs_inv, adjugate_apply, pow_add, pow_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) (inv_le_one_of_one_le₀ d1)).trans (this.trans ?_)
  rw [Fintype.card_fin, nsmul_eq_mul]
  gcongr
  exact_mod_cast (Nat.factorial_le_pow n).trans (Nat.pow_le_pow_left l n)
theorem integralBound (h : Q.PosSemidef) (u v : MatrixMvPolynomialCondition n ℝ) : (u ⬝ᵥ Q *ᵥ v) ^ 2 ≤ (u ⬝ᵥ Q *ᵥ u) * (v ⬝ᵥ Q *ᵥ v) := by
  have s : v ⬝ᵥ Q *ᵥ u = u ⬝ᵥ Q *ᵥ v := by
    rw [dotProduct_mulVec, ← mulVec_transpose, show Qᵀ = Q from h.1, dotProduct_comm]
  have := discrim_le_zero (a := u ⬝ᵥ Q *ᵥ u) (b := 2 * (u ⬝ᵥ Q *ᵥ v)) (c := v ⬝ᵥ Q *ᵥ v) fun t =>
    (h.dotProduct_mulVec_nonneg (t • u + v)).trans_eq (by
      simp only [star_trivial, mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, s, smul_eq_mul]
      ring)
  rw [discrim] at this
  linarith
theorem traceEqOne (h : Q.PosSemidef) {i j} {C : ℝ} (p : Q i i ≤ C) (q : Q j j ≤ C) : |Q i j| ≤ C := by
  have := integralBound h (Pi.single i 1) (Pi.single j 1)
  have c := h.diag_nonneg (i := j)
  simp only [mulVec_single_one, single_dotProduct, one_mul, col_apply] at this
  exact abs_le_of_sq_le_sq' (this.trans ((mul_le_mul p q c (c.trans q)).trans_eq (sq C).symm)) (c.trans q) |> abs_le.2
theorem integralBoundEqZero_5 (h : Q.PosSemidef) (e : Q * M = 1) (i) : v i ^ 2 ≤ M i i * (v ⬝ᵥ Q *ᵥ v) := by
  have := integralBound h v (M *ᵥ Pi.single i 1)
  rw [mulVec_mulVec, e, one_mulVec] at this
  simpa only [dotProduct_single, mul_one, mulVec_single_one, col_apply, mul_comm] using this

variable (l : Fin n → Fin a → ℤ)
def EmbeddingDimAddSubgroupToOverData (M : FlipCondition n ℝ) : Prop := ∀ r j, ¬ l j < l r → M r j = 0
def ringHomEqSupport (m : Fin a) : FlipCondition n ℝ := diagonal fun i => l i m
variable {l}
theorem EmbeddingDimAddSubgroupToOverData.add (h : EmbeddingDimAddSubgroupToOverData l M) (h' : EmbeddingDimAddSubgroupToOverData l M') : EmbeddingDimAddSubgroupToOverData l (M + M') := fun r j e => by rw [Matrix.add_apply, h r j e, h' r j e, add_zero]
theorem EmbeddingDimAddSubgroupToOverData.intermediateFieldGt (h : EmbeddingDimAddSubgroupToOverData l M) (h' : EmbeddingDimAddSubgroupToOverData l M') : EmbeddingDimAddSubgroupToOverData l (M - M') := fun r j e => by rw [Matrix.sub_apply, h r j e, h' r j e, sub_zero]
theorem EmbeddingDimAddSubgroupToOverData.mul (h : EmbeddingDimAddSubgroupToOverData l M) (h' : EmbeddingDimAddSubgroupToOverData l M') : EmbeddingDimAddSubgroupToOverData l (M * M') := fun r j e => mul_apply.trans <| sum_eq_zero fun s _ => by
  by_cases c : l s < l r
  · rw [h' s j fun c' => e (c'.trans c), mul_zero]
  · rw [h r s c, zero_mul]
theorem EmbeddingDimAddSubgroupToOverData.degreeOfEqMinpoly (h : EmbeddingDimAddSubgroupToOverData l M) (h' : EmbeddingDimAddSubgroupToOverData l M') (m m') : EmbeddingDimAddSubgroupToOverData l ((ringHomEqSupport l m + M) * (ringHomEqSupport l m' + M') - diagonal fun i => (l i m : ℝ) * l i m') := by
  rw [show _ - _ = ringHomEqSupport l m * M' + M * ringHomEqSupport l m' + M * M' by rw [← diagonal_mul_diagonal, ringHomEqSupport, ringHomEqSupport]; noncomm_ring]
  exact EmbeddingDimAddSubgroupToOverData.add (fun r j e => by simp [ringHomEqSupport, h r j e, h' r j e]) (h.mul h')
theorem EmbeddingDimAddSubgroupToOverData.algebraicIndependentEqZero (h : EmbeddingDimAddSubgroupToOverData l M) : M.trace = 0 := sum_eq_zero fun i _ => h i i (lt_irrefl _)
theorem logBound_2 {x : ℝ} {z : ℤ} (h : z ≠ 0) : |x| ≤ |z * x| := by
  rw [abs_mul]; exact le_mul_of_one_le_left (abs_nonneg _) (by exact_mod_cast Int.one_le_abs h)
theorem cardEqLinearMap (b : ContainsSpecialLinearImpl X) (x : n ≤ X) (T : Fin a → Prop) (h : ∀ m, T m → ∃ B, EmbeddingDimAddSubgroupToOverData l B ∧ Bd X 1 B ∧ (ringHomEqSupport l m + B) *ᵥ v = 0)
    (h0 : ∀ i, (∀ m, T m → l i m = 0) → |v i| ≤ (X : ℝ) ^ k) : ElimInlCondition X (2 * n + k) v := fun i => by
  have k1Impl : 1 ≤ (X : ℝ) ^ 2 := (pow_zero _).symm.trans_le (degreeOfEqMinpoly b (by decide))
  refine (finrankLeMinpoly l (x := fun i => |v i|) k1Impl (C := (X : ℝ) ^ k) (by positivity) (fun i M c ih => ?_) i).trans_eq (by rw [Fintype.card_fin]; ring)
  have m0 : 0 ≤ M := le_trans (by positivity) c
  by_cases e : ∀ m, T m → l i m = 0
  · exact ((h0 i e).trans c).trans (le_mul_of_one_le_left m0 k1Impl)
  push Not at e
  obtain ⟨m, t, e⟩ := e
  obtain ⟨B, s, d, z⟩ := h m t
  have := congrFun z i
  rw [add_mulVec, Pi.add_apply, ringHomEqSupport, mulVec_diagonal, Pi.zero_apply, add_eq_zero_iff_eq_neg] at this
  refine (logBound_2 e).trans ?_
  rw [this, abs_neg]
  refine (smImpl (d i) (fun j u => ih j (not_not.1 fun w => u (s i j w))) m0).trans ?_
  rw [sq, pow_one, mul_assoc]; gcongr
theorem existsMvPolynomialAeval (b : ContainsSpecialLinearImpl X) (x : n ≤ X) {χ : MatrixMvPolynomialCondition n ℝ} (c0 : ∀ i, 0 < χ i) (analyticAtGtPolynomial : ∀ i j, l i ≤ l j → χ j ≤ χ i)
    (h : ∀ m, ∃ B, EmbeddingDimAddSubgroupToOverData l B ∧ Bd X 1 B ∧ (ringHomEqSupport l m + B)ᵀ * Q = Q * (ringHomEqSupport l m + B))
    (h0 : ∀ i j, l i = l j → |Q i j| ≤ X * χ i) (i j) : |Q i j| ≤ (X : ℝ) ^ (3 * (n * n) + 1) * χ i := by
  have k1Impl : 1 ≤ (X : ℝ) ^ 3 := (pow_zero _).symm.trans_le (degreeOfEqMinpoly b (by decide))
  refine (div_le_iff₀ (c0 i)).1 ((finrankLeMinpoly (fun p : Fin n × Fin n => -(l p.1 + l p.2)) (x := fun p => |Q p.1 p.2| / χ p.1) k1Impl (C := X)
    (by positivity) (fun ⟨i, j⟩ M c ih => (div_le_iff₀ (c0 i)).2 ?_) (i, j)).trans_eq (by simp [pow_succ, pow_mul]))
  have m0 : 0 ≤ M * χ i := mul_nonneg (le_trans (by positivity) c) (c0 i).le
  rw [mul_assoc]
  by_cases e : l i = l j
  · exact ((h0 i j e).trans (mul_le_mul_of_nonneg_right c (c0 i).le)).trans (le_mul_of_one_le_left m0 k1Impl)
  obtain ⟨m, e⟩ := Function.ne_iff.1 e
  obtain ⟨B, s, d, z⟩ := h m
  have := congrFun (congrFun z i) j
  rw [transpose_add, add_mul, mul_add, Matrix.add_apply, Matrix.add_apply, ringHomEqSupport, diagonal_transpose, diagonal_mul, mul_diagonal] at this
  have u1 := smImpl (x := fun r => Q r j) (d · i) (fun r u => have w := not_not.1 fun w => u (s r i w)
    ((div_le_iff₀ (c0 r)).1 (ih (r, j) (neg_lt_neg (add_lt_add_left w _)))).trans
      (mul_le_mul_of_nonneg_left (analyticAtGtPolynomial _ _ w.le) (le_trans (by positivity) c))) m0
  have primrecGtUnpair := smImpl (x := fun r => Q i r) (d · j) (fun r u =>
    (div_le_iff₀ (c0 i)).1 (ih (i, r) (neg_lt_neg (add_lt_add_right (not_not.1 fun w => u (s r j w)) _)))) m0
  refine (logBound_2 (sub_ne_zero.2 e)).trans ?_
  rw [show ((l i m - l j m : ℤ) : ℝ) * Q i j = ∑ r, B r j * Q i r - ∑ r, B r i * Q r j by
    simp only [mul_apply, transpose_apply, mul_comm (Q i _)] at this; push_cast; linarith]
  refine (abs_sub _ _).trans ((add_le_add primrecGtUnpair u1).trans ?_)
  rw [← two_mul, pow_one, pow_three, mul_assoc, mul_assoc]
  gcongr
  exact starIdentity b
end

variable {D : Dt} {x y w w' : MatrixMvPolynomialCondition D.n ℝ}
theorem adjoinEqA {z : ℤ} (h : |z| ≤ X) : |(z : ℝ)| ≤ (X : ℝ) ^ 1 := by rw [pow_one]; exact_mod_cast h
theorem castLeSubmodule_2 {Y : ℕ} (s : MatrixDerivationCondition D.L X) (u : X ≤ Y) : MatrixDerivationCondition D.L Y := ⟨s.1.trans u, fun i j k => (s.2 i j k).trans (Nat.cast_le.2 u)⟩
theorem supportLeLog (s : MatrixDerivationCondition D.L X) (h : ElimInlCondition X k w) : Bd X (k + 1 + 1) (ad D.L ℝ w) := fun i j => by
  rw [ad, Matrix.sum_apply]
  exact inlIdentity_2 s.1 h (v' := fun r => D.L.c r i j) fun r => adjoinEqA (s.2 r i j)
theorem matrixTrace (s : MatrixDerivationCondition D.L X) : Bd X 4 (isKillingDistinct D.L ℝ) := fun i j => by
  have c : ∀ i, Bd X 1 (SiegelModularVarieties.matrixInProof_33 (D.L.c i)) := fun i j r => adjoinEqA (s.2 i j r)
  simpa [isKillingDistinct, trace, SiegelModularVarieties.matrixInProof_33, dotProduct, mul_apply] using
    inlIdentity_2 s.1 (k' := 0) (v' := 1) (fun r => (c i).mul s.1 (c j) r r) fun r => by simp

variable (X) (N h : Fin a → MatrixMvPolynomialCondition D.n ℝ) (p p' : FlipCondition D.n ℝ) (l : Fin D.n → Fin a → ℤ) (ℓ : Fin a → ℝ)
def U (r : Fin a → ℝ) : MatrixMvPolynomialCondition D.n ℝ := ∑ j, r j • N j
def ComapIdentitySubmoduleCondition_2 (r : Fin a → ℝ) (x y : MatrixMvPolynomialCondition D.n ℝ) : Prop := D.subringInProof_7 (I • comapIdentity (U N r)) x y
def subMemSubmodule (k j : Fin a) : ℝ := if j ≤ k then 1 else 0
abbrev submoduleInProof_3 (h : MatrixMvPolynomialCondition D.n ℝ) (c : ℤ) (w : MatrixMvPolynomialCondition D.n ℝ) : Prop := ad D.L ℝ h *ᵥ w = (c : ℝ) • w
def q (y : MatrixMvPolynomialCondition D.n ℝ) : FlipCondition D.n ℝ := pᵀ * D.summableGtExp y * p
def coeffGt (w : MatrixMvPolynomialCondition D.n ℝ) : FlipCondition D.n ℝ := p' * ad D.L ℝ w * p
def existsCastSubmatrix : FlipCondition D.n ℝ := NormedSpace.exp (ad D.L ℝ (∑ m, ℓ m • h m))
def E (i : Fin D.n) : ℝ := Real.exp (∑ m, ℓ m * l i m)
def mvPolynomialInProof_6 (y : MatrixMvPolynomialCondition D.n ℝ) : Prop := ∀ i, q p y i i ≤ X * E l ℓ i ^ 2
structure BsImpl : Prop where
  b : ContainsSpecialLinearImpl X
  sl : MatrixDerivationCondition D.L X
  e : p * p' = 1
  matrixInProof_104 : ∀ m i, submoduleInProof_3 (h m) (l i m) (pᵀ i)
  dom : ∀ i k j, 0 < l i k → 0 ≤ l i j
  two : ∀ k, ∀ j ≤ k, submoduleInProof_3 (h k) 2 (N j)
  sz : Bd X 1 p ∧ Bd X 1 p' ∧ Bd X 1 (isKillingDistinct D.L ℝ)⁻¹ ∧ ∀ k, ‖h k‖ ≤ X
  fl : ∀ x ∈ D.X, ∀ r, (0 ≤ r → ∃ y, ComapIdentitySubmoduleCondition_2 N r x y) ∧ ∀ y, ComapIdentitySubmoduleCondition_2 N r x y → ∀ r' y', ComapIdentitySubmoduleCondition_2 N r' y y' ↔ ComapIdentitySubmoduleCondition_2 N (r' + r) x y'
  flipCondition : ∀ Y, X ≤ Y → ∀ k, ∀ x ∈ D.X, Bd Y 5 (D.summableGtExp x) → ∀ t, 0 ≤ t → ∀ y, ComapIdentitySubmoduleCondition_2 N (t • subMemSubmodule k) x y → ∀ i, q p y i i * (1 + t) ^ l i k ≤ iteratedTower 6 Y
  hg : ∀ k, ∀ x ∈ D.X, ∃ w₁ w₂, submoduleInProof_3 (h k) 1 w₁ ∧ submoduleInProof_3 (h k) 2 w₂ ∧ ∀ u y, submoduleInProof_3 (h k) 2 u → D.subringInProof_7 (I • comapIdentity u) x y → PpImpl D.L y (h k + w₁ + w₂)
def IsAlgebraicInlIdentityCondition (k : ℕ) (y : MatrixMvPolynomialCondition D.n ℝ) : Prop := y ∈ D.X ∧ (∃ ℓ ≤ 0, (∀ m : Fin a, m < k → ℓ m = 0) ∧ mvPolynomialInProof_6 X p l ℓ y) ∧
  ∀ m : Fin a, k ≤ m → ∃ w, EmbeddingDimAddSubgroupToOverData l (coeffGt p p' w) ∧ Bd X 1 (coeffGt p p' w) ∧ ∀ r : Fin a → ℝ, (∀ j : Fin a, k ≤ j → r j = 0) →
    ∀ y', ComapIdentitySubmoduleCondition_2 N r y y' → PpImpl D.L y' (h m + w)
variable {N X h p p' l ℓ}
theorem mulEqDiagonal_2 (b : Fin a → ℤ) (e : ∀ m, ℓ m ≠ 0 → submoduleInProof_3 (h m) (b m) w) : existsCastSubmatrix h ℓ *ᵥ w = Real.exp (∑ m, ℓ m * b m) • w :=
  (PureShimura.N.AddMonoidHomLeftExpContinuousTheory.isNilpotentIdentity.1 _ _).1 _ _ (by
    rw [sumIdentity_2, sum_mulVec, sum_smul]
    refine sum_congr rfl fun m _ => ?_
    by_cases c : ℓ m = 0
    · simp [c, valueEqZero]
    · rw [matrixMapSmulEq, smul_mulVec, e m c, smul_smul])
theorem submoduleMatrixProjectiveVarieties (c : MatrixMvPolynomialCondition D.n ℝ) : c ⬝ᵥ q p y *ᵥ c = (p *ᵥ c) ⬝ᵥ D.summableGtExp y *ᵥ p *ᵥ c := by
  rw [q, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
theorem pullPosSemidef (hy : y ∈ D.X) : (q p y).PosSemidef := (yMemPts hy).2.posSemidef.conjTranspose_mul_mul_same p
theorem idealSpan_3 (w : MatrixMvPolynomialCondition D.n ℝ) : w ⬝ᵥ D.summableGtExp y *ᵥ w = -(ad D.L ℝ w * ad D.L ℝ (matrixInProof_21 D.L y *ᵥ w)).trace := by
  rw [← traceIdentity, mulVec_mulVec, ← dotProduct_neg, ← neg_mulVec]; rfl
theorem unitsEqMul_2 (t : ℝ) (r : Fin a → ℝ) : U N (t • r) = t • U N r := by simp only [U, smul_sum, smul_assoc, Pi.smul_apply]
theorem toAffinePoint_6 : D.e2 (I • comapIdentity (U N 0)) = 1 := by
  rw [show I • comapIdentity (U N 0) = 0 from funext fun i => by simp [U, comapIdentity]]; simp [e2, valueEqZero]
theorem tendstoAtTop (hx : x ∈ D.X) : ComapIdentitySubmoduleCondition_2 N 0 x x := ⟨hx, by simp [toAffinePoint_6]⟩
namespace BsImpl
variable (s : BsImpl X N h p p' l)
include s
theorem up {Y : ℕ} (u : X ≤ Y) : BsImpl Y N h p p' l :=
  have c : (X : ℝ) ≤ Y := Nat.cast_le.2 u
  have d := (pow_one _).trans_le c
  { s with
    b := le_trans s.b u, sl := castLeSubmodule_2 s.sl u
    sz := ⟨s.sz.1.up d, s.sz.2.1.up d, s.sz.2.2.1.up d, fun k => (s.sz.2.2.2 k).trans c⟩, flipCondition := fun Z z => s.flipCondition Z (u.trans z) }
theorem e' : p' * p = 1 := mul_eq_one_comm.1 s.e
theorem etaleLam : p'ᵀ * pᵀ = 1 := by rw [← transpose_mul, s.e, transpose_one]
theorem polynomialEqMatrix : coeffGt p p' w * coeffGt p p' w' = p' * (ad D.L ℝ w * ad D.L ℝ w') * p := by
  simp only [coeffGt, Matrix.mul_assoc]; rw [← Matrix.mul_assoc p, s.e, Matrix.one_mul]
theorem traceEqCoeffGt : (ad D.L ℝ w * ad D.L ℝ w').trace = (coeffGt p p' w * coeffGt p p' w').trace := by
  rw [s.polynomialEqMatrix, trace_mul_cycle p', s.e, Matrix.one_mul]
theorem avImpl : coeffGt p p' w *ᵥ p' *ᵥ w' = p' *ᵥ ad D.L ℝ w *ᵥ w' := by
  simp only [coeffGt, mulVec_mulVec, Matrix.mul_assoc, s.e, Matrix.mul_one]
theorem decreasingByInProof (m) : coeffGt p p' (h m + w) = ringHomEqSupport l m + coeffGt p p' w := by
  have : ad D.L ℝ (h m) * p = p * ringHomEqSupport l m := Matrix.ext fun r i => (congrFun (s.matrixInProof_104 m i) r).trans (by simp [ringHomEqSupport, mul_comm])
  rw [coeffGt, addIdentity_2, mul_add, add_mul, Matrix.mul_assoc, this, ← Matrix.mul_assoc, s.e', Matrix.one_mul]; rfl
theorem aevalEqCoeff (m) : coeffGt p p' (h m) = ringHomEqSupport l m := by simpa [coeffGt, valueEqZero] using s.decreasingByInProof (w := 0) m
theorem wt {m i} {c : ℤ} (e : submoduleInProof_3 (h m) c w) (u : (p' *ᵥ w) i ≠ 0) : l i m = c := by
  have := congrFun (s.avImpl (w := h m) (w' := w)) i
  rw [s.aevalEqCoeff, ringHomEqSupport, mulVec_diagonal, e, mulVec_smul] at this
  exact_mod_cast mul_right_cancel₀ u this
theorem injectiveIdentity {m} {c : ℤ} (e : submoduleInProof_3 (h m) c w) (c0 : 0 < c) : EmbeddingDimAddSubgroupToOverData l (coeffGt p p' w) := fun r j u => by
  have : w = ∑ i, (p' *ᵥ w) i • pᵀ i := by
    rw [← vecMul_eq_sum, vecMul_transpose, mulVec_mulVec, s.e, one_mulVec]
  rw [coeffGt, this, sumIdentity_2, mul_sum, sum_mul, Matrix.sum_apply]
  refine sum_eq_zero fun i _ => ?_
  rw [matrixMapSmulEq, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
  refine mul_eq_zero.2 (or_iff_not_imp_left.2 fun v => not_not.1 fun v' => u ?_)
  have z : ∀ m, l r m = l i m + l j m := fun m =>
    s.wt (w := ad D.L ℝ (pᵀ i) *ᵥ pᵀ j) ((addIdentity_325 (s.matrixInProof_104 m i) (s.matrixInProof_104 m j)).trans (by rw [Int.cast_add])) v'
  have o := c0.trans_eq (s.wt e v).symm
  exact Pi.lt_def.2 ⟨fun m' => (le_add_of_nonneg_left (s.dom _ _ m' o)).trans_eq (z m').symm, m, (lt_add_of_pos_left _ o).trans_eq (z m).symm⟩
theorem sym (hy : y ∈ D.X) (e : PpImpl D.L y w) : (coeffGt p p' w)ᵀ * q p y = q p y * coeffGt p p' w := by
  have : (ad D.L ℝ w)ᵀ * D.summableGtExp y = D.summableGtExp y * ad D.L ℝ w := PpImpl.sym (yMemPts hy) e
  simp only [coeffGt, q, transpose_mul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc p'ᵀ, s.etaleLam, Matrix.one_mul, ← Matrix.mul_assoc p, s.e, Matrix.one_mul, ← Matrix.mul_assoc _ (D.summableGtExp y), this, Matrix.mul_assoc]
theorem mvPolynomialNeAeval (hy : y ∈ D.X) {m m'} (e : PpImpl D.L y (h m + w)) (e' : PpImpl D.L y (h m' + w')) (u : EmbeddingDimAddSubgroupToOverData l (coeffGt p p' w)) (u' : EmbeddingDimAddSubgroupToOverData l (coeffGt p p' w')) :
    (ringHomEqSupport l m + coeffGt p p' w) *ᵥ p' *ᵥ (h m' + w') = 0 := by
  rw [← s.decreasingByInProof, s.avImpl, show ad D.L ℝ _ *ᵥ _ = 0 from not_not.1 fun z => ((yMemPts hy).2.dotProduct_mulVec_pos z).ne' ?_, mulVec_zero]
  have v : EmbeddingDimAddSubgroupToOverData l (coeffGt p p' (ad D.L ℝ (h m + w) *ᵥ (h m' + w'))) := by
    rw [coeffGt, mulIdentity_3, mul_sub, sub_mul, ← s.polynomialEqMatrix, ← s.polynomialEqMatrix, s.decreasingByInProof, s.decreasingByInProof]
    simpa [mul_comm] using (u.degreeOfEqMinpoly u' m m').intermediateFieldGt (u'.degreeOfEqMinpoly u m' m)
  refine (idealSpan_3 (ad D.L ℝ _ *ᵥ _)).trans ?_
  rw [(matrixInProof_71 (yMemPts hy).1).colIdentity, e, e', matrixMapNegEq, neg_mulVec, mulVec_neg, neg_neg, s.traceEqCoeffGt, (v.mul v).algebraicIndependentEqZero, neg_zero]
theorem sumBoundExistsPowLtOfLtOne (u : ElimInlCondition X k w) : Bd X (k + 6) (coeffGt p p' w) := fun i j =>
  ((s.sz.2.1.mul s.sl.1 (supportLeLog s.sl u)).mul s.sl.1 s.sz.1 i j).trans (degreeOfEqMinpoly s.b (by omega))
theorem subringMonomial {m} (e : PpImpl D.L y (h m + w)) (u : EmbeddingDimAddSubgroupToOverData l (coeffGt p p' w)) : (h m + w) ⬝ᵥ D.summableGtExp y *ᵥ (h m + w) ≤ (X : ℝ) ^ 15 := by
  have v : ElimInlCondition X 7 fun i => l i m := fun i => by simpa [s.aevalEqCoeff, ringHomEqSupport] using s.sumBoundExistsPowLtOfLtOne (toSubmoduleAlg (s.sz.2.2.2 m)) i i
  rw [idealSpan_3, e, matrixMapNegEq, mul_neg, trace_neg, neg_neg, s.traceEqCoeffGt, s.decreasingByInProof, sub_eq_zero.1 ((trace_sub _ _).symm.trans (u.degreeOfEqMinpoly u m m).algebraicIndependentEqZero), trace_diagonal]
  exact (le_abs_self _).trans (inlIdentity_2 s.sl.1 v v)
theorem valuationStrictBound (ℓ) (y : MatrixMvPolynomialCondition D.n ℝ) : q p y = diagonal (E l ℓ) * q p (existsCastSubmatrix h ℓ *ᵥ y) * diagonal (E l ℓ) := by
  have g : MvPolynomialIsHomogeneousCondition D.L (existsCastSubmatrix h ℓ) := rangeEqExp _
  have i : existsCastSubmatrix h ℓ * _ = 1 := expEqOne_2 _
  have e : existsCastSubmatrix h ℓ * p = p * diagonal (E l ℓ) := Matrix.ext fun r i => (congrFun (mulEqDiagonal_2 (l i) fun m _ => s.matrixInProof_104 m i) r).trans (by simp [E, mul_comm])
  have m : D.summableGtExp y = (existsCastSubmatrix h ℓ)ᵀ * D.summableGtExp (existsCastSubmatrix h ℓ *ᵥ y) * existsCastSubmatrix h ℓ := by
    show -(_ * matrixInProof_21 D.L y) = _ * -(_ * matrixInProof_21 D.L _) * _
    rw [g.matrixInProof_21 i, mul_neg, neg_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, g.isKillingDistinct i, Matrix.mul_assoc,
      mul_eq_one_comm.1 i, Matrix.mul_one]
  rw [q, m, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← transpose_mul, Matrix.mul_assoc, e, transpose_mul, diagonal_transpose]
  simp only [q, Matrix.mul_assoc]
theorem powIdentity_236 (ℓ) (y : MatrixMvPolynomialCondition D.n ℝ) (i) : q p y i i = q p (existsCastSubmatrix h ℓ *ᵥ y) i i * E l ℓ i ^ 2 := by
  rw [s.valuationStrictBound ℓ y, mul_diagonal, diagonal_mul]; ring
theorem mvPolynomialEqAeval (hy : y ∈ D.X) (u : mvPolynomialInProof_6 X p l ℓ y) : Bd X 5 (D.summableGtExp (existsCastSubmatrix h ℓ *ᵥ y)) := by
  have v : ∀ i, q p (existsCastSubmatrix h ℓ *ᵥ y) i i ≤ X ^ 1 := fun i =>
    le_of_mul_le_mul_right (((s.powIdentity_236 ℓ y i).symm.trans_le (u i)).trans_eq (by rw [pow_one])) (pow_pos (Real.exp_pos _) 2)
  have := (s.sz.2.1.algebraicIndependentEqZero.mul s.sl.1 (fun i j => traceEqOne (pullPosSemidef (expMembership _ hy)) (v i) (v j))).mul s.sl.1 s.sz.2.1
  rwa [q, ← Matrix.mul_assoc, ← Matrix.mul_assoc, s.etaleLam, Matrix.one_mul, Matrix.mul_assoc, s.e, Matrix.mul_one] at this
theorem low (hy : y ∈ D.X) (u : mvPolynomialInProof_6 X p l ℓ y) (c : MatrixMvPolynomialCondition D.n ℝ) (i) : E l ℓ i ^ 2 * c i ^ 2 ≤ (X : ℝ) ^ 13 * (c ⬝ᵥ q p y *ᵥ c) := by
  have z : existsCastSubmatrix h ℓ *ᵥ y ∈ D.X := expMembership _ hy
  have n := s.sl.1
  have κ := s.sz.2.2.1
  have B := s.sz.2.1.mul n (((κ.mul n (s.mvPolynomialEqAeval hy u)).mul n κ).mul n s.sz.2.1.algebraicIndependentEqZero) i i
  have d : IsUnit (isKillingDistinct D.L ℝ).det := (detNeZero D.mem).isUnit
  have := integralBoundEqZero_5 (v := diagonal (E l ℓ) *ᵥ c) (pullPosSemidef (p := p) z) (M := p' * ((isKillingDistinct D.L ℝ)⁻¹ * D.summableGtExp (existsCastSubmatrix h ℓ *ᵥ y) * (isKillingDistinct D.L ℝ)⁻¹ * p'ᵀ)) (by
    show _ * -(_ * matrixInProof_21 D.L _) * _ * (_ * (_ * -(_ * matrixInProof_21 D.L _) * _ * _)) = _
    simp only [mul_neg, neg_mul, neg_neg, Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _ d]
    rw [← Matrix.mul_assoc p, s.e, Matrix.one_mul, ← Matrix.mul_assoc (matrixInProof_21 _ _), matrixEqOne_6 (yMemPts z).1, Matrix.one_mul,
      mul_nonsing_inv_cancel_left _ _ d, mul_eq_one_comm.1 s.etaleLam]) i
  rw [mulVec_diagonal, mul_pow] at this
  rw [s.valuationStrictBound ℓ y, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec c, ← mulVec_transpose, diagonal_transpose]
  exact this.trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans B) ((pullPosSemidef z).dotProduct_mulVec_nonneg (diagonal (E l ℓ) *ᵥ c)))
theorem submoduleInProof_166 {m} {r : Fin a → ℝ} (z : ∀ j, m < j → r j = 0) : submoduleInProof_3 (h m) 2 (U N r) := by
  rw [submoduleInProof_3, U, mulVec_sum, smul_sum]
  refine sum_congr rfl fun j _ => ?_
  rcases le_or_gt j m with c | c
  · rw [mulVec_smul, s.two m j c, smul_comm]
  · simp [z j c]
theorem existsMvPolynomialSingle (k : Fin a) (hx : x ∈ D.X) (z : ∀ m : Fin a, m < k.1 + 1 → ℓ m = 0) (u : mvPolynomialInProof_6 X p l ℓ x) {t : ℝ} (t0 : 0 ≤ t)
    (tr : ComapIdentitySubmoduleCondition_2 N (t • subMemSubmodule k) x y) : ∃ c ≤ 0, mvPolynomialInProof_6 (iteratedTower 6 X) p l (ℓ + Pi.single k c) y := by
  have mv : D.subringInProof_7 (I • comapIdentity (existsCastSubmatrix h ℓ *ᵥ _)) (existsCastSubmatrix h ℓ *ᵥ x) (existsCastSubmatrix h ℓ *ᵥ y) := PureShimura.N.endInProof.matrixEqExp _ _ _ _ tr
  rw [unitsEqMul_2, mulVec_smul, mulEqDiagonal_2 (h := h) (w := U N (subMemSubmodule k)) (fun _ => 2) fun m c => s.submoduleInProof_166 fun j v => ite_eq_right fun v' => c (z m (by omega)), smul_smul, ← unitsEqMul_2] at mv
  generalize e : t * _ = t' at mv
  have t1 : 0 ≤ t' := e ▸ mul_nonneg t0 (Real.exp_pos _).le
  refine ⟨-Real.log (1 + t') / 2, by have := Real.log_nonneg (le_add_of_nonneg_right t1); linarith, fun i => ?_⟩
  have S' := s.flipCondition X le_rfl k _ (expMembership _ hx) (s.mvPolynomialEqAeval hx u) t' t1 _ mv i
  rw [← Real.rpow_intCast,
    Real.rpow_def_of_pos (by positivity), ← le_mul_inv_iff₀ (Real.exp_pos _), ← Real.exp_neg] at S'
  rw [s.powIdentity_236 ℓ y]
  refine (mul_le_mul_of_nonneg_right S' (sq_nonneg _)).trans_eq ?_
  simp only [E, Pi.add_apply, add_mul, sum_add_distrib, Pi.single_apply, ite_mul, zero_mul, sum_ite_eq', mem_univ, if_true, sq,
    mul_assoc, ← Real.exp_add]
  congr 2; ring
theorem existsCoeffGt (k : Fin a) (v : IsAlgebraicInlIdentityCondition X N h p p' l (k + 1) x) : ∃ w, EmbeddingDimAddSubgroupToOverData l (coeffGt p p' w) ∧ Bd (iteratedTower 2 X) 1 (coeffGt p p' w) ∧
    ∀ r : Fin a → ℝ, (∀ j : Fin a, k.1 + 1 ≤ j → r j = 0) → ∀ y', ComapIdentitySubmoduleCondition_2 N r x y' → PpImpl D.L y' (h k + w) := by
  obtain ⟨hx, ⟨ℓ, -, z, u⟩, v⟩ := v
  obtain ⟨w₁, w₂, a1, a2, H⟩ := s.hg k x hx
  have injectiveIdentity : EmbeddingDimAddSubgroupToOverData l (coeffGt p p' (w₁ + w₂)) := by
    rw [coeffGt, addIdentity_2, mul_add, add_mul]; exact (s.injectiveIdentity a1 one_pos).add (s.injectiveIdentity a2 two_pos)
  rw [add_assoc] at H
  generalize w₁ + w₂ = w at injectiveIdentity H
  have P := fun (r : Fin a → ℝ) (c : ∀ j : Fin a, k.1 + 1 ≤ j → r j = 0) y' (t : ComapIdentitySubmoduleCondition_2 N r x y') =>
    H _ y' (s.submoduleInProof_166 c) t
  have P0 := P 0 (fun _ _ => rfl) x (tendstoAtTop hx)
  have e : p *ᵥ p' *ᵥ (h k + w) = h k + w := by rw [mulVec_mulVec, s.e, one_mulVec]
  have n := s.sl.1
  have B := s.sz.1.valuationStrictBound n (cardEqLinearMap (k := 14) (v := p' *ᵥ (h k + w)) s.b n (k.1 + 1 ≤ ·) (fun m c => let ⟨w', a, b, c⟩ := v m c
    ⟨_, a, b, s.mvPolynomialNeAeval hx (c 0 (fun _ _ => rfl) x (tendstoAtTop hx)) P0 a injectiveIdentity⟩) fun i c => abs_le_of_sq_le_sq (by
      have := s.low hx u (p' *ᵥ (h k + w)) i
      rw [E, sum_eq_zero fun m _ => by rcases lt_or_ge m.1 (k + 1) with d | d <;> simp [z m, c m, d], Real.exp_zero, one_pow, one_mul, submoduleMatrixProjectiveVarieties, e] at this
      exact this.trans ((mul_le_mul_of_nonneg_left (s.subringMonomial P0 injectiveIdentity) (by positivity)).trans_eq (by ring))) (by positivity))
  rw [e] at B
  refine ⟨w, injectiveIdentity, (s.sumBoundExistsPowLtOfLtOne (k := 1 + (2 * D.n + 14) + 1 + 1) fun i => ?_).up (subInProof_7 s.b ?_), P⟩
  · rw [show w i = (h k + w) i - h k i by simp]
    exact (abs_sub _ _).trans (addLePow_6 s.b (B i) ((toSubmoduleAlg (s.sz.2.2.2 k) i).trans (degreeOfEqMinpoly s.b (by omega))))
  · have : 65536 ≤ X := s.b
    nlinarith
theorem mulEqDiagonal (k : Fin a) (v : IsAlgebraicInlIdentityCondition X N h p p' l (k + 1) x) {t : ℝ} (t0 : 0 ≤ t)
    (tr : ComapIdentitySubmoduleCondition_2 N (t • subMemSubmodule k) x y) : IsAlgebraicInlIdentityCondition (iteratedTower 6 X) N h p p' l k y := by
  have W : ∀ m : Fin a, k.1 ≤ m → ∃ w, EmbeddingDimAddSubgroupToOverData l (coeffGt p p' w) ∧ Bd (iteratedTower 6 X) 1 (coeffGt p p' w) ∧ _ := fun m c =>
    (eq_or_lt_of_le c).elim (fun e => Fin.ext e ▸ (s.existsCoeffGt k v).imp fun _ => .imp_right (.imp_left fun b => b.up (by
      rw [pow_one, addIdentity_15 4 2]; exact_mod_cast xBound 4 _)))
    fun e => (v.2.2 m e).imp fun _ => .imp_right (.imp_left fun b => b.up (by rw [pow_one]; exact_mod_cast xBound 6 _))
  obtain ⟨hx, ⟨ℓ, analyticAtInProof, z, u⟩, -⟩ := v
  obtain ⟨c, c0, u'⟩ := s.existsMvPolynomialSingle k hx z u t0 tr
  refine ⟨tr.1, ⟨_, add_nonpos analyticAtInProof (Pi.single_nonpos.2 c0), fun m e => ?_, u'⟩, fun m c => (W m c).imp fun w => .imp_right (.imp_right
    fun P r tendstoGtAtTop y' t' => P (r + t • subMemSubmodule k) (fun j e => ?_) y' (((s.fl x hx _).2 y tr _ _).1 t'))⟩
  · rw [Pi.add_apply, z m (by omega), Pi.single_eq_of_ne (by omega), add_zero]
  · simp [tendstoGtAtTop j (by omega), subMemSubmodule, show ¬ j ≤ k by omega]
theorem fin (v : IsAlgebraicInlIdentityCondition X N h p p' l 0 y) {Y : ℕ} (c : iteratedTower 2 X ≤ Y) : ∃ χ, SiegelModularVarieties.submoduleInProof_3 (1 / Y) (q p y) χ := by
  obtain ⟨hy, ⟨ℓ, analyticAtInProof, -, u⟩, v⟩ := v
  have n := s.sl.1
  have b : 65536 ≤ X := s.b
  have c' : ∀ k ≤ 9 * X ^ 2, (X : ℝ) ^ k ≤ Y := fun k e => (subInProof_7 s.b e).trans (Nat.cast_le.2 c)
  have y0Impl : (0 : ℝ) < Y := (pow_pos (two_pos.trans_le (AntitoneLtAckRightTheory.starIdentity s.b)) 0).trans_le (c' 0 (Nat.zero_le _))
  have c0 : ∀ i, 0 < E l ℓ i ^ 2 := fun i => pow_pos (Real.exp_pos _) 2
  refine ⟨_, (pullPosSemidef hy).1, c0, fun i j => ?_, fun m => ?_⟩ <;> rw [one_div, inv_mul_le_iff₀ y0Impl]
  · refine (existsMvPolynomialAeval s.b n c0 (fun i j e => pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.2 (sum_le_sum fun m _ =>
      mul_le_mul_of_nonpos_left (Int.cast_le.2 (e m)) (analyticAtInProof m))) 2) (fun m => ?_) (fun i j e => traceEqOne (pullPosSemidef hy) (u i)
        ((u j).trans_eq (by rw [E, E, e]))) i j).trans (mul_le_mul_of_nonneg_right (c' _ (by nlinarith)) (c0 i).le)
    obtain ⟨w, a, b, c⟩ := v m (Nat.zero_le _)
    exact ⟨_, a, b, s.decreasingByInProof m ▸ s.sym hy (c 0 (fun _ _ => rfl) y (tendstoAtTop hy))⟩
  · refine (sum_le_card_nsmul _ _ _ fun i _ => s.low hy u m i).trans ?_
    rw [card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right (le_trans ?_ (c' 14 (by nlinarith))) ((pullPosSemidef hy).dotProduct_mulVec_nonneg m)
    rw [pow_succ' _ 13]; gcongr
theorem all (hx : x ∈ D.X) (b : Bd X 1 (q p x)) {T : ℕ → ℝ} (analyticAtGtPolynomial : Antitone T) (z : ∀ k, a ≤ k → T k = 0)
    (j : ℕ) : ∀ k, k + j = a → ∀ y, ComapIdentitySubmoduleCondition_2 N (fun i => T (max i k)) x y → IsAlgebraicInlIdentityCondition (iteratedTower (6 * j) X) N h p p' l k y := by
  have powerSeries : ∀ k, 0 ≤ T k := fun k => (z _ (le_max_left a k)).symm.trans_le (analyticAtGtPolynomial (le_max_right a k))
  induction j with
  | zero =>
    rintro k rfl y t
    rw [show (fun i : Fin (k + 0) => T (max i k)) = 0 from funext fun i => z _ (le_max_right _ _)] at t
    obtain rfl : y = x := (((comapIdentityConnectedComponentIn D).2.2 x hx).2.2.2 _ x (toAffinePoint_6 (N := N) ▸ ⟨by simp, by simp⟩) (tendstoAtTop hx)).1 y t
    exact ⟨hx, ⟨0, le_rfl, fun _ _ => rfl, fun i => by simpa [E, iteratedTower] using (le_abs_self _).trans (b i i)⟩, fun m c => by omega⟩
  | succ j ih =>
    intro k e y t
    obtain ⟨y₁, t₁⟩ := (s.fl x hx fun i => T (max i (k + 1))).1 fun i => powerSeries _
    rw [mul_add, add_comm, addIdentity_15]
    refine (s.up (xBound _ X)).mulEqDiagonal ⟨k, by omega⟩ (ih (k + 1) (by omega) _ t₁) (sub_nonneg.2 (analyticAtGtPolynomial k.le_succ)) (((s.fl x hx _).2 _ t₁ _ _).2 ?_)
    convert t using 1
    ext i
    rcases le_or_gt i.1 k with c | c
    · simp [subMemSubmodule, Fin.le_def, c, max_eq_right (c.trans k.le_succ)]
    · simp [subMemSubmodule, Fin.le_def, c, c.le]
end BsImpl


end PureShimuraBounds.PolydiscPointCounting.AntitoneLtAckRightTheory
