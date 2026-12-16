import P.PureShimuraBounds.ZariskiClosureBounds.ExplicitInequalities
import P.PureShimuraBounds.ZariskiClosureBounds.AddLeftCommFract
import P.InvariantKernelsAndNorms.TraceFormEmbeddings.SatApplyMemSpanImageOfMemSpan

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.CanonicalModels.DerivationMvPowerSeriesCondition
open PureShimura PureShimura.Dt Matrix PureShimura.L PureShimura.InvariantKernel PureShimura.InvariantKernel.U Submodule
open PureShimura.W (SecNilIsNilpotentSecData)
open scoped PureShimura.N.endInProof

def ElimInlCondition (b : ℝ) (i : ℕ) {n : ℕ} (v : MatrixMvPolynomialCondition n ℝ) : Prop := ∀ k, |v k| ≤ b ^ i
section
variable {n i j : ℕ} {b : ℝ} {D : Dt}
theorem vandermondeGtDet (l : (n : ℝ) ≤ b) {u v : MatrixMvPolynomialCondition n ℝ} (p : ElimInlCondition b i u) (q : ElimInlCondition b j v) : |u ⬝ᵥ v| ≤ b ^ (i + j + 1) :=
  have b0Impl := n.cast_nonneg.trans l
  (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (b ^ (i + j)) fun k _ => by
    rw [abs_mul, pow_add]; exact mul_le_mul (p k) (q k) (abs_nonneg _) (pow_nonneg b0Impl _)).trans (by
    rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, pow_succ']; exact mul_le_mul_of_nonneg_right l (pow_nonneg b0Impl _)))
theorem rNeEval (l : (D.n : ℝ) ≤ b) (t : 2 ≤ b) (c : ∀ i j k, |(D.L.c i j k : ℝ)| ≤ b ^ 1) {x v : MatrixMvPolynomialCondition D.n ℝ} (p : ElimInlCondition b 4 x) (q : ElimInlCondition b 1 v) :
    𝐐[D, x] v v ≤ b ^ 24 := by
  have a : ∀ i, ElimInlCondition b 6 (ad D.L ℝ x i) := fun i j => by
    have := vandermondeGtDet l p (v := fun k => (D.L.c k i j : ℝ)) (j := 1) fun k => c k i j
    simpa [ad, Matrix.sum_apply, dotProduct] using this
  have k : ∀ i, ElimInlCondition b 4 (isKillingDistinct D.L ℝ i) := fun i j => by
    have := vandermondeGtDet l (u := fun _ => 1) (i := 0) (v := fun k => (fun m => (D.L.c i k m : ℝ)) ⬝ᵥ fun m => (D.L.c j m k : ℝ)) (j := 3)
      (fun _ => by simp) fun k => vandermondeGtDet (i := 1) (j := 1) l (c i k) fun m => c j m k
    simpa [isKillingDistinct, trace, mul_apply, dotProduct] using this
  have h : ElimInlCondition b 15 (ad D.L ℝ x *ᵥ ad D.L ℝ x *ᵥ v) := fun i => vandermondeGtDet (j := 8) l (a i) fun j => vandermondeGtDet l (a j) q
  have w : ElimInlCondition b 17 (matrixInProof_21 D.L x *ᵥ v) := fun i => by
    rw [matrixInProof_21, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, two_smul]
    exact (abs_add_le _ _).trans (linearMapAddApply (i := 16) t ((q i).trans (idealBound t (by norm_num))) ((abs_add_le _ _).trans (linearMapAddApply t (h i) (h i))))
  exact (neg_le_abs (v ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ matrixInProof_21 D.L x *ᵥ v)).trans (vandermondeGtDet (j := 22) l q fun i => vandermondeGtDet l (k i) w)
end
variable {D : Dt} {b i j : ℕ} {x : MatrixMvPolynomialCondition D.n ℝ}
theorem contDiffAtEqFderiv {P : memPts D.n} (r : D.KillingFormToSubmoduleCondition P (1 / b) x) (h : SecNilIsNilpotentSecData D (b ^ i) x) (b0Impl : (0 : ℝ) < b) (m : MatrixMvPolynomialCondition D.n ℤ)
    (q : 𝐐[D, x] (cardIdentity_2 (P.1 *ᵥ m)) (cardIdentity_2 (P.1 *ᵥ m)) ≤ b ^ j) : ElimInlCondition b (i + j + 2) (cardIdentity_2 m) := fun k => by
  obtain ⟨-, χ, -, c0, c1, c2⟩ := r
  have e : ∀ m : MatrixMvPolynomialCondition D.n ℤ, cardIdentity_2 m ⬝ᵥ ((idealIdentity ℝ P)ᵀ * D.summableGtExp x * idealIdentity ℝ P) *ᵥ cardIdentity_2 m = cardIdentity_2 (P.1 *ᵥ m) ⬝ᵥ D.summableGtExp x *ᵥ cardIdentity_2 (P.1 *ᵥ m) := fun m => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, cardIdentityCast]
  have h1 := h.2 (P.1 *ᵥ Pi.single k 1) fun z => by
    have := congrArg (P⁻¹.1 *ᵥ ·) z
    simp only [mulVec_mulVec, P.inv_mul, one_mulVec, mulVec_zero] at this
    simpa using congrFun this k
  have h2 := (e (Pi.single k 1)).symm
  rw [show cardIdentity_2 (Pi.single k 1 : MatrixMvPolynomialCondition D.n ℤ) = Pi.single k 1 from funext fun l => by simp [Pi.single_apply], mulVec_single_one (_ * _),
    single_dotProduct, one_mul] at h2
  replace h1 : (1 : ℝ) ≤ (b ^ i : ℕ) * _ := h1.trans_eq (congrArg _ h2)
  have h3 := (mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun l => χ l * cardIdentity_2 m l ^ 2)
    (fun l _ => mul_nonneg (c0 l).le (sq_nonneg _)) (Finset.mem_univ k)) (one_div_pos.2 b0Impl).le).trans
      ((c2 (cardIdentity_2 m)).trans ((e m).trans_le ((PureShimura.N.endInProof.idealIdentity_4 x _ _).ge.trans q)))
  have h4 := (mul_le_mul_of_nonneg_left (le_abs_self _) (one_div_pos.2 b0Impl).le).trans (c1 k k)
  rw [one_div, inv_mul_le_iff₀ b0Impl] at h3 h4
  have h5 : |cardIdentity_2 m k| ≤ cardIdentity_2 m k ^ 2 := by rw [cardIdentityIdentity_2, ← sq_abs]; exact_mod_cast Int.le_self_sq |m k|
  have h6Impl := h1.trans (mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg _))
  rw [Nat.cast_pow] at h6Impl
  calc _ ≤ 1 * cardIdentity_2 m k ^ 2 := h5.trans_eq (one_mul _).symm
    _ ≤ b ^ i * (b * χ k) * cardIdentity_2 m k ^ 2 := mul_le_mul_of_nonneg_right h6Impl (sq_nonneg _)
    _ = b ^ i * b * (χ k * cardIdentity_2 m k ^ 2) := by ring
    _ ≤ b ^ i * b * (b * b ^ j) := mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = _ := by ring
theorem aevalIff_12 (r : SubMembershipArithmeticAction_5 D b) (l : D.n ≤ b) (t : (2 : ℝ) ≤ b) {ι : Type} (v : ι → MatrixMvPolynomialCondition D.n ℤ) (m : x ∈ D.X)
    (q : ∀ s, 𝐐[D, x] (cardIdentity_2 (v s)) (cardIdentity_2 (v s)) ≤ b ^ (j + 1)) (sp : x ∈ span ℝ (Set.range fun s => cardIdentity_2 (v s))) :
    ∃ δ ∈ D.subMembership 3, ∀ s, ElimInlCondition b (1 + ((j + 1) * b + (j + 1) + 2) + 1) (cardIdentity_2 (δ.1 *ᵥ v s)) := by
  obtain ⟨δ, d, P, p, r⟩ := r x m
  have q' : ∀ s, 𝐐[D, arithmeticAction δ x] (cardIdentity_2 (δ.1 *ᵥ v s)) (cardIdentity_2 (δ.1 *ᵥ v s)) ≤ b ^ (j + 1) := fun s => by
    rw [cardIdentityCast]; exact (idealIdentityMulVecMulVecEq (subringIdealIdentity d).1 x _ _).trans_le (q s)
  have h : SecNilIsNilpotentSecData D (b ^ ((j + 1) * b)) (arithmeticAction δ x) := FixedLocusForms.subInProof_13.maximalIdealIdentity (T := b ^ (j + 1)) l (t.trans (le_self_pow₀ (by linarith) j.succ_ne_zero)) r.1
    ((span_le (p := comap (idealIdentity ℝ δ).mulVecLin (span ℝ _))).2 (Set.range_subset_iff.2 fun s => subset_span
      (show idealIdentity ℝ δ *ᵥ cardIdentity_2 (v s) ∈ FixedLocusForms.subInProof_13.submoduleInProof_25 D _ _ from cardIdentityCast δ.1 (v s) ▸ ⟨cardIdentityMemLaurentSeries _, q' s⟩)) sp) (by rw [Nat.cast_pow, pow_mul])
  refine ⟨δ, d, fun s k => ?_⟩
  have e : δ.1 *ᵥ v s = P.1 *ᵥ P⁻¹.1 *ᵥ δ.1 *ᵥ v s := by rw [mulVec_mulVec _ P.1, P.mul_inv, one_mulVec]
  rw [e, cardIdentityCast]
  exact vandermondeGtDet (Nat.cast_le.2 l) (u := idealIdentity ℝ P k) (fun i => show |((P.1 k i : ℤ) : ℝ)| ≤ b ^ 1 by
    rw [pow_one]; exact_mod_cast (p k i).1) (contDiffAtEqFderiv r h (by linarith) _ (e ▸ q' s))
theorem kroneckerMapEqTrace {n M R : ℕ} (𝓜 : Set (MatrixMvPolynomialCondition n ℤ)) (h : ∀ m ∈ 𝓜, ∀ i, |m i| ≤ M) (l : n ≤ R) : ∃ a : Fin n → MatrixMvPolynomialCondition n ℤ,
    (∀ j i, |a j i| ≤ ((2 * (R * M) + 1) ^ 2 ^ R : ℕ)) ∧ (∀ j, ∀ m ∈ 𝓜, ∑ i, m i * zeroLocusGt (a j) i = 0) ∧
      ∀ x : MatrixMvPolynomialCondition n ℚ, (∀ m ∈ 𝓜, ∑ i, m i * x i = 0) → ∃ c : MatrixMvPolynomialCondition n ℚ, x = ∑ j, c j • zeroLocusGt (a j) := by
  obtain ⟨s, a, p, q, r⟩ := K.CastNeZeroValInjectiveTheory.cardEqLinearMap 𝓜 (C := 2 * (R * M) + 1) h (by
    have := Nat.mul_le_mul_right M l; rw [Fintype.card_fin]; omega) (by omega) R Finset.univ
    (fun j i => if j = i then 1 else 0) 1 (by simpa using l) fun j i => by split_ifs <;> simp
  rw [mul_one] at p
  refine ⟨fun j => if j ∈ s then a j else 0, fun j i => ?_, fun j m u => ?_, fun x u => ?_⟩
  · dsimp only
    split_ifs
    exacts [p j i, abs_zero.trans_le (Nat.cast_nonneg _)]
  · dsimp only
    split_ifs with k
    · simp only [zeroLocusGt]
      exact_mod_cast q j k m u
    · simp [zeroLocusGt]
  have : K.CastNeZeroValInjectiveTheory.cbImpl Finset.univ (fun j i => if j = i then 1 else 0) x = x := funext fun i => by simp [K.CastNeZeroValInjectiveTheory.cbImpl]
  obtain ⟨c, e⟩ := r x (by rw [this]; exact u)
  refine ⟨c, (e.trans this).symm.trans (funext fun i => ?_)⟩
  simp [K.CastNeZeroValInjectiveTheory.cbImpl, zeroLocusGt, Finset.sum_apply, ite_apply]

end PureShimuraBounds.CanonicalModels.DerivationMvPowerSeriesCondition
