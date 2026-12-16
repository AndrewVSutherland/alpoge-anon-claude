import P.SiegelModularVarieties.AnalyticZeroLoci.YUConditionMatrixConditionCondition
import P.PureShimuraBounds.CongruenceSpans.CheckSynthOrderLtAckRight
import P.SiegelModularVarieties.AnalyticZeroLoci.Congr

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimuraBounds.Z
open PureShimura PureShimura.Z MvPolynomial Filter Topology
open SiegelModularVarieties.F (AlgebraicNumbersImpl idealMvPolynomial_5)
variable {a b j k R R' s : ℕ} {F : ℕ → ℕ} {κ : Type}
theorem specialisesElim (b : ℕ) : (b + 3) ^ (b + 3) ≤ A 1 b := (N.polynomialIdentity_2 b).trans (N.factorialBound b)
theorem addEqAck (j R : ℕ) : A (j + 1) R = A 1 (A j R) := Function.iterate_succ_apply' _ _ _
theorem addIdentity_20 (j k R : ℕ) : A j (A k R) = A (j + k) R := (Function.iterate_add_apply _ _ _ _).symm
theorem monotoneInProof_9 (j : ℕ) : Monotone (A j) := (ack_mono_right 6).iterate j
theorem monotoneIterateOfIdLeLtAckRightLe_2 (h : j ≤ k) (R : ℕ) : A j R ≤ A k R := Function.monotone_iterate_of_id_le (fun n => (lt_ack_right 6 n).le) h R
theorem rBound_3 (j R : ℕ) : R ≤ A j R := monotoneIterateOfIdLeLtAckRightLe_2 j.zero_le R
theorem lIdentity (h : a ≤ (b + 3) ^ 3) : a ≤ A 1 b := h.trans ((Nat.pow_le_pow_right (by omega) (by omega)).trans (specialisesElim b))
theorem finrankEqSubmodule (h : a ≤ b + 3) (h' : k ≤ b + 3) : a ^ k ≤ A 1 b :=
  (Nat.pow_le_pow_left h k).trans ((Nat.pow_le_pow_right (by omega) h').trans (specialisesElim b))
theorem mulLePow_15 (g : submoduleCompletion F) (h : j ≤ 9) (R : ℕ) : A j R ≤ F R := (monotoneIterateOfIdLeLtAckRightLe_2 h R).trans (g.le R)
theorem matrixEqTrace (g : submoduleCompletion F) (h : j ≤ k) (R : ℕ) : F^[j] R ≤ F^[k] R := Function.monotone_iterate_of_id_le (mulLePow_15 g (Nat.zero_le 9)) h R
theorem aLePow_12 (g : submoduleCompletion F) (h : a ≤ A 9 (F^[j] R)) : a ≤ F^[j + 1] R := h.trans ((g.le _).trans_eq (Function.iterate_succ_apply' _ _ _).symm)
theorem logLePow_3 (h : ContainsSpecialLinearImpl R) (l : R ≤ R') : ContainsSpecialLinearImpl R' := le_trans h l
theorem impOfNatLe {K : Type} [CommRing K] {z : K} (h : IsAlgebraicSubringCondition R z) (l : R ≤ R') : IsAlgebraicSubringCondition R' z :=
  h.imp fun _ h => ⟨h.1, h.2.1.trans l, fun i => (h.2.2.1 i).trans (Nat.cast_le.2 l), h.2.2.2⟩
theorem matrixInProof_151 {K : Type} [CommRing K] {P : MvPolynomial κ K} (h : matrixInProof_9 R P) (l : R ≤ R') : matrixInProof_9 R' P := ⟨h.1.trans l, fun m => impOfNatLe (h.2 m) l⟩
theorem wittVectorAddSubmonoid {K α : Type} [Field K] [LstSubgroupCondition K α] {T : intermediateFieldInProof K} {S : T.W → α → Prop} (h : EqvAddSubmonoidCondition T R S) (l : R ≤ R') : EqvAddSubmonoidCondition T R' S :=
  fun _ _ _ _ e => h _ _ _ _ fun P Q p q => e P Q (matrixInProof_151 p l) (matrixInProof_151 q l)
theorem nBound_3 {α β : Type} [LstSubgroupCondition ℂ α] [LstSubgroupCondition ℂ β] {x : α} {y : β} (h : SubmoduleMatrixCondition ℂ R x y) (l : R ≤ R') : SubmoduleMatrixCondition ℂ R' x y :=
  fun j => (h j).imp fun _ h => ⟨matrixInProof_151 h.1 l, h.2⟩
theorem submoduleInProof_319 {f : MvPolynomial κ ℤ} (h : SiegelModularVarieties.IntegralClosureBounds.submoduleInProof_10 f R (2 ^ R)) (l : R ≤ R') : SiegelModularVarieties.IntegralClosureBounds.submoduleInProof_10 f R' (2 ^ R') := fun t ρ p q =>
  (h t ρ p q).trans (mul_le_mul (pow_le_pow_right₀ one_le_two l) (pow_le_pow_right₀ p l) (by positivity) (by positivity))
theorem rowInProof.mono {K : Type} [Field K] {w : Fin s → K} {z : K} (h : rowInProof R w z) (l : R ≤ R') : rowInProof R' w z :=
  h.imp fun _ h => ⟨submoduleInProof_319 h.1 l, h.2⟩
theorem indepInProof_15 {K : Type} [Field K] {x : κ → K} (h : SiegelModularVarieties.IntegralClosureBounds.Indep x R') (l : R ≤ R') : SiegelModularVarieties.IntegralClosureBounds.Indep x R := fun f p => h f (submoduleInProof_319 p l)
theorem ZMembershipSubMembershipAnalyticAt.mono {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {M : ℕ} {𝒜 : Fin (a + 1) → FlipCondition D.n ℚ} (h : ZMembershipSubMembershipAnalyticAt C R M 𝒜) (l : R ≤ R') : ZMembershipSubMembershipAnalyticAt C R' M 𝒜 :=
  ⟨h.lv, ⟨h.sz.1.trans l, impOfNatLe h.sz.2.1 l, impOfNatLe h.sz.2.2 l⟩, fun i => wittVectorAddSubmonoid (h.differentiableOnGtEval.1 i) l, fun γ g => wittVectorAddSubmonoid (h.differentiableOnGtEval.2 γ g) l⟩
variable {η y : κ → ℂ} {I : Fin s → κ}
theorem submoduleInProof_22.mono (h : submoduleInProof_22 R η I) (l : R ≤ R') : submoduleInProof_22 R' η I := ⟨h.1, fun j => (h.2 j).mono l⟩
theorem idealIdentity_5 (h : y ∈ Yv η) (h' : η ∈ Yv y) : idealMvPolynomial_5 AlgebraicNumbersImpl y = idealMvPolynomial_5 AlgebraicNumbersImpl η := congrArg Ideal.span (Set.ext fun P =>
  and_congr_right fun c => ⟨fun e => h' P (Ideal.subset_span ⟨c, e⟩), fun e => h P (Ideal.subset_span ⟨c, e⟩)⟩)
theorem gen (b : MvPolynomialMemEvalIsPrimeData η I) (h : y ∈ Yv η) (i : AlgebraicIndependent ℚ (y ∘ I)) : η ∈ Yv y ∧ MvPolynomialMemEvalIsPrimeData y I := by
  refine ⟨aevalEqZero_12.2 fun P e => by_contra fun ne => ?_, i, fun j => by_contra fun t => ?_⟩
  · have al : IsAlgebraic (Algebra.adjoin ℚ (Set.range (η ∘ I))) (aeval η P) := by
      clear e ne
      induction P using MvPolynomial.induction_on with
      | C a => rw [aeval_C]; exact (mem_algebraicClosure_iff.1 a.2).extendScalars (algebraMap ℚ _).injective
      | add p q a b => rw [map_add]; exact a.add b
      | mul_X p j a => rw [map_mul, aeval_X]; exact a.mul (b.2 j)
    obtain ⟨t, m, r, tendstoGtAtTop, u⟩ := al.exists_nonzero_eq_adjoin_mul (mem_nonZeroDivisors_of_ne_zero ne)
    have l : ∀ r : Algebra.adjoin ℚ (Set.range (η ∘ I)), ∃ Q : MvPolynomial (Fin s) ℚ, aeval (η ∘ I) Q = r := fun r =>
      (Algebra.adjoin_range_eq_range_aeval ℚ _).le r.2
    have f : ∀ (x : κ → ℂ) (Q : MvPolynomial (Fin s) ℚ), aeval x (map (algebraMap ℚ AlgebraicNumbersImpl) (rename I Q)) = aeval (x ∘ I) Q := fun x Q => by
      rw [aeval_map_algebraMap, aeval_rename]
    obtain ⟨t', rfl⟩ : t ∈ (aeval η : MvPolynomial κ AlgebraicNumbersImpl →ₐ[AlgebraicNumbersImpl] ℂ).range := by
      clear u
      induction m using Algebra.adjoin_induction with
      | mem x m => exact ⟨P, m.symm⟩
      | algebraMap r => exact (l r).elim fun Q q => ⟨_, (f η Q).trans q⟩
      | add _ _ _ _ a b => exact add_mem a b
      | mul _ _ _ _ a b => exact mul_mem a b
    obtain ⟨Q, q⟩ := l r
    have := aevalEqZero_12.1 h (P * t' - map (algebraMap ℚ AlgebraicNumbersImpl) (rename I Q)) (by rw [map_sub, map_mul, f, q]; exact sub_eq_zero.2 u)
    rw [map_sub, map_mul, e, zero_mul, zero_sub, neg_eq_zero, f] at this
    exact tendstoGtAtTop (Subtype.ext (q.symm.trans (by rw [algebraicIndependent_iff.1 i Q this, map_zero]; rfl)))
  · refine (AlgebraicIndependent.option_iff.1 (algebraicIndependent_iff.2 fun Q e => ?_)).2 (b.2 j)
    refine algebraicIndependent_iff.1 (AlgebraicIndependent.option_iff.2 ⟨i, t⟩) Q ?_
    have f : ∀ x : κ → ℂ, aeval x (rename (fun o : Option (Fin s) => o.elim j I) Q) = aeval (fun o : Option _ => o.elim (x j) (x ∘ I)) Q :=
      fun x => (aeval_rename _ _ _).trans (congrArg (aeval · Q) (funext fun o => by cases o <;> rfl))
    exact (f y).symm.trans (aevalEqZero_21 h _ ((f η).trans e))
theorem den {w q : CsImpl s} (i : AlgebraicIndependent ℚ w) {Φ : CsImpl s → Prop} (h : ∀ᶠ v in 𝓝 q, Φ v) : ∃ v, Φ v ∧ AlgebraicIndependent ℚ v := by
  obtain ⟨ε, p, h⟩ := Metric.eventually_nhds_iff.1 h
  choose a ha using fun j => exists_rat_near (q j - w j).re (half_pos p)
  choose b hb using fun j => exists_rat_near (q j - w j).im (half_pos p)
  have I : IsAlgebraic ℚ Complex.I := .of_pow two_pos (by rw [Complex.I_sq]; exact isAlgebraic_one.neg)
  refine ⟨_, h ((dist_pi_lt_iff p).2 fun j => ?_), (i.algebraicClosure.polynomial_aeval_of_transcendental
    (f := fun j => .X + .C ⟨a j + b j * Complex.I, mem_algebraicClosure_iff.2 ((isAlgebraic_rat ℚ _).add ((isAlgebraic_rat ℚ _).mul I))⟩)
    fun j => Polynomial.transcendental _ (by rw [Polynomial.natDegree_X_add_C]; exact one_ne_zero)
      (by rw [Polynomial.leadingCoeff_X_add_C]; exact one_mem _)).restrictScalars (algebraMap ℚ _).injective⟩
  rw [dist_eq_norm', map_add, Polynomial.aeval_X, Polynomial.aeval_C, ← sub_sub]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ((add_lt_add ?_ ?_).trans_eq (add_halves ε))
  · simpa using ha j
  · simpa using hb j
end PureShimuraBounds.Z
