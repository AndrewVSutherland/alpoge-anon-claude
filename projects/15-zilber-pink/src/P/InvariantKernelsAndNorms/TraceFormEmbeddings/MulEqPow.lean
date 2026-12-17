import P.InvariantKernelsAndNorms.TraceFormEmbeddings.CenterInvariant

set_option autoImplicit false
noncomputable section
namespace PureShimura.FixedLocusForms.OperatorTraceMulCommTheory
open Matrix Polynomial TraceFormEmbeddings InvariantKernel.A
open W (aevalIff_2 matrixInProof_6 subgroupInProof_4 Pair)
theorem mulEqPow_2 : SubalgebraEndCondition_2 := fun _ m => ⟨0, fun D ρ ψ a z y t e X q _ R fderivEqAdd => by
  obtain ⟨p, a0, evalIdentity_4⟩ := R.pair
  have hy := R.cut.2.1
  let φ := (ofRealIdentity.restrictScalars ℚ).comp (matrixInProof_82 (m := m))
  obtain ⟨s, P, sc, ⟨l₁, h₁⟩, s1, hs⟩ := zeroLocusNeEval (α := ofRealIdentity (matrixInProof_6 a)) p.cm.2.2.2.1 (minpoly.monic (Algebra.IsIntegral.isIntegral a))
    ((aeval_algHom_apply φ a _).trans (by rw [minpoly.aeval, map_zero]))
  have α0 : ofRealIdentity (matrixInProof_6 a) ≠ 0 := fun h => a0 (injectiveMatrix_7 (injectiveInProof_51 (h.trans (map_zero φ).symm)))
  have hs' : ∀ l ∈ s, diagonalFMembership (ofRealIdentity (matrixInProof_6 a)) l (P l) ∧ starRingEnd ℂ l ∈ s ∧ l.im ≠ 0 := fun l h => ⟨(hs l h).1, (hs l h).2.1, fun i0 => α0 (by
    have c0 : l.re ≠ 0 := fun tendstoGtAtTop => α0 ((hs l h).2.2.1 (Complex.ext tendstoGtAtTop i0))
    have : P l = 0 := Matrix.ext fun i j => Complex.ext
      (congrFun (vEqZero_11 p evalIdentity_4 c0 (v := fun i => (P l i j).re) (funext fun i => by
        simpa [ofRealIdentity, Matrix.mul_apply, mulVec, dotProduct, i0] using congrArg Complex.re (congrFun₂ (hs l h).1.1 i j))) i)
      (congrFun (vEqZero_11 p evalIdentity_4 c0 (v := fun i => (P l i j).im) (funext fun i => by
        simpa [ofRealIdentity, Matrix.mul_apply, mulVec, dotProduct, i0] using congrArg Complex.im (congrFun₂ (hs l h).1.1 i j))) i)
    rw [← mul_one (ofRealIdentity _), ← s1, Finset.sum_eq_zero fun l' h' => ?_, mul_zero]
    obtain ⟨σ, rfl⟩ := (hs l h).2.2.2 l' h'
    rw [← ((hs l h).1.map σ (matrixIdentity_621 σ a)).eq (hs _ h').1, this, Matrix.map_zero _ (map_zero σ)])⟩
  by_cases d : ∀ l ∈ s, (ofRealIdentity (Jy ρ z y) * (P l * ofRealIdentity (matrixInProof_6 (e 0)))).trace = (ofRealIdentity (Jy ρ z y) * (P l * ofRealIdentity (matrixInProof_6 (e 1)))).trace
  · obtain ⟨u, hu, -⟩ := mk s1 hs' (ε := fun _ => Complex.I) fun _ _ => Complex.I_mul_I
    refine ⟨fun _ => u, fun _ => hu, fun h e' x H _ => .inl ⟨rfl, fun b k => ?_⟩⟩
    obtain ⟨Q, rfl⟩ := (Algebra.adjoin_singleton_eq_range_aeval ℚ a).le k
    have c : ∀ i, ((matrixInProof_6 (aeval a Q) * matrixInProof_6 (e' i) * Jy ρ z x).trace : ℂ) =
        ∑ l ∈ s, (Q.map (algebraMap ℚ ℂ)).eval l * (ofRealIdentity (Jy ρ z y) * (P l * ofRealIdentity (matrixInProof_6 (e i)))).trace := fun i => by
      obtain ⟨-, rfl, A, l, w⟩ := H i
      have n : Commute A (matrixInProof_6 (aeval a Q)) := by
        rw [matrixIdentity_81, ← aeval_algHom_apply]
        exact Algebra.commute_of_mem_adjoin_singleton_of_commute (aeval_mem_adjoin_singleton ℚ _) l.2.1
      have : matrixInProof_6 (aeval a Q) * matrixInProof_6 (e' i) * Jy ρ z (h i *ᵥ y) = A * (matrixInProof_6 (aeval a Q) * matrixInProof_6 (e i) * Jy ρ z y) * A⁻¹ := by
        rw [← mul_assoc, ← mul_assoc, n.eq, mul_assoc _ A, ← w, ← mul_assoc, mul_assoc _ A, mulIdentity_211 p l, ← mul_assoc, mul_assoc _ A,
          (mulEqDet p l).2.1, mul_one]
      rw [this, trace_mul_cycle, (mulEqDet p l).1, one_mul, trace_mul_comm]
      rw [show ∀ M : FlipCondition m ℝ, (M.trace : ℂ) = (ofRealIdentity M).trace from AddMonoidHom.map_trace (algebraMap ℝ ℂ), map_mul, map_mul, show ofRealIdentity (matrixInProof_6 (aeval a Q)) = _ from (aeval_algHom_apply φ a Q).symm, ← aeval_map_algebraMap ℂ,
        ← mul_one (aeval _ _), ← s1, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, trace_sum]
      exact Finset.sum_congr rfl fun l k => by
        rw [show φ a = ofRealIdentity (matrixInProof_6 a) from rfl, ev (hs l k).1.1, smul_mul_assoc, mul_smul_comm, trace_smul, smul_eq_mul]
    change (matrixInProof_82 (aeval a Q * _) * _).trace = 0
    rw [map_mul, map_sub, mul_sub, sub_mul, trace_sub, sub_eq_zero]
    exact Complex.ofReal_injective ((c 0).trans ((Finset.sum_congr rfl fun l k => by rw [d l k]).trans (c 1).symm))
  push Not at d
  obtain ⟨l₀, h₀, d⟩ := d
  choose! ε e1 e2 using fun i l => centerInvariant p hy R.cut.2.2.2 fderivEqAdd s1 (fun l h => ⟨(hs l h).1, (hs l h).2.2.2⟩) (l := l) h₀
    (Fin.forall_fin_two.2 ⟨d, d.symm⟩) i
  choose u hu hvImpl using fun i => mk s1 hs' (e1 i)
  refine ⟨fun i => u (i + 1), fun i => hu _, fun h e' x H k => .inr ?_⟩
  choose g hx A l w using H
  have W : ∀ i, ∀ l ∈ s, 0 < l.im → ∃ w, w ≠ 0 ∧ ofRealIdentity (matrixInProof_6 a) *ᵥ w = l • w ∧ ofRealIdentity (matrixInProof_6 (e' i)) *ᵥ w = w ∧ ofRealIdentity (matrixInProof_6 (e' (i + 1))) *ᵥ w = 0 ∧
      ofRealIdentity (Jy ρ z x - u i) *ᵥ w = 0 := fun i c cs ci => by
    have n := (connectedComponentInSubsetIsClosed (g (i + 1))).1.1
    obtain ⟨B, b, b'⟩ := adjoinLeSubmodule p hy (mulMemSubgroup (subgroupMembership (g (i + 1))) (g i)) (by
      rw [← mulVec_mulVec, hx, ← hx (i + 1), mulVec_mulVec, nonsing_inv_mul _ n, one_mulVec])
    obtain ⟨v, v0, v1, v2, v3, gLePow⟩ := e2 i c cs _ b' (Commute.map b.2.1 ofRealIdentity)
    have l' := liftIdentity_2 (l (i + 1)) b
    rw [mul_nonsing_inv_cancel_left _ _ n] at l'
    have mv : ∀ X Y, X * (A (i + 1) * B) = A (i + 1) * B * Y → ofRealIdentity X *ᵥ ofRealIdentity (A (i + 1) * B) *ᵥ v = ofRealIdentity (A (i + 1) * B) *ᵥ ofRealIdentity Y *ᵥ v :=
      fun X Y h => by rw [mulVec_mulVec, mulVec_mulVec, ← map_mul, h, map_mul]
    obtain ⟨i1Impl, i2Impl, -⟩ := mulEqDet p (l i)
    have lieLeNorm : ∀ X Y, A i * X = Y * A i → A (i + 1) * B * X = Y * (A (i + 1) * B) →
        (A i)⁻¹ * (A (i + 1) * B) * X = X * ((A i)⁻¹ * (A (i + 1) * B)) := fun X Y f f' => (detNeAlgebraMap p (l i)).mul_left_cancel (by
      rw [← mul_assoc, ← mul_assoc, i2Impl, one_mul, ← mul_assoc (A i), f, mul_assoc Y, ← mul_assoc (A i), i2Impl, one_mul, f'])
    have ce := mulIdentity_34 (singleIdentity p i) (aMemAdjoin R.hcAnd (lieLeNorm _ _ (l i).2.1 l'.2.1) fun x => lieLeNorm _ _ ((l i).2.2 x) (l'.2.2 x))
    have a1 : ofRealIdentity (matrixInProof_6 a) *ᵥ ofRealIdentity (A (i + 1) * B) *ᵥ v = c • ofRealIdentity (A (i + 1) * B) *ᵥ v := by rw [mv _ _ l'.2.1.symm, v1, mulVec_smul]
    refine ⟨_, fun z => v0 (mulVec_injective_iff_isUnit.2 ((detNeAlgebraMap p l').map ofRealIdentity) (z.trans (mulVec_zero _).symm)), a1, ?_, ?_, ?_⟩
    · rw [mv _ (matrixInProof_6 (e i)), v2]
      rw [← one_mul (A (i + 1) * B), ← i2Impl, mul_assoc (A i), ← mul_assoc, w, mul_assoc, ce, mul_assoc (A i)]
    · rw [mulVec_mulVec, ← map_mul, ← mul_assoc, w, map_mul, map_mul, ← mulVec_mulVec, ← mulVec_mulVec, gLePow, mulVec_zero]
    · rw [map_sub, sub_mulVec, hvImpl i c cs ci _ a1, mv _ _ (hx i ▸ (mulIdentity_211 p l' y).symm), v3, mulVec_smul, sub_self]
  have C := fun i => logLeFinrank (s := s) fun c cs => (hs' c cs).2.2.lt_or_gt.elim (fun ci => by
    obtain ⟨w, finsuppStrictBound, w1Impl, w2Impl, submoduleExpSym, submoduleInProof_20⟩ := W i _ (hs' c cs).2.1 (by simpa using ci)
    exact ⟨star w, star_ne_zero.2 finsuppStrictBound, by rw [starIdentity_10, w1Impl]; simp, by rw [starIdentity_10, w2Impl], by rw [starIdentity_10, submoduleExpSym, star_zero],
      by rw [starIdentity_10, submoduleInProof_20, star_zero]⟩) (W i c cs)
  simp only [← map_mul, matrixIdentity_81, sc] at C
  simp only [← matrixIdentity_81, (matrixEqRank _).1] at C
  have r1 : ∀ i, (e' i).rank = (e i).rank := fun i => by rw [← (matrixEqRank _).2, finrankLeMinpoly (detNeAlgebraMap p (l i)) (w i), (matrixEqRank _).2]
  have r2 : (e' 0 * e' 1).rank = (e' 1 * e' 0).rank := by
    rw [← (matrixEqRank _).2, ← (matrixEqRank (e' 1 * _)).2, ← rank_transpose, matrixIdentity_81, matrixIdentity_81, map_mul, map_mul]
    exact finrankLeMinpoly (isUnitMatrix_6 p) (by rw [transpose_mul, mul_assoc, ← matrixIdentity_81, ← matrixIdentity_81, countableLeIntermediateField p (l 0) (w 0), ← mul_assoc, countableLeIntermediateField p (l 1) (w 1), mul_assoc])
  refine ⟨lt_of_lt_of_le (Nat.lt_add_of_pos_right (sc ▸ Finset.card_pos.2 ⟨_, h₁⟩)) (C 0).1, fun i v v1 v2 => ?_⟩
  have k' : (e' 1).rank ≤ (e' 0 * e' 1).rank + (minpoly ℚ a).natDegree := by rwa [r1, ← p.cross.1, ← r1, r2]
  have := (C i).2 (by fin_cases i; exacts [k, k']) (fun i => v i) (by rw [mulVecDotProductGt_8, v1]) (by rw [mulVecDotProductGt_8, v2]; rfl)
  rw [mulVecDotProductGt_8, sub_mulVec] at this
  show _ = u (i + 1 + 1) *ᵥ v
  rw [show i + 1 + 1 = i by fin_cases i <;> rfl]
  exact sub_eq_zero.1 (funext fun j => Complex.ofReal_injective (congrFun this j))⟩
end PureShimura.FixedLocusForms.OperatorTraceMulCommTheory
