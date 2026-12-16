import P.EffectiveAbelianVarieties.InterpolationDeterminants.AckAddSubgroup
import P.EffectiveAbelianVarieties.InterpolationDeterminants.IsNonarchimedeanForallFinTwo
set_option autoImplicit false

open CanonicalHeights.ProdInterMulProdDiffDegreeSubCTheory in
theorem CanonicalHeights.P.xLeExp_2 (ex : CanonicalHeights.MatrixDetCondition_7) : CanonicalHeights.DetCondition_5 := by
  intro ι Z _ y S p v r k a t g z z' P P' ϖ I differentiableOnIdentity y0Impl hS d d' sp hP h0 h1 cl fr
  have sumLeMul := differentiableOnIdentity.2.1
  obtain ⟨θ, hSubmoduleMembership_3, ξ, hSubmoduleIdentity_69, h⟩ := matrixAddBoundGt sumLeMul (instMulIdentityCard t y) P P' hP (valueNeZero_207 y0Impl t) (Sum.elim z z') h0 h1
  have q := fun i => h (.inl i) _ _ rfl rfl
  have q' := fun i => h (.inr i) _ _ rfl rfl
  simp only [Sum.elim_inl, Sum.elim_inr] at q q'
  have u : ∀ i, z i ∈ S ∧ (θ ^ a) (z i) ≠ 0 := fun i => ⟨(hS i).1, pow_ne_zero a (q i).1⟩
  have u' : ∀ i, z' i ∈ S ∧ (θ ^ a) (z' i) ≠ 0 := fun i => ⟨(hS i).2, pow_ne_zero a (q' i).1⟩
  obtain ⟨M, T, inj, e⟩ := mulEqDiagonal_9 y0Impl u d sp (spanEqPow hSubmoduleMembership_3 a) (spanEqPow hSubmoduleIdentity_69 a)
  have w : ∀ x, v ((ξ ^ a) x / (θ ^ a) x) = v (ξ x / θ x) ^ a := fun x => by
    rw [Pi.pow_apply, Pi.pow_apply, ← div_pow, map_pow]
  have p0 := v.pos h0
  have b0Impl := pow_pos p0 a
  have lo : ∀ i, v ϖ ^ a ≤ v ((ξ ^ a) (z i) / (θ ^ a) (z i)) := fun i => by
    rw [w]
    exact pow_le_pow_left₀ p0.le (q i).2.1 a
  have f := ex v r (CanonicalHeights.finrankLeMinpoly k y S) _ _ M T _ _ ((v ϖ ^ a) ^ (r - I.card)) ((v ϖ ^ a) ^ CanonicalHeights.finrankLeMinpoly k y S) d d' inj
    (fun i => v.pos_iff.1 (b0Impl.trans_le (lo i))) (e z u) (e z' u') (pow_pos b0Impl _) fun J hJImpl =>
      ⟨prodIdentity_2 b0Impl.le (pow_le_one₀ p0.le h1.le) lo (fun i m => by
        have inlInr_2 := mul_pos (subInProof_7 (v := v) (fr i m).1) (subInProof_7 (v := v) (fr i m).2.1)
        rw [w]
        exact one_le_pow₀ ((q i).2.2.2 inlInr_2 (signIdentity inlInr_2 (fr i m).2.2))) J, by
        rw [← hJImpl, ← Finset.prod_const]
        exact Finset.prod_le_prod₀ (fun _ _ => v.nonneg _) fun i _ => by
          rw [w]
          exact pow_le_pow_left₀ (v.nonneg _) ((q' i).2.2.1 (cl i)) a⟩
  have c : I.card ≤ r := I.card_le_univ.trans_eq (Fintype.card_fin r)
  rw [CanonicalHeights.wt, if_pos sumLeMul, Real.log_one] at f
  simp only [Real.log_pow, Nat.cast_sub c] at f
  linarith
