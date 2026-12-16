import P.MixedShimuraVarieties.ThetaFormComparison.OneLeProd

set_option autoImplicit false
noncomputable section
namespace MixedShimuraBounds.commuteInProof
open Matrix Complex PureShimura PureShimura.L MixedShimura.S MvPolynomial
open MixedShimura hiding toLexInProof
open SiegelModularVarieties (Pt toLexInProof idealMvPowerSeries_2 pNeEval spanBound MatrixZModCondition univFilter_2)
open OptimalSubvarieties (co detEqUniv ssImpl rankLeMinpoly elimAddCases Ox)
open SiegelOptimalBounds (E Le ContainsSpecialLinearImpl polynomialIdentity_2 integralBoundEqMin cardLeMinpoly)
open PureShimuraBounds.B
variable {g M R : ℕ} {𝒯 : Finset (Finset (toLexInProof g M))}

theorem computableGt (a : SubmoduleFrameSubalgebraEmbGraphData) (go : MixedSiegelBounds.SubringSubCondition_2) (mu : CardFactorialCondition) : SubringSpanBoundCondition_2 := fun g M r R lv finiteTypeEqSpec => by
  classical
  have G := go g M (lv.mono (by norm_num) le_rfl)
  have l := G.good.maxIdentity
  have H : OptimalSubvarieties.JacobiForms.LstSubgroupCondition := ⟨a.G.f.coeffX, a.G.f.submoduleMatrix_17, a.l.extInProof_7, a.l.extInProof_10, a.l.extInProof_8, a.l.extInProof_9⟩
  have submoduleInProof_8 := a.b.extInProof_2 g r M _ _ G.good
  have c0 := fun (T : Pt (g + r)) t => OptimalSubvarieties.JacobiForms.spanBoundIdentity (M := M) a.b.hB1 (T := T) t
  have m : M ≤ R := (SiegelOptimalBounds.rBound 95 M).trans finiteTypeEqSpec.1
  have hAckBound : ContainsSpecialLinearImpl R := lv.arithmeticAllDegreesForm_3.mono m
  have g1 : g ≤ R := le_self_add.trans finiteTypeEqSpec.2
  have r1 : r ≤ R := le_add_self.trans finiteTypeEqSpec.2
  have M0 := lv.1
  have d0 : ∀ T ∈ detEqUniv g r, 0 < detLaw T := fun T t => t.2.2.det_pos
  refine ⟨_, integralBoundEqMin hAckBound (cardFactorial_2 g1 m).mono, ⟨by positivity, fun β h => ?_⟩, ?_, fun T₁ t₁ => ?_, fun T₁ t₁ => ?_⟩
  · obtain ⟨matrixInProof, p⟩ := (submoduleInProof_8.mem β).1 h
    obtain ⟨γ₀, b, c, d⟩ := H.mulEqSubring matrixInProof
    have k : ∀ T ∈ detEqUniv g r, ∀ s : ℂ, co M (SiegelModularVarieties.arithmeticActionImpl β.1 T) = s • co M T → spanBound M (SiegelModularVarieties.arithmeticActionImpl γ₀.1 (rankLeMinpoly T)) = s • spanBound M (rankLeMinpoly T) :=
      fun T t s hs => funext fun x => by rw [← H.actIdentity_3 d t, ← c0 _ (H.aevalMemO matrixInProof t), hs, Pi.smul_apply, c0 T t]; rfl
    refine ⟨matrixInProof, fun T t => (p T t).imp fun s u => ⟨u.2, ?_⟩⟩
    rw [(H.maxLeMaxRightMap g r).2.2.1 β matrixInProof, H.coeffMembershipEqToBlocks d]
    refine (mu g M _ l).1 γ₀ s _ t.2 (((H.a2 g M _ l).1 γ₀).2 fun τ hτ => ?_) (k T t s u.2)
    obtain ⟨s, x, y⟩ := p _ (H.zModIff hτ 0 isSymm_zero)
    have := k _ (H.zModIff hτ 0 isSymm_zero) s y
    rw [H.subIsSymmEq hτ 0 isSymm_zero] at this
    exact ⟨s, x, this⟩
  · obtain ⟨C, _, _, _, p, -, -, -, s⟩ := sqrtBound l
    exact ⟨C, fun T t => (s _ t.2).1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
      ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => (congrArg _ (c0 T t i)).ge.trans (norm_le_pi_norm _ _)) 4) (d0 T t).le) p)⟩
  · obtain ⟨⟨U, hU, u⟩, w⟩ := submoduleInProof_8.off T₁ t₁
    choose c hc using w
    have grImpl := OptimalSubvarieties.B.RealDepData.univFilter_41 (r := r) ⟨a.G.f.coeffX, a.G.f.submoduleMatrix_17, a.G.f.submoduleCondition_5, a.l.extInProof_7, a.l.extInProof_10, a.l.extInProof_8, a.l.extInProof_9, a.b.extInProof_26, a.b.hB1,
      a.b.conjInProof_41⟩ G
    have cd := G.good.base.card U hU
    obtain ⟨inlInr_2, submoduleMatrix⟩ := ackBoundUnfoldNe g1 finiteTypeEqSpec.1
    generalize OptimalSubvarieties.MonoidSymTheory.matrixValuationSubring g (E 95 M) = N at grImpl inlInr_2 submoduleMatrix
    refine ⟨(4 ^ g + Fintype.card (Ox r)) * N, integralBoundEqMin hAckBound (.mul (.add (.pow .ackBound (.subInProof_2 g1)) (.lamInProof_2 (b := r * r + 1) ?_
      (.add (.mul (.subInProof_2 r1) (.subInProof_2 r1)) .ackBound))) submoduleMatrix.mono), ((∏ x ∈ U, X (none, x)) * ∏ o, X (o, c o)) ^ N, .pow (.mul ?_ ?_) N, ?_,
      2 ^ N, fun T t i j => ?_⟩
    · rw [Fintype.card_option]
      exact Nat.succ_le_succ ((Fintype.card_subtype_le _).trans_eq (by simp))
    · simpa [cd] using IsHomogeneous.prod U _ (fun _ => 1) fun x _ => isHomogeneous_X ℂ ((none, x) : elimAddCases g r M)
    · simpa using IsHomogeneous.prod Finset.univ _ (fun _ => 1) fun o _ => isHomogeneous_X ℂ ((o, c o) : elimAddCases g r M)
    · simpa only [map_pow, map_mul, map_prod, eval_X] using pow_ne_zero N (mul_ne_zero u (Finset.prod_ne_zero_iff.2 fun o _ => hc o))
    simp only [map_pow, map_mul, map_prod, eval_X, norm_pow, norm_mul]
    rw [norm_prod Finset.univ]
    have p1 : ‖∏ x ∈ U, co M T (none, x)‖ ≤ ‖co M T‖ ^ 4 ^ g := by
      rw [norm_prod, ← cd, ← Finset.prod_const]
      gcongr
      exact norm_le_pi_norm _ _
    have p0 := norm_nonneg (∏ x ∈ U, co M T (none, x))
    replace grImpl := fun Y y k k' => grImpl T t U hU Y y k k' i j
    generalize ‖∏ x ∈ U, co M T (none, x)‖ = p at *
    by_cases z : p * ∏ o, ‖co M T (o, c o)‖ = 0
    · rw [z, zero_pow inlInr_2, mul_zero]; positivity
    replace p0 := p0.lt_of_ne' (left_ne_zero_of_mul z)
    have z0 := fun o => (norm_nonneg _).lt_of_ne' (Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul z) o (Finset.mem_univ o))
    have A := (one_le_div p0).2 p1
    have B := fun o => (one_le_div (z0 o)).2 (norm_le_pi_norm (co M T) (o, c o))
    have B1Impl := oneLeProd_2 Finset.univ B
    have y2 : 2 ≤ 2 * (‖co M T‖ ^ 4 ^ g / p) * ∏ o, ‖co M T‖ / ‖co M T (o, c o)‖ := by nlinarith
    refine (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (grImpl _ y2 ((div_le_iff₀ p0).1 (by nlinarith)) fun o =>
      ((div_le_iff₀ (z0 o)).1 ?_).trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm (fun c => co M T (o, c)) _) (by linarith))))
      (by positivity)).trans_eq ?_
    · refine le_trans ?_ (le_mul_of_one_le_left (by linarith) (by linarith))
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ o)]
      exact le_mul_of_one_le_right (by linarith [B o]) (oneLeProd_2 _ B)
    · rw [Real.exp_nat_mul, Real.exp_log (by linarith), ← mul_pow, pow_mul, ← mul_pow, mul_mul_mul_comm, ← Finset.prod_mul_distrib,
        mul_assoc 2, div_mul_cancel₀ _ p0.ne', Finset.prod_congr rfl fun o _ => div_mul_cancel₀ _ (z0 o).ne', Finset.prod_const, pow_add,
        mul_assoc, Finset.card_univ]
  · obtain ⟨⟨U, hU, u⟩, -⟩ := submoduleInProof_8.off T₁ t₁
    have cd := G.good.base.card U hU
    refine ⟨U, cd.trans_le (integralBoundEqMin hAckBound (.pow .ackBound (.subInProof_2 g1))), u, fun k A => ?_⟩
    obtain ⟨K, hK⟩ := spanBoundLeK l hU k
    choose C C0 hC using fun x => (OptimalSubvarieties.JacobiForms.valuationSubringGt H a.b.hB1 G.good submoduleInProof_8 x).valuationLePow
    obtain ⟨K', mvPolynomialInProof, k1Impl⟩ : ∃ K' : ℝ, 0 ≤ K' ∧ ∀ x, C x * Real.exp (2 * Real.pi * (∑ i, ∑ j, |(OptimalSubvarieties.JacobiForms.evalGtIdentity x.1 i j : ℝ)|) * A) ≤ K' :=
      have := fun x (_ : x ∈ Finset.univ) => mul_nonneg (C0 x) (Real.exp_pos (2 * Real.pi * (∑ i, ∑ j, |(OptimalSubvarieties.JacobiForms.evalGtIdentity x.1 i j : ℝ)|) * A)).le
      ⟨_, Finset.sum_nonneg this, fun x => Finset.single_le_sum this (Finset.mem_univ x)⟩
    refine ⟨(K' ^ k) ^ 4 * K, fun T t b => le_trans ?_ (mul_le_mul_of_nonneg_left (hK _ t.2) (by positivity))⟩
    have : ‖co M T‖ ≤ K' * ‖spanBound M (rankLeMinpoly T)‖ := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun x => (hC x T t).trans (by
      rw [pow_one, mul_right_comm]
      exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left (OptimalSubvarieties.JacobiForms.normLeExp_14 _ _ b) (C0 x)).trans (k1Impl x)) (norm_nonneg _))
    rw [← mul_assoc, ← mul_pow, mul_left_comm, ← mul_pow, cd]
    simp only [c0 T t]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) this _) (norm_nonneg _)) 4) (pow_pos (d0 T t) _).le

end MixedShimuraBounds.commuteInProof
