import P.PureShimuraBounds.AlgebraicPointConditions.ArithmeticActionSubmodule
import P.InvariantKernelsAndNorms.InvariantDistanceBounds.TendstoUniformlyOnHasSum

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.SubgroupEqDivIffTheory.EvalSubmoduleCondition
open PureShimura PureShimura.mvPolynomialInProof_2 Set Pointwise PureShimuraBounds.B.toLexInProof
attribute [local instance] measureInProof_2

theorem maxIdentity (lv : PureShimura.F.CanonicalHeightsImpl) (isHomogeneousIdentity : MatrixIsHomogeneousCondition) (fr : SubringAddSubgroupCondition) (evalEqOne : B.GaussianRealDistCondition) (finrankEqProd : B.SubgroupMemPtsCondition) : EtaleCoordinatesIsOpenCondition :=
    fun D M s r θ ζ b₀ b C C' κ M0 M3Impl finsuppAntidiagIffDegree ge hb padicAlgCl_21 fs hC Γ ixImpl V comapIffValuation r' Θ δ d e K e0 fg _ co matrixInProof_23 => by
  classical
  have g1 : Γ ≤ D.subMembership 1 := fun γ g => subMembershipMembership lv (ixImpl.1 γ g)
  obtain ⟨Λ, l1, l2Impl, expLeNorm, logLeMul⟩ := prodIdentity_2 (Λ := D.subMembership M) g1 (fun _ u => subMembershipMembership lv (subgroupEquiv_2 lv u)) (idealEqLog lv)
  obtain ⟨T, t1, t2⟩ := ixImpl.2
  obtain ⟨-, T', hBLeMax, hCLeMax⟩ := PureShimuraBounds.F.index (D := D) lv M0
  obtain ⟨N, U, n1, n2Impl, toNNRealSubmodule, powBoundInProof_3, addLePow⟩ := sMemEval (H := D.subMembership 1) (fun γ g => t2 γ (subgroupEquiv_2 lv g)) fun γ g => hCLeMax γ (subgroupEquiv_2 lv g)
  have i : Index D.L D.y₀ N b := ⟨fun γ g => ixImpl.1 γ (n1 g), U, powBoundInProof_3.trans ((Nat.factorial_le (Nat.mul_le_mul t1 hBLeMax)).trans (by omega)),
    fun γ g => addLePow γ (subMembershipMembership lv g)⟩
  obtain ⟨P, -, p⟩ := cardLeIntermediateField lv isHomogeneousIdentity evalEqOne finrankEqProd i ixImpl n1 toNNRealSubmodule
  obtain ⟨Q, q1Impl, q⟩ := cardLeIntermediateField lv isHomogeneousIdentity evalEqOne finrankEqProd i (R := s) ⟨fun γ g => subgroupEquiv_2 lv (expLeNorm g), T, t1, fun γ g => (t2 γ g).imp fun _ u => ⟨u.1, l1 u.2⟩⟩
    (n1.trans l1) toNNRealSubmodule
  obtain ⟨ι, _, o, oneMemPow, -, powBoundInProof, oneBound, mulBoundInProof_4⟩ := qIdentity_8 (Λ := D.subMembership M) fun γ g => t2 γ (subgroupEquiv_2 lv g)
  obtain ⟨k, k1Impl, k2Impl⟩ := co.form
  obtain ⟨k₀, -, -, k3, -⟩ := finsuppAntidiagIffDegree.form
  have kf : ∀ i, CutOutInWeight D.L D.y₀ N (s * δ) (o i • V) := fun i =>
    (q.isNonarchimedeanFactorial (q.c.km (Nat.mul_le_mul_right δ k1Impl) (cutOutInWeight_2 (fun i => valuationLeOne_2 (le_inf n1 n2Impl) (k2Impl i)) matrixInProof_23))).1 _ (l2Impl (powBoundInProof i))
  have idealInProof_6 := p.inv comapIffValuation
  have lamGt : ∀ m, rangeLeStar Λ (univPowersetCard (o · • V) m) ⊆ univPowersetCard (o · • V) m := by
    rintro m _ ⟨μ, u, x, h, rfl⟩
    refine cardIffImageMem (fun i i' => (o i')⁻¹ * (μ * o i) ∈ Γ) (fun i w => ?_) (fun i₁ i₂ i' a c => mulBoundInProof_4 _ _ ?_) h
    · obtain ⟨β, a, γ, c, z⟩ := logLeMul _ (mul_mem u (l2Impl (powBoundInProof i)))
      obtain ⟨i', v⟩ := oneBound β a
      have v' : (o i')⁻¹ * (μ * o i) ∈ Γ := by rw [z, ← mul_assoc]; exact mul_mem v c
      exact ⟨i', v', by rw [← smulEqMatrix idealInProof_6 v', mul_smul]; exact smul_mem_smul_set w⟩
    · simpa [mul_assoc] using mul_mem (inv_mem a) c
  have mvPolynomialLeFinrank := fun m (h : m ∈ Finset.Icc 1 s) =>
    have isUnitDet_3 : CutOutInWeight D.L D.y₀ Λ (b ^ 3 * δ) (univPowersetCard (o · • V) m) := (lamGt m).antisymm wInclusion_2 ▸ q.c'.km (by
      rw [Finset.card_powersetCard, pow_succ b 2, mul_assoc, ← mul_assoc _ s]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right _ ((Nat.choose_le_two_pow _ _).trans
        (Nat.pow_le_pow_right two_pos (oneMemPow.trans t1)))).trans (by omega)))) (q.isNonarchimedeanFactorial (cutOutInWeightMembership fr (Finset.univ.powersetCard m) fun B u =>
          q.powEqMul_2 kf ((Finset.mem_Icc.1 h).1.trans_eq (Finset.mem_powersetCard.1 u).2.symm))).2
    fs Λ l2Impl expLeNorm _ _ d e K e0 fg isUnitDet_3 fun σ f x h => by
      have minInProof : x ∈ D.X := isUnitDet_3.elim fun _ z => (z.2.le h).1
      have m := fun i => arithmeticActionMembership lv (inv_mem (powBoundInProof i)) minInProof
      obtain ⟨x', x1, x2Impl, -⟩ := co.rat σ f x minInProof
      refine ⟨x', cardIffImageMem (fun i i' => (σ ∘ ·) '' cone D.L D.y₀ Θ {arithmeticAction (o i)⁻¹ x} = cone D.L D.y₀ Θ {arithmeticAction (o i')⁻¹ x'}) (fun i w => ?_)
        (fun i₁ i₂ i' a c => ?_) h, x2Impl⟩
      · obtain ⟨y', y1Impl, y2, hRLeY⟩ := co.rat σ f _ (m i)
        obtain ⟨β, a, rfl⟩ := finsuppAntidiagIffDegree.sep y' y1Impl x' x1 (y2.symm.trans ((congrArg _ (coneIdentity_39 lv k3 le_rfl (inv_mem (powBoundInProof i)) x)).trans x2Impl))
        obtain ⟨i', c⟩ := oneBound β a
        refine ⟨i', hRLeY.trans ?_, ?_⟩
        · rw [← arithmeticActionIdentity]
          exact (coneIdentity_39 lv k2Impl inf_le_right (Subgroup.mem_inf.2 ⟨c, mul_mem (inv_mem (powBoundInProof i')) a⟩) y').symm
        · rw [← smulEqMatrix idealInProof_6 c]
          exact smul_mem_smul_set (vMembership_26 matrixInProof_23 f (mem_smul_set_iff_inv_smul_mem.1 w) y1Impl hRLeY)
      obtain ⟨ε, a1, a2⟩ := co.sep _ (m i₁) _ (m i₂) (image_injective.2 σ.injective.comp_left (a.trans c.symm))
      rw [Subgroup.mem_inf] at a1
      have : o i₂ * (ε * (o i₁)⁻¹) = 1 := congrArg Subtype.val (AutomorphicForms.P.vEqAlgebraicIndependent lv M3Impl minInProof ⟨_, mul_mem (powBoundInProof i₂) (mul_mem a1.2 (inv_mem (powBoundInProof i₁)))⟩ (by
        rw [arithmeticActionIdentity, arithmeticActionIdentity, ← a2]; exact smul_inv_smul (o i₂) x))
      exact (mulBoundInProof_4 _ _ (by rw [inv_eq_of_mul_eq_one_right this, inv_mul_cancel_right]; exact a1.1)).symm
  obtain ⟨i₀, z⟩ := oneBound 1 (one_mem _)
  have a := fun W (w : W ∈ {W | Optimal D.L D.y₀ Γ V W}) => (p.lift comapIffValuation w).imp fun y u => And.intro u.1.1 (And.intro u.2
    ((q.opt (y := y) kf i₀ (((one_smul _ V).symm.trans (smulEqMatrix idealInProof_6 z)) ▸ u.1) lamGt).imp fun m v =>
      And.intro (Finset.mem_Icc.2 ⟨v.1, v.2.1.trans (oneMemPow.trans t1)⟩) v.2.2))
  have b1Impl : 1 ≤ b := by have := Nat.factorial_pos (s * M ^ D.n ^ 2); omega
  have b2Impl : s ≤ b := (Nat.le_mul_of_pos_left s (Nat.two_pow_pos s)).trans (by omega)
  have c1 : ∀ e, (b : ℝ) ^ 2 * C (b ^ 3 * δ) e ≤ C' δ e := fun e => by exact_mod_cast hC δ e
  have c2 : (1 : ℝ) ≤ b := by exact_mod_cast b1Impl
  have c3Impl : 0 ≤ C (b ^ 3 * δ) e * (d : ℝ) ^ (1 / (e : ℝ)) := by positivity
  have ofNatCond := (mul_assoc _ _ _).ge.trans (mul_le_mul_of_nonneg_right (c1 e) (Real.rpow_nonneg d.cast_nonneg (1 / (e : ℝ))))
  obtain ⟨f1, f2⟩ := q.logLeFinrank a fun m h => ⟨(mvPolynomialLeFinrank m h).1, Nat.le_floor (mvPolynomialLeFinrank m h).2.1⟩
  refine ⟨f1, le_trans ?_ ofNatCond, fun W w => ?_⟩
  · refine (Nat.cast_le.2 (f2.trans (Nat.mul_le_mul b2Impl (Nat.mul_le_mul_right _ q1Impl)))).trans ?_
    rw [← mul_assoc, ← pow_two, Nat.cast_mul, Nat.cast_pow]
    exact mul_le_mul_of_nonneg_left (Nat.floor_le c3Impl) (by positivity)
  obtain ⟨y, u, rfl, m, h, w'⟩ := a W w
  obtain ⟨⟨_, ⟨𝒢, z1Impl, rfl⟩, z2Impl⟩, _, s1, A, a1, a2, rfl⟩ := (mvPolynomialLeFinrank m h).2.2 _ w'
  obtain ⟨-, -, ssImpl, -, le⟩ := evalEqOne D N (isIntegralDistinct i)
  obtain ⟨S₀, s0⟩ := le y u
  obtain ⟨_, _, -, x, ne, -⟩ := u.2.1.mono (wInclusion_2.trans s1.1.2)
  obtain ⟨t, t3Impl, rfl⟩ := q.algebraicIndependentEqZero (ssImpl _ s0.1.1) (ssImpl _ ⟨_, a2, ⟨x, ne⟩, rfl⟩) (((q.natDegreeEqZeroLocus u s0).unique s1).trans (equivMulRight (n1.trans l1) _).symm)
  obtain ⟨t', u1, primrecGtUnpair, wittVector⟩ := powMembership_28 lv ge ixImpl (expLeNorm (q.t t t3Impl))
  refine ⟨⟨_, ⟨𝒢, fun P m => ⟨(z1Impl P m).1.trans ((le_mul_of_one_le_left c3Impl (one_le_pow₀ c2)).trans ofNatCond), (z1Impl P m).2⟩, rfl⟩,
    q.comp p u l1 (fun Y c g => ?_) z2Impl⟩, _, p.natDegreeEqZeroLocus u s0, ?_⟩
  · rintro _ ⟨μ, v₀, x, j, rfl⟩
    obtain ⟨β, v, γ, v', rfl⟩ := logLeMul μ v₀
    have := g (p.inv c ⟨γ, v', x, j, rfl⟩)
    rw [mul_smul]
    exact ⟨arithmeticActionMembership lv v this.1, fun P m x w => this.2 P m x ((coneIdentity_39 lv k3 le_rfl v _).le w)⟩
  refine Eq.subst (motive := ComplexityAtMost D.L D.y₀ Γ _) ((mulMemMulSmulMem wittVector).symm.trans ((congrArg (rangeLeStar Γ) (smul_smul (t * t'⁻¹) t' _)).trans ?_))
    (arithmeticActionSubmodule lv u1 primrecGtUnpair a1 a2 ?_)
  · rw [inv_mul_cancel_right]
    exact ((congrArg (fixedFieldMemIcc Γ) (subgroupIdentity_2 toNNRealSubmodule (expLeNorm (q.t t t3Impl)) _)).trans (equivMulRight n1 _)).symm
  have n : D.n * (D.n * b₀ + 1) ^ s ≤ (b ^ 2) ^ κ := by
    refine le_trans ?_ ((Nat.le_self_pow two_ne_zero b).trans (Nat.le_self_pow padicAlgCl_21.ne' _))
    exact (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) s)).trans ((pow_succ' (D.n * b₀ + D.n + 1) s).ge.trans (by omega))
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right (show _ ≤ ((b : ℝ) ^ 2) ^ κ by exact_mod_cast n) (by positivity)).trans ?_
  rw [← mul_pow, ← mul_assoc]
  exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right (c1 1) d.cast_nonneg) κ
end PureShimuraBounds.SubgroupEqDivIffTheory.EvalSubmoduleCondition
