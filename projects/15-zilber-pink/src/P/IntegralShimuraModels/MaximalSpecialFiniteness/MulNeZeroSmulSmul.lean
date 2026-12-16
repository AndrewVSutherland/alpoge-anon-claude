import P.IntegralShimuraModels.HeckeFrobenius.HasSubstOfConstantCoeffZeroMvPowerSeries
set_option autoImplicit false
set_option pp.maxSteps 25
noncomputable section
namespace PureShimura.HeckeFrobenius.MatrixDetCondition
open Matrix MvPowerSeries PureShimura.GradedRingModels PureShimura.GradedRingModels.subgroupInProof PureShimura.IntegralExpansions
variable {T : subgroupInProof} {m : T.AlgebraicNumbersMatrixIntermediate} {V : ValuationSubring ℂ} {p : ℕ} {x : T.X} {I : toLexInProof m} {τ : matrixInProof_7 T}

theorem mulNeZeroSmulSmul_2 (u0 : U0Impl) (matrixMembership : FinrankValuationConditionCondition) (normedFieldEqNorm : cardOnePoint) (sub : GeneralTypeIsAlgebraicCondition) (subringSubtype : SubalgebraSubmoduleSubmodule) (rangeGam : RationalPointAlgebraicNumbers) (leAntisymmFderivIdentity : IsIntegralMatrixCondition) (new : SubringCoprimeCondition) : SubmoduleValuationCondition_2 := by
  intro T m V p G s g Φ x I τ A π S₀ colIdentity mp x1 dt o le integrableGt pi hS
  obtain ⟨⟨c, aevalMemSubmodule⟩, ⟨pb, fx⟩, fr⟩ := colIdentity
  obtain ⟨γ, g1, g2⟩ := gam matrixMembership T
  obtain ⟨k, hk, n⟩ := valueNeZero_89 c
  obtain ⟨lt, hAlgebraMapNeZero_2, isUnitInProof_122⟩ := valuationDistinct_7 G pi
  have p0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 G.1.ne_zero
  have ex : ∀ f, T.ev x (Φ f) = T.ev x f := fun f => by rw [pb, fx]
  have rNeEval := (rangeGam T m V p G x I τ c).1 aevalMemSubmodule
  obtain ⟨S, hs⟩ : ∃ S : Subring ℂ, ∀ a, a ∈ S ↔ a ∈ V ∧ a ∈ AlgebraicNumbersImpl := ⟨V.toSubring ⊓ AlgebraicNumbersImpl.toSubfield.toSubring, fun _ => Iff.rfl⟩
  obtain ⟨l, -, l1, l2Impl, expLeNorm⟩ := constantCoeffEqAdd (S := S) (a := (Fin.cons 0 .X : Fin (T.n + 1) → MvPowerSeries (Fin T.n) ℂ))
    (Fin.cases (map_zero _) constantCoeff_X) (Fin.cases (zero_mem _) sublatticeSubMembership_13)
  obtain ⟨τ', hτ⟩ : ∃ τ' : T.R →ₐ[AlgebraicNumbersImpl] MvPowerSeries (Fin T.n) ℂ, ∀ f, τ' f = l (τ f) := ⟨l.comp τ, fun _ => rfl⟩
  have t0 : τ' (m.z (I 0)) = 1 := by rw [hτ, c.2.2.2, expLeNorm, x1, map_one]; exact add_zero _
  have tb : ∀ b : Fin T.n, τ' (m.z (I b.succ)) = C (T.ev x (m.z (I b.succ))) + .X b := fun b => by rw [hτ, c.2.2.2, expLeNorm]; rfl
  have algebraMapIdentity_3 : ∀ f, constantCoeff (τ' f) = T.ev x f := fun f => by rw [hτ, l1, c.2.2.1]
  have evalAtomInProof : ∀ {f}, subringInProof_21 V (τ f) → τ' f ∈ sublatticeSub S _ := fun {f} h => hτ f ▸ l2Impl _ (sublatticeSubIffCoeff.2 fun a => (hs _).2 ⟨h a, rNeEval f a⟩)
  have t1 : ∀ (b : Fin T.n) f, coeff (.single b 1) (τ' f) = coeff (.single b.succ 1) (τ f) := fun b f => by
    have : coeff (.single b 1) (τ' f) = ∑ b', coeff (.single b' 1) (τ f) * coeff (.single b 1) (τ' (m.z (I b'))) :=
      pderivEqTotalDegree u0 G c (.mk' (fun f => coeff (.single b 1) (τ' f)) fun f g => by simp only [map_add]) (fun f g => by
        simp only [AddMonoidHom.mk'_apply, map_mul, coeffEqConstantCoeff_2, algebraMapIdentity_3]) (fun a => by simp only [AddMonoidHom.mk'_apply, algebraMapIdentity_187, coeffEqZero_50]) f
    rw [this, Fin.sum_univ_succ, t0, ← map_one C, coeffEqZero_50]
    simp [tb, coeffEqZero_50, coeffIdentity_160]
  obtain ⟨h', h1, h2⟩ := mulEqOne_81 (evalAtomInProof (fr (I 0)).1) (by rw [algebraMapIdentity_3, ex, x1])
  have h3 : constantCoeff h' = 1 := by simpa only [map_mul, algebraMapIdentity_3, ex, x1, one_mul, map_one] using congrArg constantCoeff h2
  have hψ : ∀ b : Fin T.n, ∃ ψ ∈ sublatticeSub S (Fin T.n), MvPowerSeries.X b ^ p + p • ψ =
      τ' (Φ (m.z (I b.succ))) * h' - C (T.ev x (m.z (I b.succ))) := fun b => by
    obtain ⟨N, n1, n2Impl⟩ : ∃ N ∈ sublatticeSub S (Fin T.n), p * N = τ' (Φ (m.z (I b.succ)) * m.z (I 0) ^ p - Φ (m.z (I 0)) * m.z (I b.succ) ^ p) :=
      ⟨l (τ (Φ (m.z (I b.succ)) * m.z (I 0) ^ p - Φ (m.z (I 0)) * m.z (I b.succ) ^ p) * C (p : ℂ)⁻¹), l2Impl _ (sublatticeSubIffCoeff.2 fun a => (hs _).2 (by
        rw [coeff_mul_C, ← div_eq_mul_inv]; exact ⟨mp _ _ a, div_mem (rNeEval _ a) (natCast_mem _ p)⟩)), by
        rw [hτ, ← map_natCast l, ← map_mul, mul_left_comm, ← map_natCast C, ← map_mul, mul_inv_cancel₀ p0, map_one, mul_one]⟩
    have toNNRealSubmodule := congrArg (fun F => (C (constantCoeff F) : MvPowerSeries (Fin T.n) ℂ)) n2Impl
    simp only [map_mul, map_sub, map_pow, map_natCast, algebraMapIdentity_3, ex, x1, map_one] at toNNRealSubmodule
    simp only [map_mul, map_sub, map_pow, t0, tb] at n2Impl
    have a1 : C (T.ev x (m.z (I b.succ))) ∈ sublatticeSub S (Fin T.n) := sublatticeSubMembership_14 ((hs _).2 ⟨c.1.1 _, aevalMemSubmodule _⟩)
    obtain ⟨r, hr⟩ := exists_add_pow_prime_eq G.1 (⟨_, a1⟩ : sublatticeSub S (Fin T.n)) ⟨_, sublatticeSubMembership_13 b⟩
    replace hr : (C (T.ev x (m.z (I b.succ))) + MvPowerSeries.X b) ^ p = C (T.ev x (m.z (I b.succ))) ^ p + MvPowerSeries.X b ^ p +
      (p : MvPowerSeries (Fin T.n) ℂ) * C (T.ev x (m.z (I b.succ))) * MvPowerSeries.X b * r.1 := congrArg Subtype.val hr
    refine ⟨_, add_mem (sub_mem (mul_mem n1 h1) (sublatticeSubMembership_14 (a := constantCoeff N) (sublatticeSubIffCoeff.1 n1 0))) (mul_mem (mul_mem a1 (sublatticeSubMembership_13 b)) r.2), ?_⟩
    rw [nsmul_eq_mul]
    linear_combination h' * n2Impl - toNNRealSubmodule - (C (T.ev x (m.z (I b.succ))) + MvPowerSeries.X b) ^ p * h2 - hr
  choose ψ q1Impl q2Impl using hψ
  have q3Impl : ∀ b, constantCoeff (MvPowerSeries.X b ^ p + p • ψ b) = 0 := fun b => by
    simp only [q2Impl, map_sub, map_mul, algebraMapIdentity_3, ex, h3, constantCoeff_C, mul_one, sub_self]
  have q4Impl : ∀ b d, coeff (.single d 1) (ψ b) = ((p : ℂ)⁻¹ • zilberPinkConjectureEqToL x I τ Φ) b d := fun b d => by
    have a := congrArg (coeff (.single d 1)) (q2Impl b)
    have a' := congrArg (coeff (.single d 1)) h2
    rw [map_add, coeff_X_pow, if_neg (fun e => G.1.one_lt.ne (by simpa using congrArg Finsupp.degree e)), map_nsmul, map_sub,
      coeffEqZero_50, coeffEqConstantCoeff_2, algebraMapIdentity_3, ex, h3, t1, nsmul_eq_mul] at a
    rw [coeffEqConstantCoeff_2, algebraMapIdentity_3, ex, x1, h3, t1, ← map_one C, coeffEqZero_50] at a'
    refine (eq_inv_mul_iff_mul_eq₀ p0).2 ?_
    rw [zilberPinkConjectureEqToL, of_apply]
    linear_combination a + T.ev x (m.z (I b.succ)) * a'
  obtain ⟨ε, e1, e2, e3Impl⟩ := new V p T.n π ψ S₀ (sublatticeSub S _) G.1 lt pi (fun F => sublatticeSubIffCoeff.trans ((forall_congr' fun a => hs _).trans forall_and))
    (fun b => ⟨q1Impl b, by simpa [G.1.ne_zero] using q3Impl b, (hS b).1, (hS b).2.1, by simp only [q4Impl]; exact (hS b).2.2⟩)
    (by simp only [q4Impl]; exact dt)
  have bAImpl : ∀ f ∈ T.aevalEqU A, ∃ j : ℕ, p ^ j * f ∈ m.B V A := fun f h => ((normedFieldEqNorm T m V p G).2.1 f).1.imp fun j i =>
    Subring.subset_closure ⟨fun a k => by rw [map_mul, map_pow, map_natCast, h a k], i⟩
  obtain ⟨a, ha⟩ : ∃ a : T.R →ₐ[AlgebraicNumbersImpl] ℂ, ∀ f h, a f = ε ⟨τ' f, h⟩ := by
    obtain ⟨a, ha⟩ := existsIntegralClosureSubtype ((sublatticeSub S _).comap τ'.toRingHom) (ε.comp (τ'.toRingHom.restrict _ _ fun _ h => h)) (p := p)
      (map_natCast (algebraMap AlgebraicNumbersImpl T.R) p ▸ (Nat.cast_ne_zero.2 G.1.ne_zero : (p : AlgebraicNumbersImpl) ≠ 0).isUnit.map _) p0 fun f =>
        ((normedFieldEqNorm T m V p G).2.1 f).1.imp fun j i => i.map_of_comp_eq (Subring.inclusion fun f h => evalAtomInProof (integrableGt f (fMembership_2 le h)))
          (RingHom.id _) rfl
    refine ⟨⟨a, fun d => ?_⟩, fun f h => ha ⟨f, h⟩⟩
    obtain ⟨j, hj⟩ := bAImpl _ fun a _ => (T.ρ a).commutes d
    have := (ha ⟨_, evalAtomInProof (integrableGt _ hj)⟩).trans (e1 _ (p ^ j * d.1) (show τ' (p ^ j * algebraMap AlgebraicNumbersImpl T.R d) = _ by
      simp only [map_mul, map_pow, map_natCast, algebraMapIdentity_187]))
    simp only [map_mul, map_pow, map_natCast] at this
    exact mul_left_cancel₀ (pow_ne_zero j p0) this
  obtain ⟨L, hLNonneg, L1, L2, SubmoduleFinrankCondition⟩ := constantCoeffEqAdd q3Impl fun b => add_mem (pow_mem (sublatticeSubMembership_13 b) p) (nsmul_mem (q1Impl b) p)
  have sc : ∀ {B : Type} [CommRing B] [Algebra AlgebraicNumbersImpl B] (b : T.R →ₐ[AlgebraicNumbersImpl] B) (t : B) j u, T.matrixInProof_16 j u →
      (Polynomial.aevalTower b t).comp γ u = b u * t ^ j := fun b t j u d =>
    (congrArg (Polynomial.aevalTower b t) (g2 j u d)).trans (Polynomial.eval₂_monomial _ _)
  have key : ∀ j u, T.matrixInProof_16 j u → τ' (Φ u) * h' ^ j = L (τ' u) := fun j u d => by
    refine (sc (τ'.comp Φ.toAlgHom) h' j u d).symm.trans ((sub T m V p G k hk x I τ n c.2.2 _ _ (fun f => ?_) u).trans
      (Eq.trans ?_ (sub T m V p G k hk x I τ n c.2.2 _ (L.comp τ') (fun f => (L1 _).trans (algebraMapIdentity_3 f)) u).symm))
    · exact (Polynomial.hom_eval₂ (γ f) _ constantCoeff h').trans ((congrArg₂ (fun a b => (γ f).eval₂ a b)
        (RingHom.ext fun f => (algebraMapIdentity_3 _).trans (ex f)) h3).trans (g1 f x))
    · refine congrArg (subst · (τ u)) (funext fun b => congrArg (· - _) ((sc _ _ 1 _ (m.z1Impl _)).trans ?_))
      show τ' (Φ _) * h' ^ 1 = L (τ' _)
      refine Fin.cases ?_ (fun b => ?_) b
      · rw [t0, map_one, pow_one, h2]
      · rw [tb, SubmoduleFinrankCondition, q2Impl, pow_one, add_sub_cancel]
  obtain ⟨t, ht⟩ : ∃ t, t = ε ⟨h', h1⟩ := ⟨_, rfl⟩
  have submatrixEqMul : ∀ j, ∀ u ∈ m.B V A, T.matrixInProof_16 j u → a (Φ u) * t ^ j = T.ev x u := fun j u b d => by
    have mem : τ' (Φ u) ∈ sublatticeSub S _ := by
      rw [← mul_one (τ' _), ← one_pow j, ← h2, mul_pow, mul_left_comm, key j u d]
      exact mul_mem (pow_mem (evalAtomInProof (fr _).1) j) (L2 _ (evalAtomInProof (integrableGt u b)))
    rw [ha _ mem, ht, ← map_pow ε, ← map_mul ε, ← algebraMapIdentity_3]
    exact e2 _ ⟨_, evalAtomInProof (integrableGt u b)⟩ ((key j u d).trans (hLNonneg _))
  have mulLeCast := fun i => submatrixEqMul 1 _ (fMembership_2 le (onePointSubfield m V i).2) (m.z1Impl i)
  have hZeroLtOneDistinct : t ≠ 0 := fun z => by
    have := (mulLeCast (I 0)).trans x1
    rw [z, pow_one, mul_zero] at this
    exact zero_ne_one this
  have logBound_4 : t ∈ AlgebraicNumbersImpl := by
    have := isAlgebraicAdjoin_2 normedFieldEqNorm G ((Polynomial.aevalTower (a.comp Φ.toAlgHom) t).comp γ) (fun i => Set.mem_of_eq_of_mem
      ((sc _ _ 1 _ (m.z1Impl i)).trans (mulLeCast i)) (aevalMemSubmodule i)) (Φ.symm (m.z (I 0)))
    rwa [sc _ _ 1 _ (matrixInProof_237 (s := s⁻¹) (g := g⁻¹) (fun y f => by
      rw [← Φ.apply_symm_apply f, pb, T.mvPolynomialNeAeval, smul_inv_smul, smul_inv_smul, Φ.symm_apply_apply]) (m.z1Impl _)), show a.comp Φ.toAlgHom
        (Φ.symm _) = 1 from (congrArg a (Φ.apply_symm_apply _)).trans ((ha _ (t0 ▸ one_mem _)).trans (e1 _ 1
          (t0.trans (map_one C).symm))), one_mul, pow_one] at this
  have aMembership : ∀ f, a f ∈ AlgebraicNumbersImpl := fun f => Φ.apply_symm_apply f ▸ isAlgebraicAdjoin_2 normedFieldEqNorm G (a.comp Φ.toAlgHom) (fun i => Set.mem_of_eq_of_mem
    (eq_div_of_mul_eq (pow_ne_zero 1 hZeroLtOneDistinct) (mulLeCast i)) (div_mem (aevalMemSubmodule i) (pow_mem logBound_4 1))) (Φ.symm f)
  have evalMemMul : ∀ f, subringInProof_21 V (τ f) → V.valuation ((a f - T.ev x f) / π - ∑ d : Fin T.n, coeff (.single d.succ 1) (τ f) * S₀ d) < 1 :=
    fun f h => by simpa only [← ha, algebraMapIdentity_3, t1] using e3Impl ⟨_, evalAtomInProof h⟩ (ha f _ ▸ aMembership f)
  obtain ⟨y, hy⟩ := (subringSubtype T m _ ((T.up A o).2.1 _ ((T.up A o).2.2 g⁻¹))).2 a (c.1.2.imp fun d e => ⟨e.1, fun z => by
    have i := integrableGt (m.optionEquivLeftEqZero d) (fMembership_2 le (prod_mem fun i _ => pow_mem (onePointSubfield m V i).2 _))
    have := mulMemNonunits isUnitInProof_122 (add_mem (matrixMembership_7 (evalMemMul _ i)) (sum_mem fun d (_ : d ∈ Finset.univ) => mul_mem (i (.single d.succ 1)) (hS d).1))
    rw [sub_add_cancel, mul_div_cancel₀ _ hAlgebraMapNeZero_2, z, zero_sub, Valuation.map_neg] at this
    exact this.ne e.2⟩)
  have y1Impl : ∀ f ∈ T.aevalEqU A, T.ev y f = a f := fun f h => (hy f fun b k => h b k.1).symm
  have coeffEqSign := fun f => ((leAntisymmFderivIdentity T m V p G).2 A f).1.1
  refine ⟨y, (m.sep A o le x ((Units.mk0 t hZeroLtOneDistinct * s) • g • y) fun f h => ?_).imp fun b e => ⟨e.1, _, e.2⟩,
    fun i => y1Impl _ (coeffEqSign _ (fMembership_2 le (onePointSubfield m V i).2)).1 ▸ aMembership _, fun f h i => y1Impl f h ▸ evalMemMul f i⟩
  obtain ⟨j, hj⟩ := bAImpl f h
  obtain ⟨N, u, u1, primrecGtUnpair⟩ := ((leAntisymmFderivIdentity T m V p G).2 A _).2 hj
  have : T.ev ((Units.mk0 t hZeroLtOneDistinct * s) • g • y) (p ^ j * f) = T.ev x (p ^ j * f) := by
    rw [primrecGtUnpair, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_smul, ← submatrixEqMul i _ (u1 i).2 (u1 i).1, mul_comm, hy _ (by
      rintro _ ⟨-, b, k, rfl⟩
      exact subEqZeroMatrixMembershipEq matrixMembership pb (by simpa [mul_assoc] using (coeffEqSign _ (u1 i).2).1 b k)), pb]
    exact (u1 i).1 _ _
  simp only [map_mul, map_pow, map_natCast] at this
  exact mul_left_cancel₀ (pow_ne_zero j p0) this

end PureShimura.HeckeFrobenius.MatrixDetCondition
