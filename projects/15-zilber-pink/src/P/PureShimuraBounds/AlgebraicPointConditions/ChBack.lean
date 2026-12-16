import P.PureShimuraBounds.AlgebraicPointConditions.HImageDisjointAckConditionCondition2
import P.PureShimuraBounds.AlgebraicPointConditions.BackLeAddSelf
import P.PureShimuraBounds.ZariskiClosureBounds.AffineHeight
import P.PureShimuraVarieties.HermitianSymmetricDomains.CanonicalHeights

set_option autoImplicit false
set_option synthInstance.maxSize 9999
noncomputable section
namespace PureShimuraBounds.SubgroupEqDivIffTheory.OfNatLeRelIndexTheory
open PureShimura PureShimuraBounds.K PureShimuraBounds.U.polynomialInProof_3 PureShimuraBounds.F.T2Impl NeIffEvalMvPolynomialTheory Matrix

theorem mulLeSubmodule_4 {c x κ κ' : ℕ} (n δ e : ℕ) (h : c ≤ κ') (h' : x ≤ towerBound n κ' δ e) (l : κ' + 1 ≤ κ) : c * x ≤ towerBound n κ δ e := by
  have u : ∀ m x, iteratedTower m x < iteratedTower m (x + 1) := fun m x => m.rec x.lt_succ_self fun _ => Nat.pow_lt_pow_right one_lt_two
  have v : ∀ m x, iteratedTower (m + 2) x * iteratedTower (m + 2) x ≤ iteratedTower (m + 2) (x + 1) := fun m x => by
    change 2 ^ 2 ^ iteratedTower m x * 2 ^ 2 ^ iteratedTower m x ≤ 2 ^ 2 ^ iteratedTower m (x + 1)
    rw [← pow_add, ← two_mul, ← pow_succ']
    exact Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos (u m x))
  exact (Nat.mul_le_mul (h.trans (le_add_self.trans (F.T2Impl.xBound _ _))) h').trans ((v (n ^ 2 + 97) _).trans (recPowLePowRightLe _ (by omega)))
theorem impCastMul {n r M s a b : ℕ} {L : LieLattice n} {J} {θ : Fin r → FrameMatrix L J → ℂ} {ζ C} (h : NumberFieldWeierstrassCurveCondition_17 L J θ M s ζ C a) (p : 0 < a) (l : a ≤ b) :
    NumberFieldWeierstrassCurveCondition_17 L J θ M s ζ C b := fun Γ u V w r' Θ δ d e K e0 k z c c' => let ⟨a1, a2, a3⟩ := h Γ u V w r' Θ δ d e K e0 k z c c'
  ⟨a1, a2, fun W o => ⟨(a3 W o).1, (a3 W o).2.imp fun _ s => ⟨s.1, s.2.imp fun _ q => ⟨fun x m i => (q.1 x m i).trans (by
    rw [← Nat.cast_mul]
    rcases (C δ 1 * d).eq_zero_or_pos with y | y
    · rw [y, Nat.cast_zero, zero_pow p.ne']; positivity
    · exact pow_le_pow_right₀ (Nat.one_le_cast.2 y) l), q.2⟩⟩⟩⟩
theorem mulMembership {D : Dt} (M : ℕ) {Γ : Subgroup (memPts D.n)} (h : ∀ γ ∈ Γ, ArithmeticActionCondition_2 D.L D.y₀ γ) :
    ∃ Λ, D.subMembership M ≤ Λ ∧ Λ ≤ D.subMembership 1 ∧ ∀ T, fixedFieldMemIcc (D.subMembership M) (fixedFieldMemIcc Γ T) = fixedFieldMemIcc Λ T := by
  have one : ∀ γ, γ ∈ D.subMembership 1 ↔ ArithmeticActionCondition_2 D.L D.y₀ γ := fun γ => ((L.canonicalHeights D 1).1 γ).trans (and_iff_left fun i j => by simp)
  have le : D.subMembership M ≤ D.subMembership 1 := fun β b => (one β).2 (((L.canonicalHeights D M).1 β).1 b).1
  have nm : ∀ γ ∈ Γ, ∀ β ∈ D.subMembership M, γ * β * γ⁻¹ ∈ D.subMembership M := fun γ a β b => ((L.canonicalHeights D M).1 _).2
    ⟨(one _).1 (mul_mem (mul_mem ((one γ).2 (h γ a)) (le b)) (inv_mem ((one γ).2 (h γ a)))), fun i j => by
      rw [show (γ * β * γ⁻¹).1 - 1 = γ.1 * (β.1 - 1) * γ⁻¹.1 by
        rw [mul_sub, sub_mul, mul_one, Units.mul_inv, Units.val_mul, Units.val_mul], mul_apply]
      refine Finset.dvd_sum fun k _ => Dvd.dvd.mul_right ?_ _
      rw [mul_apply]
      exact Finset.dvd_sum fun l _ => ((((L.canonicalHeights D M).1 β).1 b).2 l k).mul_left _⟩
  have am : ∀ (a b : memPts D.n) x, arithmeticAction (a * b) x = arithmeticAction a (arithmeticAction b x) := fun a b x =>
    (congrArg (· *ᵥ x) (L.idealIdentityIdentity_2 a b)).trans (mulVec_mulVec ..).symm
  refine ⟨{ carrier := {g | ∃ γ ∈ Γ, g * γ⁻¹ ∈ D.subMembership M}
            mul_mem' := fun ⟨γ, u, p⟩ ⟨δ, v, q⟩ => ⟨γ * δ, mul_mem u v, by simpa [mul_assoc] using mul_mem p (nm γ u _ q)⟩
            one_mem' := ⟨1, one_mem _, by simp⟩
            inv_mem' := fun ⟨γ, u, p⟩ => ⟨γ⁻¹, inv_mem u, by simpa [mul_assoc] using nm γ⁻¹ (inv_mem u) _ (inv_mem p)⟩ },
    fun β b => ⟨1, one_mem _, by simpa using b⟩, fun g ⟨γ, u, p⟩ => by simpa using mul_mem (le p) ((one γ).2 (h γ u)), fun T => Set.ext fun y =>
      ⟨fun ⟨β, b, _, ⟨γ, u, x, m, rfl⟩, e⟩ => ⟨β * γ, ⟨γ, u, by simpa using b⟩, x, m, e.trans (am ..).symm⟩,
        ?_⟩⟩
  rintro ⟨g, ⟨γ, u, p⟩, x, m, e⟩
  exact ⟨_, p, _, ⟨γ, u, x, m, rfl⟩, by rw [e, ← am, inv_mul_cancel_right]⟩

theorem top : HImageDisjointAckConditionCondition := fun sp fr lieLeNorm smImpl mv tr maxIdentity etaleLam cm F ok fractionRingAlgebraMap eq n L J M s m sl M0 M3Impl l r θ ζ finsuppAntidiagIffDegree => by
  have g := ok.grImpl.1.tosubmoduleCompletion
  have b : ContainsSpecialLinearImpl (s + 65536) := le_add_self
  have o : ∀ i, s ≤ (monoMvPolynomial g b).mvPolynomialInProof_3 i := fun i => le_self_add.trans ((monoMvPolynomial g b).up (Nat.zero_le i))
  have subgroupZMod_6 : ∀ i, MatrixDerivationCondition L ((monoMvPolynomial g b).mvPolynomialInProof_3 i) := fun i => ⟨sl.1.trans (o i), fun a j k => (sl.2 a j k).trans (Int.ofNat_le.2 (o i))⟩
  obtain ⟨J', j1Impl, j2Impl⟩ := ok.y0Impl n L _ b (subgroupZMod_6 0) J m
  obtain ⟨θ', finsuppAntidiagIffDegree, back⟩ := mv n L J m J' j1Impl M s r θ ζ finsuppAntidiagIffDegree
  refine back _ _ _ ?_
  clear back
  obtain ⟨D, rfl, e, e'⟩ : ∃ D : Dt, D.n = n ∧ D.L ≍ L ∧ D.y₀ ≍ J' := ⟨⟨n, L, J', connectedComponentIn_subset _ _ j1Impl⟩, rfl, .rfl, .rfl⟩
  subst e e'
  have sd : mvPowerSeries_3 D ((monoMvPolynomial g b).mvPolynomialInProof_3 1) := ⟨(monoMvPolynomial g b).factorialBoundIdentity 1, subgroupZMod_6 1, j2Impl⟩
  have lv : subringInProof M ((monoMvPolynomial g b).mvPolynomialInProof_3 1) := ⟨M0, M3Impl, l.trans (o 1)⟩
  obtain ⟨S, N, notBallCountable⟩ := existsExplicitInequalitiesSubfield ok.minpolyIdentity
  have e2 := (monoMvPolynomial g b).succImpl 1
  have u0 : subfieldInProof_4 ((monoMvPolynomial g b).mvPolynomialInProof_3 1) ≤ (monoMvPolynomial g b).mvPolynomialInProof_3 2 := (ok.grImpl.1.pairIdentity _).trans e2.ge
  obtain ⟨n1, ⟨k₀, n2Impl, bs⟩, -, powBoundInProof_3, -⟩ := N.nm D M _ sd lv
  have : mulIdentity (monoMvPolynomial g b) ((S.C D).r M) 2 := ⟨n1.trans u0⟩
  have : mulIdentity (monoMvPolynomial g b) r 0 := ⟨finsuppAntidiagIffDegree.card.trans (o 0)⟩
  obtain ⟨Θ, k, a, k1Impl, ch, i1Impl, supportEqUpdate⟩ := lieLeNorm D M k₀ _ _ r θ' _ ζ M0 M3Impl bs ((monoMvPolynomial g b).factorialBoundIdentity 2) (n2Impl.trans u0) (modelInProof_11 finsuppAntidiagIffDegree (o 2))
  have : mulIdentity (monoMvPolynomial g b) k 2 := ⟨k1Impl⟩
  obtain ⟨α, a1, a2, a3⟩ := G.subalgebraIdentity_3 (D := D) (E := D) (fun i => i) (fun _ _ => rfl) (fun _ u => u) sd.1
  have gp := N.grImpl D D α 0 M M _ sd sd lv lv a1 (fun _ => leTransPolynomial sd.1 (mul_zero (0 : ℝ))) a2
  simp only [a3] at gp
  have valueEqZero_14 : ElimCardValuationSubringCondition ((monoMvPolynomial g b).mvPolynomialInProof_3 9) (· ∈ addSubgroupLam D.X ((S.C D).θ M)) := P.eqvAddSubmonoid ((((logDet.subringLinearMap (s := monoMvPolynomial g b) (P.eqvAddSubmonoid gp u0)).comp _
    (fun x => (x, x)) _).continuousAtGt fun _ x => ⟨fun ⟨y, m, s, s0, e⟩ => ⟨y, m, s, s, s0, s0, Prod.ext e e⟩,
      fun ⟨y, m, s, _, s0, _, e⟩ => ⟨y, m, s, s0, congrArg Prod.fst e⟩⟩).h) ((monoMvPolynomial g b).up (by decide))
  have B := ((S.C D).base M M0 M3Impl).1
  obtain ⟨a', x1, x2Impl⟩ := smImpl D M _ _ _ M0 M3Impl B _ k a ch.hom.1 ch.hom.2 i1Impl _ ((monoMvPolynomial g b).factorialBoundIdentity 9) (subgroupEquivEval _ _ _) (subgroupEquivEval _ _ _) (subgroupEquivEval _ _ _) valueEqZero_14
    (P.eqvAddSubmonoid supportEqUpdate (specialisesElim g b 2 7 le_rfl))
  obtain ⟨-, -, ξ, z1Impl, z2Impl, powMemAddSubmonoid, -⟩ := K.ForAllDataInProof.detIdentity_2 ((monoMvPolynomial g b).mvPolynomialInProof_3 19) {z | IsAlgebraicSubringCondition ((monoMvPolynomial g b).mvPolynomialInProof_3 19) z} ((monoMvPolynomial g b).factorialBoundIdentity 19) fun _ => id
  have finCasesExacts : ∀ z, IsAlgebraicSubringCondition ((monoMvPolynomial g b).mvPolynomialInProof_3 19) z → z ∈ IntermediateField.adjoin ℚ {ξ} := fun z h => powMemAddSubmonoid ▸ IntermediateField.subset_adjoin _ _ h
  have mvPolynomialIff := G.mvPolynomialBound_9 g ok.grImpl.2 s b
  have b2Impl : 65536 ≤ (monoMvPolynomial g b).mvPolynomialInProof_3 2 := (monoMvPolynomial g b).factorialBoundIdentity 2
  have existsMvPolynomialIdeal := ok.existsMvPolynomialIdeal D _ M _ sd (notBallCountable D) lv
  have ofRealIdentity := ok.ofRealIdentity D _ M _ sd (notBallCountable D) lv
  beta_reduce at existsMvPolynomialIdeal ofRealIdentity
  rw [show F ((monoMvPolynomial g b).mvPolynomialInProof_3 1) = (monoMvPolynomial g b).mvPolynomialInProof_3 2 from e2.symm] at existsMvPolynomialIdeal ofRealIdentity
  have ch' : MatrixIsOpenConvexIsConnectedData D _ θ' Θ k (k₀ - 1) a' := ⟨ch.cone, ⟨ch.hom.1, fun m => (x1 m).1⟩, fun y u => G.mulNeZeroSmulSmul (ch.par y u) (x2Impl y u), ch.inv⟩
  have sc := sp S D M M0 M3Impl ξ (finCasesExacts _ (impOfNatLe_2 powBoundInProof_3 (u0.trans (monoMvPolynomial g b).up)))
  have : mulIdentity (monoMvPolynomial g b) s 0 := ⟨o 0⟩
  have : mulIdentity (monoMvPolynomial g b) M 0 := ⟨l.trans (o 0)⟩
  have : mulIdentity (monoMvPolynomial g b) D.n 0 := ⟨(subgroupZMod_6 0).1⟩
  have : mulIdentity (monoMvPolynomial g b) k₀ 2 := ⟨n2Impl.trans u0⟩
  refine ⟨impCastMul (maxIdentity D M s r θ' ζ ((monoMvPolynomial g b).mvPolynomialInProof_3 2) ((monoMvPolynomial g b).mvPolynomialInProof_3 10) _ _ _ M0 M3Impl finsuppAntidiagIffDegree (e2 ▸ (fractionRingAlgebraMap D _ sd).2.2 1 one_pos (subgroupEquivEval _ _ _)) (subgroupEquivEval _ _ _) (by omega)
    (tr D M _ _ _ M0 M3Impl B r θ' Θ k _ a' ξ ((monoMvPolynomial g b).mvPolynomialInProof_3 20) _ _ ch' (subgroupEquivEval _ _ _) (subgroupEquivEval _ _ _) (subgroupEquivEval _ _ _) (subgroupEquivEval _ _ _) (impOfNatLe_2 z1Impl (specialisesElim g b 19 1 le_rfl))
      (fun m i => finCasesExacts _ (impOfNatLe_2 ((x1 m).2.2 i) (specialisesElim g b 9 10 le_rfl))) (fun σ f y u => (sc.overSpec σ f y u).imp fun _ c => c.1.2)
      (fr D M _ _ _ M0 M3Impl B ξ _ _ z2Impl.tower_top.isAlgebraic sc existsMvPolynomialIdeal ofRealIdentity (by omega) (subgroupEquivEval _ _ _)))
    fun δ e => mulLeSubmodule_4 (κ' := (monoMvPolynomial g b).mvPolynomialInProof_3 30) _ δ e (subgroupEquivEval _ _ _) (KillKillData.logBound_20 _ δ e (subgroupEquivEval _ _ _) (monoMvPolynomial g b).up (subgroupEquivEval _ _ _) (subgroupEquivEval _ _ _))
      ((subgroupEquivEval (monoMvPolynomial g b) _ 99).trans mvPolynomialIff)) (by omega) ((subgroupEquivEval (monoMvPolynomial g b) _ 99).trans mvPolynomialIff), fun Γ ar T => ⟨fun ω ⟨E, c, d, t⟩ => ?_, cm D M Γ M0 ar T⟩⟩
  have b' : ContainsSpecialLinearImpl (ω + s + 65536) := le_add_self
  have up : ∀ i, (monoMvPolynomial g b).mvPolynomialInProof_3 i ≤ (monoMvPolynomial g b').mvPolynomialInProof_3 i := fun i => g.mono.iterate i (show s + 65536 ≤ ω + s + 65536 by omega)
  have o' : ω ≤ (monoMvPolynomial g b').mvPolynomialInProof_3 1 := (show ω ≤ ω + s + 65536 by omega).trans ((monoMvPolynomial g b').up (Nat.zero_le 1))
  have psImpl : ∀ {σ} {P : MvPolynomial σ ℂ} {x y}, matrixInProof_9 x P → x ≤ y → matrixInProof_9 y P := fun p l => ⟨p.1.trans l, fun i => impOfNatLe_2 (p.2 i) l⟩
  obtain ⟨Λ, u, v, w⟩ := mulMembership M ar.1
  obtain ⟨𝒢, g1, g2⟩ := eq D _ M _ (castLeMatrix sd (up 1)) (notBallCountable D) ⟨M0, M3Impl, lv.2.2.trans (up 1)⟩ Λ u v (fixedFieldMemIcc (D.subMembership M) T)
    ⟨E, fun a h i => (c a h i).trans (Nat.cast_le.2 o'), d, (congrArg _ t).trans (w _)⟩
  obtain ⟨η, ⟨P, p⟩, 𝓔, x, y⟩ := etaleLam D _ r _ θ' Θ k _ a' ((monoMvPolynomial g b').mvPolynomialInProof_3 20) _ ch' ((monoMvPolynomial g b').factorialBoundIdentity 20) ((subgroupEquivEval _ _ 20).trans (up 20))
    ((subgroupEquivEval _ _ 20).trans (up 20)) ((subgroupEquivEval _ _ 20).trans (up 20)) (fun m => psImpl (x1 m).2 ((specialisesElim g b 9 11 le_rfl).trans (up 20)))
    (P.eqvAddSubmonoid valueEqZero_14 ((subgroupEquivEval _ _ 20).trans (up 20))) ⟨𝒢, fun P h => psImpl (g1 P h) (((monoMvPolynomial g b').succImpl 1).ge.trans (monoMvPolynomial g b').up), g2⟩
  have e := ((specialisesElim (k := 60) g b' 20 7 le_rfl).trans (monoMvPolynomial g b').up).trans (G.mvPolynomialBound_9 g ok.grImpl.2 (ω + s) b')
  have z : ∀ {σ} {P : MvPolynomial σ ℤ}, TotalDegreeCondition _ P → TotalDegreeCondition _ P := fun u => ⟨u.1.trans e, fun m => (u.2 m).trans (Nat.cast_le.2 e)⟩
  exact ⟨η, ⟨P, p.1, z p.2.1, p.2.2⟩, 𝓔, fun P h => z (x P h), y⟩

end PureShimuraBounds.SubgroupEqDivIffTheory.OfNatLeRelIndexTheory
