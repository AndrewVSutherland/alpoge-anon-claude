import P.PureShimuraBounds.AlgebraicPointConditions.HImageDisjointAckConditionCondition3
import P.PureShimuraBounds.AlgebraicPointConditions.AckAckMonoLeft
import P.PureShimuraBounds.AlgebraicPointConditions.AckSuccSuccAck

set_option autoImplicit false
set_option synthInstance.maxSize 9999
noncomputable section
namespace PureShimuraBounds.NeIffEvalMvPolynomialTheory.KillKillData
open PureShimura PureShimuraBounds.K PureShimuraBounds.U.polynomialInProof_3 PureShimuraBounds.F.T2Impl

theorem logBound_20 {b₀ b k κ : ℕ} (n δ e : ℕ) (h : 16 ≤ b) (l₀ : b₀ ≤ b) (l₁ : k ≤ b) (l : 16 * b * b ≤ κ) :
    iteratedTower 3 b * ((iteratedTower 3 b₀ * (pderivDivisibility n b₀ (k * δ + 1) (16 * b₀ * (b * e)) + 1)) ^ 8 +
      (iteratedTower 3 b₀ * (pderivDivisibility n b₀ (k * δ + 1) (16 * b₀ * 1) + 1)) ^ 8 + 1) ^ b ≤ towerBound n κ δ e := by
  unfold pderivDivisibility towerBound
  have q : 256 * b ≤ κ := le_trans (by nlinarith) l
  have q1Impl : k * δ ≤ κ * δ := Nat.mul_le_mul_right δ (by omega)
  have q2Impl : 16 * b₀ * (b * e) ≤ κ * e := (mul_assoc _ _ _).ge.trans
    (Nat.mul_le_mul_right e ((Nat.mul_le_mul_right b (Nat.mul_le_mul_left 16 l₀)).trans l))
  have q3Impl : κ ≤ κ * κ := Nat.le_mul_self κ
  have q4Impl : κ * δ + κ * e + κ * κ ≤ (δ + e + κ) ^ 2 := by nlinarith [Nat.zero_le (δ * δ), Nat.zero_le (δ * e), Nat.zero_le (e * e)]
  have u : k * δ + 1 + 16 * b₀ * (b * e) + b₀ ≤ (δ + e + κ) ^ 2 := by omega
  have u' : k * δ + 1 + 16 * b₀ * 1 + b₀ ≤ (δ + e + κ) ^ 2 := by omega
  have cardBound_4 : κ ≤ δ + e + κ := le_add_self
  generalize δ + e + κ = x at *
  have z := F.T2Impl.xBound (2 + (n ^ 2 + 60)) x
  have w : iteratedTower 3 b ≤ iteratedTower (2 + (n ^ 2 + 60)) x := F.T2Impl.ackBound_9 (by omega) (by omega)
  have v : ∀ {t}, t ≤ x ^ 2 → (iteratedTower 3 b₀ * (iteratedTower (n ^ 2 + 60) t + 1)) ^ 8 ≤ iteratedTower (2 + (n ^ 2 + 60)) x ^ 24 := fun u => by
    have v := (F.T2Impl.ackBound_9 (le_refl (n ^ 2 + 60)) (u.trans (F.T2Impl.powBoundInProof_29 (by omega) (by omega)))).trans_eq (addIdentity_15 ..).symm
    generalize iteratedTower (2 + (n ^ 2 + 60)) x = y at *
    exact (Nat.pow_le_pow_left (Nat.mul_le_mul ((recPowLePowRightLe 3 l₀).trans w) ((Nat.succ_le_succ v).trans
      (by nlinarith : y + 1 ≤ y * y))) 8).trans_eq (by ring)
  have v1 := v u
  have v2 := v u'
  refine le_trans ?_ (((F.T2Impl.powBoundInProof_29 (k := 1 + 25 * b) (by omega) (by omega)).trans_eq (addIdentity_15 (2 + (n ^ 2 + 60)) 2 x).symm).trans
    (F.T2Impl.ackBound_9 (by omega) le_rfl))
  generalize iteratedTower (2 + (n ^ 2 + 60)) x = y at *
  have p : 0 < y ^ 24 := pow_pos (by omega) _
  have p' : y ^ 24 * 3 ≤ y ^ 25 := Nat.mul_le_mul_left _ (by omega)
  rw [pow_add, pow_one, pow_mul]
  exact Nat.mul_le_mul w (Nat.pow_le_pow_left (by omega) b)

theorem top : HImageDisjointAckConditionCondition := fun sp fl _ fr mv lieLeNorm smImpl aevalMemSubmodule_2 F ok n L J M s m sl M0 M3Impl l r θ ζ finsuppAntidiagIffDegree => by
  have g := ok.grImpl.1.tosubmoduleCompletion
  have b : ContainsSpecialLinearImpl (s + 65536) := le_add_self
  have o : ∀ i, s ≤ (monoMvPolynomial g b).mvPolynomialInProof_3 i := fun i => le_self_add.trans ((monoMvPolynomial g b).up (Nat.zero_le i))
  have subgroupZMod_6 : ∀ i, MatrixDerivationCondition L ((monoMvPolynomial g b).mvPolynomialInProof_3 i) := fun i => ⟨sl.1.trans (o i), fun a j k => (sl.2 a j k).trans (Int.ofNat_le.2 (o i))⟩
  obtain ⟨J', j1Impl, j2Impl⟩ := ok.y0Impl n L _ b (subgroupZMod_6 0) J m
  obtain ⟨θ', finsuppAntidiagIffDegree, back⟩ := mv n L J m J' j1Impl M s r θ ζ finsuppAntidiagIffDegree
  refine back _ _ ?_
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
  obtain ⟨-, -, ξ, z1Impl, z2Impl, powMemAddSubmonoid, -⟩ := fl ((monoMvPolynomial g b).mvPolynomialInProof_3 19) {z | IsAlgebraicSubringCondition ((monoMvPolynomial g b).mvPolynomialInProof_3 19) z} ((monoMvPolynomial g b).factorialBoundIdentity 19) fun _ => id
  have finCasesExacts : ∀ z, IsAlgebraicSubringCondition ((monoMvPolynomial g b).mvPolynomialInProof_3 19) z → z ∈ IntermediateField.adjoin ℚ {ξ} := fun z h => powMemAddSubmonoid ▸ IntermediateField.subset_adjoin _ _ h
  have mvPolynomialIff := G.mvPolynomialBound_9 g ok.grImpl.2 s b
  have b2Impl : 65536 ≤ (monoMvPolynomial g b).mvPolynomialInProof_3 2 := (monoMvPolynomial g b).factorialBoundIdentity 2
  have existsMvPolynomialIdeal := ok.existsMvPolynomialIdeal D _ M _ sd (notBallCountable D) lv
  have ofRealIdentity := ok.ofRealIdentity D _ M _ sd (notBallCountable D) lv
  beta_reduce at existsMvPolynomialIdeal ofRealIdentity
  rw [show F ((monoMvPolynomial g b).mvPolynomialInProof_3 1) = (monoMvPolynomial g b).mvPolynomialInProof_3 2 from e2.symm] at existsMvPolynomialIdeal ofRealIdentity
  refine impCastMul_2 (aevalMemSubmodule_2 D M _ r _ θ' Θ k _ a' ξ ζ ((monoMvPolynomial g b).mvPolynomialInProof_3 20) _ _ _ ⟨ch.cone, ⟨ch.hom.1, fun m => (x1 m).1⟩,
    fun y u => G.mulNeZeroSmulSmul (ch.par y u) (x2Impl y u), ch.inv⟩ (subgroupEquivEval _ _ _) (subgroupEquivEval _ _ _) (subgroupEquivEval _ _ _) (subgroupEquivEval _ _ _) (impOfNatLe_2 z1Impl (specialisesElim g b 19 1 le_rfl)) ?_
    (fun m i => finCasesExacts _ (impOfNatLe_2 ((x1 m).2.2 i) (specialisesElim g b 9 10 le_rfl)))
    (fr D M _ _ _ M0 M3Impl B ξ _ _ z2Impl.tower_top.isAlgebraic (sp S D M M0 M3Impl ξ (finCasesExacts _ (impOfNatLe_2 powBoundInProof_3 (u0.trans (monoMvPolynomial g b).up)))) existsMvPolynomialIdeal ofRealIdentity (by omega)
      (subgroupEquivEval _ _ _)) fun δ e => logBound_20 _ δ e (subgroupEquivEval _ _ _) (monoMvPolynomial g b).up (subgroupEquivEval _ _ _) ((subgroupEquivEval (monoMvPolynomial g b) _ 99).trans mvPolynomialIff)) (by omega)
    ((subgroupEquivEval (monoMvPolynomial g b) _ 99).trans mvPolynomialIff)
  obtain ⟨P, p0, -, p⟩ := finsuppAntidiagIffDegree.alg
  by_contra k
  exact p0 (algebraicIndependent_iff.1 (algebraicIndependent_unique_type_iff.2
    fun a => k ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).1 a)) P p)

end PureShimuraBounds.NeIffEvalMvPolynomialTheory.KillKillData
