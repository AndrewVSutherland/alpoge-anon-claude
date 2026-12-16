import P.SiegelThetaBounds.MonodromyBounds.RowCoordinates
import P.SiegelModularVarieties.AnalyticDiscs.AddBoundCard
import P.SiegelModularVarieties.AnalyticDiscs.PropGramCard

set_option autoImplicit false
noncomputable section
namespace PureShimura.MonodromyBounds.Ab
open Matrix Complex PureShimura.L PureShimura.Dt PureShimura.H Metric
open PureShimura.MonodromyFramework (MatrixMvPolynomialMatrixZeroLocus submoduleInProof_9)
open SiegelModularVarieties.GaloisOrbitLemmas (Bd BoundCondition addLePow_31 cardEqW)
open SiegelModularVarieties.GaloisOrbitLemmas.G (xLePow iffCast powBoundInProof_26)
variable {g : MatrixMvPolynomialMatrixZeroLocus}

theorem diagonalEqZero (algebraMapIdentity_3 : SiegelModularVarieties.GaloisOrbitLemmas.DifferentiableOnBallCondition_2) {k n : ℕ} {a b : AnalyticOnNhdBallMapsToKroneckerData g} {f : submoduleInProof_9 g → ℂ} {M : ℝ} {Z : Finset ℂ} (ha : a.subalgebraSubring)
    (hf : DifferentiableOn ℂ f g.X) (s : BoundCondition InrInlCondition_2 k a b) (hM : ∀ w ∈ g.X, ‖f w‖ ≤ M)
    (hZImpl : ∀ z ∈ Z, z ∈ closedBall a.c (a.R / 18) ∧ f (a.β z) = 0) (hn : n * 2 ^ k ≤ Z.card) :
    ∀ t ∈ closedBall b.c (b.R / 18), ‖f (b.β t)‖ ≤ M * (1 / 4) ^ n := by
  obtain ⟨x, rfl, rfl, hx⟩ := s
  have h2 := fun (e : AnalyticOnNhdBallMapsToKroneckerData g) (o : e.subalgebraSubring) => algebraMapIdentity_3 (fun t => f (e.β t)) e.c e.R M o.1 (hf.comp o.2.1.differentiableOn o.2.2)
    fun t ht => hM _ (o.2.2 (closedBall_subset_ball (half_lt_self o.1) ht))
  have M0 : 0 ≤ M := (norm_nonneg _).trans (hM _ (ha.2.2 (mem_ball_self ha.1)))
  have h3 : ∀ i j, i + j = k → ∀ t ∈ closedBall (x i).c ((x i).R / 18), ‖f ((x i).β t)‖ ≤ M * (1 / 4) ^ (n * 2 ^ j) := by
    intro i
    induction i with
    | zero =>
      intro j hj t ht
      obtain rfl : j = k := by omega
      exact ((h2 _ ha).2 Z hZImpl t ht).trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) hn) M0)
    | succ i ih =>
      intro j hj t ht
      obtain ⟨a1, a2, a3, a4Impl, ackBound_2⟩ := hx i (by omega)
      have b1Impl := a1.1
      have b2Impl := a2.1
      have b3Impl := a3.trans (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
      have b4Impl := (abs_le.1 a4Impl).1
      have pointSubmoduleLePow : t ∈ closedBall (x i).c ((x i).R / 6) := by
        have := dist_triangle_right t (x i).c (x (i + 1)).c
        rw [mem_closedBall] at ht ⊢
        rw [dist_eq_norm (x i).c] at this
        linarith
      have phiInProof := (h2 _ a1).1 _ (ih (j + 1) (by omega)) t pointSubmoduleLePow
      rw [← ackBound_2 ⟨closedBall_subset_ball (by linarith) pointSubmoduleLePow, closedBall_subset_ball (by linarith) ht⟩]
      refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 (phiInProof.trans_eq ?_)
      rw [pow_succ 2 j, ← mul_assoc, pow_mul]
      ring
  exact fun t ht => by simpa using h3 k 0 rfl t ht

theorem ackBound (c₀ n K : ℕ) : ∃ p c : ℕ, K ≤ p ∧ ∀ Y R : ℝ, 2 ≤ Y → Real.exp (-Y) ≤ R → ∃ J Q : ℕ, 0 < Q ∧ J ≤ Q ∧
    (J : ℝ) / Q ≤ R / 18 ∧ (3 * Real.exp Y ^ p) ^ n * (Real.exp Y ^ p) ^ 4 ≤ J ∧ (Y + Real.log Q) ^ c₀ ≤ Y ^ c ∧
      (Y + Real.log Q) ^ c₀ * Real.exp Y ^ K ≤ Real.exp Y ^ p := by
  obtain ⟨m, hm⟩ := addLePow_31 (c₀ * (n + 4)) ((K + c₀) * (n + 4) + n + 6)
  obtain ⟨p, hp⟩ : ∃ p, p = (m + 1) * c₀ + K := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = (p + 1) * n + p * 4 := ⟨_, rfl⟩
  have zilberPinkConjectureEqToL : (d + 6 : ℝ) ≤ 2 ^ m := by
    have : d + 6 ≤ 2 ^ m := le_trans (le_of_eq (by rw [hd, hp]; ring)) hm
    exact_mod_cast this
  obtain ⟨c, hc⟩ := powBoundInProof_26 ((d + 6) ^ c₀) c₀
  refine ⟨p, c, by omega, fun Y R hY hR => ?_⟩
  have e0 := Real.add_one_le_exp Y
  have e1 : 1 ≤ R * Real.exp Y := (by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] : Real.exp (-Y) * Real.exp Y = 1).ge.trans
    (mul_le_mul_of_nonneg_right hR (Real.exp_pos Y).le)
  have intermediateFieldFrame := (Real.exp_pos _).trans_le hR
  have e2 : ∀ x : ℝ, 0 < x → x ≤ Real.exp Y ^ (4 + (d + 1)) → Y + Real.log x ≤ (d + 6) * Y := fun x x0 h => by
    rw [← Real.exp_nat_mul, ← Real.log_le_iff_le_exp x0] at h
    push_cast at h
    linarith
  generalize Real.exp Y = E at *
  have subalgebraInProof_4 : 0 < E := by linarith
  have q1Impl := Nat.le_ceil (18 * E)
  have q0 : 0 < ⌈18 * E⌉₊ := Nat.ceil_pos.2 (by positivity)
  have J0Impl : 0 < ⌈E ^ d⌉₊ := Nat.ceil_pos.2 (by positivity)
  have a := pow_le_pow_left₀ (add_nonneg (by linarith) (Real.log_natCast_nonneg _))
    (e2 (⌈18 * E⌉₊ * ⌈E ^ d⌉₊ : ℕ) (Nat.cast_pos.2 (mul_pos q0 J0Impl)) (by
      have a1 := (Nat.ceil_lt_add_one (show 0 ≤ 18 * E by positivity)).le
      have a2 := (Nat.ceil_lt_add_one (show 0 ≤ E ^ d by positivity)).le
      have a3 : (3 : ℝ) ^ 3 ≤ E ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
      have a4Impl : 1 ≤ E ^ d := one_le_pow₀ (by linarith)
      rw [pow_add, Nat.cast_mul, pow_succ E 3, pow_succ E d]
      exact mul_le_mul (by nlinarith) (by nlinarith) (Nat.cast_nonneg _) (by positivity))) c₀
  refine ⟨⌈E ^ d⌉₊, _, mul_pos q0 J0Impl, Nat.le_mul_of_pos_left _ q0, ?_, le_trans ?_ (Nat.le_ceil _),
    a.trans ((mul_pow _ _ _).trans_le (hc Y hY)), ?_⟩
  · rw [div_le_iff₀ (Nat.cast_pos.2 (mul_pos q0 J0Impl)), Nat.cast_mul, ← mul_assoc]
    exact le_mul_of_one_le_left (Nat.cast_nonneg _) (by nlinarith)
  · rw [hd, pow_add E, pow_mul E, pow_mul E, pow_succ' E p]
    gcongr
    linarith
  · rw [hp, pow_add E, pow_mul E, pow_succ E m]
    exact mul_le_mul_of_nonneg_right (a.trans (pow_le_pow_left₀ (by positivity) (mul_le_mul
      (zilberPinkConjectureEqToL.trans (pow_le_pow_left₀ zero_le_two (by linarith) m)) (by linarith) (by linarith) (by positivity)) _)) (by positivity)

theorem genIdentity : ArithmeticActionCondition_4 := fun addBound_3 algebraMapIdentity_3 eq ch continuousLinearMapProj baseSuppIdentity gramCard D c₀ => by
  obtain ⟨subalgebraMatrixOfReal, hE⟩ := eq D
  obtain ⟨cH, hH⟩ := ch D
  obtain ⟨countablePolynomial, hP⟩ := continuousLinearMapProj D
  obtain ⟨cF, hF⟩ := baseSuppIdentity D
  obtain ⟨c₂, h₂⟩ := gramCard D
  obtain ⟨K, hK⟩ : ∃ K, K = (cH + 1) * (2 * c₂ + 2) := ⟨_, rfl⟩
  obtain ⟨p, c, hp, hn⟩ := ackBound c₀ (Fintype.card (Fin D.n) * Fintype.card (Fin D.n)) (K * (subalgebraMatrixOfReal + 1) * (countablePolynomial + 1) + (2 * cF + 1 + c₂))
  refine ⟨c, fun g R Γ 𝒯 A a Y ⟨hY, F, gen, ⟨ok, c0, hR, mem⟩, ⟨k, hk, hch⟩, evalMemMul⟩ hb => ?_⟩
  obtain ⟨J, Q, LatticeSubmoduleCondition, hjj_2, n1, n2Impl, toNNRealSubmodule, powBoundInProof_3⟩ := hn Y a.R hY hR
  have mapDomainEqDegree : ∀ j : ℕ, (j + 1 : ℝ) ≤ (2 * c₂ + 2) * Y → (2 : ℝ) ^ ((cH + 1) * (j + 1)) ≤ Real.exp Y ^ K := fun j h => by
    refine (SiegelModularVarieties.GaloisOrbitLemmas.AddValuationCondition.powLeExp_4 _).trans ?_
    rw [← Real.exp_nat_mul, Real.exp_le_exp, hK]
    push_cast
    rw [mul_assoc]
    gcongr
  have e0 := Real.add_one_le_exp Y
  generalize Real.exp Y = E at *
  have up : ∀ {i j : ℕ}, i ≤ j → E ^ i ≤ E ^ j := pow_le_pow_right₀ (by linarith)
  have K1 : 1 ≤ K := hK ▸ Nat.mul_pos (by omega) (by omega)
  have E1Impl : ∀ {j : ℕ}, 1 ≤ j → E ≤ E ^ j := fun h => (pow_one E).ge.trans (up h)
  have p1 : K * (subalgebraMatrixOfReal + 1) ≤ p := by nlinarith [Nat.zero_le (K * (subalgebraMatrixOfReal + 1) * countablePolynomial)]
  have p2 : K ≤ K * (subalgebraMatrixOfReal + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have E2 : 2 ≤ E := by linarith
  have B2Impl : 2 ≤ E ^ p := E2.trans (E1Impl (by omega))
  have intermediateFieldFrame := ok.1
  have xNeZeroIsHomogeneousXNotMem : ∀ {b : AnalyticOnNhdBallMapsToKroneckerData g}, b.subalgebraSubring → ∀ t ∈ closedBall b.c (b.R / 18), b.β t ∈ g.X := fun o t h =>
    o.2.2 (closedBall_subset_ball (by linarith [o.1]) h)
  have cc : a.c ∈ closedBall a.c (a.R / 18) := mem_closedBall_self (by linarith)
  have hJImpl : ∀ (j : ℕ) b, (j + 1 : ℝ) ≤ (2 * c₂ + 2) * Y → BoundCondition InrInlCondition_2 j a b → ∀ t ∈ closedBall b.c (b.R / 18),
      ‖R.pt false (b.β t)‖ ≤ E ^ (K * (subalgebraMatrixOfReal + 1)) ∧ ∀ γ ∈ D.subMembership 3, R.pt false (b.β t) = arithmeticAction γ (R.pt false (a.β a.c)) →
        Bd (E ^ p) γ.1 ∧ Bd (E ^ p) γ⁻¹.1 := fun j b h s t ht => by
    obtain ⟨o, q⟩ := (hH g R j a ok).1 b s
    have := (((hE _ (R.mem false _ (xNeZeroIsHomogeneousXNotMem ok _ cc)).1).2 _ (R.mem false _ (xNeZeroIsHomogeneousXNotMem o t ht)).1).2 _
      (q t (closedBall_subset_closedBall (by linarith [o.1]) ht) false)).2 (E ^ K) (E2.trans (E1Impl K1))
      ((pow_le_pow_right₀ one_le_two (Nat.mul_le_mul_right _ cH.le_succ)).trans (mapDomainEqDegree j h)) (c0 ▸ hb.trans (E1Impl K1))
    have l := Nat.mul_le_mul_left K subalgebraMatrixOfReal.le_succ
    rw [← pow_mul] at this
    exact ⟨this.1.trans (up l), fun γ m e => (this.2 γ m e).imp (xLePow · (up (l.trans p1))) (xLePow · (up (l.trans p1)))⟩
  have c2 : (0 : ℝ) ≤ c₂ := c₂.cast_nonneg
  have h0 := hJImpl 0 a (by push_cast; nlinarith) ⟨fun _ => a, rfl, rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  have le : ∀ j < J, (j : ℝ) / Q ≤ a.R / 18 := fun j h =>
    (div_le_div_of_nonneg_right (Nat.cast_le.2 h.le) Q.cast_nonneg).trans n1
  have nb : ∀ j < J, (j : ℂ) / Q ∈ closedBall a.c (a.R / 18) := fun j h => by
    rw [c0, mem_closedBall_zero_iff, norm_div, norm_natCast, norm_natCast]
    exact le j h
  have key : ∀ j < J, ∃ v, Bd (E ^ p) v ∧ ∃ U N, LieValuationPrimesCondition_3 D U (R.pt false (a.β (j / Q))) ∧ D.AddSubmonoidFormIsHomogeneousData U N v ∧ (N : ℝ) ≤ Y ^ c :=
    fun j h => by
    obtain ⟨N, ⟨U, a1, a2, a3⟩, a4Impl⟩ := evalMemMul j Q LatticeSubmoduleCondition (h.le.trans hjj_2) (by linarith [le j h])
    obtain ⟨v, hvImpl⟩ := ((addBound_3 D U _ (submoduleSpanInduction a1)).2.1 N).1 a3
    refine ⟨v, xLePow ((hP U _ N v (submoduleSpanInduction a1) hvImpl).1 _ (E2.trans (E1Impl (K1.trans p2))) (h0 _ (nb j h)).1) (le_trans ?_ powBoundInProof_3),
      U, N, ⟨a1, a2⟩, hvImpl, a4Impl.trans toNNRealSubmodule⟩
    rw [← pow_mul]
    exact mul_le_mul a4Impl (up ((Nat.mul_le_mul_left _ countablePolynomial.le_succ).trans (Nat.le_add_right _ _))) (by positivity)
      (N.cast_nonneg.trans a4Impl)
  choose! v hvImpl using key
  obtain ⟨w, P, q1Impl, q2Impl⟩ : ∃ (w : FlipCondition D.n ℤ) (P : Finset ℕ), (E ^ p) ^ 4 ≤ P.card ∧ ∀ j ∈ P, j < J ∧ v j = w :=
    cardEqW J v _ _ (by linarith) (by positivity) (fun j h => (hvImpl j h).1) n2Impl
  obtain ⟨i, hi⟩ : P.Nonempty := Finset.card_pos.1 (Nat.cast_pos.1 (lt_of_lt_of_le (by positivity) q1Impl))
  obtain ⟨hInsertEqImage, rfl⟩ := q2Impl i hi
  obtain ⟨b3Impl, U, N, u1, primrecGtUnpair, wittVector⟩ := hvImpl i hInsertEqImage
  have τ := mem (i / Q) (c0 ▸ closedBall_subset_ball (by linarith) (nb i hInsertEqImage))
  have ddImpl := (hP U _ N _ (submoduleSpanInduction u1.1) primrecGtUnpair).2.1
  obtain ⟨Φ, hΦ⟩ := hF (spanInsert (v i))
  have k1Impl : ((c₂ * (k + 1) + 1 : ℕ) + 1 : ℝ) ≤ (2 * c₂ + 2) * Y := by push_cast; nlinarith
  have k2Impl := ((pow_le_pow_right₀ one_le_two (by nlinarith [Nat.zero_le (cH * (c₂ * (k + 1) + 1 + 1))] :
    c₂ * (k + 1) + 1 ≤ _)).trans (mapDomainEqDegree _ k1Impl)).trans (up (p2.trans p1))
  have k3 : ((2 * cF + 1 + c₂ : ℕ) : ℝ) ≤ E ^ p := le_trans (by exact_mod_cast Nat.lt_two_pow_self.le)
    ((pow_le_pow_left₀ zero_le_two E2 _).trans (up ((Nat.le_add_left _ _).trans hp)))
  refine ⟨_, τ, U, N, u1, ⟨primrecGtUnpair.1, fun a => ⟨_, primrecGtUnpair.2 a⟩⟩, wittVector, fun t ht => ⟨(F.mem t ht).1 _, u1.1.2.1, (ddImpl _).1
    (h₂ Γ _ 𝒯 A _ F gen B2Impl ((E ^ p) ^ cF * ((E ^ p) ^ cF * E ^ p * (1 / 4) ^ (⌈E ^ p⌉₊ * (2 * cF + 1 + c₂)))) _
      (fun γ m => (hJImpl k _ (by nlinarith) (hch γ m) _ cc).2 _ (R.ρ false γ).2 ((R.mem false _ (xNeZeroIsHomogeneousXNotMem ok _ cc)).2 γ)) b3Impl _ τ
      ((h0 _ (nb i hInsertEqImage)).1.trans (up p1)) ((ddImpl _).2 (submoduleSpanInduction u1.1).2.2) ?_ (fun γ m => ?_) t ht)⟩⟩
  · generalize E ^ p = B at B2Impl
    have : B ≤ 4 ^ ⌈B⌉₊ := (Nat.le_ceil B).trans (by exact_mod_cast (Nat.lt_pow_self (by norm_num)).le)
    calc _ = B ^ (2 * cF + 1 + c₂) * (1 / 4) ^ (⌈B⌉₊ * (2 * cF + 1 + c₂)) := by ring
      _ ≤ (4 ^ ⌈B⌉₊) ^ (2 * cF + 1 + c₂) * (1 / 4) ^ (⌈B⌉₊ * (2 * cF + 1 + c₂)) := by gcongr
      _ = 1 := by rw [← pow_mul, ← mul_pow]; norm_num
  · have s := (hH g R k a ok).2 Γ A c₂ γ hch m
    have e := (R.mem false _ (xNeZeroIsHomogeneousXNotMem ok _ (nb i hInsertEqImage))).2 γ
    change Bd _ (Dd (arithmeticAction (R.ρ false γ).1 (R.pt false (a.β (i / Q)))) (arithmeticAction (R.ρ false γ).1 (R.pt false (a.β (i / Q)))) _)
    rw [← e]
    refine ((hΦ _ (e ▸ (F.mem _ ((F.mem _ τ).2 γ)).1 false)).2 _ _ B2Impl).2 ((hJImpl _ _ k1Impl s _ (nb i hInsertEqImage)).1.trans (up p1)) fun b x y =>
      diagonalEqZero algebraMapIdentity_3 (f := fun z => MvPolynomial.eval (D.co D.y₀ (R.pt false z)) (Φ b x y))
        (Z := P.map ⟨fun j : ℕ => (j : ℂ) / Q, fun _ _ h => Nat.cast_injective ((div_left_inj' (Nat.cast_ne_zero.2 LatticeSubmoduleCondition.ne')).1 h)⟩) ok
        (fun z h => (SiegelModularVarieties.CountImpl.analyticAtGtMvPolynomial _ z (PureShimura.N.AddEqOfEqSubTransposePowTheory.subalgebraIffAnalyticAt.2 (R.analyticAtGtPolynomial false z h)) _).differentiableAt.differentiableWithinAt) s
        (fun z h => ((hΦ _ (R.mem false z h).1).2 _ _ B2Impl).1 (iffCast.2 b3Impl) b x y) (fun z h => ?_) ?_ _ (nb i hInsertEqImage)
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_map.1 h
      obtain ⟨jJ, e⟩ := q2Impl j hj
      obtain ⟨-, U', N', r1, r2, -⟩ := hvImpl j jJ
      exact ⟨nb j jJ, congrFun₂ (congrFun ((hΦ _ r1.1.1).1
        (e ▸ ((hP U' _ N' _ (submoduleSpanInduction r1.1) r2).2.1 _).2 (submoduleSpanInduction r1.1).2.2)) b) x y⟩
    · rw [Finset.card_map, ← Nat.cast_le (α := ℝ), Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_two]
      generalize E ^ p = B at B2Impl k2Impl k3 q1Impl
      have : (⌈B⌉₊ : ℝ) ≤ B ^ 2 := (Nat.ceil_lt_add_one (by linarith)).le.trans (by nlinarith)
      refine le_trans ?_ q1Impl
      rw [pow_succ B 3, pow_succ B 2]
      gcongr

end PureShimura.MonodromyBounds.Ab
