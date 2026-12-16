import P.SiegelModularVarieties.AnalyticZeroLoci.InrGt

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimuraBounds.Z.valuationSubringInProof
open PureShimura PureShimura.Z PureShimura.Z.valuationSubringInProof Matrix Complex MvPolynomial Filter Topology Metric PureShimura.Dt PureShimura.H PureShimura.Z.subringInProof
open SiegelModularVarieties.F (totalDegreeEqAeval)
open PureShimura.MonodromyFramework (MatrixIsOpenConvexIsConnectedData)
open PureShimura.AutomorphicForms (StarCastGtCondition cardEqT BasisAevalIdentityCondition)
variable {s : ℕ} {w : CsImpl s} {D : Dt} {c : MatrixIsOpenConvexIsConnectedData D} {k : ℕ}
section
variable {G x y z t u v j R : ℕ}
lemma toNNRealSubmodule (a : x ≤ G) (b : y ≤ G) (c : z ≤ G) (d : t ≤ G) : x + y + z * t ≤ (G + 3) ^ 3 := by
  nlinarith [Nat.mul_le_mul c d, Nat.zero_le (G ^ 3)]
lemma matrixEqN (a : x ≤ G) (b : y ≤ G) (c : z ≤ G) : x + y + z ≤ (G + 3) ^ 3 := by nlinarith [Nat.zero_le (G ^ 3), Nat.zero_le (G ^ 2)]
lemma n2Impl (a : x ≤ G) (b : y ≤ G) (c : z ≤ G) : 2 * (x * (1 + 2 * y) + z) ≤ (G + 3) ^ 3 := by
  nlinarith [Nat.mul_le_mul a b, Nat.zero_le (G ^ 3)]
lemma powBoundInProof_3 (a : x ≤ G) : 8 * x ^ 2 ≤ (G + 3) ^ 3 := by nlinarith [Nat.pow_le_pow_left a 2, Nat.zero_le (G ^ 3)]
lemma addLePow (a : x ≤ G) (b : y ≤ G) (c : z ≤ G) (d : t ≤ G) (e : u ≤ G) : x * y * z + t + u * z ≤ (G + 3) ^ 3 := by
  nlinarith [Nat.mul_le_mul (Nat.mul_le_mul a b) c, Nat.mul_le_mul e c]
lemma mulLePow_4 (a : x ≤ G + 3) (b : y ≤ G) (c : z ≤ G) : x * (y * z) ≤ (G + 3) ^ 3 :=
  (Nat.mul_le_mul a (Nat.mul_le_mul (b.trans le_self_add) (c.trans le_self_add))).trans_eq (pow_three _).symm
lemma isAdicCompleteIdeal_2 (h : x ≤ (A j R + 3) ^ 3) : x ≤ A (j + 1) R := (lIdentity h).trans_eq (addEqAck j R).symm
lemma RelativeInequalityAt {k : ℕ} (h : x ≤ A j y) (l : y ≤ A k R) : x ≤ A (j + k) R := h.trans ((monotoneInProof_9 j l).trans_eq (addIdentity_20 j k R))
lemma polynomialInProof_5 {F : ℕ → ℕ} (g : submoduleCompletion F) (h : x ≤ (F^[j] R + 3) ^ 3) : x ≤ F^[j + 1] R := aLePow_12 g ((lIdentity h).trans (monotoneIterateOfIdLeLtAckRightLe_2 (by omega) _))
end
attribute [local irreducible] A
lemma ackBound {F : ℕ → ℕ} (g : submoduleCompletion F) {R X n s ρ m k e e₁ τ : ℕ} (hn : n ≤ R) (hs : s ≤ R) (hk : k ≤ R) (he : e ≤ R) (hτ : τ ≤ R) (hρ : ρ ≤ A 1 n)
    (hm : m ≤ A 1 (s + ρ)) (h1 : e₁ ≤ A 2 (s + ρ + n)) {q e' : ℕ} (hq : q + e' ≤ F^[3] (R + ρ + e₁ * (k * (1 + 2 * τ) + e))) :
    F (R + q) ≤ F^[9] R ∧ ∀ j, j ≤ 8 * (2 * R * ((X + 2) * (R * (X + 2) ^ R)) ^ R) ^ 2 →
      m * (2 * (k * (1 + 2 * τ) + e)) * j + ρ + e' * j ≤ F^[9] (R + X) := by
  have a1 : ρ ≤ A 1 R := hρ.trans (monotoneInProof_9 1 hn)
  have a2 : s + ρ + n ≤ A 2 R := isAdicCompleteIdeal_2 (matrixEqN (hs.trans (rBound_3 1 R)) a1 (hn.trans (rBound_3 1 R)))
  have a4Impl : m ≤ A 3 R := RelativeInequalityAt hm (le_self_add.trans a2)
  have ackBound_2 : 2 * (k * (1 + 2 * τ) + e) ≤ A 1 R := lIdentity (n2Impl hk hτ he)
  have ackBound_3 : A 1 R ≤ A 4 R := monotoneIterateOfIdLeLtAckRightLe_2 (by omega) R
  have a7 : q + e' ≤ F^[4] R := hq.trans (g.mono.iterate 3 ((isAdicCompleteIdeal_2 (toNNRealSubmodule (rBound_3 4 R) (a1.trans ackBound_3) (RelativeInequalityAt h1 a2)
    (((Nat.le_mul_of_pos_left _ two_pos).trans ackBound_2).trans ackBound_3))).trans (mulLePow_15 g (by omega) R)))
  refine ⟨(g.mono (polynomialInProof_5 g (matrixEqN (matrixEqTrace g (Nat.zero_le 4) R) (le_self_add.trans a7) (Nat.zero_le _)))).trans
    ((Function.iterate_succ_apply' F 5 R).ge.trans (matrixEqTrace g (by omega) R)), fun j hj => ?_⟩
  have y : ∀ j, R ≤ A j (R + X) := fun j => le_self_add.trans (rBound_3 j _)
  have b2Impl : (X + 2) * (R * (X + 2) ^ R) ≤ A 2 (R + X) :=
    isAdicCompleteIdeal_2 (mulLePow_4 (Nat.add_le_add (le_add_self.trans (rBound_3 1 _)) (by omega)) (y 1) (finrankEqSubmodule (by omega) (by omega)))
  have b4Impl : 2 * R * ((X + 2) * (R * (X + 2) ^ R)) ^ R ≤ A 4 (R + X) := (mul_assoc _ _ _).trans_le (isAdicCompleteIdeal_2 (mulLePow_4 (by omega) (y 3)
    ((finrankEqSubmodule (b2Impl.trans le_self_add) ((y 2).trans le_self_add)).trans_eq (addEqAck 2 _).symm)))
  have up : ∀ {a j}, j ≤ 9 → a ≤ A j (R + X) → a ≤ F^[4] (R + X) := fun h l => l.trans ((mulLePow_15 g h _).trans (matrixEqTrace (j := 1) g (by omega) _))
  exact (polynomialInProof_5 g (addLePow (up (by omega) (a4Impl.trans (monotoneInProof_9 3 le_self_add))) (up (by omega) (ackBound_2.trans (monotoneInProof_9 1 le_self_add)))
    (up (by omega) (hj.trans (isAdicCompleteIdeal_2 (powBoundInProof_3 b4Impl)))) (up (by omega) (a1.trans (monotoneInProof_9 1 le_self_add)))
    (le_add_self.trans (a7.trans (g.mono.iterate 4 le_self_add))))).trans (matrixEqTrace g (by omega) _)

theorem xGtFromCols (minpolyIdentity : MonodromyFramework.CharZeroCardCondition) (cn : BasisAevalIdentityCondition) (detIdentity_11 : ballInProof_2) (mvPolynomialEqT : CardAlgOfSizeCondition) (bijAnalyticAtPiIff : BaseConditionAnalyticAtCondition) (subMembership : SubringSubCondition) : AnaConditionCondition := by
  intro pow wn analyticAtEqDet tb jt D C c F R grImpl polyInProof_5 p₁ hp₁ c₁ s X I n₁ injectiveNeSubmatrix polyInProof_17
  obtain ⟨-, sz, k, hLe_87, isHomogeneousIdentity⟩ := polyInProof_5.sz
  have ex : ∀ {p}, p ∈ D.X → C.θ 3 p c₁ ≠ 0 → MvPolynomialMemEvalIsPrimeData (totalDegreeEqAeval (C.θ 3) c₁ p) I → ∀ {M a} {𝒜 : Fin (a + 1) → FlipCondition D.n ℚ}, MatrixZModCondition M 𝒜 → 𝒜 0 = 1 →
      ∃ c₀, C.θ M p c₀ ≠ 0 ∧ ∃ β z, AnalyticAt ℂ β (totalDegreeEqAeval (C.θ 3) c₁ p ∘ I) ∧ KInProof c z 𝒜 c₀ β (totalDegreeEqAeval (C.θ 3) c₁ p ∘ I) ∧
        endInProof c (C.θ 3) c₁ p I z := fun {p} hp p1 bas {M a 𝒜} L A0Impl => by
    obtain ⟨c₀, p0⟩ := Function.ne_iff.1 ((baseInProof_5 L C).model.ne p hp)
    have b : MvPolynomialMemEvalIsPrimeData (subringMembership C M 𝒜 c₀ p) fun b => .inr (0, c₁, I b) := by
      rw [MvPolynomialMemEvalIsPrimeData, show (subringMembership C M 𝒜 c₀ p ∘ fun b => .inr (0, c₁, I b)) = _ from congrArg (· ∘ I) (subringMembershipIdentity_2 A0Impl c₁ p)]
      exact ⟨bas.1, fun j => ((subMembership D C M _ 𝒜 c₀ L p hp p0).2 c₁ j p1).adjoin_of_forall_isAlgebraic
        (by rintro _ ⟨⟨j, rfl⟩, -⟩; exact bas.2 j)⟩
    obtain ⟨f, pairIdentity, hf⟩ := PureShimura.Z.A.freeAlgebraLePow s _ _ _ b
    obtain ⟨β, h, v, -⟩ := hf _ artinLSeriesLocalResolutionDataEq pairIdentity
    obtain ⟨e, z, l, r⟩ := uniformBounds_33 (c := c) mvPolynomialEqT subMembership L A0Impl hp p0 h (v.self_of_nhds artinLSeriesLocalResolutionDataEq).symm
    rw [e] at h l
    exact ⟨c₀, p0, β, z, h.1, l, r⟩
  obtain ⟨_, _, _, l1, -⟩ := polyInProof_5.fin 1 one_pos
  obtain ⟨-, -, -, z, -, -, colIdentity⟩ := ex hp₁ n₁ polyInProof_17 l1.lv.1 l1.lv.2
  obtain ⟨v1, v2, -⟩ := c.bij.2 p₁ hp₁
  have idealEqTop : z (totalDegreeEqAeval (C.θ 3) c₁ p₁ ∘ I) ∈ c.Ω := colIdentity.2.1 ▸ v1
  obtain ⟨U, inlEqMvPolynomial, hDenThreePos, totalDegreeIffEval⟩ := bijAnalyticAtPiIff D 3 _ _ _ three_pos dvd_rfl (b3Impl C) c s _ I z c₁ p₁ hp₁ polyInProof_17 colIdentity.1 colIdentity.2.1 n₁ colIdentity.2.2
  obtain ⟨ρ, hρ, g, ind, tb⟩ := tb D c U p₁ inlEqMvPolynomial
  have good : ∀ᶠ w in 𝓝 (totalDegreeEqAeval (C.θ 3) c₁ p₁ ∘ I), AnalyticAt ℂ z w ∧ z w ∈ c.Ω ∧ (∀ᶠ w' in 𝓝 w, c.pt (z w') ∈ D.submoduleSubmodule U p₁) ∧
      mvPowerSeries_2 (totalDegreeEqAeval (C.θ 3) c₁ p₁) I (fun w => totalDegreeEqAeval (C.θ 3) c₁ (c.pt (z w))) w ∧ C.θ 3 (c.pt (z w)) c₁ ≠ 0 ∧ ‖c.pt (z w)‖ ≤ X + 1 :=
    colIdentity.1.eventually_analyticAt.and ((colIdentity.1.continuousAt.eventually (c.op.1.mem_nhds idealEqTop)).and (hDenThreePos.eventually_nhds.and (colIdentity.2.2.ev.and
      (((analyticAtGt_24 minpolyIdentity ((b3Impl C).differentiableAtGtTop c₁) colIdentity.1 idealEqTop).continuousAt.eventually_ne (by simpa only [colIdentity.2.1, v2] using n₁)).and
        (((c.analyticAtGtPolynomial.1 _ idealEqTop).continuousAt.comp colIdentity.1.continuousAt).norm.eventually_le_const (by
          simpa only [Function.comp_apply, colIdentity.2.1, v2] using injectiveNeSubmatrix.trans_lt (lt_add_one _)))))))
  obtain ⟨q₀, ⟨ρ', σ, P, finsuppStrictBound⟩, algebraMapIffMul⟩ := ((wn s c.N ρ (fun a w => D.castGt (g a) (c.pt (z w))) z _
    (fun a => analyticAtGt_24 minpolyIdentity (AutomorphicForms.P.castGtMembership cn _) colIdentity.1 idealEqTop) colIdentity.1 (injectiveFderiv minpolyIdentity (b3Impl C) hp₁ n₁ colIdentity) fun b h => ind b (totalDegreeIffEval ρ g b h)).and_eventually
      good.eventually_nhds).exists
  obtain ⟨w, ⟨⟨matrixInProof_62, idealEqTop, hDenThreePos, sc, p1, logLeSubmodule⟩, finsuppStrictBound⟩, submoduleInProof_59⟩ := den polyInProof_17.1 (algebraMapIffMul.and ((analyticAtPderivDivisibility analyticAt_const
    (analyticAtInProof_20 (g := g) (P := P) (σ := σ) minpolyIdentity cn algebraMapIffMul.self_of_nhds.1 algebraMapIffMul.self_of_nhds.2.1)).continuousAt.eventually_ne finsuppStrictBound))
  obtain ⟨p, epImpl⟩ : ∃ p, c.pt (z w) = p := ⟨_, rfl⟩
  obtain ⟨y1Impl, vAddRingChar⟩ := sc.2.self_of_nhds
  have hp := bijSubMembershipMem idealEqTop
  have inrEqPow := (c.bij.1 _ idealEqTop).2.symm
  have pW := hDenThreePos.self_of_nhds
  beta_reduce at y1Impl vAddRingChar
  rw [epImpl] at y1Impl vAddRingChar hp inrEqPow pW p1 logLeSubmodule
  subst vAddRingChar
  obtain ⟨y2, bas⟩ := gen polyInProof_17 y1Impl submoduleInProof_59
  have re := idealIdentity_5 y1Impl y2
  have colIdentity : endInProof c (C.θ 3) c₁ p I z := ⟨matrixInProof_62, inrEqPow, by rw [mvPowerSeries_2, Yv, re]; exact sc⟩
  have eW : D.submoduleSubmodule U p₁ = D.submoduleSubmodule U p := Set.ext fun y => and_congr_right fun _ =>
    ⟨fun h => sub_sub_sub_cancel_right y p p₁ ▸ sub_mem h pW.2, fun h => sub_add_sub_cancel y p p₁ ▸ add_mem h pW.2⟩
  obtain ⟨C₁, e₁, h1, tb⟩ := tb p pW s ρ ρ' σ P
  rw [eW] at tb hDenThreePos
  obtain ⟨T, hT, t0⟩ := (b3Impl C).model.aevalIdentity_3 p hp
  obtain ⟨e, he, u₀, injectiveIdentity, hs, hu⟩ := polyInProof_5.mul
  obtain ⟨m, hm, analyticAtEqDet⟩ := analyticAtEqDet s ρ
  obtain ⟨q, e', C', q0, hq, jt⟩ := jt D C c F R grImpl polyInProof_5 _ (c.bij.2 p hp).1 ρ (e₁ * (k * (1 + 2 * T.card) + e))
  have K := cardFactorial (c₁ := c₁) minpolyIdentity cn (b3Impl C) hp hT analyticAtEqDet tb jt
  obtain ⟨n1, n2Impl⟩ := ackBound (X := X) grImpl (le_self_add.trans sz) (by
    simpa using (Fintype.card_le_of_injective I (.of_comp submoduleInProof_59.injective)).trans ((Fintype.card_fin _).trans_le (le_add_self.trans sz)))
    hLe_87 he ((card_finset_fin_le T).trans (le_add_self.trans sz)) hρ hm h1 hq
  obtain ⟨u, J⟩ := measurableGtMvPolynomial cn detIdentity_11 isHomogeneousIdentity injectiveIdentity hu (1 + 2 * T.card) (|C₁| ^ (k * (1 + 2 * T.card) + e) * |C'|) (by positivity)
  generalize |C₁| ^ (k * (1 + 2 * T.card) + e) * |C'| = C₀, 2 * (k * (1 + 2 * T.card) + e) = n at K J n2Impl
  obtain ⟨M, a, 𝒜, addSubgroupInProof, evalEqFderiv⟩ := polyInProof_5.fin q q0
  obtain ⟨L, A0Impl⟩ := addSubgroupInProof.lv
  obtain ⟨c₀, p0, β, z', h, l, b⟩ := ex hp p1 bas L A0Impl
  have f1 := selfOfNhdsMonoEq (θ := C.θ 3) (g := g) (P := P) (σ := σ) (T := T) (c₁ := c₁) n
  have statement_eq_proof_type := fun z' (b : endInProof c (C.θ 3) c₁ p I z') γ => eventuallyCongrMonoEq (W := D.submoduleSubmodule U p) f1
    ((pairIdentitySecEq PureShimura.Z.A.freeAlgebraLePow mvPolynomialEqT (b3Impl C) hp p1 bas colIdentity b).fun_comp fun v => c.cd (arithmeticAction γ (c.pt v)))
  have primrecGtEncode : ∀ z', endInProof c (C.θ 3) c₁ p I z' → c.pt (z' (totalDegreeEqAeval (C.θ 3) c₁ p ∘ I)) = p := fun z' b => b.2.1 ▸ (c.bij.2 p hp).2.1
  obtain ⟨_, _, gp, -⟩ := (cn D).2.2.2.2
  have mu : ∀ δ ∈ D.subMembership M, ∀ y ∈ D.X, cardEqT D y ^ e * ‖(D.castGt (AutomorphicForms.adjoinEqA D δ) y)⁻¹ ^ (2 * e)‖ = cardEqT D (arithmeticAction δ y) ^ e := fun δ d y o => by
    obtain ⟨j0Impl, -, j1Impl⟩ := AutomorphicForms.P.valuationSubringValuation cn (idealMvPolynomial_2.subgroupEquiv_2 d) o
    rw [← j1Impl, norm_pow, norm_inv, pow_mul, ← mul_pow, mul_assoc, ← mul_pow, mul_inv_cancel₀ (norm_ne_zero_iff.2 j0Impl), one_pow, mul_one]
  have inj : Function.Injective fun γ : D.subMembership M => (⟨γ, subMembershipLePow (aevalIdentity_8 L) γ.2⟩ : D.subMembership 3) := fun _ _ k => Subtype.ext (congrArg Subtype.val k :)
  have g0Impl := fun γ : D.subMembership M => pow_pos (gp _ (addSubgroupMembership γ.2 hp)).1 e
  have s1 := (injectiveIdentity.comp_injective inj).hasSum.mul_left ((1 + ‖p‖) ^ e)
  have s2 := Summable.of_nonneg_of_le (fun γ => (g0Impl γ).le) (fun γ => hu p hp ⟨γ, subMembershipLePow (aevalIdentity_8 L) γ.2⟩) s1.summable
  obtain ⟨x, x1, finValuation⟩ := oneBound_131 h ρ
  obtain ⟨δ, j, hj, nz⟩ := matrixInProof_12 pow (a := fun γ : D.subMembership M => matrixGtCoeff c (D.submoduleSubmodule U p) (hcoordEachInl (C.θ 3) g P σ T c₁ n) (arithmeticActionBij c γ z) (totalDegreeEqAeval (C.θ 3) c₁ p ∘ I))
    (μ := fun δ γ => (D.castGt (AutomorphicForms.adjoinEqA D δ⁻¹.1) (arithmeticAction γ.1 p))⁻¹ ^ (2 * e)) (B := x ^ e' * (C₀ * polynomialMvPolynomial_6 (C.θ 3) (C.𝒯 3) k (1 + 2 * T.card) p))
    (S := 2 * R * ((X + 2) * (R * (X + 2) ^ R)) ^ R) g0Impl (fun γ => by
      have := toLinearMapToAddMonoidHom K J.1 L A0Impl evalEqFderiv l (A := hasFDerivAtIdentity s) analyticAt_const x1 (fun j _ => finValuation.self_of_nhds j) c₁ γ.2
      rw [← l.self_of_nhds.2.2.2, show subringMembership C M 𝒜 c₀ _ _ = _ from congrFun (subringMembershipIdentity_2 A0Impl c₁ _) c₁, primrecGtEncode z' b, totalDegreeEqAeval, div_self p1,
        show of (hasFDerivAtIdentity s _) = 1 from Matrix.ext fun a b => by simp [hasFDerivAtIdentity, one_apply, Pi.single_apply, eq_comm], det_one, one_pow,
        one_mul, mul_one, arithmeticActionIdentity_66 cn (b3Impl C) isHomogeneousIdentity (subMembershipLePow (aevalIdentity_8 L) γ.2) hp, ← mul_assoc] at this
      exact (congrArg norm (statement_eq_proof_type z' b γ).symm).trans_le this) (by
      beta_reduce
      rw [eventuallyCongrMonoEq (z := arithmeticActionBij c (1 : D.subMembership M) z) (z' := z) f1 ((matrixInProof_62.continuousAt.eventually (c.op.1.mem_nhds idealEqTop)).mono fun w h =>
        (congrArg c.cd (AutomorphicForms.P.arithmeticActionEqEval _)).trans (c.bij.1 _ h).2), matrixGtCoeff, if_pos hDenThreePos, hcoordEachInl, epImpl]
      exact mul_ne_zero (mul_ne_zero p1 (pow_ne_zero 2 t0)) (pow_ne_zero n finsuppStrictBound))
    (fun δ γ => (mu _ δ⁻¹.2 _ (addSubgroupMembership γ.2 hp)).trans (by rw [← AutomorphicForms.P.arithmeticActionIdentity]; rfl)) s2 (by
      have u0 : ∀ γ, 0 ≤ u₀ γ := fun γ => nonneg_of_mul_nonneg_right ((pow_nonneg (norm_nonneg _) e).trans (hu p hp γ)) (by positivity)
      have c1 := (hasSum_le (fun γ : D.subMembership M => hu p hp ⟨γ, subMembershipLePow (aevalIdentity_8 L) γ.2⟩) s2.hasSum s1).trans
        (mul_le_mul_of_nonneg_left ((tsum_comp_le_tsum_of_inj injectiveIdentity u0 inj).trans hs) (by positivity))
      have c2 : 1 + ‖p‖ ≤ X + 2 := by linarith
      have c3Impl := (gp p hp).1.le
      have ofNatCond : (1 + ‖p‖) * 1 ≤ (X + 2) * (R * (X + 2) ^ R * cardEqT D p) := mul_le_mul c2 ((polyInProof_5.con p hp).1.trans (by gcongr)) one_pos.le
        (by positivity)
      have ofNatCond_2 := (pow_le_pow_right₀ (AutomorphicForms.P.logBound_2 p) he).trans (pow_le_pow_left₀ (by positivity) ((mul_one _).ge.trans ofNatCond) R)
      rw [← mul_assoc, mul_pow] at ofNatCond_2
      have dvdRflAlg := ofNatCond_2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one c3Impl (gp p hp).2.1 he) (by positivity))
      rw [show arithmeticAction (1 : D.subMembership M).1 p = p from AutomorphicForms.P.arithmeticActionEqEval p]
      push_cast
      nlinarith [mul_le_mul_of_nonneg_right dvdRflAlg (Nat.cast_nonneg (α := ℝ) R)])
  obtain ⟨J', b1Impl⟩ := arithmeticActionLeSum J ⟨_, subMembershipLePow (aevalIdentity_8 L) δ⁻¹.2⟩ (pow_nonneg (tsum_nonneg J.2.2.1) j)
  refine ⟨p, hp, p1, re, M, a, 𝒜, c₀, addSubgroupInProof.mono n1, p0, inrGt_2 (existsSingleGtPow K (ν := fun y => (D.castGt (AutomorphicForms.adjoinEqA D δ⁻¹.1) y)⁻¹ ^ (2 * e))
    (Ψ₁ := fun y => C₀ * polynomialMvPolynomial_6 (C.θ 3) (C.𝒯 3) k (1 + 2 * T.card) (arithmeticAction δ⁻¹.1 y) * cardEqT D (arithmeticAction δ⁻¹.1 y) ^ e) (fun y o =>
    ⟨?_, J.1 _, b1Impl y o⟩) j) J' L A0Impl evalEqFderiv p1 (n2Impl _ hj) mvPolynomialEqT subMembership hp p0 (fun z z' w e => by rw [f1 z z' w e, e.self_of_nhds])
    (fun z w a o => ((analyticAtInProof_28 minpolyIdentity cn (b3Impl C) n z w a o).mul (((analyticAtGt_24 minpolyIdentity (AutomorphicForms.P.castGtMembership cn _) a o).inv
      (AutomorphicForms.P.valuationSubringValuation cn (idealMvPolynomial_2.subgroupEquiv_2 δ⁻¹.2) (bijSubMembershipMem o)).1).pow _)).pow _) fun z' b' => (tsum_congr fun γ : D.subMembership M => ?_).trans_ne nz⟩
  · rw [mul_assoc, mu _ δ⁻¹.2 y o, arithmeticActionIdentity_66 cn (b3Impl C) isHomogeneousIdentity (subMembershipLePow (aevalIdentity_8 L) δ⁻¹.2) o]
  · refine Eq.trans ?_ (congrArg (fun t => (t * _) ^ (j + 1)) (statement_eq_proof_type z' b' γ))
    change matrixGtCoeff _ _ _ (arithmeticActionBij c γ z') _ = (matrixGtCoeff _ _ _ (arithmeticActionBij c γ z') _ * _) ^ _
    unfold matrixGtCoeff
    split_ifs
    · beta_reduce
      rw [(arithmeticActionIdentity_55 γ.2 (b'.2.1 ▸ (c.bij.2 p hp).1)).2, primrecGtEncode z' b']
    · rw [zero_mul, zero_pow j.succ_ne_zero]
end PureShimuraBounds.Z.valuationSubringInProof
