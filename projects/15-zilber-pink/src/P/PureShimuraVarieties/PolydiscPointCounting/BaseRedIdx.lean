import P.PureShimuraVarieties.PolydiscPointCounting.Monotone

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.AppendBijTheory
open Matrix PureShimura PureShimura.Dt PolydiscPointCounting Filter

theorem submonoidCharZero {c t : ℕ} (B : ContainsSpecialLinearImpl t) (l : c ≤ t) (k : ℕ) : (fun t => A 10 (t + c))^[k] t ≤ A (11 * k) t := by
  induction k with
  | zero => exact le_rfl
  | succ k h =>
    rw [Function.iterate_succ_apply']
    exact (monotoneInProof_9 10 (ValInvImpTheory.ad B h (ValInvImpTheory.powIdentity_2 l))).trans_eq (ValInvImpTheory.addIdentity_4.trans (congrArg (A · t) (by ring)))
theorem addLeAck_3 {c t : ℕ} (B : ContainsSpecialLinearImpl t) (l : c ≤ t) : mvPolynomialPolynomial (casesZero fun t => A 10 (t + c)) t ≤ ack 7 (ack 7 (A 1 t)) := by
  have h : casesZero _ t ≤ _ := submonoidCharZero B l 99
  unfold mvPolynomialPolynomial
  generalize casesZero (fun t => A 10 (t + c)) t = y at h ⊢
  rw [casesZero, ← Function.iterate_mul]
  refine (submonoidCharZero B l _).trans ((J.ackBound_14 6 _ _).trans (J.polynomialEqMatrix 7 ?_))
  rw [← mul_assoc]
  exact (ValInvImpTheory.ad B (ValInvImpTheory.powIdentity_2 le_rfl) (ValInvImpTheory.evalGtIdentity B (ValInvImpTheory.coeffEqSupport B (by decide)) h)).trans ((J.ackBound_14 6 _ _).trans
    (J.polynomialEqMatrix 7 (ValInvImpTheory.ad (j := 0) B le_rfl (ValInvImpTheory.coeffEqSupport B (by decide)))))

theorem containsSpecialLinear_7 (lv : PureShimura.F.CanonicalHeightsImpl) (addBound_3 : PureShimura.F.LieSubmoduleCondition) (F S) : MatrixConditionSubalgebraCondition F S := fun evalEqSuccAbove li ac g notBallCountable ge withLpEqStar re D C M R sd c l => by
  obtain rfl : C = S.C D := c.2.trans (notBallCountable D).2.symm
  obtain ⟨K, ζ, z, b₀, b0Impl, i⟩ := withLpEqStar D M R sd l
  have r := J.idLeG g.tosubmoduleCompletion
  have B : ContainsSpecialLinearImpl (F R) := sd.1.trans (r R)
  have n1 : D.n ≤ F R := sd.2.1.1.trans (r R)
  have fa : ∀ {j} x, j ≤ 9 → A j x ≤ F x := fun x h => (ValInvImpTheory.monotoneIterateOfIdLeLtAckRightLe h).trans (g.le x)
  have valueEqZero_24 : ∀ x, ack 7 x ≤ F x := fun x => le_trans (ack_le_ack (by decide) le_rfl) (g.pairIdentity x)
  obtain ⟨b, hb⟩ : ∃ b, b = A 3 (F R) := ⟨_, rfl⟩
  have b1Impl : F R ≤ b := hb ▸ ValInvImpTheory.powIdentity_2 le_rfl
  have b2Impl : b ≤ F (F R) := hb ▸ fa _ (by decide)
  have b3Impl : F b ≤ casesZero F R := (g.mono b2Impl).trans (J.ackBound_7 g.tosubmoduleCompletion (a := 3) (by decide) R)
  have B' : ContainsSpecialLinearImpl b := B.trans b1Impl
  have p0 : (0 : ℝ) < F R := Nat.cast_pos.2 (J.aIdentity g.tosubmoduleCompletion R)
  have constantCoeffEqAdd : mvPowerSeries_3 D b := have e := (r R).trans b1Impl
    ⟨B', ⟨n1.trans b1Impl, fun i j k => (sd.2.1.2 i j k).trans (Nat.cast_le.2 e)⟩, fun j =>
      let ⟨P, u, v, w, x⟩ := sd.2.2 j; ⟨P, u, v.trans e, fun i => (w i).trans (Nat.cast_le.2 e), x⟩⟩
  obtain ⟨PP, p1, p2⟩ := cardIff D.n b
  refine ⟨J.aIdentity (J.submoduleCompletion_2 g.tosubmoduleCompletion) R, PP, 1 / b, p1.trans (((ValInvImpTheory.finrankEqSubmodule B' (ValInvImpTheory.ad B' (ValInvImpTheory.evalGtIdentity (j := 0) B' (ValInvImpTheory.coeffEqSupport B' (by decide)) le_rfl)
    (ValInvImpTheory.coeffEqSupport B' (by decide))) (ValInvImpTheory.evalGtIdentity B' (ValInvImpTheory.powIdentity_2 (n1.trans b1Impl)) (ValInvImpTheory.powIdentity_2 (n1.trans b1Impl)))).trans (fa _ (by decide))).trans b3Impl),
    fun y m => ?_, fun P m => ⟨fun U y N u v w => ?_, mulLeMulOfNonnegRightCastLe_4 (evalEqSuccAbove D M _ _ _ l.1 l.2.1 ((S.C D).base M l.1 l.2.1).1 1 ![ζ] _ b
      (li 1 _ _ B (le_trans (by decide) B) fun i => by rwa [Subsingleton.elim i 0]) (ge D R b sd b1Impl).1
      (ac D _ K M 1 _ _ b i (hb ▸ monotoneInProof_9 3 b0Impl)) P ((p2 P).1 m)) (pderivDivisibilityBound ?_)⟩⟩
  · obtain ⟨γ, a, P, u, v⟩ := (re D R sd).1 y m
    obtain ⟨t, t1, t2, t3Impl⟩ := ((re D R sd).2.2 M l.1 l.2.2).2 γ (AdelicGaloisAction.subMembershipLePow (one_dvd _) a)
    exact ⟨_, t3Impl, _, (p2 _).2 (castLeSubgroup (mulIdentity_132 (subringSubsetClosureMem t1) u) (hb ▸ ValInvImpTheory.evalGtIdentity B (ValInvImpTheory.powIdentity_2 n1) (ValInvImpTheory.evalGtIdentity B (ValInvImpTheory.powIdentity_2 le_rfl) (ValInvImpTheory.powIdentity_2 le_rfl)))),
      TorCondition.arithmeticActionIdentity t⁻¹ γ y ▸ impSubmodule (PureShimuraBounds.F.NcardLeNcardElimNoneTheory.polynomialIdentityEqRes (((lv D 1).1 _).1 (inv_mem t2)).1 v) (one_div_le_one_div_of_le p0 (Nat.cast_le.2 b1Impl))⟩
  · obtain ⟨q, k⟩ := ((addBound_3 D U y v).2.1 N).1 w
    exact ⟨q, fun i j => le_trans (by exact_mod_cast (re D b constantCoeffEqAdd).2.1 U y N q ⟨P, (p2 P).1 m, u⟩ v k i j)
      (mul_le_mul_of_nonneg_right (Nat.cast_le.2 b3Impl) (sq_nonneg _)), k.2⟩
  · exact (addLeAck_3 B' b1Impl).trans ((valueEqZero_24 _).trans ((g.mono ((valueEqZero_24 _).trans (g.mono ((fa _ (by decide)).trans (g.mono b2Impl))))).trans
      (J.ackBound_7 g.tosubmoduleCompletion (a := 5) (by decide) R)))

theorem baseRedIdx : MatrixCondition_39 := fun evalEqSuccAbove li ac ge i0 re leCiSupBddAboveRangeLe D C M M0 M3Impl => by
  obtain ⟨K, s, ζ, b₀, i⟩ := i0 D C M M0 M3Impl
  obtain ⟨F, f⟩ := li s ζ
  obtain ⟨c, PP, c0, r⟩ := re D M M0
  obtain ⟨K', g⟩ := ge D
  have z : ∀ x : ℤ, ∀ᶠ b : ℕ in atTop, x ≤ b := fun x => tendsto_natCast_atTop_atTop.eventually_ge_atTop x
  have y : ∀ x : ℝ, ∀ᶠ b : ℕ in atTop, x ≤ b := fun x => tendsto_natCast_atTop_atTop.eventually_ge_atTop x
  obtain ⟨b, ⟨b1Impl, -⟩, b2Impl, b3Impl, b4Impl⟩ := (g.and ((eventually_ge_atTop (A 3 b₀)).and ((y (1 / c)).and
    (PP.eventually_all.2 fun P _ => show ∀ᶠ b in atTop, subringMvPolynomial b P from
      eventually_all.2 fun i => eventually_all.2 fun j => (z _).and (z _))))).exists
  have p : (0 : ℝ) < b := (one_div_pos.2 c0).trans_le b3Impl
  choose E e using fun P => leCiSupBddAboveRangeLe D P _ (one_div_pos.2 p)
  refine eventually_atTop.1 (((eventually_gt_atTop 0).and ((eventually_ge_atTop PP.card).and ((eventually_ge_atTop (mvPolynomialPolynomial (casesZero F) b)).and
    (PP.eventually_all.2 fun P _ => y (E P))))).mono fun a ⟨a1, a2, a3, a4Impl⟩ => ⟨a1, PP, 1 / b, a2, fun x m => ?_, fun P m =>
      ⟨fun U x N u v w => (e P U x N u v w).imp fun q k => ⟨fun i j => (k.1 i j).trans
        (mul_le_mul_of_nonneg_right (a4Impl P m) (sq_nonneg _)), k.2⟩,
      mulLeMulOfNonnegRightCastLe_4 (evalEqSuccAbove D M _ _ _ M0 M3Impl (C.base M M0 M3Impl).1 s ζ F b f b1Impl (ac D C K M s ζ _ b i b2Impl) P (b4Impl P m)) (pderivDivisibilityBound a3)⟩⟩)
  obtain ⟨γ, u, P, v, w⟩ := r x m
  exact ⟨γ, u, P, v, impSubmodule w ((one_div_le p c0).2 b3Impl)⟩

end PureShimuraBounds.AppendBijTheory
