import P.MixedShimuraVarieties.CutOutByForms.ForallMemImageGood
import P.MixedShimuraVarieties.MixedSiegelBounds.SpanMonoAll
import P.SiegelModularVarieties.UniformOptimalBounds.AckAckLeAck2

set_option autoImplicit false
namespace OptimalSubvarieties.matrixInProof_45
open SiegelModularVarieties MixedSiegelBounds SiegelOptimalBounds
open SiegelOptimalBounds.U (ackBound_19)

theorem algebraMapIdentity_6 {m x k n a : ℕ} (powBoundCastInjective : ContainsSpecialLinearImpl x) (hn : U.A m x k n) (h : U.A m x k a) : U.A m x (k + 3) (E n a) :=
  (U.ackBound_10 n a).trans (U.A.analyticAtIdentity powBoundCastInjective (Le.add (Le.subInProof_2 h) (Le.mul Le.ackBound (Le.subInProof_2 hn)))).polynomialIdentityAckLeAck
theorem cardInProof_124 {m x k g r M : ℕ} (powBoundCastInjective : ContainsSpecialLinearImpl x) (hg : U.A m x k g) (hr : U.A m x k r) (hM : U.A m x k M) :
    U.A m x (k + 2) (Fintype.card (elimAddCases g r M)) := (MixedSiegelBounds.BaseSubalgebraCondition.cardLePow_10 g r M).trans (U.A.analyticAtIdentity powBoundCastInjective (Le.mul
      (Le.add (Le.mul (Le.subInProof_2 hr) (Le.subInProof_2 hr)) Le.ackBound) (Le.pow (Le.subInProof_2 hM) (Le.add (Le.subInProof_2 hg) (Le.subInProof_2 hg)))))

theorem ackInProof_3 (lm : ∀ g M, subringInProof 7 g M → matrixInProof_25 g M ∧ TwoNegCondition g M) (eq : SubringMvPolynomialCondition_2) (z : SubringConditionCondition) (subringInProof_8 : IdealMvPolynomialCondition) (key : hImageDisjoint) {g r M : ℕ} (lv : subringInProof 9 g M)
    (e : ℕ) (V : Set (Pt (g + r))) (hV : submoduleInProof_32 M V) (he : MvPolynomialUnivCondition (co M) (zilberPinkConjectureEqToL M V) e V) : MvPolynomialUnivCondition_2 M (ack 6 (e + (M + r) + 40)) V := by
  have powBoundCastInjective : ContainsSpecialLinearImpl (e + (M + r)) := lv.arithmeticAllDegreesForm_3.mono (by omega)
  have intermediateFieldInProof_7 := lv.subalgebraBound_2
  have rangeMeasure : ∀ {k}, U.A 0 (e + (M + r)) k e := U.A.subInProof_2 (by omega)
  have xM : ∀ {k}, U.A 0 (e + (M + r)) k M := U.A.subInProof_2 (by omega)
  have mulIdentity_50 : ∀ {k}, U.A 0 (e + (M + r)) k g := U.A.subInProof_2 (by omega)
  have ofRealMulVec : ∀ {k}, U.A 0 (e + (M + r)) k r := U.A.subInProof_2 (by omega)
  generalize e + (M + r) = x at powBoundCastInjective rangeMeasure xM mulIdentity_50 ofRealMulVec ⊢
  have nm : ∀ {k} a, a ≤ 65536 → U.A 0 x k a := fun a h => U.A.subInProof_2 (h.trans powBoundCastInjective)
  have bddSigmaLe : U.A 0 x 2 (Fintype.card (elimAddCases g r M)) := cardInProof_124 powBoundCastInjective mulIdentity_50 ofRealMulVec xM
  obtain ⟨j, hj, xj⟩ : ∃ j, evalGtIdentity (Fintype.card (elimAddCases g r M)) e + (g + r) ^ 2 < j ∧ U.A 0 x 4 j :=
    ⟨_, Nat.lt_succ_self _, U.A.analyticAtIdentity powBoundCastInjective (Le.add (Le.add (Le.mul (Le.subInProof_2 bddSigmaLe) (Le.pow (Le.add (Le.subInProof_2 rangeMeasure) Le.ackBound)
      (Le.add (Le.subInProof_2 bddSigmaLe) Le.ackBound))) (Le.pow (Le.add (Le.subInProof_2 mulIdentity_50) (Le.subInProof_2 ofRealMulVec)) Le.ackBound)) (Le.ackBound (a := 1)))⟩
  have aevalInProof_93 : U.A 0 x 6 (g * j) := U.A.analyticAtIdentity powBoundCastInjective (Le.mul (Le.subInProof_2 mulIdentity_50) (Le.subInProof_2 xj))
  have xR : U.A 0 x 6 (r * j) := U.A.analyticAtIdentity powBoundCastInjective (Le.mul (Le.subInProof_2 ofRealMulVec) (Le.subInProof_2 xj))
  have RowSubmoduleCondition : U.A 0 x 8 (g * j + r * j) := U.A.analyticAtIdentity powBoundCastInjective (Le.add (Le.subInProof_2 aevalInProof_93) (Le.subInProof_2 xR))
  obtain ⟨N, hExpEqBy_5, d1, l2Impl⟩ : ∃ N, U.A 0 x 13 N ∧ M ∣ N ∧ subringInProof 9 (g * j) N :=
    ⟨M * (E 9 (g * j + 65536)).factorial, U.A.analyticAtIdentity powBoundCastInjective (Le.mul (Le.subInProof_2 xM) (Le.primrecGtFactorial (Le.subInProof_2 (algebraMapIdentity_6 (k := 8) powBoundCastInjective (nm 9 (by norm_num))
      (U.A.analyticAtIdentity powBoundCastInjective (Le.add (Le.subInProof_2 aevalInProof_93) Le.ackBound)))))), dvd_mul_right _ _, Nat.mul_pos lv.1 (Nat.factorial_pos _), dvd_mul_left _ _⟩
  have l1 := lv.mulIdentity_10 l2Impl.1 d1
  have powBoundInProof_63 : U.A 0 x 16 (E 95 N) := algebraMapIdentity_6 powBoundCastInjective (nm 95 (by norm_num)) hExpEqBy_5
  have q := eq g N (l1.mono (by norm_num) le_rfl) r _
    ⟨powBoundInProof_63, (U.A.analyticAtIdentity (k := 14) powBoundCastInjective (Le.add (Le.subInProof_2 mulIdentity_50) (Le.subInProof_2 ofRealMulVec)) : U.A 0 x 16 _)⟩
  have up : ∀ {a}, U.A 0 x 16 a → a ≤ E 9 (ack (0 + 6) (x + 16)) := fun h => h.trans (rBound 9 _)
  have x0 : U.A 0 x 19 (E 9 (ack (0 + 6) (x + 16))) := algebraMapIdentity_6 powBoundCastInjective (nm 9 (by norm_num)) le_rfl
  generalize E 9 (ack (0 + 6) (x + 16)) = R at q up x0
  have hPowIdentity_322 : U.A 0 x 25 (E (700 * ((g * j + r * j) ^ 2 + 3)) (E 3 R)) :=
    algebraMapIdentity_6 (k := 22) powBoundCastInjective (U.A.analyticAtIdentity (k := 20) powBoundCastInjective (Le.mul Le.ackBound (Le.add (Le.pow (Le.subInProof_2 RowSubmoduleCondition.mono) Le.ackBound) Le.ackBound)))
      (algebraMapIdentity_6 powBoundCastInjective (nm 3 (by norm_num)) x0)
  obtain ⟨Θ, ⟨⟨k, h1, h2⟩, h3⟩, h4⟩ := key g r j M N e R _ V (lm g M (lv.mono (by norm_num) le_rfl)).1
    (lm g M (lv.mono (by norm_num) le_rfl)).2 (lm g N (l1.mono (by norm_num) le_rfl)).1
    (fun i hi => (lm _ N (l2Impl.mono (by norm_num) (Nat.mul_le_mul_left g hi))).1) d1 (up (nm _ le_rfl)) hj (up xj.mono) (up rangeMeasure)
    (up hExpEqBy_5.mono) (up bddSigmaLe.mono) (up (cardInProof_124 powBoundCastInjective mulIdentity_50 ofRealMulVec hExpEqBy_5).mono) (up (cardInProof_124 powBoundCastInjective aevalInProof_93.mono xR.mono hExpEqBy_5).mono) q
    ((rBound 3 R).trans (rBound _ _)) hV he fun w hw => subringInProof_8 z _ N l2Impl (lm _ N (l2Impl.mono (by norm_num) le_rfl)).1 _ w _
      ⟨(up powBoundInProof_63).trans (rBound 3 R), (up RowSubmoduleCondition.mono).trans (rBound 3 R)⟩ (hw.trans (monotoneNatOfLeSuccXBoundLe (by norm_num) R))
  exact ⟨Θ, ⟨⟨k, h1.trans (algebraMapIdentity_6 powBoundCastInjective (nm 6 (by norm_num)) hPowIdentity_322).mono, h2⟩, h3⟩, h4⟩

theorem keyTraceIdentity (l : submoduleFrame) (fb : MvPolynomialSubringCondition_2) (mvPolynomialEqAeval_2 : SubringCharZeroCondition_3) : SubringMatrixCondition_12 := by
  intro lm eq dg z subringInProof_8 key traceIdentity_3 g M lv r δ V hV
  obtain ⟨bM, powerSeriesCardLe, s⟩ := mvPolynomialEqAeval_2 g M lv
  have intermediateFieldInProof_7 := lv.subalgebraBound_2
  have powBoundCastInjective : ContainsSpecialLinearImpl (M + r) := bM.mono (Nat.le_add_right _ _)
  obtain ⟨D, e, mulEqCard, d2⟩ := existsGoodMatrixGt (r := r) l fb (lm g M powerSeriesCardLe).1 (powBoundCastInjective.E 95)
    ⟨stepIffWIdentityLe 95 (Nat.le_add_right _ _), cardLeMinpoly 95 (Nat.add_le_add_right intermediateFieldInProof_7 r)⟩
  have phiInProof := (powBoundCastInjective.E 95).E 1
  have d := evalRoot e d2 ((dg g M powerSeriesCardLe r ⊥ D _ mulEqCard _).2 _ (s r ⊥ D).1.top ((s r ⊥ D).2 _ mulEqCard.1))
  rw [show D.isHomogeneousIdentity = F.isHomogeneousIdentity (co M) from formsEqEvalIff e d2 _] at d
  have t := traceIdentity_3 g r M _ (fun e => ack 6 (e + (M + r) + 40)) (lm g M powerSeriesCardLe).1 (phiInProof.E 31)
    (cardLeMinpoly 31 ((Fintype.card_congr e).symm.trans_le ((Fintype.card_fin _).trans_le mulEqCard.2.1)))
    (A.MvPolynomialUnivCondition.mono d (polynomialIdentity_2 phiInProof (Le.pow (Le.add (Le.subInProof_2 (up le_rfl)) Le.ackBound) (Le.subInProof_2 le_rfl))))
    (fun a b h => ack_le_ack le_rfl (by omega)) (fun x => le_trans (by omega) (lt_ack_right 6 _).le)
    (ackInProof_3 lm eq z subringInProof_8 key lv) δ V hV
  refine ⟨_, ?_, t⟩
  rw [addIdentity_3, addIdentity_3, add_assoc δ]
  clear t d phiInProof mulEqCard
  generalize M + r = x at powBoundCastInjective ⊢
  have it : ∀ y, ContainsSpecialLinearImpl y → x ≤ y → ∀ n, U.A 1 y (7 * n) ((fun e => E 1 (ack 6 (E 1 e + x + 40)))^[n] y) := fun y hEdivLtOfLtMulIdentity my n => by
    induction n with
    | zero => exact U.A.subInProof_2 le_rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact U.A.E1Impl hEdivLtOfLtMulIdentity (U.A.analyticAtIdentity hEdivLtOfLtMulIdentity (Le.add (Le.add (Le.subInProof_2 (U.A.E1Impl hEdivLtOfLtMulIdentity ih)) (Le.subInProof_2 (U.A.subInProof_2 my))) Le.ackBound)).polynomialIdentityAckLeAck
  have elimInProof_5 : ContainsSpecialLinearImpl (δ + x) := powBoundCastInjective.mono (Nat.le_add_left _ _)
  have submoduleInProof_41 : U.A 0 (δ + x) 3 (E (31 + 1 + 95) x) :=
    algebraMapIdentity_6 elimInProof_5 (U.A.subInProof_2 (le_trans (by norm_num) elimInProof_5)) (U.A.subInProof_2 (Nat.le_add_left _ _))
  have lb := rBound (31 + 1 + 95) x
  generalize E (31 + 1 + 95) x = b at submoduleInProof_41 lb ⊢
  have my : x ≤ δ + E 1 b := (lb.trans (rBound 1 b)).trans (Nat.le_add_left _ _)
  have h0 := it _ (powBoundCastInjective.mono my) my (b + 2)
  refine (U.A.analyticAtIdentity (powBoundCastInjective.mono my) (Le.mul (Le.subInProof_2 h0) (Le.subInProof_2 h0))).trans ?_
  have h2 : U.A 0 (δ + x) 7 (δ + E 1 b + (7 * (b + 2) + 2)) :=
    U.A.analyticAtIdentity elimInProof_5 (Le.add (Le.add (Le.subInProof_2 (U.A.subInProof_2 (Nat.le_add_right δ x))) (Le.subInProof_2 (U.A.E1Impl elimInProof_5 submoduleInProof_41)))
      (Le.add (Le.mul Le.ackBound (Le.add (Le.subInProof_2 submoduleInProof_41.mono) Le.ackBound)) Le.ackBound))
  generalize δ + E 1 b + (7 * (b + 2) + 2) = y at h2 ⊢
  obtain ⟨w, hw⟩ : ∃ w, δ + x = w + 1 + 1 := ⟨δ + x - 2, by have : 65536 ≤ δ + x := elimInProof_5; omega⟩
  rw [hw] at h2 ⊢
  refine ackBound_19 7 (h2.trans ((ack_le_ack (show 0 + 6 ≤ 7 by norm_num) le_rfl).trans (ackBound_19 7 ?_)))
  exact le_trans (by omega) (Nat.succ_le_of_lt (add_lt_ack (7 + 1) w))

end OptimalSubvarieties.matrixInProof_45
