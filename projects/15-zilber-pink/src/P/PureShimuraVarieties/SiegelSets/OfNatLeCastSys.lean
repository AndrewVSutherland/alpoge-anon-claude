import P.PureShimuraVarieties.SiegelSets.SeminormedAddGroupFrequently
import P.PureShimuraVarieties.SiegelSets.ProdSingletonOneLeDiv
import P.PureShimuraBounds.SpreadingOutSubrings.PriorityUp
import P.PureShimuraVarieties.SiegelSets.SysFin
import P.PureShimuraVarieties.SiegelSets.NsmulMemCastSmulEqNsmul

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace PureShimuraBounds.SiegelSetBounds.InvLeIffOneLeMulNormLePiNormTheory
open PureShimura PureShimura.Z PureShimura.H Matrix K Filter Real
variable {F : ℕ → ℕ} {S : EvenAevalIdentityValuationData} {D : Dt} {α : FlipCondition D.n ℚ} {R r b : ℕ} {y : MatrixMvPolynomialCondition D.n ℝ}

theorem comapInProof (𝒯 : Finset (Finset (Fin r))) {G : (Fin r → ℂ) × (Fin r → ℂ) → Prop} (B : ContainsSpecialLinearImpl R) (l : r ≤ R) (h : ElimCardValuationSubringCondition R G) :
    (elimCard (A 60 R) fun p : ℝ × ℝ => ∀ u, G u → polynomialInProof_4 𝒯 p.1 u.2 → polynomialInProof_4 𝒯 p.2 u.1) ∧ elimCard (A 60 R) fun t : ℝ => ∀ u, G u → polynomialInProof_4 𝒯 t u.2 := by
  have := ForAllDataInProof.intermediateFieldSubalgebraGt.sAImpl B
  have : mulIdentity (sAImpl B) r 0 := ⟨l⟩
  have := (logDet.subringLinearMap (s := sAImpl B) h).fderivEqZero.comp
  exact ⟨aMembership_2 (sAImpl B) 60, mvPolynomialValuationSubring (sAImpl B) 60⟩
theorem aevalEquivEqMinpoly (h : D.subsemiringDep D α) : submoduleInProof_31 D D α 0 := by
  refine ⟨h.2.2.1, ⟨by simp [ad], Submodule.span_eq_bot.2 fun _ ⟨_, _, x, u, o⟩ => ?_⟩, fun y m => (add_zero (matrixInProof_4 α *ᵥ y)).symm ▸ h.2.2.2 y m⟩
  have b : D.Sub ⊥ := fun _ _ b hb => by rw [(Submodule.mem_bot ℚ).1 hb, mulVec_zero]; exact zero_mem _
  rw [o, (Submodule.mem_bot ℚ).1 ((sInf_le ⟨b, zero_mem _⟩ : D.subDep 0 ≤ ⊥) u), mulVec_zero]
theorem matrixEqZero_15 : matrixInProof_4 (0 : FlipCondition D.n ℚ) = 0 := Matrix.map_zero _ Rat.cast_zero
theorem subringInProof_30 (B : ContainsSpecialLinearImpl R) : subringInProof 3 R := ⟨by decide, dvd_rfl, le_trans (by decide) B⟩
theorem normBoundInProof_59 {K : ℝ} (o : 0 ≤ K) (h : ∀ i j, |(α i j : ℝ)| ≤ K) : ‖valuationStrictBound D α y‖ ≤ D.n * (K * ‖y‖) :=
  (pi_norm_le_iff_of_nonneg (by positivity)).2 (submonoidCondition.sumLeMul_2 (M := α.map Rat.cast) h y)
variable (C : D.BaseBaseIsAlgebraicYData)
theorem powIdentity_2 : D.Base 3 (C.θ 3) (C.𝒯 3) := (C.base 3 (by decide) dvd_rfl).1
theorem aIdentity (h : y ∈ D.X) : 0 < toAffinePoint_6 (C.𝒯 3) (C.θ 3 y) := by
  obtain ⟨T, m, n⟩ := (powIdentity_2 C).model.aevalIdentity_3 y h
  exact Finset.sum_pos' (fun _ _ => by positivity) ⟨T, m, Finset.prod_pos fun i a => div_pos
    (norm_pos_iff.2 (Finset.prod_ne_zero_iff.1 n i a)) (norm_pos_iff.2 ((powIdentity_2 C).model.ne y h))⟩
theorem low (matrixIdentity_5 : H.ExpSpanBoundCondition) (sys : MatrixSubmoduleCondition_2) (normLeSum_2 : BaseExpCondition) (h : D.subsemiringDep D α) (t : ℝ) :
    ∃ c : ℝ, ∀ y ∈ D.X, 0 ≤ t → exp (-t) ≤ mvPolynomialInProof_20 C (valuationStrictBound D α y) → exp (-c) ≤ mvPolynomialInProof_20 C y := by
  obtain ⟨c, matrixIdentity_5⟩ := matrixIdentity_5 D C
  obtain ⟨c', o, lw⟩ := submonoidCondition.expPos_10 sys normLeSum_2 (powIdentity_2 C)
  obtain ⟨a, M, 𝒜, M0, -, lv, fa⟩ := subringInProof.conclusionInProof D (∏ p : _ × _, (α⁻¹ p.1 p.2).den) (Finset.prod_pos fun _ _ => Rat.den_pos _)
  obtain ⟨-, ⟨q, -, lv⟩, -⟩ := lv M M0 dvd_rfl
  obtain ⟨K, k⟩ := Finite.exists_le fun p : _ × _ × _ => |(𝒜 p.1 p.2.1 p.2.2 : ℝ)|
  refine ⟨c' * (1 + D.n * (|K| * (c * (1 + t)))), fun y m t0 e => ?_⟩
  obtain ⟨γ, g, n⟩ := matrixIdentity_5 _ (subringInProof.subsemiringDepMemOfEqOfMemMem h m) t t0 e
  obtain ⟨i, δ, d, e⟩ := fa _ (submonoidCondition.rankMulEqLeftOfIsUnitDetIsUnitDet ⟨subringInProof.subsemiringDep_3 h, fun i j => Finset.dvd_prod_of_mem (fun p : _ × _ => (α⁻¹ p.1 p.2).den) (Finset.mem_univ (i, j))⟩ (MonodromyFramework.AlgImpl.canonicalHeightsMulNonneg (inv_mem g)))
  have m' := subringInProof.subsemiringDepMemOfEqOfMemMem (lv i).1.1 (MonodromyFramework.AlgImpl.arithmeticActionMembership (MonodromyFramework.AlgImpl.canonicalHeightsMulNonneg g) (subringInProof.subsemiringDepMemOfEqOfMemMem h m))
  have e' : y = arithmeticAction δ (valuationStrictBound D (𝒜 i) (arithmeticAction γ (valuationStrictBound D α y))) := by
    rw [← subringInProof.arithmeticActionIdentity_13 δ, ← subringInProof.mulIdentity_18, ← e, ← submonoidCondition.arithmeticActionIdentity_13, mul_assoc, show algebraMapIffMul γ⁻¹ * algebraMapIffMul γ = 1 from (L.idealIdentityIdentity (R := ℚ) γ).2, mul_one,
      ← subringInProof.mulIdentity_18, nonsing_inv_mul _ (subringInProof.isUnitDet_4 h), subringInProof.nIdentity_2]
  refine (exp_le_exp.2 (neg_le_neg ?_)).trans ((lw _ m').trans_eq ((submonoidCondition.arithmeticActionIdentity_31 (powIdentity_2 C) m' d).symm.trans (congrArg _ e'.symm)))
  have := (normBoundInProof_59 (abs_nonneg K) fun a b => (k (i, a, b)).trans (le_abs_self K)).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left n (abs_nonneg K)) D.n.cast_nonneg)
  gcongr
theorem ev (c : ℝ) : ∀ᶠ s in atTop, ∀ x, exp (-c) ≤ x → (r : ℝ) ≤ s * x := (eventually_ge_atTop (r * exp c)).mono fun s l x h =>
  le_trans (by rw [mul_assoc, ← exp_add, add_neg_cancel, exp_zero, mul_one]) (mul_le_mul l h (exp_pos _).le (le_trans (by positivity) l))
theorem xLePow_55 (g : submoduleCompletion F) (s : ContainsSpecialLinearImpl R) (j : ℕ) {x : ℕ} (h : x ≤ AckLeAckLtAckRightTheory.finrankEqSubmodule (AckLeAckLtAckRightTheory.finrankEqSubmodule (F^[j] R))) : x ≤ F^[j + 1] R :=
  h.trans ((AckLeAckLtAckRightTheory.powBoundUnfold (k := 2) (s.trans (J.ackBound_7 g j.zero_le R))).trans (powBoundInProof_22 g R))

theorem hasDerivAtGtMul (matrixIdentity_5 : H.ExpSpanBoundCondition) (sys : MatrixSubmoduleCondition_2) (normLeSum_2 : BaseExpCondition) (g : submoduleCompletion F) (nm : ExplicitInequalitiesImpl F S) : supportMonomial_2 (casesZero F) S := fun D R b s l α a y m => by
  have n := nm.nm D 3 R s (subringInProof_30 s.1)
  have B := (ackBoundZeroLe g s 1).1
  have G := nm.grImpl D D α 0 3 3 R s s (subringInProof_30 s.1) (subringInProof_30 s.1) a.2 (fun _ => AckLeAckLtAckRightTheory.subringCard (le_trans (by decide) s.1)) (aevalEquivEqMinpoly a.1)
  simp only [add_zero] at G
  set C := S.C D
  have o := aIdentity C (subringInProof.subsemiringDepMemOfEqOfMemMem a.1 m)
  have hENNRealIdentity_3 : (C.r 3 : ℝ) ≤ (F^[9] R : ℕ) := Nat.cast_le.2 (n.r.trans (J.ackBound_7 g (a := 1) (by omega) R))
  have k := oneLeCastForAllData (ValInvImpTheory.factorialBound B) (comapInProof (C.𝒯 3) B n.r G).1 (fun t => ?_) (fun t t' u _ l h v e d => h v e (polynomialInProof_48 l d))
    (b := F^[9] R) (ValInvImpTheory.addIdentity_4.le.trans (powBoundInProof_22 g R)) (by positivity) (fin o ((le n.one o).trans hENNRealIdentity_3) ((xLePow_55 g s.1 9 (AckLeAckLtAckRightTheory.mulLeMax
      (le_trans (by nlinarith) (AckLeAckLtAckRightTheory.idealLeValuationBound _)) (AckLeAckLtAckRightTheory.mulLeMax le_rfl le_rfl))).trans (powBoundInProof_31 g l))) _
    ⟨y, m, 1, 1, one_ne_zero, one_ne_zero, rfl⟩ ((polynomialIff_8 one_ne_zero).2 (polynomialInProof_68 n.one o (hENNRealIdentity_3.trans (div_mul_cancel₀ _ o.ne').ge)))
  · have k := mulPos_7 ((powIdentity_2 C).model.ne y m) ((polynomialIff_8 one_ne_zero).1 k)
    rw [← inv_div, inv_pow]
    exact (inv_le_iff_one_le_mul₀' k.1).2 k.2
  · obtain ⟨c, h⟩ := low C matrixIdentity_5 sys normLeSum_2 a.1 t
    filter_upwards [ev (r := C.r 3) c]
    rintro u e _ ⟨x, m, v, v', z, z', rfl⟩ d
    have k := mulPos_7 ((powIdentity_2 C).model.ne _ (subringInProof.subsemiringDepMemOfEqOfMemMem a.1 m)) ((polynomialIff_8 z').1 d)
    exact (polynomialIff_8 z).2 (polynomialInProof_68 n.one (aIdentity C m) (e _ (h x m k.1.le (sumLeCard k.1 k.2))))

theorem lo (g : submoduleCompletion F) (nm : ExplicitInequalitiesImpl F S) (nu : ForAllDataFrameCondition F S) (he : supportMonomial_2 F S) (subringEqOne : EvalExpCondition F) (iso : ContainsSpecialLinearCardCondition_2 F) (cm : FiniteDimensionalStarCondition F) (isUnitComap : subringConditionYPairCondition_2 F) (cn : subringConditionYPairCondition F) :
    IntermediateFieldFiniteDimensional_2 (casesZero F) S := fun D R b s l y m => by
  have n := nm.nm D 3 R s (subringInProof_30 s.1)
  obtain ⟨k, k1Impl, -, -, isHomogeneousIdentity, -⟩ := n.bs
  obtain ⟨z, subringInProof_19, matrixInProof_62, zc⟩ := cm.at g s 0 1
  obtain ⟨γ, hγ, a, cs, t, t0, x, commuteIdentity, tr⟩ := isUnitComap.at g s 0 1 (by omega) y m
  have subIsSymm := (cn.at g s 1 2 (by omega) a cs).sys y m γ (MonodromyFramework.AlgImpl.canonicalHeightsMulNonneg hγ) ⟨t, t0, x, commuteIdentity, tr⟩
  replace nu := nu.at g s 0 1
  have s1 := ackBoundZeroLe g s 1
  have B := fun j => (ackBoundZeroLe g s j).1
  have G := nm.grImpl D D 0 z 3 3 _ s1 s1 (subringInProof_30 s1.1) (subringInProof_30 s1.1) (fun _ _ => AckLeAckLtAckRightTheory.subringCard (le_trans (by decide) s1.1)) matrixInProof_62
    ⟨fun _ => by simp, ⟨by rw [matrixEqZero_15, mul_zero], zc⟩, fun _ _ => by rw [matrixEqZero_15, zero_mulVec, zero_add]; exact subringInProof_19.1⟩
  simp only [matrixEqZero_15, zero_mulVec, zero_add] at G
  set C := S.C D
  have u : ∀ i j, i ≤ j → F^[i] R ≤ F^[j] R := fun i j h => J.ackBound_7 g h R
  have u' : ∀ i j, i ≤ j → ((F^[i] R : ℕ) : ℝ) ≤ (F^[j] R : ℕ) := fun i j h => Nat.cast_le.2 (u i j h)
  have b1Impl : ∀ j, 1 ≤ F^[j] R := fun j => le_trans (by decide) (B j)
  have hENNRealIdentity_3 : (C.r 3 : ℝ) ≤ (F^[9] R : ℕ) := (Nat.cast_le.2 n.r).trans (u' 1 9 (by omega))
  have submoduleInProof_41 : x ∈ Bl D (F^[1] R) := by obtain ⟨ρ, l, e⟩ := cs.K; exact impCastMul l (e ▸ commuteIdentity)
  have d := asIdealIdentity_2 (ValInvImpTheory.factorialBound (B 2)) (comapInProof (C.𝒯 3) (B 2) (n.r.trans (u 1 2 (by omega))) G).2 (((ev (r := C.r 3) (-log _)).mono fun v e => by
    rintro _ ⟨-, -, _, _, -, z', rfl⟩
    exact (polynomialIff_8 z').2 (polynomialInProof_68 n.one (aIdentity C subringInProof_19.1) (e _ (by rw [neg_neg, exp_log (aIdentity C subringInProof_19.1)]))))) (b := F^[9] R) (ValInvImpTheory.addIdentity_4.le.trans (powBoundInProof_22 g R)) le_rfl _
    ⟨y, m, 1, 1, one_ne_zero, one_ne_zero, rfl⟩
  replace d := mulPos_7 ((powIdentity_2 C).model.ne z subringInProof_19.1) ((polynomialIff_8 one_ne_zero).1 d)
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = (F^[9] R : ℕ) * ((F^[9] R : ℕ) * ((F^[9] R : ℕ) + 2)) := ⟨_, rfl⟩
  have P : ∀ j ≤ 9, ∀ w : MatrixMvPolynomialCondition D.n ℝ, ‖w‖ ≤ (F^[1] R : ℕ) + 1 → natDegreeNeEval_2 (F^[j] R) w ≤ exp p := fun j h w e =>
    hp ▸ valuationLtOne_3 (by positivity) (u' j 9 h) (by linarith [u' 1 9 (by omega)])
  have Q : ∀ w ∈ Bl D (F^[1] R), 1 ≤ exp p * ‖C.θ 3 w‖ := fun w e =>
    (nu w e.1).2.trans (mul_le_mul_of_nonneg_right (P 1 (by omega) w (e.2.trans (lt_add_one _).le)) (norm_nonneg _))
  obtain ⟨i, auxTerm, hi⟩ := expLeNorm n.one (sumLeCard d.1 d.2) (Q z subringInProof_19) hENNRealIdentity_3
  obtain ⟨α, a1, a2, a3⟩ : ∃ α, TrdegGeneralTypeCondition D (F^[2] R) α ∧ ‖valuationStrictBound D α x - x‖ ≤ 1 / (F^[1] R : ℕ) ∧
      exp (-((F^[9] R : ℕ) + (F^[9] R : ℕ) + p + p + 1)) ≤ ‖C.θ 3 (valuationStrictBound D α x) i‖ := by
    by_contra! c
    have := hi.trans ((subringEqOne.at g s 1 2 (by omega) k k1Impl _ _ (isHomogeneousIdentity i) x submoduleInProof_41 (fun α a b => (c α a b).le) z subringInProof_19.1).trans
      (mul_le_mul_of_nonneg_left (P 2 (by omega) z (subringInProof_19.2.trans (lt_add_one _).le)) (exp_pos _).le))
    rw [← exp_add, exp_le_exp] at this
    linarith
  have a4Impl : ‖valuationStrictBound D α x‖ ≤ (F^[1] R : ℕ) + 1 := (norm_le_insert' _ x).trans
    (add_le_add submoduleInProof_41.2 (a2.trans ((one_div _).trans_le (Nat.cast_inv_le_one _))))
  obtain ⟨j, measurableGtMvPolynomial, hj⟩ := expLeNorm n.one (expLeY (l2Impl auxTerm a3 ((nu _ (subringInProof.subsemiringDepMemOfEqOfMemMem a1.1 submoduleInProof_41.1)).1.trans (P 1 (by omega) _ a4Impl)))
    (he.at g s 2 9 (by omega) α a1 x submoduleInProof_41.1) (b1Impl 9)) (Q x submoduleInProof_41) hENNRealIdentity_3
  have matrixCondition_9 := B 9
  obtain ⟨β, c1, c2⟩ := iso.at g s (9 + 1) 11 (by omega) k (k1Impl.trans (u 1 _ (by omega))) _ 1 a (integralBoundBound_3 cs (u 1 _ (by omega))) (isHomogeneousIdentity j)
    (fun w e => (norm_le_pi_norm _ j).trans ((nu w e).1.trans ((normBoundPowOneLe (u 1 _ (by omega))).trans (one_mul _).ge))) x commuteIdentity
    (existsElimAlgebraicIndependent hj ((matrixEqN (Nat.ofNat_le_cast.2 matrixCondition_9) hp).trans (Nat.cast_pow _ 5).ge) (xLePow_55 g s.1 9 (AckLeAckLtAckRightTheory.derivIdealSheafIterate_pow_le
      (le_trans (le_trans (by decide) matrixCondition_9) ((AckLeAckLtAckRightTheory.bLePow_2 _).trans le_self_add))
      ((AckLeAckLtAckRightTheory.derivIdealSheafIterate_pow_le le_self_add (le_trans (le_trans (by decide) matrixCondition_9) le_self_add)).trans le_self_add)))) t t0 _ tr
  have e1 : ((F^[11] R : ℕ) : ℝ) + 1 ≤ (F^[11 + 1] R : ℕ) := by
    exact_mod_cast xLePow_55 g s.1 11 (le_trans (le_trans (by nlinarith) (AckLeAckLtAckRightTheory.idealLeValuationBound _)) (AckLeAckLtAckRightTheory.bLePow_2 _))
  have e2 := (normBoundInProof_59 (y := arithmeticAction γ y) (Nat.cast_nonneg _) fun i j => le_trans (by simpa using (ForAllDataInProof.denIsIntegral _ _ (K.P.algebraMapIff_2 (Rat.castHom ℂ) (c1.2 i j))).1) e1).trans
    (mul_le_mul_of_nonneg_right ((Nat.cast_le.2 s.2.1.1).trans (u' 0 (11 + 1) (by omega))) (by positivity))
  rw [one_mul] at c2
  have e3Impl := expLeY (l2Impl measurableGtMvPolynomial (le_trans (exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (u' 11 (11 + 1) (by omega)) (by positivity)))) c2)
    ((nu _ (subringInProof.subsemiringDepMemOfEqOfMemMem c1.1 tr.1)).1.trans (valuationLtOne_3 (by positivity) (u' 1 (11 + 1) (by omega)) (add_le_add le_rfl e2)))) (he.at g s 11 (11 + 1) (by omega) β c1 _ tr.1) (b1Impl _)
  refine (exp_le_exp.2 (neg_le_neg ((n2Impl (Nat.ofNat_le_cast.2 (B _)) (norm_nonneg y) (subIsSymm.trans
    (mul_le_mul_of_nonneg_right (u' 2 _ (by omega)) (by positivity)))).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))))).trans
    (e3Impl.trans_eq (submonoidCondition.arithmeticActionIdentity_31 (powIdentity_2 C) m hγ))
  exact_mod_cast (xLePow_55 g s.1 (11 + 1) ((AckLeAckLtAckRightTheory.derivIdealSheafIterate_pow_le le_self_add (le_trans (le_trans (by decide) (B _)) le_self_add)).trans (AckLeAckLtAckRightTheory.bLePow_2 _))).trans (powBoundInProof_31 g l)

end PureShimuraBounds.SiegelSetBounds.InvLeIffOneLeMulNormLePiNormTheory
