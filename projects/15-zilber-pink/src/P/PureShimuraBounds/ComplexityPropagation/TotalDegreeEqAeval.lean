import P.PureShimuraBounds.ComplexityPropagation.DifPosH
import P.PureShimuraBounds.ComplexityPropagation.AevalIdentity
import P.PureShimuraBounds.ComplexityPropagation.ZModIdentity

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.ComplexityBounds.LtSuccIffEvalXTheory
open PureShimura PureShimura.SpecialPointFrobenius Matrix Finset Polynomial PureShimuraBounds.AckLeAckLtAckRightTheory
variable {F G : Sc} {R n a c : ℕ} (g : submoduleCompletion F)
include g

theorem valuationBoundContainsSpecialLe (k R : ℕ) : A (9 * k) R ≤ F^[k] R := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => rw [Function.iterate_succ_apply', mul_add, add_comm, ← addIdentity_4]; exact (g.le _).trans (g.mono ih)
omit g in
theorem mulEqDiagonal (j : ℕ) : F (F^[j] R) ≤ F^[j + 1] R := (Function.iterate_succ_apply' F j R).ge
variable (b : ContainsSpecialLinearImpl R)
include b
omit g in
theorem polynomialXSubCNeZero {K : Type} [CommRing K] (l : c ≤ R) : IsAlgebraicSubringCondition R (c : K) := by
  simpa using subringInProof_14 (K := K) (c := c) (R := R) (by simpa using l) (b2Impl b)
section
variable (j : ℕ) {K ι : Type} [CommRing K] {x y : K} {s : Finset ι} {u v : ι → K}
theorem evalGtIdentity (h : a ≤ F^[j] R) (h' : c ≤ F^[j] R) : a * c ≤ F^[j + 1] R :=
  (mulLeMax h h').trans ((submoduleCompletionMonotoneIterate g (containsSpecialLinear_2 g b j) (k := 1)).trans (mulEqDiagonal j))
theorem evalIdentity_4 (h : a ≤ F^[j] R) (h' : c ≤ F^[j] R) : a ^ c ≤ F^[j + 1] R :=
  (derivIdealSheafIterate_pow_le (le_add_right h) (le_add_right h')).trans ((submoduleCompletionMonotoneIterate g (containsSpecialLinear_2 g b j) (k := 1)).trans (mulEqDiagonal j))
theorem natDegreeNeEval_2 (h : a ≤ F^[j] R) (h' : c ≤ F^[j] R) : a + c ≤ F^[j + 1] R := (addBound_37 g (containsSpecialLinear_2 g b j) h h').trans (mulEqDiagonal j)
theorem algGt (h : IsAlgebraicSubringCondition (F^[j] R) x) (h' : IsAlgebraicSubringCondition (F^[j] R) y) : IsAlgebraicSubringCondition (F^[j + 1] R) (x + y) := subringMono (subringMonoSubringCard_2 g (containsSpecialLinear_2 g b j) h h') (mulEqDiagonal j)
theorem subringMonoSubmodule (h : IsAlgebraicSubringCondition (F^[j] R) x) (h' : IsAlgebraicSubringCondition (F^[j] R) y) : IsAlgebraicSubringCondition (F^[j + 1] R) (x - y) := subringMono (subringCardSubringMono g (containsSpecialLinear_2 g b j) h h') (mulEqDiagonal j)
theorem prodMembership_17 (l : #s ≤ F^[j] R) (h : submoduleInProof_32 (F^[j] R) u) : IsAlgebraicSubringCondition (F^[j + 1] R) (∏ i ∈ s, u i) :=
  subringMono (prodMembership_2 g (containsSpecialLinear_2 g b j) l fun i _ => h i) (mulEqDiagonal j)
theorem sumMemMul_2 (l : #s ≤ F^[j] R) (h : submoduleInProof_32 (F^[j] R) u) (h' : submoduleInProof_32 (F^[j] R) v) : IsAlgebraicSubringCondition (F^[j + 1] R) (∑ i ∈ s, u i * v i) :=
  subringMono (sumMemMul g (containsSpecialLinear_2 g b j) l h h') (mulEqDiagonal j)
theorem powMembership_2 (h : IsAlgebraicSubringCondition (F^[j] R) x) (l : c ≤ F^[j] R) : IsAlgebraicSubringCondition (F^[j + 1] R) (x ^ c) := by
  have := prodMembership_17 g b j (s := range c) ((card_range c).trans_le l) fun _ => h
  rwa [prod_const, card_range] at this
theorem natAbsProdMembership {x : ℂ} {z : ℤ} (h : IsAlgebraicSubringCondition (F^[j] R) x) (l : |z| ≤ (F^[j] R : ℕ)) : IsAlgebraicSubringCondition (F^[j + 1] R) (x ^ z) := by
  obtain ⟨k, rfl | rfl⟩ := z.eq_nat_or_neg
  · rw [zpow_natCast]; exact powMembership_2 g b j h (by simpa using l)
  · rw [_root_.zpow_neg, zpow_natCast]; exact subringFderivIdentity (powMembership_2 g b j h (by simpa using l))
end
theorem subringInProof_456 (l : n ≤ R) {M : FlipCondition n ℚ} (h : subringInProof_5 R M) (l' : c ≤ R) : subringInProof_5 (F^[2] R) (M ^ c) := by
  have B := factorialBoundIdentity g b
  have : ∀ k, subringInProof_5 (finrankEqSubmodule^[8 * k] (F R)) (M ^ k) := fun k => by
    induction k with
    | zero => exact fun i j => by rw [pow_zero, one_apply]; split_ifs; exacts [filterIff_2 B, subringCard (b2Impl B)]
    | succ k ih =>
      have e := (le1Impl g R).trans (xLePow_2 (8 * k) _)
      intro i j
      rw [pow_succ, show 8 * (k + 1) = 4 + (4 + 8 * k) by ring, Function.iterate_add_apply, Function.iterate_add_apply, mul_apply]
      exact sumMembership_3 ((card_fin n).trans_le (l.trans (e.trans (xLePow_2 4 _)))) fun t _ => subringCard_2 (ih i t) (subringMono (h t j) e) ((b2Impl b).trans e)
  have e : 32 * c ≤ F R := (mulLeMax (b2Impl b) l').trans (submoduleCompletionMonotoneIterate g b (k := 1))
  exact (this c).mono ((powBoundInProof_211 (R := F R) (by omega)).trans ((monotoneSubmoduleCompletion g (F^[1] R)).trans (mulEqDiagonal 1)))

theorem aevalIdentity_3 (l : n ≤ R) {M : FlipCondition n ℚ} (h : subringInProof_5 R M) : ∃ P : ℚ[X], subalgebraInProof_3 (F^[16] R) (aeval M P) ∧ Set.InjOn (aeval · P) (rtImpl M) ∧
    ∀ x ∈ rtImpl M, aeval x P ≠ 0 ∧ ∀ y ∈ rtImpl M, x + y ∈ rtImpl M → aeval (x + y) P = aeval x P * aeval y P := by
  classical
  have B := containsSpecialLinear_2 g b
  obtain ⟨Λ, e, lc⟩ : ∃ Λ : Finset ℂ, rtImpl M = Λ ∧ Λ.card ≤ (minpoly ℚ M).natDegree := ⟨_, rootSet_def _ _,
    (Multiset.toFinset_card_le _).trans ((card_roots' _).trans natDegree_map_le)⟩
  have dg : (minpoly ℚ M).natDegree ≤ n :=
    (natDegree_le_of_dvd M.minpoly_dvd_charpoly M.charpoly_monic.ne_zero).trans_eq (by simp)
  replace lc := (lc.trans dg).trans l
  have hboundaryEq : ∀ t : Λ, IsAlgebraicSubringCondition (F^[5] R) (t : ℂ) := fun t => by
    obtain ⟨z, z0, z1Impl⟩ := algebraMapDistinct_10 M (e.ge t.2)
    exact subringMono (submoduleMatrix_5.mulEqDiagonal_2 b ((Fintype.card_fin n).trans_le l) (h.map _) z0 z1Impl) ((monotoneInProof_5 (by omega) R).trans (valuationBoundContainsSpecialLe g 5 R))
  have b3Impl : A 1 (F^[2] R) ≤ F^[3] R := (monotoneSubmoduleCompletion g _).trans (mulEqDiagonal 2)
  obtain ⟨u, u1, χ, c1, c2, c3Impl⟩ := addEqMul_44 Λ (A 1 (F^[2] R))
    (fun σ a ha => e.le (rootSet_mapsTo σ.toRingHom.toRatAlgHom (e.ge ha))) (fun a a' ne => by
      obtain ⟨ψ, hψ⟩ := not_forall.1 (mt (Module.forall_dual_apply_eq_zero_iff ℚ (a - a' : ℂ)).1 (sub_ne_zero.2 (Subtype.coe_ne_coe.2 ne)))
      obtain ⟨x, ⟨x1, x2Impl⟩, powBoundInProof_2⟩ := (K.ForAllDataInProof.intermediateFieldSubalgebraGt_2 Λ (F^[2] R) {v | ∃ a b c : Λ, (c : ℂ) = a + b ∧
          v = fun i => (Pi.single a 1 : Λ → ℂ) i + (Pi.single b 1 : Λ → ℂ) i - (Pi.single c 1 : Λ → ℂ) i} (B 2)
        ((Fintype.card_coe Λ).trans_le (lc.trans (up g R 0 2))) (by
          rintro _ ⟨p, q, r, -, rfl⟩
          exact submoduleIff_15.2 fun i => subringMonoSubmodule g b 1 (algGt g b 0 (submoduleSingle b p i) (submoduleSingle b q i)) (submoduleSingle (B 1) r i))).2
        (.X a - .X a') ((MvPolynomial.totalDegree_sub _ _).trans (le_trans (by simp) (b2Impl (B 2) (k := 1)))) ⟨fun i => ψ i, by
          rintro _ ⟨p, q, r, k, rfl⟩
          simp [dotProduct, add_mul, sub_mul, sum_add_distrib, Pi.single_apply, k], by
          rw [map_sub] at hψ
          simpa using (Rat.cast_ne_zero (α := ℂ)).2 hψ⟩
      have rangeMeasure : ∀ i, ((x i).num : ℚ) = x i := fun i => Rat.coe_int_num_of_den_eq_one (x2Impl i).1
      refine ⟨fun i => (x i).num, fun p q r k => ?_, fun i => ?_, fun k => powBoundInProof_2 ?_⟩
      · have := x1 _ ⟨p, q, r, k, rfl⟩
        simp only [dotProduct, add_mul, sub_mul, sum_add_distrib, sum_sub_distrib, Pi.single_apply, ite_mul, one_mul, zero_mul,
          sum_ite_eq', mem_univ, if_true, sub_eq_zero] at this
        rw [← rangeMeasure p, ← rangeMeasure q, ← rangeMeasure r] at this
        exact_mod_cast this.symm
      · have := (x2Impl i).2
        rw [← rangeMeasure i] at this
        exact_mod_cast this
      · rw [map_sub, MvPolynomial.eval_X, MvPolynomial.eval_X, ← rangeMeasure a, ← rangeMeasure a', show (x a).num = (x a').num from k, sub_self])
    (M := F^[7] R) (evalGtIdentity g b 6 (evalIdentity_4 g b 5 (natDegreeNeEval_2 g b 4 (evalGtIdentity g b 3 (b2Impl (B 3)) b3Impl) (b2Impl (B 4))) (lc.trans (up g R 0 5)))
      ((evalGtIdentity g b 3 b3Impl b3Impl).trans (up g R 4 6)))
  replace u1 : u ≤ F^[11] R := u1.trans (evalGtIdentity g b 10 ((evalGtIdentity g b 0 lc lc).trans (up g R 1 10))
    (natDegreeNeEval_2 g b 9 (evalGtIdentity g b 8 (lc.trans (up g R 0 8)) (natDegreeNeEval_2 g b 7 le_rfl le_rfl)) (b2Impl (B 9))))
  obtain ⟨P, hP⟩ := univGtPow (minpoly ℚ M) χ fun σ a ha => c1 σ a (e.le ha)
  have finsuppAntidiagIffDegree := minpoly.monic (isIntegralInProof_36 M)
  obtain ⟨y, y1Impl, y2⟩ := (natDegreeNeEval g.le (F^[14] R) (Fin (n + 1)) Λ (of fun t k => (t : ℂ) ^ k.1) (fun t => χ t) ⊥ (B 14)
    ((Fintype.card_fin _).trans_le ((natDegreeNeEval_2 g b 0 l (b2Impl b)).trans (up g R 1 14)))
    (fun t k => subringMono (powMembership_2 g b 5 (hboundaryEq t) ((Nat.lt_succ_iff.1 k.2).trans (l.trans (up g R 0 5)))) (up g R 6 14)) fun t => by
      obtain ⟨k, k1Impl, k2Impl⟩ := (c3Impl t t.2).1
      beta_reduce
      rw [k2Impl]
      exact prodMembership_17 g b 13 ((Fintype.card_coe Λ).trans_le (lc.trans (up g R 0 13))) fun s => natAbsProdMembership g b 12
        (algGt g b 11 (polynomialXSubCNeZero (B 11) u1) (subringMono (hboundaryEq s) (up g R 5 11))) ((k1Impl s).trans (Nat.cast_le.2 (up g R 7 12)))).2
    (fun k => (P %ₘ minpoly ℚ M).coeff k) (funext fun t => by
      rw [← hP t (e.ge t.2), ← aeval_modByMonic_eq_self_of_root (q := minpoly ℚ M) (mem_rootSet.1 (e.ge t.2)).2,
        aeval_eq_sum_range' (Nat.lt_succ_of_le ((natDegree_modByMonic_le P finsuppAntidiagIffDegree).trans dg)), sum_range]
      simp only [mulVec, dotProduct, of_apply, Rat.smul_def, mul_comm])
  have ev : ∀ t ∈ Λ, aeval t (∑ k : Fin (n + 1), monomial k.1 (y k)) = χ t := fun t ht => by
    refine Eq.trans ?_ (congrFun y1Impl ⟨t, ht⟩)
    simp only [map_sum, aeval_monomial, mulVec, dotProduct, of_apply, eq_ratCast, mul_comm]
  refine ⟨∑ k : Fin (n + 1), monomial k.1 (y k), fun i j => ?_, e ▸ fun s hs t ht k => c2 hs ht ((ev s hs).symm.trans (k.trans (ev t ht))),
    e ▸ fun s hs => ⟨(ev s hs).symm ▸ (c3Impl s hs).2.1, fun t ht k => by rw [ev s hs, ev t ht, ev _ k, (c3Impl s hs).2.2 t ht k]⟩⟩
  simp only [map_sum, aeval_monomial, ← Algebra.smul_def, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  exact sumMemMul_2 g b 15 ((card_fin _).trans_le ((natDegreeNeEval_2 g b 0 l (b2Impl b)).trans (up g R 1 15))) (y2.mono (mulEqDiagonal 14)) fun k =>
    subringMono (subringInProof_456 g b l h ((Nat.lt_succ_iff.1 k.2).trans l) i j) (up g R 2 15)

omit g b in
theorem totalDegreeEqAeval_2 (h : WithTopCondition F G) : PolynomialNatDegreeCondition G := fun D 𝔱 x R s t m => by
  have g := h.1
  have b := s.1
  have l : D.n ≤ R := s.2.1
  refine aevalIdentity_106 D 𝔱 x m (submoduleInProof_32 (F^[5] R)) (subalgebraInProof_3 (G R)) (fun i j => ?_) (fun ι V f c k => ?_) fun a ha => ?_
  · rw [one_apply]; split_ifs
    exacts [filterIff_2 (b.trans (h.valuationBound_10 R 0)), subringCard ((b2Impl b).trans (h.valuationBound_10 R 0))]
  · obtain ⟨v, v1, v2, -⟩ := Submodule.exists_fun_fin_finrank_span_eq ℚ {x ∈ 𝔱 | submoduleInProof_32 R x}
    have r := ((Submodule.finrank_le (Submodule.span ℚ {x ∈ 𝔱 | submoduleInProof_32 R x})).trans_eq (Module.finrank_fin_fun ℚ)).trans l
    obtain ⟨u, u1, primrecGtUnpair⟩ := equivLeCard ((Submodule.span_range_subtype_eq_top_iff 𝔱 fun i => (v1 i).1).2
      (v2.trans (le_antisymm (Submodule.span_le.2 fun _ a => a.1) t))) V f k
    replace u1 : u ≤ F^[3] R := u1.trans (evalGtIdentity g b 2 (c.trans (natDegreeNeEval_2 g b 1 (evalGtIdentity g b 0 l l) (l.trans (up g R 0 1)))) (r.trans (up g R 0 2)))
    refine ⟨_, fun i => ?_, primrecGtUnpair⟩
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact sumMemMul_2 g b 4 ((card_fin _).trans_le (r.trans (up g R 0 4))) (fun k => powMembership_2 g b 3 (polynomialXSubCNeZero (containsSpecialLinear_2 g b 3) u1)
      (k.2.le.trans (r.trans (up g R 0 3)))) fun k => subringMono ((v1 k).2 i) (up g R 0 4)
  · exact (aevalIdentity_3 g (containsSpecialLinear_2 g b 6) (l.trans (up g R 0 6)) ((subringInProof_73 g (s.mono (up g R 0 5)) ha).mono (mulEqDiagonal 5))).imp fun P p =>
      ⟨subringInProof_5.mono ((Function.iterate_add_apply F 16 6 R).ge.trans (h.valuationBound_10 R _)) p.1, p.2⟩

end PureShimuraBounds.ComplexityBounds.LtSuccIffEvalXTheory
