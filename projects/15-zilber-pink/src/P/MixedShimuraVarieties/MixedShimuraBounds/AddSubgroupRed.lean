import P.MixedShimuraVarieties.MixedShimuraBounds.LamCondition
import P.MixedShimuraVarieties.MixedShimuraBounds.TransitionMap
import P.SiegelModularVarieties.AnalyticZeroLoci.ConePropext
import P.SiegelModularVarieties.AnalyticZeroLoci.AlgebraicIndependentIffInjectiveInt
import P.PureShimuraBounds.PolydiscPointCounting.AckAckThree
import P.PureShimuraBounds.ZariskiClosureBounds.AckAckMonoRight

set_option autoImplicit false
noncomputable section
namespace MixedShimura.NumberFieldFinrankCondition_4
open MvPolynomial Height PureShimura PureShimura.Z.subringInProof PureShimura.Z.TotalDegreeCondition IntermediateField
open SiegelModularVarieties.F (totalDegreeEqAeval)
open OptimalSubvarieties.ThetaGaloisOrbits (snocLast rtImpl ht NotInPrimeSubalgebraCondition submoduleField valueNonneg_2)
open OptimalSubvarieties.ThetaGaloisOrbits.AffineHeightSubfieldCondition (decreasingByInProof decreasingByNonneg decreasingByIdentity decreasingByBound)
open PureShimuraBounds (A IsAlgebraicSubringCondition matrixInProof_9 SubmoduleMatrixCondition LstSubgroupCondition ContainsSpecialLinearImpl submoduleCompletion casesZero mvPowerSeries_3 subringInProof)
open PureShimuraBounds.ValInvImpTheory (powIdentity_2 coeffEqSupport ad evalGtIdentity finrankEqSubmodule)
section
variable {k : snocLast} [NumberField k] {ι : Type} {s : Finset ι} {H : ℝ} {b : ℕ} {x : k}
theorem decreasingByLeCard {f : ι → k} (h : ∀ i ∈ s, decreasingByInProof (f i) ≤ H) : decreasingByInProof (∑ i ∈ s, f i) ≤ s.card * (1 + H) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [decreasingByInProof]
  | insert a s n ih =>
    rw [Finset.sum_insert n, Finset.card_insert_of_notMem n, Nat.cast_succ]
    linarith [decreasingByLeLog (f a) (∑ i ∈ s, f i), h a (Finset.mem_insert_self _ _), ih fun i m => h i (Finset.mem_insert_of_mem m),
      Real.log_two_lt_d9]
theorem decreasingByLeSum {w : ι → k} (e : ι → ℕ) (h : ∀ i, decreasingByInProof (w i) ≤ H) : decreasingByInProof (∏ i ∈ s, w i ^ e i) ≤ (∑ i ∈ s, e i : ℕ) * H := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [decreasingByInProof]
  | insert a s n ih =>
    rw [Finset.prod_insert n, Finset.sum_insert n, Nat.cast_add, add_mul]
    refine (mulLeftMulAssoc _ _).trans (add_le_add ?_ ih)
    rw [decreasingByInProof, logHeight₁_pow, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (h a) (Nat.cast_nonneg _)
theorem normLeRange_5 {f : Polynomial k} (pairIdentity : f ≠ 0) (e : f.eval x = 0) (d : f.natDegree ≤ b) (h : ∀ i, decreasingByInProof (f.coeff i) ≤ H) :
    decreasingByInProof x ≤ b * (1 + 2 * H) := by
  have H0 := (decreasingByNonneg _).trans (h 0)
  have a : f.coeff f.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.2 pairIdentity
  rw [Polynomial.eval_eq_sum_range] at e
  generalize f.natDegree = n at a e d
  cases n with
  | zero => exact (a (by simpa using e)).elim
  | succ n =>
    have := div_le_div_of_nonneg_right (OptimalSubvarieties.ThetaGaloisOrbits.K.logHeightLeLog_2 (x := x) (n := n) (c := fun i => f.coeff i / f.coeff (n + 1)) (by
      rw [Finset.sum_range_succ] at e
      simp only [div_mul_eq_mul_div, ← Finset.sum_div]
      rw [eq_neg_of_add_eq_zero_left e, neg_div, mul_div_cancel_left₀ _ a, neg_add_cancel])) (finrankStrictBound (k := k)).le
    rw [add_div, mul_div_cancel_right₀ _ finrankStrictBound.ne', Finset.sum_div] at this
    refine (this.trans (add_le_add (mul_le_of_le_one_right n.cast_nonneg (by linarith [Real.log_two_lt_d9]))
      (Finset.sum_le_card_nsmul _ _ (H + H) fun i _ => (decreasingByBound_2 _ _).trans (add_le_add (h _) (h _))))).trans
        (le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.2 d) (by linarith)))
    rw [Finset.card_range, nsmul_eq_mul, Nat.cast_succ]
    linarith
theorem decreasingByLeB {n : ℤ} (h : |n| ≤ b) : decreasingByInProof (n : k) ≤ b := by
  have a : ∀ m : ℕ, decreasingByInProof (m : k) ≤ m := fun m => by
    simpa using decreasingByLeCard (k := k) (s := Finset.range m) (f := fun _ => 1) (H := 0) fun _ _ => by simp [decreasingByInProof]
  refine le_trans ?_ ((a n.natAbs).trans (Nat.cast_le.2 (Nat.cast_le.1 ((Int.natCast_natAbs n).trans_le h))))
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg <;> simp [decreasingByInProof, logHeight₁_neg]
theorem decreasingByLeAdd (h : IsAlgebraicSubringCondition b (x : ℂ)) : decreasingByInProof x ≤ b * (1 + 2 * b) := by
  obtain ⟨P, p, d, c, e⟩ := h
  exact normLeRange_5 ((Polynomial.map_ne_zero_iff (f := algebraMap ℤ k) Int.cast_injective).2 p) ((Polynomial.eval_map_algebraMap _ _).trans
    ((map_eq_zero (algebraMap k ℂ)).1 ((Polynomial.aeval_algebraMap_apply ℂ x P).symm.trans e))) (Polynomial.natDegree_map_le.trans d)
    fun i => by rw [Polynomial.coeff_map]; exact decreasingByLeB (c i)
theorem decreasingByLePow [Fintype ι] (smImpl : ∀ z : ℂ, IsAlgebraicSubringCondition b z → z ∈ k) {w : ι → k} (c : Fintype.card ι ≤ b) (H0 : 0 ≤ H) (hw : ∀ i, decreasingByInProof (w i) ≤ H)
    (h : SubmoduleMatrixCondition ℂ b (fun i => (w i : ℂ)) (x : ℂ)) : decreasingByInProof x ≤ (b * (1 + 2 * ((b + 1) ^ (b + 1) * (1 + (b * (1 + 2 * b) + b)))) : ℕ) * (H + 1) := by
  classical
  have q : ∀ t : ℂ, LstSubgroupCondition.e (K := ℂ) ((fun i => (w i : ℂ)), t) = Sum.elim (fun i : ι × Unit => (w i.1 : ℂ)) fun _ : Unit => t := fun t =>
    funext (by rintro (i | ⟨⟩) <;> rfl)
  obtain ⟨P, ⟨d, p⟩, e, t, n⟩ : ∃ P : MvPolynomial (ι × Unit ⊕ Unit) ℂ, matrixInProof_9 b P ∧ eval (Sum.elim (fun i => (w i.1 : ℂ)) fun _ => x) P = 0 ∧
      ∃ t, eval (Sum.elim (fun i => (w i.1 : ℂ)) fun _ => t) P ≠ 0 := (h ()).imp fun P u =>
    ⟨u.1, (congrArg (eval · P) (q x)).symm.trans u.2.1, u.2.2.imp fun t v => (congrArg (eval · P) (q t)).symm.trans_ne v⟩
  have dg : ∀ m ∈ P.support, ∑ i, m (.inl i) + m (.inr ()) ≤ b := fun m u => by
    have := (le_totalDegree u).trans d
    rwa [Finsupp.sum_fintype _ _ fun _ => rfl, Fintype.sum_sum_type, Fintype.sum_unique fun a : Unit => m (.inr a)] at this
  obtain ⟨f, hf⟩ : ∃ f : Polynomial k, f = ∑ m ∈ P.support,
    Polynomial.monomial (m (.inr ())) (⟨P.coeff m, smImpl _ (p m)⟩ * ∏ i, w i.1 ^ m (.inl i)) := ⟨_, rfl⟩
  have ev : ∀ t : ℂ, Polynomial.aeval t f = eval (Sum.elim (fun i => (w i.1 : ℂ)) fun _ => t) P := fun t => by
    rw [hf, map_sum, eval_eq']
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [Polynomial.aeval_monomial, Fintype.prod_sum_type, Fintype.prod_unique, map_mul, map_prod, map_pow, mul_assoc]
    rfl
  have N : (P.support.card : ℝ) ≤ (b + 1) ^ (b + 1) := by
    exact_mod_cast (PureShimuraBounds.primePadicAlgCl_2.supportLeCard_3 d).trans (Nat.pow_le_pow_right b.succ_pos (by simpa using c))
  refine (normLeRange_5 (f := f) (b := b) (H := (b + 1) ^ (b + 1) * (1 + (b * (1 + 2 * b) + b * H))) (fun z => n (by rw [← ev, z, map_zero]))
    ((map_eq_zero (algebraMap k ℂ)).1 ((Polynomial.aeval_algebraMap_apply ℂ x f).symm.trans ((ev x).trans e)))
    (hf ▸ Polynomial.natDegree_sum_le_of_forall_le _ _ fun m u => (Polynomial.natDegree_monomial_le _).trans (le_add_self.trans (dg m u)))
    fun i => ?_).trans ?_
  · rw [hf, Polynomial.finset_sum_coeff]
    refine (decreasingByLeCard fun m u => ?_).trans (mul_le_mul_of_nonneg_right N (by positivity))
    rw [Polynomial.coeff_monomial]
    split_ifs
    · exact (mulLeftMulAssoc _ _).trans (add_le_add (decreasingByLeAdd (p m)) ((decreasingByLeSum _ fun i => hw _).trans
        (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (le_self_add.trans (dg m u))) H0)))
    · exact le_of_eq_of_le (by simp [decreasingByInProof]) (by positivity : (0 : ℝ) ≤ _)
  push_cast
  have : (0 : ℝ) ≤ b * (H + 2 * ((b + 1) ^ (b + 1) * ((1 + b * (1 + 2 * b)) * H + b))) := by positivity
  generalize ((b : ℝ) + 1) ^ (b + 1) = N at this ⊢
  linarith
end
theorem valuationEqOne {O : ValuationSubring ℂ} (h : ¬ ∃ p : ℕ, p.Prime ∧ O.valuation (p : ℂ) < 1) {N : ℕ} (n : 0 < N) : O.valuation (N : ℂ) = 1 := by
  induction N using induction_on_primes with
  | zero => exact n.false.elim
  | one => rw [Nat.cast_one, map_one]
  | prime_mul p a q ih => rw [Nat.cast_mul, map_mul, ih (Nat.pos_of_mul_pos_left n), mul_one,
      ((O.valuation_le_one_iff _).2 (natCast_mem O p)).eq_of_not_lt fun u => h ⟨p, q, u⟩]
attribute [local irreducible] A
open PureShimuraBounds.Z PureShimuraBounds.Z.TendstoPureDiagonalApplyNeTheory in
theorem addGtOne {F : ℕ → ℕ} {S : EvenAevalIdentityValuationData} (g : submoduleCompletion F) (nm : PureShimuraBounds.ExplicitInequalitiesImpl F S) (red : PureShimuraBounds.SubmoduleIsHomogeneousCondition F) {D : Dt} {M R : ℕ} (sd : mvPowerSeries_3 D R) (l : subringInProof M R) :
    ZMembershipSubMembershipAnalyticAt (S.C D) (F (F R)) M fun _ : Fin (0 + 1) => 1 := by
  have le : ∀ R, R ≤ F R := fun R => (powIdentity_2 le_rfl).trans (g.le R)
  have s2 := ofNatLeSubsemiringDep sd (le R)
  have l' : subringInProof M (F R) := ⟨l.1, l.2.1, l.2.2.trans (le _)⟩
  have expLeNorm : subringInProof 3 R := ⟨three_pos, dvd_rfl, PureShimuraBounds.K.P.starIdentity sd.1⟩
  have z0 : ∀ {R}, mvPowerSeries_3 D R → PureShimuraBounds.MvPolynomialMatrixCondition ℝ R (0 : MatrixMvPolynomialCondition D.n ℝ) := fun s _ => PureShimuraBounds.AckLeAckLtAckRightTheory.subringCard (PureShimuraBounds.K.P.starIdentity s.1)
  have powBoundInProof_57 := nm.nm D M _ sd l
  have toNNRealSubmodule := nm.nm D 3 _ sd expLeNorm
  obtain ⟨k', -, -, -, hUniformBoundsEqBy, -⟩ := powBoundInProof_57.bs
  have dq : H.SubalgebraEndFilterRelData D 1 1 := ⟨subsemiringDep_6, fun i j => by rw [Matrix.one_apply]; split_ifs <;> rfl⟩
  refine ⟨⟨⟨l.1, ⟨1, l.2.1, fun _ => ⟨dq, by rwa [inv_one]⟩⟩, fun _ γ u => ⟨γ, subMembershipLePow l.2.1 u, by rw [one_mul, mul_one]⟩⟩, rfl⟩,
    ⟨(PureShimuraBounds.ValInvImpTheory.up (ad (j := 2) s2.1 (ad (j := 1) s2.1 (ad (j := 0) s2.1 (powIdentity_2 l'.2.2) (powIdentity_2 powBoundInProof_57.r)) (powIdentity_2 toNNRealSubmodule.r)) (powIdentity_2 s2.2.1.1))).trans (g.le _),
      impOfNatLe powBoundInProof_57.ζ (le _), impOfNatLe toNNRealSubmodule.ζ (le _)⟩, fun i => ?_, fun γ hγ => ?_⟩
  · rw [zMembershipEqMatrix]
    exact wittVectorAddSubmonoid (nm.grImpl D D _ 0 M 3 _ sd sd l expLeNorm (fun i j => by
      rw [Matrix.one_apply]
      split_ifs
      exacts [PureShimuraBounds.AckLeAckLtAckRightTheory.subringInProof_14 (c := 1) (by exact_mod_cast l.1.trans_le l.2.2) (l.1.trans_le l.2.2), PureShimuraBounds.AckLeAckLtAckRightTheory.subringCard (l.1.trans_le l.2.2)])
      (z0 sd) (aevalEquivEqMinpoly subsemiringDep_6)) (le _)
  · obtain ⟨t, st, t1, hδ⟩ := ((red D _ sd).2.2 M l.1 l.2.2).2 γ (subMembershipMembership_2 hγ fun _ _ => one_dvd _)
    have e : zMembership_4 (S.C D) M M (algebraMapIffMul γ) = zMembership_4 (S.C D) M M (algebraMapIffMul t) := funext fun u => propext
      ⟨fun p => by simpa using mvPolynomialPolynomial_2 hUniformBoundsEqBy (inv_mem hδ) p, fun p => by simpa using mvPolynomialPolynomial_2 hUniformBoundsEqBy hδ p⟩
    rw [e, zMembershipEqMatrix]
    exact nm.grImpl D D _ 0 M M _ s2 s2 l' l' (fun i j => PureShimuraBounds.AckLeAckLtAckRightTheory.subringInProof_14 (st i j).1 (PureShimuraBounds.K.P.starIdentity s2.1)) (z0 s2) (aevalEquivEqMinpoly (subsemiringDep_4 t1))
theorem addSubgroupRed (a : SubmoduleFrameSubalgebraEmbGraphData) (adjoinIffSubmodule : Z.PrimeOddCondition) (r2 : Z.NumberFieldValuationSubringCondition_3) (fl : PureShimuraBounds.K.ContainsSpecialLinearNcardCondition) (colOfRealNeZero : PureShimuraBounds.Z.SubringContainsSpecialLinear_5) (etaleEqPow : PureShimuraBounds.Z.SubMembershipNotInPrimeCondition) {F : ℕ → ℕ} {S : EvenAevalIdentityValuationData} (g : submoduleCompletion F)
    (nm : PureShimuraBounds.ExplicitInequalitiesImpl F S) (red : PureShimuraBounds.SubmoduleIsHomogeneousCondition F) : MixedShimuraBounds.SubringNumberFieldCondition_5 (casesZero F) S := fun D M R sd l y m k _ η powMemAddSubmonoid wittVectorLow hη => by
  have addSubgroupInProof := addGtOne g nm red sd l
  obtain ⟨M0, M3Impl, -⟩ := l
  have B : ContainsSpecialLinearImpl (F (F R)) := le_trans sd.1 (PureShimuraBounds.Z.matrixEqTrace g (j := 0) (k := 2) (by omega) R)
  have N : A 30 (F (F R)) ≤ casesZero F R := (PureShimuraBounds.Z.monotoneSubmoduleCompletion g 4 2 R (by omega)).trans (PureShimuraBounds.Z.matrixEqTrace g (by omega) R)
  generalize casesZero F R = Z at N ⊢
  generalize F (F R) = b at addSubgroupInProof B N
  generalize S.C D = C at η powMemAddSubmonoid wittVectorLow hη addSubgroupInProof ⊢
  have sz := addSubgroupInProof.sz.1
  obtain ⟨-, -, ζ, -, isIntegralInProof, e, -, W⟩ := fl (A 7 b) {z | IsAlgebraicSubringCondition (A 7 b) z} (PureShimuraBounds.ValInvImpTheory.factorialBound B) fun _ => id
  rw [← e] at W
  haveI := adjoin.finiteDimensional (isIntegralInProof.tower_top (A := ℚ))
  haveI : NumberField ℚ⟮ζ⟯ := {}
  replace e : ∀ z : ℂ, IsAlgebraicSubringCondition (A 7 b) z → z ∈ ℚ⟮ζ⟯ := fun z h => e.ge (subset_adjoin _ _ h)
  refine ⟨?_, fun y' m' O v ⟨σ, s, mvPolynomialSubring⟩ => ?_⟩
  · have u : ∀ i, rtImpl (C.θ 3 y) i ∈ k := fun i => sMemIntermediateField a.G k fun σ s => (congrFun (transitionMapImpl C M0 M3Impl (s _ powMemAddSubmonoid) (s _ wittVectorLow) m m
      (funext fun j => (s _ (hη j ▸ (η j).2)).symm)) i).symm
    obtain ⟨ξ, hξ⟩ : ∃ ξ : _ → k, ∀ i, (ξ i : ℂ) = rtImpl (C.θ 3 y) i := ⟨fun i => ⟨_, u i⟩, fun _ => rfl⟩
    refine ⟨ξ, ⟨⟨m, inferInstance, powMemAddSubmonoid, fun i j => u (i, j)⟩, hξ⟩, ?_⟩
    obtain ⟨c₁, n₁⟩ := Function.ne_iff.1 ((b3Impl C).model.ne y m)
    obtain ⟨k', _, le, z⟩ : ∃ (k' : snocLast) (_ : NumberField k'), k ≤ k' ∧ ζ ∈ k' := ⟨_, OptimalSubvarieties.ThetaGaloisOrbits.numberFieldIntermediateField k (η := fun _ : Unit => ζ)
      fun _ => (isIntegralInProof.tower_top (A := ℚ)).isAlgebraic, le_sup_left, OptimalSubvarieties.ThetaGaloisOrbits.adjoinIffMvPolynomial k (fun _ : Unit => ζ) ()⟩
    have h0 := valueNonneg_2 ξ
    have MvPowerSeriesSliceCondition := PureShimuraBounds.ValInvImpTheory.factorialBound (j := 7) B
    have o : ∀ {j}, 1 ≤ A j (A 7 b) := coeffEqSupport MvPowerSeriesSliceCondition (by decide)
    have t : ∀ {j}, 2 ≤ A j (A 7 b) := coeffEqSupport MvPowerSeriesSliceCondition (by decide)
    have i : ∀ {j}, A 7 b ≤ A j (A 7 b) := powIdentity_2 le_rfl
    have r : ∀ {j}, C.r M ≤ A j (A 7 b) := powIdentity_2 (powIdentity_2 (by omega))
    have n := (evalGtIdentity (j := 9) MvPowerSeriesSliceCondition (evalGtIdentity (j := 8) MvPowerSeriesSliceCondition r r) (evalGtIdentity (j := 8) MvPowerSeriesSliceCondition i (ad (j := 7) MvPowerSeriesSliceCondition o (evalGtIdentity (j := 6) MvPowerSeriesSliceCondition t (evalGtIdentity (j := 5) MvPowerSeriesSliceCondition
      (finrankEqSubmodule (j := 4) MvPowerSeriesSliceCondition (ad (j := 3) MvPowerSeriesSliceCondition i o) (ad (j := 3) MvPowerSeriesSliceCondition i o)) (ad (j := 4) MvPowerSeriesSliceCondition o (ad (j := 3) MvPowerSeriesSliceCondition (evalGtIdentity (j := 2) MvPowerSeriesSliceCondition i (ad (j := 1) MvPowerSeriesSliceCondition o
        (evalGtIdentity (j := 0) MvPowerSeriesSliceCondition t i))) i))))))).trans (PureShimuraBounds.ValInvImpTheory.addIdentity_4.le.trans ((PureShimuraBounds.ValInvImpTheory.monotoneIterateOfIdLeLtAckRightLe (by decide)).trans N))
    have hw : ∀ i, decreasingByInProof (⟨_, le (ξ (i, c₁)).2⟩ : k') ≤ ht ξ := fun i =>
      (decreasingByIdentity a.h0 (x := (⟨_, le (ξ (i, c₁)).2⟩ : k')) (x' := ξ (i, c₁)) rfl).trans_le (decreasingByBound ξ (i, c₁))
    have rr : ∀ j, SubmoduleMatrixCondition ℂ (A 7 b) (fun i => (ξ (i, c₁) : ℂ)) (η j : ℂ) := fun j => by
      simp only [hη, hξ]
      exact (colOfRealNeZero D C b M _ _ B addSubgroupInProof c₁).2 y m n₁ j.2 (.inl j.1)
    have := fun j => (decreasingByIdentity a.h0 (x := η j) (x' := (⟨_, le (η j).2⟩ : k')) rfl).trans_le (decreasingByLePow
      (fun t h => adjoin_simple_le_iff.2 z (e t h)) ((Fintype.card_fin _).trans_le (powIdentity_2 (by omega))) h0 hw (rr j))
    refine (OptimalSubvarieties.ThetaGaloisOrbits.AffineHeightSubfieldCondition.logIdentity_2 η).trans_le ((Finset.sum_le_card_nsmul _ _ _ fun j _ => this j).trans ?_)
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, ← Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 n) (by linarith)
  have factorialBound : ∀ p : ℕ, p.Prime → O.valuation (p : ℂ) < 1 → A 30 b < p := fun p q u =>
    not_le.1 fun l => u.ne (valuationEqOne_45 O (Nat.dvd_factorial q.pos (l.trans N)) v)
  have fx : ∀ z ∈ ℚ⟮ζ⟯, σ z = z := by
    by_cases h : ∃ p : ℕ, p.Prime ∧ O.valuation (p : ℂ) < 1
    · obtain ⟨p, q, u⟩ := h
      exact fun z w => by_contra fun n => (factorialBound p q u).not_ge ((Nat.cast_le.1 ((Int.le_of_dvd (abs_pos.2 (NumberField.discr_ne_zero _))
        ((dvd_abs _ _).2 (r2 _ p O σ q u s ⟨z, w, n⟩))).trans W.2)).trans (PureShimuraBounds.ValInvImpTheory.addIdentity_4.le.trans (PureShimuraBounds.ValInvImpTheory.monotoneIterateOfIdLeLtAckRightLe (by decide))))
    · obtain ⟨N', submoduleMatrix, aIdentity_10⟩ := OptimalSubvarieties.ThetaGaloisOrbits.ValuationAlgebraMapNatTraceDualData.aIdentity_10 ℚ⟮ζ⟯
      exact aIdentity_10 O σ (valuationEqOne h submoduleMatrix) s
  refine ⟨⟨σ, s, transitionMapImpl C M0 M3Impl (fx _ (e _ (PureShimuraBounds.Z.impOfNatLe addSubgroupInProof.sz.2.2 (powIdentity_2 le_rfl)))) (fx _ (e _ (PureShimuraBounds.Z.impOfNatLe addSubgroupInProof.sz.2.1 (powIdentity_2 le_rfl)))) m m' mvPolynomialSubring⟩, ?_⟩
  rintro nb ⟨γ, hγ, x, rfl, rfl⟩
  obtain ⟨t, t1, t2⟩ := finrankIdentityBound O ((C.base M M0 M3Impl).1.model.ne x m)
  have t3Impl : C.θ M (arithmeticAction γ x) t ≠ 0 := fun u => by simpa [rtImpl, u, t1] using congrFun mvPolynomialSubring (t, t)
  have univPiFinset : ∀ i, totalDegreeEqAeval (C.θ M) t x i ∈ O ∧ O.valuation (totalDegreeEqAeval (C.θ M) t (arithmeticAction γ x) i - totalDegreeEqAeval (C.θ M) t x i) < 1 := fun i => ⟨t2 i, by
    rw [show totalDegreeEqAeval (C.θ M) t (arithmeticAction γ x) i = _ from congrFun mvPolynomialSubring (i, t)]
    exact s _ (hη (i, t) ▸ isAlgebraic_iff.1 (IsAlgebraic.of_finite ℚ (η (i, t)))) (t2 i)⟩
  refine ⟨γ, ?_, x, rfl, rfl⟩
  by_cases h : ∃ p : ℕ, p.Prime ∧ O.valuation (p : ℂ) < 1
  · obtain ⟨p, q, u⟩ := h
    exact etaleEqPow D C b M _ _ B addSubgroupInProof p q (factorialBound p q u) O u x m γ hγ t nb t1 t3Impl univPiFinset
  · obtain ⟨N', submoduleMatrix, hN⟩ := adjoinIffSubmodule D C M M0 M3Impl
    exact hN x m γ hγ O t (valuationEqOne h submoduleMatrix) nb t1 t3Impl univPiFinset
end MixedShimura.NumberFieldFinrankCondition_4
