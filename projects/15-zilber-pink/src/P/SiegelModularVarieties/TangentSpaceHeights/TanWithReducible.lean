import P.SiegelModularVarieties.TangentSpaceHeights.ArtinLSeries
import P.MixedShimuraVarieties.MixedSiegelBounds.OfAssociativeAlgebraOfAssociativeRing
import P.MumfordTateHeights.EffectiveLieBounds.ConstLeAddRight
import P.MixedShimuraVarieties.MixedSiegelBounds.CoeffWeightedHomogeneousComponentOfModuleFinite
import P.SiegelModularVarieties.TangentSpaceHeights.TanFlow

set_option autoImplicit false
noncomputable section
namespace MixedSiegelBounds.ThetaHeightBounds
open Matrix Complex SiegelModularVarieties OptimalSubvarieties Filter Topology
open MvPolynomial (aeval rename)
open SiegelOptimalBounds (ContainsSpecialLinearImpl E iteratedTower Le polynomialIdentity_2 integralBoundEqMin rBound up addIdentity_3)
open OptimalSubvarieties.ThetaGaloisOrbits (snocLast ht logDiscr_2 submoduleInProof_3 PrimrecConstCondition tendstoGtAtTop_2 derivLogDeriv hasDerivAtGtEval rtImpl DimFinrankCondition submoduleField)
open OptimalSubvarieties.ThetaGaloisOrbits.AffineHeightSubfieldCondition
open MixedSiegelBounds.H (MatrixPosDefCondition_4 comapIdentity ContainsSpecialLinearAevalIdentity_2 ContainsSpecialLinearSpanBound ContainsSpecialLinearAbsoluteValue SubContainsSpecialLinearCondition SubContainsSpecialLinearCondition_2 SubringNumberFieldCondition_6 IdealValuationSubringCondition)
variable {g r M : ℕ}

theorem sumGt_79 {𝔲 : OptimalSubvarieties.Sub r} {ι : Type} (s : Finset ι) {χ : Ox r → ℤ} {e : ι → Ox r → ℤ} (n : ℤ) (a : ι → ℤ) (h : PpImpl 𝔲 χ)
    (he : ∀ i, PpImpl 𝔲 (e i)) : PpImpl 𝔲 fun o => n * χ o - ∑ i ∈ s, a i * e i o := by
  refine ⟨?_, fun S hS => ?_⟩
  · rw [Finset.sum_sub_distrib, Finset.sum_comm]
    simp only [← Finset.mul_sum, h.1, (he _).1, mul_zero, Finset.sum_const_zero, sub_zero]
  · push_cast
    simp only [sub_mul, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_sub_distrib, Finset.sum_comm]
    simp only [← Finset.mul_sum, h.2 S hS, (he _).2 S hS, mul_zero, Finset.sum_const_zero, sub_zero]
theorem aevalIff_52 {σ : Type} {N : ℕ} {f : MvPolynomial σ ℚ} {P : MvPolynomial σ ℤ}
    (h : MvPolynomial.map (Int.castRingHom ℚ) P = 2 ^ N * f) (z : σ → ℂ) : aeval z P = 0 ↔ aeval z f = 0 := by
  rw [← MvPolynomial.aeval_map_algebraMap ℚ, algebraMap_int_eq, h, map_mul, map_pow, map_ofNat]
  exact mul_eq_zero_iff_left (pow_ne_zero _ two_ne_zero)
theorem cardBound_90 {R μ n : ℕ} (hAckBound : ContainsSpecialLinearImpl R) (hg : g ≤ R) (hr : r ≤ R) (hM : M ≤ R) (hμ : μ ≤ R) (hn : n ≤ R) (T : Pt (g + r)) :
    2 * Fintype.card (expSym M T × (elimAddCases g r M ⊕ PrimrecConstCondition r ⊕ Fin n)) + Fintype.card (Fin μ ⊕ CanonicalHeightsSubMembership g r M (PrimrecConstCondition r ⊕ Fin n)) ≤ E 11 R ∧
    iteratedTower 5 R ≤ E 11 R ∧ 2 * iteratedTower 2 R ≤ E 11 R ∧ E 10 R ≤ E 11 R ∧ Fintype.card (elimAddCases g r M × elimAddCases g r M) * (4 * (E 3 (E 11 R) *
      (Fintype.card (Option (Fin 4 × toLexInProof g M)) * E 20 R + 1))) ≤ E 30 R := by
  classical
  have a : Le 5 R (iteratedTower 5 R) := fun _ => le_rfl
  have b : Le 2 R (iteratedTower 2 R) := fun _ => le_rfl
  have c : E 3 (E 11 R) ≤ E 20 R := by rw [addIdentity_3]; exact up le_rfl
  have d := le_refl (E 20 R)
  generalize E 3 (E 11 R) = x at c
  refine ⟨polynomialIdentity_2 (k := 10) hAckBound ?_, up (integralBoundEqMin hAckBound a.mono), up (integralBoundEqMin hAckBound (Le.mul Le.ackBound b).mono), up le_rfl,
    up (polynomialIdentity_2 (k := 20) hAckBound ?_)⟩ <;>
  repeat' first | (apply Le.succPos; with_reducible assumption) | (apply Le.subInProof_2; with_reducible assumption) | (apply Le.mvPolynomialOfNat; decide) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.cardInProof_13 | apply Le.cardInProof_14 | apply Le.cardInProof_16 | apply Le.cardInProof_17 | apply Le.cardInProof_15 | apply Le.cardInProof_12)

attribute [local irreducible] SiegelOptimalBounds.E SiegelOptimalBounds.iteratedTower in
theorem top (h0 : submoduleField) (submoduleInProof_8 : MBImpl) (go : InfinitePlaceValuationCondition 7) (subalgebraInProof_78 : ContainsSpecialLinearAevalIdentity_2) (supportMemIdeal : ContainsSpecialLinearSpanBound) (expEqSum : ContainsSpecialLinearAbsoluteValue) (aevalIdentity_3 : SubContainsSpecialLinearCondition) (par : SubContainsSpecialLinearCondition_2) (polySubmoduleCompletion : SubringNumberFieldCondition_6)
    (inv : IdealValuationSubringCondition) (tan : SubringNumberFieldCondition_7) : HImageDisjointAckConditionCondition := by
  classical
  rintro core g M lv r 𝔲 D R finiteTypeEqSpec μ hμ 𝒢 pr k k₁ _ _ a T IsCMConditionUniformBoundsCondition y t aevalIdentity_14 rk pts ⟨s, c, b1Impl, b2Impl, b3Impl⟩ sumLeMul wt
  have hT : T ∈ detEqUniv g r := pts.1
  have CoreConditionGeneralPosition : M ≤ R := (rBound 95 M).trans finiteTypeEqSpec.1.1
  have hAckBound : ContainsSpecialLinearImpl R := lv.arithmeticAllDegreesForm_3.mono CoreConditionGeneralPosition
  have matrixGeneralLinearGroup_2 : g ≤ R := (Nat.le_add_right g r).trans finiteTypeEqSpec.1.2
  have rR : r ≤ R := (Nat.le_add_left r g).trans finiteTypeEqSpec.1.2
  have h4 : 4 ∣ M := lv.aDvdM (by norm_num) (le_trans (by norm_num) ((subringInProof.factorialBound g).E 7))
  obtain ⟨c₀, nm⟩ : ∃ c₀ : expSym M T, ∀ m ∈ s, OptimalSubvarieties.co M T (some m, c₀.1 (some m)) = OptimalSubvarieties.co M T (none, c₀.1 none) := by
    obtain ⟨_, 𝒯, hg⟩ := go g M lv
    choose c' hc' using ((submoduleInProof_8 g r M _ 𝒯 hg).off T hT).2
    refine ⟨⟨fun o => if OptimalSubvarieties.co M T (o, c o) = 0 then c' o else c o, fun o => ?_⟩, fun m hm => ?_⟩
    · dsimp only
      split_ifs with h
      exacts [hc' o, h]
    · dsimp only
      rw [if_neg b2Impl, if_neg ((b3Impl m hm).trans_ne b2Impl), b3Impl m hm]
  obtain ⟨f1, f2, f3Impl, f4, f5⟩ := cardBound_90 hAckBound matrixGeneralLinearGroup_2 rR CoreConditionGeneralPosition hμ finiteTypeEqSpec.2.1 T
  obtain ⟨n, e₁, n0, nb, he₁, submoduleEqM⟩ := aevalIdentity_3 r R 𝔲 s hAckBound rR finiteTypeEqSpec.2.2.2 b1Impl
  obtain ⟨e₂, he₂, par⟩ := par g r M 𝔲 D R hAckBound finiteTypeEqSpec μ 𝒢 c₀.1 pr
  have pp : ∀ χ, PpImpl 𝔲 (Sum.elim e₁ e₂ χ) := Sum.forall.2 ⟨fun m => (he₁ m).1, fun i => (he₂ i).1⟩
  have ikImpl := fun c => genIdentityMemK (fun e => inv g M lv r 𝔲 D R finiteTypeEqSpec T hT k e aevalIdentity_14 rk) c pp
  have cn := spanBoundIdentity (M := M) hT.1
  obtain ⟨x, hx⟩ : ∃ x : expSym M T × (elimAddCases g r M ⊕ PrimrecConstCondition r ⊕ Fin D.n) → k, ∀ c j, (x (c, j) : ℂ) = genIdentity c.1 (Sum.elim e₁ e₂) T j :=
    ⟨fun j => ⟨_, ikImpl j.1.1 j.2⟩, fun _ _ => rfl⟩
  have elimMvPolynomial : ∀ b, (x (c₀, .inl (none, b)) : ℂ) = matrixIdentity_3 M (c₀.1 none) (rankLeMinpoly T) b := fun b => by
    rw [hx, genIdentity, Sum.elim_inl, cn, cn, matrixIdentity_3]
  have gt : ∀ (c : expSym M T) o b, (x (c, .inl (o, b)) : ℂ) = tendstoGtAtTop_2 M (rankLeMinpoly T) b (valueNonpos T o) / tendstoGtAtTop_2 M (rankLeMinpoly T) (c.1 o) (valueNonpos T o) :=
    fun c o b => (hx c _).trans (show OptimalSubvarieties.co M T (o, b) / OptimalSubvarieties.co M T (o, c.1 o) = _ by
      rw [addIdentity_11 hT.1 o b, addIdentity_11 hT.1 o (c.1 o), mul_div_mul_right _ _ (ThetaGaloisAction.valueNeZero _)])
  have om : ∀ (v : AbsoluteValue k ℝ) E' (c : expSym M T) o, submoduleInProof_103 v E' → v 2⁻¹ ≤ E' →
      (∀ b, v (x (c₀, .inl (none, b))) ≤ E' ∧ v (x (c₀, .inl (none, b)))⁻¹ ≤ E') → (∀ p, v (x (c, .inl p)) ≤ 1) →
      ∃ A : toLexInProof g M → toLexInProof g M → k, (∀ a b, v (A a b) ≤ E' ^ E 11 R) ∧
        ∀ w b, derivLogDeriv M (rankLeMinpoly T) (c₀.1 none) 0 w b = ∑ a, A b a * derivLogDeriv M (rankLeMinpoly T) (c.1 o) (valueNonpos T o) w a :=
    fun v E' c o a1 a2 a3 a4Impl => (expEqSum g M R h4 lv.1 hAckBound matrixGeneralLinearGroup_2 CoreConditionGeneralPosition _ hT.2 k (c₀.1 none) (c.1 o) (valueNonpos T o)
      (fun b => x (c₀, .inl (none, b))) (fun b => x (c, .inl (o, b))) v E' aevalIdentity_14 (cn _ ▸ c₀.2 none)
      (left_ne_zero_of_mul (addIdentity_11 (M := M) hT.1 o _ ▸ c.2 o)) a1 a2 fun b => ⟨elimMvPolynomial b, gt c o b, a4Impl _, a3 b⟩).imp
      fun A h => ⟨fun a b => (h.1 a b).trans (pow_le_pow_right₀ a1.1 f2), h.2⟩
  obtain ⟨v, v1, v2⟩ := triv k
  choose A _ hA using fun o => om v 1 c₀ o ⟨le_rfl, Real.exp_zero ▸ v2⟩ (v1 _) (fun _ => ⟨v1 _, v1 _⟩) fun _ => v1 _
  obtain ⟨𝒟, W, sq, jt⟩ := supportMemIdeal g M R h4 lv.1 hAckBound matrixGeneralLinearGroup_2 CoreConditionGeneralPosition {c | spanBound M (rankLeMinpoly T) c = 0} (c₀.1 none)
  have ok : EncArrTopEncData.SubringLamCondition ⟨T, c₀, Sum.elim e₁ e₂, 𝒟, W, a, ⟨_, aevalIdentity_14⟩, fun b => x (c₀, .inl (none, b)), x, A, DimFinrankCondition M 𝔲 T⟩ (E 11 R) := by
    refine ⟨hAckBound.E 11, f1, hT, rfl, elimMvPolynomial, hx, jt _ hT.2 rfl fun h => c₀.2 none ((cn _).trans h),
      fun c => ⟨(subalgebraInProof_78 _ _ _ _ 0).1 (sq c).1 f2, fun a b => (subalgebraInProof_78 _ _ _ _ 0).1 ((sq c).2 a b) f2⟩,
      fun χ => ⟨(pp χ).1, fun o => ?_⟩, ⟨n, sᶜ, .inl, n0, nb.trans f2, fun χ o => sub_eq_zero.1 (congrFun (submoduleEqM _
        (sumGt_79 sᶜ n (fun m => Sum.elim e₁ e₂ χ (some m)) (pp χ) fun m => (he₁ m).1) fun m hm => ?_) o)⟩, hA,
      fun w ⟨z, z1Impl, z2Impl, powMemAddSubmonoid, finCasesExacts⟩ => tan g M lv r R finiteTypeEqSpec.1 T hT c₀.1 c₀.2 w ⟨z, z1Impl, z2Impl, powMemAddSubmonoid, fun f h => finCasesExacts f (h.mono f4)⟩, om,
      fun v c χ O hb hV h => isUnitIdentity v O hV (by_contra fun hn => h ⟨fun m => Sum.elim e₁ e₂ χ (some m), c.1, fun Z hZImpl => ?_,
        fun o c' => ?_, ?_⟩), fun Δ S a1 a2 a3 a4Impl => par _ T IsCMConditionUniformBoundsCondition c₀.2 Δ S a1 a2 a3 sumLeMul ?_ _ _ pp⟩
    · rcases χ with m | i
      exacts [((he₁ m).2.1 o).trans f2, ((he₂ i).2 o).trans (rBound 11 R)]
    · simp only [(he₁ _).2.2 m hm, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_compl, hm, not_false_eq_true, if_true]
      ring
    · have := (pp χ).2 Z hZImpl
      rwa [Fintype.sum_option, Option.elim_none, mul_zero, zero_add] at this
    · have := (O.valuation_le_one_iff _).2 ((hV _).2 (hb (o, c')))
      rwa [hx, genIdentity, Sum.elim_inl, map_div₀, div_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 (c.2 o)))] at this
    · have e := prodIdentity_36 (fun o => OptimalSubvarieties.co M T (o, c.1 o)) _ (pp χ).1 (c.2 none)
      rw [Fintype.prod_option, div_self (c.2 none), _root_.one_zpow, one_mul] at e
      rw [e]
      exact fun z => hn ((congrArg _ (hx c (.inr χ))).trans z)
    · rintro f ⟨⟨P, p1, p2⟩, p3Impl⟩
      have e : ∀ T' : Pt (g + r), aeval (Sum.elim (comapIdentity a) (genIdentity c₀.1 (Sum.elim e₁ e₂) T')) (rename (Sum.map id (Sum.map id .inr)) P) = 0 ↔
          aeval (Sum.elim (fun i => (a i : ℂ)) (genIdentity c₀.1 e₂ T')) f = 0 := fun T' => by
        rw [MvPolynomial.aeval_rename, ← aevalIff_52 p1]
        exact iff_of_eq (congrArg (aeval · P = 0) (funext (by rintro (_ | _ | _) <;> rfl)))
      exact (a4Impl _ ((submoduleRename p2 _).mono (by omega) (by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]; exact pow_le_pow_right₀ one_le_two f3Impl)) ((e T).2 p3Impl)).mono
        fun s h => (e _).1 h
  have e1 : ht x ≤ _ := core g r M k _ _ _ _ _ _ ok subset_rfl t wt
  obtain ⟨p1, p2, p3Impl⟩ := logDiscrNonneg k wt
  have e2 := (decreasingByLeNatAbs (c₀ := c₀.1) h0 pts.2.2 c₀.2 (fun χ => (pp χ).1) (fun j => x (c₀, j)) (hx c₀)).2 (by
    rintro (_ | m)
    · exact .inl rfl
    by_cases hm : m ∈ s
    · exact .inl (nm m hm)
    refine .inr ⟨.inl m, (((he₁ m).2.2 m hm).trans (if_pos rfl)).trans_ne n0, ?_⟩
    rintro (_ | m') h
    · exact .inr rfl
    by_cases hm' : m' ∈ s
    · exact .inr (nm m' hm')
    · exact .inl (((he₁ m).2.2 m' hm').trans (if_neg fun e => h (congrArg some e))))
  have e3Impl : ht (fun j => x (c₀, j)) ≤ ht x := by
    rw [logIdentity_2 x, Fintype.sum_prod_type, logIdentity_2]
    exact Finset.single_le_sum (f := fun c => ∑ j, decreasingByInProof (x (c, j))) (fun _ _ => Finset.sum_nonneg fun _ _ => decreasingByNonneg _)
      (Finset.mem_univ c₀)
  have injectiveIdentity : ∀ b, decreasingByInProof (x (c₀, .inl (none, b))) ≤ E 20 R * (logDiscr_2 k + Module.finrank ℚ k) := fun b => by
    obtain ⟨u, hu⟩ : ∃ u : toLexInProof g M × toLexInProof g M → k, ∀ c, (u c : ℂ) = rtImpl (spanBound M (rankLeMinpoly T)) c :=
      ⟨fun c => ⟨_, by
        have := ikImpl (fun _ => c.2) (.inl (none, c.1))
        rwa [genIdentity, Sum.elim_inl, cn, cn] at this⟩, fun _ => rfl⟩
    rw [show x (c₀, .inl (none, b)) = u (b, c₀.1 none) from Subtype.ext ((elimMvPolynomial b).trans (hu (b, c₀.1 none)).symm)]
    exact (decreasingByBound u _).trans (polySubmoduleCompletion g M lv R ⟨finiteTypeEqSpec.1.1, matrixGeneralLinearGroup_2⟩ _ hT.2 k u aevalIdentity_14 hu)
  have s0 := (decreasingByNonneg _).trans (injectiveIdentity (c₀.1 none))
  have z0 : decreasingByInProof (0 : k) = 0 := by rw [decreasingByInProof, Height.logHeight₁_zero, zero_div]
  have z1Impl : decreasingByInProof (⟨_, aevalIdentity_14⟩ : k) = 0 := by
    have := (MixedSiegelBounds.P.pNeNatDegree h0 (n := 8 * M ^ 2) (by have := lv.1; positivity)).2
    push_cast at this
    exact (MixedSiegelBounds.P.subgroupEquivIdentity_2 h0 k ⟨_, aevalIdentity_14⟩).symm.trans this
  have e4 := Finset.sum_le_card_nsmul Finset.univ _ _ fun i _ => finCasesExacts_2 (ζ := (⟨_, aevalIdentity_14⟩ : k)) (p := 0) (q := 0)
    (fun w => decreasingByInProof w ≤ E 20 R * (logDiscr_2 k + Module.finrank ℚ k)) (z1Impl.trans_le s0)
    (fun b => ⟨injectiveIdentity b, by rw [decreasingByInProof, Height.logHeight₁_inv]; exact injectiveIdentity b⟩) (fun _ => z0.trans_le s0) (fun _ => z0.trans_le s0) i
  rw [logIdentity_2 (EncArrTopEncData.AlgebraicClosureMvPolynomialCarrier _), Fintype.sum_sum_type] at e1
  replace e1 := e1.trans (mul_le_mul_of_nonneg_left (add_le_add (add_le_add (logIdentity_2 a).ge e4) le_rfl) (Nat.cast_nonneg _))
  have a0 : 0 ≤ ht a := (Finset.sum_nonneg fun i _ => decreasingByNonneg (a i)).trans (logIdentity_2 a).ge
  refine e2.trans (le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.2 f5) (by positivity)))
  rw [nsmul_eq_mul, Finset.card_univ] at e1
  push_cast
  rw [mul_assoc, mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (e3Impl.trans (e1.trans
    (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)))) (by norm_num)) (Nat.cast_nonneg _)
  nlinarith [mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card (Option (Fin 4 × toLexInProof g M))))
    (Nat.cast_nonneg (E 20 R))) (add_nonneg p2 a0)]
end MixedSiegelBounds.ThetaHeightBounds
