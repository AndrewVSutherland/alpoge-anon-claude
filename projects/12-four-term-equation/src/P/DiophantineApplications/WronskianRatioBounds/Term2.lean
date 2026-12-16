import P.DiophantineApplications.WronskianRatioBounds.AlgebraMapStrictBound
import P.DiophantineApplications.WronskianRatioBounds.InjectiveGt

noncomputable section
namespace Arithmetic.FourTermFunctionFields.DropZeroLeTheory
open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs Arithmetic.LevelSeven Equiv

section
variable {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [CharZero F] [Algebra K F]
  {D : Derivation K F F} {u : Fin 4 → F} {S : DualNumberInProof 2 K F D} {L Θ : Γ} {d : S.Dir} {q : F → F} {T : Set F}
  {v : Valuation F Γ}
local notation "ι" => algebraMap K F

theorem topIdentity (hY : PrimrecSuccMaxCondition) (s : LevelSeven.SubMatrixRelEqCases D u) (hC : IsCurveFunctionField K F) (hA : PlacePrimrecSuccCondition K u fun _ e => e = 0 ∨ 7 ≤ e)
    (hn : PrimrecSuccOneCondition u S L Θ) (E : PlacePrimrecSuccCondition_2 S q T d v) (hx : univImageUniv_2 D (S.δ d) u ⊆ T) (FlipClosedCondition : ∀ i j, u i / u j ∈ T) :
    (∀ m c, (S.w d (subMemSubmodule u m 0) = S.w d (subMemSubmodule u m 1) → v ((oneMemPow D (subMemSubmodule u m) + ι c) ^ 7) ≤ 1) ∧
      (addSubgroupLam (S.w d) (subMemSubmodule u m) → v (arithmeticActionIdentity_3 D (subMemSubmodule u m) (ι c)) ≤ 1) ∧ (S.w d (subMemSubmodule u m 0) < S.w d (subMemSubmodule u m 1) →
        v (matrixInProof_9 D (subMemSubmodule u m) (ι c)) ≤ 1 ∧ (v (matrixInProof_9 D (subMemSubmodule u m) (ι c)) = 1 → ∀ i, valuationIdentity v u i = 0 ∨ valuationIdentity v u i = 8) ∧
        (primrecSucc (S.w d (subMemSubmodule u m 0 / subMemSubmodule u m 1)) = 8 → lam D (subMemSubmodule u m) ∈ T →
          v (ZcImpl D (subMemSubmodule u m) 1 - erImpl D (subMemSubmodule u m) (ι c) - xNeZeroIsHomogeneousXNotMem D (subMemSubmodule u m)) < v (xNeZeroIsHomogeneousXNotMem D (subMemSubmodule u m))))) ∧
    ((¬ ∃ m, S.w d (subMemSubmodule u m 0) < S.w d (subMemSubmodule u m 1)) → v (polynomialMvPolynomial_6 D u) ≤ 1 ∧ ∀ i, valuationIdentity v u i = 0) := by
  obtain ⟨hvImpl, ⟨t, ht⟩, h3, h4, subringEqOne⟩ := E
  have hE : ∀ g ∈ v.valuationSubring, D g ∈ v.valuationSubring := fun g hg => by simpa using valuationSubringMembership_4 hvImpl h3 1 g hg
  have eyImpl := hY K F D u s S L Θ hn hA d q ⟨v, hvImpl, ⟨t, ht⟩, h3, h4, fun g hg => subringEqOne g (hx hg)⟩
  have O := hn.2.2.2.2.2.2 d
  have z := subringEqSupport s O.2.1
  have un : ∀ i j, primrecSucc (S.w d (u i / u j)) = 0 → v (u i / u j) = 1 := fun i j h =>
    oneIdentity_34 hvImpl (div_ne_zero (s.ne i) (s.ne j)) ((subringEqOne _ (FlipClosedCondition i j)).1.symm.trans h)
  have subfieldIdentity_3 : ∀ i j, S.w d (u i) = S.w d (u j) → v (u i / u j) = 1 := fun i j h =>
    un i j (by rw [valuationEqOne_15 (s.ne j) h, normRightCongrRight])
  have pMemIdeal : ∀ p, (∀ i, v (u i / u p) ≤ 1) → ∀ i, valuationIdentity v u i = primrecSucc (v (u i / u p)) := fun p h i => by
    rw [LevelSeven.valuationIdentity, ← maxIdentity_3.2 fun j => (div_le_one₀ (zero_lt_iff.2 (v.ne_zero_iff.2 (s.ne p)))).1 (map_div₀ v _ _ ▸ h j),
      primrecSuccIdentity_5 (s.ne i) (s.ne p)]
  have equivPerm_11 : ∀ p, S.w d (u p) = maxCoordinateValuation (S.w d) u → ∀ i, valuationIdentity v u i = primrecSucc (v (u i / u p)) := fun p h =>
    pMemIdeal p fun i => (subringEqOne _ (FlipClosedCondition i p)).2 (aLeOne (h ▸ z.le i))
  refine ⟨fun m c => ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩, fun h => ?_⟩
  · exact (pow_mem (add_mem (subringIdentityMemValuationSubring hE (subfieldIdentity_3 _ _ h)) (algebraMapMemValuationSubring hvImpl c)) 7 : _ ∈ v.valuationSubring)
  · obtain ⟨-, e2, e3Impl⟩ := (z.subMemSubmodule m).small (h.1.trans_le ((z.subMemSubmodule m).le 3))
    exact oneBound_108 hvImpl ht hE (addIdentity_273 s m).1 (algebraMapMemValuationSubring hvImpl c) (subfieldIdentity_3 _ _ (e2.trans e3Impl.symm)) fun i => by
      have := hA v hvImpl ⟨t, ht⟩ (ixImpl m i)
      rwa [equivPerm_11 _ e3Impl] at this
  · obtain ⟨-, e2, e3Impl⟩ := (z.subMemSubmodule m).sumIdentity_13 h
    obtain ⟨m1, -, prodEqMul, -⟩ := lamIdentity_51 s O h
    have n := (addIdentity_273 s m).1
    have h1 : v (subMemSubmodule u m 1 / subMemSubmodule u m 3) = 1 := un _ _ (eyImpl _ m1).1
    have h2 : v (subMemSubmodule u m 2 / subMemSubmodule u m 3) = 1 := subfieldIdentity_3 _ _ (e2.trans e3Impl.symm)
    have o : ∀ j, valuationIdentity v u (ixImpl m j) = primrecSucc (v (subMemSubmodule u m j / subMemSubmodule u m 3)) := fun j => equivPerm_11 _ e3Impl _
    have starIdentitySubEqAddNeg : valuationIdentity v u (ixImpl m 0) = primrecSucc (v (subMemSubmodule u m 0 / subMemSubmodule u m 1)) := by
      rw [o, ← div_mul_div_cancel₀ (n 1), map_mul, h1, mul_one]
    obtain ⟨a1, a2, a3⟩ := algebraMapStrictBound_2 hvImpl ht hE n (algebraMapMemValuationSubring hvImpl c) h1 h2 (starIdentitySubEqAddNeg ▸ hA v hvImpl ⟨t, ht⟩ (ixImpl m 0))
    refine ⟨a1, fun y i => ?_, fun y hl => a3 ((subringEqOne _ (FlipClosedCondition _ _)).1.symm.trans y) ?_ ?_⟩
    · obtain ⟨j, rfl⟩ := iIdentity_5 m i
      fin_cases j
      · exact starIdentitySubEqAddNeg.symm ▸ a2 y
      · exact .inl ((o 1).trans (by rw [h1, normRightCongrRight]))
      · exact .inl ((o 2).trans (by rw [h2, normRightCongrRight]))
      · exact .inl ((o 3).trans (by rw [div_self (n 3), map_one, normRightCongrRight]))
    · exact oneIdentity_34 hvImpl (fun e => hn.1 (by rw [← prodEqMul, e, map_zero])) (by rw [← (subringEqOne _ hl).1, prodEqMul, hn.2.1])
    · exact TwoAdicEighthPowers.InvMemClassProdEqMulTheory.injectiveGt hC hvImpl (fun e => by simp [e, primrecSuccEqZero] at ht)
        (valuationEqOne_2 (E := D) (m := 1) hvImpl ht hE (fun e => by simp [e, primrecSuccEqZero] at ht) ht).1 h1.le
  · obtain ⟨a, e0, e2⟩ := notLtLeAntisymmEq h
    have h1 : v (u 1 / u 3) = 1 := un _ _ (eyImpl u (by simp [a])).1
    have h0 := subfieldIdentity_3 _ _ e0
    have h2 := subfieldIdentity_3 _ _ e2
    have al : ∀ i, v (u i / u 3) = 1 := fun i => by
      fin_cases i
      exacts [(by rw [← div_mul_div_cancel₀ (s.ne 1), map_mul, h0, h1, mul_one] : v (u 0 / u 3) = 1), h1, h2,
        subfieldIdentity_3 3 3 rfl]
    refine ⟨(idealMemAdjoin hE (subringIdentityMemValuationSubring hE h1) (subringIdentityMemValuationSubring hE h0) (zero_mem _) (by simpa using valuationSubringMembership_3 hvImpl 7) ?_).1,
      fun i => by rw [pMemIdeal 3 fun j => (al j).le, al, normRightCongrRight]⟩
    show v _ ≤ 1
    rw [wt, map_mul, map_div₀ v (_ ^ 2), map_pow, map_pow, h0, h1, h2]; simp
end

theorem _root_.Arithmetic.FourTermFunctionFields.haveICharZero_8 : ArithmeticCondition_287 := by
  intro hY K F _ _ _ _ _ D u s hC hA k
  haveI : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  let κ := fun m => algebraMap K F (mvPolynomialPolynomial_3 k m)
  refine ⟨{2, polynomialMvPolynomial_6 D u} ∪ Set.range (fun p : Fin 4 × Fin 4 => u p.1 / u p.2) ∪ ⋃ m, {g | g ∈ tendstoGtCoeff D (subMemSubmodule u m) (κ m)},
    ((Set.toFinite _).union (Set.finite_range _)).union (Set.finite_iUnion fun m => List.finite_toSet _), ?_⟩
  rintro B T C L Θ hB hT hN ⟨x0, d0, v0, subalgebraInProof_4, z0, mvPolynomialInProof⟩
  have CountGeneralPositionCondition : ∀ e, polynomialMvPolynomial_6 D u ∈ matrixInProof_24 C e := fun e => (hT _ _).2 (.inl (.inl (.inr rfl)))
  have FlipClosedCondition : ∀ e i j, u i / u j ∈ matrixInProof_24 C e := fun e i j => (hT _ _).2 (.inl (.inr ⟨(i, j), rfl⟩))
  have leRflLtPowSelf : ∀ e m (j : Fin 6), (tendstoGtCoeff D (subMemSubmodule u m) (κ m)).get j ∈ matrixInProof_24 C e := fun e m j =>
    (hT _ _).2 (.inr (Set.mem_iUnion.2 ⟨m, List.get_mem _ _⟩))
  have hComapEqHB : ∀ i, u i ∈ B := fun i => hB (.inl (.inl ⟨i, rfl⟩))
  have dir := C.differentiableOnGtFderiv s fun g hg => hB (.inl hg)
  obtain ⟨hLNonneg, hPrimrecSuccEqZero_10, hValueNeZero_37, hNotLtZero_2, hNotLtZero_3, -⟩ := (hN x0).1
  have MatrixDecData := fun x => (hN x).1.2.2.2.2.2.1
  have IdealMvPolynomialCondition_5 := fun e : KillKillData C => (hN e.1).1.2.2.2.2.2.2 e.2
  have z1Impl := fun x => subringEqSupport s (MatrixDecData x).2.1
  have z2Impl := fun e => subringEqSupport s (IdealMvPolynomialCondition_5 e).2.1
  have n := fun m => (addIdentity_273 s m).1
  obtain ⟨τ, c0, c1⟩ : ∃ τ, (∀ x, (C.S x).finsuppStrictBound 2 = τ) ∧ ∀ e, W C e 2 = τ := by
    have a := algebraMapIdentity_26 C 2 (fun e => by rw [map_ofNat]; exact (hT _ _).2 (.inl (.inl (.inl rfl)))) x0
    have b := fun e : KillKillData C => algebraMapIdentity_66 (C.S e.1) e.2 2
    simp only [map_ofNat] at a b
    exact ⟨_, a, fun e => (b e).trans (a _)⟩
  have hOneBound_28 : τ < 1 := c0 x0 ▸ (smallDualNumberLt (C.S x0)).1
  have mvPowerSeriesConstantCoeff_5 : τ ≠ 0 := c0 x0 ▸ (Valuation.ne_zero_iff _).2 two_ne_zero
  have isBigOInProof_2 : primrecSucc τ = 0 := c0 x0 ▸ (C.S x0).hPrimrecSuccEqZero 2
  have ContainsSpecialLinearPtsCondition : ∀ a b c : ℕ, τ ^ a * Θ ^ b * L ^ c ≠ 0 := fun a b c => by simp [mvPowerSeriesConstantCoeff_5, hValueNeZero_37, hLNonneg]
  have powBoundInProof : ∀ a b : ℕ, primrecSucc (τ ^ a * Θ ^ b) = 0 := fun a b => by
    rw [primrecSuccIdentity (pow_ne_zero _ mvPowerSeriesConstantCoeff_5) (pow_ne_zero _ hValueNeZero_37), primrecSuccIdentity_2 mvPowerSeriesConstantCoeff_5, primrecSuccIdentity_2 hValueNeZero_37, isBigOInProof_2, hNotLtZero_2]; simp
  have hRatFuncIdentity : ∀ a b c : ℕ, primrecSucc (τ ^ a * Θ ^ b * L ^ c) = 0 := fun a b c => by
    rw [primrecSuccIdentity (by simp [mvPowerSeriesConstantCoeff_5, hValueNeZero_37]) (pow_ne_zero _ hLNonneg), primrecSuccIdentity_2 hLNonneg, powBoundInProof, hPrimrecSuccEqZero_10]; simp
  have cross : ∀ e e', C.Edge e e' → ∀ i j, W C e' (u i) < W C e' (u j) ↔ W C e (u i) < W C e (u j) :=
    fun e e' he i j => by rw [← not_le, ← not_le, iffEdgeMapDiv C he (s.ne i) (FlipClosedCondition e j i)]
  have hEdge_4 : ∀ e e', C.Edge e e' → ∀ m, addSubgroupLam (W C e') (subMemSubmodule u m) ↔ addSubgroupLam (W C e) (subMemSubmodule u m) :=
    fun e e' he m => and_congr (cross e e' he _ _) (cross e e' he _ _)
  have en := fun (e : KillKillData C) v (E : PlacePrimrecSuccCondition_2 (C.S e.1) (C.q e.1 e.2) (matrixInProof_24 C e) e.2 v) =>
    topIdentity hY s hC hA (hN e.1).1 E (hT _ _).1 (FlipClosedCondition e)
  have nonUnitalSubalgebra : ∀ (e : KillKillData C) m g, g ∈ matrixInProof_24 C e → (∀ R : Subalgebra K F, (oneMemPow D (subMemSubmodule u m) + κ m) ^ 7 ∈ R ∧
      arithmeticActionIdentity_3 D (subMemSubmodule u m) (κ m) ∈ R ∧ polynomialMvPolynomial_6 D (subMemSubmodule u m) ∈ R ∧ matrixInProof_9 D (subMemSubmodule u m) (κ m) ∈ R → g ∈ R) →
      (∀ v, PlacePrimrecSuccCondition_2 (C.S e.1) (C.q e.1 e.2) (matrixInProof_24 C e) e.2 v → v g ≤ 1) → (∃ e', C.Edge e e') ∨ 0 ≤ primrecSucc (W C e g) := by
    intro e m g hg hf he
    rcases C.kinds e.1 e.2 with h | ⟨R, r1, r2⟩ | ⟨v, E⟩
    · exact .inl h
    · exact .inr (r2 g (hf R (vEqAlgebraicIndependent (fun g h => (r2 g h).1) (fun i => r1 _ (hComapEqHB _)) (R.algebraMap_mem _)))).2.2.2
    · exact .inr (((primrecSuccIff_2 E.1).1 (he v E)).trans_eq (E.2.2.2.2 g hg).1.symm)
  have isMaximalIffAlgebraMap : ∀ x d m, addSubgroupLam ((C.S x).w d) (subMemSubmodule u m) → (∀ d', addSubgroupLam ((C.S x).w d') (subMemSubmodule u m)) ∨
      ∀ i, (C.S x).finsuppStrictBound (u i) = maxCoordinateValuation (C.S x).finsuppStrictBound u := fun x d m h => by
    refine (Classical.em (addSubgroupLam (C.S x).finsuppStrictBound (subMemSubmodule u m))).imp (fun a d' => ⟨DualNumberInProof.eqOrNeZeroLtIffLt _ d' a.1, DualNumberInProof.eqOrNeZeroLtIffLt _ d' a.2⟩) fun a i => ?_
    obtain ⟨j, rfl⟩ := iIdentity_5 m i
    refine ((z1Impl x).subMemSubmodule m).all a (((z1Impl x).subMemSubmodule m).ex.elim (fun e => le_antisymm (((z1Impl x).subMemSubmodule m).le 3) ?_) id) j
    exact e ▸ DualNumberInProof.notLtAbsurdLe _ d h.2.le
  have g1 : oneMemPow D (subMemSubmodule u 2) + κ 2 - (oneMemPow D (subMemSubmodule u 1) + κ 1) = gam D u := by
    show subringIdentity D (u 2 / u 3) + κ 1 - (subringIdentity D (u 1 / u 0) + κ 1) = _
    rw [gam, subringIdentityIdentity_16 (s.ne 1) (s.ne 0), subringIdentityIdentity_16 (s.ne 0) (s.ne 1)]; ring
  have hNotLtZero : ∀ x, (∀ i, (C.S x).finsuppStrictBound (u i) = maxCoordinateValuation (C.S x).finsuppStrictBound u) →
      (C.S x).finsuppStrictBound (1 * gam D u ^ 7) ≤ τ ^ 7 * Θ ^ 4 * L ^ 7 ∧ (C.S x).finsuppStrictBound (1 * (-gam D u) ^ 7) ≤ τ ^ 7 * Θ ^ 4 * L ^ 7 :=
    fun x h => by
      rw [one_mul, one_mul, map_pow, map_pow, Valuation.map_neg, and_self, ← c0 x]
      refine (hN x).2 ?_
      rw [smallerPairValuationRatio, h, h, h, h, max_self, min_self, div_self (h 0 ▸ (Valuation.ne_zero_iff _).2 (s.ne 0))]
  have A0Impl : W C ⟨x0, d0⟩ (u 0) < maxCoordinateValuation (W C ⟨x0, d0⟩) u := ((z2Impl ⟨x0, d0⟩).le 0).lt_of_ne fun e => z0.ne (maxIdentity_3.2 fun j =>
    (div_le_one₀ (zero_lt_iff.2 (v0.ne_zero_iff.2 (s.ne 0)))).1 (map_div₀ v0 _ _ ▸
      (subalgebraInProof_4.2.2.2.2 _ (FlipClosedCondition ⟨x0, d0⟩ j 0)).2 (aLeOne (((z2Impl ⟨x0, d0⟩).le j).trans e.ge))))
  obtain ⟨A1, A2, BallEncardCondition⟩ := (z2Impl ⟨x0, d0⟩).small A0Impl
  have BallSigCondition : ¬ addSubgroupLam (W C ⟨x0, d0⟩) (subMemSubmodule u 2) := fun h => h.1.not_ge (A1.le.trans A2.ge)
  have I : ∀ e, W C e (if addSubgroupLam (W C e) (subMemSubmodule u 2) then (oneMemPow D (subMemSubmodule u 1) + κ 1) ^ 7 else (oneMemPow D (subMemSubmodule u 2) + κ 2) ^ 7) ≤
      τ ^ 7 * Θ ^ 4 * L ^ 7 := by
    refine (primrecSuccEqZero_4 C _ (ContainsSpecialLinearPtsCondition _ _ _) (hRatFuncIdentity _ _ _) (fun e => .inr ?_) (fun e e' he => if_congr (hEdge_4 e e' he 2) rfl rfl)
      (fun x d d' h => ?_) fun e => ?_).resolve_right fun h => ?_
    · split_ifs
      exacts [leRflLtPowSelf e 1 2, leRflLtPowSelf e 2 2]
    · by_cases a : addSubgroupLam (W C ⟨x, d⟩) (subMemSubmodule u 2) <;> by_cases b : addSubgroupLam (W C ⟨x, d'⟩) (subMemSubmodule u 2) <;>
        simp only [a, b, if_true, if_false] at h ⊢
      · rw [sub_self, map_zero]; exact zero_le'.trans_lt h
      · have := (hNotLtZero x ((isMaximalIffAlgebraMap x d 2 a).resolve_left fun y => b (y d'))).1
        rw [← g1] at this
        have := powStrictBound_9 (C.S x).finsuppStrictBound (this.trans_lt (by rwa [one_mul]))
        rwa [one_mul, one_mul] at this
      · have := (hNotLtZero x ((isMaximalIffAlgebraMap x d' 2 b).resolve_left fun y => a (y d))).2
        rw [← g1, neg_sub] at this
        have := powStrictBound_9 (C.S x).finsuppStrictBound (this.trans_lt (by rwa [one_mul]))
        rwa [one_mul, one_mul] at this
      · rw [sub_self, map_zero]; exact zero_le'.trans_lt h
    · split_ifs with a
      · have := ((z2Impl e).subMemSubmodule 2).small (a.1.trans_le ((z2Impl e).le 1))
        exact nonUnitalSubalgebra e 1 _ (leRflLtPowSelf e 1 2) (fun _ h => h.1) fun v E => ((en e v E).1 1 _).1 (this.2.2.trans this.2.1.symm)
      · refine nonUnitalSubalgebra e 2 _ (leRflLtPowSelf e 2 2) (fun _ h => h.1) fun v E => ((en e v E).1 2 _).1 ?_
        have := (z2Impl e).ex.elim (fun y => ((z2Impl e).subMemSubmodule 2).all a y 1) id
        exact ((z2Impl e).t2.2 this).trans this.symm
    · obtain ⟨h1, h2⟩ := h ⟨x0, d0⟩
      simp only [if_neg BallSigCondition] at h1 h2
      have y0Impl : (oneMemPow D (subMemSubmodule u 2) + κ 2) ^ 7 ≠ 0 := fun e => by rw [e, map_zero] at h1; exact not_lt_zero' h1
      have y1Impl := oneIdentity_34 subalgebraInProof_4.1 y0Impl ((subalgebraInProof_4.2.2.2.2 _ (leRflLtPowSelf ⟨x0, d0⟩ 2 2)).1.symm.trans h2)
      have y2 := oneIdentity_34 subalgebraInProof_4.1 (div_ne_zero (s.ne 2) (s.ne 3)) ((subalgebraInProof_4.2.2.2.2 _ (FlipClosedCondition ⟨x0, d0⟩ 2 3)).1.symm.trans
        (by rw [valuationEqOne_15 (s.ne 3) (A2.trans BallEncardCondition.symm), normRightCongrRight]))
      rw [map_div₀, div_eq_one_iff_eq (v0.ne_zero_iff.2 (s.ne 3))] at y2
      have hRLeY := mvPolynomialInProof y2
      rw [sub_eq_add_neg, ← map_neg] at hRLeY
      rw [map_pow] at y1Impl
      exact (pow_lt_one₀ zero_le' hRLeY (by norm_num)).ne y1Impl
  have U : ∀ x, (∀ i, (C.S x).finsuppStrictBound (u i) = maxCoordinateValuation (C.S x).finsuppStrictBound u) → ∀ m,
      (C.S x).finsuppStrictBound (oneMemPow D (subMemSubmodule u m) + κ m) ^ 7 ≤ τ ^ 7 * Θ ^ 4 * L ^ 7 := fun x h => by
    obtain ⟨d⟩ := dir x
    have a := aMemIntermediateField_2 (C.S x) d (hRatFuncIdentity _ _ _) (I ⟨x, d⟩)
    have b : (C.S x).finsuppStrictBound (1 * (oneMemPow D (subMemSubmodule u 1) + κ 1) ^ 7) ≤ τ ^ 7 * Θ ^ 4 * L ^ 7 ∧
        (C.S x).finsuppStrictBound (1 * (oneMemPow D (subMemSubmodule u 2) + κ 2) ^ 7) ≤ τ ^ 7 * Θ ^ 4 * L ^ 7 := by
      split_ifs at a <;> rw [← one_mul (_ ^ 7 : F)] at a
      · exact ⟨a, by rw [sub_eq_iff_eq_add.1 g1]; exact (powLeMax_19 _ _ _ _ 7).trans (max_le (hNotLtZero x h).1 a)⟩
      · refine ⟨?_, a⟩
        rw [show oneMemPow D (subMemSubmodule u 1) + κ 1 = -gam D u + (oneMemPow D (subMemSubmodule u 2) + κ 2) by rw [← g1]; ring]
        exact (powLeMax_19 _ _ _ _ 7).trans (max_le (hNotLtZero x h).2 a)
    rw [one_mul, one_mul, map_pow, map_pow] at b
    have r : ∀ i j, subringIdentity D (u i / u j) + algebraMap K F k = -(subringIdentity D (u j / u i) + algebraMap K F (-k)) := fun i j => by
      rw [subringIdentityIdentity_16 (s.ne i) (s.ne j), subringIdentityIdentity_16 (s.ne j) (s.ne i), map_neg]; ring
    intro m
    fin_cases m
    exacts [(congrArg (· ^ 7) ((congrArg _ (r 0 1)).trans (Valuation.map_neg _ _))).trans_le b.1, b.1, b.2,
      (congrArg (· ^ 7) ((congrArg _ (r 3 2)).trans (Valuation.map_neg _ _))).trans_le b.2]
  have II : ∀ m e, addSubgroupLam (W C e) (subMemSubmodule u m) → W C e (arithmeticActionIdentity_3 D (subMemSubmodule u m) (κ m)) ≤ τ ^ 7 * Θ ^ 4 * L ^ 7 := fun m => by
    rcases primrecSuccEqZero_4 C (fun e => if addSubgroupLam (W C e) (subMemSubmodule u m) then arithmeticActionIdentity_3 D (subMemSubmodule u m) (κ m) else 0) (ContainsSpecialLinearPtsCondition 7 4 7) (hRatFuncIdentity _ _ _)
      (fun e => by split_ifs; exacts [.inr (leRflLtPowSelf e m 3), .inl rfl]) (fun e e' he => if_congr (hEdge_4 e e' he m) rfl rfl)
      (fun x d d' h => by
        have a : addSubgroupLam ((C.S x).w d) (subMemSubmodule u m) := by_contra fun a => by
          rw [if_neg a, map_zero] at h; exact not_lt_zero' h
        rw [if_pos a] at h ⊢
        rcases isMaximalIffAlgebraMap x d m a with y | y
        · rw [if_pos (y d'), sub_self, map_zero]; exact zero_le'.trans_lt h
        · have e : ∀ i, (C.S x).finsuppStrictBound (subMemSubmodule u m i / subMemSubmodule u m 3) = 1 := fun i => valuationEqOne_15 (n m 3) ((y _).trans (y _).symm)
          rw [arithmeticActionIdentity_3, map_mul, map_div₀ _ (_ * _), map_mul, map_pow, e, e, e, mul_one, div_one, one_mul] at h
          exact absurd h (U x y m).not_gt)
      (fun e => by
        split_ifs with a
        · exact nonUnitalSubalgebra e m _ (leRflLtPowSelf e m 3) (fun _ h => h.2.1) fun v E => ((en e v E).1 m _).2.1 a
        · exact .inr (by rw [map_zero, primrecSuccEqZero])) with h | h
    · exact fun e a => by simpa only [if_pos a] using h e
    have a : ∀ x d, (C.S x).w d (subMemSubmodule u m 2) = maxCoordinateValuation ((C.S x).w d) u ∧ (C.S x).w d (subMemSubmodule u m 3) = maxCoordinateValuation ((C.S x).w d) u :=
      fun x d => (((z2Impl ⟨x, d⟩).subMemSubmodule m).small (LT.lt.trans_le (by_contra fun a => by
        have := (h ⟨x, d⟩).1
        rw [if_neg fun y : addSubgroupLam _ _ => a y.1, map_zero] at this
        exact not_lt_zero' this) (((z2Impl ⟨x, d⟩).subMemSubmodule m).le 3))).2
    obtain ⟨i, j, hm⟩ := s.atTopAlgebraMap
    obtain ⟨i, rfl⟩ := iIdentity_5 m i
    obtain ⟨j, rfl⟩ := iIdentity_5 m j
    rcases valuationStrictBound (n m) ⟨i, j, hm⟩ with y | y | y <;> obtain ⟨x, d, y⟩ := C.full _ (hComapEqHB _) _ (hComapEqHB _) y
    exacts [absurd y (((z2Impl ⟨x, d⟩).le _).trans (a x d).1.ge).not_gt,
      absurd y (((z2Impl ⟨x, d⟩).le _).trans (a x d).2.ge).not_gt, absurd y (((z2Impl ⟨x, d⟩).le _).trans (a x d).2.ge).not_gt]
  have realInProof_67 : ∀ m e, W C e (κ m) ≤ L := by
    have analyticAtInProof : ∀ {g}, W C ⟨x0, d0⟩ g = L → g ≠ 0 := fun h e => hLNonneg (by rw [← h, e, map_zero])
    have t1 := (c1 ⟨x0, d0⟩).trans_lt hOneBound_28
    have a : W C ⟨x0, d0⟩ (subringIdentity D (u 2 / u 3)) ≤ L := by
      by_cases y : W C ⟨x0, d0⟩ (u 1) < W C ⟨x0, d0⟩ (u 0)
      · obtain ⟨-, -, prodEqMul, maxLeMaxRightMap⟩ := lamIdentity_51 s (IdealMvPolynomialCondition_5 ⟨x0, d0⟩) (m := 1) y
        exact (subringIdentityLeLam (n 1) (addIdentity_273 s 1).2.1 t1 ((z2Impl ⟨x0, d0⟩).subMemSubmodule 1) y.le BallEncardCondition (analyticAtInProof prodEqMul) hNotLtZero_3.le maxLeMaxRightMap).trans_eq prodEqMul
      · obtain ⟨prodEqMul, -, maxLeMaxRightMap, -⟩ := IdealMvPolynomialCondition_5 ⟨x0, d0⟩
        rw [show sumIdentityUnfoldEq ((C.S x0).w d0) u = u by
          unfold sumIdentityUnfoldEq; rw [if_neg y, if_neg (A2.trans BallEncardCondition.symm).not_gt]; rfl] at prodEqMul maxLeMaxRightMap
        exact (subringIdentityLeLam s.ne (addIdentity_273 s 0).2.1 t1 (z2Impl ⟨x0, d0⟩) (not_lt.1 y) BallEncardCondition (analyticAtInProof prodEqMul) hNotLtZero_3.le maxLeMaxRightMap).trans_eq prodEqMul
    have b := I ⟨x0, d0⟩
    rw [if_neg BallSigCondition, map_pow] at b
    have c := (W C ⟨x0, d0⟩).map_sub_le (aLeB_20 (b.trans (drop (mul_comm _ _) (mul_le_one'
      (pow_le_one₀ zero_le' hOneBound_28.le) (pow_le_one₀ zero_le' hNotLtZero_3.le))))) a
    rw [show oneMemPow D (subMemSubmodule u 2) + κ 2 - subringIdentity D (u 2 / u 3) = κ 2 from add_sub_cancel_left _ _] at c
    intro m e
    have f : W C e (κ 2) ≤ L := ((algebraMapIdentity_66 _ e.2 _).trans ((algebraMapIdentity_26 C _ (fun e => leRflLtPowSelf e 2 0) x0 e.1).trans
      (algebraMapIdentity_66 _ d0 _).symm)).trans_le c
    have f' : W C e (algebraMap K F k) ≤ L := by rw [← Valuation.map_neg, ← map_neg]; exact f
    fin_cases m
    exacts [f', f, f, f']
  obtain ⟨f, f1, f2⟩ : ∃ f : KillKillData C → F, (∀ e m, W C e (subMemSubmodule u m 0) < W C e (subMemSubmodule u m 1) → f e = matrixInProof_9 D (subMemSubmodule u m) (κ m)) ∧
      ∀ e, (¬ ∃ m, W C e (subMemSubmodule u m 0) < W C e (subMemSubmodule u m 1)) → f e = polynomialMvPolynomial_6 D u :=
    ⟨fun e => if h : ∃ m, W C e (subMemSubmodule u m 0) < W C e (subMemSubmodule u m 1) then matrixInProof_9 D (subMemSubmodule u h.choose) (κ h.choose) else polynomialMvPolynomial_6 D u,
      fun e m h => by
        have y : ∃ m, W C e (subMemSubmodule u m 0) < W C e (subMemSubmodule u m 1) := ⟨m, h⟩
        simp only [dif_pos y, (z2Impl e).toPIdentity y.choose_spec h], fun e h => dif_neg h⟩
  have mid : ∀ x d, (¬ ∃ m, (C.S x).finsuppStrictBound (subMemSubmodule u m 0) < (C.S x).finsuppStrictBound (subMemSubmodule u m 1)) → ∃ a y r, f ⟨x, d⟩ = a * y ^ 4 ∧
      polynomialMvPolynomial_6 D u = a * (y + r) ^ 4 ∧ (C.S x).finsuppStrictBound (a * r ^ 4) ≤ τ ^ 12 * Θ ^ 2 * L ^ 12 := fun x d h => by
    by_cases y : ∃ m, (C.S x).w d (subMemSubmodule u m 0) < (C.S x).w d (subMemSubmodule u m 1)
    swap
    · exact ⟨_, _, 0, f2 ⟨x, d⟩ y, by rw [add_zero]; rfl, by simp⟩
    obtain ⟨m, y⟩ := y
    obtain ⟨e1, e2, e3Impl⟩ := ((z2Impl ⟨x, d⟩).subMemSubmodule m).sumIdentity_13 y
    obtain ⟨-, -, prodEqMul, maxLeMaxRightMap⟩ := lamIdentity_51 s (IdealMvPolynomialCondition_5 ⟨x, d⟩) y
    refine ⟨_, _, erImpl D (subMemSubmodule u m) (κ m), f1 ⟨x, d⟩ m y, by rw [sub_add_cancel]; exact (addIdentity_273 s m).2.2.symm, ?_⟩
    rw [← c0 x]
    exact powLePowOfLeOneInvPosLe (n m) (smallDualNumberLt _).1 ((DualNumberInProof.notLtAbsurdLe _ d y.le).eq_of_not_lt fun a => h ⟨m, a⟩)
      (le_antisymm (DualNumberInProof.notLtAbsurdLe _ d (e2.trans e3Impl.symm).le) (DualNumberInProof.notLtAbsurdLe _ d (e2.trans e3Impl.symm).ge)) hValueNeZero_37 hNotLtZero_3.le
      (valuationIdentityIff_5 _ d hNotLtZero_2 (maxLeMaxRightMap (e3Impl.trans ((z2Impl ⟨x, d⟩).subMemSubmodule m).sumLeMul.symm)).1) (aMemIntermediateField_2 _ d hPrimrecSuccEqZero_10 prodEqMul.le)
      (by rw [c0 x]; exact aMemIntermediateField_2 _ d (hRatFuncIdentity _ _ _) (II m ⟨x, d⟩ ⟨(y.trans e1).trans_eq e3Impl.symm, e1.trans_eq e3Impl.symm⟩))
  have submoduleInProof_51 : ∀ e, f e ∈ matrixInProof_24 C e := fun e => (Classical.em _).elim (fun ⟨m, y⟩ => f1 e m y ▸ leRflLtPowSelf e m 4) fun y => f2 e y ▸ CountGeneralPositionCondition e
  refine (primrecSuccEqZero_4 C f (ContainsSpecialLinearPtsCondition 12 2 12) (hRatFuncIdentity _ _ _) (fun e => .inr (submoduleInProof_51 e)) (fun e e' he => ?_) (fun x d d' h => ?_)
    fun e => ?_).symm.imp (fun h x d v E => ?_) fun h x => ?_
  · exact (Classical.em _).elim (fun ⟨m, y⟩ => (f1 e' m ((cross e e' he _ _).2 y)).trans (f1 e m y).symm) fun y =>
      (f2 e' fun ⟨m, a⟩ => y ⟨m, (cross e e' he _ _).1 a⟩).trans (f2 e y).symm
  · by_cases y : ∃ m, (C.S x).finsuppStrictBound (subMemSubmodule u m 0) < (C.S x).finsuppStrictBound (subMemSubmodule u m 1)
    · obtain ⟨m, y⟩ := y
      rw [f1 ⟨x, d'⟩ m (DualNumberInProof.eqOrNeZeroLtIffLt _ d' y), ← f1 ⟨x, d⟩ m (DualNumberInProof.eqOrNeZeroLtIffLt _ d y), sub_self, map_zero]
      exact zero_le'.trans_lt h
    obtain ⟨a, z, r, e1, e2, e3Impl⟩ := mid x d y
    obtain ⟨a', z', r', e4, e5, e6⟩ := mid x d' y
    have b1Impl := powStrictBound_9 (C.S x).finsuppStrictBound (a := a) (x := z) (y := z + r) (n := 4)
      (by rw [add_sub_cancel_left, ← e1]; exact e3Impl.trans_lt h)
    rw [← e1, ← e2] at b1Impl
    have b2Impl := Valuation.map_eq_of_sub_lt _ b1Impl
    have b3Impl := powStrictBound_9 (C.S x).finsuppStrictBound (a := a') (x := z' + r') (y := z') (n := 4)
      (by rw [sub_add_cancel_left, Even.neg_pow (by decide), ← e5, b2Impl]; exact e6.trans_lt h)
    rw [← e4, ← e5, b2Impl] at b3Impl
    rw [← sub_add_sub_cancel _ (polynomialMvPolynomial_6 D u)]
    exact Valuation.map_add_lt _ b3Impl b1Impl
  · by_cases y : ∃ m, W C e (subMemSubmodule u m 0) < W C e (subMemSubmodule u m 1)
    · obtain ⟨m, y⟩ := y
      rw [f1 e m y]
      exact nonUnitalSubalgebra e m _ (leRflLtPowSelf e m 4) (fun _ h => h.2.2.2) fun v E => (((en e v E).1 m _).2.2 y).1
    · rw [f2 e y]
      exact nonUnitalSubalgebra e 0 _ (CountGeneralPositionCondition e) (fun _ h => (addIdentity_273 s 0).2.2 ▸ h.2.2.1) fun v E => ((en e v E).2 y).1
  · by_cases y : ∃ m, (C.S x).w d (subMemSubmodule u m 0) < (C.S x).w d (subMemSubmodule u m 1)
    · obtain ⟨m, y⟩ := y
      refine (((en ⟨x, d⟩ v E).1 m _).2.2 y).2.1 (f1 ⟨x, d⟩ m y ▸ oneIdentity_34 E.1 (fun e => ?_)
        ((E.2.2.2.2 _ (submoduleInProof_51 ⟨x, d⟩)).1.symm.trans (h ⟨x, d⟩).2))
      have := (h ⟨x, d⟩).1
      rw [e, map_zero] at this
      exact not_lt_zero' this
    · exact fun i => .inl (((en ⟨x, d⟩ v E).2 y).2 i)
  have st : ∀ d m, (C.S x).w d (subMemSubmodule u m 0) < (C.S x).w d (subMemSubmodule u m 1) → finCasesExacts D ((C.S x).w d) (subMemSubmodule u m) ≤ τ ^ 4 * Θ ^ 2 :=
    fun d m y => by
      obtain ⟨-, -, prodEqMul, maxLeMaxRightMap⟩ := lamIdentity_51 s (IdealMvPolynomialCondition_5 ⟨x, d⟩) y
      rw [← c1 ⟨x, d⟩]
      exact powBoundInProof_707 (n m) ((smallDualNumberLt _).2 d) ((z2Impl ⟨x, d⟩).subMemSubmodule m) y hLNonneg prodEqMul hNotLtZero_3.le maxLeMaxRightMap (realInProof_67 m ⟨x, d⟩)
        (by rw [c1 ⟨x, d⟩, ← f1 ⟨x, d⟩ m y]; exact h ⟨x, d⟩)
  have tiImpl : ∀ w δ, One D w δ u L Θ → (¬ ∃ m, w (subMemSubmodule u m 0) < w (subMemSubmodule u m 1)) → w (polynomialMvPolynomial_6 D u) ≤ τ ^ 12 * Θ ^ 2 * L ^ 12 →
      zzImpl D w u ≤ τ ^ 4 * Θ ^ 2 := fun w δ o y b => by
    obtain ⟨a, e0, e2⟩ := notLtLeAntisymmEq y
    have l := o.1
    rw [a] at l
    have e := lamEqPow (w := w) s.ne fun e => hLNonneg (by rw [← l, e, map_zero])
    rw [if_neg e0.not_lt, l] at e
    rw [zzImpl, if_pos e2, a]
    exact (equivEqZero (pow_ne_zero 12 hLNonneg) (e.trans_le b)).trans
      (mul_le_mul' (pow_le_pow_of_le_one zero_le' hOneBound_28.le (by norm_num)) le_rfl)
  refine ⟨⟨?_, fun d => ?_⟩, fun d => (C.kinds x d).imp_right fun detBound b hb addBound_44 => ?_⟩
  · obtain ⟨d⟩ := dir x
    rw [c0 x]
    by_cases y : ∃ m, (C.S x).finsuppStrictBound (subMemSubmodule u m 0) < (C.S x).finsuppStrictBound (subMemSubmodule u m 1)
    · obtain ⟨m, y⟩ := y
      have a := st d m (DualNumberInProof.eqOrNeZeroLtIffLt _ d y)
      rw [finCasesExacts, if_pos (DualNumberInProof.eqOrNeZeroLtIffLt _ d y)] at a
      rw [(lamIdentity_51 s (MatrixDecData x) y).2.1, finCasesExacts, if_pos y]
      exact aMemIntermediateField_2 _ d (powBoundInProof _ _) a
    · obtain ⟨a, z, r, e1, e2, e3Impl⟩ := mid x d y
      exact tiImpl _ _ (MatrixDecData x) y (e2 ▸ (powLeMax_19 _ _ _ _ 4).trans (max_le (e1 ▸ aMemIntermediateField_2 _ d (hRatFuncIdentity _ _ _) (h ⟨x, d⟩)) e3Impl))
  · rw [c0 x]
    by_cases y : ∃ m, (C.S x).w d (subMemSubmodule u m 0) < (C.S x).w d (subMemSubmodule u m 1)
    · obtain ⟨m, y⟩ := y
      rw [(lamIdentity_51 s (IdealMvPolynomialCondition_5 ⟨x, d⟩) y).2.1]
      exact st d m y
    · exact tiImpl _ _ (IdealMvPolynomialCondition_5 ⟨x, d⟩) y (f2 ⟨x, d⟩ y ▸ h ⟨x, d⟩)
  obtain ⟨m, y, rfl⟩ := (z2Impl ⟨x, d⟩).pNeNatDegree_2 hb fun e => by
    by_cases b0Impl : b 1 = 0
    · simp [b0Impl, primrecSuccEqZero] at addBound_44
    · rw [valuationEqOne_15 b0Impl e, normRightCongrRight] at addBound_44; omega
  rcases detBound with detBound | ⟨v, E⟩
  · rw [primrecSuccIdentity_5 (n m 0) (n m 1), primrecSuccEqZero_2 detBound (a := subMemSubmodule u m 0) (hComapEqHB _), primrecSuccEqZero_2 detBound (a := subMemSubmodule u m 1) (hComapEqHB _)] at addBound_44
    omega
  have a := (((en ⟨x, d⟩ v E).1 m (mvPolynomialPolynomial_3 k m)).2.2 y).2.2 addBound_44 (leRflLtPowSelf ⟨x, d⟩ m 1)
  have b : (C.S x).w d (ZcImpl D (subMemSubmodule u m) 1 - erImpl D (subMemSubmodule u m) (κ m)) = (C.S x).w d (xNeZeroIsHomogeneousXNotMem D (subMemSubmodule u m)) := by
    by_cases e : ZcImpl D (subMemSubmodule u m) 1 - erImpl D (subMemSubmodule u m) (κ m) - xNeZeroIsHomogeneousXNotMem D (subMemSubmodule u m) = 0
    · rw [sub_eq_zero.1 e]
    refine Valuation.map_eq_of_sub_lt _ (not_le.1 fun c => a.not_ge ?_)
    have : v (_ / _) ≤ 1 := (E.2.2.2.2 _ (leRflLtPowSelf ⟨x, d⟩ m 5)).2 (aLeOne c)
    rwa [map_div₀, div_le_one₀ (zero_lt_iff.2 (v.ne_zero_iff.2 e))] at this
  obtain ⟨-, e2, e3Impl⟩ := ((z2Impl ⟨x, d⟩).subMemSubmodule m).sumIdentity_13 y
  have prodEqMul := (lamIdentity_51 s (IdealMvPolynomialCondition_5 ⟨x, d⟩) y).2.2.1
  have analyticAtInProof : lam D (subMemSubmodule u m) ≠ 0 := fun e => hLNonneg (by rw [← prodEqMul, e, map_zero])
  have c := h ⟨x, d⟩
  have n1 := n m 1
  have n2Impl := n m 2
  have toNNRealSubmodule := n m 3
  rw [f1 ⟨x, d⟩ m y, matrixInProof_9, map_mul, map_pow, b, ← map_pow, ← map_mul, show wt (subMemSubmodule u m) * xNeZeroIsHomogeneousXNotMem D (subMemSubmodule u m) ^ 4 =
    subMemSubmodule u m 0 * subMemSubmodule u m 1 * (tA D (subMemSubmodule u m) ^ 2 / 8) ^ 4 / subMemSubmodule u m 3 ^ 2 * lam D (subMemSubmodule u m) ^ 12 /
      (7 ^ 4 * (subMemSubmodule u m 2 / subMemSubmodule u m 3) ^ 3) by rw [wt, xNeZeroIsHomogeneousXNotMem, tA, oneMemPow]; field_simp; ring, map_div₀ _ (_ * _ ^ 12),
    map_mul, map_mul, map_pow, map_pow, map_pow, prodEqMul, (valuationMapAddEqOfLtLeftEq ((smallDualNumberLt _).2 d)).1, valuationEqOne_15 toNNRealSubmodule (e2.trans e3Impl.symm),
    one_pow, one_pow, mul_one, div_one] at c
  rw [show (8 : F) = 2 ^ 3 by norm_num] at c ⊢
  rw [map_pow (C.S x).finsuppStrictBound, c0 x, ← pow_mul]
  exact equivEqZero (pow_ne_zero 12 hLNonneg) c

end Arithmetic.FourTermFunctionFields.DropZeroLeTheory
