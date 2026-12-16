import P.GaussianGeometryMethod.AllDegreesFormSteps.Transfer
import P.GaussianGeometryMethod.AllDegreesFormSteps.NumberFieldLogHeightCondition

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction IsCompleteCAT0
open Arithmetic.AllDegreesForm.GaussianGeometryMethod.ElimLogCondition NumberField modularFormCard
open Arithmetic.E (submoduleInProof_16 LocMeasureCondition subalgebraMvPolynomial submoduleInProof_21 ZModCondition)
open Arithmetic.E.RuleSystemTransfer (eNNRealIdentity SubmoduleLiftCondition)

namespace TopBotCondition_2
theorem topLeSum_2 {σ B : Type} [Fintype σ] [Fintype B] {top : B → σ}
    (inj : Function.Injective top) (o : σ → ℕ) :
    univFilter_9 top o ≤ ∑ α, o α := by
  classical
  rw [univFilter_9, Finset.card_filter]
  refine (Finset.sum_le_sum (g := fun β => o (top β)) fun β _ => by split_ifs <;> omega).trans ?_
  rw [← Finset.sum_image (s := Finset.univ) (g := top) (f := o) fun _ _ _ _ h => inj h]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

theorem isUnitIdentity_3 (algebraMapGt : NumberFieldCondition_3) (house : NumberFieldExpCondition_2) {A : SubmoduleMaskElimMaskData} {n : ℕ} {L : LiftData A n}
    (hN : L.FieldIdentitySubmatrixCondition) {K k : ℕ}
    (un : NumberFieldLogHeightCondition L K k) {N : Fin (K + 2) → ℤ} {u : Fin (K + 2) → A.M.F}
    (C : A.MvPolynomialPolynomialConstBallData (K + 2) L.ρ (K + 2) N u) {s : A.idealMvPowerSeries}
    {q m : ℕ} (hq : 0 < q) (evalDerivative_2 : Real.log q ≤ L.x) (hu : ∑ v, A.D (u v) ≤ k * L.top)
    (hs : varLocalHeight s ≤ 2 * L.J)
    (ne : ∀ v, s ≠ N v * (q ^ m : ℕ)) (le : ∀ v, |((N v * (q ^ m : ℕ) : ℤ) : ℝ)| ≤
        Real.exp (2 * L.J)) :
    L.S.EvalGtNcardCondition L.μ₁ fun P => ∃ t : WittVectorSubfieldCarrier P.1, IsUnit ((q ^ m : ℕ) : WittVectorSubfieldCarrier P.1) ∧
        (q ^ m : ℕ) * t = P.2 s ∧
      (∀ v, IsUnit (t - (N v : WittVectorSubfieldCarrier P.1))) ∧ dist (A.resInProof P (arithmeticAllDegreesForm_2 C s (q ^ m)))
        (evalIdentity_7 P.1 (fun v => onePointAlgebraicClosure (N v : ZMod P.1)) (fun v => A.resInProof P (u v))
                 (onePointSubfield_2 t)) ≤ 1 := by
  have M := algebraMapGt L.S
  have LamAlgebraicNumbersCondition := un.range.2.2.2.1.trans un.range.2.2.2.2
  obtain ⟨f, g, below, sum, red⟩ := hN.elimInProof_3.1.red C
  have int := (house (0 : A.idealMvPowerSeries) 0).2.2.2.2.2.2.1
  have units := M.all Finset.univ _ (fun (v : Fin (K + 2)) P =>
      IsUnit (P.2 (s - N v * (q ^ m : ℕ)))) fun v _ =>
    M.unit _ (5 * L.J) (sub_ne_zero.2 (ne v)) ((house _ 0).2.1.trans (by
      have a := (house s (-((N v : A.idealMvPowerSeries) * (q ^ m : ℕ)))).2.2.2.1
      have b := int _ _ (by linarith) (le v)
      rw [Int.cast_mul, Int.cast_natCast] at b
      rw [(house _ 0).2.2.2.2.1, ← sub_eq_add_neg] at a
      linarith))
  have prime := M.unit (q : A.idealMvPowerSeries) L.J (by exact_mod_cast hq.ne') ((house _ 0).2.1.trans (by
    have := int q L.J (by linarith) (by
      simpa using (Real.log_le_iff_le_exp (by exact_mod_cast hq)).1 (evalDerivative_2.trans un.range.2.2.2.2))
    rwa [Int.cast_natCast] at this))
  refine M.mono (M.and (M.hMulGt below ⟨sum.1, fun 𝒮 => (sum.2 𝒮).trans (mul_le_mul_of_nonneg_left
    ((add_le_add hu le_rfl).trans un.height.2.2.2.2.2.1) (by positivity))⟩ L.S.hValuePos_2)
        (M.and units prime))
    (by rw [Finset.card_fin]; exact un.lamBinEntropy_2.1) fun P hP ⟨small, nodes, hq'⟩ => ?_
  rw [map_natCast] at hq'
  have unit : IsUnit ((q ^ m : ℕ) : WittVectorSubfieldCarrier P.1) := by rw [Nat.cast_pow]; exact hq'.pow m
  obtain ⟨t, ht⟩ := unit.dvd (a := P.2 s)
  have off : ∀ v, IsUnit (t - (N v : WittVectorSubfieldCarrier P.1)) := fun v => by
    have := nodes v (Finset.mem_univ v)
    rw [map_sub, map_mul, map_intCast, map_natCast, ht, mul_comm (N v : WittVectorSubfieldCarrier P.1),
        ← mul_sub] at this
    exact isUnit_of_mul_isUnit_right this
  refine ⟨t, unit, ht.symm, off, (pow_le_one_iff_of_nonneg dist_nonneg two_ne_zero).1
      ((red P s _ t ?_ unit ht.symm off).trans
    ((mul_le_mul_of_nonneg_left small (by positivity)).trans un.placeForm.2.1))⟩
  exact ((Nat.mul_le_mul_left 2 un.weight.2.2.1).trans_lt hN.low.2.2.2).trans_le (L.S.hP P hP).1
end TopBotCondition_2
open TopBotCondition_2

set_option maxHeartbeats 600000 in
theorem housePoint_2 : TypConditionCondition_5 := by
  intro algebraMapGt house point move boxFrame metric gram mulMemOfReal finish order finsuppEqAdd full aux liouvilleInProof_31 A n L hN 𝒜
      σ _ _ _ _ B _ z w o top
    bot s Y D c logBound ackGt_2 atTopAlgebraMap hs hY off lift Z hElimGt
  obtain ⟨y, ⟨fin, lab, hD⟩, rep⟩ := lift Z hElimGt
  obtain ⟨K, k, un⟩ : ∃ K k, NumberFieldLogHeightCondition L K k := ⟨_, _, addLtCard hN⟩
  have M := algebraMapGt L.S
  obtain ⟨sq, weights, levels, -⟩ := order L.S o logBound.order
  obtain ⟨h0, hBelowErrs, hT, below, errs, -, TrdegOverCondition, ArithmeticActionSpanBoundCondition⟩ := un.height
  obtain ⟨-, hPowIdentity_41, hObj, space⟩ := un.lamBinEntropy_2
  obtain ⟨coeffIffRange, reindexElimGt, computableGt_16, x1, hLeTransIdentity_7⟩ := un.range
  have sep : SubmoduleLiftCondition top bot := ⟨fun β β' h =>
      Sum.inl_injective (ackGt_2.1 (a₁ := .inl β) (a₂ := .inl β') h),
    fun β β' h => Sum.inl_ne_inr (ackGt_2.1 (a₁ := .inl β) (a₂ := .inr β') h)⟩
  have cUImpl : (c : ℝ) + 10 ≤ L.U := by exact_mod_cast logBound.logLeFinrank
  have sqrtInProof : ∑ α, o α ≤ L.U := le_of_add_le_left logBound.sum
  have card : Fintype.card 𝒜 ≤ L.N := le_of_add_le_left logBound.card
  have hAlgebraMapNeZero_2 := hN.arithmeticOrder.1
  have hMulLeftCancelIdentity := un.placeForm.1
  have valueNeZero_2 : 0 ≤ L.μ₁ := by linarith
  have hAddEqAddMul : c * L.ε + 10 * L.ε ≤ L.U * L.ε :=
      (add_mul _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right cUImpl (by linarith))
  have twoInProof : c * L.μ₁ + 10 * L.μ₁ ≤ L.U * L.μ₁ :=
      (add_mul _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right cUImpl valueNeZero_2)
  have evalEqZero_3 : ∀ p, L.π ≤ p → L.S.FamImpl Z p :=
      fun p hp P hP => ((boxFrame Z _ L.x hElimGt).1 L.S logBound.factorialBound P hP).imp fun E h =>
    ⟨h.1, h.2.trans (((mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Nat.cast_le.2 card) zero_le_two)
      (Real.exp_pos _).le).trans un.arithmeticOrder).trans hp)⟩
  have frames : ∀ P ∈ L.S.W, MatrixCondition_2 P w → ∀ t, MatrixCondition_2 P (matrixInProof_31 top bot (fun _ => t) w) :=
      fun P hP f t =>
    let ⟨E, hE⟩ := evalEqZero_3 _ le_rfl P hP
    ((point L.S P w E hP f hE.1).mvPolynomialDvdAeval top bot _ sep).1
  rcases Nat.eq_zero_or_pos (∑ α, o α) with zero | pos
  · have none : ∀ α, o α = 0 := fun α => Finset.sum_eq_zero_iff.1 zero α (Finset.mem_univ α)
    refine ⟨y, ⟨fin, lab, hD.trans (by push_cast; linarith)⟩,
        M.mono rep (by push_cast; linarith) fun P hP h =>
      ⟨frames P hP h.1 s, fun E hE => ?_⟩⟩
    rw [((point L.S P w E hP h.1 hE.1).mvPolynomialDvdAeval top bot _ sep).2 _ fun β =>
        .inr fun l => by rw [levels, levels, none, none]]
    exact (h.2 E hE).trans (by push_cast; linarith)
  have mvPolynomialInProof := L.S.hValueNonneg_3
  have hSumEqCastLe : ((∑ α, o α : ℕ) : ℝ) ≤ L.U := Nat.cast_le.2 sqrtInProof
  have hTopIdentity_18 : univFilter_9 top o * L.S.κ ≤ valuationLtOne L.S (cardIffValuationIdentity o) 0 ^ 2 :=
    sq ▸ mul_le_mul_of_nonneg_right (Nat.cast_le.2 (topLeSum_2 sep.1 o)) mvPolynomialInProof
  have submoduleInProof_160 : valuationLtOne L.S (cardIffValuationIdentity o) 0 ^ 2 ≤ L.U * L.S.κ := sq ▸ mul_le_mul_of_nonneg_right hSumEqCastLe mvPolynomialInProof
  obtain ⟨small, hSmallNorm, hkjInProof, multiplicityLeMul⟩ := un.norm (valuationLtOne L.S (cardIffValuationIdentity o) 0) (Real.sqrt_nonneg _)
    (sq ▸ le_mul_of_one_le_left mvPolynomialInProof (by exact_mod_cast pos)) submoduleInProof_160
  have e0 : 0 ≤ c * L.ε := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have tendstoGtAtTop : 0 < valuationLtOne L.S (cardIffValuationIdentity o) 0 := by linarith
  have K0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have algebraMapIdentity_6 := un.weight.1
  have hNcardCardEqNNReal : ∑ v : Fin (K + 2), ncardCard v = (k : ℝ≥0) :=
      NNReal.eq (by rw [NNReal.coe_sum, minEqQ, NNReal.coe_natCast, algebraMapIdentity_6])
  have obj : A.FamIsClosedIInterData L.ρ L.top y := ⟨fin, lab, hD.trans (below D c logBound.ht (by linarith))⟩
  have powerSeries := h0.trans hT
  have traceEqMul_2 : (L.U : ℝ) ^ 32 * L.top ≤ k * ((L.U : ℝ) ^ 32 * L.top) :=
      le_mul_of_one_le_left (by linarith) (by linarith)
  have low : ∀ {R : ℕ} {X : ℝ} {x : A.M.F}, A.FamIsClosedIInterData (R * L.ρ) X x → R ≤ K + 2 → X ≤
      k * ((L.U : ℝ) ^ 32 * L.top) → L.S.SubmoduleCondition x :=
    fun h hR hX => ⟨h.1, h.2.1.mono ((Nat.mul_le_mul_right _ hR).trans coeffIffRange),
        h.2.2.trans (hX.trans TrdegOverCondition)⟩
  have statement_eq_proof_type : subalgebraMvPolynomial (submoduleInProof_21 1 (eNNRealIdentity id Z)) Z L.π :=
    le_trans (show eventProbability (fun ω => ∃ α, Z α ω ≠ Z α ω) ≤ 0 by simp [ResidueGeometry.eventProbability]) hAlgebraMapNeZero_2.le
  have shiftGt_2 : TopBotCondition id (matrixInProof_31 top bot (fun _ => s) w) (matrixInProof_31 top bot (fun _ => s) w) :=
    ⟨⟨fun _ _ => rfl, Function.surjective_id⟩, fun _ _ => rfl⟩
  obtain ⟨g, nullCondition⟩ := atTopAlgebraMap Z hElimGt
  have label : ∀ P ∈ L.S.W, L.S.MatrixConditionZModCondition P Z w (cardIffValuationIdentity o) y (c * L.ε) (100 * L.π) → ∀ N :
      ℤ, |(N : ℝ)| ≤ Real.exp Y →
      L.S.MatrixConditionZModCondition P Z (matrixInProof_31 top bot (fun _ => N) w) (cardIffValuationIdentity o) (g N • y) (c * L.ε) (95 * L.π) :=
          fun P hP h N hN' => by
    obtain ⟨φ, o₁, o₂⟩ := nullCondition N hN'
    have := (move L.S P Z _ _ y _ _ hP h).carry Z _ _ (g N) _ hElimGt.1 o₁ o₂
    exact ⟨this.1, fun E hE => this.2 E ⟨hE.1, hE.2.trans (by linarith)⟩⟩
  have s0 : 0 ≤ varLocalHeight s := (house s 0).1.trans (house s 0).2.1
  have node : ∀ {v j : ℕ}, v < j → |((-((v : ℤ) + 1) : ℤ) : ℝ)| ≤ j := fun {v j} h => by
    rw [← Int.cast_abs, abs_neg, abs_of_nonneg (by omega)]
    exact_mod_cast h
  have hMap_79 : ((L.U ^ 13 : ℕ) : ℝ) ≤ Real.exp L.x := by exact_mod_cast computableGt_16
  obtain ⟨C₀, hC₀⟩ := full L hN Z w o top bot y
      (fun v => g (-((v : ℕ) + 1))) c _ logBound.order sqrtInProof ackGt_2 obj
    (M.mono rep le_rfl fun P hP h => ⟨h.1, fun v => label P hP h _
      ((node v.2).trans (hMap_79.trans (Real.exp_le_exp.2 (by linarith))))⟩)
  obtain ⟨hInlDepOff, inlDep⟩ := hC₀ s (by linarith) fun v hvImpl => off _ (by exact_mod_cast node hvImpl)
  obtain ⟨y', obj', coeffEqAeval⟩ := finish L hN Z Z id _ _ (cardIffValuationIdentity o) (C₀.ringHomBound s) 1 ((L.U ^ 13 : ℕ) : ℝ≥0)
      ((L.U : ℝ) ^ 32 * L.top)
    (c * L.ε + L.ε / 2) _ (Nat.cast_pos.2 (lt_of_lt_of_le (by omega) un.weight.2.2.1)) hInlDepOff.1
    (hInlDepOff.2.2.trans_eq (by push_cast; ring)) (M.mono inlDep le_rfl fun P hP h =>
      ⟨h.1, fun E hE => (h.2 E ⟨hE.1, hE.2.trans (by linarith)⟩).trans_eq (by push_cast; ring)⟩)
          (evalEqZero_3 _ le_rfl) hElimGt.1 statement_eq_proof_type
    shiftGt_2 card (weights.trans hSumEqCastLe)
  have hLowIdentity_4 : L.S.SubmoduleCondition y := low (R := 1) (by rwa [one_mul]) (by omega) (by linarith)
  have hLowIdentity_5 : L.S.SubmoduleCondition y' := low (R := 1) (by rwa [one_mul]) (by omega) traceEqMul_2
  have ny := abs_le.1 (metric L.S Z _ _ _ y y _ _ _ _ _ (evalEqZero_3 _ (by linarith)) hLowIdentity_4 hLowIdentity_4 rep rep
      (by linarith)).2.2.1
  have hMetricIdentity_4 := abs_le.1 (metric L.S Z _ _ _ y' y' _ _ _ _ _ (evalEqZero_3 _ (by linarith)) hLowIdentity_5 hLowIdentity_5 coeffEqAeval coeffEqAeval
      (by linarith)).2.2.1
  have sne : s ≠ 0 := by simpa using off 0 (by positivity)
  obtain ⟨q, hTwistAux, qx, isRelPrimeBind, twist⟩ := aux L hN Z z w o top bot y y' g
      (fun v : Fin (K + 2) => -((v : ℕ) + 1)) s Y c hElimGt
    ⟨logBound.card, logBound.factorialBound, logBound.order, logBound.sum, le_trans (by simp) logBound.ht,
        le_of_add_le_right logBound.logLeFinrank⟩
    (le_of_add_le_left logBound.logLeFinrank) ackGt_2 obj rep nullCondition hY (by simpa using un.weight.2.2.1)
        (fun v =>
      ⟨neg_dvd.2 (by exact_mod_cast Nat.dvd_factorial (Nat.succ_pos v)
                       (le_trans v.2 un.weight.2.2.1)), by
        refine (mul_le_mul ((node (v.2.trans_le un.weight.2.2.1)).trans hMap_79) computableGt_16 (by positivity)
            (Real.exp_pos _).le).trans ?_
        rw [← Real.exp_add, Real.exp_le_exp]
        linarith⟩) obj' (by linarith [hMetricIdentity_4.2]) sne (by linarith)
  have q1Impl : (1 : ℝ) < (q : ℕ) := by exact_mod_cast q.2.one_lt
  obtain ⟨m, m0, lo, hi⟩ := powPos_2 (a := NumberField.house (s : A.F)) q1Impl
      ((le_max_right 1 _).trans_eq
    (Real.exp_log (one_pos.trans_le (le_max_left _ _))).symm) (Real.one_le_exp s0)
  have completionIdentityGt : ((K + 2 : ℕ) : ℝ) * ((q : ℕ) : ℝ) ^ m ≤ Real.exp Y := by
    have a := mul_le_mul reindexElimGt (mul_le_mul_of_nonneg_right
        ((Real.log_le_iff_le_exp (by linarith)).1 qx)
      (Real.exp_pos (varLocalHeight s)).le) (by positivity) (Real.exp_pos _).le
    rw [← Real.exp_add, ← Real.exp_add] at a
    refine le_trans ((mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg _)).trans_eq ?_)
        (a.trans (Real.exp_le_exp.2 (by linarith)))
    exact (mul_assoc _ _ _).symm.trans (congrArg (· * _) (mul_comm _ _))
  have mulEqCard : ∀ v : Fin (K + 2), |((-(((v : ℕ) : ℤ) + 1) : ℤ) : ℝ)| * ((q : ℕ) : ℝ) ^ m ≤
      Real.exp Y := fun v =>
    (mul_le_mul_of_nonneg_right (node v.2) (by positivity)).trans completionIdentityGt
  have mvPolynomialInProof_5 : m * Real.log (q : ℕ) ≤ 2 * L.J := by
    rw [← Real.log_pow, Real.log_le_iff_le_exp (by positivity)]
    exact ((le_mul_of_one_le_left (by positivity) (by push_cast; linarith)).trans completionIdentityGt).trans
        (Real.exp_le_exp.2 hY)
  have hLogEqMulNonneg_9 : 0 ≤ m * Real.log (q : ℕ) := mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)
  obtain ⟨algebraMapPrimrecSucc, isOpenMemTarget⟩ := twist m m0
  obtain ⟨N, aevalInProof_81⟩ : ∃ N : Fin (K + 2) → ℤ, N = fun v : Fin (K + 2) => -(((v : ℕ) : ℤ) + 1) :=
      ⟨_, rfl⟩
  have inlInr_2 : ∀ v, N v ≠ 0 := fun v => by rw [aevalInProof_81]; simp only; omega
  have MvPolynomialAlgebraicNumbers_2 : ∀ v, |((N v * ((q : ℕ) ^ m : ℕ) : ℤ) : ℝ)| ≤ Real.exp Y := fun v => by
    rw [Int.cast_mul, abs_mul, Int.cast_natCast, Nat.abs_cast, Nat.cast_pow, aevalInProof_81]
    exact mulEqCard v
  choose p iteratedPreimage close using isIrreducibleGt fin lab un.weight.2.2.2 (K := K)
  obtain ⟨G, hG⟩ : ∃ G : Fin (K + 2) → subgroupEquiv, G = fun v => g (N v * ((q : ℕ) ^ m : ℕ)) := ⟨_, rfl⟩
  obtain ⟨C⟩ := L.S.bGt.aevalEqAlgebraMap.cardInProof_4 (K + 2) L.ρ (K + 2) N (fun v => G v • p v)
    (fun v v' h => Fin.ext (by rw [aevalInProof_81] at h; simp only at h; omega))
        (fun v => by rw [aevalInProof_81]; exact_mod_cast node v.2) (by omega)
    fun v => ⟨(iteratedPreimage v).1.valuationStrictBound _, TransIsBigOCeilLtAddOneTheory.mapTopMapBot (iteratedPreimage v).2.1 _⟩
  have hSumEqBy : ∑ v, A.D (G v • p v) ≤ k * A.D y := by
    refine (Finset.sum_le_sum fun v _ =>
        (A.actNatAbsEq (G v) (iteratedPreimage v).1).trans_le (iteratedPreimage v).2.2).trans_eq ?_
    rw [← Finset.sum_mul, minEqQ, algebraMapIdentity_6]
  have ne : ∀ v, s ≠ N v * ((q : ℕ) ^ m : ℕ) :=
      fun v => castInProof_17 (pow_pos q.2.pos m) (inlInr_2 v) (by exact_mod_cast lo)
  have primeWittVector := mul_le_mul_of_nonneg_left obj.2.2 (Nat.cast_nonneg (α := ℝ) k)
  have good := M.and rep (isUnitIdentity_3 algebraMapGt house hN un C q.2.pos qx (hSumEqBy.trans primeWittVector)
      (by linarith) ne fun v =>
    (MvPolynomialAlgebraicNumbers_2 v).trans (Real.exp_le_exp.2 hY))
  obtain ⟨hElimFin, hElimFin_2⟩ := hN.elimInProof_3.1.fin C s _ ne (pow_pos q.2.pos m)
  have close' : ∀ v, dist (G v • p v) (ncardCard v • G v • y) ≤ 2 := fun v => by
    rw [show (ncardCard v • G v • y : A.M.F) =
        G v • ncardCard v • y from (A.toMassActSubmoduleSystemChainData.subgroupEquivNatAbsEq _ _ _).symm, _root_.dist_smul]
    exact close v
  have onePointInfinite : ∀ P ∈ L.S.W, L.S.MatrixConditionZModCondition P Z w (cardIffValuationIdentity o) y (c * L.ε) (100 * L.π) → ∀ E,
      ZModCondition ((P.1 : ℕ) ^ n) Z E (90 * L.π) →
      (Function.Injective fun v => (N v : ZMod P.1)) ∧ (∀ v, dist (A.resInProof P (G v • y))
        (L.S.mvPolynomialEqAeval (matrixInProof_31 top bot (fun _ => (N v : A.idealMvPowerSeries) * ((q : ℕ) ^ m : ℕ)) w) (cardIffValuationIdentity o) P E) ≤
            c * L.ε) ∧
      ∀ v, dist (A.resInProof P (G v • p v)) (ncardCard v • A.resInProof P (G v • y)) ≤ 2 := fun P hP h E hE => by
    refine ⟨aevalInProof_81 ▸ injectiveGtZMod_2 ?_, fun v => ?_, fun v => ?_⟩
    · have := hN.low.2.2.2.trans_le (L.S.hP P hP).1
      have := un.weight.2.2.1
      omega
    · have := (label P hP h _ (MvPolynomialAlgebraicNumbers_2 v)).2 E ⟨hE.1, hE.2.trans (by linarith)⟩
      rw [Int.cast_mul, Int.cast_natCast] at this
      rw [hG]
      exact this
    · rw [← SubmoduleMaskElimMaskData.resIdentity]
      exact ((SubmoduleMaskElimMaskData.distBound_3 P).dist_le_mul _ _).trans
          (by rw [NNReal.coe_one, one_mul]; exact close' v)
  have hTopGtPow : L.S.SubmoduleFinrankBoundCondition Z (matrixInProof_31 top bot (fun _ => s) w) ((k : ℝ≥0) • cardIffValuationIdentity o)
      (arithmeticAllDegreesForm_2 C s ((q : ℕ) ^ m))
      ((k : ℝ≥0) * (c * L.ε + L.ε / 2)) (90 * L.π) (c * L.μ₁ + L.μ₁) :=
    M.mono good le_rfl fun P hP ⟨h, t, unit, ht, nodes, hx⟩ => ⟨frames P hP h.1 s, fun E hE => by
      obtain ⟨inj, l₁, l₂⟩ := onePointInfinite P hP h E hE
      have := distLeAdd_22 l₁ l₂ hx inj
          (((finsuppEqAdd L.S P w E top bot o hP h.1 hE.1 ackGt_2 logBound.order).fibre K _ N ncardCard s t
        unit ht inj nodes (if_pos (by simp)) (if_pos (by simp)) fun v => by
          unfold ncardCard; split_ifs <;> norm_num).trans
        (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hTopIdentity_18.trans submoduleInProof_160) zero_le_two)))
      rw [hNcardCardEqNNReal, ← algebraMapIdentity_6] at this
      rw [SubReadSurjReadData.mvPolynomialEqAeval, (L.S.cont P hP).matrixNeZero.smul E _ k _ hE.1 (frames P hP h.1 s), NNReal.coe_natCast]
      exact this.trans (by linarith [un.placeForm.2.2])⟩
  obtain ⟨P, hP, ⟨⟨h, t, unit, ht, nodes, hx⟩, h'⟩, us⟩ := M.cardInProof_4 (M.and (M.and good coeffEqAeval)
    (M.unit s (2 * L.J) sne ((house s 0).2.1.trans (by linarith)))) (by linarith)
  obtain ⟨E, hE⟩ := evalEqZero_3 (90 * L.π) (by linarith) P hP
  have hEImpl : ZModCondition ((P.1 : ℕ) ^ n) Z E (100 * L.π) := ⟨hE.1, hE.2.trans (by linarith)⟩
  obtain ⟨inj, l₁, l₂⟩ := onePointInfinite P hP h E hE
  have bGt := finsuppEqAdd L.S P w E top bot o hP h.1 hE.1 ackGt_2 logBound.order
  have hr := fun t => ((point L.S P _ E hP (frames P hP h.1 t) hE.1).metric (cardIffValuationIdentity o) (cardIffValuationIdentity o)).2
  have hm : ArithmeticProofFramework.totalRank (A.M.Sub Unit) = 1 := A.eNNRealLeMetric
  have existsMatrixFull : ∀ (a : subgroupEquiv) (x : A.M.F), radius (a • x) = radius x := fun a x =>
    (pow_left_inj₀ (valueNonneg _) (valueNonneg _) two_ne_zero).1
        (by rw [← matrixEqPow, ← matrixEqPow]; exact A.toMassActSubmoduleSystemChainData.matrixIdentity_34 a x x)
  have lower := powLeMul_20 (fun v => (l₁ v).trans (show _ ≤ L.U * L.ε by linarith)) l₂ hx
      mulMemOfReal tendstoGtAtTop small
    (fun v => (SubmoduleMaskElimMaskData.resIdentity_3 P _).trans (existsMatrixFull _ y)) (fun v => (hr _).1) (hr s).1 (hr s).2.1
    (bGt.aevalEqAlgebraMap _ _ N _ s t unit ht inj nodes)
  rw [← resIdentity_6, SubmoduleMaskElimMaskData.resIdentity_3] at lower
  have upper : radius (arithmeticAllDegreesForm_2 C s ((q : ℕ) ^ m)).shiftByNegFirstMoment ≤ k * (valuationLtOne L.S (cardIffValuationIdentity o) 0 + L.U * L.ε) := by
    have d := distLeAdd_22 l₁ l₂ hx inj
        ((bGt.fibre K _ N ncardCard s t unit ht inj nodes (if_pos (by simp))
      (if_pos (by simp)) fun v => by unfold ncardCard; split_ifs <;> norm_num).trans
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hTopIdentity_18.trans submoduleInProof_160) zero_le_two)))
    have triImpl : radius (A.resInProof P (arithmeticAllDegreesForm_2 C s ((q : ℕ) ^ m))) ≤ _ + RadialMetricAction.radius
        ((∑ v : Fin (K + 2), ncardCard v) •
      L.S.mvPolynomialEqAeval (matrixInProof_31 top bot (fun _ => s) w) (cardIffValuationIdentity o) P E) := dist_triangle _ _ 0
    rw [SubmoduleMaskElimMaskData.resIdentity_3, valuationIdentity_3, (hr s).1] at triImpl
    rw [hNcardCardEqNNReal, ← algebraMapIdentity_6] at d
    rw [hNcardCardEqNNReal, NNReal.coe_natCast] at triImpl
    linarith [L2Filtration.rBound_2 hm (arithmeticAllDegreesForm_2 C s ((q : ℕ) ^ m)), un.placeForm.2.2,
      mul_le_mul_of_nonneg_left (show c * L.ε + L.ε / 2 ≤ L.U * L.ε by linarith)
          (Nat.cast_nonneg (α := ℝ) k)]
  have sumBound_17 : ∑ v, radius (G v • p v).shiftByNegFirstMoment ≤ (2 + K / 2) * radius y + 2 * (K + 2) := by
    refine (Finset.sum_le_sum (g := fun v : Fin (K + 2) => (ncardCard v : ℝ) * radius y + 2) fun v _ =>
        ?_).trans_eq ?_
    · have triImpl : radius (p v) ≤ _ + RadialMetricAction.radius (ncardCard v • y) := dist_triangle (p v) (ncardCard v • y) 0
      rw [valuationIdentity_3] at triImpl
      linarith [L2Filtration.rBound_2 hm (G v • p v), existsMatrixFull (G v) (p v), close v]
    · rw [Finset.sum_add_distrib, ← Finset.sum_mul, minEqQ]
      simp
      ring
  have prod := matrixBound_66 P (e := L.U * L.ε) ((h.2 E hEImpl).trans (by linarith))
      ((h'.2 E hEImpl).trans (by linarith))
    ((point L.S P _ E hP h.1 hE.1).metric (cardIffValuationIdentity o) (cardIffValuationIdentity o)).2.2.1
  have hBGtIdentity_9 := bGt.gram s us
  simp only [show matrixInProof_31 top bot (fun _ => (0 : A.idealMvPowerSeries)) w = w by funext α l; simp [matrixInProof_31]] at hBGtIdentity_9
  rw [hBGtIdentity_9, (hr s).1] at prod
  obtain ⟨hSmall_9, hSmall_8⟩ := un.small
  have μ₀ : 0 ≤ univFilter_9 top o * L.S.κ := mul_nonneg (Nat.cast_nonneg _) mvPolynomialInProof
  generalize univFilter_9 top o * L.S.κ = μ at *
  generalize valuationLtOne L.S (cardIffValuationIdentity o) 0 = r at hTopIdentity_18 small hSmallNorm hkjInProof multiplicityLeMul tendstoGtAtTop ny lower upper prod
  have e1 : 0 ≤ L.U * L.ε := by linarith
  have re := mul_le_mul_of_nonneg_right (show r ≤ L.U * L.S.lam by linarith) e1
  have hMulLeMulOfNonnegRightIdentity_15 := mul_le_mul_of_nonneg_right (show radius y.shiftByNegFirstMoment ≤ L.U * L.S.lam by linarith [ny.2]) e1
  have p₁ : 0 ≤ (L.S.lam : ℝ) ^ 2 / (L.U : ℝ) ^ 3 := by positivity
  have p₂ : 0 ≤ K * (L.U * L.ε) ^ 2 := by positivity
  have p₃ := mul_nonneg tendstoGtAtTop.le e1
  have mvPolynomialInProof_4 := mulBoundInProof_15 (S := ∑ v, radius (G v • p v).shiftByNegFirstMoment)
      (G := μ + K * (L.U * L.ε) ^ 2 + r * (5 * (L.U * L.ε)))
    (lam := 2 * r) (κ₁ := μ + (L.S.lam : ℝ) ^ 2 / L.U / 10) (valueNonneg _) (Nat.cast_nonneg k) e1
        (by linarith) (by linarith)
    upper (by linarith [mul_le_mul_of_nonneg_right sumBound_17 tendstoGtAtTop.le, mul_le_mul_of_nonneg_left hSmall_8 tendstoGtAtTop.le])
        (by linarith)
    (by linarith) (by linarith)
  have law := fun (x : A.M.F) R f l => (hN.elimInProof_3.1.mvPolynomialInProof_4 C q m R s x f l
      (by have := un.weight.2.2.1; omega) inlInr_2
    isRelPrimeBind.pow_right lo).trans (show _ ≤ _ +
        (m * Real.log (q : ℕ) * (k * (μ + (L.S.lam : ℝ) ^ 2 / L.U / 10)) + L.h) by
      rw [add_assoc, add_assoc]
      exact add_le_add le_rfl (add_le_add (mul_le_mul_of_nonneg_left mvPolynomialInProof_4 hLogEqMulNonneg_9) errs))
  have k1Impl : (1 : ℝ) ≤ k := by linarith
  have hMap := mul_le_mul_of_nonneg_right k1Impl h0
  have hSubmoduleConditionEqBy : L.S.SubmoduleCondition (arithmeticAllDegreesForm_2 C s ((q : ℕ) ^ m)) := by
    have flat := law (((0 : ℕ) : ℝ≥0) • y) _ (fin.smul _) (lab.smul 0)
    simp only [SubmoduleMaskElimMaskData.logInProof_2, Nat.cast_zero, RadialMetricAction.valueEqZero_3, GeometryPlace.integralIdentityEq, GeometryPlace.valueEqZero_16, mul_zero,
        sub_zero] at flat
    refine low ⟨hElimFin, hElimFin_2, flat⟩ le_rfl ?_
    have a := mul_le_mul_of_nonneg_left ((mul_le_mul mvPolynomialInProof_5
        (show μ + (L.S.lam : ℝ) ^ 2 / L.U / 10 ≤ 2 * r ^ 2 by linarith)
      (by linarith) (by linarith)).trans multiplicityLeMul) (Nat.cast_nonneg (α := ℝ) k)
    linarith [mul_le_mul_of_nonneg_left ArithmeticActionSpanBoundCondition (Nat.cast_nonneg (α := ℝ) k),
      mul_le_mul_of_nonneg_left hT (Nat.cast_nonneg (α := ℝ) k)]
  have hLowIdentity_6 : L.S.SubmoduleCondition ((k : ℝ≥0) • y') :=
      low ⟨obj'.1.smul _, obj'.2.1.smul k, le_rfl⟩ un.weight.2.1 (by
    rw [← A.natAbsIdentity_5 _ 0, A.natAbsEqMul_2, NNReal.coe_natCast]
    exact mul_le_mul_of_nonneg_left obj'.2.2 (Nat.cast_nonneg _))
  have matrixInProof_15 := (abs_le.1 (metric L.S Z _ _ _ _ _ _ _ _ _ _ (evalEqZero_3 _ (by linarith)) hSubmoduleConditionEqBy hLowIdentity_6 hTopGtPow
      (M.mono coeffEqAeval le_rfl
    fun P hP h => (move L.S P Z _ _ y' _ _ hP
        ⟨h.1, fun E hE => h.2 E ⟨hE.1, hE.2.trans (by linarith)⟩⟩).smul k)
    (by linarith)).1).2
  rw [(gram L.S _ 0).2.2, sub_zero, NNReal.coe_natCast] at matrixInProof_15
  have total := liouvilleInProof_31 q y y' _ _ G ncardCard m _ _ (5 * (L.U * L.ε)) 2 _
      (law ((m : ℝ≥0) • y) _ (fin.smul _) (lab.smul m)) rfl
    close' (fun v => by rw [hG, aevalInProof_81, Nat.cast_pow]; exact isOpenMemTarget v (mulEqCard v)) (by
      rw [hNcardCardEqNNReal, NNReal.coe_natCast]
      have a := mul_le_mul_of_nonneg_left
          (show c * L.ε + L.ε / 2 + (c * L.ε + L.ε / 2 + L.ε / 2) + 1 ≤ 5 * (L.U * L.ε) by
        linarith) (Nat.cast_nonneg (α := ℝ) k)
      linarith [hN.low.2.2.1]) algebraMapPrimrecSucc
  rw [hNcardCardEqNNReal, NNReal.coe_natCast, Fintype.card_fin] at total
  have bracket : k * (conePairing y.shiftByNegFirstMoment y'.shiftByNegFirstMoment + (L.S.lam : ℝ) ^ 2 / (L.U : ℝ) ^ 3 - radius y.shiftByNegFirstMoment ^ 2 + 2 *
      (5 * (L.U * L.ε)) * radius y.shiftByNegFirstMoment) +
      (K + 2 : ℕ) * 2 * radius y.shiftByNegFirstMoment ≤ k * (-μ + (L.S.lam : ℝ) ^ 2 / L.U / 10) := by
    have sq' := pow_le_pow_left₀ (show 0 ≤ r - L.U * L.ε by linarith)
        (show _ ≤ radius y.shiftByNegFirstMoment by linarith [ny.1]) 2
    have a : ((K + 2 : ℕ) : ℝ) * 2 * radius y.shiftByNegFirstMoment ≤ k * (radius y.shiftByNegFirstMoment * (L.U * L.ε)) := by
      refine (mul_le_mul_of_nonneg_right (show _ ≤ L.U * L.ε by push_cast; linarith)
          (valueNonneg _)).trans ?_
      exact (mul_comm _ _).trans_le (le_mul_of_one_le_left (mul_nonneg (valueNonneg _) e1) k1Impl)
    refine (add_le_add le_rfl a).trans ((mul_add _ _ _).symm.trans_le
        (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)))
    linarith [sq_nonneg (L.U * L.ε)]
  have height : A.D (arithmeticAllDegreesForm_2 C s ((q : ℕ) ^ m)) ≤
      (k : ℝ≥0) * (L.S.κ * D + (c + 1 : ℕ) * L.logInProof + (c + 1 : ℕ) * L.h) := by
    have a := mul_le_mul_of_nonneg_left bracket hLogEqMulNonneg_9
    have b := mul_le_mul_of_nonneg_right mvPolynomialInProof_5 (show 0 ≤ k * ((L.S.lam : ℝ) ^ 2 / L.U) by positivity)
    have e : k * L.logInProof = L.J * (k * ((L.S.lam : ℝ) ^ 2 / L.U)) := by rw [LiftData.logInProof]; ring
    push_cast
    linarith [mul_le_mul_of_nonneg_left hD (Nat.cast_nonneg (α := ℝ) k),
        mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hBelowErrs]
  obtain ⟨x, hFinishOnePos, hFinishOnePos_2⟩ := finish L hN Z Z id _ _ (cardIffValuationIdentity o) _ 1 k _ _ _
      (by exact_mod_cast one_pos.trans_le k1Impl) hElimFin height
    hTopGtPow (evalEqZero_3 _ le_rfl) hElimGt.1 statement_eq_proof_type shiftGt_2 card (weights.trans hSumEqCastLe)
  refine ⟨x, hFinishOnePos, ?_⟩
  rwa [show c * L.ε + L.ε / 2 + L.ε / 2 = ((c + 1 : ℕ) : ℝ) * L.ε by push_cast; ring,
    show c * L.μ₁ + L.μ₁ = ((c + 1 : ℕ) : ℝ) * L.μ₁ by push_cast; ring] at hFinishOnePos_2

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
