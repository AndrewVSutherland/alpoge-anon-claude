module
public import P.Framework.SubmoduleSystems.L2Filtrations.IsGLBPairIsLUBPair
import P.Framework.SubmoduleSystems.L2Filtrations.AEqTop

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
namespace BinaryForms
namespace BiSupAddNonemptyIoiTheory
open RealValuedLattice submonoidEnd_2
variable {K : Type} [Field K] {Λ : Frobenius K} {M : FiniteMassSubmoduleSystem.{0} K}

theorem addEqMul_6 (Λ : Frobenius K) (f : ℕ) : Λ.Q (f + 1) = Λ.q * Λ.Q f := by
  rw [Frobenius.Q, Frobenius.Q, pow_succ', Nat.cast_mul]

theorem starPosLt (Λ : Frobenius K) (f : ℕ) : (0 : ℝ) < Λ.Q f := NNReal.coe_pos.2 (Λ.starPos f)

theorem matrixNeZero_4 (s : OnePoint K) : (toZeroMatrix s).det ≠ 0 := by
  rw [matrixEqOne_2]; exact one_ne_zero

theorem pullIdentity_6 (𝔟 : SaturatedFamily M) (f : ℕ) : (𝔟.pull Λ).degree / Λ.Q (f + 1) = 𝔟.degree / Λ.Q f := by
  have hq : (0 : ℝ) < Λ.q := Nat.cast_pos.2 Λ.q_pos
  rw [(𝔟.pullIdentity_2 Λ).2.2, addEqMul_6, NNReal.coe_mul, NNReal.coe_natCast, mul_div_mul_left _ _ hq.ne']

theorem pullIdentity_7 (𝔟 : SaturatedFamily M) (f : ℕ) (s : OnePoint K) (z : M.F) :
    (𝔟.pull Λ).submonoidEndSupportMonomial Λ (f + 1) s z = 𝔟.submonoidEndSupportMonomial Λ f s z := by
  have hq : (0 : ℝ) < Λ.q := Nat.cast_pos.2 Λ.q_pos
  rw [SaturatedFamily.submonoidEndSupportMonomial, SaturatedFamily.submonoidEndSupportMonomial, addEqMul_6, mul_smul, SaturatedFamily.pullEqMul, Λ.addIdentity_84, NNReal.coe_mul,
    NNReal.coe_natCast, mul_div_mul_left _ _ hq.ne']

variable [Infinite K]

omit [Infinite K] in
private theorem eNNRealEqAdd {a b : ℝ≥0∞} (ha : a ≠ ∞) (hb : b ≠ ∞) :
    ENNReal.ofReal (a.toReal + b.toReal) = a + b := by
  rw [ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal ha,
    ENNReal.ofReal_toReal hb]

theorem exists_liftImpl {f g : ℕ} {𝔟 : SaturatedFamily M} (h : 𝔟.HasFiniteDegree) (hfg : f ≤ g) : ∃ 𝔠 hc, gen Λ g 𝔠 hc = gen Λ f 𝔟 h ∧
    𝔠.degree / Λ.Q g = 𝔟.degree / Λ.Q f ∧ ∀ s z, 𝔠.submonoidEndSupportMonomial Λ g s z = 𝔟.submonoidEndSupportMonomial Λ f s z := by
  induction g, hfg using Nat.le_induction with
  | base => exact ⟨𝔟, h, rfl, rfl, fun _ _ => rfl⟩
  | succ g _ ih =>
    obtain ⟨𝔠, hc, e, d, c⟩ := ih
    exact ⟨𝔠.pull Λ, (𝔠.pullIdentity_2 Λ).2.1.2 hc, (subfieldEqAlgebraMap g hc).trans e, (pullIdentity_6 𝔠 g).trans d,
      fun s z => (pullIdentity_7 𝔠 g s z).trans (c s z)⟩

theorem genIff {x : submonoidEnd_2 Λ M} {f : ℕ} {𝔟 : SaturatedFamily M} (h : 𝔟.HasFiniteDegree) {ε : ℝ} :
    CondSuccCondition Λ x.1 f 𝔟 ε ↔ rankDistance x (gen Λ f 𝔟 h) ≤ ε := by
  rw [submonoidEnd_2.iffSubBoundMonotone]; exact and_iff_right h

theorem genIdentity_6 (S : M.Sub Unit) : coeffEqSupport Λ S = gen Λ 0 (SaturatedFamily.const S) (SaturatedFamily.constEqZero S).1 :=
    submonoidEnd_2.ext fun _ => (SaturatedFamily.constEqS S _).symm

def eNNRealOfReal_3 (x : submonoidEnd_2 Λ M) (ε : ℝ) : ℝ≥0∞ :=
  ⨅ (f : ℕ) (𝔟 : SaturatedFamily M) (_ : CondSuccCondition Λ x.1 f 𝔟 ε), ENNReal.ofReal (𝔟.degree / Λ.Q f)

omit [Infinite K] in
theorem adjoinEqPow (x : submonoidEnd_2 Λ M) : ringHomEqSupport x = ⨆ ε ∈ Set.Ioi (0 : ℝ), eNNRealOfReal_3 x ε := rfl

theorem eNNRealBound_31 {x : submonoidEnd_2 Λ M} {f : ℕ} {𝔟 : SaturatedFamily M} {h : 𝔟.HasFiniteDegree} {ε : ℝ} (isOpenMemTarget : rankDistance x (gen Λ f 𝔟 h) ≤ ε) :
    eNNRealOfReal_3 x ε ≤ ENNReal.ofReal (𝔟.degree / Λ.Q f) := by
  unfold eNNRealOfReal_3; exact iInf₂_le_of_le f 𝔟 (iInf_le_of_le ((genIff h).2 isOpenMemTarget) le_rfl)

theorem genLeENNReal (f : ℕ) (𝔟 : SaturatedFamily M) (h : 𝔟.HasFiniteDegree) : ringHomEqSupport (gen Λ f 𝔟 h) ≤ ENNReal.ofReal (𝔟.degree / Λ.Q f) := by
  rw [adjoinEqPow]; exact iSup₂_le fun ε hε => eNNRealBound_31 ((valueEqZero_30 _).le.trans (le_of_lt hε))

theorem genEqAeval (x : submonoidEnd_2 Λ M) (hx : ringHomEqSupport x ≠ ∞) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ g in atTop,
    ∃ 𝔠 hc, rankDistance x (gen Λ g 𝔠 hc) ≤ ε ∧ 𝔠.degree / Λ.Q g ≤ (ringHomEqSupport x).toReal + ε := by
  have le : eNNRealOfReal_3 x ε ≤ ringHomEqSupport x := by rw [adjoinEqPow]; exact le_iSup₂_of_le ε hε le_rfl
  have lt : eNNRealOfReal_3 x ε < ENNReal.ofReal ((ringHomEqSupport x).toReal + ε) := by
    rw [ENNReal.ofReal_add ENNReal.toReal_nonneg hε.le, ENNReal.ofReal_toReal hx]
    exact le.trans_lt (ENNReal.lt_add_right hx (ENNReal.ofReal_pos.2 hε).ne')
  simp only [eNNRealOfReal_3, iInf_lt_iff] at lt
  obtain ⟨f, 𝔟, n, lt⟩ := lt
  filter_upwards [eventually_ge_atTop f] with g hg
  obtain ⟨𝔠, hc, e, d, -⟩ := exists_liftImpl n.1 hg
  refine ⟨𝔠, hc, ?_, ?_⟩
  · rw [e]; exact (genIff n.1).1 n
  · rw [d]
    exact ((ENNReal.ofReal_lt_ofReal_iff
      (add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg hε)).1 lt).le

theorem eNNRealBound_23 {x : submonoidEnd_2 Λ M} {c : ℝ}
    (h : ∀ ε > 0, ∃ f 𝔟 hb, rankDistance x (gen Λ f 𝔟 hb) ≤ ε ∧ 𝔟.degree / Λ.Q f ≤ c + ε) : ringHomEqSupport x ≤ ENNReal.ofReal c := by
  rw [adjoinEqPow]
  refine iSup₂_le fun ε hε => ENNReal.le_of_forall_pos_le_add fun δ hδ _ => ?_
  obtain ⟨f, 𝔟, hb, n, d⟩ := h (min ε δ) (lt_min hε (NNReal.coe_pos.2 hδ))
  calc eNNRealOfReal_3 x ε ≤ ENNReal.ofReal (𝔟.degree / Λ.Q f) := eNNRealBound_31 (n.trans (min_le_left _ _))
  _ ≤ ENNReal.ofReal (c + δ) := ENNReal.ofReal_le_ofReal (by linarith [min_le_right ε (δ : ℝ)])
  _ ≤ _ := ENNReal.ofReal_add_le.trans_eq (by rw [ENNReal.ofReal_coe_nnreal])

theorem cBound_2 (x : ℕ → submonoidEnd_2 Λ M) (y : submonoidEnd_2 Λ M) (c : ℝ≥0∞) (h : Tendsto (fun i => rankDistance (x i) y) atTop (𝓝 0))
    (hc : ∀ i, ringHomEqSupport (x i) ≤ c) : ringHomEqSupport y ≤ c := by
  rcases eq_or_ne c ∞ with rfl | hc'
  · exact le_top
  rw [← ENNReal.ofReal_toReal hc']
  refine eNNRealBound_23 fun ε hε => ?_
  obtain ⟨i, hi⟩ := (h.eventually (gt_mem_nhds (half_pos hε))).exists
  obtain ⟨f, 𝔟, hb, n, d⟩ :=
    (genEqAeval (x i) (ne_top_of_le_ne_top hc' (hc i)) (half_pos hε)).exists
  refine ⟨f, 𝔟, hb, ?_, d.trans ?_⟩
  · linarith [relBound_4 y (x i) (gen Λ f 𝔟 hb), supCommInfCommEq y (x i)]
  · linarith [ENNReal.toReal_mono hc' (hc i)]

theorem eNNRealBound_25 {u v : submonoidEnd_2 Λ M} {r c : ℝ} (hr : 0 ≤ r)
    (h : ∀ ε > 0, ∃ f 𝔞 𝔟 ha hb, rankDistance u (gen Λ f 𝔞 ha) ≤ ε ∧ rankDistance v (gen Λ f 𝔟 hb) ≤ ε ∧
      𝔞.degree / Λ.Q f + 𝔟.degree / Λ.Q f + r ≤ c + ε) : ringHomEqSupport u + ringHomEqSupport v + ENNReal.ofReal r ≤ ENNReal.ofReal c := by
  have key : ∀ ε ∈ Set.Ioi (0 : ℝ), ∀ δ ∈ Set.Ioi (0 : ℝ),
      eNNRealOfReal_3 u ε + ENNReal.ofReal r + eNNRealOfReal_3 v δ ≤ ENNReal.ofReal c := by
    intro ε hε δ hδ
    refine ENNReal.le_of_forall_pos_le_add fun η hη _ => ?_
    obtain ⟨f, 𝔞, 𝔟, ha, hb, nu, normedFieldEqNorm, d⟩ := h _ (lt_min (lt_min hε hδ) (NNReal.coe_pos.2 hη))
    have a0 := div_nonneg 𝔞.valueNonneg_33 (starPosLt Λ f).le
    have b0Impl := div_nonneg 𝔟.valueNonneg_33 (starPosLt Λ f).le
    calc _ ≤ ENNReal.ofReal (𝔞.degree / Λ.Q f) + ENNReal.ofReal r +
            ENNReal.ofReal (𝔟.degree / Λ.Q f) := by
          gcongr
          exacts [eNNRealBound_31 (nu.trans ((min_le_left _ _).trans (min_le_left _ _))),
            eNNRealBound_31 (normedFieldEqNorm.trans ((min_le_left _ _).trans (min_le_right _ _)))]
    _ = ENNReal.ofReal (𝔞.degree / Λ.Q f + 𝔟.degree / Λ.Q f + r) := by
          rw [← ENNReal.ofReal_add a0 hr, ← ENNReal.ofReal_add (add_nonneg a0 hr) b0Impl,
            add_right_comm]
    _ ≤ ENNReal.ofReal (c + η) :=
        ENNReal.ofReal_le_ofReal (d.trans (by linarith [min_le_right (min ε δ) (η : ℝ)]))
    _ ≤ _ := ENNReal.ofReal_add_le.trans_eq (by rw [ENNReal.ofReal_coe_nnreal])
  rw [adjoinEqPow, adjoinEqPow, add_right_comm, ENNReal.biSup_add Set.nonempty_Ioi]
  exact ENNReal.biSup_add_biSup_le Set.nonempty_Ioi Set.nonempty_Ioi key

theorem genBound_7 {x y : submonoidEnd_2 Λ M} {f : ℕ} {𝔞 𝔟 : SaturatedFamily M} {ha : 𝔞.HasFiniteDegree} {hb : 𝔟.HasFiniteDegree} {η : ℝ}
    (casesZero : rankDistance x (gen Λ f 𝔞 ha) ≤ η) (ny : rankDistance y (gen Λ f 𝔟 hb) ≤ η) :
    rankDistance (x ⊔ y) (gen Λ f _ (ha.algebraicIndependentAlgebraic hb)) ≤ 2 * η ∧ rankDistance (x ⊓ y) (gen Λ f _ (ha.degreeOfLeN hb)) ≤ 2 * η := by
  rw [genIdentity_8 f ha hb, genIdentity_2 f ha hb]
  have h1 : rankDistance (x ⊔ y) (gen Λ f 𝔞 ha ⊔ gen Λ f 𝔟 hb) + rankDistance (x ⊓ y) (gen Λ f 𝔞 ha ⊓ gen Λ f 𝔟 hb) ≤
      rankDistance x (gen Λ f 𝔞 ha) + rankDistance y (gen Λ f 𝔟 hb) := addBound_35 _ _ _ _
  have h2 : rankDistance x (gen Λ f 𝔞 ha) + rankDistance y (gen Λ f 𝔟 hb) ≤ 2 * η := by
    rw [two_mul]; exact add_le_add casesZero ny
  exact ⟨(le_add_of_nonneg_right (valueNonneg_8 _ _)).trans (h1.trans h2),
    (le_add_of_nonneg_left (valueNonneg_8 _ _)).trans (h1.trans h2)⟩

theorem addBound_63 (x y : submonoidEnd_2 Λ M) : ringHomEqSupport (x ⊔ y) + ringHomEqSupport (x ⊓ y) ≤ ringHomEqSupport x + ringHomEqSupport y := by
  rcases eq_or_ne (ringHomEqSupport x) ∞ with hx | hx; · simp [hx]
  rcases eq_or_ne (ringHomEqSupport y) ∞ with hy | hy; · simp [hy]
  suffices H : ringHomEqSupport (x ⊔ y) + ringHomEqSupport (x ⊓ y) + ENNReal.ofReal 0 ≤
      ENNReal.ofReal ((ringHomEqSupport x).toReal + (ringHomEqSupport y).toReal) by
    rwa [ENNReal.ofReal_zero, add_zero, eNNRealEqAdd hx hy] at H
  refine eNNRealBound_25 le_rfl fun ε hε => ?_
  obtain ⟨f, ⟨𝔞, ha, sumLeMul, uniformPointsSucc⟩, 𝔟, hb, nb, dbImpl⟩ :=
    ((genEqAeval x hx (half_pos hε)).and (genEqAeval y hy (half_pos hε))).exists
  have hd : (𝔞.algebraicIndependentAlgebraic 𝔟).degree + (𝔞.degreeOfLeN 𝔟).degree ≤ 𝔞.degree + 𝔟.degree := by simpa using SaturatedFamily.drop ha hb ∅
  have h1 := div_le_div_of_nonneg_right hd (starPosLt Λ f).le
  rw [add_div, add_div] at h1
  refine ⟨f, _, _, ha.algebraicIndependentAlgebraic hb, ha.degreeOfLeN hb, ?_, ?_, by linarith⟩
  · linarith [(genBound_7 sumLeMul nb).1]
  · linarith [(genBound_7 sumLeMul nb).2]

theorem monoMapInfLeLe (x y : submonoidEnd_2 Λ M) (s : OnePoint K) : val (x ⊓ y) ≤ val (x.1 s ⊓ y.1 s) := by
  rw [← aevalEqEval_2 s (x ⊓ y)]
  exact strictMonotoneLe (le_inf ((inf_le_left : x ⊓ y ≤ x) s) ((inf_le_right : x ⊓ y ≤ y) s))

theorem drop (x y : submonoidEnd_2 (Frobenius.ackMembership K) M) (T : Finset (OnePoint K)) :
    ringHomEqSupport (x ⊔ y) + ringHomEqSupport (x ⊓ y) + ∑ s ∈ T, ENNReal.ofReal (val (x.1 s ⊓ y.1 s) - val (x ⊓ y)) ≤ ringHomEqSupport x + ringHomEqSupport y := by
  rcases eq_or_ne (ringHomEqSupport x) ∞ with hx | hx; · simp [hx]
  rcases eq_or_ne (ringHomEqSupport y) ∞ with hy | hy; · simp [hy]
  have tendstoGtAtTop : ∀ s ∈ T, 0 ≤ val (x.1 s ⊓ y.1 s) - val (x ⊓ y) :=
    fun s _ => sub_nonneg.2 (monoMapInfLeLe x y s)
  rw [← ENNReal.ofReal_sum_of_nonneg tendstoGtAtTop, ← eNNRealEqAdd hx hy]
  refine eNNRealBound_25 (Finset.sum_nonneg tendstoGtAtTop) fun ε hε => ?_
  have hε' : (4 * (T.card : ℝ) + 2) * (ε / (4 * T.card + 2)) = ε :=
    mul_div_cancel₀ _ (by positivity)
  set δ := ε / (4 * (T.card : ℝ) + 2)
  have hδ : 0 < δ := by positivity
  have h2 : 2 * δ ≤ ε := by nlinarith [(Nat.cast_nonneg T.card : (0 : ℝ) ≤ T.card)]
  obtain ⟨f, ⟨𝔞, ha, sumLeMul, uniformPointsSucc⟩, 𝔟, hb, nb, dbImpl⟩ :=
    ((genEqAeval x hx hδ).and (genEqAeval y hy hδ)).exists
  have hj := genBound_7 sumLeMul nb
  have hs : ∀ s ∈ T, val (x.1 s ⊓ y.1 s) - val (x ⊓ y) ≤
      (FiniteMassSubmoduleSystem.rank (𝔞.fiber (homogeneousCoords s) ⊓ 𝔟.fiber (homogeneousCoords s)) - (𝔞.degreeOfLeN 𝔟).rank) + 4 * δ := by
    intro s _
    have e1 := (submonoidEnd_2.iffSubBoundMonotone _ _ _).1 sumLeMul s
    have e2 := (submonoidEnd_2.iffSubBoundMonotone _ _ _).1 nb s
    change rankDistance (x.1 s) (𝔞.fiber (homogeneousCoords ((Frobenius.ackMembership K).down f s))) ≤ δ at e1
    change rankDistance (y.1 s) (𝔟.fiber (homogeneousCoords ((Frobenius.ackMembership K).down f s))) ≤ δ at e2
    rw [Frobenius.ackMembershipEqS] at e1 e2
    have e3Impl := addBound_35 (x.1 s) (𝔞.fiber (homogeneousCoords s)) (y.1 s) (𝔟.fiber (homogeneousCoords s))
    have e4 := abs_le.1 (subBound (x.1 s ⊓ y.1 s) (𝔞.fiber (homogeneousCoords s) ⊓ 𝔟.fiber (homogeneousCoords s)))
    have e5 := abs_le.1 (subBound (x ⊓ y) (gen (Frobenius.ackMembership K) f _ (ha.degreeOfLeN hb)))
    have e6 := valueNonneg_8 (x.1 s ⊔ y.1 s) (𝔞.fiber (homogeneousCoords s) ⊔ 𝔟.fiber (homogeneousCoords s))
    rw [genIdentity_7] at e5
    change _ ≤ val (𝔞.fiber (homogeneousCoords s) ⊓ 𝔟.fiber (homogeneousCoords s)) - _ + _
    linarith [hj.2]
  have hsum := Finset.sum_le_sum hs
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hsum
  have hd := SaturatedFamily.drop ha hb T
  simp only [Frobenius.ackMembershipEqOne, NNReal.coe_one, div_one] at uniformPointsSucc dbImpl ⊢
  exact ⟨f, _, _, ha.algebraicIndependentAlgebraic hb, ha.degreeOfLeN hb, hj.1.trans h2, hj.2.trans h2, by linarith⟩

end BiSupAddNonemptyIoiTheory
end BinaryForms
end ArithmeticProofFramework
