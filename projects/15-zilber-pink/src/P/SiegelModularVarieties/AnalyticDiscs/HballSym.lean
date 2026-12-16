import P.SiegelModularVarieties.AnalyticDiscs.LamPowBound
import P.SiegelModularVarieties.AnalyticDiscs.AddBoundCard
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.ThetaGaloisOrbits.ExpLieCondition
open Matrix Complex SiegelModularVarieties Filter Topology Metric
open SiegelModularVarieties.SequenceOfBlowupsCondition (submoduleInProof_9 sym submoduleInProof_11 submoduleInProof_13 castAddNatAdd castMatrix castMatrixMatrix)
open SiegelModularVarieties.GaloisOrbitLemmas (Bd AnalyticOnNhdBallMapsToKroneckerData BoundCondition InrInlCondition_2 FamImpl SubGenBotBotMemCases Eqv mulAutConj)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open SiegelModularVarieties.GaloisOrbitLemmas.G

theorem logPos_2 (c₀ p : ℕ) : ∃ m c : ℕ, ∀ Y Z R : ℝ, 2 ≤ Y → Y ≤ Z → Real.exp (-Y) ≤ R → ∃ Q J : ℕ, 0 < Q ∧ J ≤ Q ∧
    (∀ j < J, (j : ℝ) / Q ≤ R / 18) ∧ (Y + Real.log Q) ^ c₀ ≤ Z ^ c ∧ (Y + Real.log Q) ^ c₀ ≤ Real.exp Z ^ (m + 1) ∧
    (Real.exp Z ^ (m + 1)) ^ p * Real.exp Z ≤ J := by
  obtain ⟨k, hk⟩ := GaloisOrbitLemmas.addLePow_31 (c₀ * p) (c₀ * p + p + 7)
  obtain ⟨D, hD⟩ : ∃ D, D = ((k + 1) * c₀ + 1) * p + 1 := ⟨_, rfl⟩
  have hMaxBound_2 : (D + 6 : ℝ) ≤ 2 ^ k := by
    have : D + 6 ≤ 2 ^ k := le_trans (le_of_eq (by rw [hD]; ring)) hk
    exact_mod_cast this
  obtain ⟨c, hc⟩ := powBoundInProof_26 ((D + 6) ^ c₀) c₀
  refine ⟨(k + 1) * c₀, c, fun Y Z R hY algebraMapInProof_154 b3Impl => ?_⟩
  have hR : 0 < R := (Real.exp_pos _).trans_le b3Impl
  set E := Real.exp Z with hEImpl
  have hZE : Z + 1 ≤ E := Real.add_one_le_exp Z
  have hE1 : 1 ≤ E := by linarith
  have hYE : Real.exp Y ≤ E := Real.exp_le_exp.2 algebraMapInProof_154
  set q := ⌈18 * E⌉₊ with hq
  set J := ⌈E ^ D⌉₊ with hJImpl
  have q1Impl : 18 * E ≤ q := Nat.le_ceil _
  have q0 : 0 < q := Nat.ceil_pos.2 (by positivity)
  have J0Impl : 0 < J := Nat.ceil_pos.2 (by positivity)
  have hAevalGtElim : (0 : ℝ) < (q * J : ℕ) := by exact_mod_cast mul_pos q0 J0Impl
  have hQ : Real.log (q * J : ℕ) ≤ (D + 5) * Z := by
    have q2Impl : (q : ℝ) ≤ E ^ 4 := by
      have := (Nat.ceil_lt_add_one (show 0 ≤ 18 * E by positivity)).le
      have h4 : (3 : ℝ) ^ 3 ≤ E ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
      rw [pow_succ]
      nlinarith
    have NumberFieldIsCMCondition : (J : ℝ) ≤ E ^ (D + 1) := by
      have := (Nat.ceil_lt_add_one (show 0 ≤ E ^ D by positivity)).le
      have h4 : 1 ≤ E ^ D := one_le_pow₀ hE1
      rw [pow_succ]
      nlinarith
    rw [Real.log_le_iff_le_exp hAevalGtElim, show (D + 5 : ℝ) = (4 + (D + 1) : ℕ) by push_cast; ring, Real.exp_nat_mul,
      pow_add, Nat.cast_mul]
    exact mul_le_mul q2Impl NumberFieldIsCMCondition (Nat.cast_nonneg _) (by positivity)
  have a4Impl : (Y + Real.log (q * J : ℕ)) ^ c₀ ≤ ((D + 6) * Z) ^ c₀ :=
    pow_le_pow_left₀ (add_nonneg (by linarith) (Real.log_natCast_nonneg _)) (by linarith) _
  refine ⟨q * J, J, mul_pos q0 J0Impl, Nat.le_mul_of_pos_left J q0, fun j hj => ?_, a4Impl.trans ?_, a4Impl.trans ?_, ?_⟩
  · have h4 : 1 ≤ R * E := by
      have : Real.exp (-Y) * Real.exp Y = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      exact this.ge.trans (mul_le_mul b3Impl hYE (Real.exp_pos _).le hR.le)
    have h5 : (j : ℝ) ≤ J := by exact_mod_cast hj.le
    rw [div_le_iff₀ hAevalGtElim, Nat.cast_mul, ← mul_assoc]
    refine h5.trans (le_mul_of_one_le_left (Nat.cast_nonneg _) ?_)
    nlinarith
  · rw [mul_pow]
    exact hc Z (by linarith)
  · refine le_trans ?_ (pow_le_pow_right₀ hE1 (Nat.le_succ _))
    rw [pow_mul]
    refine pow_le_pow_left₀ (mul_nonneg (by positivity) (by linarith)) ?_ _
    rw [pow_succ]
    exact mul_le_mul (hMaxBound_2.trans (pow_le_pow_left₀ zero_le_two (by linarith) k)) (by linarith) (by linarith)
      (by positivity)
  · rw [← pow_mul, ← pow_succ, ← hD]
    exact Nat.le_ceil _

theorem wordInProof {m n : Type} {U : Submodule ℚ (Matrix m n ℚ)} {N N' : ℕ} (h : SubmoduleSpanCondition U N) (hN : N ≤ N') : SubmoduleSpanCondition U N' :=
  h.trans (Submodule.span_mono fun _ ⟨a, B, b, c⟩ => ⟨a, B, fun i j => (b i j).trans (by exact_mod_cast hN), c⟩)
theorem SubalgebraEndIdemSupportIdentityData.mono {N N' q v₀ s₀ 𝔥 B L} {𝔮 : Lie (g + r)} (h : SubalgebraEndIdemSupportIdentityData N q v₀ s₀ 𝔥 B L 𝔮) (hN : N ≤ N') :
    SubalgebraEndIdemSupportIdentityData N' q v₀ s₀ 𝔥 B L 𝔮 := by
  obtain ⟨a1, a2, a3, a4Impl, ackBound_2, ackBound_3, a7, ackBound_5, valuationBoundContainsSpecialLe, hMulLeMulOfNonnegLeftIdentity_4⟩ := h
  exact ⟨a1, a2.trans hN, a3, fun i j => (a4Impl i j).trans (by exact_mod_cast hN),
    fun i j => (ackBound_2 i j).trans (by exact_mod_cast hN), ackBound_3, a7, wordInProof ackBound_5 hN, wordInProof valuationBoundContainsSpecialLe hN, wordInProof hMulLeMulOfNonnegLeftIdentity_4 hN⟩
theorem submoduleSubalgebraSubring (j2Impl : SequenceOfBlowupsCondition.NumberFieldIsCMCondition) (hValuationSubringGtPowerSeries : SequenceOfBlowupsCondition.IdealCondition) {G : ℕ} {a : AnalyticOnNhdBallMapsToKroneckerData G} (h : a.subalgebraSubring) (γ : submoduleAddSubmonoid G) : (a.map (submoduleInProof_13 γ)).subalgebraSubring :=
  ⟨h.1, ((hValuationSubringGtPowerSeries G).2.2 γ).1.comp h.2.1 h.2.2, fun _ ht => ((j2Impl G).2.2.2 γ _ (h.2.2 ht)).2.1⟩

theorem existsLie_4 (prodEqMul : CharZeroSymplecticGroupCondition) (modelInProof_3 : SubDerivationCondition) (lieInProof_5 : IsSymmSubDepCondition) (ms : submoduleFrame_5) (g r : ℕ) (c : ℝ) (hc : 0 < c) : ∃ e : ℕ,
    ∀ (𝔩 : Lie (g + r)) T N, MorGtSubmoduleCondition c T → OptimalSubvarieties.SubSubmoduleCondition 𝔩 T → OptimalSubvarieties.IntegralIdentityLogCondition 𝔩 T → TotalDegreeCondition 𝔩 N →
      ∃ q v₀ s₀ 𝔥 U L, SubalgebraEndIdemSupportIdentityData ((N + 2) ^ e) q v₀ s₀ 𝔥 U L 𝔩 := by
  obtain ⟨e, he⟩ := ms g r c hc
  refine ⟨e, fun 𝔩 T N h1 h2 h3 h4 => ?_⟩
  obtain ⟨q, v₀, s₀, lieInProof_138, a1, a2, a3, a4Impl, ackBound_2, ackBound_3, a7, ackBound_5, valuationBoundContainsSpecialLe, hMulLeMulOfNonnegLeftIdentity_4, hGcdDvdRightIdentity⟩ := he 𝔩 T N h1 h2 h4
  have hα : mapMatrixIdentity_2 (mulMembership 1 (algebraMapIdentity_5 q v₀) (algebraMapIdentity_5 q s₀)) := (((prodEqMul g r).1 ℚ).1 _).2 ⟨1, one_mem _, _, _, (a3.map _).smul _, rfl⟩
  have hu : IsUnit (mulMembership 1 (algebraMapIdentity_5 q v₀) (algebraMapIdentity_5 q s₀)).det := SymplecticGroup.symplectic_det hα.1
  have hMulNonnegIdentity_13 : SiegelModularVarieties.numberFieldHeight (mulMembership 1 (algebraMapIdentity_5 q v₀) (algebraMapIdentity_5 q s₀)) lieInProof_138 𝔩 := ackBound_3
  have b1Impl := (((modelInProof_3 g r _ (modelInProof_3 g r _ hα).1).2.2.2 𝔩 lieInProof_138 fun A => by
    rw [hMulNonnegIdentity_13, nonsing_inv_nonsing_inv _ hu, ← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_nonsing_inv _ hu,
      Matrix.one_mul, Matrix.mul_assoc, mul_nonsing_inv _ hu, Matrix.mul_one]).2.2 T h1.1).2.1 h3
  obtain ⟨b2Impl, -, b3Impl, -⟩ := (lieInProof_5 g r T h1.1).2.2.1 lieInProof_138 b1Impl.2.1 a7
  exact ⟨q, v₀, s₀, _, _, _, a1, a2, a3, fun i j => by exact_mod_cast a4Impl i j, fun i j => by exact_mod_cast ackBound_2 i j, b2Impl,
    b3Impl (ackBound_5 h3) ▸ hMulNonnegIdentity_13, valuationBoundContainsSpecialLe, hMulLeMulOfNonnegLeftIdentity_4, hGcdDvdRightIdentity⟩

theorem redMulBound (red : SubmoduleIsHomogeneousCondition) (j2Impl : SequenceOfBlowupsCondition.NumberFieldIsCMCondition) (hValuationSubringGtPowerSeries : SequenceOfBlowupsCondition.IdealCondition) (ha2Impl : GaloisOrbitLemmas.BallEqvCondition) (valuationEqOne_5 : GaloisOrbitLemmas.AevalIdentityArithmeticAction) (prodEqMul : CharZeroSymplecticGroupCondition) (maxLeMaxRightMap : MorGtIsSymmCondition) (sizeInProof : LieIntegralBoundCondition)
    (modelInProof_3 : SubDerivationCondition) (lieInProof_5 : IsSymmSubDepCondition) (ms : submoduleFrame_5) (subSubmodule : SubmoduleSubmoduleLieCondition_2) (logHeightBound : IsAlgClosedMvPolynomialCondition) (normLeC : BaseVarArithmeticActionCondition) (linearMapMulRight : SubmoduleSubalgebraCondition_3) (logLeFinrank : BinaryPolynomialTopCondition) : LieIntegralBoundCondition_3 := by
  classical
  intro g r c₀
  obtain ⟨c, hc, hred⟩ := red g
  obtain ⟨_, -, hE⟩ := valuationEqOne_5 (g + r)
  obtain ⟨cBImpl, hB⟩ := logHeightBound g r
  obtain ⟨eRImpl, hR⟩ := normLeC g r c hc
  obtain ⟨mulBoundInProof_3, hM⟩ := existsLie_4 prodEqMul modelInProof_3 lieInProof_5 ms g r c hc
  obtain ⟨e, s1, s2⟩ := linearMapMulRight g r
  obtain ⟨eCImpl, hC⟩ := logLeFinrank (idealMvPowerSeries_2 (g + r)) (idealMvPowerSeries_2 (g + r))
  obtain ⟨a1, ha1Impl⟩ : ∃ a, a = 2 * (cBImpl + 1) * eRImpl + 2 * mulBoundInProof_3 := ⟨_, rfl⟩
  obtain ⟨a3, ha3Impl⟩ : ∃ a, a = ((a1 + 1 + 2) * (e + 1) + 2) * (e + 1) := ⟨_, rfl⟩
  obtain ⟨m, c1, hp⟩ := logPos_2 c₀ ((a3 + 2) * eCImpl)
  obtain ⟨c2, h2⟩ := powBoundInProof_26 (((m + 1) * a3 : ℕ) : ℝ) 1
  refine ⟨c1 + c2, fun Γ _ ρ π 𝒯 A a lam Y Z δ D hδ hb algebraMapInProof_154 => ?_⟩
  obtain ⟨b1Impl, b2Impl, b3Impl⟩ := D.base
  have hY := D.two
  have hZ1 : 1 ≤ Z := by linarith
  obtain ⟨Q, J, q0, q1Impl, ht, q2Impl, q3Impl, q4Impl⟩ := hp Y Z a.R hY algebraMapInProof_154 b3Impl
  have hZE := Real.add_one_le_exp Z
  have x1 : Real.exp Z ≤ Real.exp Z ^ (m + 1) := le_self_pow₀ (by linarith) (Nat.succ_ne_zero _)
  have x2Impl : (Real.exp Z ^ (m + 1)) ^ a3 ≤ Real.exp (Z ^ (c1 + c2)) := by
    rw [← pow_mul, ← Real.exp_nat_mul, Real.exp_le_exp]
    have := h2 Z (by linarith)
    rw [pow_one] at this
    exact this.trans (pow_le_pow_right₀ hZ1 (by omega))
  generalize Real.exp Z ^ (m + 1) = X at q3Impl q4Impl x1 x2Impl
  have hX : 2 ≤ X := by linarith
  have hYX : Real.exp Y ≤ X := (Real.exp_le_exp.2 algebraMapInProof_154).trans x1
  have st : ∀ (N k l : ℕ), (N : ℝ) ≤ X ^ k → (((N + 2) ^ l : ℕ) : ℝ) ≤ X ^ ((k + 2) * l) := fun N k l h => by
    have h1 : 1 ≤ X ^ k := one_le_pow₀ (by linarith)
    have h2 := powBoundInProof_238 hX k
    have h3 := powBoundInProof_238 hX (k + 1)
    push_cast
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by linarith) l
  have le2Impl : ∀ N : ℕ, N ≤ (N + 2) ^ (e + 1) ∧ (N + 2) ^ e ≤ (N + 2) ^ (e + 1) := fun N =>
    ⟨(Nat.le_add_right N 2).trans (Nat.le_self_pow (Nat.succ_ne_zero _) _), Nat.pow_le_pow_right (by omega) (by omega)⟩
  obtain ⟨submoduleMatrix, n1, n2Impl⟩ : ∃ N : ℕ, X ^ a1 ≤ N ∧ (N : ℝ) ≤ X ^ (a1 + 1) :=
    ⟨_, Nat.le_ceil _, (Nat.ceil_lt_add_one (by positivity)).le.trans
      (le_trans (by linarith [one_le_pow₀ (n := a1) (show (1 : ℝ) ≤ X by linarith)]) (powBoundInProof_238 hX a1))⟩
  have toNNRealSubmodule := st _ _ (e + 1) (st submoduleMatrix _ (e + 1) n2Impl)
  rw [← ha3Impl] at toNNRealSubmodule
  have powBoundInProof_3 := (le2Impl submoduleMatrix).1
  have addLePow := (le2Impl ((submoduleMatrix + 2) ^ (e + 1))).1
  have hnm : ∀ j : ℕ, ‖(j : ℂ) / Q - a.c‖ = (j : ℝ) / Q := fun j => by
    rw [b2Impl, sub_zero, norm_div, Complex.norm_natCast, Complex.norm_natCast]
  have key : ∀ j < J, tLeNatAbs lam (a.β (j / Q)) ∈ 𝒯 ∧
      SubmoduleSpanCondition (closedBallMembership ⊥ (arithmeticActionImpl δ.1 (tLeNatAbs lam (a.β (j / Q))))).toSubmodule (((submoduleMatrix + 2) ^ (e + 1) + 2) ^ (e + 1)) ∧
      ∃ (N : ℕ) (γ : submoduleAddSubmonoid (g + r)), (N : ℝ) ≤ Z ^ (c1 + c2) ∧ TotalDegreeCondition (closedBallMembership ⊥ (tLeNatAbs lam (a.β (j / Q)))) N ∧ baseVarInProof γ ∧ Bd submoduleMatrix γ.1 ∧
        Bd submoduleMatrix γ⁻¹.1 ∧ ∃ q v₀ s₀ 𝔥 U L, SubalgebraEndIdemSupportIdentityData submoduleMatrix q v₀ s₀ 𝔥 U L (closedBallMembership ⊥ (arithmeticActionImpl γ.1 (arithmeticActionImpl δ.1 (tLeNatAbs lam (a.β (j / Q)))))) := by
    intro j hj
    have t1 := ht j hj
    have t0 : 0 ≤ (j : ℝ) / Q := by positivity
    have hR0Impl := b1Impl.1
    obtain ⟨m1, N, complexInProof_20, hPowEqLeMulOfPosRight_3⟩ := D.evalMemMul j Q q0 (hj.le.trans q1Impl) (by linarith)
    have hball : (j : ℂ) / Q ∈ ball a.c a.R := by rw [mem_ball, dist_eq_norm, hnm]; linarith
    have ok := submoduleSubalgebraSubring j2Impl hValuationSubringGtPowerSeries b1Impl δ
    have e1 : Eqv ((a.R + ‖(j : ℂ) / Q - a.c‖) / (a.R - ‖(j : ℂ) / Q - a.c‖)) (sym (submoduleInProof_13 δ (a.β a.c)))
      (sym (submoduleInProof_13 δ (a.β (j / Q)))) := ha2Impl _ _ ok _ hball
    have finsuppStrictBound : sym (submoduleInProof_13 δ (a.β a.c)) ∈ pNeEval _ := ok.2.2 (mem_ball_self hR0Impl)
    have w1Impl : submoduleInProof_13 δ (a.β (j / Q)) ∈ submoduleInProof_11 _ := ok.2.2 hball
    rw [hnm] at e1
    have e2 := ((hE _ finsuppStrictBound).2.2.2 _ w1Impl).2
    have e3Impl := (e2 2 one_le_two ((e2 _ (by rw [le_div_iff₀ (by linarith)]; linarith) e1).2.1 2 (by
      rw [div_le_iff₀ (by linarith)]; linarith))).2.2.2.2.1 _ (b2Impl ▸ hb)
    have hX2 : 2 * X ≤ X ^ 2 := by nlinarith
    obtain ⟨u1, -, primrecGtUnpair⟩ := hB lam _ w1Impl
    have wittVector := (primrecGtUnpair (X ^ 2) (by linarith) (by linarith [D.sz]) (xLePow e3Impl (by linarith))).2
    rw [(hB lam _ (b1Impl.2.2 hball)).2.1 δ hδ] at u1 wittVector
    obtain ⟨γ, hγ, hr⟩ := (maxLeMaxRightMap g r).2.2.2.2.2.2 c hred _ u1
    have up : (X ^ 2) ^ cBImpl ≤ (X ^ 2) ^ (cBImpl + 1) := pow_le_pow_right₀ (by linarith) (Nat.le_succ _)
    obtain ⟨g1, g2⟩ := hR _ u1 γ ((X ^ 2) ^ (cBImpl + 1))
      (le_trans (by linarith) (le_self_pow₀ (by linarith) (Nat.succ_ne_zero _)))
      ⟨xLePow wittVector.1 up, xLePow wittVector.2.1 up, xLePow wittVector.2.2 up⟩ hγ hr
    have valuationBound_25 : ((X ^ 2) ^ (cBImpl + 1)) ^ eRImpl ≤ submoduleMatrix := by
      rw [← pow_mul, ← pow_mul, ← mul_assoc]
      exact (pow_le_pow_right₀ (by linarith) (by omega)).trans n1
    have j1Impl := (subSubmodule g r _ (D.mem m1)).2.2.2 δ hδ
    have hEqSubIffAddEqIdentity := (subSubmodule g r _ u1).2.2.2 γ hγ
    have z1Impl := ((modelInProof_3 g r _ ((prodEqMul g r).2.2.1 γ hγ).1).2.2.2 _ _ hEqSubIffAddEqIdentity).1 γ rfl N
      (((modelInProof_3 g r _ ((prodEqMul g r).2.2.1 δ hδ).1).2.2.2 _ _ j1Impl).1 δ rfl N complexInProof_20)
    have ad := (subSubmodule g r _ hr.1).1
    obtain ⟨q, v₀, s₀, 𝔥, U, L, hG⟩ := hM _ _ N hr (((sizeInProof g r).2.2 _ hr.1).2.2.1 _ ad).1 ad z1Impl
    have hG' := hG.mono (show (N + 2) ^ mulBoundInProof_3 ≤ submoduleMatrix by
      have : ((N : ℝ) + 2) ^ mulBoundInProof_3 ≤ submoduleMatrix := by
        refine le_trans ?_ ((pow_le_pow_right₀ (by linarith) (show 2 * mulBoundInProof_3 ≤ a1 by omega)).trans n1)
        rw [pow_mul]
        exact pow_le_pow_left₀ (by positivity) (by linarith) _
      exact_mod_cast this)
    have ofNatCond : (submoduleMatrix : ℝ) ≤ ((submoduleMatrix + 2) ^ (e + 1) : ℕ) := Nat.cast_le.2 powBoundInProof_3
    exact ⟨m1, wordInProof (s2 _ γ _ _ (xLePow g1 (valuationBound_25.trans ofNatCond)) (xLePow g2 (valuationBound_25.trans ofNatCond)) hEqSubIffAddEqIdentity
      (wordInProof (s1 _ _ _ _ _ _ _ _ hG') (le2Impl submoduleMatrix).2)) (le2Impl _).2, N, γ,
      (hPowEqLeMulOfPosRight_3.trans q2Impl).trans (pow_le_pow_right₀ hZ1 (by omega)), complexInProof_20, hγ, xLePow g1 valuationBound_25, xLePow g2 valuationBound_25, _, _, _, _, _, _, hG'⟩
  obtain ⟨𝒰, u1, primrecGtUnpair⟩ := (hC (((submoduleMatrix + 2) ^ (e + 1) + 2) ^ (e + 1))).1
  obtain ⟨W, -, hW⟩ := Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to (s := Finset.range J)
    (f := fun j : ℕ => (closedBallMembership ⊥ (arithmeticActionImpl δ.1 (tLeNatAbs lam (a.β (j / Q))))).toSubmodule) (t := 𝒰) (b := Real.exp Z)
    (fun j hj => primrecGtUnpair _ (key j (Finset.mem_range.1 hj)).2.1) ⟨⊥, primrecGtUnpair _ bot_le⟩ (by
      rw [Finset.card_range, nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right ((Nat.cast_le.2 u1).trans (st _ _ eCImpl toNNRealSubmodule)) (Real.exp_pos _).le).trans q4Impl)
  obtain ⟨j0Impl, hj0⟩ := Finset.card_pos.1 (Nat.cast_pos.1 ((Real.exp_pos Z).trans_le hW))
  refine ⟨closedBallMembership ⊥ (arithmeticActionImpl δ.1 (tLeNatAbs lam (a.β (j0Impl / Q)))), Finset.map ⟨fun j : ℕ => (j : ℂ) / Q, fun i j h => by
    exact_mod_cast (div_left_inj' (Nat.cast_ne_zero.2 q0.ne')).1 h⟩ _, by rw [Finset.card_map]; exact hW, fun t h => ?_⟩
  obtain ⟨j, hj, rfl⟩ := Finset.mem_map.1 h
  obtain ⟨f1, f2⟩ := Finset.mem_filter.1 hj
  obtain ⟨f3Impl, f4⟩ := Finset.mem_filter.1 hj0
  obtain ⟨k1Impl, -, N, γ, k2Impl, k3, k4, k5, k6, q, v₀, s₀, 𝔥, U, L, frameInProof_6⟩ := key j (Finset.mem_range.1 f1)
  have ofNatCond_2 : (submoduleMatrix : ℝ) ≤ (((submoduleMatrix + 2) ^ (e + 1) + 2) ^ (e + 1) : ℕ) := Nat.cast_le.2 (powBoundInProof_3.trans addLePow)
  exact ⟨by rw [mem_closedBall, dist_eq_norm]; exact (hnm j).trans_le (ht j (Finset.mem_range.1 f1)), k1Impl,
    LieSubalgebra.toSubmodule_injective (f2.trans f4.symm), N, _, γ, k2Impl, toNNRealSubmodule.trans x2Impl, k3,
    (key j0Impl (Finset.mem_range.1 f3Impl)).2.1, k4, xLePow k5 ofNatCond_2, xLePow k6 ofNatCond_2, _, _, _, _, _, _, frameInProof_6.mono (powBoundInProof_3.trans addLePow)⟩

end OptimalSubvarieties.ThetaGaloisOrbits.ExpLieCondition
