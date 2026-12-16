import P.SiegelModularVarieties.ThetaSeriesAnalysis.SymLastCases
import P.SiegelModularVarieties.ThetaSeriesAnalysis.DetLog
import P.SiegelModularVarieties.ThetaSeriesAnalysis.AddGt
import P.SiegelModularVarieties.ThetaSeriesAnalysis.SchemeSettingAlg

set_option autoImplicit false
noncomputable section
namespace MixedSiegelBounds.C.GroundNumberFieldCondition_5
open SiegelModularVarieties SiegelOptimalBounds SiegelOptimalBounds.P SiegelOptimalBounds.DeprecatedContDiffTheory Matrix Complex Filter Topology Finset
open SiegelModularVarieties.SequenceOfBlowupsCondition (submoduleInProof_9 matrixInProof_34 sym isTranscendenceBasisEqTrdeg submoduleInProof_11)
open OptimalSubvarieties (detEqUniv rankLeMinpoly zzImpl elimAddCases)
open MaxSynthPendingDepthDifferentiableTheory (submoduleInProof_4 subringInProof_5 SubringPullCondition_3)
variable {g r : ℕ}

def matrixInProof_6 (o : Option (matrixInProof_34 r)) (j : Fin r) : ℝ := o.elim 0 fun p => if j = p.1.1 ∨ j = p.1.2 then 1 else 0
def aevalIdentity_14 (k : Option (matrixInProof_34 r) × Bool) (T : Pt (g + r)) : expSym g := cond k.2 (zzImpl T *ᵥ valuationStrictBound k.1) 0
def valuationSubringInProof_3 (k : Option (matrixInProof_34 r) × Bool) (T : Pt (g + r)) : ℂ := cond k.2 0 (valuationStrictBound k.1 ⬝ᵥ wbImpl T *ᵥ valuationStrictBound k.1)

theorem sumIdentity_32 (o : Option (matrixInProof_34 r)) (j : Fin r) : valuationStrictBound o j = matrixInProof_6 o j := by
  cases o
  · rfl
  · simp only [valuationStrictBound, matrixInProof_6, Option.elim]; split_ifs <;> rfl

theorem starIdentity (o : Option (matrixInProof_34 r)) {a : Fin r → ℝ} {C : ℝ} (h0 : 0 ≤ C) (h : ∀ j, |a j| ≤ C) : |∑ j, a j * matrixInProof_6 o j| ≤ 2 * C := by
  rcases o with _ | p
  · simpa [matrixInProof_6] using h0
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun j => (if j = p.1.1 then C else 0) + if j = p.1.2 then C else 0)
    fun j _ => ?_).trans (by simp [sum_add_distrib, two_mul]))
  have := h j
  show |a j * (if j = p.1.1 ∨ j = p.1.2 then 1 else 0)| ≤ (if j = p.1.1 then C else 0) + if j = p.1.2 then C else 0
  split_ifs <;> first | (rw [mul_one]; linarith) | (rw [mul_zero, abs_zero]; linarith) | tauto

theorem box {T : Pt (g + r)} (h : submoduleInProof_39 T) (k : Option (matrixInProof_34 r) × Bool) : ∃ α : Fin g → ℝ, (∀ j, |α j| ≤ 3) ∧
    (fun i => (aevalIdentity_14 k T i).im) = (rankLeMinpoly T).map im *ᵥ α ∧ (∀ i, |(aevalIdentity_14 k T i).re| ≤ 2 * (g + 2) ^ 2) ∧
    |(valuationSubringInProof_3 k T).re| ≤ 2 * (2 * (g + 2) ^ 2) := by
  obtain ⟨-, -, h1, α, h2, h3⟩ := h
  obtain ⟨o, _ | _⟩ := k
  · refine ⟨0, by simp, by simp [aevalIdentity_14, funext_iff], fun i => by simp [aevalIdentity_14, sq_nonneg], ?_⟩
    have := starIdentity o (a := fun i => ∑ j, (wbImpl T i j).re * matrixInProof_6 o j) (by positivity) fun i => starIdentity o (by positivity) fun j => h1 _ _
    simpa [valuationSubringInProof_3, dotProduct, mulVec, sumIdentity_32, mul_comm (matrixInProof_6 o _)] using this
  · refine ⟨α *ᵥ matrixInProof_6 o, fun j => (starIdentity o (by norm_num) (h2 j)).trans (by norm_num), funext fun i => ?_, fun i => ?_,
      by simp [valuationSubringInProof_3, sq_nonneg]⟩
    · rw [mulVec_mulVec, ← h3]
      simp [aevalIdentity_14, dotProduct, mulVec, sumIdentity_32]
    · simpa [aevalIdentity_14, dotProduct, mulVec, sumIdentity_32] using starIdentity o (a := fun j => (zzImpl T i j).re) (by positivity) fun j => h1 _ _

theorem symInProof (mvPolynomialEqT : CardAlgOfSizeCondition) {T : Pt (g + r)} (h : submoduleInProof_39 T) (k : Option (matrixInProof_34 r) × Bool) {K l : ℝ} (hK : K = 6 * (g + 2) ^ 2)
    (hl : 2 * ∑ i, ∑ j, |(rankLeMinpoly T i j).im| + 1 - (valuationSubringInProof_3 k T).im / K ^ 2 ≤ l) :
    IsSymmMatrixCondition_3 (sym (natDegreeEqQ (isTranscendenceBasisEqTrdeg (rankLeMinpoly T)) ((K : ℂ)⁻¹ • aevalIdentity_14 k T) (valuationSubringInProof_3 k T / K ^ 2 + l * I))) := by
  obtain ⟨α, a1, a2, a3, a4Impl⟩ := box h k
  have subIsSymm : sym (isTranscendenceBasisEqTrdeg (rankLeMinpoly T)) = rankLeMinpoly T := symIdentity_2 h.2.1.1
  have g0Impl : (0 : ℝ) ≤ g := g.cast_nonneg
  have K0 : 0 < K := by rw [hK]; positivity
  refine (mvPolynomialEqT g _ _ _ (K⁻¹ • α)).2 (subIsSymm.symm ▸ h.2.1) (fun i => ?_) ?_ (fun i => ?_) (funext fun i => ?_) ?_
  · rw [Pi.smul_apply, smul_eq_mul, ← ofReal_inv, re_ofReal_mul, abs_mul, abs_of_pos (inv_pos.2 K0), inv_mul_le_iff₀ K0]
    nlinarith [a3 i]
  · rw [← ofReal_pow, add_re, div_ofReal_re, mul_I_re, ofReal_im, neg_zero, add_zero, abs_div, abs_of_pos (pow_pos K0 2),
      div_le_iff₀ (pow_pos K0 2)]
    nlinarith [mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ K by nlinarith) K0.le]
  · rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.2 K0), mul_left_comm, inv_mul_le_iff₀ K0]
    nlinarith [mul_le_mul_of_nonneg_left (a1 i) (show (0 : ℝ) ≤ g + 1 by positivity)]
  · rw [subIsSymm, mulVec_smul, ← a2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, ← ofReal_inv, im_ofReal_mul, smul_eq_mul]
  · rw [← ofReal_pow, add_im, div_ofReal_im, mul_I_im, ofReal_re]
    simp only [matrixInProof_43, subIsSymm]
    linarith

theorem lastCasesGt (mvPolynomialEqT : CardAlgOfSizeCondition) {X : Type} {P : (X → ℂ) → Prop} {τ : X → submoduleInProof_9 g} {z : X → expSym g} {w : X → ℂ}
    (h1 : ∀ p, P fun x => τ x p) (h2 : ∀ i, P fun x => z x i) (h3 : P w) (p : matrixInProof_34 (g + 1)) :
    P fun x => natDegreeEqQ (τ x) (z x) (w x) p := by
  obtain ⟨⟨i, j⟩, h⟩ := p
  simp only [← symLeMin _ h]
  have k := fun x => (mvPolynomialEqT g (τ x) (z x) (w x) 0).1
  induction i using Fin.lastCases <;> induction j using Fin.lastCases
  · simp only [(k _).1]; exact h3
  · simp only [((k _).2 _).2.1]; exact h2 _
  · simp only [((k _).2 _).1]; exact h2 _
  · rename_i i j
    obtain ⟨p, hp⟩ := symIdentity_29 (g := g) i j
    simp only [((k _).2 _).2.2, hp]; exact h1 p

variable {I : Type} [Fintype I] [DecidableEq I] {L L' : List (submoduleInProof_4 I)} {c b : ℕ}

theorem leRfl_10 {b' : ℕ} (h : SubmoduleCardCondition_3 L c b) (hb : b ≤ b') : SubmoduleCardCondition_3 L c b' := fun κ _ _ n e S H P h1 => h κ n e S H P (hb.trans h1)

theorem adjAddGt (adj : OneTraceCondition) (hb : 16 ≤ b) (h : SubmoduleCardCondition_3 L c b) (hL : ∀ f ∈ L, subringInProof_5 f) {ν : Type} [Fintype ν] (hν : Fintype.card ν ≤ b)
    {ψ : ν → submoduleExt I} (hψ : ∀ a, ContDiffSubmoduleExtCondition (ψ a)) (hq : ∀ a, ∃ q q', StdElimCondition L b q ∧ StdElimCondition L b q' ∧ ∀ x, q' x ≠ 0 ∧ q' x * ψ a x = q x)
    (hE : Ext L ψ L') : SubmoduleCardCondition_3 L' (c + 1) b := by
  choose q q' q1Impl q2Impl q3Impl using hq
  refine adj I L L' c b ν ψ (fun a k x => (if k = 1 then 1 else 0) * q' a x + (if k = 0 then -1 else 0) * q a x) hb h hL hν hψ
    (fun a k => addGt_21 (mulGt_10 _ (q2Impl a)) (mulGt_10 _ (q1Impl a))) (fun a x => ?_) (fun a => dense_univ.mono fun x _ => ?_) hE
  · simp only [add_mul, sum_add_distrib, ite_mul, zero_mul, one_mul, sum_ite_eq', mem_range, if_pos (show 1 < b + 1 by omega),
      if_pos (show 0 < b + 1 by omega), pow_one, pow_zero, mul_one, (q3Impl a x).2, neg_mul, add_neg_cancel]
  · rw [Set.mem_setOf_eq, sum_eq_single 0 (fun k _ hk => by simp [hk]) fun hk => absurd (mem_range.2 (by omega)) hk]
    simpa using (q3Impl a x).1

theorem submoduleExtIdentity_2 {τ : (I → ℝ) → submoduleInProof_9 g} {s : (I → ℝ) → expSym g} (h1 : ∀ p, ContDiffSubmoduleExtCondition fun x => τ x p) (h2 : ∀ k, ContDiffSubmoduleExtCondition fun x => s x k)
    {f : submoduleInProof_9 g × expSym g → ℂ} (hf : ∀ x, AnalyticAt ℂ f (τ x, s x)) : (ContDiffSubmoduleExtCondition fun x => f (τ x, s x)) ∧ ∀ j,
      (submoduleExt_4 j fun x => f (τ x, s x)) = fun x => ∑ p, submoduleExt_4 j (fun x => τ x p) x * fderiv ℂ f (τ x, s x) (Pi.single p 1, 0) +
        ∑ k, submoduleExt_4 j (fun x => s x k) x * fderiv ℂ f (τ x, s x) (0, Pi.single k 1) := by
  have d1 := fun (k : ℕ) => contDiff_pi.2 fun p => h1 p k
  have d2 := fun (k : ℕ) => contDiff_pi.2 fun p => h2 p k
  refine ⟨fun k => contDiff_iff_contDiffAt.2 fun x => (((hf x).contDiffAt (n := k)).restrict_scalars ℝ).comp x
    ((d1 k).prodMk (d2 k)).contDiffAt, fun j => funext fun x => ?_⟩
  have e1 := (d1 1).differentiable (by simp) x
  have e2 := (d2 1).differentiable (by simp) x
  rw [submoduleExt_4, (differentiableAtEqFderiv (T := fun x => (τ x, s x)) (hf x).differentiableAt (e1.prodMk e2) _).2, e1.fderiv_prodMk e2,
    fderiv_pi (differentiableAt_pi.1 e1), fderiv_pi (differentiableAt_pi.1 e2)]
  simp only [← smul_eq_mul, ← map_smul, ← map_sum, ← map_add]
  refine congrArg _ (Prod.ext (funext fun p => ?_) (funext fun p => ?_)) <;>
    simp [submoduleExt_4, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]

theorem submoduleExtIdentity {w : submoduleExt I} (h : ContDiffSubmoduleExtCondition w) : (ContDiffSubmoduleExtCondition fun x => ex (w x / 2)) ∧ ∀ j,
    (submoduleExt_4 j fun x => ex (w x / 2)) = fun x => Real.pi * Complex.I * (ex (w x / 2) * submoduleExt_4 j w x) := by
  refine ⟨fun k => (contDiff_const.mul ((h k).div_const 2)).cexp, fun j => funext fun x => ?_⟩
  have d := (((hasDerivAt_id' (w x)).div_const 2).const_mul (2 * Real.pi * Complex.I)).cexp
  rw [submoduleExt_4, (differentiableAtEqFderiv (f := fun u => ex (u / 2)) d.differentiableAt ((h 1).differentiable (by simp) x) _).2,
    HasFDerivAt.fderiv (f := fun u => ex (u / 2)) d.hasFDerivAt]
  simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, submoduleExt_4, ex]
  ring

theorem topEqLam {M R : ℕ} (valuationLtOne : SiegelOptimalBounds.ValuationCondition (g + 1) M b) (hb : b ≤ R) (hr : g + r ≤ R) {n o : ℕ}
    (hn : n ≤ (g + 1) ^ 2 * M ^ (2 * g) + 2) (ho : o ≤ r * r) : 2 * (6 * (g + 2) ^ 2) < M ∧ 9 * (R * R) ≤ E 4 R ∧
      (o + 1) * (M ^ (g + g) * ((g + 1) * (g + 1)) + M ^ (g + g) * ((g + 1) * (g + 1)) + n) + (o + 1) ≤ E 4 R := by
  have hR : ContainsSpecialLinearImpl R := valuationLtOne.factorialBound.mono hb
  have h1 : g + 2 < 2 ^ (g + 2) := Nat.lt_two_pow_self
  have h2 : 2 ^ (4 + (g + 2) * 2) ≤ iteratedTower 2 (g + 1 + 8) := Nat.pow_le_pow_right two_pos (by
    show _ ≤ 2 ^ (g + 2 + 7); rw [pow_add 2 (g + 2)]; omega)
  have h3 := (monotoneNatOfLeSuccAddBoundLe (show 2 ≤ 3 by norm_num) (g + 1 + 8)).trans valuationLtOne.low
  have h4 := Nat.pow_lt_pow_left h1 two_ne_zero
  rw [pow_add, pow_mul] at h2
  have m : M ^ (2 * g) ≤ R := (Nat.pow_le_pow_right (by omega) (by omega)).trans (valuationLtOne.le.2.trans hb)
  have a : ∀ j, Le j R R := fun _ => Le.subInProof_2 le_rfl
  have g1 : Le 0 R (g + 1) := Le.subInProof_2 (valuationLtOne.subalgebraBound_2.trans hb)
  have r1 : Le 0 R r := Le.subInProof_2 (by omega)
  have oneMemPow : Le 2 R (o + 1) := Le.add ((r1.mul r1).lamInProof_2 ho) Le.ackBound
  have m1 : Le 2 R (M ^ (g + g) * ((g + 1) * (g + 1))) := (Le.subInProof_2 (two_mul g ▸ m)).mul (g1.mul g1)
  have n1 : Le 4 R n := (Le.add (Le.mul (Le.pow g1 Le.ackBound) (Le.subInProof_2 m)) Le.ackBound : Le 4 R ((g + 1) ^ 2 * M ^ (2 * g) + 2)).lamInProof_2 hn
  exact ⟨by omega, up (integralBoundEqMin hR (Le.mul Le.ackBound ((a 0).mul (a 0)) : Le 2 R (9 * (R * R))).mono),
    up (integralBoundEqMin hR (((oneMemPow.mono (k := 5)).mul (((m1.add m1).mono (k := 4)).add n1)).add (oneMemPow.mono (k := 6))).mono)⟩

theorem differentiableAtGt_10 (schemeSetting : ExpSymExpCondition) (mvPolynomialSubring : SubmoduleNonnegativeCondition) {M : ℕ} (hM : submoduleInProof_23 g M) (d : subringInProof_17 g M) {v : submoduleInProof_9 g} (hvImpl : v ∈ mvPowerSeries g) :
    DifferentiableAt ℝ (fun v => finsuppAntidiagIffDegree M d (v, 0)) v := by
  have t : ∀ i : Option (Fin g), ExpExpSymCondition (aevalEqZero i) := fun i => by cases i; exacts [expSym_11 schemeSetting, expSymGt schemeSetting _]
  exact (((inrInl_12 schemeSetting M d.1).analyticAtGtPolynomial _ (mulEqHasAntidiagonal_2 schemeSetting (mulEqHasAntidiagonal_2 schemeSetting (t d.2.1) (t d.2.2)) (expSymSingle schemeSetting 0)) _ (vMembership_6 schemeSetting hvImpl)).fun_div
    ((intermediateFieldInProof_35 schemeSetting hM 0 0).analyticAtGtPolynomial 1 (expSym_11 schemeSetting) _ (vMembership_6 schemeSetting hvImpl)) (intermediateFieldNeZero_3 mvPolynomialSubring hM hvImpl 0)).differentiableAt.restrictScalars ℝ

theorem rangeExactsLim (schemeSetting : ExpSymExpCondition) (elimEqMonomial : IntermediateFieldInrInlCondition) (mvPolynomialSubring : SubmoduleNonnegativeCondition) (adj : OneTraceCondition) (cls : SubringNumberFieldCondition) (casesOnInProof_4 : SubmoduleSubmoduleExtCondition) : SubgroupSubringCondition_2 := by
  intro schemeSettingLim ch mvPolynomialEqT nz coe rangeExacts degreeEqPow lim g r M b R valuationLtOne hb hr
  classical
  have hM1 : submoduleInProof_23 (g + 1) M := ⟨valuationLtOne.low, dvd_trans ⟨16, rfl⟩ valuationLtOne.dvd⟩
  have hM : submoduleInProof_23 g M := ⟨(succPowLePowRightLe 3 (by omega)).trans valuationLtOne.low, hM1.2⟩
  obtain ⟨Λ, _, _, L, T, t1, t2, t3Impl, univPiFinset, ltOfLeOfNeSubAddCancel, powBoundInProof_10, submoduleIffSubalgebra⟩ := schemeSettingLim.2 _ M b valuationLtOne
  obtain ⟨I, _, _, Y, y1Impl, y2, hRLeY, maxInProof, ofRealInv, hAddEqCastAdd⟩ := ch g r
  obtain ⟨ν, _, den, j1Impl, j2Impl, hValuationSubringGtPowerSeries⟩ := rangeExacts g M hM
  have cs : ∀ n, Fintype.card (matrixInProof_34 n) ≤ n * n := fun n => by
    simpa using Fintype.card_subtype_le fun p : Fin n × Fin n => p.1 ≤ p.2
  obtain ⟨n1, n2Impl, toNNRealSubmodule⟩ := topEqLam valuationLtOne hb hr j1Impl (cs r)
  have intermediateFieldFrame : 65536 ≤ R := valuationLtOne.factorialBound.mono hb
  have matrixGeneralLinearGroup_2 : g + 1 ≤ R := valuationLtOne.subalgebraBound_2.trans hb
  have CoreConditionGeneralPosition : M ≤ R := valuationLtOne.le.1.trans hb
  have dEqAdd : 65536 * R ≤ R * R := Nat.mul_le_mul_right R intermediateFieldFrame
  have e3Impl : E 3 b ≤ E 4 R := up (stepIffWIdentityLe 3 hb)
  have e4 : E 4 b ≤ E 4 R := stepIffWIdentityLe 4 hb
  have e8 : E 4 R ≤ E 8 R := monotoneNatOfLeSuccXBoundLe (by norm_num) R
  have spanBoundSubmodule : Fintype.card I ≤ 2 * (R * R) := y1Impl.trans (Nat.mul_le_mul_left 2 (sq R ▸ Nat.pow_le_pow_left hr 2))
  generalize E 8 R = B' at e8 ⊢
  generalize E 4 R = B at n2Impl toNNRealSubmodule e3Impl e4 e8
  choose Φ cf hΦ using degreeEqPow g M _ hM1 n1
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 6 * (g + 2) ^ 2 := ⟨_, rfl⟩
  have K1 : ((6 * (g + 2) ^ 2 : ℕ) : ℝ) = K := by rw [hK]; push_cast; rfl
  have K0 : (K : ℂ) ≠ 0 := ofReal_ne_zero.2 (by rw [hK]; positivity)
  rw [← ofReal_natCast, K1] at hΦ
  have subIsSymm : ∀ x, sym (isTranscendenceBasisEqTrdeg (rankLeMinpoly (Y x))) = rankLeMinpoly (Y x) := fun x => symIdentity_2 (ofRealInv x).2.1.1
  have fractionRingAlgebraMap : ∀ x, isTranscendenceBasisEqTrdeg (rankLeMinpoly (Y x)) ∈ mvPowerSeries g := fun x => schemeSettingLim.1 _ _ ((subIsSymm x).symm ▸ (ofRealInv x).2.1)
  have jd : ∀ k x, (isTranscendenceBasisEqTrdeg (rankLeMinpoly (Y x)), (2 * Real.pi * Complex.I) • aevalIdentity_14 k (Y x)) ∈ JdImpl g M := fun k x =>
    let ⟨α, a1, a2, _⟩ := box (ofRealInv x) k; ⟨fractionRingAlgebraMap x, nz g M hM _ (fractionRingAlgebraMap x) _ α a1 ((subIsSymm x).symm ▸ a2)⟩
  have w1Impl : ∀ p, StdElimCondition (submoduleInProof_190 I) (3 * g + 9) fun x => isTranscendenceBasisEqTrdeg (rankLeMinpoly (Y x)) p := fun p => maxInProof _ _
  have w2Impl : ∀ (z : ℂ) k i, StdElimCondition (submoduleInProof_190 I) (3 * g + 9) fun x => (z • aevalIdentity_14 k (Y x)) i := fun z k i => mulGt_10 z (by
    obtain ⟨o, _ | _⟩ := k
    exacts [zGt _ 0, sumGt_6 univ fun j => addGtMul (maxInProof _ _) (zGt 0 (valuationStrictBound o j))])
  have submoduleExpSym : ∀ k, StdElimCondition (submoduleInProof_190 I) (3 * g + 9) fun x => valuationSubringInProof_3 k (Y x) := fun k => by
    obtain ⟨o, _ | _⟩ := k
    exacts [sumGt_6 univ fun i => mulGt_10 (valuationStrictBound o i) (sumGt_6 univ fun j => addGtMul (maxInProof _ _) (zGt 0 (valuationStrictBound o j))), zGt _ 0]
  have submoduleInProof_20 : ∀ k, StdElimCondition (submoduleInProof_190 I) (3 * g + 9) fun x => valuationSubringInProof_3 k (Y x) / K ^ 2 := fun k => by
    simpa only [div_eq_inv_mul] using mulGt_10 ((K : ℂ) ^ 2)⁻¹ (submoduleExpSym k)
  have pc := fun k a => submoduleExtIdentity_2 (fun p => (submoduleExt_3 casesOnInProof_4 (w1Impl p) y2).1) (fun i => (submoduleExt_3 casesOnInProof_4 (w2Impl _ k i) y2).1)
    fun x => (hValuationSubringGtPowerSeries a).1 _ (jd k x)
  have valuationLtOne_3 := fun k => submoduleExtIdentity (submoduleExt_3 casesOnInProof_4 (submoduleExpSym k) y2).1
  have hs := fun x k l h => vMembership_6 schemeSetting (schemeSettingLim.1 _ _ (symInProof mvPolynomialEqT (ofRealInv x) k (l := l) hK h))
  obtain ⟨L₁, a1, a2, a3, -⟩ := (casesOnInProof_4 I (submoduleInProof_190 I) 0 0 0 0).2.2.2.2 _ fun (a : (Option (matrixInProof_34 r) × Bool) × subringInProof_17 g M) x =>
    ex (valuationSubringInProof_3 a.1 (Y x) / 2) * finsuppAntidiagIffDegree M a.2 (isTranscendenceBasisEqTrdeg (rankLeMinpoly (Y x)), (2 * Real.pi * Complex.I) • aevalIdentity_14 a.1 (Y x))
  have s1 : ∀ a : (Option (matrixInProof_34 r) × Bool) × subringInProof_17 g M, ContDiffSubmoduleExtCondition fun x =>
      ex (valuationSubringInProof_3 a.1 (Y x) / 2) * finsuppAntidiagIffDegree M a.2 (isTranscendenceBasisEqTrdeg (rankLeMinpoly (Y x)), (2 * Real.pi * Complex.I) • aevalIdentity_14 a.1 (Y x)) :=
    fun a k => ((valuationLtOne_3 a.1).1 k).mul ((pc a.1 (.inl (.inr a.2))).1 k)
  have k1Impl := lim I Λ _ _ _ L L₁ 10 B T
    (fun q k x => natDegreeEqQ (isTranscendenceBasisEqTrdeg (rankLeMinpoly (Y x))) ((K : ℂ)⁻¹ • aevalIdentity_14 k (Y x)) (valuationSubringInProof_3 k (Y x) / K ^ 2 + (-Real.log q / Real.pi : ℝ) * Complex.I))
    (fun q a v => Real.exp (Real.pi * (-Real.log q / Real.pi) * K ^ 2) * ∑ d, cf a d * finsuppAntidiagIffDegree M d (v, 0)) _
    (fun a p => Φ a.2 (natDegreeEqQ (isTranscendenceBasisEqTrdeg (rankLeMinpoly (Y p.1))) ((K : ℂ)⁻¹ • aevalIdentity_14 a.1 (Y p.1)) (valuationSubringInProof_3 a.1 (Y p.1) / K ^ 2), p.2))
    (by omega) (leRfl_10 t2 e3Impl) t3Impl (by omega) (by
      have := (cs r).trans (Nat.mul_le_mul (show r ≤ R by omega) (show r ≤ R by omega))
      simp only [Fintype.card_prod, Fintype.card_option, Fintype.card_bool]; omega)
    (by have := (cs (g + 1)).trans (Nat.mul_le_mul matrixGeneralLinearGroup_2 matrixGeneralLinearGroup_2); omega) t1 (fun p => addMem (powBoundInProof_10 p) e3Impl) (fun t => (univPiFinset t).2)
    (fun q k p => addMem (lastCasesGt mvPolynomialEqT w1Impl (w2Impl _ k) (addGt_21 (submoduleInProof_20 k) (zGt _ _)) p) (by omega))
    (fun q a => ⟨mulGt_10 _ (sumGt_6 _ fun d => mulGt_10 _ (addMem (submoduleIffSubalgebra d) e4)), fun t =>
      .const_mul (.fun_sum fun d _ => .const_mul (differentiableAtGt_10 schemeSetting mvPolynomialSubring hM1 d (univPiFinset t).1) _) _⟩) s1
    (fun a x => by
      obtain ⟨u1, primrecGtUnpair⟩ := (hΦ a.2 _ _ _).1 (fractionRingAlgebraMap x) ⟨_, hs x a.1 _ le_rfl⟩
      refine ⟨u1.comp (x, 0) (((contDiff_pi.2 fun p => (submoduleExt_3 casesOnInProof_4 (lastCasesGt mvPolynomialEqT w1Impl (w2Impl _ a.1) (submoduleInProof_20 a.1) p) y2).1 1).comp
        contDiff_fst).prodMk contDiff_snd).contDiffAt, primrecGtUnpair.trans ?_⟩
      rw [mul_div_cancel₀ _ (pow_ne_zero 2 K0), smul_smul, mul_inv_cancel_right₀ K0])
    (fun x₀ => by
      refine (eventually_congr (.of_forall fun p => imp_forall_iff)).2 (eventually_all.2 fun k => ?_)
      obtain ⟨h, hh⟩ : ∃ h : (I → ℝ) → ℝ, h = fun x => 2 * ∑ i, ∑ j, |(rankLeMinpoly (Y x) i j).im| + 1 - (valuationSubringInProof_3 k (Y x)).im / K ^ 2 :=
        ⟨_, rfl⟩
      have ch : Continuous h := hh ▸ ((continuous_const.mul (continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ =>
        (continuous_im.comp ((submoduleExt_3 casesOnInProof_4 (maxInProof _ _) y2).1 0).continuous).abs)).add continuous_const).sub
          ((continuous_im.comp ((submoduleExt_3 casesOnInProof_4 (submoduleExpSym k) y2).1 0).continuous).div_const _)
      filter_upwards [(ch.comp continuous_fst).continuousAt.eventually_lt continuousAt_const (lt_add_one (h x₀)),
        continuous_snd.continuousAt.eventually_lt continuousAt_const (Real.exp_pos (-((h x₀ + 1) * Real.pi)))] with p p1 p2 p0
      have hl : h p.1 ≤ -Real.log p.2 / Real.pi := p1.le.trans ((le_div_iff₀ Real.pi_pos).2
        (le_neg.1 ((Real.log_le_iff_le_exp p0).2 p2.le)))
      rw [hh] at hl
      refine ⟨ltOfLeOfNeSubAddCancel _ (symInProof mvPolynomialEqT (ofRealInv _) k hK hl), fun a => Eq.trans ?_ ((hΦ a _ _ _).2 _ (hs _ k _ hl))⟩
      rw [mul_div_cancel₀ _ Real.pi_ne_zero, neg_neg, Real.exp_log p0]) a1
  obtain ⟨L₂, c1, c2, c3Impl, ofNatCond⟩ := (casesOnInProof_4 I (submoduleInProof_190 I) B 0 0 0).2.2.2.2 (Option (matrixInProof_34 r) × ((subringInProof_17 g M ⊕ subringInProof_17 g M) ⊕ ν) ⊕ Option (matrixInProof_34 r))
    (Sum.elim (fun a x => Sum.elim (prodEqMul M) (fun a p => (den a p)⁻¹) a.2
      (isTranscendenceBasisEqTrdeg (rankLeMinpoly (Y x)), (2 * Real.pi * Complex.I) • aevalIdentity_14 (a.1, true) (Y x))) fun o x => ex (valuationSubringInProof_3 (o, false) (Y x) / 2))
  have x0 : ex (0 / 2) = 1 := by simp [ex]
  have m1 : ∀ o a, StdElimCondition L₁ 1 fun x => prodEqMul M a (isTranscendenceBasisEqTrdeg (rankLeMinpoly (Y x)), (2 * Real.pi * Complex.I) • aevalIdentity_14 (o, true) (Y x)) := by
    rintro o (a | a)
    · simpa only [aevalIdentity_14, valuationSubringInProof_3, cond, smul_zero, show valuationStrictBound (r := r) none = 0 from rfl, zero_dotProduct, x0, one_mul, prodEqMul,
        Sum.elim_inl] using a3 ((none, false), a)
    · simpa only [valuationSubringInProof_3, cond, x0, one_mul, prodEqMul, Sum.elim_inr] using a3 ((o, true), a)
  have k2Impl := adjAddGt adj (by omega) k1Impl (fun f hf k => by
      rcases a1 f hf with u | ⟨a, rfl | rfl⟩
      exacts [(y2 f u).1 k, reCLM.contDiff.comp (s1 a k), imCLM.contDiff.comp (s1 a k)])
    (by simpa only [Fintype.card_sum, Fintype.card_prod, Fintype.card_option, Fintype.card_fun, Fintype.card_fin] using toNNRealSubmodule)
    (by
      rintro (a | o)
      exacts [(pc _ _).1, (valuationLtOne_3 _).1])
    (by
      rintro (⟨o, a | a⟩ | o)
      · exact ⟨_, _, addMem (m1 o a) (by omega), zGt _ 1, fun x => ⟨one_ne_zero, one_mul _⟩⟩
      · obtain ⟨⟨P, p1, p2⟩, p3Impl⟩ := j2Impl a
        exact ⟨_, _, zGt _ 1, addMem ((casesOnInProof_4 I L₁ 1 _ 0 0).2.2.2.1 _ _ P (m1 o) p1) (by omega), fun x => by
          rw [← p2 _ (jd _ x)]; exact ⟨p3Impl _ (jd _ x), mul_inv_cancel₀ (p3Impl _ (jd _ x))⟩⟩
      · obtain ⟨z, -, hz⟩ := elimEqMonomial g M 0 0 hM.aIdentity hM.starIdentity
        refine ⟨_, _, addMem (sumGt_6 univ fun d => mulGt_10 (z d) (a3 ((o, false), d, none, none))) (by omega), zGt _ 1,
          fun x => ⟨one_ne_zero, ?_⟩⟩
        have e : (fun u : expSym g => aevalEqZero none u * aevalEqZero none u * ez 0 u) = 1 := funext fun u => by simp [aevalEqZero, ez]
        simp only [aevalIdentity_14, cond, smul_zero, finsuppAntidiagIffDegree, e, mul_left_comm (z _), ← mul_sum, ← mul_div_assoc (z _), ← sum_div,
          ← hz 1 (expSym_11 schemeSetting) _ (vMembership_6 schemeSetting (fractionRingAlgebraMap x)), Sum.elim_inr]
        rw [mul_comm, P.powerSeries, div_self (intermediateFieldNeZero_3 mvPolynomialSubring hM (fractionRingAlgebraMap x) 0)])
    fun f hf => (c1 f hf).imp_left (a2 f)
  obtain ⟨CutOutInWeightContainsSpecial, hKc⟩ := cls I L₂ 14 B' (by omega) (by omega) (casesOnInProof (ofNatCond (casesOnInProof y2 (by omega)) (by
    rintro (a | o)
    · refine ⟨(pc _ _).1, fun j => ?_⟩
      have d := fun ξ => show StdElimCondition L₂ (M * 1) fun x => fderiv ℂ (Sum.elim (prodEqMul M) (fun a p => (den a p)⁻¹) a.2)
          (isTranscendenceBasisEqTrdeg (rankLeMinpoly (Y x)), (2 * Real.pi * Complex.I) • aevalIdentity_14 (a.1, true) (Y x)) ξ by
        obtain ⟨P, p1, p2⟩ := (hValuationSubringGtPowerSeries a.2).2 ξ
        rw [funext fun x => p2 _ (jd (a.1, true) x)]
        exact (casesOnInProof_4 I L₂ 1 M 0 0).2.2.2.1 _ _ P (fun b => c3Impl (.inl (a.1, b))) p1
      rw [Sum.elim_inl, (pc (a.1, true) a.2).2 j]
      exact addMem (addGt_21 (sumGt_6 _ fun p => addGtMul (addMemNegMem c2 ((submoduleExt_3 casesOnInProof_4 (w1Impl p) y2).2 j)) (d _))
        (sumGt_6 _ fun i => addGtMul (addMemNegMem c2 ((submoduleExt_3 casesOnInProof_4 (w2Impl _ _ i) y2).2 j)) (d _))) (by omega)
    · refine ⟨(valuationLtOne_3 _).1, fun j => ?_⟩
      rw [Sum.elim_inr, (valuationLtOne_3 (o, false)).2 j]
      exact addMem (mulGt_10 _ (addGtMul (c3Impl (.inr o)) (addMemNegMem c2 ((submoduleExt_3 casesOnInProof_4 (submoduleExpSym _) y2).2 j)))) (by omega))) e8) (leRfl_10 k2Impl e8)
  refine ⟨I, inferInstance, inferInstance, L₂, CutOutInWeightContainsSpecial, Y, fun x => (P.powerSeries M (isTranscendenceBasisEqTrdeg (rankLeMinpoly (Y x))))⁻¹, by omega, hKc,
    continuous_matrix fun i j => ((submoduleExt_3 casesOnInProof_4 (maxInProof i j) y2).1 0).continuous, hRLeY,
    fun x => ⟨⟨(ofRealInv x).1, show rankLeMinpoly (Y x) ∈ pNeEval g from subIsSymm x ▸ vMembership_6 schemeSetting (fractionRingAlgebraMap x)⟩, inv_ne_zero (intermediateFieldNeZero_3 mvPolynomialSubring hM (fractionRingAlgebraMap x) 0)⟩,
    hAddEqCastAdd R (hM.1.trans CoreConditionGeneralPosition), fun i j => addMem (addMemNegMem c2 (maxInProof i j)) (by omega), fun k => ?_⟩
  refine Eq.mp (congrArg _ (funext fun x => ?_))
    (addMem (addGtMul (c3Impl (.inr k.1)) (c3Impl (.inl (k.1, .inl (.inr (k.2, none, none)))))) (show 1 + 1 ≤ B' by omega))
  simp only [coe g r M _ k (ofRealInv x).1, Sum.elim_inl, Sum.elim_inr, prodEqMul, finsuppAntidiagIffDegree, aevalEqZero, Option.elim, one_mul, aevalIdentity_14, valuationSubringInProof_3, cond]
  ring

end MixedSiegelBounds.C.GroundNumberFieldCondition_5
