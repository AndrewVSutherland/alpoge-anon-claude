module

public import P.GaussianGeometryEstimates.BoundedFiltrationIntegrals.ENNRealOfReal
public import P.GaussianGeometryEstimates.BoundedFiltrationIntegrals.Bound

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction L2Filtration RealValuedLattice

variable {K : Type}

theorem UnivFilterCondition.mulBoundInProof_73 {ι : Type} [Fintype ι] [Nonempty ι] {ν : ι → K} {π : ℝ}
    (hν : UnivFilterCondition ν π) {f : K → ℝ} (hf : ∀ s, 0 ≤ f s) {B : ℝ}
    (hB : ∀ T : Finset K, ∑ s ∈ T, f s ≤ B) : (𝔼 i, f (ν i)) ≤ π * B := by
  classical
  have hc : ∀ c, ((Finset.univ.filter fun i => ν i = c).card : ℝ) ≤ π * Fintype.card ι :=
    fun c => by convert hν c
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hp : 0 ≤ π * Fintype.card ι := (Nat.cast_nonneg _).trans (hc (ν (Classical.arbitrary ι)))
  rw [Fintype.expect_eq_sum_div_card, div_le_iff₀ hn, Finset.sum_comp]
  calc _ ≤ ∑ c ∈ Finset.univ.image ν, π * Fintype.card ι * f c :=
        Finset.sum_le_sum fun c _ => by
          rw [nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right (hc c) (hf c)
    _ ≤ π * B * Fintype.card ι := by
        rw [← Finset.mul_sum]; exact (mul_le_mul_of_nonneg_left (hB _) hp).trans_eq (by ring)

namespace SubBoundedLatticeHomData
variable [Field K] [Infinite K] {M : FiniteMassSubmoduleSystem.{0} K} {hM : M.mass = 1} (L : SubBoundedLatticeHomData M hM)

theorem botMapBot : BotTopRankBoundIntegralEqIntegral L.dg where
  bot := by rw [← map_bot L.coeffEqSupport, L.valueEqZero_43]
  top := by rw [← TopHomClass.map_top L.coeffEqSupport, L.valueEqZero_43]
  sub x y := by simpa using L.drop x y ∅
  rankBound_2 := L.cBound_2

theorem botIdentity_27 (s : K) : L.ev s ⊥ = ⊥ := by
  rw [← map_bot L.coeffEqSupport, L.hUIdentity]

def logInProof (s : K) (x y : L.S) : ℝ := val (L.ev s x ⊓ L.ev s y) - val (x ⊓ y)

theorem logNonneg_7 (s : K) (x y : L.S) : 0 ≤ L.logInProof s x y := by
  rw [logInProof, sub_nonneg, ← L.aevalEqEval_2 s (x ⊓ y)]
  exact RealValuedLattice.strictMonotoneLe (le_inf ((L.ev s).monotone inf_le_left) ((L.ev s).monotone inf_le_right))

variable {L} in
theorem eNNRealAddNeTopNe {x y : L.S} (hx : L.dg x ≠ ∞) (hy : L.dg y ≠ ∞) :
    L.dg (x ⊔ y) ≠ ∞ ∧ L.dg (x ⊓ y) ≠ ∞ := by
  have h := L.drop x y ∅
  rw [Finset.sum_empty, add_zero] at h
  exact ENNReal.add_ne_top.1 (ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hx, hy⟩) h)

variable {L} in
theorem logLeToReal {x y : L.S} (hx : L.dg x ≠ ∞) (hy : L.dg y ≠ ∞) (T : Finset K) :
    ∑ s ∈ T, L.logInProof s x y ≤
    (L.dg x).toReal + (L.dg y).toReal - (L.dg (x ⊔ y)).toReal - (L.dg (x ⊓ y)).toReal := by
  obtain ⟨h₁, h₂⟩ := eNNRealAddNeTopNe hx hy
  have h : L.dg (x ⊔ y) + L.dg (x ⊓ y) + ∑ s ∈ T, ENNReal.ofReal (L.logInProof s x y) ≤ L.dg x + L.dg y :=
    L.drop x y T
  rw [← ENNReal.toReal_le_toReal (by simp [*]) (by simp [*]),
    ENNReal.toReal_add (by simp [*]) (by simp),
    ENNReal.toReal_add h₁ h₂, ENNReal.toReal_sum fun _ _ => ENNReal.ofReal_ne_top,
    ENNReal.toReal_add hx hy] at h
  simp only [ENNReal.toReal_ofReal (L.logNonneg_7 _ x y)] at h
  linarith

section BoundCondition
variable {L} {ξ : L2Filtration L.S} {R : ℝ}

theorem stepDistinct_2 (h : L.stepSub_2 ξ ≠ ∞) : ∀ᵐ a, L.dg (ξ.step a) ≠ ∞ :=
  (ae_lt_top ((botMapBot L).measurableGtStep ξ) h).mono fun _ h => h.ne

theorem integrableGtStep_12 (h : L.stepSub_2 ξ ≠ ∞) : Integrable fun a => (L.dg (ξ.step a)).toReal :=
  integrable_toReal_of_lintegral_ne_top ((botMapBot L).measurableGtStep ξ).aemeasurable h

private theorem supportSubsetIoc (hξ : StepCondition ξ R) :
    (Function.support fun a => (L.dg (ξ.step a)).toReal) ⊆ Ioc (-R) R := by
  intro a ha
  refine ⟨lt_of_not_ge fun h => ha ?_, le_of_not_gt fun h => ha ?_⟩
  · simp [hξ.stepEqTop_2 h, (botMapBot L).top]
  · simp [hξ.2 a h, (botMapBot L).bot]

theorem stepEqStepSub (hξ : StepCondition ξ R) (h : L.stepSub_2 ξ ≠ ∞) :
    ∫ a in -R..R, (L.dg (ξ.step a)).toReal = (L.stepSub_2 ξ).toReal := by
  rw [intervalIntegral.integral_eq_integral_of_support_subset (supportSubsetIoc hξ), stepSub_2,
    integral_toReal ((botMapBot L).measurableGtStep ξ).aemeasurable
      ((stepDistinct_2 h).mono fun _ h => h.lt_top)]

theorem stepSubDistinct (hξ : StepCondition ξ R) (fin : ∀ a, L.dg (ξ.step a) ≠ ∞)
    (int : IntervalIntegrable (fun a => (L.dg (ξ.step a)).toReal) volume (-R) R) :
    L.stepSub_2 ξ ≠ ∞ := by
  have e : L.stepSub_2 ξ = ∫⁻ a, ENNReal.ofReal (L.dg (ξ.step a)).toReal :=
    lintegral_congr fun a => (ENNReal.ofReal_toReal (fin a)).symm
  rw [e]; exact ((integrableOn_iff_integrable_of_support_subset (supportSubsetIoc hξ)).1
    int.1).lintegral_lt_top.ne

theorem stepSubBound (A : ℝ≥0) (ξ : L2Filtration L.S) : L.stepSub_2 (ξ.truncate A) ≤ L.stepSub_2 ξ :=
  lintegral_mono fun a => by
    rw [stepIdentity]
    split_ifs <;> simp [(botMapBot L).top, (botMapBot L).bot]

end BoundCondition

variable {ι : Type} [Fintype ι] [Nonempty ι] (ν : ι → K) (ϑ : ℝ) (z : ι → M.F) {π R : ℝ}

def lab (x : L.S) : ℝ := 𝔼 i, conePairing (z i) (ofLatticeElement (L.ev (ν i) x))

def eReal_6 (x : L.S) : EReal := if L.dg x = ∞ then ⊥ else (L.lab ν z x - ϑ * (L.dg x).toReal : ℝ)

variable {z}

theorem lab_11 (hR : 0 ≤ R) (hz : ∀ i, StepCondition (z i) R) : BotAbsLeIioInsertData R (L.lab ν z) where
  bot := by
    have h0 : ∀ i, conePairing (z i) (ofLatticeElement (⊥ : M.Sub Unit)) = 0 := fun i => ((hz i).botValBotGt hR).bot
    simp [lab, L.botIdentity_27, h0]
  abs_le {V W} h := by
    have b : ∀ i, |conePairing (z i) (ofLatticeElement (L.ev (ν i) W)) - conePairing (z i) (ofLatticeElement (L.ev (ν i) V))| ≤
        R * (val W - val V) := fun i => by
      simpa only [L.aevalEqEval_2] using ((hz i).botValBotGt hR).abs_le ((L.ev (ν i)).monotone h)
    rw [lab, lab, ← Finset.expect_sub_distrib, abs_le]
    constructor
    · simpa using Finset.expect_le_expect (s := Finset.univ) fun i _ => (abs_le.1 (b i)).1
    · simpa using Finset.expect_le_expect (s := Finset.univ) fun i _ => (abs_le.1 (b i)).2

private theorem matrixBound_205 {y : M.F} (hR : 0 ≤ R) (hy : StepCondition y R) (s : K) (x x' : L.S) :
    conePairing y (ofLatticeElement (L.ev s x)) + conePairing y (ofLatticeElement (L.ev s x')) ≤
      conePairing y (ofLatticeElement (L.ev s (x ⊔ x'))) + conePairing y (ofLatticeElement (L.ev s (x ⊓ x'))) + 2 * R * L.logInProof s x x' := by
  set a := L.ev s x
  set b := L.ev s x'
  have hi := fun V => intervalIntegrableGtStep y V (-R) R
  have hs := intervalIntegral.integral_mono_on (by linarith : -R ≤ R) ((hi a).add (hi b))
    ((hi (a ⊔ b)).add (hi (a ⊓ b))) fun c _ => addBound_41 (y.step c) a b
  rw [intervalIntegral.integral_add (hi a) (hi b),
    intervalIntegral.integral_add (hi _) (hi _)] at hs
  have hm : conePairing y (ofLatticeElement a) + conePairing y (ofLatticeElement b) ≤ conePairing y (ofLatticeElement (a ⊔ b)) + conePairing y (ofLatticeElement (a ⊓ b)) := by
    simp only [hy.matrixEqRange_2 hR]
    nlinarith [RealValuedLattice.val_sup_add_val_inf a b]
  have h₁ := (abs_le.1 ((hy.botValBotGt hR).abs_le ((L.ev s).monotone.le_map_sup x x'))).1
  have h₂ := (abs_le.1 ((hy.botValBotGt hR).abs_le ((L.ev s).monotone.map_inf_le x x'))).2
  have e₁ : val (L.ev s (x ⊔ x')) - val (a ⊔ b) = L.logInProof s x x' := by
    rw [logInProof, L.aevalEqEval_2]
    linarith [RealValuedLattice.val_sup_add_val_inf a b, RealValuedLattice.val_sup_add_val_inf x x', L.aevalEqEval_2 s x, L.aevalEqEval_2 s x']
  have e₂ : val (a ⊓ b) - val (L.ev s (x ⊓ x')) = L.logInProof s x x' := by rw [logInProof, L.aevalEqEval_2]
  rw [e₁] at h₁
  rw [e₂] at h₂
  linarith

variable {ν ϑ}

omit [Nonempty ι] in
theorem eRealEqLab {x : L.S} (h : L.dg x ≠ ∞) :
    L.eReal_6 ν ϑ z x = (L.lab ν z x - ϑ * (L.dg x).toReal : ℝ) := by
  simp [eReal_6, h]

omit [Nonempty ι] in
theorem eRealEqLab_2 : L.eReal_6 ν ϑ z ⊤ = L.lab ν z ⊤ := by
  simp [eReal_6, (botMapBot L).top]

omit [Nonempty ι] in
theorem eRealLeLab (hValuePos_4 : 0 ≤ ϑ) (x : L.S) : L.eReal_6 ν ϑ z x ≤ L.lab ν z x := by
  unfold eReal_6
  split_ifs
  · exact bot_le
  · exact EReal.coe_le_coe_iff.2 (sub_le_self _ (mul_nonneg hValuePos_4 ENNReal.toReal_nonneg))

private theorem eRealBound (hν : UnivFilterCondition ν π) (hR : 0 ≤ R) (hπ : 2 * R * π ≤ ϑ)
    (hz : ∀ i, StepCondition (z i) R) (x y : L.S) :
    L.eReal_6 ν ϑ z x + L.eReal_6 ν ϑ z y ≤ L.eReal_6 ν ϑ z (x ⊔ y) + L.eReal_6 ν ϑ z (x ⊓ y) := by
  rcases eq_or_ne (L.dg x) ∞ with hx | hx
  · simp [eReal_6, hx]
  rcases eq_or_ne (L.dg y) ∞ with hy | hy
  · simp [eReal_6, hy]
  obtain ⟨h₁, h₂⟩ := eNNRealAddNeTopNe hx hy
  rw [L.eRealEqLab hx, L.eRealEqLab hy, L.eRealEqLab h₁, L.eRealEqLab h₂, ← EReal.coe_add,
    ← EReal.coe_add, EReal.coe_le_coe_iff]
  have hl : L.lab ν z x + L.lab ν z y ≤
      L.lab ν z (x ⊔ y) + L.lab ν z (x ⊓ y) + 2 * R * 𝔼 i, L.logInProof (ν i) x y := by
    simp only [lab, ← Finset.expect_add_distrib, Finset.mul_expect]
    exact Finset.expect_le_expect fun i _ => L.matrixBound_205 hR (hz i) (ν i) x y
  have hD := hν.mulBoundInProof_73 (f := fun s => L.logInProof s x y) (L.logNonneg_7 · x y) (logLeToReal hx hy)
  have h0 := logLeToReal hx hy ∅
  rw [Finset.sum_empty] at h0
  nlinarith [mul_le_mul_of_nonneg_left hD (by linarith : 0 ≤ 2 * R),
    mul_le_mul_of_nonneg_right hπ h0]

private theorem upperSemicontinuousMetricSpace (hValuePos_4 : 0 < ϑ) (hR : 0 ≤ R) (hz : ∀ i, StepCondition (z i) R) :
    @UpperSemicontinuous L.S _ (RealValuedLattice.metricSpaceInProof (L := L.S)).toUniformSpace.toTopologicalSpace _
      (L.eReal_6 ν ϑ z) := by
  let _ := RealValuedLattice.metricSpaceInProof (L := L.S)
  have e : L.eReal_6 ν ϑ z =
      fun x => ⨅ N : ℕ, ((L.lab ν z x - ϑ * (eNNRealOfReal L.dg N x).toReal : ℝ) : EReal) := by
    funext x
    refine le_antisymm (le_iInf fun N => by
      unfold eReal_6
      split_ifs with h
      exacts [bot_le, EReal.coe_le_coe_iff.2 (sub_le_sub_left (mul_le_mul_of_nonneg_left
        (ENNReal.toReal_mono h (iInfLeOfLeLe _ N x)) hValuePos_4.le) _)])
      (le_of_forall_gt_imp_ge_of_dense fun c hc => ?_)
    obtain ⟨t, ht, htc⟩ := EReal.lt_iff_exists_real_btwn.1 hc
    obtain ⟨N, hN⟩ : ∃ N : ℕ, (L.lab ν z x - t) / ϑ < (eNNRealOfReal L.dg N x).toReal := by
      rcases lt_or_ge ((L.lab ν z x - t) / ϑ) 0 with hs | hs
      · exact ⟨0, hs.trans_le ENNReal.toReal_nonneg⟩
      have : ENNReal.ofReal ((L.lab ν z x - t) / ϑ) < L.dg x := by
        rcases eq_or_ne (L.dg x) ∞ with h | h
        · rw [h]; exact ENNReal.ofReal_lt_top
        rw [L.eRealEqLab h, EReal.coe_lt_coe_iff] at ht
        rw [ENNReal.ofReal_lt_iff_lt_toReal hs h, div_lt_iff₀ hValuePos_4]
        linarith
      rw [← (botMapBot L).leAntisymmISupLeEq x, lt_iSup_iff] at this
      obtain ⟨N, hN⟩ := this
      exact ⟨N, (ENNReal.ofReal_lt_iff_lt_toReal hs ((botMapBot L).neTopOfLeNeTopBotNe N x)).1 hN⟩
    rw [div_lt_iff₀ hValuePos_4] at hN
    exact (iInf_le _ N).trans (le_trans (EReal.coe_le_coe_iff.2 (by linarith)) htc.le)
  rw [e]
  refine upperSemicontinuous_iInf fun N => (continuous_coe_real_ereal.comp ?_).upperSemicontinuous
  refine LipschitzWith.continuous (K := ⟨R + ϑ * N, add_nonneg hR (mul_nonneg hValuePos_4.le N.cast_nonneg)⟩)
    (LipschitzWith.of_dist_le_mul fun x y => ?_)
  have a := (L.lab_11 ν hR hz).subLeMul x y
  have b := ((botMapBot L).toRealGt N).evalBoundInProof x y
  have c := ((botMapBot L).toRealGt N).evalBoundInProof y x
  rw [supCommInfCommEq] at c
  change |_ - _| ≤ (R + ϑ * N) * rankDistance x y
  rw [abs_le] at a ⊢
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left b hValuePos_4.le, mul_le_mul_of_nonneg_left c hValuePos_4.le]

private theorem eRealLeSum {κ : Type*} (s : Finset κ) (w : κ → ℝ≥0) {d : κ → EReal}
    {g : κ → ℝ} (h : ∀ i, d i ≤ g i) :
    ∑ i ∈ s, ((w i : ℝ) : EReal) * d i ≤ (∑ i ∈ s, w i * g i : ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, EReal.coe_add, EReal.coe_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (h i) (EReal.coe_nonneg.2 (w i).coe_nonneg)) ih

theorem labDistinct (hν : UnivFilterCondition ν π) (hValuePos_4 : 0 < ϑ) (hR : 0 ≤ R) (hπ : 2 * R * π ≤ ϑ)
    (hz : ∀ i, StepCondition (z i) R) :
    ∃ h : L2Filtration L.S, StepCondition h R ∧
      (∀ x, L.dg x ≠ ∞ → L.lab ν z x - ϑ * (L.dg x).toReal ≤ conePairing (ofLatticeElement x) h) ∧
      ∀ a, L.dg (h.step a) ≠ ∞ ∧
        L.lab ν z (h.step a) - ϑ * (L.dg (h.step a)).toReal = conePairing (ofLatticeElement (h.step a)) h := by
  have hg := L.lab_11 ν hR hz
  have hb : L.eReal_6 ν ϑ z ⊥ = 0 := by simp [eReal_6, (botMapBot L).bot, hg.bot]
  obtain ⟨h, hle, heq⟩ := degBoundInProof_10 (L.eReal_6 ν ϑ z) hb (by rw [L.eRealEqLab_2]; exact EReal.coe_ne_bot _)
    (fun a => ne_top_of_le_ne_top (EReal.coe_ne_top _) (L.eRealLeLab hValuePos_4.le a))
    (L.eRealBound hν hR hπ hz) (L.upperSemicontinuousMetricSpace hValuePos_4 hR hz) (3 * R) fun n S w c x hS hx => by
      refine (EReal.sub_le_sub (eRealLeSum _ w fun i => L.eRealLeLab hValuePos_4.le (S i))
        le_rfl).trans ?_
      rw [L.eRealEqLab_2, ← EReal.coe_mul, ← EReal.coe_sub, EReal.coe_le_coe_iff]
      exact hg.bound hR L.hOneIdentity_3 hS w c x hx
  refine ⟨h, hg.eqTopIffLeIInf_2 ?_ fun a => ?_, fun x hx => ?_, fun a => ?_⟩
  · simpa [L.eRealEqLab_2] using hle ⊤
  · exact EReal.coe_le_coe_iff.1 ((heq a).symm.le.trans (L.eRealLeLab hValuePos_4.le _))
  · exact EReal.coe_le_coe_iff.1 ((L.eRealEqLab hx).symm.trans_le (hle x))
  · have hd : L.dg (h.step a) ≠ ∞ := fun hd => by simpa [eReal_6, hd] using heq a
    exact ⟨hd, EReal.coe_eq_coe_iff.1 ((L.eRealEqLab  hd).symm.trans (heq a))⟩

end SubBoundedLatticeHomData

end ArithmeticProofFramework.ResidueGeometry
