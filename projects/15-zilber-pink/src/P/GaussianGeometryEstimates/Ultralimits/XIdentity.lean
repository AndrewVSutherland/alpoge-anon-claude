module
public import P.GaussianGeometryEstimates.Ultralimits.AdmConstMulLeft
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.LogBound
import P.GaussianGeometryEstimates.Ultralimits.LamIdentity
import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.MatrixBound

@[expose] public section

open Filter Topology Asymptotics
open scoped NNReal
noncomputable section

namespace ArithmeticProofFramework.Ultralimits.OfBoundTransIsLittleOTheory
open TransIsBigOCeilLtAddOneTheory
variable {R : UltrafilterFilterAtTopUniformOnData} {S : IndepCondition R} {x x' : S.filterInProof_6} {y y' : ℕ → S.A.M.F}

theorem cBound_12 (h : S.InlCondition y x) (fin : ∀ i, S.A.IsFiniteStepGenerated (y' i)) {ρ : ℕ → ℕ} (lab : ∀ i, BinaryForms.IsIntegerStepWithin (y' i) (ρ i))
    (hρ : (fun i => (ρ i : ℝ)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ))
    (isOpenMemTarget : Tendsto (fun i => dist (y i) (y' i) / S.lam i) (R.U : Filter ℕ) (𝓝 0)) {c : ℝ}
    (height : ∀ ε > 0, ∀ᶠ i in (R.U : Filter ℕ), S.d.D (y' i) / ((S.lam i : ℝ) ^ 2 * R.J i) ≤ c + ε) :
    S.InlCondition y' x ∧ S.ht y' ≤ c := by
  have mean : (fun i => (y' i).firstMoment) =o[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) := by
    refine IsBigO.trans_isLittleO (.of_bound' (.of_forall fun i => ?_))
      (h.1.mean.abs_left.add (fEqFilter S isOpenMemTarget))
    have h₁ := abs_sub_abs_le_abs_sub (y' i).firstMoment (y i).firstMoment
    have h₂ := L2Filtration.subLeDist_2 (matrixIdentity_7 S.A) (y i) (y' i)
    rw [abs_sub_comm] at h₁
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    exact le_trans (by linarith) (le_abs_self _)
  have factorialBound : (fun i => S.d.D (y' i)) =O[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) ^ 2 * R.J i := by
    refine .of_bound (c + 1) ?_
    filter_upwards [height 1 one_pos, lamPos S] with i hi hs
    rw [Real.norm_of_nonneg (S.d.valueNonneg_4 (fin i)), Real.norm_of_nonneg hs.le]
    exact (div_le_iff₀ hs).1 hi
  have adm : S.IntegralIdentityLogCondition y' := ⟨fin, ⟨ρ, lab, hρ⟩, mean, factorialBound⟩
  exact ⟨h.rootFilter adm isOpenMemTarget, le_of_forall_pos_le_add fun ε hε =>
    le_of_tendsto (IndepCondition.IntegralIdentityLogCondition.tendstoBound_3 adm).1 (height ε hε)⟩

theorem xIdentity_115 (h : S.InlCondition y x) (h' : S.InlCondition y x') : x = x' := by
  obtain ⟨-, b, rfl⟩ := h
  obtain ⟨-, b', rfl⟩ := h'
  rfl

theorem tendstoGtDist_3 (h : S.InlCondition y x) {n : ℕ → ℕ}
    (approx : ∀ ε > 0, ∃ a, ∃ x' ∈ S.lamInProof_5 a, dist x x' < ε ∧
      ∀ᶠ i in (R.U : Filter ℕ), ⌈(a : ℝ) * S.lam i⌉₊ ≤ n i) :
    Tendsto (fun i => dist (y i) ((y i).truncate (n i)) / S.lam i) (R.U : Filter ℕ) (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a ha => .of_forall fun i => ha.trans_le
    (div_nonneg dist_nonneg (Nat.cast_nonneg _)), fun ε hε => ?_⟩
  obtain ⟨a, x', ⟨z, algebraMapEqSingle, hz⟩, close, hn⟩ := approx (ε / 3) (by positivity)
  filter_upwards [(h.tendstoGtDist algebraMapEqSingle).eventually (gt_mem_nhds close), hz, hn] with i h₁ h₂ h₃
  have w : (z i).LowStepFtopData ((n i : ℝ≥0) : ℝ) :=
    h₂.existsComputableEffectiveCase.mono (by rw [NNReal.coe_natCast]; exact_mod_cast h₃)
  have two := L2Filtration.distBound_53 (x := y i) w
  calc _ ≤ 2 * (dist (y i) (z i) / S.lam i) := by
        rw [mul_div_assoc']
        exact div_le_div_of_nonneg_right two (Nat.cast_nonneg _)
    _ < ε := by linarith

theorem existsLabRange (h : S.InlCondition y x) {n : ℕ → ℕ}
    (hn : (fun i => (n i : ℝ)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ))
    (approx : ∀ ε > 0, ∃ a, ∃ x' ∈ S.lamInProof_5 a, dist x x' < ε ∧
      ∀ᶠ i in (R.U : Filter ℕ), ⌈(a : ℝ) * S.lam i⌉₊ ≤ n i) :
    ∃ y', S.InlCondition y' x ∧ S.ht y' ≤ S.ht y ∧ ∀ i, BinaryForms.IsIntegerStepWithin (y' i) (n i) := by
  obtain ⟨ρ, lab, -⟩ := h.1.range
  have fin := fun i => (h.1.fin i).inlConditionLeDist (n i : ℝ≥0)
  have lab' := fun i => lowCeilLe (lab i) (n i)
  have low : ∀ ε > 0, ∀ᶠ i in (R.U : Filter ℕ),
      S.d.D ((y i).truncate (n i)) / ((S.lam i : ℝ) ^ 2 * R.J i) ≤ S.ht y + ε := fun ε hε => by
    filter_upwards [(IndepCondition.IntegralIdentityLogCondition.tendstoBound_3 (S := S) h.1).1.eventually
      (ge_mem_nhds (lt_add_of_pos_right _ hε)), lamPos S] with i hi hs
    exact (div_le_div_of_nonneg_right (S.d.negLeNegIntegralMonoLe (h.1.fin i) _) hs.le).trans hi
  obtain ⟨rep, le⟩ := cBound_12 h fin lab' hn (tendstoGtDist_3 h approx) low
  exact ⟨_, rep, le, lab'⟩

variable (S) in
theorem lamEqFilter_4 :
    (fun i => ((S.lam i ^ 2 : ℕ) : ℝ)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ) := by
  refine .of_bound' ?_
  filter_upwards [R.hU S.lamLeExp, oneBound_6 R] with i hi hJImpl
  have e : (R.J i ^ (1 / 20 : ℝ)) ^ 2 = R.J i ^ (1 / 10 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    norm_num
  rw [Real.norm_natCast, Nat.cast_pow, Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _), ← e]
  gcongr

theorem lamBound_51 (hx : x ∈ S.lamInProof) (h : S.InlCondition y x) :
    ∃ y', S.InlCondition y' x ∧ S.ht y' ≤ S.ht y ∧ ∀ i, BinaryForms.IsIntegerStepWithin (y' i) (S.lam i ^ 2) := by
  obtain ⟨-, hclImpl⟩ := hx
  refine existsLabRange h (n := fun i => S.lam i ^ 2) (lamEqFilter_4 S) fun ε hε => ?_
  obtain ⟨z, hz, close⟩ := Metric.mem_closure_iff.1 hclImpl ε hε
  obtain ⟨a, ha⟩ := Set.mem_iUnion.1 hz
  refine ⟨a, z, ha, close, ?_⟩
  filter_upwards [(tendstoGtLam_2 S).eventually_ge_atTop (a : ℝ)] with i hi
  refine Nat.ceil_le.2 ?_
  push_cast
  nlinarith [mul_le_mul_of_nonneg_right hi (Nat.cast_nonneg (α := ℝ) (S.lam i))]

private theorem tendstoBound_2 {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ atTop) {P : ℕ → ℕ → Prop}
    (hP : ∀ k, ∀ᶠ i in (U : Filter ℕ), P k i) :
    ∃ κ : ℕ → ℕ, ∀ K, ∀ᶠ i in (U : Filter ℕ), K ≤ κ i ∧ P (κ i) i := by
  classical
  refine ⟨fun i => Nat.findGreatest (fun K => ∀ j ≤ K, P j i) i, fun K => ?_⟩
  have all : ∀ᶠ i in (U : Filter ℕ), ∀ j ∈ {j | j ≤ K}, P j i :=
    (Set.finite_le_nat K).eventually_all.2 fun j _ => hP j
  filter_upwards [all, hU (eventually_ge_atTop K)] with i hi hIndexEqSubgroup
  exact ⟨Nat.le_findGreatest hIndexEqSubgroup hi, Nat.findGreatest_spec (P := fun K => ∀ j ≤ K, P j i) hIndexEqSubgroup hi _ le_rfl⟩

theorem cBound_9 (h : S.InlCondition y x) {c : ℝ}
    (approx : ∀ ε > 0, ∃ x' ∈ S.lamInProof, ∃ y', S.InlCondition y' x' ∧ dist x x' < ε ∧ S.ht y' < c + ε) :
    ∃ y', S.InlCondition y' x ∧ S.ht y' ≤ c := by
  have ε_pos : ∀ k : ℕ, (0 : ℝ) < 1 / ((k : ℝ) + 1) := fun k => by positivity
  choose x' powDvdIdeal y'' rep close low using fun k => approx _ (ε_pos k)
  choose z algebraMapEqSingle hz lab using fun k => lamBound_51 (powDvdIdeal k) (rep k)
  have good : ∀ k : ℕ, ∀ᶠ i in (R.U : Filter ℕ), dist (y i) (z k i) / S.lam i < 1 / ((k : ℝ) + 1) ∧
      S.d.D (z k i) / ((S.lam i : ℝ) ^ 2 * R.J i) < c + 1 / ((k : ℝ) + 1) := fun k =>
    ((h.tendstoGtDist (algebraMapEqSingle k)).eventually (gt_mem_nhds (close k))).and
      ((IndepCondition.IntegralIdentityLogCondition.tendstoBound_3 (S := S) (algebraMapEqSingle k).1).1.eventually (gt_mem_nhds ((hz k).trans_lt (low k))))
  obtain ⟨κ, hκ⟩ := tendstoBound_2 R.hU good
  have small : ∀ ε > 0, ∀ᶠ i in (R.U : Filter ℕ), dist (y i) (z (κ i) i) / S.lam i < ε ∧
      S.d.D (z (κ i) i) / ((S.lam i : ℝ) ^ 2 * R.J i) < c + ε := fun ε hε => by
    obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
    filter_upwards [hκ K] with i ⟨hi, h₁, h₂⟩
    have : 1 / ((κ i : ℝ) + 1) < ε := (Nat.one_div_le_one_div hi).trans_lt hK
    exact ⟨h₁.trans this, h₂.trans (by linarith)⟩
  exact ⟨_, cBound_12 h (fun i => (algebraMapEqSingle (κ i)).1.fin i) (fun i => lab (κ i) i) (lamEqFilter_4 S)
    (tendsto_order.2 ⟨fun a ha => .of_forall fun i => ha.trans_le (div_nonneg dist_nonneg (Nat.cast_nonneg _)),
      fun a ha => (small a ha).mono fun i hi => hi.1⟩) fun ε hε => (small ε hε).mono fun i hi => hi.2.le⟩

variable (S) in
theorem lipschitzWithInProof_6 (a : ℝ≥0) : LipschitzWith 1 (S.filterInProof_12 a) :=
  (separationQuotientUltrafilter.injectiveEqIsPushout _ 1 (S.lipschitzWithGtLam a) (S.existsFilter_2 a)).choose_spec.1

theorem xIdentity_56 {a : ℝ≥0} (h : S.InlCondition y x)
    (keep : ∀ᶠ i in (R.U : Filter ℕ), (y i).truncate (a * S.lam i) = y i) : S.filterInProof_12 a x = x := by
  have centre := h.tendstoGtLam.2.2
  obtain ⟨-, ⟨C, hC⟩, rfl⟩ := h
  have bdd : ∃ C, ∀ᶠ i in (R.U : Filter ℕ),
      |1 / (S.lam i : ℝ)| * dist ((y i).truncate (a * S.lam i)).shiftByNegFirstMoment 0 ≤ C := by
    refine ⟨C, hC.mono fun i hi => le_trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)) hi⟩
    simpa [TransIsBigOCeilLtAddOneTheory.existsFilter_2, L2Filtration.valueEqZero_42] using (S.lipschitzWithGtLam a i).dist_le_mul (y i) 0
  have e : S.filterInProof_12 a (separationQuotientUltrafilter.mk ⟨y, ⟨C, hC⟩⟩) = separationQuotientUltrafilter.mk ⟨_, bdd⟩ :=
    (separationQuotientUltrafilter.injectiveEqIsPushout _ 1 (S.lipschitzWithGtLam a) (S.existsFilter_2 a)).choose_spec.2 _ _ fun _ => rfl
  refine e.trans (separationQuotientUltrafilter.mk_eq_mkImpl.2 (centre.congr' ?_))
  filter_upwards [keep] with i hi
  show dist (y i) (y i).shiftByNegFirstMoment / S.lam i = |1 / (S.lam i : ℝ)| * dist ((y i).truncate (a * S.lam i)).shiftByNegFirstMoment (y i)
  rw [hi, lamIdentity_14, dist_comm]

theorem xIdentity_65 {a a' : ℝ≥0} (h : x ∈ S.lamInProof_5 a) (ha : a + 1 ≤ a') : S.filterInProof_12 a' x = x := by
  obtain ⟨y, rep, hy⟩ := h
  refine xIdentity_56 rep ?_
  filter_upwards [hy, lamBound_3 S] with i hi hl
  refine (hi.existsComputableEffectiveCase.mono ?_).lamIdentity_2
  have h₁ := Nat.ceil_lt_add_one (show 0 ≤ (a : ℝ) * S.lam i by positivity)
  have h₂ : (a : ℝ) + 1 ≤ a' := by exact_mod_cast ha
  have h₃ := mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg (α := ℝ) (S.lam i))
  push_cast
  nlinarith

end ArithmeticProofFramework.Ultralimits.OfBoundTransIsLittleOTheory
