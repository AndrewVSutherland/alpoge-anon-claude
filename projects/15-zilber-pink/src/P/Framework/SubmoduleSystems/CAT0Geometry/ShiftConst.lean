module

public import P.Framework.SubmoduleSystems.CAT0Geometry.ValueEqZero

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.L2Filtration.InfEqLeftStepTheory
open RadialMetricAction
variable {L : Type*} [CompleteRankLattice L]

variable {x x' : L2Filtration L}

theorem sEqStep (h : IsOpposite x x') (z : L2Filtration L) : PairingsCancelOnSteps x x' z ↔ conePairing z x + conePairing z x' = 0 := by
  set d : ℝ → ℝ := fun a => conePairing (ofLatticeElement (z.step a)) x + conePairing (ofLatticeElement (z.step a)) x'
  have e : (fun a => conePairing (ofLatticeElement (z.step a)) x - (if a ≤ 0 then x.firstMoment else 0)) +
      (fun a => conePairing (ofLatticeElement (z.step a)) x' - if a ≤ 0 then x'.firstMoment else 0) =ᵐ[volume] d :=
    ae_of_all _ fun a => by simp only [Pi.add_apply, d, negIdentityIntegralMapEq h]; split_ifs <;> ring
  have hi : Integrable d := ((integrableGtStep_2 z x).add (integrableGtStep_2 z x')).congr e
  have he : conePairing z x + conePairing z x' = ∫ a, d a := by
    rw [integrableEqStep z x, integrableEqStep z x',
      ← integral_add (integrableGtStep_2 z x) (integrableGtStep_2 z x')]
    exact integral_congr_ae e
  rw [he]
  constructor
  · intro hk
    rw [show d = fun _ => 0 from funext hk, integral_zero]
  · intro h0 a
    exact leAntisymmMonoEq (fEqVolume hi (integrable_zero ℝ ℝ volume)
      (ae_of_all _ fun a => matrixNonpos_2 h _) (by simp [h0]))
      ((tendstoGtStep_7 z x a).add (tendstoGtStep_7 z x' a)) tendsto_const_nhds

private theorem integrableEqStep_3 (x x' : L2Filtration L) (S : L) :
    Integrable (fun a => val (S ⊓ x.step a) + val (S ⊓ x'.step (-a)) - val S) ∧
    conePairing (ofLatticeElement S) x + conePairing (ofLatticeElement S) x' =
      ∫ a, (val (S ⊓ x.step a) + val (S ⊓ x'.step (-a)) - val S) := by
  have h1 := integrableGtStep S x
  have h2 : Integrable fun a => val (S ⊓ x'.step (-a)) - if -a ≤ 0 then val S else 0 :=
    (integrableGtStep S x').comp_neg
  have hae : (fun a => (val (S ⊓ x.step a) - if a ≤ 0 then val S else 0) +
      (val (S ⊓ x'.step (-a)) - if -a ≤ 0 then val S else 0)) =ᵐ[volume]
      fun a => val (S ⊓ x.step a) + val (S ⊓ x'.step (-a)) - val S := by
    filter_upwards [(Set.countable_singleton (0 : ℝ)).ae_notMem volume] with a ha
    rcases (show a ≠ 0 from ha).lt_or_gt with h0 | h0 <;> split_ifs <;> linarith
  refine ⟨(h1.add h2).congr hae, ?_⟩
  rw [stepIdentity_3 S x, stepIdentity_3 S x',
    ← integral_neg_eq_self (fun b => val (S ⊓ x'.step b) - if b ≤ 0 then val S else 0) volume,
    ← integral_add h1 h2]
  exact integral_congr_ae hae

private theorem stepIdentity_80 (h : IsOpposite x x') (S : L) {a : ℝ} (ha : x.rankMeasure {a} = 0) :
    val (S ⊓ x.step a ⊔ S ⊓ x'.step (-a)) = val (S ⊓ x.step a) + val (S ⊓ x'.step (-a)) := by
  have hdis : S ⊓ x.step a ⊓ (S ⊓ x'.step (-a)) = ⊥ :=
    eq_bot_iff.2 ((inf_le_inf inf_le_right inf_le_right).trans (isComplStep_2 h ha).inf_eq_bot.le)
  have := RealValuedLattice.val_sup_add_val_inf (S ⊓ x.step a) (S ⊓ x'.step (-a))
  rw [hdis, CompleteRankLattice.val_bot] at this
  linarith

theorem stepIff_4 (h : IsOpposite x x') (S : L) :
    PairingsCancelAt x x' S ↔ ∀ a, val S ≤ val (S ⊓ x.step a) + val (S ⊓ x'.step (-a)) := by
  obtain ⟨hi, he⟩ := integrableEqStep_3 x x' S
  have hle : ∀ᵐ a, val (S ⊓ x.step a) + val (S ⊓ x'.step (-a)) - val S ≤ 0 := by
    filter_upwards [valueEqZero_141 x] with a ha
    linarith [stepIdentity_80 h S ha, RealValuedLattice.strict.monotone
      (sup_le inf_le_left inf_le_left : S ⊓ x.step a ⊔ S ⊓ x'.step (-a) ≤ S)]
  unfold PairingsCancelAt
  rw [he]
  constructor
  · intro h0 a
    have hae := fEqVolume hi (integrable_zero ℝ ℝ volume) hle (by simp [h0])
    refine uLeV_2 (a := a) (f := fun _ => val S)
      (g := fun b => val (S ⊓ x.step b) + val (S ⊓ x'.step (-a))) ?_ tendsto_const_nhds
      ((tendstoGtStep_5 S x a).add tendsto_const_nhds)
    filter_upwards [hae] with b (hb : _ = (0 : ℝ)) hba
    have := RealValuedLattice.strict.monotone (inf_le_inf_left S (x'.anti (show -a ≤ -b by linarith)))
    linarith
  · intro hvImpl
    exact integral_eq_zero_of_ae (hle.mono fun a ha => le_antisymm ha (sub_nonneg.2 (hvImpl a)))

theorem sEqStep_2 (h : IsOpposite x x') (S : L) : PairingsCancelAt x x' S ↔
    ∀ a, x.rankMeasure {a} = 0 → S = (S ⊓ x.step a) ⊔ (S ⊓ x'.step (-a)) := by
  constructor
  · intro hS a ha
    have hvImpl := (stepIff_4 h S).1 hS a
    rw [← stepIdentity_80 h S ha] at hvImpl
    exact (eq_of_le_of_not_lt (sup_le inf_le_left inf_le_left) fun hlt =>
      (RealValuedLattice.strict hlt).not_ge hvImpl).symm
  · intro hS
    refine ((integrableEqStep_3 x x' S).2.trans (integral_eq_zero_of_ae ?_) :)
    filter_upwards [valueEqZero_141 x] with a ha
    rw [← stepIdentity_80 h S ha, ← hS a ha, sub_self]; rfl

theorem unfoldMatrixNonpos (h : IsOpposite x x') {S T : L} (hS : PairingsCancelAt x x' S)
    (hT : PairingsCancelAt x x' T) : PairingsCancelAt x x' (S ⊔ T) ∧ PairingsCancelAt x x' (S ⊓ T) := by
  have h1 := matrixBound_20 x S T
  have h2 := matrixBound_20 x' S T
  have h3 := matrixNonpos_2 h (ofLatticeElement (S ⊔ T))
  have h4 := matrixNonpos_2 h (ofLatticeElement (S ⊓ T))
  unfold PairingsCancelAt at *
  constructor <;> linarith

theorem supClosedInclusion (h : IsOpposite x x') : PairingsCancelAt x x' ⊥ ∧ PairingsCancelAt x x' ⊤ ∧
    SupClosed {S | PairingsCancelAt x x' S} ∧ InfClosed {S | PairingsCancelAt x x' S} ∧
    RealValuedLattice.isAlgClosedIsLocalRing {S | PairingsCancelAt x x' S} ⊆ {S | PairingsCancelAt x x' S} := by
  refine ⟨(sEqStep_2 h ⊥).2 fun a _ => by simp,
    (sEqStep_2 h ⊤).2 fun a ha => by rw [top_inf_eq, top_inf_eq, (isComplStep_2 h ha).sup_eq_top],
    fun S hS T hT => (unfoldMatrixNonpos h hS hT).1, fun S hS T hT => (unfoldMatrixNonpos h hS hT).2,
    fun S hS => ?_⟩
  change ∀ ε > 0, ∃ b ∈ {S | PairingsCancelAt x x' S}, RealValuedLattice.rankDistance S b < ε at hS
  show conePairing (ofLatticeElement S) x + conePairing (ofLatticeElement S) x' = 0
  have key : ∀ ε ∈ Ioi (0 : ℝ), |conePairing (ofLatticeElement S) x + conePairing (ofLatticeElement S) x'| ≤ (radius x + radius x') * √ε := by
    intro ε hε
    obtain ⟨T, hT, hd⟩ := hS ε hε
    have hT : conePairing (ofLatticeElement T) x + conePairing (ofLatticeElement T) x' = 0 := hT
    have hs := Real.sqrt_le_sqrt hd.le
    have := mul_le_mul_of_nonneg_left hs (valueNonneg x)
    have := mul_le_mul_of_nonneg_left hs (valueNonneg x')
    obtain ⟨a1, a2⟩ := abs_le.1 (matrixTopIdentity S T x)
    obtain ⟨b1Impl, b2Impl⟩ := abs_le.1 (matrixTopIdentity S T x')
    exact abs_le.2 ⟨by linarith, by linarith⟩
  exact abs_nonpos_iff.1 (ge_of_tendsto (((continuous_const.mul Real.continuous_sqrt).tendsto' 0 0
    (by simp)).mono_left nhdsWithin_le_nhds) (eventually_nhdsWithin_of_forall key))

theorem shiftConst (h : IsOpposite x x') (φ : ℝ → ℝ) (hφ : PrimesPminLogPminData φ) (hφ' : PrimesPminLogPminData fun a => -φ (-a))
    {S : L} (hS : PairingsCancelAt x x' S) : PairingsCancelAt (L2Filtration.comp φ hφ x) (L2Filtration.comp _ hφ' x') S := by
  rw [stepIff_4 (measurableMono h φ hφ hφ')]
  intro a
  have key : ∀ A B : L, (∀ b, a ≤ φ b → x.step b ≤ A) → (∀ c, φ c ≤ a → x'.step (-c) ≤ B) →
      val S ≤ val (S ⊓ A) + val (S ⊓ B) := by
    intro A B hA hB
    by_cases hallImpl : ∀ b, a ≤ φ b
    · rw [inf_eq_left.2 (le_top.trans (x.top.ge.trans (iSup_le fun b => hA b (hallImpl b))))]
      linarith [padicValRatNonneg (S ⊓ B)]
    by_cases hnone : ∀ b, φ b < a
    · rw [inf_eq_left.2 (show S ≤ B from le_top.trans (x'.top.ge.trans
        (iSup_le fun b => by simpa using hB (-b) (hnone (-b)).le)))]
      linarith [padicValRatNonneg (S ⊓ A)]
    push Not at hallImpl hnone
    obtain ⟨b0Impl, hb0Impl⟩ := hallImpl
    obtain ⟨b1Impl, hb1⟩ := hnone
    have hbdd : BddBelow {b | a ≤ φ b} := ⟨b0Impl, fun t (ht : a ≤ φ t) =>
      not_lt.1 fun hlt => by linarith [hφ.mono hlt.le]⟩
    set t := sInf {b | a ≤ φ b}
    have hvImpl := (stepIff_4 h S).1 hS
    by_cases ht : a ≤ φ t
    · refine (uLeV_2 (a := t) (f := fun _ => val S)
        (g := fun c => val (S ⊓ x.step c) + val (S ⊓ B)) (Eventually.of_forall fun c hc => ?_)
        tendsto_const_nhds ((tendstoGtStep_5 S x t).add tendsto_const_nhds)).trans ?_
      · have hc' : φ c ≤ a := le_of_not_gt fun h' => (csInf_le hbdd (h'.le : a ≤ φ c)).not_gt hc
        linarith [hvImpl c, RealValuedLattice.strict.monotone (inf_le_inf_left S (hB c hc'))]
      · linarith [RealValuedLattice.strict.monotone (inf_le_inf_left S (hA _ ht))]
    · refine (uLeV_2 (a := -t) (f := fun _ => val S)
        (g := fun c => val (S ⊓ A) + val (S ⊓ x'.step c)) (Eventually.of_forall fun c hc => ?_)
        tendsto_const_nhds (tendsto_const_nhds.add (tendstoGtStep_5 S x' (-t)))).trans ?_
      · obtain ⟨t', ht', htc⟩ := exists_lt_of_csInf_lt ⟨b1Impl, hb1⟩ (show t < -c by linarith)
        have := hvImpl (-c)
        rw [neg_neg] at this
        linarith [RealValuedLattice.strict.monotone (inf_le_inf_left S (hA _ (ht'.trans (hφ.mono htc.le))))]
      · linarith [RealValuedLattice.strict.monotone (inf_le_inf_left S (hB _ (not_le.1 ht).le))]
  rw [comp_step, comp_step]
  refine key _ _ (fun b hb => le_iSup₂_of_le b hb le_rfl)
    (fun c hc => le_iSup₂_of_le (-c) (by simpa using hc) le_rfl)

end ArithmeticProofFramework.L2Filtration.InfEqLeftStepTheory
