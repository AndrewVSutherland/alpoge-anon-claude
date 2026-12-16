module

public import P.Framework.GaussianModelRealization.TaggedFunctionalRealization.ZMemRange
public import P.GaloisGaussianGeometry.RelativeSizeBounds.FoundationsLemmas2
public import P.Framework.SubmoduleSystems.L2Filtrations.AEqTop
public import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.AddIdentity
import P.Framework.GaussianModelRealization.TaggedFunctionalRealization.RelInfComm

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.IciInnerProductSpaceTheory

section len
variable {M : CompleteMeasuredSubmoduleSystem.{0} ℚ}

theorem relIdentity_5 {A B K : M.toSubmoduleSystem.Sub Unit} (hA : K ≤ A) (hB : K ≤ B) :
    M.rel (A ⊔ B) K + M.rel (A ⊓ B) K = M.rel A K + M.rel B K := by
  rw [M.rel_add hA le_sup_left, M.rel_add (le_inf hA hB) inf_le_right (A := B), M.relIdentity_7,
    inf_comm, M.rel_inf]
  ring

theorem relBound_12 (A B S : M.toSubmoduleSystem.Sub Unit) : M.rel (A ⊔ B) S ≤ M.rel A S + M.rel B S := by
  simpa using M.relBound_9 A S B S

variable {A B S T : M.toSubmoduleSystem.Sub Unit} (W : SubReadSurjReadData M A B)

theorem relIdentity_15 (hS : B ≤ S) (hS' : S ≤ A) (hT : B ≤ T) (hT' : T ≤ A) :
    W.N.rel (W.read Unit S) (W.read Unit T) = M.rel S T := by
  simpa [SubmoduleSystem.Sub.nIdentity, hS, hS', hT, hT'] using W.relIdentity_15 Unit S T

theorem readIdentity (hS : B ≤ S) (hS' : S ≤ A) (hT : B ≤ T) (hT' : T ≤ A) :
    W.read Unit (S ⊓ T) = W.read Unit S ⊓ W.read Unit T := by
  simpa [SubmoduleSystem.Sub.nIdentity, hS, hS', hT, hT'] using W.readIdentity Unit S T

theorem readEqRel (hS : B ≤ S) (hS' : S ≤ A) : val (W.read Unit S) = (M.rel S B).toReal := by
  have hB := W.hReadEqBot Unit
  rw [SubmoduleSystem.Sub.nIdentity] at hB
  rw [FiniteMassSubmoduleSystem.subCardEq, FiniteMassSubmoduleSystem.rank, ← hB, relIdentity_15 W hS hS' le_rfl (hS.trans hS')]

theorem subEqRel_2 (h : B ≤ A) : totalRank (W.N.Sub Unit) = (M.rel A B).toReal := by
  have hA := W.hReadEqTop Unit
  rw [SubmoduleSystem.Sub.nIdentity] at hA
  rw [ArithmeticProofFramework.totalRank, ← hA, readEqRel W h le_rfl]

theorem sLeT_2 (hS : B ≤ S) (hS' : S ≤ A) (hT : B ≤ T) (hT' : T ≤ A)
    (h : W.read Unit S ≤ W.read Unit T) : S ≤ T :=
  M.strict (by rw [← relIdentity_15 W hS hS' hT hT']; exact W.N.rel_eq_zero_of_le h)

end len

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {r : CardMonoCondition E E}

section order
variable (ρ : PreorderSubMonotoneTagData r)

theorem leSupRightLe (e : E) (b : ℝ) (a : Tag E) : ρ.K ⟨0, 0⟩ ≤ ρ.zMemRange e b a :=
  (ρ.isGLBEqMul _ _ _ _).2 fun _ ⟨_, _, hX⟩ => hX ▸ le_sup_right

theorem mulBoundInProof_195 (e : E) (b c : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    ρ.zMemRange e b ⟨0, c⟩ ≤ ρ.U ⟨y • e, c - y * b⟩ ⊔ ρ.K ⟨0, 0⟩ :=
  (ρ.isGLBEqMul _ _ _ _).1 ⟨y, hy, by simp [mvPolynomialEqLam]⟩

theorem leRflLe (e : E) (b c : ℝ) : ρ.zMemRange e b ⟨0, c⟩ ≤ ρ.U ⟨0, c⟩ ⊔ ρ.K ⟨0, 0⟩ := by
  simpa using mulBoundInProof_195 ρ e b c le_rfl

theorem addBound_193 (e : E) (b c : ℝ) : ρ.zMemRange e b ⟨0, c + b⟩ ≤ ρ.U ⟨e, c⟩ ⊔ ρ.K ⟨0, 0⟩ := by
  simpa using mulBoundInProof_195 ρ e b (c + b) zero_le_one

theorem univLe (e : E) {b b' c c' : ℝ} (hc : c ≤ c') (hb : b' ≤ b) :
    ρ.zMemRange e b ⟨0, c⟩ ≤ ρ.zMemRange e b' ⟨0, c'⟩ :=
  ρ.univInProof_2 _ _ hc hb

theorem powIdentity_32 (e : E) {y : ℝ} (hy : 0 < y) (b c : ℝ) :
    ρ.zMemRange (y • e) (y * b) ⟨0, c⟩ = ρ.zMemRange e b ⟨0, c⟩ := by
  refine (ρ.isGLBEqMul _ _ _ _).unique ?_
  convert ρ.isGLBEqMul ⟨0, 0⟩ (mvPolynomialEqLam 0 e) c b using 1
  ext X
  simp only [Set.mem_ofPred_eq, mvPolynomialEqLam, zero_add, smul_smul]
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z * y, mul_nonneg hz hy.le, by rw [mul_assoc]⟩
  · rintro ⟨z, hz, rfl⟩
    refine ⟨z / y, div_nonneg hz hy.le, ?_⟩
    rw [div_mul_cancel₀ _ hy.ne', ← mul_assoc, div_mul_cancel₀ _ hy.ne']

def computableGtTail (e : E) (b : ℝ) : ℝ := (ρ.M.rel (ρ.zMemRange e b ⟨0, 0⟩) (ρ.K ⟨0, 0⟩)).toReal

theorem valueNonneg_100 (e : E) (b : ℝ) : 0 ≤ computableGtTail ρ e b :=
  ENNReal.toReal_nonneg

abbrev AddMonoidAlgebraCondition : Type 1 := SubReadSurjReadData ρ.M (ρ.U ⟨0, 0⟩ ⊔ ρ.K ⟨0, 0⟩) (ρ.K ⟨0, 0⟩)

end order

variable (h : TagMatrixIccData r) (ρ : PreorderSubMonotoneTagData r)
include h

theorem relEqENNReal_20 (ξ : E) (c : ℝ) :
    ρ.M.rel (ρ.U ⟨ξ, c⟩ ⊔ ρ.K ⟨0, 0⟩) (ρ.K ⟨0, 0⟩) =
      ENNReal.ofReal (Real.exp (c + ‖ξ‖ ^ 2 / 2)) := by
  rw [ρ.M.relIdentity, ρ.relEqENNReal_3, h.ackMembershipEqExp, sub_zero, sub_zero]

theorem relEqOne : ρ.M.rel (ρ.U ⟨0, 0⟩ ⊔ ρ.K ⟨0, 0⟩) (ρ.K ⟨0, 0⟩) = 1 := by
  simpa using relEqENNReal_20 h ρ 0 0

theorem leSupRightInProof : Nonempty (AddMonoidAlgebraCondition ρ) :=
  primeLeIcc ρ.M _ _ le_sup_right (by rw [relEqOne h ρ]; exact ENNReal.one_ne_top)

theorem relDistinct_5 (e : E) (b c : ℝ) : ρ.M.rel (ρ.zMemRange e b ⟨0, c⟩) (ρ.K ⟨0, 0⟩) ≠ ∞ := by
  refine ne_top_of_le_ne_top ?_ (ρ.M.relBound_3 (leRflLe ρ e b c) _)
  rw [relEqENNReal_20 h ρ]
  exact ENNReal.ofReal_ne_top

theorem eNNRealEqRel (e : E) (b : ℝ) :
    ENNReal.ofReal (computableGtTail ρ e b) = ρ.M.rel (ρ.zMemRange e b ⟨0, 0⟩) (ρ.K ⟨0, 0⟩) :=
  ENNReal.ofReal_toReal (relDistinct_5 h ρ e b 0)

theorem antitoneInProof_21 (e : E) : Antitone (computableGtTail ρ e) := by
  exact fun _ _ hb => ENNReal.toReal_mono (relDistinct_5 h ρ e _ 0)
    (ρ.M.relBound_3 (univLe ρ e le_rfl hb) _)

theorem oneBound_159 (e : E) (b : ℝ) : computableGtTail ρ e b ≤ 1 := by
  have := ENNReal.toReal_mono ENNReal.one_ne_top
    ((ρ.M.relBound_3 (leRflLe ρ e b 0) _).trans (relEqOne h ρ).le)
  simpa [computableGtTail] using this

theorem le_length_append_of_length_eq_zero (e : E) (b : ℝ) : computableGtTail ρ e b ≤ Real.exp (‖e‖ ^ 2 / 2) * Real.exp (-b) := by
  have hp := addBound_193 ρ e b (-b)
  rw [neg_add_cancel] at hp
  refine le_of_le_of_eq (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    ((ρ.M.relBound_3 hp _).trans (relEqENNReal_20 h ρ e (-b)).le)) ?_
  rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, ← Real.exp_add, add_comm]

private theorem addEqRel (e : E) (b b' : ℝ) : computableGtTail ρ e b + computableGtTail ρ (-e) b' =
    (ρ.M.rel (ρ.zMemRange e b ⟨0, 0⟩ ⊔ ρ.zMemRange (-e) b' ⟨0, 0⟩) (ρ.K ⟨0, 0⟩) +
      ρ.M.rel (ρ.zMemRange e b ⟨0, 0⟩ ⊓ ρ.zMemRange (-e) b' ⟨0, 0⟩) (ρ.K ⟨0, 0⟩)).toReal := by
  unfold computableGtTail
  rw [relIdentity_5 (leSupRightLe ρ e b _) (leSupRightLe ρ (-e) b' _),
    ENNReal.toReal_add (relDistinct_5 h ρ e b 0) (relDistinct_5 h ρ _ _ 0)]

theorem oneLeAdd (e : E) (b : ℝ) : 1 ≤ computableGtTail ρ e b + computableGtTail ρ (-e) (-b) := by
  rw [addEqRel h ρ, h.leAntisymmSupLeEq_2 ρ, relEqOne h ρ, ENNReal.toReal_add ENNReal.one_ne_top
    (ne_top_of_le_ne_top (relDistinct_5 h ρ e b 0) (ρ.M.relBound_3 inf_le_left _)),
    ENNReal.toReal_one]
  exact le_add_of_nonneg_right ENNReal.toReal_nonneg

theorem addLeOne_2 (e : E) {b b' : ℝ} (hb : b' < b) : computableGtTail ρ e b + computableGtTail ρ (-e) (-b') ≤ 1 := by
  have hi : ρ.zMemRange e b ⟨0, 0⟩ ⊓ ρ.zMemRange (-e) (-b') ⟨0, 0⟩ ≤ ρ.K ⟨0, 0⟩ := by
    simpa using h.univBound_4 ρ e hb (fun _ : Unit => ⟨0, 0⟩) fun _ : Unit => ⟨0, 0⟩
  rw [addEqRel h ρ, ρ.M.rel_eq_zero_of_le hi, add_zero]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one ((ρ.M.relBound_3 (sup_le
    (leRflLe ρ e b 0) (leRflLe ρ _ _ 0)) _).trans_eq (relEqOne h ρ) |>.trans
    ENNReal.ofReal_one.ge)

theorem subLeExp (e : E) (b : ℝ) : 1 - computableGtTail ρ e b ≤ Real.exp (‖e‖ ^ 2 / 2) * Real.exp b := by
  have := le_length_append_of_length_eq_zero h ρ (-e) (-b)
  rw [norm_neg, neg_neg] at this
  linarith [oneLeAdd h ρ e b]

variable {ρ} (W : AddMonoidAlgebraCondition ρ)

theorem subEqOne_4 : totalRank (W.N.Sub Unit) = 1 := by
  simp [subEqRel_2 W le_sup_right, relEqOne h ρ]

omit h in
theorem readIdentity_2 (e : E) (b : ℝ) : val (W.read Unit (ρ.zMemRange e b ⟨0, 0⟩)) = computableGtTail ρ e b :=
  readEqRel W (leSupRightLe ρ e b _) (leRflLe ρ e b 0)

omit h in
private theorem antitoneGtRead (e : E) : Antitone fun b => W.read Unit (ρ.zMemRange e b ⟨0, 0⟩) :=
  fun _ _ hb => (W.read Unit).mono (univLe ρ e le_rfl hb)

private theorem readEqIio (e : E) (b : ℝ) :
    W.read Unit (ρ.zMemRange e b ⟨0, 0⟩) = ⨅ b' ∈ Iio b, W.read Unit (ρ.zMemRange e b' ⟨0, 0⟩) := by
  refine le_antisymm (le_iInf₂ fun b' hb' => antitoneGtRead W e hb'.le) ?_
  obtain ⟨S, hS, hS', hPowerSeries⟩ := W.surj Unit (⨅ b' ∈ Iio b, W.read Unit (ρ.zMemRange e b' ⟨0, 0⟩))
  rw [SubmoduleSystem.Sub.nIdentity] at hS hS'
  rw [← hPowerSeries]
  refine (W.read Unit).mono ((ρ.isGLBIdentity h.matrixInProof_95 _ _ _ b).2 ?_)
  rintro _ ⟨b', hb', rfl⟩
  exact sLeT_2 W hS hS' (leSupRightLe ρ e b' _) (leRflLe ρ e b' 0)
    (hPowerSeries.trans_le (iInf₂_le b' hb'))

private theorem readEqTop (e : E) : ⨆ b, W.read Unit (ρ.zMemRange e b ⟨0, 0⟩) = ⊤ := by
  refine CompleteRankLattice.aEqTop_2 (le_of_forall_pos_le_add fun ε hε => ?_)
  have h1 := subLeExp h ρ e (Real.log ε - ‖e‖ ^ 2 / 2)
  rw [← Real.exp_add, add_sub_cancel, Real.exp_log hε] at h1
  have := (readIdentity_2 W e (Real.log ε - ‖e‖ ^ 2 / 2)).symm.trans_le
    (RealValuedLattice.strictMonotoneLe_2 (le_iSup (fun b => W.read Unit (ρ.zMemRange e b ⟨0, 0⟩)) _))
  rw [subEqOne_4 h]
  linarith

private theorem readEqBot (e : E) : ⨅ b, W.read Unit (ρ.zMemRange e b ⟨0, 0⟩) = ⊥ := by
  refine CompleteRankLattice.aEqBot_2 (le_of_forall_pos_le_add fun ε hε => ?_)
  have h1 := le_length_append_of_length_eq_zero h ρ e (‖e‖ ^ 2 / 2 - Real.log ε)
  rw [neg_sub, ← Real.exp_add, add_sub_cancel, Real.exp_log hε] at h1
  have := (RealValuedLattice.strictMonotoneLe_2 (iInf_le (fun b => W.read Unit (ρ.zMemRange e b ⟨0, 0⟩))
    (‖e‖ ^ 2 / 2 - Real.log ε))).trans_eq (readIdentity_2 W e _)
  linarith

omit h in
private theorem integrableOnGtExp (C : ℝ) :
    IntegrableOn (fun a : ℝ => a * (C * Real.exp (-a))) (Ioi 0) := by
  refine IntegrableOn.congr_fun ((Real.GammaIntegral_convergent two_pos).const_mul C)
    (fun a _ => ?_) measurableSet_Ioi
  simp only [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
  ring

private theorem integrableOnGtIoi_6 (e : E) : IntegrableOn (fun a => a * computableGtTail ρ e a) (Ioi 0) := by
  refine Integrable.mono' (integrableOnGtExp (Real.exp (‖e‖ ^ 2 / 2)))
    (measurable_id.mul (antitoneInProof_21 h ρ e).measurable).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha
  have ha' : 0 ≤ a := le_of_lt ha
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ha' (valueNonneg_100 ρ e a))]
  exact mul_le_mul_of_nonneg_left (le_length_append_of_length_eq_zero h ρ e a) ha'

private theorem integrableOnGtIio (e : E) : IntegrableOn (fun a => a * (1 - computableGtTail ρ e a)) (Iio 0) := by
  refine Integrable.mono' (IntegrableOn.comp_neg_Iio (c := 0)
    (by simpa using integrableOnGtExp (Real.exp (‖e‖ ^ 2 / 2))))
    (measurable_id.mul (measurable_const.sub (antitoneInProof_21 h ρ e).measurable)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Iio] with a ha
  have ha' : a ≤ 0 := le_of_lt ha
  rw [Real.norm_eq_abs, abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg ha'
    (sub_nonneg.2 (oneBound_159 h ρ e a))), neg_neg, ← neg_mul]
  exact mul_le_mul_of_nonneg_left (subLeExp h ρ e a) (neg_nonneg.2 ha')

theorem readGt_4 (e : E) : IsL2Filtration fun b => W.read Unit (ρ.zMemRange e b ⟨0, 0⟩) := by
  exact ⟨antitoneGtRead W e, readEqIio h W e, readEqTop h W e, readEqBot h W e,
    by simp only [readIdentity_2 W]; exact integrableOnGtIoi_6 h e,
    by simp only [readIdentity_2 W, subEqOne_4 h W]; exact integrableOnGtIio h e⟩

def existsLogCard (e : E) : L2Filtration (W.N.Sub Unit) := L2Filtration.ofIsL2Filtration _ (readGt_4 h W e)

theorem stepEqRead (e : E) (b : ℝ) : (existsLogCard h W e).step b = W.read Unit (ρ.zMemRange e b ⟨0, 0⟩) := rfl

theorem realIdentity_3 (e : E) (b : ℝ) : (existsLogCard h W e).rankMeasure.real (Ici b) = computableGtTail ρ e b :=
  (L2Filtration.rankMeasure_Ici_eq_val_step _ b).trans (readIdentity_2 W e b)

instance (e : E) : IsProbabilityMeasure (existsLogCard h W e).rankMeasure :=
  isProbabilityMeasure_iff_real.2 (by rw [L2Filtration.rankMeasure_univ, subEqOne_4 h])

instance (ξ η : E) : IsProbabilityMeasure (L2Filtration.jointRankMeasure (existsLogCard h W ξ) (existsLogCard h W η)) :=
  isProbabilityMeasure_iff_real.2 (by rw [L2Filtration.measureIdentity_5, subEqOne_4 h])

end ArithmeticProofFramework.FlatRealization.IciInnerProductSpaceTheory
