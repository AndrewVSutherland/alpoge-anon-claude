module

public import P.Framework.GaussianModelRealization.TaggedFunctionalRealization.LeLengthAppendOfLengthEqZero

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.IciInnerProductSpaceTheory


def expBound (c b x : ℝ) : ℝ≥0∞ := if b ≤ x then ENNReal.ofReal (Real.exp c) else 0

def of_applyInProof (φ : ℝ → ℝ) (B : Finset ℝ) (x : ℝ) : ℝ≥0∞ := B.sup fun b => expBound (φ b) b x

section of_applyInProof
variable {φ : ℝ → ℝ}

private theorem expBoundEqIci (c b : ℝ) :
    expBound c b = (Ici b).indicator fun _ => ENNReal.ofReal (Real.exp c) := by
  ext x; simp [expBound, indicator_apply]

theorem measurableExpBound (c b : ℝ) : Measurable (expBound c b) := by
  rw [expBoundEqIci]; exact measurable_const.indicator measurableSet_Ici

theorem expBoundEqENNReal (μ : Measure ℝ) (c b : ℝ) :
    ∫⁻ x, expBound c b x ∂μ = ENNReal.ofReal (Real.exp c) * μ (Ici b) := by
  rw [expBoundEqIci, lintegral_indicator_const measurableSet_Ici]

theorem ofApplyEqExpBound (b : ℝ) (B : Finset ℝ) (x : ℝ) :
    of_applyInProof φ (insert b B) x = expBound (φ b) b x ⊔ of_applyInProof φ B x :=
  Finset.sup_insert

theorem measurableOfApply (B : Finset ℝ) : Measurable (of_applyInProof φ B) :=
  Monotone.measurable fun _ _ h => Finset.sup_mono_fun fun b _ => by
    unfold expBound; split_ifs <;> first | exact le_rfl | exact zero_le | (exfalso; linarith)

theorem ofApplyLeENNReal (hφ : Monotone φ) (B : Finset ℝ) (x : ℝ) :
    of_applyInProof φ B x ≤ ENNReal.ofReal (Real.exp (φ x)) :=
  Finset.sup_le fun b _ => by
    unfold expBound; split_ifs with hb
    exacts [ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (hφ hb)), zero_le]

theorem expBoundIdentity_2 (hφ : Monotone φ) {B : Finset ℝ} {b b' : ℝ} (hb' : b' ∈ B)
    (last : ∀ c ∈ B, c ≤ b') (hb : b' ≤ b) (x : ℝ) :
    expBound (φ b) b x ⊓ of_applyInProof φ B x = expBound (φ b') b x := by
  unfold expBound; split_ifs with hx
  · have hs : of_applyInProof φ B x = ENNReal.ofReal (Real.exp (φ b')) := le_antisymm
      (Finset.sup_le fun c hc => by
        rw [expBound, if_pos ((last c hc).trans (hb.trans hx))]; gcongr; exact hφ (last c hc))
      ((if_pos (hb.trans hx)).symm.trans_le (Finset.le_sup (f := fun c => expBound (φ c) c x) hb'))
    rw [hs, inf_eq_right]; gcongr; exact hφ hb
  · exact inf_le_left.antisymm zero_le

theorem eNNRealLeOfApply (hφ : Continuous φ) (μ : Measure ℝ) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (φ x)) ∂μ ≤
      ⨆ t : Finset ℚ, ∫⁻ x, of_applyInProof φ (t.image (↑)) x ∂μ := by
  calc _ ≤ ∫⁻ x, ⨆ t : Finset ℚ, of_applyInProof φ (t.image (↑)) x ∂μ := lintegral_mono fun x => by
        obtain ⟨u, -, hu, lim⟩ := Real.exists_seq_rat_strictMono_tendsto x
        exact le_of_tendsto'
          (((ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp hφ)).tendsto x).comp lim)
          fun n => le_iSup_of_le {u n} (by simp [of_applyInProof, expBound, (hu n).le])
    _ = _ := lintegral_iSup_directed_of_measurable (fun _ => measurableOfApply _)
        (Monotone.directed_le fun _ _ h _ => Finset.sup_mono (Finset.image_subset_image h))

end of_applyInProof

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {r : CardMonoCondition E E}

def extendGt_2 (ρ : PreorderSubMonotoneTagData r) (e : E) (φ : ℝ → ℝ) (B : Finset ℝ) : ρ.Sub Unit :=
  (B.sup fun b => ρ.zMemRange e b ⟨0, φ b⟩) ⊔ ρ.K ⟨0, 0⟩

theorem extendGtIdentity (ρ : PreorderSubMonotoneTagData r) (e : E) (φ : ℝ → ℝ) (b : ℝ) (B : Finset ℝ) :
    extendGt_2 ρ e φ (insert b B) = ρ.zMemRange e b ⟨0, φ b⟩ ⊔ extendGt_2 ρ e φ B := by
  simp [extendGt_2, sup_assoc]

theorem extendGtBound (ρ : PreorderSubMonotoneTagData r) (e : E) (φ : ℝ → ℝ) (B : Finset ℝ) :
    ρ.K ⟨0, 0⟩ ≤ extendGt_2 ρ e φ B :=
  le_sup_right

theorem extendGtBound_2 (ρ : PreorderSubMonotoneTagData r) (e : E) (φ : ℝ → ℝ) {b : ℝ} {B : Finset ℝ} (hb : b ∈ B) :
    ρ.zMemRange e b ⟨0, φ b⟩ ≤ extendGt_2 ρ e φ B :=
  le_sup_of_le_left (Finset.le_sup (f := fun b => ρ.zMemRange e b ⟨0, φ b⟩) hb)

variable (h : TagMatrixIccData r) {ρ : PreorderSubMonotoneTagData r} (W : AddMonoidAlgebraCondition ρ) {φ : ℝ → ℝ}
include h

theorem relEqExpBound (e : E) (b c : ℝ) :
    ρ.M.rel (ρ.zMemRange e b ⟨0, c⟩) (ρ.K ⟨0, 0⟩) = ∫⁻ x, expBound c b x ∂(existsLogCard h W e).rankMeasure := by
  rw [expBoundEqENNReal, h.relEqENNReal_17, ← eNNRealEqRel h ρ, ← realIdentity_3 h W,
    measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]

theorem extendGtIdentity_2 (hφ : Monotone φ) (e : E) {B : Finset ℝ} {b b' : ℝ} (hb' : b' ∈ B)
    (last : ∀ c ∈ B, c ≤ b') (hb : b' ≤ b) :
    ρ.zMemRange e b ⟨0, φ b⟩ ⊓ extendGt_2 ρ e φ B = ρ.zMemRange e b ⟨0, φ b'⟩ :=
  le_antisymm ((h.isGLBIdentityMatrixLe ρ e b _ _).trans' (inf_le_inf_left _ (sup_le (Finset.sup_le
    fun c hc => (univLe ρ e (hφ (last c hc)) le_rfl).trans (leRflLe ρ e c _))
      le_sup_right)))
    (le_inf (univLe ρ e (hφ hb) le_rfl)
      ((univLe ρ e le_rfl hb).trans (extendGtBound_2 ρ e φ hb')))

theorem relEqOfApply (hφ : Monotone φ) (e : E) (B : Finset ℝ) :
    ρ.M.rel (extendGt_2 ρ e φ B) (ρ.K ⟨0, 0⟩) = ∫⁻ x, of_applyInProof φ B x ∂(existsLogCard h W e).rankMeasure := by
  induction B using Finset.induction_on_max with
  | empty => simp [extendGt_2, of_applyInProof, ρ.M.relEqZero_2]
  | insert a s hlt ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simpa [extendGt_2, of_applyInProof, ρ.M.relIdentity] using relEqExpBound h W e a (φ a)
    have hmodImpl := relIdentity_5 (leSupRightLe ρ e a ⟨0, φ a⟩) (extendGtBound ρ e φ s)
    have key := expBoundIdentity_2 hφ (s.max'_mem hs) (s.le_max' · ·) (hlt _ (s.max'_mem hs)).le
    rw [extendGtIdentity_2 h hφ e (s.max'_mem hs) (s.le_max' · ·) (hlt _ (s.max'_mem hs)).le,
      ← extendGtIdentity, relEqExpBound h W, relEqExpBound h W, ih] at hmodImpl
    refine (ENNReal.add_left_inj ?_).1 (hmodImpl.trans ?_)
    · rw [← relEqExpBound h W]; exact relDistinct_5 h ρ e a _
    rw [← lintegral_add_left (measurableExpBound _ _), ← lintegral_add_left (measurableOfApply _)]
    exact lintegral_congr fun x => by
      rw [ofApplyEqExpBound, ← key]; exact (min_add_max _ _).symm.trans (add_comm _ _)

theorem relEqENNReal_34 (hφ : Monotone φ) (hφ' : Continuous φ) (e : E) {T : ρ.Sub Unit}
    (hK : ρ.K ⟨0, 0⟩ ≤ T) (below : ∀ b, ρ.zMemRange e b ⟨0, φ b⟩ ≤ T)
    (span : ∀ ε > (0 : ℝ≥0∞), ∃ B, ρ.M.rel T (extendGt_2 ρ e φ B) ≤ ε) :
    ρ.M.rel T (ρ.K ⟨0, 0⟩) = ∫⁻ x, ENNReal.ofReal (Real.exp (φ x)) ∂(existsLogCard h W e).rankMeasure := by
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_)
    ((eNNRealLeOfApply hφ' _).trans (iSup_le fun t => ?_))
  · obtain ⟨B, hB⟩ := span ε (ENNReal.coe_pos.2 hε)
    rw [add_comm]
    exact (ρ.M.relBound_2 _ _ _).trans (add_le_add hB
      ((relEqOfApply h W hφ e B).trans_le (lintegral_mono (ofApplyLeENNReal hφ B))))
  · rw [← relEqOfApply h W hφ]
    exact ρ.M.relBound_3 (sup_le (Finset.sup_le fun b _ => below b) hK) _

theorem eNNRealIdentity_5 (e : E) :
    ∫⁻ x, ENNReal.ofReal (Real.exp x) ∂(existsLogCard h W e).rankMeasure =
      ENNReal.ofReal (Real.exp (‖e‖ ^ 2 / 2)) := by
  simpa [relEqENNReal_20 h] using (relEqENNReal_34 h W (φ := fun x => 0 + x) (monotone_id.const_add 0)
    (by fun_prop) e le_sup_right (fun b => addBound_193 ρ e b 0) fun ε hε => by
      obtain ⟨B, hB⟩ := h.relBound_32 ρ e 0 hε
      exact ⟨B, (ρ.M.relBound_3 (sup_le_sup_left (extendGtBound ρ e _ B) _) _).trans
        ((ρ.M.relIdentity _ _).trans_le hB)⟩).symm

theorem relBound_65 (e : E) (c : ℝ) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ b, ρ.M.rel (ρ.U ⟨0, c⟩ ⊔ ρ.K ⟨0, 0⟩) (ρ.zMemRange e b ⟨0, c⟩) ≤ ε := by
  obtain ⟨δ, -, hδ, hMvPolynomialEqMul⟩ := ENNReal.lt_iff_exists_real_btwn.1 hε
  obtain ⟨b, hb⟩ : ∃ b, b = Real.log δ - c - ‖e‖ ^ 2 / 2 := ⟨_, rfl⟩
  refine ⟨b, ((ENNReal.le_sub_of_add_le_right (relDistinct_5 h ρ e b c)
    (ρ.M.rel_add (leSupRightLe ρ e b _) (leRflLe ρ e b c)).ge).trans (le_trans ?_ hMvPolynomialEqMul.le))⟩
  have key : Real.exp c * (Real.exp (‖e‖ ^ 2 / 2) * Real.exp b) = δ := by
    rw [← Real.exp_add, ← Real.exp_add, hb]; ring_nf; exact Real.exp_log (ENNReal.ofReal_pos.1 hδ)
  rw [relEqENNReal_20 h, h.relEqENNReal_17, ← eNNRealEqRel h ρ, ← ENNReal.ofReal_mul (Real.exp_pos c).le,
    ← ENNReal.ofReal_sub _ (mul_nonneg (Real.exp_pos c).le (valueNonneg_100 ρ e b))]
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, add_zero]
  exact ENNReal.ofReal_le_ofReal (by nlinarith [subLeExp h ρ e b, Real.exp_pos c])

theorem relEqENNReal_19 (ξ : E) (β β' : ℝ) : ρ.M.rel (ρ.U ⟨ξ, β⟩ ⊔ ρ.U ⟨0, β'⟩) (ρ.K ⟨0, 0⟩) =
    ∫⁻ x, ENNReal.ofReal (Real.exp (max (x + β) β')) ∂(existsLogCard h W ξ).rankMeasure := by
  rw [← ρ.M.relIdentity]
  refine relEqENNReal_34 h W (φ := fun x => max (x + β) β')
    (fun a b hab => max_le_max_right β' (add_le_add_left hab β)) (by fun_prop) ξ le_sup_right
    (fun b => ?_) fun ε hε => ?_
  · rcases le_total (b + β) β' with hb | hb
    · rw [max_eq_right hb]
      exact (leRflLe ρ ξ b β').trans (sup_le_sup_right le_sup_right _)
    · rw [max_eq_left hb, add_comm]
      exact (addBound_193 ρ ξ b β).trans (sup_le_sup_right le_sup_left _)
  obtain ⟨B, hB⟩ := h.relBound_32 ρ ξ β (ENNReal.half_pos hε.ne')
  obtain ⟨b₀, hb₀⟩ := relBound_65 h (ρ := ρ) ξ β' (ENNReal.half_pos hε.ne')
  refine ⟨insert b₀ B, ?_⟩
  rw [sup_assoc, ← ENNReal.add_halves ε]
  refine (relBound_12 _ _ _).trans (add_le_add ((ρ.M.relBound _ (sup_le
    (Finset.sup_le fun b hb => ?_) (extendGtBound ρ ξ _ _))).trans hB)
    ((ρ.M.relBound _ ?_).trans hb₀))
  · exact (univLe ρ ξ (le_max_of_le_left (add_comm β b).le) le_rfl).trans
      (extendGtBound_2 ρ ξ (fun x => max (x + β) β') (Finset.mem_insert_of_mem hb))
  · exact (univLe ρ ξ (le_max_right _ _) le_rfl).trans
      (extendGtBound_2 ρ ξ (fun x => max (x + β) β') (Finset.mem_insert_self _ _))

end ArithmeticProofFramework.FlatRealization.IciInnerProductSpaceTheory
