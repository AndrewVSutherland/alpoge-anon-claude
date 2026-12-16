module

public import P.Framework.SubmoduleSystems.L2Filtrations.MixedMoment

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
namespace L2Filtration.IntegralMapAemeasurableTheory
variable {L : Type*} [CompleteRankLattice L]

theorem stepBoundInProof_53 (x y : L2Filtration L) (a b : ℝ) : x.step a ⊓ y.step b ≤ (convolution x y).step (a + b) := by
  rw [stepEqIio_2]
  exact le_iInf₂ fun c hc => le_iSup_of_le a
    (inf_le_inf_left _ (y.anti (by have := Set.mem_Iio.1 hc; linarith)))

theorem infinitePlaceLeLogHeight {x y z : L2Filtration L} (h : ∀ a b, x.step a ⊓ y.step b ≤ z.step (a + b)) :
    convolution x y ≤ z := by
  intro c
  rw [stepEqIio_2, z.left c]
  exact iInf₂_mono fun c' _ => iSup_le fun a =>
    (h a (c' - a)).trans_eq (congrArg z.step (by ring))

theorem infLeInfStepBoundLe {x x' y y' : L2Filtration L} (h : x ≤ x') (h' : y ≤ y') : convolution x y ≤ convolution x' y' :=
  infinitePlaceLeLogHeight fun a b => (inf_le_inf (h a) (h' b)).trans (stepBoundInProof_53 x' y' a b)

theorem constEqNatAbs_2 (x : L2Filtration L) (c : ℝ) : convolution x (const c) = x.shift c := by
  refine le_antisymm (infinitePlaceLeLogHeight fun a b => ?_) fun d => ?_
  · rw [natAbsEqStep, constEqBot]
    split_ifs with hb
    · exact inf_le_left.trans (x.anti (by linarith))
    · simp
  · simpa [natAbsEqStep, constEqTop_2] using stepBoundInProof_53 x (const c) (d - c) c

theorem natAbsBound_12 (x y : L2Filtration L) (c : ℝ) : convolution (x.shift c) y ≤ (convolution x y).shift c :=
  infinitePlaceLeLogHeight fun a b => by
    rw [natAbsEqStep, natAbsEqStep]
    exact (stepBoundInProof_53 x y (a - c) b).trans_eq (congrArg (convolution x y).step (by ring))

theorem natAbsIdentity_23 (x y : L2Filtration L) (c : ℝ) : convolution (x.shift c) y = (convolution x y).shift c := by
  refine le_antisymm (natAbsBound_12 x y c) fun d => ?_
  simpa [natAbsIdentity] using natAbsBound_12 (x.shift c) y (-c) (d - c)

section Comp
variable {φ : ℝ → ℝ} (h : PrimesPminLogPminData φ) (x : L2Filtration L) {a : ℝ}

theorem stepBoundInProof_51 {b : ℝ} (hb : a ≤ φ b) : x.step b ≤ (comp φ h x).step a := by
  rw [comp_step]
  exact le_iSup₂_of_le b hb le_rfl

theorem stepIdentity_21 {c : ℝ} (hc : ∀ b, a ≤ φ b ↔ c ≤ b) : (comp φ h x).step a = x.step c := by
  simp only [comp_step, hc]
  exact le_antisymm (iSup₂_le fun _ hb => x.anti hb) (le_iSup₂_of_le c (le_refl c) le_rfl)

theorem stepEqTop_4 (ha : ∀ b, a ≤ φ b) : (comp φ h x).step a = ⊤ := by
  simp [comp_step, ha, x.top]

theorem stepEqBot_4 (ha : ∀ b, φ b < a) : (comp φ h x).step a = ⊥ := by
  simp [comp_step, fun b => not_le.2 (ha b)]

theorem stepLeT {S T : L} (hS : ∀ b, a ≤ φ b → x.step b ⊓ S ≤ T) :
    (comp φ h x).step a ⊓ S ≤ T := by
  rw [comp_step, iSup_subtype', inf_comm]
  rcases isEmpty_or_nonempty {b // b ∈ {b : ℝ | a ≤ φ b}} with hB | hB
  · simp
  exact (CompleteRankLattice.infLeInfLeftRelBoundEq (x.anti.comp_monotone (Subtype.mono_coe _)).directed_le
    S).trans_le (iSup_le fun b => (inf_comm _ _).trans_le (hS b b.2))

end Comp

private theorem stepBoundInProof_68 {φ ψ χ : ℝ → ℝ} (hφ : PrimesPminLogPminData φ) (hψ : PrimesPminLogPminData ψ) (hχ : PrimesPminLogPminData χ) (x : L2Filtration L)
    {a b c : ℝ} (hc : ∀ s t, a ≤ φ s → b ≤ ψ t → c ≤ χ (max s t)) :
    (comp φ hφ x).step a ⊓ (comp ψ hψ x).step b ≤ (comp χ hχ x).step c :=
  stepLeT hφ x fun s hs => by
    rw [inf_comm]
    refine stepLeT hψ x fun t ht => ?_
    refine le_trans ?_ (stepBoundInProof_51 hχ x (hc s t hs ht))
    rcases le_total s t with hst | hst <;> simp [hst]

theorem monotoneIdEqX (h : PrimesPminLogPminData id) (x : L2Filtration L) : comp id h x = x :=
  L2Filtration.ext (funext fun a => stepIdentity_21 h x (c := a) fun _ => Iff.rfl)

theorem evalIffEqMulGt (t : ℝ≥0) (h : PrimesPminLogPminData fun a => t * a) (x : L2Filtration L) : dilate t x = comp _ h x := by
  refine L2Filtration.ext (funext fun a => ?_)
  simp only [zModEqCone, constEqBot]
  split_ifs with ht ha
  · exact (stepEqTop_4 h x fun b => by simpa [ht] using ha).symm
  · exact (stepEqBot_4 h x fun b => by simpa [ht] using not_le.1 ha).symm
  · have ht' : (0 : ℝ) < t := NNReal.coe_pos.2 (pos_iff_ne_zero.2 ht)
    exact (stepIdentity_21 h x fun b => (div_le_iff₀' ht').symm).symm

theorem stepIdentityLeMaxLeftEq (A : ℝ≥0) (h : PrimesPminLogPminData fun a => max (-A) (min A a)) (x : L2Filtration L) :
    truncate A x = comp _ h x := by
  refine L2Filtration.ext (funext fun a => ?_)
  rw [stepIdentity]
  have hA : (0 : ℝ) ≤ A := A.coe_nonneg
  split_ifs with h1 h2
  · exact (stepEqTop_4 h x fun b => le_max_of_le_left h1).symm
  · refine (stepIdentity_21 h x fun b => ⟨fun hb => ?_, fun hb => ?_⟩).symm
    · exact ((le_max_iff.1 hb).resolve_left h1).trans (min_le_right _ _)
    · exact le_max_of_le_right (le_min h2 hb)
  · exact (stepEqBot_4 h x fun b =>
      (max_le (by linarith) (min_le_left _ _)).trans_lt (not_le.1 h2)).symm

theorem inlBoundIdentity {δ θ : ℝ} (hδ : 0 < δ) (h : PrimesPminLogPminData fun a => θ + δ * ⌊(a - θ) / δ⌋) (x : L2Filtration L) :
    discretize δ θ hδ x = comp _ h x := by
  refine L2Filtration.ext (funext fun a => ?_)
  rw [inlBoundEqStep]
  refine (stepIdentity_21 h x fun b => ?_).symm
  rw [← sub_le_iff_le_add', ← div_le_iff₀' hδ, ← Int.ceil_le, Int.le_floor, le_div_iff₀' hδ,
    le_sub_iff_add_le']

theorem addBound_217 {x y : L2Filtration L} {δ : ℝ} (h : x ≤ y.shift δ) :
    ∀ᵐ p ∂jointRankMeasure x y, p.1 ≤ p.2 + δ := by
  have h0 : ∀ q : ℚ, jointRankMeasure x y (Ici (q : ℝ) ×ˢ Iio ((q : ℝ) - δ)) = 0 := fun q => by
    have hs : Ici (q : ℝ) ×ˢ Iio ((q : ℝ) - δ) =
        Ici (q : ℝ) ×ˢ univ \ Ici (q : ℝ) ×ˢ Ici ((q : ℝ) - δ) := by
      ext; simp +contextual [Prod.le_def, lt_sub_iff_add_lt]
    rw [← measureReal_eq_zero_iff, hs, measureReal_sdiff (prod_mono subset_rfl (subset_univ _))
      (measurableSet_Ici.prod measurableSet_Ici), measureEqStep_2, jointRankMeasure_Ici_prod_Ici,
      inf_eq_left.2 ((h q).trans_eq (by simp)), sub_self]
  refine ae_iff.2 (measure_mono_null (fun p hp => ?_) (measure_iUnion_null h0))
  obtain ⟨q, hq1Impl, hq2Impl⟩ := exists_rat_btwn (not_le.1 hp)
  exact mem_iUnion.2 ⟨q, hq2Impl.le, mem_Iio.2 (by linarith)⟩

theorem integrableGt_2 (x y : L2Filtration L) : Integrable (fun p : ℝ × ℝ => p.1) (jointRankMeasure x y) :=
  (memLpGtMeasure x y).integrable one_le_two

theorem integrableGtMeasure_2 (x y : L2Filtration L) : Integrable (fun p : ℝ × ℝ => p.2) (jointRankMeasure x y) :=
  (memLpGtMeasure_2 x y).integrable one_le_two

theorem measureIdentity_7 (x y : L2Filtration L) : x.firstMoment = ∫ p, p.1 ∂jointRankMeasure x y := by
  rw [firstMoment, ← map_fst_jointRankMeasure x y, integral_map measurable_fst.aemeasurable (by fun_prop)]

theorem measureIdentity_6 (x y : L2Filtration L) : y.firstMoment = ∫ p, p.2 ∂jointRankMeasure x y := by
  rw [firstMoment, ← map_snd_jointRankMeasure x y, integral_map measurable_snd.aemeasurable (by fun_prop)]

theorem xEqY_7 {x y : L2Filtration L} (h : x ≤ y) (hm : y.firstMoment ≤ x.firstMoment) : x = y := by
  have hle : ∀ᵐ p ∂jointRankMeasure x y, p.1 ≤ p.2 := by
    simpa using addBound_217 (x := x) (y := y) (δ := 0) (by simpa using h)
  have heq := (integral_eq_iff_of_ae_le (integrableGt_2 x y) (integrableGtMeasure_2 x y) hle).1
    (le_antisymm (integral_mono_ae (integrableGt_2 x y) (integrableGtMeasure_2 x y) hle)
      (by rwa [← measureIdentity_7, ← measureIdentity_6]))
  refine L2Filtration.ext (funext fun a => RealValuedLattice.aEqB_3 (h a) ?_)
  rw [← measureEqStep_3 x y a, ← measureEqStep_2 x y a]
  exact (congrArg ENNReal.toReal (measure_congr
    (eventuallyEqSet_iff.2 (heq.mono fun p hp => by simp [hp])))).symm.le

theorem addIdentity_502 (x y : L2Filtration L) : (convolution x y).firstMoment = x.firstMoment + y.firstMoment := by
  rw [firstMoment, addIdentity_60, integral_map (by fun_prop) (by fun_prop),
    integral_add (integrableGt_2 x y) (integrableGtMeasure_2 x y), ← measureIdentity_7, ← measureIdentity_6]

theorem monoMeasurableEq {φ : ℝ → ℝ} (h : PrimesPminLogPminData φ) (x : L2Filtration L) : (comp φ h x).rankMeasure = x.rankMeasure.map φ := by
  have hφ : Measurable φ := h.mono.measurable
  rw [rankMeasure, measureIdentity_10 φ φ h h x x, Measure.map_map measurable_fst (by fun_prop), rankMeasure,
    Measure.map_map hφ measurable_fst]
  rfl

theorem integrableSubMembership {φ : ℝ → ℝ} (h : PrimesPminLogPminData φ) (x : L2Filtration L) : Integrable φ x.rankMeasure := by
  obtain ⟨C, hC⟩ := h.rankLePow
  refine Integrable.mono'
    (((integrable_const 1).add ((memLpInProof x).integrable one_le_two).abs).const_mul C)
    h.mono.measurable.aestronglyMeasurable (ae_of_all _ fun a => ?_)
  simpa [Real.norm_eq_abs] using hC a

theorem cardEqSum_3 {φ : ℝ → ℝ} (h : PrimesPminLogPminData φ) (x : L2Filtration L) : (comp φ h x).firstMoment = ∫ a, φ a ∂x.rankMeasure := by
  rw [firstMoment, monoMeasurableEq, integral_map h.mono.measurable.aemeasurable (by fun_prop)]

private theorem addIdentity_1252 {φ ψ : ℝ → ℝ} (hφ : PrimesPminLogPminData φ) (hψ : PrimesPminLogPminData ψ) (h : PrimesPminLogPminData (φ + ψ))
    (x : L2Filtration L) : (comp (φ + ψ) h x).firstMoment = (comp φ hφ x).firstMoment + (comp ψ hψ x).firstMoment := by
  rw [cardEqSum_3, cardEqSum_3, cardEqSum_3]
  exact integral_add (integrableSubMembership hφ x) (integrableSubMembership hψ x)

theorem addIdentity_306 (φ ψ : ℝ → ℝ) (hφ : PrimesPminLogPminData φ) (hψ : PrimesPminLogPminData ψ) (h : PrimesPminLogPminData (φ + ψ)) (V x : L2Filtration L) :
    convolution (comp φ hφ V) (convolution (comp ψ hψ V) x) = convolution (comp (φ + ψ) h V) x := by
  refine (xEqY_7 (infinitePlaceLeLogHeight fun a b => stepLeT h V fun s hs => ?_) ?_).symm
  · have hs' : a ≤ φ s + ψ s := hs
    refine le_trans ?_ ((stepBoundInProof_53 _ _ (φ s) (ψ s + b)).trans ((convolution _ _).anti (by linarith)))
    exact le_inf (inf_le_left.trans (stepBoundInProof_51 hφ V le_rfl))
      ((inf_le_inf_right _ (stepBoundInProof_51 hψ V le_rfl)).trans (stepBoundInProof_53 _ x (ψ s) b))
  · rw [addIdentity_502, addIdentity_502, addIdentity_502, addIdentity_1252 hφ hψ, add_assoc]

theorem addIdentity_190 (φ ψ : ℝ → ℝ) (hφ : PrimesPminLogPminData φ) (hψ : PrimesPminLogPminData ψ) (h : PrimesPminLogPminData (φ + ψ)) (x : L2Filtration L) :
    convolution (comp φ hφ x) (comp ψ hψ x) = comp (φ + ψ) h x := by
  refine xEqY_7 (infinitePlaceLeLogHeight fun a b => stepBoundInProof_68 hφ hψ h x fun s t hs ht => ?_) ?_
  · exact add_le_add (hs.trans (hφ.mono (le_max_left s t))) (ht.trans (hψ.mono (le_max_right s t)))
  · rw [addIdentity_502, addIdentity_1252 hφ hψ]

end L2Filtration.IntegralMapAemeasurableTheory
end ArithmeticProofFramework
