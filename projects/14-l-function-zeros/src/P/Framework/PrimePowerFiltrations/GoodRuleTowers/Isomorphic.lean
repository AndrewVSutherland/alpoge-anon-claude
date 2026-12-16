module

public import P.Framework.PrimePowerFiltrations.GoodRuleTowers.L2FiltrationFlat

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.L2Filtration.Flat
open RadialMetricAction
open RealValuedLattice (aEqB_3)
variable {L : Type*} [CompleteRankLattice L] {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} {Φ : Flat L ν}
  {f g h : Ω → ℝ} {x y z : L2Filtration L} {A B : Set Ω} {S T : L}

private theorem integralEqLog (hx : Φ.Rep f x) : Integrable (fun ω => f ω ^ 2) ν :=
  (Φ.memLp hx).integrable_sq

private theorem integrableGtMeasure (hx : Φ.Rep f x) (hy : Φ.Rep g y) :
    Integrable (fun ω => f ω * g ω) ν :=
  (Φ.memLp hx).integrable_mul (Φ.memLp hy)

theorem powEqFinrank (hx : Φ.Rep f x) : radius x ^ 2 = ∫ ω, f ω ^ 2 ∂ν := by
  rw [← matrixEqPow, Φ.lowIdentity hx hx]; simp only [sq]

theorem distEqSubmodule (hx : Φ.Rep f x) (hy : Φ.Rep g y) : dist x y ^ 2 = ∫ ω, (f ω - g ω) ^ 2 ∂ν := by
  rw [integrableOnEqIoi, powEqFinrank hx, powEqFinrank hy, Φ.lowIdentity hx hy, ← integral_add (integralEqLog hx) (integralEqLog hy),
    ← integral_const_mul, ← integral_sub (f := fun ω => f ω ^ 2 + g ω ^ 2)
    ((integralEqLog hx).add (integralEqLog hy)) ((integrableGtMeasure hx hy).const_mul 2)]
  congr 1; funext ω; ring

theorem isomorphicImpl (hx : Φ.Rep f x) (hy : Φ.Rep f y) : x = y := by
  simpa using distEqSubmodule hx hy

theorem aevalIff (Φ : Flat L ν) : Φ.Rep (fun _ => 0) 0 := by
  obtain ⟨x, hx⟩ := Φ.ex (f := fun _ => (0 : ℝ)) measurable_const MemLp.zero'
  have : radius x ^ 2 = 0 := by simpa using powEqFinrank hx
  rwa [iffDistEqZeroDistIdentity.1 (pow_eq_zero_iff two_ne_zero |>.1 this)] at hx

theorem realEqRank (Φ : Flat L ν) : ν.real univ = totalRank L := by
  have h := rankMeasure_univ (0 : L2Filtration L)
  rw [Φ.law (aevalIff Φ), measureReal_def, Measure.map_apply measurable_const MeasurableSet.univ,
    preimage_univ] at h
  rw [measureReal_def, h]

theorem polynomialLePos (hx : Φ.Rep f x) (a : ℝ) : val (x.step a) = ν.real (f ⁻¹' Ici a) := by
  rw [← rankMeasure_Ici_eq_val_step, Φ.law hx, measureReal_def, measureReal_def,
    Measure.map_apply (Φ.measurableGtENNReal hx) measurableSet_Ici]

theorem integralEqSSup (hx : Φ.Rep f x) {F : ℝ → ℝ} (hF : Measurable F) :
    ∫ t, F t ∂x.rankMeasure = ∫ ω, F (f ω) ∂ν := by
  rw [Φ.law hx, integral_map (Φ.measurableGtENNReal hx).aemeasurable hF.aestronglyMeasurable]

theorem integrableIff (hx : Φ.Rep f x) {F : ℝ → ℝ} (hF : Measurable F) :
    Integrable F x.rankMeasure ↔ Integrable (fun ω => F (f ω)) ν := by
  rw [Φ.law hx]
  exact integrable_map_measure hF.aestronglyMeasurable (Φ.measurableGtENNReal hx).aemeasurable

structure subringInProof_10 (Φ : Flat L ν) (A : Set Ω) (S : L) : Prop where
  measurableGtENNReal : MeasurableSet A
  rep : Φ.Rep (A.indicator 1) (ofLatticeElement S)

theorem subringInProof_10.lowIdentity (hS : Φ.subringInProof_10 A S) (hx : Φ.Rep f x) : conePairing (ofLatticeElement S) x = ∫ ω in A, f ω ∂ν := by
  rw [Φ.lowIdentity hS.rep hx, ← integral_indicator hS.measurableGtENNReal]
  congr 1; funext ω
  by_cases hω : ω ∈ A <;> simp [hω]

theorem subringInProof_10.realIdentity_6 (hS : Φ.subringInProof_10 A S) (hT : Φ.subringInProof_10 B T) : val (S ⊓ T) = ν.real (A ∩ B) := by
  rw [← matrixIdentity_29, Φ.lowIdentity hS.rep hT.rep, ← integral_indicator_one (hS.measurableGtENNReal.inter hT.measurableGtENNReal)]
  rw [inter_indicator_one]; rfl

theorem subringInProof_10.aevalEqC (hS : Φ.subringInProof_10 A S) : val S = ν.real A := by
  simpa using hS.realIdentity_6 hS

theorem subringInProof_10.mono (hS : Φ.subringInProof_10 A S) (hT : Φ.subringInProof_10 B T) (h : A ⊆ B) : S ≤ T :=
  inf_eq_left.1 <| aEqB_3 inf_le_left <| le_of_eq <| by
    rw [hS.realIdentity_6 hT, inter_eq_left.2 h, hS.aevalEqC]

variable [IsFiniteMeasure ν]
theorem existsMvPowerSeries (Φ : Flat L ν) (hA : MeasurableSet A) : ∃ S, Φ.subringInProof_10 A S := by
  obtain ⟨x, hx⟩ := Φ.ex (measurable_one.indicator hA) ((memLp_const (1 : ℝ)).indicator hA)
  refine ⟨x.step 1, hA, ?_⟩
  have pre : ∀ a, A.indicator (1 : Ω → ℝ) ⁻¹' Ici a =
      if a ≤ 0 then univ else if a ≤ 1 then A else ∅ := fun a => by
    ext ω; by_cases hω : ω ∈ A <;> split_ifs <;> simp [hω] <;> linarith
  have hx' : x = ofLatticeElement (x.step 1) := by
    ext a
    have hvImpl := polynomialLePos hx a
    rw [pre] at hvImpl
    rw [stepEqBot_2]
    split_ifs at hvImpl ⊢ with h0 h1
    · exact aEqB_3 le_top (by rw [hvImpl, realEqRank Φ]; rfl)
    · refine (aEqB_3 (x.anti h1) ?_).symm
      rw [hvImpl, polynomialLePos hx 1, pre]; norm_num
    · exact (aEqB_3 bot_le (by simp [hvImpl, CompleteRankLattice.val_bot (L := L)])).symm
  exact hx' ▸ hx

theorem subringInProof_10.degreeOfLeN (hS : Φ.subringInProof_10 A S) (hT : Φ.subringInProof_10 B T) : Φ.subringInProof_10 (A ∩ B) (S ⊓ T) := by
  obtain ⟨U, hU⟩ := existsMvPowerSeries Φ (hS.measurableGtENNReal.inter hT.measurableGtENNReal)
  have hle : U ≤ S ⊓ T := le_inf (hU.mono hS inter_subset_left) (hU.mono hT inter_subset_right)
  exact aEqB_3 hle (le_of_eq (by rw [hS.realIdentity_6 hT, hU.aevalEqC])) ▸ hU

theorem subringInProof_10.submoduleEqTop (hS : Φ.subringInProof_10 A S) (hT : Φ.subringInProof_10 B T) : Φ.subringInProof_10 (A ∪ B) (S ⊔ T) := by
  obtain ⟨U, hU⟩ := existsMvPowerSeries Φ (hS.measurableGtENNReal.union hT.measurableGtENNReal)
  have hle : S ⊔ T ≤ U := sup_le (hS.mono hU subset_union_left) (hT.mono hU subset_union_right)
  have hvImpl : val U ≤ val (S ⊔ T) := by
    linarith [RealValuedLattice.val_sup_add_val_inf S T, measureReal_union_add_inter (μ := ν) (s := A) hT.measurableGtENNReal,
      hS.realIdentity_6 hT, hS.aevalEqC, hT.aevalEqC, hU.aevalEqC]
  exact (aEqB_3 hle hvImpl).symm ▸ hU

private theorem measureIdentity_52 (x : L2Filtration L) : jointRankMeasure x x = x.rankMeasure.map fun t => (t, t) := by
  refine (measureIdentity (μ := x.rankMeasure.map fun t => (t, t)) x x fun a b => ?_)
  rw [measureReal_def, Measure.map_apply (measurable_id'.prodMk measurable_id')
    (measurableSet_Ici.prod measurableSet_Ici), ← measureReal_def]
  have e : (fun t : ℝ => (t, t)) ⁻¹' (Ici a ×ˢ Ici b) = Ici (max a b) := by ext t; simp
  rw [e, rankMeasure_Ici_eq_val_step]
  rcases le_total a b with hab | hab <;> simp [hab, x.anti hab]

private theorem matrixEqIci (hx : Φ.Rep f x) (a : ℝ) :
    conePairing (ofLatticeElement (x.step a)) x = ∫ ω in f ⁻¹' Ici a, f ω ∂ν := by
  have hm : Measurable fun t : ℝ => if a ≤ t then t else 0 :=
    Measurable.ite measurableSet_Ici measurable_id measurable_const
  have hm2Impl : Measurable fun p : ℝ × ℝ => if a ≤ p.1 then p.2 else 0 :=
    Measurable.ite (measurableSet_Ici.preimage measurable_fst) measurable_snd measurable_const
  rw [matrixEqMeasure_2, measureIdentity_52, integral_map (measurable_id'.prodMk measurable_id').aemeasurable
    hm2Impl.aestronglyMeasurable]
  dsimp only
  rw [integralEqSSup hx hm, ← integral_indicator (measurableSet_Ici.preimage (Φ.measurableGtENNReal hx))]
  congr 1

theorem subringIci (hx : Φ.Rep f x) (a : ℝ) : Φ.subringInProof_10 (f ⁻¹' Ici a) (x.step a) := by
  obtain ⟨U, hU⟩ := existsMvPowerSeries Φ (measurableSet_Ici.preimage (Φ.measurableGtENNReal hx))
  have hvU : val U = val (x.step a) := by rw [hU.aevalEqC, polynomialLePos hx]
  have hip := sub_eq_zero.2 ((matrixEqIci hx a).trans (hU.lowIdentity hx).symm)
  rw [stepIdentity_3, stepIdentity_3,
    ← integral_sub (integrableGtStep _ x) (integrableGtStep _ x)] at hip
  have hnn : ∀ b, 0 ≤ (val (x.step a ⊓ x.step b) - if b ≤ 0 then val (x.step a) else 0) -
      (val (U ⊓ x.step b) - if b ≤ 0 then val U else 0) := fun b => by
    rw [hvU, sub_sub_sub_cancel_right, sub_nonneg]
    rcases le_or_gt b a with hb | hb
    · rw [inf_eq_left.2 (x.anti hb), ← hvU]; exact strictMonotoneLe inf_le_left
    · rw [inf_eq_right.2 (x.anti hb.le)]; exact strictMonotoneLe inf_le_right
  have hae := (integral_eq_zero_iff_of_nonneg hnn
    ((integrableGtStep _ x).sub (integrableGtStep _ x))).1 hip
  have hle : U ≤ x.step a := by
    rw [x.left a]
    refine le_iInf₂ fun b hb => ?_
    have hNeInProof : (ae (volume.restrict (Ioo b a))).NeBot := by
      rw [ae_neBot]; simpa using hb
    obtain ⟨t, ht, hDt⟩ := ((ae_restrict_mem (measurableSet_Ioo : MeasurableSet (Ioo b a))).and
      (ae_restrict_of_ae hae)).exists
    have e : val (U ⊓ x.step t) = val U := by
      simp only [Pi.zero_apply, hvU, sub_sub_sub_cancel_right, inf_eq_left.2 (x.anti ht.2.le)]
        at hDt
      linarith
    exact (inf_eq_left.1 (aEqB_3 inf_le_left e.ge)).trans (x.anti ht.1.le)
  exact aEqB_3 hle hvU.ge ▸ hU

theorem distEqPow_6 (hx : Φ.Rep f x) (hy : Φ.Rep g y) : jointRankMeasure x y = ν.map fun ω => (f ω, g ω) := by
  refine measureIdentity x y fun a b => ?_
  rw [measureReal_def, Measure.map_apply ((Φ.measurableGtENNReal hx).prodMk (Φ.measurableGtENNReal hy))
    (measurableSet_Ici.prod measurableSet_Ici), mk_preimage_prod, ← measureReal_def,
    (subringIci hx a).realIdentity_6 (subringIci hy b)]

theorem integralEqZero (hx : Φ.Rep f x) (hy : Φ.Rep g y) (hz : Φ.Rep h z)
    (inf : ∀ a b, 0 ≤ conePairing (ofLatticeElement (y.step a ⊓ z.step b)) x)
    (sup : ∀ a b, 0 ≤ conePairing (ofLatticeElement (y.step a ⊔ z.step b)) x)
    (hy0 : ∀ a, conePairing (ofLatticeElement (y.step a)) x = 0) (hz0Impl : ∀ b, conePairing (ofLatticeElement (z.step b)) x = 0) {F : ℝ × ℝ → ℝ}
    (hF : Measurable F) (isIntegralIff : Integrable (fun ω => f ω * F (g ω, h ω)) ν) :
    ∫ ω, f ω * F (g ω, h ω) ∂ν = 0 := by
  have hf := (Φ.memLp hx).integrable one_le_two
  refine integralEqZero_2 (G := fun ω => (g ω, h ω)) (Φ.measurableGtENNReal hx) hf
    ((Φ.measurableGtENNReal hy).prodMk (Φ.measurableGtENNReal hz)) (fun a b => ?_) hF isIntegralIff
  have hA := subringIci hy a
  have hB := subringIci hz b
  have key : conePairing (ofLatticeElement (y.step a ⊔ z.step b)) x + conePairing (ofLatticeElement (y.step a ⊓ z.step b)) x
      = conePairing (ofLatticeElement (y.step a)) x + conePairing (ofLatticeElement (z.step b)) x := by
    rw [(hA.submoduleEqTop hB).lowIdentity hx, (hA.degreeOfLeN hB).lowIdentity hx, hA.lowIdentity hx, hB.lowIdentity hx,
      ← integral_indicator (hA.measurableGtENNReal.union hB.measurableGtENNReal), ← integral_indicator (hA.measurableGtENNReal.inter hB.measurableGtENNReal),
      ← integral_indicator hA.measurableGtENNReal, ← integral_indicator hB.measurableGtENNReal,
      ← integral_add (hf.indicator (hA.measurableGtENNReal.union hB.measurableGtENNReal)) (hf.indicator (hA.measurableGtENNReal.inter hB.measurableGtENNReal)),
      ← integral_add (hf.indicator hA.measurableGtENNReal) (hf.indicator hB.measurableGtENNReal)]
    simp only [indicator_union_add_inter_apply]
  rw [mk_preimage_prod, ← (hA.degreeOfLeN hB).lowIdentity hx]
  linarith [inf a b, sup a b, hy0 a, hz0Impl b]

theorem univIciEqIci (hx : Φ.Rep f x) (hy : Φ.Rep g y) (a : ℝ) :
    univIci x y a = ∫ ω in g ⁻¹' Ici a, f ω ^ 2 ∂ν := by
  have hG := (Φ.measurableGtENNReal hx).prodMk (Φ.measurableGtENNReal hy)
  rw [univIci, distEqPow_6 hx hy, setIntegral_map (MeasurableSet.univ.prod measurableSet_Ici)
    (measurable_fst.pow_const 2).aestronglyMeasurable hG.aemeasurable, mk_preimage_prod,
    preimage_univ, univ_inter]

theorem univIciIdentity (hx : Φ.Rep f x) (hy : Φ.Rep g y) (c : ℝ≥0) (a : ℝ) :
    univIci (c • x) y a = c ^ 2 * univIci x y a := by
  rw [univIciEqIci (Φ.smul c hx) hy, univIciEqIci hx hy, ← integral_const_mul]
  congr 1; funext ω; ring

theorem indicatorIdentityIdentity_4 (hx : Φ.Rep f x) (hy : Φ.Rep g y) (hz : Φ.Rep h z) (a : ℝ)
    (h0 : ∫ ω in h ⁻¹' Ici a, f ω * g ω ∂ν = 0) :
    univIci (x ⊞₂ y) z a = univIci x z a + univIci y z a := by
  rw [univIciEqIci (Φ.add hx hy) hz, univIciEqIci hx hz, univIciEqIci hy hz]
  simp only [add_sq', mul_assoc]
  have i1Impl := (integralEqLog hx).restrict (s := h ⁻¹' Ici a)
  have i2Impl := (integralEqLog hy).restrict (s := h ⁻¹' Ici a)
  rw [integral_add (f := fun ω => f ω ^ 2 + g ω ^ 2) (i1Impl.add i2Impl)
    (((integrableGtMeasure hx hy).restrict).const_mul 2), integral_add i1Impl i2Impl, integral_const_mul, h0,
    mul_zero, add_zero]

theorem univIciDist (hx : Φ.Rep f x) (hy : Φ.Rep g y) (hz : Φ.Rep h z) (a : ℝ) :
    |√(univIci x z a) - √(univIci y z a)| ≤ dist x y := by
  have hB : MeasurableSet (h ⁻¹' Ici a) := measurableSet_Ici.preimage (Φ.measurableGtENNReal hz)
  obtain ⟨x', hx'⟩ := Φ.ex ((Φ.measurableGtENNReal hx).indicator hB) ((Φ.memLp hx).indicator hB)
  obtain ⟨y', hy'⟩ := Φ.ex ((Φ.measurableGtENNReal hy).indicator hB) ((Φ.memLp hy).indicator hB)
  have e : ∀ {k : Ω → ℝ} {w w' : L2Filtration L}, Φ.Rep k w → Φ.Rep ((h ⁻¹' Ici a).indicator k) w' →
      univIci w z a = radius w' ^ 2 := fun hw hw' => by
    rw [univIciEqIci hw hz, powEqFinrank hw', ← integral_indicator hB]
    congr 1; funext ω
    by_cases hω : ω ∈ h ⁻¹' Ici a <;> simp [hω]
  have hd : dist x' y' ^ 2 ≤ dist x y ^ 2 := by
    rw [distEqSubmodule hx' hy', distEqSubmodule hx hy]
    refine integral_mono_of_nonneg (Eventually.of_forall fun ω => sq_nonneg _)
      ((Φ.memLp hx).sub (Φ.memLp hy)).integrable_sq (Eventually.of_forall fun ω => ?_)
    by_cases hω : ω ∈ h ⁻¹' Ici a <;> simp [hω, sq_nonneg]
  rw [e hx hx', e hy hy', Real.sqrt_sq (valueNonneg _), Real.sqrt_sq (valueNonneg _)]
  exact (abs_dist_sub_le x' y' 0).trans
    ((pow_le_pow_iff_left₀ dist_nonneg dist_nonneg two_ne_zero).1 hd)

theorem integralIdentity_5 (hx : Φ.Rep f x) (hy : Φ.Rep g y) {c : ℝ}
    (hc : ∀ a, univIci x y a = val (y.step a) * c) {F : ℝ → ℝ} (hF : Measurable F)
    (i₁ : Integrable (fun ω => f ω ^ 2 * F (g ω)) ν) (i₂ : Integrable (fun ω => F (g ω)) ν) :
    ∫ ω, f ω ^ 2 * F (g ω) ∂ν = c * ∫ ω, F (g ω) ∂ν := by
  rcases lt_or_ge c 0 with hc0 | hc0
  · have hvImpl : ∀ a, val (y.step a) = 0 := fun a => le_antisymm
      (by nlinarith [padicValRatNonneg (y.step a), univIciNonneg x y a, hc a]) (padicValRatNonneg _)
    have r := realEqRank Φ
    rw [← (by simpa [hvImpl] using tendstoGtStep_4 y : 0 = totalRank L), measureReal_eq_zero_iff] at r
    simp [Measure.measure_univ_eq_zero.1 r]
  · have hg := Φ.measurableGtENNReal hy
    have fin : IsFiniteMeasure (ν.withDensity fun ω => ENNReal.ofReal (f ω ^ 2)) :=
      isFiniteMeasure_withDensity (integralEqLog hx).lintegral_lt_top.ne
    have hmeas : (ν.withDensity fun ω => ENNReal.ofReal (f ω ^ 2)).map g =
        ENNReal.ofReal c • ν.map g := by
      refine Measure.ext_of_Ici _ _ fun a => ?_
      rw [Measure.map_apply hg measurableSet_Ici,
        withDensity_apply _ (measurableSet_Ici.preimage hg), Measure.smul_apply,
        Measure.map_apply hg measurableSet_Ici, smul_eq_mul,
        ← ofReal_integral_eq_lintegral_ofReal (integralEqLog hx).integrableOn
          (Eventually.of_forall fun ω => sq_nonneg (f ω)), ← univIciEqIci hx hy, hc a, polynomialLePos hy,
        ENNReal.ofReal_mul measureReal_nonneg, ofReal_measureReal, mul_comm]
    have e1 : ∫ t, F t ∂((ν.withDensity fun ω => ENNReal.ofReal (f ω ^ 2)).map g) =
        ∫ ω, f ω ^ 2 * F (g ω) ∂ν := by
      rw [integral_map hg.aemeasurable hF.aestronglyMeasurable,
        integral_withDensity_eq_integral_toReal_smul
          ((Φ.measurableGtENNReal hx).pow_const 2).ennreal_ofReal
          (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      congr 1; funext ω; simp [sq_nonneg]
    rw [← e1, hmeas, integral_smul_measure, integral_map hg.aemeasurable hF.aestronglyMeasurable,
      ENNReal.toReal_ofReal hc0, smul_eq_mul]

end ArithmeticProofFramework.L2Filtration.Flat
