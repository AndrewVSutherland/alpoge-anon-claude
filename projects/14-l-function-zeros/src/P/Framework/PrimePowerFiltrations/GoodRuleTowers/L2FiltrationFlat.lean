module

public import P.Framework.PrimePowerFiltrations.GoodRuleTowers.UnivLeAdd
public import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.MatrixIdentity

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework

theorem integralEqZero_2 {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {f : Ω → ℝ} {G : Ω → ℝ × ℝ} (hf : Measurable f) (int : Integrable f ν) (hG : Measurable G)
    (h : ∀ a b, ∫ ω in G ⁻¹' (Ici a ×ˢ Ici b), f ω ∂ν = 0) {F : ℝ × ℝ → ℝ} (hF : Measurable F)
    (isIntegralIff : Integrable (fun ω => f ω * F (G ω)) ν) : ∫ ω, f ω * F (G ω) ∂ν = 0 := by
  let μ₁ := (ν.withDensity fun ω => ENNReal.ofReal (f ω)).map G
  let μ₂ := (ν.withDensity fun ω => ENNReal.ofReal (-f ω)).map G
  have : IsFiniteMeasure (ν.withDensity fun ω => ENNReal.ofReal (f ω)) :=
    isFiniteMeasure_withDensity_ofReal int.2
  have : IsFiniteMeasure (ν.withDensity fun ω => ENNReal.ofReal (-f ω)) :=
    isFiniteMeasure_withDensity_ofReal int.neg.2
  have push : ∀ g : Ω → ℝ, Measurable g → ∀ H : ℝ × ℝ → ℝ, Measurable H →
      ∫ p, H p ∂(ν.withDensity fun ω => ENNReal.ofReal (g ω)).map G
        = ∫ ω, max (g ω) 0 * H (G ω) ∂ν := by
    intro g hg H hH
    rw [integral_map hG.aemeasurable hH.aestronglyMeasurable]
    erw [integral_withDensity_eq_integral_smul hg.real_toNNReal]
    simp [NNReal.smul_def, Real.coe_toNNReal']
  have split : ∀ H : ℝ × ℝ → ℝ, Measurable H → Integrable (fun ω => f ω * H (G ω)) ν →
      ∫ ω, f ω * H (G ω) ∂ν = ∫ p, H p ∂μ₁ - ∫ p, H p ∂μ₂ := by
    intro H hH hi
    have part : ∀ g : Ω → ℝ, Measurable g → (∀ ω, |g ω| ≤ |f ω|) →
        Integrable (fun ω => max (g ω) 0 * H (G ω)) ν := fun g hg hgf =>
      hi.norm.mono' ((hg.max measurable_const).mul (hH.comp hG)).aestronglyMeasurable
        (Eventually.of_forall fun ω => by
          simp only [norm_mul, Real.norm_eq_abs]; gcongr ?_ * _
          rcases le_total (g ω) 0 with hg0 | hg0 <;> simp [hg0, hgf ω])
    rw [push f hf H hH, push (fun ω => -f ω) hf.neg H hH,
      ← integral_sub (part f hf fun _ => le_rfl)
        (part (fun ω => -f ω) hf.neg fun _ => (abs_neg _).le)]
    congr 1 with ω
    rw [← sub_mul, max_zero_sub_max_neg_zero_eq_self]
  have eq : μ₁ = μ₂ := by
    refine L2Filtration.genMeasurableSpaceEq fun a b => ?_
    have hQ : MeasurableSet (Ici a ×ˢ Ici b) := measurableSet_Ici.prod measurableSet_Ici
    have e : (fun ω => f ω * (Ici a ×ˢ Ici b).indicator 1 (G ω))
        = (G ⁻¹' (Ici a ×ˢ Ici b)).indicator f := by
      ext ω; simp only [Set.indicator, Pi.one_apply, mem_preimage]; split_ifs <;> simp
    have := split ((Ici a ×ˢ Ici b).indicator 1) (measurable_const.indicator hQ)
      (e ▸ int.indicator (hG hQ))
    rw [integral_indicator_one hQ, integral_indicator_one hQ, e, integral_indicator (hG hQ), h]
      at this
    linarith
  rw [split F hF isIntegralIff, eq, sub_self]

namespace L2Filtration
open RadialMetricAction
variable {L : Type*} [CompleteRankLattice L]

private theorem valueEqZero_1080 {f : ℝ → ℝ} (ae : f =ᵐ[volume] 0) {a : ℝ}
    (cont : Tendsto f (𝓝[<] a) (𝓝 (f a))) : f a = 0 := by
  by_contra hNeInProof
  obtain ⟨l, hl, hsub⟩ :=
    mem_nhdsLT_iff_exists_Ioo_subset.1 (cont.eventually (eventually_ne_nhds hNeInProof))
  have mvPolynomialInProof_1019 : volume (Ioo l a) = 0 :=
    measure_mono_null (fun b hb => by simpa using hsub hb) (ae_iff.1 ae)
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at mvPolynomialInProof_1019
  linarith [mem_Iio.1 hl]

theorem matrixEqZero_44 {x y : L2Filtration L} (hx : x.firstMoment = 0)
    (h : ∀ a, 0 ≤ conePairing (ofLatticeElement (y.step a)) x) (h0 : conePairing y x = 0)
    (a : ℝ) : conePairing (ofLatticeElement (y.step a)) x = 0 := by
  let g : ℝ → ℝ := fun b => conePairing (ofLatticeElement (y.step b)) x
  have hg : (fun b => conePairing (ofLatticeElement (y.step b)) x - if b ≤ 0 then x.firstMoment else 0) = g := by
    ext b; simp [g, hx]
  have int : Integrable g := hg ▸ integrableGtStep_2 y x
  have hint : ∫ b, g b = 0 := by rw [← h0, integrableEqStep y x, hg]
  refine valueEqZero_1080 ((integral_eq_zero_iff_of_nonneg (fun b => h b) int).1 hint) ?_
  exact ((continuousGtMatrix.comp (continuous_id.prodMk continuous_const)).tendsto _).comp
    (tendstoGtStep_3 y a)

theorem mulIdentity_105 (c : ℝ≥0) (x : L2Filtration L) : (c • x).rankMeasure = x.rankMeasure.map fun t : ℝ => c * t := by
  have hm : Measurable fun t : ℝ => (c : ℝ) * t := measurable_const.mul measurable_id
  refine (measureExtOfIciEq (c • x) (μ := x.rankMeasure.map fun t : ℝ => (c : ℝ) * t) fun a => ?_)
  rw [map_measureReal_apply hm measurableSet_Ici]
  rcases eq_or_ne c 0 with rfl | hc
  · rw [RadialMetricAction.valueEqZero_3, stepEqBot]
    by_cases ha : a ≤ 0 <;> simp [ha, rankMeasure_univ, totalRank, CompleteRankLattice.val_bot]
  · have hc' : (0 : ℝ) < c := by positivity
    have : (fun t : ℝ => (c : ℝ) * t) ⁻¹' Ici a = Ici (a / c) := by
      ext t; simp [div_le_iff₀' hc']
    rw [this, rankMeasure_Ici_eq_val_step, stepBoundInProof hc]

theorem prodIdentity_14 {x y : L2Filtration L}
    (h : ∀ a b, val (x.step a ⊓ y.step b) = val (x.step a) * val (y.step b)) :
    jointRankMeasure x y = x.rankMeasure.prod y.rankMeasure := by
  refine (measureIdentity x y (μ := x.rankMeasure.prod y.rankMeasure) fun a b => ?_)
  rw [measureReal_prod_prod, rankMeasure_Ici_eq_val_step, rankMeasure_Ici_eq_val_step, h]

def univIci (x y : L2Filtration L) (a : ℝ) : ℝ := ∫ p in univ ×ˢ Ici a, p.1 ^ 2 ∂jointRankMeasure x y

theorem univIciNonneg (x y : L2Filtration L) (a : ℝ) : 0 ≤ univIci x y a :=
  integral_nonneg fun p => sq_nonneg p.1

theorem univIciLePow (x y : L2Filtration L) (a : ℝ) : univIci x y a ≤ radius x ^ 2 := by
  rw [powEqIntegral, ← map_fst_jointRankMeasure x y, integral_map measurable_fst.aemeasurable (by fun_prop)]
  exact setIntegral_le_integral (memLpGtMeasure x y).integrable_sq
    (Eventually.of_forall fun p => sq_nonneg p.1)

theorem univIciEqStep {x y : L2Filtration L}
    (h : ∀ a b, val (x.step a ⊓ y.step b) = val (x.step a) * val (y.step b))
    (a : ℝ) : univIci x y a = val (y.step a) * radius x ^ 2 := by
  rw [univIci, prodIdentity_14 h, ← Measure.prod_restrict, Measure.restrict_univ,
    integral_fun_fst (fun t : ℝ => t ^ 2), measureReal_restrict_apply_univ, rankMeasure_Ici_eq_val_step, powEqIntegral,
    smul_eq_mul]

structure Flat (L : Type*) [CompleteRankLattice L] {Ω : Type} [MeasurableSpace Ω] (ν : Measure Ω) where
  Rep : (Ω → ℝ) → L2Filtration L → Prop
  measurableGtENNReal : ∀ {f x}, Rep f x → Measurable f
  memLp : ∀ {f x}, Rep f x → MemLp f 2 ν
  ex : ∀ {f}, Measurable f → MemLp f 2 ν → ∃ x, Rep f x
  add : ∀ {f g x y}, Rep f x → Rep g y → Rep (fun ω => f ω + g ω) (x ⊞₂ y)
  smul : ∀ (c : ℝ≥0) {f x}, Rep f x → Rep (fun ω => c * f ω) (c • x)
  lowIdentity : ∀ {f g x y}, Rep f x → Rep g y → conePairing x y = ∫ ω, f ω * g ω ∂ν
  law : ∀ {f x}, Rep f x → x.rankMeasure = ν.map f

theorem TopComapBoundConstData.isFiniteMeasureGtIndicatorIdentity {J : Type} [Fintype J] {x x' : J → L2Filtration L} (h : TopComapBoundConstData x x') :
    ∃ (ν : Measure (J → ℝ)) (_ : IsFiniteMeasure ν) (Φ : Flat L ν),
      ∀ j, Φ.Rep (fun ω => ω j) (x j) := by
  obtain ⟨ν, fin, subMembership, iso, haddImpl, hsmulImpl, hcoord, hPowEqMatrix, -⟩ := h.strictMonoEqUniv
  have subringDvdFactorial : subMembership 0 = 0 := by simpa using hsmulImpl 0 0
  have hSubMembershipEqNorm : ∀ F, radius (subMembership F) = ‖F‖ := fun F => by
    rw [RadialMetricAction.radius, ← subringDvdFactorial, iso.dist_eq, dist_zero_right]
  have matrixEqInner : ∀ F G : Lp ℝ 2 ν, conePairing (subMembership F) (subMembership G) = ∫ ω, F ω * G ω ∂ν := fun F G => by
    have hi : inner ℝ F G = ∫ ω, F ω * G ω ∂ν := by simp [L2.inner_def, mul_comm]
    rw [RadialMetricAction.conePairing, hSubMembershipEqNorm, hSubMembershipEqNorm, iso.dist_eq, dist_eq_norm, norm_sub_sq_real, ← hi]; ring
  have toLp_eq : ∀ {g : (J → ℝ) → ℝ} (hg : MemLp g 2 ν) (F : Lp ℝ 2 ν),
      (F : (J → ℝ) → ℝ) =ᵐ[ν] g → hg.toLp g = F := fun hg F hF =>
    Lp.ext (hg.coeFn_toLp.trans hF.symm)
  refine ⟨ν, fin,
    { Rep := fun f z => Measurable f ∧ ∃ hf : MemLp f 2 ν, subMembership (hf.toLp f) = z
      measurableGtENNReal := fun hz => hz.1
      memLp := fun hz => hz.2.1
      ex := fun memSupportIffCoeffSum hf => ⟨_, memSupportIffCoeffSum, hf, rfl⟩
      add := ?_
      smul := ?_
      lowIdentity := ?_
      law := ?_ }, fun j => ?_⟩
  · rintro f g _ _ ⟨memSupportIffCoeffSum, hf, rfl⟩ ⟨lamBinEntropy, hg, rfl⟩
    refine ⟨memSupportIffCoeffSum.add lamBinEntropy, hf.add hg, ?_⟩
    rw [← haddImpl, toLp_eq _ _]
    exact (Lp.coeFn_add _ _).trans (hf.coeFn_toLp.add hg.coeFn_toLp)
  · rintro c f _ ⟨memSupportIffCoeffSum, hf, rfl⟩
    refine ⟨measurable_const.mul memSupportIffCoeffSum, hf.const_mul _, ?_⟩
    rw [← hsmulImpl, toLp_eq _ _]
    exact (Lp.coeFn_smul _ _).trans (hf.coeFn_toLp.mono fun ω e => by simp [e])
  · rintro f g _ _ ⟨-, hf, rfl⟩ ⟨-, hg, rfl⟩
    rw [matrixEqInner]
    exact integral_congr_ae (hf.coeFn_toLp.mul hg.coeFn_toLp)
  · rintro f _ ⟨-, hf, rfl⟩
    rw [hPowEqMatrix]
    exact Measure.map_congr hf.coeFn_toLp
  · obtain ⟨F, hF, hx, -⟩ := hcoord j
    exact ⟨measurable_pi_apply j, (Lp.memLp F).ae_eq hF, by rw [toLp_eq _ F hF, hx]⟩

end L2Filtration
end ArithmeticProofFramework
