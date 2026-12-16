import Mathlib
import P.EllipticTranscendence.DifferentialElimination.VarsCore
import P.EllipticTranscendence.DifferentialElimination.IsAlgebraicAlgebraMap

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimates.X.MaxSynthPendingDepthLtDefTheory

open MvPolynomial NumberField IsDedekindDomain IsogenyEstimates.G IsogenyEstimates.E

noncomputable section

lemma coreLeOne {F : Type} [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)) (x : F)
    (h : w.valuation F x ≤ 1) : Core.numberFieldHeightOneSpectrum w x ≤ 1 := by
  have h1 : Core.numberFieldHeightOneSpectrum w x = (WithZeroMulInt.toNNReal (HeightOneSpectrum.absNorm_ne_zero w)
      (w.valuation F x) : ℝ) := rfl
  have h2 : (WithZeroMulInt.toNNReal (HeightOneSpectrum.absNorm_ne_zero w) (w.valuation F x)) ≤ 1 := by
    have := (WithZeroMulInt.toNNReal_strictMono (HeightOneSpectrum.one_lt_absNorm_nnreal w)).monotone h
    simpa using this
  rw [h1]; exact_mod_cast h2

lemma coreIdentity_4 {F : Type} [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)) (a b : F) :
    Core.numberFieldHeightOneSpectrum w (a * b) = Core.numberFieldHeightOneSpectrum w a * Core.numberFieldHeightOneSpectrum w b := AbsoluteValue.map_mul _ _ _

lemma coreIdentity_7 {F : Type} [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)) (a : F) (n : ℕ) :
    Core.numberFieldHeightOneSpectrum w (a ^ n) = Core.numberFieldHeightOneSpectrum w a ^ n := AbsoluteValue.map_pow _ _ _

lemma coreLeOne_5 {F : Type} [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F))
    (ξ : Fin 10 → F) (hξ : ∀ i, Core.numberFieldHeightOneSpectrum w (ξ i) ≤ 1) (P : MvPolynomialCarrier_2) : Core.numberFieldHeightOneSpectrum w (aeval ξ P) ≤ 1 := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, algebraMap_int_eq, eq_intCast]
    exact HeightOneSpectrum.adicAbv_intCast_le_one F w a
  | add p q hp hq =>
    rw [map_add]
    exact (HeightOneSpectrum.adicAbv_add_le_max F w _ _).trans (max_le hp hq)
  | mul_X p i hp =>
    rw [map_mul, aeval_X, coreIdentity_4]
    calc _ ≤ (1 : ℝ) * 1 := mul_le_mul hp (hξ i) (by positivity) zero_le_one
      _ = 1 := one_mul 1

lemma coreLeB {F : Type} [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)) {ι : Type}
    (s : Finset ι) (g : ι → F) (B : ℝ) (hB : 0 ≤ B) (hg : ∀ i ∈ s, Core.numberFieldHeightOneSpectrum w (g i) ≤ B) :
    Core.numberFieldHeightOneSpectrum w (∑ i ∈ s, g i) ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hB
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine (HeightOneSpectrum.adicAbv_add_le_max F w _ _).trans (max_le (hg a (by simp)) ?_)
    exact ih (fun i hi => hg i (by simp [hi]))

lemma logLeFinrank_32 {F : Type} [Field F] [NumberField F] (S' : Finset (FinitePlace F)) (n0 : ℤ)
    (hn0Impl : n0 ≠ 0) :
    ∑ v ∈ S', Real.log (v (n0 : F))⁻¹ ≤ (Module.finrank ℚ F : ℝ) * Real.log |(n0 : ℝ)| := by
  classical
  have hCoeffNeMapZero : (n0 : F) ≠ 0 := by exact_mod_cast hn0Impl
  have hpos : ∀ v : FinitePlace F, 0 < v (n0 : F) := fun v => by
    have := v.pos_iff.mpr hCoeffNeMapZero; exact this
  have hle : ∀ v : FinitePlace F, 1 ≤ (v (n0 : F))⁻¹ := fun v =>
    (one_le_inv₀ (hpos v)).mpr (IsogenyEstimates.G.FinprodInvDistribCiSupMonoTheory.oneBound_95 v n0)
  set f : FinitePlace F → ℝ := fun v => if v ∈ S' then (v (n0 : F))⁻¹ else 1 with hf
  have hfsImpl : Function.HasFiniteMulSupport (fun v : FinitePlace F => (v (n0 : F))⁻¹) :=
    (FinitePlace.hasFiniteMulSupport hCoeffNeMapZero).inv
  have h1 : ∏ᶠ v, f v ≤ ∏ᶠ v : FinitePlace F, (v (n0 : F))⁻¹ :=
    IsogenyEstimates.G.FinprodInvDistribCiSupMonoTheory.prodBound_7 (fun v => by
      simp only [hf]; split_ifs
      · exact hle v
      · exact le_refl 1) (fun v => by
      simp only [hf]; split_ifs
      · exact le_refl _
      · exact hle v) hfsImpl
  have h2 : ∏ᶠ v, f v = ∏ v ∈ S', (v (n0 : F))⁻¹ := by
    rw [finprod_eq_prod_of_mulSupport_subset f (s := S')]
    · exact Finset.prod_congr rfl (fun v hvImpl => by simp [hf, hvImpl])
    · intro v hvImpl
      by_contra h
      rw [Finset.mem_coe] at h
      exact hvImpl (by simp [hf, h])
  have h3 : ∏ᶠ v : FinitePlace F, (v (n0 : F))⁻¹ = |(n0 : ℝ)| ^ Module.finrank ℚ F := by
    rw [finprod_inv_distrib, IsogenyEstimates.G.FinprodInvDistribCiSupMonoTheory.finitePlaceEqFinrank_6 n0 hn0Impl, inv_inv]
  rw [← Real.log_prod (fun v _ => (inv_pos.mpr (hpos v)).ne'), ← Real.log_pow]
  apply Real.log_le_log (Finset.prod_pos (fun v _ => inv_pos.mpr (hpos v)))
  rw [← h2, ← h3]; exact h1

end

end IsogenyEstimates.X.MaxSynthPendingDepthLtDefTheory

namespace IsogenyEstimates.X

open MvPolynomial NumberField IsDedekindDomain IsogenyEstimates.G IsogenyEstimates.E

theorem inlInrKey : NumberFieldHeightOneSpectrum_36 := by
  intro F _ _ S ξ t N n0 hn0Impl inlInr hS
  classical
  have hCoeffNeMapZero : (n0 : F) ≠ 0 := by exact_mod_cast hn0Impl
  have key : ∀ w ∈ S, Core.numberFieldHeightOneSpectrum w (n0 : F) ≤ Core.numberFieldHeightOneSpectrum w t := by
    intro w hw
    obtain ⟨hξ, ht1Impl, hNt⟩ := hS w hw
    have hAevalIffEval : ∀ i, Core.numberFieldHeightOneSpectrum w (ξ i) ≤ 1 := fun i => MaxSynthPendingDepthLtDefTheory.coreLeOne w _ (hξ i)
    have hdegImpl : (N.map (ev ξ)).natDegree < N.natDegree + 1 :=
      Nat.lt_succ_of_le (Polynomial.natDegree_map_le)
    rw [Polynomial.eval_eq_sum_range' hdegImpl, Finset.sum_range_succ'] at hNt
    set R := ∑ i ∈ Finset.range N.natDegree, (N.map (ev ξ)).coeff (i + 1) * t ^ (i + 1) with hR
    have hc0 : (N.map (ev ξ)).coeff 0 * t ^ 0 = (n0 : F) := by
      rw [Polynomial.coeff_map, inlInr, pow_zero, mul_one]
      simp [ev]
    rw [hc0] at hNt
    have factorialInProof_189 : Core.numberFieldHeightOneSpectrum w R ≤ Core.numberFieldHeightOneSpectrum w t := by
      apply MaxSynthPendingDepthLtDefTheory.coreLeB w _ _ _ (by positivity)
      intro i _
      rw [MaxSynthPendingDepthLtDefTheory.coreIdentity_4, MaxSynthPendingDepthLtDefTheory.coreIdentity_7, Polynomial.coeff_map]
      have ha : Core.numberFieldHeightOneSpectrum w (ev ξ (N.coeff (i + 1))) ≤ 1 := MaxSynthPendingDepthLtDefTheory.coreLeOne_5 w ξ hAevalIffEval _
      have htp : Core.numberFieldHeightOneSpectrum w t ^ (i + 1) ≤ Core.numberFieldHeightOneSpectrum w t := by
        calc Core.numberFieldHeightOneSpectrum w t ^ (i + 1) ≤ Core.numberFieldHeightOneSpectrum w t ^ 1 :=
              pow_le_pow_of_le_one (by positivity) ht1Impl.le (by omega)
          _ = _ := pow_one _
      calc _ ≤ 1 * Core.numberFieldHeightOneSpectrum w t := mul_le_mul ha htp (by positivity) zero_le_one
        _ = _ := one_mul _
    have he : (n0 : F) = (R + n0) + (-R) := by ring
    rw [he]
    refine (HeightOneSpectrum.adicAbv_add_le_max F w _ _).trans (max_le hNt ?_)
    rw [AbsoluteValue.map_neg]; exact factorialInProof_189
  have step : ∀ w ∈ S, Real.log (Core.numberFieldHeightOneSpectrum w t)⁻¹ ≤ Real.log (Core.numberFieldHeightOneSpectrum w (n0 : F))⁻¹ := by
    intro w hw
    have hp : 0 < Core.numberFieldHeightOneSpectrum w (n0 : F) := AbsoluteValue.pos _ hCoeffNeMapZero
    have := key w hw
    exact Real.log_le_log (inv_pos.mpr (hp.trans_le this)) (inv_anti₀ hp this)
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  rw [← Finset.sum_div, div_le_iff₀ hd]
  calc ∑ w ∈ S, Real.log (Core.numberFieldHeightOneSpectrum w t)⁻¹ ≤ ∑ w ∈ S, Real.log (Core.numberFieldHeightOneSpectrum w (n0 : F))⁻¹ :=
        Finset.sum_le_sum step
    _ = ∑ v ∈ S.map ⟨FinitePlace.mk, fun a b h => FinitePlace.mk_eq_iff.mp h⟩,
          Real.log (v (n0 : F))⁻¹ := by
        rw [Finset.sum_map]
        refine Finset.sum_congr rfl (fun w _ => ?_)
        show _ = Real.log ((FinitePlace.mk w) (n0 : F))⁻¹
        rw [FinitePlace.mk_apply, FinitePlace.norm_embedding]
    _ ≤ (Module.finrank ℚ F : ℝ) * Real.log |(n0 : ℝ)| := MaxSynthPendingDepthLtDefTheory.logLeFinrank_32 _ n0 hn0Impl
    _ = _ := mul_comm _ _

end IsogenyEstimates.X
