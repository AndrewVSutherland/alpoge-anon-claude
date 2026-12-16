import Mathlib
import P.EllipticTranscendence.IsogenyEstimates.AffineHeight
import P.EllipticTranscendence.IsogenyEstimates.RatFuncDenom
import P.EllipticTranscendence.IsogenyEstimates.TaylorExpansion
import P.EllipticTranscendence.IsogenyEstimates.AddValuationWithTop
import P.EllipticTranscendence.IsogenyEstimates.Subfield
import P.EllipticTranscendence.IsogenyEstimates.IdealBound

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimates.G.OneLtAbsNormMaxSynthPendingDepthTheory

open IsogenyEstimates IsogenyEstimates.G NumberField IsDedekindDomain IntermediateField

theorem idealBound_16 {F : Type} [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)) :
    (1 : ℝ) ≤ (Ideal.absNorm w.asIdeal : ℝ) := by
  exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm w).le

theorem h1SubNeZero : G.NumberFieldLogFinrankCondition_3 := by
  intro F _ _ t h0 h1
  classical
  have h1Impl : (1 - t) ≠ 0 := sub_ne_zero.2 (Ne.symm h1)
  have supportGtLog_2 : ∀ x : F, x ≠ 0 → {w : HeightOneSpectrum (𝓞 F) | w.valuation F x ≠ 1}.Finite := by
    intro x hx
    have h2 : (Function.mulSupport fun w : FinitePlace F => w x).Finite := FinitePlace.hasFiniteMulSupport hx
    refine (h2.image FinitePlace.maximalIdeal).subset ?_
    intro w hw
    refine ⟨FinitePlace.mk w, ?_, FinitePlace.maximalIdeal_mk w⟩
    simp only [Function.mem_mulSupport, FinitePlace.mk_apply, FinitePlace.norm_embedding]
    intro h
    exact hw ((coreIffValuation_2 w x).1 h)
  have hfin : {w : HeightOneSpectrum (𝓞 F) | w.valuation F t ≠ 1 ∨ w.valuation F (1 - t) ≠ 1}.Finite :=
    (supportGtLog_2 t h0).union (supportGtLog_2 _ h1Impl)
  have hS : ∀ w, w ∈ hfin.toFinset ↔ (w.valuation F t ≠ 1 ∨ w.valuation F (1 - t) ≠ 1) := fun w => by simp
  have hradImpl : heightOneSpectrumValuation_16 F t = ∏ w ∈ hfin.toFinset, (Ideal.absNorm w.asIdeal : ℝ) := by
    unfold heightOneSpectrumValuation_16
    rw [finprod_eq_prod_of_mulSupport_subset (s := hfin.toFinset)]
    · apply Finset.prod_congr rfl
      intro w hw
      rw [if_pos ((hS w).1 hw)]
    · intro w hw
      by_contra hn
      apply (Function.mem_mulSupport.1 hw)
      rw [if_neg (fun h => hn (Finset.mem_coe.2 ((hS w).2 h)))]
  have differentiableOnEqExp : Real.log (heightOneSpectrumValuation_16 F t) = ∑ w ∈ hfin.toFinset, Real.log (Ideal.absNorm w.asIdeal : ℝ) := by
    rw [hradImpl, Real.log_prod]
    intro w _
    have := idealBound_16 w
    linarith
  have hd : (0 : ℝ) < (Module.finrank ℚ F : ℝ) := by exact_mod_cast Module.finrank_pos
  refine ⟨?_, hfin.toFinset, hS, ?_⟩
  · unfold logFinrank_8
    rw [differentiableOnEqExp]
    exact div_nonneg (Finset.sum_nonneg fun w _ => Real.log_nonneg (idealBound_16 w)) hd.le
  · unfold logFinrank_8
    rw [differentiableOnEqExp]

theorem asIdealIdeal_3 : G.NumberFieldHeightOneSpectrum_41 := by
  intro F _ _ m hm S hS
  classical
  have hdvd : ∏ w ∈ S, w.asIdeal ∣ Ideal.span {(m : 𝓞 F)} := by
    have := Finset.prod_primes_dvd (s := S.image (fun w => w.asIdeal)) (Ideal.span {(m : 𝓞 F)})
      (by
        intro a ha
        obtain ⟨w, _, rfl⟩ := Finset.mem_image.1 ha
        exact w.prime)
      (by
        intro a ha
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 ha
        exact Ideal.dvd_span_singleton.2 (hS w hw))
    rwa [Finset.prod_image (fun a _ b _ h => HeightOneSpectrum.ext h)] at this
  have h2 := map_dvd Ideal.absNorm hdvd
  rw [map_prod, Ideal.absNorm_span_natCast, RingOfIntegers.rank] at h2
  have h3 : ∏ w ∈ S, Ideal.absNorm w.asIdeal ≤ m ^ Module.finrank ℚ F := Nat.le_of_dvd (by positivity) h2
  have h4 : ∏ w ∈ S, (Ideal.absNorm w.asIdeal : ℝ) ≤ (m : ℝ) ^ Module.finrank ℚ F := by exact_mod_cast h3
  have h5 : (0 : ℝ) < ∏ w ∈ S, (Ideal.absNorm w.asIdeal : ℝ) :=
    Finset.prod_pos fun w _ => lt_of_lt_of_le one_pos (idealBound_16 w)
  calc ∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal : ℝ) = Real.log (∏ w ∈ S, (Ideal.absNorm w.asIdeal : ℝ)) := by
        rw [Real.log_prod]
        intro w _
        have := idealBound_16 w
        linarith
    _ ≤ Real.log ((m : ℝ) ^ Module.finrank ℚ F) := Real.log_le_log h5 h4
    _ = (Module.finrank ℚ F : ℝ) * Real.log m := by rw [Real.log_pow]


theorem neCore_2 : G.NumberFieldHeightOneSpectrum_91 := by
  intro E F _ _ _ _ φ w finsuppStrictBound c hc hφ y q T ⟨hy, hq, ht, hT⟩
  have hc0 : c ≠ 0 := hc.ne'
  have le1Impl : ∀ x : E, Core.numberFieldHeightOneSpectrum w (φ x) ≤ 1 → Core.numberFieldHeightOneSpectrum finsuppStrictBound x ≤ 1 := by
    intro x hx
    rw [hφ] at hx
    exact (pow_le_one_iff_of_nonneg (AbsoluteValue.nonneg _ _) hc0).1 hx
  refine ⟨fun i => (coreIffValuation _ _).1 (le1Impl _ ((coreIffValuation _ _).2 (hy i))),
    fun i => (coreIffValuation _ _).1 (le1Impl _ ((coreIffValuation _ _).2 (hq i))), ?_, ?_⟩
  · have : Core.numberFieldHeightOneSpectrum w (φ (q 0 - y 0)) < 1 := by simpa using ht
    rw [hφ] at this
    exact (pow_lt_one_iff_of_nonneg (AbsoluteValue.nonneg _ _) hc0).1 this
  · intro i hi
    have h := hT i hi
    have e1 : ∀ P : MvPolynomial (Fin 5) ℤ, MvPolynomial.aeval (fun i => φ (y i)) P =
        φ (MvPolynomial.aeval y P) := by
      intro P
      have := MvPolynomial.map_aeval (R := ℤ) y φ P
      rw [this, MvPolynomial.aeval_def]
      congr 1
      exact Subsingleton.elim _ _
    have e2 : ((T.factorial : F) * (φ (q i) - ∑ j ∈ Finset.range T,
          MvPolynomial.aeval (fun i => φ (y i)) ((D ℤ)^[j] (MvPolynomial.X i)) * (φ (q 0) - φ (y 0)) ^ j / (j.factorial : F))) =
        φ ((T.factorial : E) * (q i - ∑ j ∈ Finset.range T,
          MvPolynomial.aeval y ((D ℤ)^[j] (MvPolynomial.X i)) * (q 0 - y 0) ^ j / (j.factorial : E))) := by
      simp only [e1, map_mul, map_sub, map_sum, map_div₀, map_pow, map_natCast]
    rw [e2, ← map_sub, hφ, hφ, ← pow_mul, mul_comm c T, pow_mul] at h
    exact (pow_le_pow_iff_left₀ (AbsoluteValue.nonneg _ _) (pow_nonneg (AbsoluteValue.nonneg _ _) _) hc0).1 h

theorem mvPolynomialAeval_54 : G.NumberFieldValuationCondition_4 := by
  intro E F _ _ _ _ φ y M
  have e1 : ∀ P : MvPolynomial (Fin 5) ℤ, MvPolynomial.aeval (fun i => φ (y i)) P =
      φ (MvPolynomial.aeval y P) := by
    intro P
    have := MvPolynomial.map_aeval (R := ℤ) y φ P
    rw [this, MvPolynomial.aeval_def]
    congr 1
    exact Subsingleton.elim _ _
  have e2 : ∀ P : MvPolynomial (Fin 5) ℚ, MvPolynomial.aeval (fun i => φ (y i)) P =
      φ (MvPolynomial.aeval y P) := by
    intro P
    have := MvPolynomial.map_aeval (R := ℚ) y φ P
    rw [this, MvPolynomial.aeval_def]
    congr 1
    exact Subsingleton.elim _ _
  constructor
  · unfold ValuationCondition
    rw [e1, e1, map_eq_zero, map_ne_zero]
  · unfold Core.IntermediateFieldSubmoduleMatrixData
    simp only [e2, map_eq_zero]



end IsogenyEstimates.G.OneLtAbsNormMaxSynthPendingDepthTheory

namespace IsogenyEstimates.G

theorem absNormInProof : NumberFieldLogFinrankCondition_3 := OneLtAbsNormMaxSynthPendingDepthTheory.h1SubNeZero

theorem absNormInProof_3 : NumberFieldHeightOneSpectrum_41 := OneLtAbsNormMaxSynthPendingDepthTheory.asIdealIdeal_3

theorem neCore : NumberFieldHeightOneSpectrum_91 := OneLtAbsNormMaxSynthPendingDepthTheory.neCore_2

theorem absNormInProof_2 : NumberFieldValuationCondition_4 := OneLtAbsNormMaxSynthPendingDepthTheory.mvPolynomialAeval_54

end IsogenyEstimates.G
