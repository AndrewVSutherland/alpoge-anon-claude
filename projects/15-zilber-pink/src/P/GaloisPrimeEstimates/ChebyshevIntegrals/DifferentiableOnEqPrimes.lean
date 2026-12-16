module

public import P.GaloisPrimeEstimates.ChebyshevIntegrals.SubLeRexp
public import P.GaloisPrimeEstimates.ChebyshevIntegrals.IoiExp

@[expose] public section

namespace ZeroFreeHalfPlane

open Real MeasureTheory Filter Topology Set

theorem filterUpwardsSelfMemNhdsWithinEq {f g : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) {s₀ : ℂ}
    (hs₀ : s₀ ∈ U) (hf : ContinuousAt f s₀) (hg : ContinuousAt g s₀)
    (h : ∀ s ∈ U, s ≠ 1 → s ≠ 2 → s ≠ 3 → f s = g s) : f s₀ = g s₀ := by
  have hNeInProof : ∀ k : ℂ, ∀ᶠ s in 𝓝[≠] s₀, s ≠ k := by
    intro k
    by_cases hk : s₀ = k
    · subst hk
      filter_upwards [self_mem_nhdsWithin] with s hs using hs
    · exact eventually_nhdsWithin_of_eventually_nhds (eventually_ne_nhds hk)
  have logHeightLeFinrank : f =ᶠ[𝓝[≠] s₀] g := by
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds (hU.mem_nhds hs₀), hNeInProof 1, hNeInProof 2,
      hNeInProof 3] with s hs h1 h2 h3
    exact h s hs h1 h2 h3
  exact tendsto_nhds_unique (hf.tendsto.mono_left nhdsWithin_le_nhds)
    ((hg.tendsto.mono_left nhdsWithin_le_nhds).congr' logHeightLeFinrank.symm)

theorem differentiableOnEqPrimes_2 {a : ℕ → ℝ} {α δ ℓ : ℝ} (ha : ∀ p, 0 ≤ a p)
    (ha' : ∀ p, a p ≤ 1) (hα : 0 ≤ α) (hα' : α ≤ 1) (hδ : 0 < δ)
    (hint : ∀ σ < δ, IntegrableOn
      (fun t => |ioiRexp_3 a α t - ℓ| * rexp (σ * t)) (Ioi 0)) :
    ∃ u : ℂ → ℂ, DifferentiableOn ℂ u {w : ℂ | 1 - δ < w.re} ∧ ∀ w : ℂ, 1 < w.re →
      u w = ∑' p : Nat.Primes, (a p * Real.log p : ℂ) * (p : ℂ) ^ (-w) - α / (w - 1) := by
  obtain ⟨L, hL⟩ := existsNNRealLipschitzOnWith_3 ha ha' hα hα'
  set D := iocPrimeRexp a α with hD
  set S := ioiRexp_3 a α with hS
  have hSdef : S = ioiRexp_2 ![12, -24, 12] ![1, 2, 3] D := rfl
  have hByIdentity_553 : ∀ k, 0 < (![1, 2, 3] : Fin 3 → ℝ) k := by
    intro k
    fin_cases k <;> norm_num
  obtain ⟨L', hL'⟩ := existsNNRealLipschitzOnWith_2 (a := ![12, -24, 12]) hByIdentity_553 hL
  rw [← hSdef] at hL'
  have hSc : ContinuousOn S (Ioi 0) := hL'.continuousOn.mono Ioi_subset_Ici_self
  set R : ℂ → ℂ := BddMulAEStronglyMeasurableTheory.ioiExp (fun t => ((S t - ℓ : ℝ) : ℂ)) with hR
  have hIsIntegralEqAdjoinLeIntegral : ∀ σ : ℝ, -δ < σ → IntegrableOn
      (fun t : ℝ => ((S t - ℓ : ℝ) : ℂ) * Complex.exp (-(σ : ℂ) * t)) (Ioi 0) := by
    intro σ hσ
    have hmeas : AEStronglyMeasurable
        (fun t : ℝ => ((S t - ℓ : ℝ) : ℂ) * Complex.exp (-(σ : ℂ) * t))
        (volume.restrict (Ioi 0)) := by
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      exact (Complex.continuous_ofReal.comp_continuousOn (hSc.sub continuousOn_const)).mul
        (by fun_prop)
    refine (hint (-σ) (by linarith)).mono' hmeas (ae_of_all _ fun t => le_of_eq ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
    congr 2
    simp
  have hInsertNotMem : DifferentiableOn ℂ R {s : ℂ | -δ < s.re} := BddMulAEStronglyMeasurableTheory.differentiableOnStrictBound hIsIntegralEqAdjoinLeIntegral
  set MatrixPosDefCondition : ℂ → ℂ := fun z => ∫ t in Ioi (0 : ℝ), (D t : ℂ) * Complex.exp (-z * t) with hderivLift
  have hValuePos_54 : ∀ σ : ℝ, 0 < σ →
      IntegrableOn (fun t : ℝ => (D t : ℂ) * Complex.exp (-(σ : ℂ) * t)) (Ioi 0) := by
    intro σ hσ
    have h1 := SpaceIsOpenCondition_3.integrableOnGtExp_4 (SpaceIsOpenCondition_3.lipschitzWithGtMax hL)
      (z := (σ : ℂ)) (by simpa using hσ)
    refine h1.congr_fun (fun t ht => ?_) measurableSet_Ioi
    have ht' : (0 : ℝ) < t := ht
    simp only [max_eq_left ht'.le]
  have hDifferentiableOnIdentity_6 : DifferentiableOn ℂ MatrixPosDefCondition {s : ℂ | 0 < s.re} := BddMulAEStronglyMeasurableTheory.differentiableOnStrictBound hValuePos_54
  have hBallMembership : ∀ s : ℂ, 0 < s.re →
      ∫ t in Ioi (0 : ℝ), (S t : ℂ) * Complex.exp (-s * t) = ℓ / s + R s := by
    intro s hs
    have hR1 : IntegrableOn (fun t : ℝ => ((S t - ℓ : ℝ) : ℂ) * Complex.exp (-s * t)) (Ioi 0) :=
      BddMulAEStronglyMeasurableTheory.integrableOnGtExp_5 hIsIntegralEqAdjoinLeIntegral (by linarith)
    have hE : IntegrableOn (fun t : ℝ => (ℓ : ℂ) * Complex.exp (-s * t)) (Ioi 0) :=
      (integrableOn_exp_mul_complex_Ioi (a := -s) (by simpa using hs) 0).const_mul _
    have hsplit : ∀ t : ℝ, (S t : ℂ) * Complex.exp (-s * t) =
        ((S t - ℓ : ℝ) : ℂ) * Complex.exp (-s * t) + (ℓ : ℂ) * Complex.exp (-s * t) := by
      intro t
      push_cast
      ring
    have hRs : R s = ∫ t in Ioi (0 : ℝ), ((S t - ℓ : ℝ) : ℂ) * Complex.exp (-s * t) := rfl
    have hs0 : s ≠ 0 := by
      rintro rfl
      simp at hs
    simp_rw [hsplit]
    rw [integral_add hR1 hE, integral_const_mul,
      integral_exp_mul_complex_Ioi (a := -s) (by simpa using hs) 0, ← hRs]
    field_simp
    simp
    ring
  have hmainImpl : ∀ s : ℂ, 0 < s.re → s ≠ 1 → s ≠ 2 → s ≠ 3 →
      MatrixPosDefCondition s = ((1 - s) * (2 - s) * (3 - s) * (ℓ / s + R s) +
        (12 * MatrixPosDefCondition 1 * ((2 - s) * (3 - s)) - 24 * MatrixPosDefCondition 2 * ((1 - s) * (3 - s)) +
          12 * MatrixPosDefCondition 3 * ((1 - s) * (2 - s)))) / 24 := by
    intro s hs h1 h2 h3
    have hsr : ∀ k, s ≠ ((![1, 2, 3] : Fin 3 → ℝ) k : ℂ) := by
      intro k
      fin_cases k <;> simpa
    have hexpImpl := ioiIdentity_4 (a := ![12, -24, 12]) hByIdentity_553 hL hs hsr
    rw [← hSdef, hBallMembership s hs] at hexpImpl
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Complex.ofReal_one,
      Complex.ofReal_ofNat, Complex.ofReal_neg] at hexpImpl
    have e1 : (∫ t in Ioi (0 : ℝ), (D t : ℂ) * Complex.exp (-1 * t)) = MatrixPosDefCondition 1 := rfl
    have e2 : (∫ t in Ioi (0 : ℝ), (D t : ℂ) * Complex.exp (-2 * t)) = MatrixPosDefCondition 2 := rfl
    have e3Impl : (∫ t in Ioi (0 : ℝ), (D t : ℂ) * Complex.exp (-3 * t)) = MatrixPosDefCondition 3 := rfl
    have mvPolynomialSubring : (∫ t in Ioi (0 : ℝ), (D t : ℂ) * Complex.exp (-s * t)) = MatrixPosDefCondition s := rfl
    rw [e1, e2, e3Impl, mvPolynomialSubring] at hexpImpl
    have h1Impl : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
    have h2' : (2 : ℂ) - s ≠ 0 := sub_ne_zero.mpr (Ne.symm h2)
    have h3Impl : (3 : ℂ) - s ≠ 0 := sub_ne_zero.mpr (Ne.symm h3)
    rw [hexpImpl]
    field_simp
    ring
  set G : ℂ → ℂ := fun s => ((1 - s) * (2 - s) * (3 - s) * (ℓ / s + R s) +
    (12 * MatrixPosDefCondition 1 * ((2 - s) * (3 - s)) - 24 * MatrixPosDefCondition 2 * ((1 - s) * (3 - s)) +
      12 * MatrixPosDefCondition 3 * ((1 - s) * (2 - s)))) / 24 with hG
  have hallImpl : ∀ s : ℂ, 0 < s.re → MatrixPosDefCondition s = G s := by
    intro s₀ hs₀
    have hs0 : s₀ ≠ 0 := by
      rintro rfl
      simp at hs₀
    have toSInProof : DifferentiableAt ℂ R s₀ :=
      hInsertNotMem.differentiableAt ((BddMulAEStronglyMeasurableTheory.isOpenStrictBound (-δ)).mem_nhds (by simp only [mem_ofPred_eq]; linarith))
    have hDifferentiableAtIdentity_28 : DifferentiableAt ℂ MatrixPosDefCondition s₀ :=
      hDifferentiableOnIdentity_6.differentiableAt ((BddMulAEStronglyMeasurableTheory.isOpenStrictBound 0).mem_nhds hs₀)
    refine filterUpwardsSelfMemNhdsWithinEq (BddMulAEStronglyMeasurableTheory.isOpenStrictBound 0) hs₀ hDifferentiableAtIdentity_28.continuousAt
      ?_ (fun s hs h1 h2 h3 => hmainImpl s hs h1 h2 h3)
    have hc : ContinuousAt (fun s : ℂ => ℓ / s + R s) s₀ :=
      (continuousAt_const.div continuousAt_id hs0).add toSInProof.continuousAt
    simp only [hG]
    fun_prop
  set V : ℂ → ℂ := fun s => ((1 - s) * (2 - s) * (3 - s) * (ℓ + s * R s) +
    s * (12 * MatrixPosDefCondition 1 * ((2 - s) * (3 - s)) - 24 * MatrixPosDefCondition 2 * ((1 - s) * (3 - s)) +
      12 * MatrixPosDefCondition 3 * ((1 - s) * (2 - s)))) / 24 with hV
  have hDerivBound : DifferentiableOn ℂ V {s : ℂ | -δ < s.re} := by
    intro s hs
    have toSInProof : DifferentiableAt ℂ R s := hInsertNotMem.differentiableAt ((BddMulAEStronglyMeasurableTheory.isOpenStrictBound (-δ)).mem_nhds hs)
    simp only [hV]
    exact DifferentiableAt.differentiableWithinAt (by fun_prop)
  have hMulIdentity_522 : ∀ s : ℂ, 0 < s.re → s * MatrixPosDefCondition s = V s := by
    intro s hs
    have hs0 : s ≠ 0 := by
      rintro rfl
      simp at hs
    rw [hallImpl s hs]
    simp only [hG, hV]
    field_simp
  refine ⟨fun w => w ^ 2 * V (w - 1) + (w + 1) * α, ?_, ?_⟩
  · intro w hw
    have hw' : w - 1 ∈ {s : ℂ | -δ < s.re} := by
      simp only [mem_ofPred_eq, Complex.sub_re, Complex.one_re] at hw ⊢
      linarith
    have hDifferentiableAtIdentity_22 : DifferentiableAt ℂ V (w - 1) :=
      hDerivBound.differentiableAt ((BddMulAEStronglyMeasurableTheory.isOpenStrictBound (-δ)).mem_nhds hw')
    have hcomp : DifferentiableAt ℂ (fun w : ℂ => V (w - 1)) w :=
      hDifferentiableAtIdentity_22.comp w (differentiableAt_id.sub_const 1)
    exact DifferentiableAt.differentiableWithinAt (by fun_prop)
  · intro w hw
    have hs : 0 < (w - 1).re := by
      simp only [Complex.sub_re, Complex.one_re]
      linarith
    have hs0 : w - 1 ≠ 0 := by
      intro h0
      rw [h0] at hs
      simp at hs
    have hw0 : w ≠ 0 := by
      rintro rfl
      norm_num at hw
    have hE := ioiEqPrimes_2 ha ha' (α := α) hs
    rw [sub_add_cancel] at hE
    have hEImpl : MatrixPosDefCondition (w - 1) = 1 / (w - 1) * ((w ^ 2)⁻¹ *
        ∑' p : Nat.Primes, (a p * Real.log p : ℂ) * (p : ℂ) ^ (-w) - α / (w - 1)) := hE
    have h2 := hMulIdentity_522 (w - 1) hs
    rw [hEImpl] at h2
    simp only
    rw [← h2]
    field_simp
    ring

end ZeroFreeHalfPlane
