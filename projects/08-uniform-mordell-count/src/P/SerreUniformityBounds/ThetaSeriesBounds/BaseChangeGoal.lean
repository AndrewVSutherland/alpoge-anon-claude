module
public import P.SerreUniformityBounds.ThetaSeriesBounds.CorollariesCondition2
public import Mathlib.NumberTheory.RamificationInertia.Valuation
public import Mathlib.NumberTheory.Height.NumberField

@[expose] public section

namespace Corollaries.GoalMapBaseChangeTheory

open Corollaries AbcStatement IsDedekindDomain NumberField Real Module
open scoped Classical


section primeAlgebraicNumbers

variable {F : Type} [Field F] [NumberField F]

theorem valuationNeZero_4 (w : HeightOneSpectrum (𝓞 F)) {z : F} (hz : z ≠ 0) :
    w.valuation F z ≠ 0 :=
  (Valuation.ne_zero_iff _).mpr hz

theorem vAddIffValuation_4 (w : HeightOneSpectrum (𝓞 F)) (z : F) :
    vAdd w z < 0 ↔ 1 < w.valuation F z := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [vAdd]
  · have h0 := valuationNeZero_4 w hz
    rw [vAdd, neg_lt_zero, WithZero.lt_log_iff_exp_lt h0, WithZero.exp_zero]

theorem vAddIffValuation_5 (w : HeightOneSpectrum (𝓞 F)) {z : F} (hz : z ≠ 0) :
    0 < vAdd w z ↔ w.valuation F z < 1 := by
  have h0 := valuationNeZero_4 w hz
  rw [vAdd, neg_pos, WithZero.log_lt_iff_lt_exp h0, WithZero.exp_zero]

theorem vAddIdentity_2 (w : HeightOneSpectrum (𝓞 F)) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    vAdd w (a * b) = vAdd w a + vAdd w b := by
  simp only [vAdd, map_mul]
  rw [WithZero.log_mul (valuationNeZero_4 w ha) (valuationNeZero_4 w hb)]
  ring

theorem valuationLeOne_3 (w : HeightOneSpectrum (𝓞 F)) (n : ℕ) :
    w.valuation F (n : F) ≤ 1 := by
  have : (n : F) = algebraMap (𝓞 F) F (n : 𝓞 F) := (map_natCast _ n).symm
  rw [this, HeightOneSpectrum.valuation_of_algebraMap]
  exact w.intValuation_le_one _

theorem vAddNonneg (w : HeightOneSpectrum (𝓞 F)) (n : ℕ) :
    0 ≤ vAdd w (n : F) := by
  rcases eq_or_ne (w.valuation F (n : F)) 0 with h | h
  · simp [vAdd, h]
  · rw [vAdd, neg_nonneg, WithZero.log_le_iff_le_exp h, WithZero.exp_zero]
    exact valuationLeOne_3 w n

theorem valuationIdentity_36 {L : Type} [Field L] [NumberField L] [Algebra F L]
    (w : HeightOneSpectrum (𝓞 F)) : ∃ (P : HeightOneSpectrum (𝓞 L)) (e : ℕ), 0 < e ∧
      ∀ z : F, P.valuation L (algebraMap F L z) = w.valuation F z ^ e ∧
        vAdd P (algebraMap F L z) = e * vAdd w z := by
  have hmax : w.asIdeal.IsMaximal := w.isMaximal
  obtain ⟨Q, isMaximalInProof_12, hQ⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) w.asIdeal
  have hQb : Q ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot w.ne_bot Q
  let P : HeightOneSpectrum (𝓞 L) := ⟨Q, isMaximalInProof_12.isPrime, hQb⟩
  have : P.asIdeal.LiesOver w.asIdeal := hQ
  refine ⟨P, w.asIdeal.ramificationIdx' P.asIdeal,
    Nat.pos_of_ne_zero (Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver P.asIdeal
      w.ne_bot), fun z => ?_⟩
  have hvImpl := HeightOneSpectrum.valuation_liesOver L w P z
  refine ⟨hvImpl.symm, ?_⟩
  rw [vAdd, ← hvImpl, WithZero.log_pow, nsmul_eq_mul, vAdd]
  ring

end primeAlgebraicNumbers


theorem finitePlaceEqIdeal_2 {F : Type} [Field F] [NumberField F]
    (w : HeightOneSpectrum (𝓞 F)) {z : F} (hz : z ≠ 0) :
    ‖FinitePlace.embedding w z‖ = (Ideal.absNorm w.asIdeal : ℝ) ^ (-vAdd w z) := by
  have hvImpl : w.valuation F z ≠ 0 := by simpa using hz
  rw [FinitePlace.norm_embedding', WithZeroMulInt.toNNReal_neg_apply _ hvImpl,
    WithZero.toAdd_unzero_eq_log hvImpl]
  simp [vAdd]

theorem logEqPlaceOrder {F : Type} [Field F] [NumberField F]
    (w : HeightOneSpectrum (𝓞 F)) {z : F} (hz : z ≠ 0) :
    log (FinitePlace.mk w z) = -(vAdd w z : ℝ) * log (Ideal.absNorm w.asIdeal) := by
  rw [FinitePlace.mk_apply, finitePlaceEqIdeal_2 w hz, Real.log_zpow]
  push_cast
  ring

theorem idealStrictBound_3 {F : Type} [Field F] [NumberField F]
    (w : HeightOneSpectrum (𝓞 F)) :
    (1 : ℝ) < Ideal.absNorm w.asIdeal := by
  exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm w

theorem vAddEqZero_2 {F : Type} [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)) :
    vAdd w (0 : F) = 0 := by
  simp [vAdd]

theorem supportGtVAdd {F : Type} [Field F] [NumberField F] (z : F) :
    (Function.support fun w : HeightOneSpectrum (𝓞 F) => vAdd w z).Finite := by
  by_cases hz : z = 0
  · subst hz
    simp [vAddEqZero_2]
  · have h : (Function.mulSupport fun v : FinitePlace F => v z).Finite :=
      FinitePlace.hasFiniteMulSupport hz
    refine (h.preimage
      (FinitePlace.equivHeightOneSpectrum (K := F)).symm.injective.injOn).subset ?_
    intro w hw
    simp only [Function.mem_support, ne_eq] at hw
    simp only [Set.mem_preimage, Function.mem_mulSupport, ne_eq]
    change ¬ FinitePlace.mk w z = 1
    rw [FinitePlace.mk_apply, finitePlaceEqIdeal_2 w hz]
    have h1 := idealStrictBound_3 w
    rw [zpow_eq_one_iff_right₀ (by positivity) h1.ne']
    simpa using hw

theorem infinitePlaceEqHeightOneSpectrum {F : Type} [Field F] [NumberField F] {z : F} (hz : z ≠ 0) :
    ∑ v : InfinitePlace F, (v.mult : ℝ) * log (v z) =
      ∑ᶠ w : HeightOneSpectrum (𝓞 F), (vAdd w z : ℝ) * log (Ideal.absNorm w.asIdeal) := by
  have hinf : ∑ v : InfinitePlace F, (v.mult : ℝ) * log (v z) =
      log (∏ v : InfinitePlace F, v z ^ v.mult) := by
    rw [Real.log_prod]
    · simp [Real.log_pow]
    · intro v _
      exact pow_ne_zero _ (ne_of_gt (InfinitePlace.pos_iff.mpr hz))
  have hfin : ∑ᶠ w : FinitePlace F, log (w z) = log (∏ᶠ w : FinitePlace F, w z) :=
    (Real.log_finprod (fun w => FinitePlace.pos_iff.mpr hz)).symm
  have hcomp : ∑ᶠ w : HeightOneSpectrum (𝓞 F), (vAdd w z : ℝ) * log (Ideal.absNorm w.asIdeal) =
      -∑ᶠ w : HeightOneSpectrum (𝓞 F), log (FinitePlace.mk w z) := by
    rw [← finsum_neg_distrib]
    refine finsum_congr fun w => ?_
    rw [logEqPlaceOrder w hz]
    ring
  have heq : ∑ᶠ w : HeightOneSpectrum (𝓞 F), log (FinitePlace.mk w z) =
      ∑ᶠ w : FinitePlace F, log (w z) :=
    finsum_comp_equiv (FinitePlace.equivHeightOneSpectrum (K := F)).symm
      (f := fun v : FinitePlace F => log (v z))
  rw [hcomp, heq, hfin, hinf]
  have hpf := prod_abs_eq_one hz
  have hA : 0 < ∏ v : InfinitePlace F, v z ^ v.mult :=
    Finset.prod_pos fun v _ => pow_pos (InfinitePlace.pos_iff.mpr hz) _
  have hB : ∏ᶠ w : FinitePlace F, w z = (∏ v : InfinitePlace F, v z ^ v.mult)⁻¹ :=
    eq_inv_of_mul_eq_one_right hpf
  rw [hB, Real.log_inv, neg_neg]

open Height in
theorem logHeightEqInfinitePlace {F : Type} [Field F] [NumberField F] (z : F) :
    logHeight₁ z = ∑ v : InfinitePlace F, (v.mult : ℝ) * log⁺ (v z) +
      ∑ᶠ w : HeightOneSpectrum (𝓞 F), ((max 0 (-vAdd w z) : ℤ) : ℝ) *
        log (Ideal.absNorm w.asIdeal) := by
  rw [NumberField.logHeight₁_eq]
  congr 1
  rw [← finsum_comp_equiv (FinitePlace.equivHeightOneSpectrum (K := F)).symm]
  refine finsum_congr fun w => ?_
  change log⁺ (FinitePlace.mk w z) = _
  by_cases hz : z = 0
  · subst hz
    simp [vAddEqZero_2]
  · rw [FinitePlace.mk_apply, finitePlaceEqIdeal_2 w hz]
    simp only [Real.posLog_def, Pi.sup_apply, Pi.zero_apply]
    rw [Real.log_zpow]
    have h1 := idealStrictBound_3 w
    push_cast
    rw [max_mul_of_nonneg _ _ (Real.log_nonneg h1.le), zero_mul]

theorem infinitePlaceEqFinrank_5 {F : Type} [Field F] [NumberField F] :
    ∑ v : InfinitePlace F, (v.mult : ℝ) = finrank ℚ F := by
  exact_mod_cast InfinitePlace.sum_mult_eq


section Lift

variable {F : Type} [Field F] (W : WeierstrassCurve F)

theorem baseChangeIdentity_5 {K K' : Type} [Field K] [Algebra F K] [Field K']
    [Algebra F K']
    (f : K →ₐ[F] K') (p : ℕ) (P : (W.baseChange K).toAffine.Point) :
    f (icoTwoCubic (W.baseChange K) p P) =
      icoTwoCubic (W.baseChange K') p (WeierstrassCurve.Affine.Point.map (W' := W) f P) := by
  have hW : (W.baseChange K).map (f : K →+* K') = W.baseChange K' :=
    WeierstrassCurve.map_baseChange W f
  have hb₂ : (W.baseChange K').b₂ = f (W.baseChange K).b₂ := by
    rw [← hW, WeierstrassCurve.map_b₂]; rfl
  have hNormLtOne : (W.baseChange K').b₄ = f (W.baseChange K).b₄ := by
    rw [← hW, WeierstrassCurve.map_b₄]; rfl
  have hNormLtOne_2 : (W.baseChange K').b₆ = f (W.baseChange K).b₆ := by
    rw [← hW, WeierstrassCurve.map_b₆]; rfl
  have hΔ : (W.baseChange K').Δ = f (W.baseChange K).Δ := by
    rw [← hW, WeierstrassCurve.map_Δ]; rfl
  have hx : ∀ k : ℕ, ((k • WeierstrassCurve.Affine.Point.map (W' := W) f P).xRep 0) =
      f ((k • P).xRep 0) := by
    intro k
    rw [← map_nsmul]
    generalize k • P = Q
    cases Q with
    | zero => exact (map_one f).symm
    | some x y h => rfl
  unfold icoTwoCubic
  rw [map_div₀, map_pow, map_pow, map_prod, hΔ]
  congr 2
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [hx k]
  simp only [twoCubic, hb₂, hNormLtOne, hNormLtOne_2, map_add, map_mul, map_pow, map_ofNat]

theorem jInvEqAlgebraMap {K : Type} [Field K] [Algebra F K] :
    jInv (W.baseChange K) = algebraMap F K (jInv W) := by
  simp [jInv, WeierstrassCurve.baseChange, WeierstrassCurve.map_c₄, WeierstrassCurve.map_Δ]

theorem baseChangeEqAlgebraMap_6 {K : Type} [Field K] [Algebra F K] :
    (W.baseChange K).Δ = algebraMap F K W.Δ := by
  simp [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]

end Lift

theorem goalInProof {F : Type} [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ)
    (T : Fin 2 → AlgebraMapCarrier W) (x y : F) (hΔ : W.Δ ≠ 0) (hp : p.Prime) (h3 : 3 ≤ p)
    (hT : ∀ i, addOrderOf (T i) = p) (hxy : AlgebraMapAlgebraicClosureCondition_2 W p T x y) (hloc : NumberFieldWeierstrassCurveCondition_6)
    (goal : Prop)
    (k : ∀ (L : Type) [Field L] [NumberField L] [Algebra F L] (r : Fin 2 → L), (∀ i, r i ≠ 0) →
      algebraMap F L x = r 0 + r 1 → algebraMap F L y = r 0 * r 1 →
      (∀ (P : HeightOneSpectrum (𝓞 L)) (i : Fin 2),
        (0 ≤ vAdd P (algebraMap F L (jInv W)) → vAdd P (r i) ≤ 12 * (p - 1) * vAdd P (6 : L)) ∧
        (vAdd P (algebraMap F L (jInv W)) < 0 →
          vAdd P (r i) ≤ (p - 1) * vAdd P (algebraMap F L (jInv W)) ∨
          p * vAdd P (r i) = -(p - 1) * vAdd P (algebraMap F L (jInv W)))) → goal) : goal := by
  have hNeInProof : ∀ i, T i ≠ 0 := fun i h => by
    have h1 := hT i
    rw [h, addOrderOf_zero] at h1
    exact hp.one_lt.ne h1
  have hc : ∀ i, ∃ (a b : AlgebraicClosure F)
      (h : (W.baseChange (AlgebraicClosure F)).toAffine.Nonsingular a b),
      T i = WeierstrassCurve.Affine.Point.some a b h := by
    intro i
    cases hTi : T i with
    | zero => exact absurd hTi (hNeInProof i)
    | some a b h => exact ⟨a, b, h, rfl⟩
  choose a b hns hTi using hc
  let S : Set (AlgebraicClosure F) := Set.range a ∪ Set.range b
  let E := IntermediateField.adjoin F S
  have : FiniteDimensional F E :=
    IntermediateField.finiteDimensional_adjoin fun z _ => Algebra.IsIntegral.isIntegral z
  have : NumberField E := NumberField.of_module_finite F E
  let f : E →ₐ[F] AlgebraicClosure F := E.val
  have ha : ∀ i, a i ∈ E := fun i => IntermediateField.subset_adjoin F S (Or.inl ⟨i, rfl⟩)
  have hb : ∀ i, b i ∈ E := fun i => IntermediateField.subset_adjoin F S (Or.inr ⟨i, rfl⟩)
  have hns' : ∀ i, (W.baseChange E).toAffine.Nonsingular ⟨a i, ha i⟩ ⟨b i, hb i⟩ := fun i =>
    (WeierstrassCurve.Affine.baseChange_nonsingular (W := W) (f := f) f.injective
      ⟨a i, ha i⟩ ⟨b i, hb i⟩).mp (hns i)
  let T' : Fin 2 → (W.baseChange E).toAffine.Point := fun i =>
    WeierstrassCurve.Affine.Point.some _ _ (hns' i)
  have hmapImpl : ∀ i, WeierstrassCurve.Affine.Point.map (W' := W) f (T' i) = T i := by
    intro i
    rw [hTi i]
    rfl
  have hordImpl : ∀ i, addOrderOf (T' i) = p := by
    intro i
    rw [← hT i, ← hmapImpl i, addOrderOf_injective _ (WeierstrassCurve.Affine.Point.map_injective f)]
  have hTotalDegreeLeE : (W.baseChange E).Δ ≠ 0 := by
    rw [baseChangeEqAlgebraMap_6]
    exact (map_ne_zero _).mpr hΔ
  let r : Fin 2 → E := fun i => icoTwoCubic (W.baseChange E) p (T' i)
  have hr : ∀ i, f (r i) = icoTwoCubic _ p (T i) := by
    intro i
    rw [← hmapImpl i]
    exact baseChangeIdentity_5 W f p (T' i)
  have hLogGt := fun i => hloc E (W.baseChange E) p (T' i) hTotalDegreeLeE hp h3 (by convert hordImpl i)
  refine k E r (fun i => (hLogGt i).1) ?_ ?_ ?_
  · apply f.injective
    change f _ = f _
    rw [f.commutes, hxy.1, map_add, hr, hr]
  · apply f.injective
    change f _ = f _
    rw [f.commutes, hxy.2, map_mul, hr, hr]
  · intro P i
    have h := (hLogGt i).2 P
    rw [jInvEqAlgebraMap] at h
    exact h


end Corollaries.GoalMapBaseChangeTheory
