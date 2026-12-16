import Mathlib
import P.EllipticTranscendence.IsogenyEstimates.AffineHeight
import P.EllipticTranscendence.IsogenyEstimates.TaylorExpansion
import P.EllipticTranscendence.IsogenyEstimates.Subfield
import P.EllipticTranscendence.IsogenyEstimates.AbsNorm
import P.EllipticTranscendence.IsogenyEstimates.IdealBound

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.style.haveILetI false

namespace IsogenyEstimates.G.OverUnderComapNeBotOfIntegralMemTheory

open NumberField IsDedekindDomain WithZeroMulInt

noncomputable section

theorem toNNRealIdentity_33 {b b' : NNReal} (h : b = b') (hb : b ≠ 0) (hb' : b' ≠ 0)
    (m : WithZero (Multiplicative ℤ)) : toNNReal hb m = toNNReal hb' m := by
  subst h; rfl

theorem toNNRealIdentity_32 {b : NNReal} (hb : b ≠ 0) {f : ℕ} (hf : f ≠ 0) (hbf : b ^ f ≠ 0)
    (m : WithZero (Multiplicative ℤ)) : toNNReal hbf m = toNNReal hb m ^ f := by
  by_cases hm : m = 0
  · rw [toNNReal_pos_apply hbf hm, toNNReal_pos_apply hb hm, zero_pow hf]
  · rw [toNNReal_neg_apply hbf hm, toNNReal_neg_apply hb hm, ← zpow_natCast, ← zpow_natCast,
      ← zpow_mul, ← zpow_mul, mul_comm]

section inertiaDegInProof_2

variable {E F : Type} [Field E] [Field F] [NumberField E] [NumberField F] [Algebra E F]

theorem asIdealEqIdeal_5 (v : HeightOneSpectrum (𝓞 E)) (w : HeightOneSpectrum (𝓞 F))
    [w.asIdeal.LiesOver v.asIdeal] :
    0 < v.asIdeal.ramificationIdx' w.asIdeal * v.asIdeal.inertiaDeg' w.asIdeal ∧
    (Ideal.absNorm w.asIdeal : ℝ) = (Ideal.absNorm v.asIdeal : ℝ) ^ v.asIdeal.inertiaDeg' w.asIdeal ∧
    ∀ x : E, Core.numberFieldHeightOneSpectrum w (algebraMap E F x) =
      Core.numberFieldHeightOneSpectrum v x ^ (v.asIdeal.ramificationIdx' w.asIdeal * v.asIdeal.inertiaDeg' w.asIdeal) := by
  have he : v.asIdeal.ramificationIdx' w.asIdeal ≠ 0 :=
    Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver w.asIdeal v.ne_bot
  have hN : Ideal.absNorm w.asIdeal = Ideal.absNorm v.asIdeal ^ v.asIdeal.inertiaDeg' w.asIdeal :=
    Ideal.absNorm_eq_pow_inertiaDeg'_of_liesOver w.asIdeal v.asIdeal v.isPrime v.ne_bot
  have hf : v.asIdeal.inertiaDeg' w.asIdeal ≠ 0 := by
    intro h0
    have h1 := HeightOneSpectrum.one_lt_absNorm w
    rw [hN, h0, pow_zero] at h1
    exact lt_irrefl _ h1
  refine ⟨Nat.pos_of_ne_zero (mul_ne_zero he hf), by exact_mod_cast hN, fun x => ?_⟩
  have hNBound_4 : (Ideal.absNorm w.asIdeal : NNReal) =
      (Ideal.absNorm v.asIdeal : NNReal) ^ v.asIdeal.inertiaDeg' w.asIdeal := by
    exact_mod_cast hN
  show (NumberField.HeightOneSpectrum.adicAbv F w (algebraMap E F x)) =
    (NumberField.HeightOneSpectrum.adicAbv E v x) ^ _
  rw [NumberField.HeightOneSpectrum.adicAbv_def, NumberField.HeightOneSpectrum.adicAbv_def,
    ← HeightOneSpectrum.valuation_liesOver F v w x, map_pow]
  have key : ∀ m : WithZero (Multiplicative ℤ), toNNReal (NumberField.HeightOneSpectrum.absNorm_ne_zero w) m =
      toNNReal (NumberField.HeightOneSpectrum.absNorm_ne_zero v) m ^ v.asIdeal.inertiaDeg' w.asIdeal := by
    intro m
    have hbf : (Ideal.absNorm v.asIdeal : NNReal) ^ v.asIdeal.inertiaDeg' w.asIdeal ≠ 0 :=
      hNBound_4 ▸ NumberField.HeightOneSpectrum.absNorm_ne_zero w
    rw [toNNRealIdentity_33 hNBound_4 _ hbf]
    exact toNNRealIdentity_32 (NumberField.HeightOneSpectrum.absNorm_ne_zero v) hf hbf m
  rw [key]
  push_cast
  rw [← pow_mul, mul_comm]

end inertiaDegInProof_2


theorem toNNRealEqWithZero {b : NNReal} (hb : b ≠ 0) {x : WithZero (Multiplicative ℤ)}
    (hx : x ≠ 0) : toNNReal hb x = b ^ WithZero.log x := by
  rw [toNNReal_neg_apply hb hx]
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  rfl

open Classical in
def withTopInProof_3 {K : Type} [Field K] (v : Valuation K (WithZero (Multiplicative ℤ))) (x : K) :
    WithTop ℤ :=
  if x = 0 then ⊤ else ((-WithZero.log (v x) : ℤ) : WithTop ℤ)

theorem withTopEqWithZero {K : Type} [Field K] (v : Valuation K (WithZero (Multiplicative ℤ))) {x : K}
    (hx : x ≠ 0) : withTopInProof_3 v x = ((-WithZero.log (v x) : ℤ) : WithTop ℤ) := by
  simp [withTopInProof_3, hx]

theorem withTopEqTop {K : Type} [Field K] (v : Valuation K (WithZero (Multiplicative ℤ))) {x : K}
    (hx : x = 0) : withTopInProof_3 v x = ⊤ := by
  simp [withTopInProof_3, hx]

def addValuationWithTop {K : Type} [Field K] (v : Valuation K (WithZero (Multiplicative ℤ))) :
    AddValuation K (WithTop ℤ) :=
  AddValuation.of (withTopInProof_3 v) (withTopEqTop v rfl) (by simp [withTopInProof_3])
    (by
      intro x y
      by_cases hx : x = 0
      · subst hx; simp [withTopEqTop]
      by_cases hy : y = 0
      · subst hy; simp [withTopEqTop]
      by_cases hxy : x + y = 0
      · rw [withTopEqTop v hxy]; exact le_top
      have hvx : v x ≠ 0 := (Valuation.ne_zero_iff v).mpr hx
      have hvy : v y ≠ 0 := (Valuation.ne_zero_iff v).mpr hy
      have hValuationDistinct_27 : v (x + y) ≠ 0 := (Valuation.ne_zero_iff v).mpr hxy
      rw [withTopEqWithZero v hx, withTopEqWithZero v hy, withTopEqWithZero v hxy]
      have hm := v.map_add x y
      rcases le_total (v x) (v y) with h | h
      · rw [max_eq_right h] at hm
        have h1 : WithZero.log (v (x + y)) ≤ WithZero.log (v y) := (WithZero.log_le_log hValuationDistinct_27 hvy).mpr hm
        exact min_le_of_right_le (WithTop.coe_le_coe.mpr (neg_le_neg h1))
      · rw [max_eq_left h] at hm
        have h1 : WithZero.log (v (x + y)) ≤ WithZero.log (v x) := (WithZero.log_le_log hValuationDistinct_27 hvx).mpr hm
        exact min_le_of_left_le (WithTop.coe_le_coe.mpr (neg_le_neg h1)))
    (by
      intro x y
      by_cases hx : x = 0
      · subst hx; simp [withTopEqTop]
      by_cases hy : y = 0
      · subst hy; simp [withTopEqTop]
      have hxy : x * y ≠ 0 := mul_ne_zero hx hy
      rw [withTopEqWithZero v hx, withTopEqWithZero v hy, withTopEqWithZero v hxy, v.map_mul,
        WithZero.log_mul ((Valuation.ne_zero_iff v).mpr hx) ((Valuation.ne_zero_iff v).mpr hy),
        neg_add, WithTop.coe_add])

theorem withTopIdentity_2 {K : Type} [Field K] (v : Valuation K (WithZero (Multiplicative ℤ))) (x : K) :
    addValuationWithTop v x = withTopInProof_3 v x := rfl

section inertiaDegInProof

variable {E F : Type} [Field E] [Field F] [NumberField E] [NumberField F] [Algebra E F]

theorem coreIffAsIdeal_3 (v : HeightOneSpectrum (𝓞 E)) (r : 𝓞 E) :
    Core.numberFieldHeightOneSpectrum v (algebraMap (𝓞 E) E r) < 1 ↔ r ∈ v.asIdeal := by
  show (NumberField.HeightOneSpectrum.adicAbv E v) _ < 1 ↔ _
  unfold NumberField.HeightOneSpectrum.adicAbv
  exact HeightOneSpectrum.adicAbv_coe_lt_one_iff (K := E) v
    (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v) r

theorem asIdealLiesOver_5 (v : HeightOneSpectrum (𝓞 E)) (w : HeightOneSpectrum (𝓞 F)) (c : ℕ)
    (hc : 0 < c) (h : ∀ x : E, Core.numberFieldHeightOneSpectrum w (algebraMap E F x) = Core.numberFieldHeightOneSpectrum v x ^ c) :
    w.asIdeal.LiesOver v.asIdeal := by
  constructor
  ext r
  show r ∈ v.asIdeal ↔ algebraMap (𝓞 E) (𝓞 F) r ∈ w.asIdeal
  rw [← coreIffAsIdeal_3 v r, ← coreIffAsIdeal_3 w, ← IsScalarTower.algebraMap_apply,
    IsScalarTower.algebraMap_apply (𝓞 E) E F, h]
  exact (pow_lt_one_iff_of_nonneg (by positivity) hc.ne').symm

theorem coreEqIdeal (v : HeightOneSpectrum (𝓞 E)) (x : E) (k : ℤ)
    (hk : addValuationWithTop (v.valuation E) x = (k : WithTop ℤ)) :
    Core.numberFieldHeightOneSpectrum v x = (Ideal.absNorm v.asIdeal : ℝ) ^ (-k) := by
  by_cases hx : x = 0
  · rw [withTopIdentity_2, show withTopInProof_3 (v.valuation E) x = ⊤ from if_pos hx] at hk
    exact absurd hk.symm WithTop.coe_ne_top
  rw [withTopIdentity_2, withTopEqWithZero _ hx, WithTop.coe_inj] at hk
  have hvx : v.valuation E x ≠ 0 := (Valuation.ne_zero_iff _).mpr hx
  show (NumberField.HeightOneSpectrum.adicAbv E v x) = _
  rw [NumberField.HeightOneSpectrum.adicAbv_def, toNNRealEqWithZero _ hvx, ← hk, neg_neg,
    NNReal.coe_zpow]
  rfl

end inertiaDegInProof

end

end IsogenyEstimates.G.OverUnderComapNeBotOfIntegralMemTheory

namespace IsogenyEstimates.G

open NumberField IsDedekindDomain

theorem letIToAlgebra_6 : ValuationNumberFieldCondition := by
  intro E F _ _ _ _ φ w
  letI : Algebra E F := φ.toAlgebra
  haveI := w.isPrime
  obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot w.ne_bot
  let finsuppStrictBound : HeightOneSpectrum (𝓞 E) :=
    { asIdeal := w.asIdeal.under (𝓞 E)
      isPrime := Ideal.comap_isPrime _ _
      ne_bot := Ideal.comap_ne_bot_of_integral_mem hy0 hy (Algebra.IsIntegral.isIntegral y) }
  haveI : w.asIdeal.LiesOver finsuppStrictBound.asIdeal := Ideal.over_under w.asIdeal
  obtain ⟨hc, -, hx⟩ := OverUnderComapNeBotOfIntegralMemTheory.asIdealEqIdeal_5 finsuppStrictBound w
  exact ⟨finsuppStrictBound, _, hc, hx⟩

theorem letIToAlgebra_12 : SubalgebraValuationCondition_2 := by
  intro E F _ _ _ _ φ v
  letI : Algebra E F := φ.toAlgebra
  haveI := v.isMaximal
  obtain ⟨Q, hQ, hIsLocalRingEqBy⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 F) v.asIdeal
  let w : HeightOneSpectrum (𝓞 F) := ⟨Q, hQ.isPrime, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q⟩
  haveI : w.asIdeal.LiesOver v.asIdeal := hIsLocalRingEqBy
  obtain ⟨hc, -, hx⟩ := OverUnderComapNeBotOfIntegralMemTheory.asIdealEqIdeal_5 v w
  exact ⟨w, _, hc, hx⟩

theorem letIToAlgebra_13 : NumberFieldHeightOneSpectrum_97 := by
  intro E F _ _ _ _ φ v w c hc h
  letI : Algebra E F := φ.toAlgebra
  haveI : w.asIdeal.LiesOver v.asIdeal := OverUnderComapNeBotOfIntegralMemTheory.asIdealLiesOver_5 v w c hc h
  have he : v.asIdeal.ramificationIdx' w.asIdeal ≠ 0 :=
    Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver w.asIdeal v.ne_bot
  refine ⟨OverUnderComapNeBotOfIntegralMemTheory.addValuationWithTop (v.valuation E), OverUnderComapNeBotOfIntegralMemTheory.addValuationWithTop (w.valuation F),
    v.asIdeal.ramificationIdx' w.asIdeal, Nat.pos_of_ne_zero he, fun x => ?_,
    OverUnderComapNeBotOfIntegralMemTheory.coreEqIdeal v, OverUnderComapNeBotOfIntegralMemTheory.coreEqIdeal w⟩
  rw [OverUnderComapNeBotOfIntegralMemTheory.withTopIdentity_2, OverUnderComapNeBotOfIntegralMemTheory.withTopIdentity_2]
  by_cases hx : x = 0
  · subst hx
    rw [map_zero, OverUnderComapNeBotOfIntegralMemTheory.withTopEqTop _ rfl, OverUnderComapNeBotOfIntegralMemTheory.withTopEqTop _ rfl]
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero he
    rw [hn, succ_nsmul, WithTop.add_top]
  have sumSubtypeAddSumSubtype_2 : φ x ≠ 0 := (map_ne_zero φ).mpr hx
  rw [OverUnderComapNeBotOfIntegralMemTheory.withTopEqWithZero _ hx, OverUnderComapNeBotOfIntegralMemTheory.withTopEqWithZero _ sumSubtypeAddSumSubtype_2]
  change _ = _ • (((-WithZero.log (v.valuation E x) : ℤ)) : WithTop ℤ)
  rw [show φ x = algebraMap E F x from rfl, ← HeightOneSpectrum.valuation_liesOver F v w x,
    WithZero.log_pow, ← WithTop.coe_nsmul, smul_neg]

end IsogenyEstimates.G

namespace IsogenyEstimates.G

open NumberField IsDedekindDomain

theorem mapNeZeroInjective : NumberFieldFinrankCondition_97 := by
  classical
  intro E F _ _ _ _ φ t ht0Impl ht1Impl
  have hMapNeZeroDistinct_9 : φ t ≠ 0 := (map_ne_zero φ).mpr ht0Impl
  have hInjectiveDistinct_3 : φ t ≠ 1 := fun h => ht1Impl (φ.injective (h.trans (map_one φ).symm))
  obtain ⟨-, MatrixCondition_25, hSE, hE⟩ := absNormInProof E t ht0Impl ht1Impl
  obtain ⟨-, SmoothHypersurfacesImpl, modMonomialInProof, hF⟩ := absNormInProof F (φ t) hMapNeZeroDistinct_9 hInjectiveDistinct_3
  have hSubmoduleIdentity_3 : (Module.finrank ℚ E : ℝ) ≠ 0 := by
    have := (Module.finrank_pos : 0 < Module.finrank ℚ E); positivity
  have hHcoordEachIdentity : (Module.finrank ℚ F : ℝ) ≠ 0 := by
    have := (Module.finrank_pos : 0 < Module.finrank ℚ F); positivity
  rw [hE, hF, mul_div_cancel₀ _ hSubmoduleIdentity_3, mul_div_cancel₀ _ hHcoordEachIdentity]
  letI : Algebra E F := φ.toAlgebra
  have hupImpl : ∀ v : HeightOneSpectrum (𝓞 E), ∃ w : HeightOneSpectrum (𝓞 F),
      w.asIdeal.LiesOver v.asIdeal := by
    intro v
    haveI := v.isMaximal
    obtain ⟨Q, hQ, hIsLocalRingEqBy⟩ :=
      Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 F) v.asIdeal
    exact ⟨⟨Q, hQ.isPrime, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q⟩, hIsLocalRingEqBy⟩
  choose up hupImpl using hupImpl
  have inj : Function.Injective up := by
    intro v v' hvv
    have h1 := (hupImpl v).over
    have h2 := (hupImpl v').over
    rw [hvv] at h1
    exact HeightOneSpectrum.ext (h1.trans h2.symm)
  have hN1 : ∀ {K : Type} [Field K] [NumberField K] (u : HeightOneSpectrum (𝓞 K)),
      (1 : ℝ) ≤ (Ideal.absNorm u.asIdeal : ℝ) := fun u => by
    exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm u).le
  have naturalInProof_70 : ∀ {K : Type} [Field K] [NumberField K] (u : HeightOneSpectrum (𝓞 K)) (x : K),
      u.valuation K x = 1 ↔ Core.numberFieldHeightOneSpectrum u x = 1 := fun u x => ((idealBound_9 _ u).1 x).symm
  calc ∑ v ∈ MatrixCondition_25, Real.log (Ideal.absNorm v.asIdeal : ℝ)
      ≤ ∑ v ∈ MatrixCondition_25, Real.log (Ideal.absNorm (up v).asIdeal : ℝ) := by
        apply Finset.sum_le_sum
        intro v _
        haveI := hupImpl v
        obtain ⟨hc, hNN, -⟩ := OverUnderComapNeBotOfIntegralMemTheory.asIdealEqIdeal_5 v (up v)
        have hf : v.asIdeal.inertiaDeg' (up v).asIdeal ≠ 0 := by
          intro h0; rw [h0, mul_zero] at hc; exact lt_irrefl _ hc
        rw [hNN]
        exact Real.log_le_log (by linarith [hN1 v]) (le_self_pow₀ (hN1 v) hf)
    _ = ∑ w ∈ MatrixCondition_25.image up, Real.log (Ideal.absNorm w.asIdeal : ℝ) := by
        rw [Finset.sum_image (fun a _ b _ h => inj h)]
    _ ≤ ∑ w ∈ SmoothHypersurfacesImpl, Real.log (Ideal.absNorm w.asIdeal : ℝ) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro w hw
          obtain ⟨v, hvImpl, rfl⟩ := Finset.mem_image.mp hw
          haveI := hupImpl v
          obtain ⟨hc, -, hx⟩ := OverUnderComapNeBotOfIntegralMemTheory.asIdealEqIdeal_5 v (up v)
          have hUnivGtGood := (hSE v).mp hvImpl
          refine (modMonomialInProof (up v)).mpr ?_
          have key : ∀ x : E, (up v).valuation F (φ x) ≠ 1 ↔ v.valuation E x ≠ 1 := by
            intro x
            rw [Ne, Ne, naturalInProof_70, naturalInProof_70, show φ x = algebraMap E F x from rfl, hx,
              pow_eq_one_iff_of_nonneg (by positivity) hc.ne']
          rw [show (1 : F) - φ t = φ (1 - t) by rw [map_sub, map_one], key, key]
          exact hUnivGtGood
        · intro w _ _
          exact Real.log_nonneg (hN1 w)

end IsogenyEstimates.G
