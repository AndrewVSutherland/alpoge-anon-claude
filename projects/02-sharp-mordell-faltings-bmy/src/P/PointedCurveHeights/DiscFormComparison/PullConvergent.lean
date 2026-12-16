import P.PointedCurveHeights.DiscFormComparison.AvoidsCenters2

noncomputable section

open NumberField MeasureTheory Metric
open scoped LaurentSeries

namespace Arithmetic.MilnorWood.MarkedCurves.ValuationSubringSubfieldDerivation
open GenusImpl (CoeffCondition_2 LowStepFtopData)
open DiscFormComparison (OrderEncardCondition ExpAlgebraMapCondition SubalgebraAbsoluteValueCondition SubalgebraIsIntegralCondition CoeffConditionBallCondition ArithmeticLocCondition)

variable {E : Type} [Field E]

private def mvPolynomialInProof_91 (σ : E →+* ℂ) : E⸨X⸩ →+* ℂ⸨X⸩ where
  toFun f := f.map σ
  map_one' := by
    ext n
    simp only [HahnSeries.map_coeff, HahnSeries.coeff_one]
    split_ifs <;> simp
  map_mul' f f' := by
    ext n
    exact congrArg (fun x : ℂ⸨X⸩ => x.coeff n) (HahnSeries.map_mul (x := f) (y := f') σ.toNonUnitalRingHom)
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

private lemma mvPolynomialEqCoeff_4 (σ : E →+* ℂ) (f : E⸨X⸩) (n : ℤ) : (mvPolynomialInProof_91 σ f).coeff n = σ (f.coeff n) := rfl

private lemma injectiveMvPolynomial_3 (σ : E →+* ℂ) : Function.Injective (mvPolynomialInProof_91 σ) := by
  intro f f' h
  ext n
  exact σ.injective (by simpa [mvPolynomialEqCoeff_4] using congrArg (fun x : ℂ⸨X⸩ => x.coeff n) h)

private lemma mvPolynomialEqAlgebraMap_12 (σ : E →+* ℂ) (e : E) :
    mvPolynomialInProof_91 σ (algebraMap E E⸨X⸩ e) = algebraMap ℂ ℂ⸨X⸩ (σ e) := by
  rw [LaurentSeries.algebraMap_apply, LaurentSeries.algebraMap_apply]
  ext n
  by_cases h : n = 0 <;> simp [h, HahnSeries.C_apply, mvPolynomialEqCoeff_4]

private lemma algebraMapEqPowerSeries {F : Type} [Field F] [Algebra F E] (c : F) :
    algebraMap F E⸨X⸩ c = algebraMap E E⸨X⸩ (algebraMap F E c) := by
  rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C,
    LaurentSeries.algebraMap_apply]

private lemma laurentSeriesEqMvPolynomial (σ : E →+* ℂ) (f : E⸨X⸩) :
    LaurentSeries.derivative ℂ (mvPolynomialInProof_91 σ f) = mvPolynomialInProof_91 σ (LaurentSeries.derivative E f) := by
  ext n
  simp [LaurentSeries.derivative_apply, mvPolynomialEqCoeff_4]

private lemma coeffConditionMvPolynomial (σ : E →+* ℂ) {k : ℕ} {y : E⸨X⸩} (hy : CoeffCondition_2 k y) : CoeffCondition_2 k (mvPolynomialInProof_91 σ y) :=
  ⟨by simp [mvPolynomialEqCoeff_4, hy.1], fun n hn => by simp [mvPolynomialEqCoeff_4, hy.2 n hn]⟩

private lemma mvPolynomialMemB_3 (σ : E →+* ℂ) (B : Subalgebra ℂ ℂ⸨X⸩) {S : Set E⸨X⸩}
    (hS : ∀ x ∈ S, mvPolynomialInProof_91 σ x ∈ B) {f : E⸨X⸩} (hf : f ∈ Algebra.adjoin E S) : mvPolynomialInProof_91 σ f ∈ B := by
  induction hf using Algebra.adjoin_induction with
  | mem x hx => exact hS x hx
  | algebraMap e => rw [mvPolynomialEqAlgebraMap_12]; exact B.algebraMap_mem _
  | add x x' _ _ hx hx' => rw [map_add]; exact B.add_mem hx hx'
  | mul x x' _ _ hx hx' => rw [map_mul]; exact B.mul_mem hx hx'

private lemma mvPolynomialMemB_2 (σ : E →+* ℂ) (B : Subalgebra ℂ ℂ⸨X⸩)
    (hNormLeOne : ∀ f, LowStepFtopData {a | ‖a‖ ≤ 1} f → f ∈ B)
    (hMulDistinct_3 : ∀ f, IsIntegral B f → (∃ c ∈ B, c ≠ 0 ∧ c * f ∈ B) → f ∈ B)
    {R : Subalgebra E E⸨X⸩} {k : ℕ} {y z : E⸨X⸩} (hp : ExpAlgebraMapCondition R {a | ‖σ a‖ ≤ 1} k y z) {f : E⸨X⸩}
    (hf : f ∈ R) : mvPolynomialInProof_91 σ f ∈ B := by
  obtain ⟨-, -, -, -, hyWImpl, hzWImpl, hint⟩ := hp
  have hy : mvPolynomialInProof_91 σ y ∈ B := hNormLeOne _ fun n => hyWImpl n
  have hz : mvPolynomialInProof_91 σ z ∈ B := hNormLeOne _ fun n => hzWImpl n
  have hyBImpl : ∀ x ∈ Algebra.adjoin E {y}, mvPolynomialInProof_91 σ x ∈ B := fun x hx =>
    mvPolynomialMemB_3 σ B (fun x' hx' => by rw [Set.mem_singleton_iff.mp hx']; exact hy) hx
  have hMvPolynomialIdentity_51 : ∀ x ∈ Algebra.adjoin E {y, z}, mvPolynomialInProof_91 σ x ∈ B := fun x hx =>
    mvPolynomialMemB_3 σ B (by rintro _ (rfl | rfl); exacts [hy, hz]) hx
  obtain ⟨hfi, c, hc, hc0, hcf⟩ := hint f hf
  refine hMulDistinct_3 _ ?_ ⟨mvPolynomialInProof_91 σ c, hyBImpl c hc,
    fun h0 => hc0 (injectiveMvPolynomial_3 σ (h0.trans (map_zero _).symm)), by rw [← map_mul]; exact hMvPolynomialIdentity_51 _ hcf⟩
  exact IsIntegral.map_of_comp_eq
    (RingHom.codRestrict ((mvPolynomialInProof_91 σ).comp (Algebra.adjoin E {y}).val.toRingHom) B (fun x => hyBImpl x.1 x.2))
    (mvPolynomialInProof_91 σ) (by ext x; rfl) hfi

private lemma mvPolynomialIdentity_240 (σ : E →+* ℂ) (B : Subalgebra ℂ ℂ⸨X⸩) (e e' : B →ₐ[ℂ] ℂ) {S : Set E⸨X⸩}
    (hmem : ∀ f ∈ Algebra.adjoin E S, mvPolynomialInProof_91 σ f ∈ B)
    (hS : ∀ (x : E⸨X⸩) (hx : x ∈ S), e ⟨mvPolynomialInProof_91 σ x, hmem x (Algebra.subset_adjoin hx)⟩ =
      e' ⟨mvPolynomialInProof_91 σ x, hmem x (Algebra.subset_adjoin hx)⟩)
    {f : E⸨X⸩} (hf : f ∈ Algebra.adjoin E S) : e ⟨mvPolynomialInProof_91 σ f, hmem f hf⟩ = e' ⟨mvPolynomialInProof_91 σ f, hmem f hf⟩ := by
  induction hf using Algebra.adjoin_induction with
  | mem x hx => exact hS x hx
  | algebraMap r =>
    have hr : (⟨mvPolynomialInProof_91 σ (algebraMap E E⸨X⸩ r), hmem _ (Subalgebra.algebraMap_mem _ r)⟩ : B) =
        algebraMap ℂ B (σ r) := Subtype.ext (mvPolynomialEqAlgebraMap_12 σ r)
    rw [hr, AlgHom.commutes, AlgHom.commutes]
  | add x x' hx hx' ihx hxIhx =>
    have hsum : (⟨mvPolynomialInProof_91 σ (x + x'), hmem _ (add_mem hx hx')⟩ : B) =
        ⟨mvPolynomialInProof_91 σ x, hmem x hx⟩ + ⟨mvPolynomialInProof_91 σ x', hmem x' hx'⟩ := Subtype.ext (map_add _ _ _)
    rw [hsum, map_add, map_add, ihx, hxIhx]
  | mul x x' hx hx' ihx hxIhx =>
    have hprodImpl : (⟨mvPolynomialInProof_91 σ (x * x'), hmem _ (mul_mem hx hx')⟩ : B) =
        ⟨mvPolynomialInProof_91 σ x, hmem x hx⟩ * ⟨mvPolynomialInProof_91 σ x', hmem x' hx'⟩ := Subtype.ext (map_mul _ _ _)
    rw [hprodImpl, map_mul, map_mul, ihx, hxIhx]

private lemma mvPolynomialMemB {F : Type} [Field F] [Algebra F E] {A : Subalgebra F F⸨X⸩} (σ : E →+* ℂ)
    (B : Subalgebra ℂ ℂ⸨X⸩) (hderiv : ∀ f ∈ B, LaurentSeries.derivative ℂ f ∈ B) (ι : A →ₐ[F] E⸨X⸩)
    (hR : ∀ f ∈ Algebra.adjoin E (Set.range ι), mvPolynomialInProof_91 σ f ∈ B) (Ψ : F⸨X⸩ →+* E⸨X⸩) (J : E⸨X⸩)
    (hΨ : ∀ a : A, Ψ a.1 = ι a)
    (hchain : ∀ f, LaurentSeries.derivative E (Ψ f) = Ψ (LaurentSeries.derivative F f) * J) (m : ℕ) {x : E⸨X⸩}
    (hx : x ∈ Submodule.span (Algebra.adjoin E (Set.range ι))
      (Set.range fun a : Fin m → A => ∏ i, Ψ (LaurentSeries.derivative F (a i).1))) :
    mvPolynomialInProof_91 σ (x * J ^ m) ∈ B := by
  have hι : ∀ a : A, mvPolynomialInProof_91 σ (ι a) ∈ B := fun a => hR _ (Algebra.subset_adjoin ⟨a, rfl⟩)
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    have hJImpl : J ^ m = ∏ _i : Fin m, J := by simp
    rw [hJImpl, ← Finset.prod_mul_distrib, map_prod]
    refine prod_mem fun i _ => ?_
    rw [← hchain, hΨ, ← laurentSeriesEqMvPolynomial]
    exact hderiv _ (hι _)
  | zero => simp
  | add x x' _ _ hx hx' =>
    rw [add_mul, map_add]
    exact B.add_mem hx hx'
  | smul r x _ hx =>
    rw [Subalgebra.smul_def, smul_eq_mul, mul_assoc, map_mul]
    exact B.mul_mem (hR r r.2) hx

private lemma hahnSeriesEqZero_3 (p : PowerSeries ℂ) {n : ℤ} (hn : n < 0) :
    (HahnSeries.ofPowerSeries ℤ ℂ p).coeff n = 0 := by
  have := PowerSeries.coeff_coe (f := p) n
  rw [ite_eq_left hn] at this
  exact this

private lemma hahnSeriesEqPowerSeries_2 (p : PowerSeries ℂ) :
    (HahnSeries.ofPowerSeries ℤ ℂ p).coeff 0 = PowerSeries.constantCoeff p := by
  have := LaurentSeries.coeff_coe_powerSeries p 0
  simpa using this

private lemma hahnSeriesEqX_2 (x : ℂ⸨X⸩) (hx : ∀ n < 0, x.coeff n = 0) :
    HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.mk fun k => x.coeff k) = x := by
  ext n
  have := PowerSeries.coeff_coe (f := PowerSeries.mk fun k : ℕ => x.coeff k) n
  refine this.trans ?_
  split_ifs with hn
  · exact (hx n hn).symm
  · rw [PowerSeries.coeff_mk, Int.natAbs_of_nonneg (not_lt.mp hn)]

private lemma hahnSeriesEqCoeff (k : ℕ) (f : ℂ⸨X⸩) (n : ℤ) :
    (HahnSeries.single (1 : ℤ) (1 : ℂ) ^ k * f).coeff n = f.coeff (n - k) := by
  rw [HahnSeries.single_pow, HahnSeries.coeff_single_mul, one_pow, one_mul, nsmul_one]

private lemma algebraMapEqC_2 (r : ℂ) (n : ℤ) : (algebraMap ℂ ℂ⸨X⸩ r).coeff n = if n = 0 then r else 0 := by
  rw [LaurentSeries.algebraMap_apply, HahnSeries.C_apply, HahnSeries.coeff_single]
  by_cases hn : n = 0 <;> simp [hn]

private lemma hasSumPowerSeries (s : ℂ) :
    HasSum (fun n : ℤ => (HahnSeries.single (1 : ℤ) (1 : ℂ)).coeff n * s ^ n) s := by
  have h : (fun n : ℤ => (HahnSeries.single (1 : ℤ) (1 : ℂ)).coeff n * s ^ n) = fun n => if n = 1 then s else 0 := by
    ext n
    rw [HahnSeries.coeff_single]
    split_ifs with hn <;> simp [hn]
  rw [h]
  exact hasSum_ite_eq 1 s

private lemma normBoundInProof_134 {c : ℤ → ℂ} {s w : ℂ} (hneg : ∀ n < 0, c n = 0) (h0 : c 0 = 1)
    (hle : ∀ n, ‖c n‖ ≤ 1) (hs : ‖s‖ < 1 / 50) (hw : HasSum (fun n => c n * s ^ n) w) : 48 / 49 ≤ ‖w‖ := by
  set r := ‖s‖ with hr
  have hr0 : 0 ≤ r := norm_nonneg _
  have hr1 : r < 1 := by linarith
  have hg : HasSum (fun n : ℤ => if 0 < n then r ^ n else 0) (r * (1 - r)⁻¹) := by
    have hExpIdentity_4 := (hasSum_geometric_of_lt_one hr0 hr1).mul_left r
    have hinj : Function.Injective (fun k : ℕ => (k : ℤ) + 1) := fun a b h => by simpa using h
    rw [← hinj.hasSum_iff]
    · convert hExpIdentity_4 using 1
      ext k
      simp only [Function.comp_apply]
      rw [ite_eq_left (by omega), ← Nat.cast_succ, zpow_natCast, pow_succ, mul_comm]
    · intro n hn
      rw [ite_eq_right]
      intro hpos
      exact hn ⟨(n - 1).toNat, by simp only; omega⟩
  have hdiff : HasSum (fun n => c n * s ^ n - if n = 0 then 1 else 0) (w - 1) := hw.sub (hasSum_ite_eq 0 1)
  have hbound := hdiff.norm_le_of_bounded hg fun n => by
    rcases lt_trichotomy n 0 with hn | rfl | hn
    · rw [hneg n hn, ite_eq_right hn.ne, ite_eq_right (not_lt.mpr hn.le)]
      simp
    · simp [h0]
    · rw [ite_eq_right hn.ne', sub_zero, ite_eq_left hn, norm_mul, norm_zpow]
      exact mul_le_of_le_one_left (zpow_nonneg hr0 _) (hle n)
  have hq : r * (1 - r)⁻¹ ≤ 1 / 49 := by
    rw [← div_eq_mul_inv, div_le_iff₀ (by linarith)]
    linarith
  have h1 := norm_sub_norm_le (1 : ℂ) w
  rw [norm_sub_rev] at h1
  norm_num at h1
  linarith

private lemma normLePow_14 {c : ℂ} {m : ℕ} (hm : 0 < m)
    (h : ‖c‖ₑ ^ (2 / m : ℝ) * ENNReal.ofReal ((1 / 50 : ℝ) ^ 2) ≤ 1) : ‖c‖ ≤ 50 ^ m := by
  by_contra hle
  have hlt := not_le.mp hle
  have hpos : (0 : ℝ) < 2 / m := by positivity
  have hm2Impl : (m : ℝ) * (2 / m) = 2 := by field_simp
  have key : (2500 : ℝ) < ‖c‖ ^ (2 / m : ℝ) := by
    have hlt' := Real.rpow_lt_rpow (by positivity) hlt hpos
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), hm2Impl] at hlt'
    norm_num at hlt'
    exact hlt'
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hpos.le,
    ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_one] at h
  norm_num at h
  linarith

theorem pullConvergent_2 : AvoidsCentersCondition_7 := by
  intro pull convergent baseChangeInProof meanInProof clear F E _ _ _ g n m A pts σ ι μ η hg hm hOrderDistinct hdisc fMembership hENNRealGt
  have hvImpl : ∀ x, (InfinitePlace.mk σ).1 x = ‖σ x‖ := fun x => InfinitePlace.apply σ x
  obtain ⟨hModularFormIdentity, y, c, N, hHclearHdisc, hyWImpl, hc, hclear⟩ := clear F E g n m A pts (InfinitePlace.mk σ).1 ι μ η hdisc fMembership
  obtain ⟨Ψ, J, y₀, z₀, hΨ, hchain, hvalImpl, pairInProof_27⟩ := pull F E g A (InfinitePlace.mk σ).1 ι μ hg hOrderDistinct hModularFormIdentity
  obtain ⟨B, ev, hNormLeOne, hMulDistinct_3, hB⟩ := convergent
  obtain ⟨φ, a, b, hb, hrel, hENNRealGt⟩ := hENNRealGt
  have hAdjoinEqBy_4 : ExpAlgebraMapCondition (Algebra.adjoin E (Set.range ι)) {x | ‖σ x‖ ≤ 1} (2 * g) y₀ z₀ := by
    have hsetImpl : {x | (InfinitePlace.mk σ).1 x ≤ 1} = {x | ‖σ x‖ ≤ 1} := by
      ext x
      exact Iff.of_eq (congrArg (· ≤ (1 : ℝ)) (hvImpl x))
    exact hsetImpl ▸ pairInProof_27
  have hR : ∀ f ∈ Algebra.adjoin E (Set.range ι), mvPolynomialInProof_91 σ f ∈ B :=
    fun f hf => mvPolynomialMemB_2 σ B hNormLeOne hMulDistinct_3 hAdjoinEqBy_4 hf
  have hι : ∀ x : A, mvPolynomialInProof_91 σ (ι x) ∈ B := fun x => hR _ (Algebra.subset_adjoin ⟨x, rfl⟩)
  have hderiv : ∀ f ∈ B, LaurentSeries.derivative ℂ f ∈ B := by
    intro f hf
    obtain ⟨f', hf', -⟩ := (hB ⟨f, hf⟩).2.1
    exact hf' ▸ f'.2
  let χ : ℂ → A →+* ℂ := fun s =>
    (ev s : B →+* ℂ).comp (RingHom.codRestrict ((mvPolynomialInProof_91 σ).comp (ι : A →+* E⸨X⸩)) B hι)
  have hχ : ∀ s x, χ s x = ev s ⟨mvPolynomialInProof_91 σ (ι x), hι x⟩ := fun _ _ => rfl
  have hAlgebraMapIdentity_59 : ∀ s, (χ s).comp (algebraMap F A) = σ.comp (algebraMap F E) := by
    intro s
    ext c
    have : (⟨mvPolynomialInProof_91 σ (ι (algebraMap F A c)), hι _⟩ : B) = algebraMap ℂ B (σ (algebraMap F E c)) := by
      apply Subtype.ext
      change mvPolynomialInProof_91 σ (ι (algebraMap F A c)) = algebraMap ℂ ℂ⸨X⸩ (σ (algebraMap F E c))
      rw [AlgHom.commutes, algebraMapEqPowerSeries, mvPolynomialEqAlgebraMap_12]
    show ev s ⟨mvPolynomialInProof_91 σ (ι (algebraMap F A c)), hι _⟩ = σ (algebraMap F E c)
    rw [this, AlgHom.commutes]
    rfl
  set U : Set ℂ := ball (0 : ℂ) (1 / 50) \ {0} with hU
  have hUopen : IsOpen U := isOpen_ball.sdiff isClosed_singleton
  have hUsubImpl : U ⊆ ball (0 : ℂ) 1 \ {0} :=
    Set.sdiff_subset_sdiff_left (ball_subset_ball (by norm_num))
  have hinj : ∀ s ∈ U, ∀ s' ∈ U, χ s = χ s' → s = s' := by
    intro s hs s' hs' hss
    have hagreeImpl : ∀ f (hf : f ∈ Algebra.adjoin E (Set.range ι)),
        ev s ⟨mvPolynomialInProof_91 σ f, hR f hf⟩ = ev s' ⟨mvPolynomialInProof_91 σ f, hR f hf⟩ := by
      intro f hf
      refine mvPolynomialIdentity_240 σ B (ev s) (ev s') hR ?_ hf
      rintro _ ⟨x, rfl⟩
      exact (hχ s x).symm.trans ((congrArg (fun χ' : A →+* ℂ => χ' x) hss).trans (hχ s' x))
    refine baseChangeInProof (2 * g) (mvPolynomialInProof_91 σ y₀) (mvPolynomialInProof_91 σ z₀) s s' (ev s ⟨_, hR y₀ hAdjoinEqBy_4.1⟩)
      (ev s ⟨_, hR z₀ hAdjoinEqBy_4.2.1⟩) (coeffConditionMvPolynomial σ hAdjoinEqBy_4.2.2.1) (coeffConditionMvPolynomial σ hAdjoinEqBy_4.2.2.2.1)
      (fun n => hAdjoinEqBy_4.2.2.2.2.1 n) (fun n => hAdjoinEqBy_4.2.2.2.2.2.1 n) ?_
    intro t ht
    rcases ht with rfl | rfl
    · exact ⟨hs, (hB ⟨_, hR y₀ hAdjoinEqBy_4.1⟩).1 t (hUsubImpl hs), (hB ⟨_, hR z₀ hAdjoinEqBy_4.2.1⟩).1 t (hUsubImpl hs)⟩
    · refine ⟨hs', ?_, ?_⟩
      · rw [hagreeImpl y₀ hAdjoinEqBy_4.1]
        exact (hB ⟨_, hR y₀ hAdjoinEqBy_4.1⟩).1 t (hUsubImpl hs')
      · rw [hagreeImpl z₀ hAdjoinEqBy_4.2.1]
        exact (hB ⟨_, hR z₀ hAdjoinEqBy_4.2.1⟩).1 t (hUsubImpl hs')
  obtain ⟨φ', hToPair_3, hMvPolynomial_43⟩ := (hB ⟨mvPolynomialInProof_91 σ (ι φ), hι φ⟩).2.1
  set ϕ : ℂ → ℂ := fun s => χ s φ with hϕ
  have hDerivIdentity_6 : ∀ s ∈ ball (0 : ℂ) 1 \ {0}, deriv ϕ s = ev s φ' := fun s hs => (hMvPolynomial_43 s hs).deriv
  set Hc : ℂ⸨X⸩ := mvPolynomialInProof_91 σ (Ψ η * J ^ m) with hHc
  obtain ⟨hFMembership_2, hH0⟩ := hvalImpl m η fMembership.1
  have hCoeffIdentity_66 : ∀ k < 0, Hc.coeff k = 0 := fun k hk => by
    rw [hHc, mvPolynomialEqCoeff_4, hFMembership_2 k hk, map_zero]
  have hBDvdH : mvPolynomialInProof_91 σ (ι b) * Hc = mvPolynomialInProof_91 σ (ι a) * (φ' : ℂ⸨X⸩) ^ m := by
    have hprodImpl : Ψ b.1 * (Ψ η * J ^ m) = Ψ a.1 * (Ψ (LaurentSeries.derivative F φ.1) * J) ^ m := by
      rw [← mul_assoc, ← map_mul, hrel, map_mul, map_pow, mul_pow, mul_assoc]
    rw [hHc, hToPair_3, ← hΨ a, ← hΨ b, laurentSeriesEqMvPolynomial, ← hΨ φ, hchain, ← map_pow, ← map_mul, ← map_mul, hprodImpl]
  set elimInProof_4 : ℂ⸨X⸩ := HahnSeries.single (1 : ℤ) (1 : ℂ) with hXs
  have hX : elimInProof_4 ∈ B := hNormLeOne _ fun k => by
    show ‖elimInProof_4.coeff k‖ ≤ 1
    rw [hXs, HahnSeries.coeff_single]
    split_ifs <;> simp
  have hMaxBound_3 : ∀ k, ‖σ (y.coeff k)‖ ≤ 1 := fun k => by
    have := hyWImpl k
    simp only [Set.mem_ofPred_eq, hvImpl] at this
    exact this
  have hy : mvPolynomialInProof_91 σ y ∈ B := hNormLeOne _ fun k => hMaxBound_3 k
  let Xb : B := ⟨elimInProof_4, hX⟩
  let Yb : B := ⟨mvPolynomialInProof_91 σ y, hy⟩
  set K := 2 * g * n * N with hK
  let AlgebraicNumbersImpl : B := Xb ^ K * (∏ i, (Yb - algebraMap ℂ B (σ (c i)))) ^ N
  let S : Fin n → ℂ⸨X⸩ := fun i => elimInProof_4 ^ (2 * g) * (mvPolynomialInProof_91 σ y - algebraMap ℂ ℂ⸨X⸩ (σ (c i)))
  have hg0 : ((2 * g : ℕ) : ℤ) ≠ 0 := by omega
  have hImageEqBy_3 : ∀ i, ∀ k < 0, (S i).coeff k = 0 := by
    intro i k hk
    simp only [S]
    rw [hahnSeriesEqCoeff, HahnSeries.coeff_sub, algebraMapEqC_2, ite_eq_right (by omega), mvPolynomialEqCoeff_4,
      hHclearHdisc.2 _ (by omega), map_zero, sub_zero]
  have hS0 : ∀ i, (S i).coeff 0 = 1 := by
    intro i
    simp only [S]
    rw [hahnSeriesEqCoeff, HahnSeries.coeff_sub, algebraMapEqC_2, ite_eq_right (by omega), mvPolynomialEqCoeff_4, zero_sub,
      hHclearHdisc.1, map_one, sub_zero]
  let p : Fin n → PowerSeries ℂ := fun i => PowerSeries.mk fun k => (S i).coeff k
  have hp : ∀ i, HahnSeries.ofPowerSeries ℤ ℂ (p i) = S i := fun i => hahnSeriesEqX_2 _ (hImageEqBy_3 i)
  have hp0 : ∀ i, PowerSeries.constantCoeff (p i) = 1 := fun i => by
    rw [← hahnSeriesEqPowerSeries_2, hp, hS0]
  let powerSeriesCoeff_14 : PowerSeries ℂ := PowerSeries.mk fun k => Hc.coeff k
  have hPLeSqrt : HahnSeries.ofPowerSeries ℤ ℂ powerSeriesCoeff_14 = Hc := hahnSeriesEqX_2 _ hCoeffIdentity_66
  have hQ : (AlgebraicNumbersImpl : ℂ⸨X⸩) = HahnSeries.ofPowerSeries ℤ ℂ ((∏ i, p i) ^ N) := by
    rw [map_pow, map_prod]
    simp only [hp, S, AlgebraicNumbersImpl, Xb, Yb]
    push_cast
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow, ← pow_mul,
      ← pow_mul, hK, mul_assoc (2 * g) n N]
  have hAevalGtElim : (AlgebraicNumbersImpl : ℂ⸨X⸩).coeff 0 = 1 := by
    rw [hQ, hahnSeriesEqPowerSeries_2, map_pow, map_prod]
    simp [hp0]
  have hMvPolynomialIdentity_101 : mvPolynomialInProof_91 σ ((∏ i, (y - algebraMap E E⸨X⸩ (c i))) ^ N * Ψ η * J ^ m) ∈ B :=
    mvPolynomialMemB σ B hderiv ι hR Ψ J hΨ hchain m (hclear Ψ hΨ)
  let complexInProof_32 : B := Xb ^ K * ⟨_, hMvPolynomialIdentity_101⟩
  have diteEqLeftOfEqTrue : (complexInProof_32 : ℂ⸨X⸩) = (AlgebraicNumbersImpl : ℂ⸨X⸩) * Hc := by
    simp only [complexInProof_32, AlgebraicNumbersImpl, Xb, Yb, hHc]
    push_cast
    simp only [map_mul, map_pow, map_prod, map_sub, mvPolynomialEqAlgebraMap_12]
    ring
  have hHahnSeriesIdentity_10 : (complexInProof_32 : ℂ⸨X⸩) = HahnSeries.ofPowerSeries ℤ ℂ ((∏ i, p i) ^ N * powerSeriesCoeff_14) := by
    rw [diteEqLeftOfEqTrue, hQ, map_mul, hPLeSqrt]
  have hCoeffEqAlgebraMap_4 : (complexInProof_32 : ℂ⸨X⸩).coeff 0 = σ (μ ^ m * algebraMap F E (η.coeff 0)) := by
    rw [hHahnSeriesIdentity_10, hahnSeriesEqPowerSeries_2, map_mul, ← hahnSeriesEqPowerSeries_2, ← hahnSeriesEqPowerSeries_2, ← hQ,
      hAevalGtElim, hPLeSqrt, one_mul, hHc, mvPolynomialEqCoeff_4, hH0]
  have hPowerSeriesIdentity_6 : ∀ s ∈ U, ev s Xb = s := fun s hs => ((hB Xb).1 s (hUsubImpl hs)).unique (hasSumPowerSeries s)
  have hMatrixIdentity_110 : ∀ s ∈ U, 1 < ‖ev s Yb‖ := by
    intro s hs
    have hsr : ‖s‖ < 1 / 50 := mem_ball_zero_iff.mp hs.1
    have hXY : ((Xb ^ (2 * g) * Yb : B) : ℂ⸨X⸩) = elimInProof_4 ^ (2 * g) * mvPolynomialInProof_91 σ y := rfl
    have hw := normBoundInProof_134 (c := fun k => ((Xb ^ (2 * g) * Yb : B) : ℂ⸨X⸩).coeff k) (s := s)
      (fun k hk => by
        simp only [hXY]
        rw [hahnSeriesEqCoeff, mvPolynomialEqCoeff_4, hHclearHdisc.2 _ (by omega), map_zero])
      (by simp only [hXY]; rw [hahnSeriesEqCoeff, mvPolynomialEqCoeff_4, zero_sub, hHclearHdisc.1, map_one])
      (fun k => by simp only [hXY]; rw [hahnSeriesEqCoeff, mvPolynomialEqCoeff_4]; exact hMaxBound_3 _)
      hsr ((hB (Xb ^ (2 * g) * Yb)).1 s (hUsubImpl hs))
    rw [map_mul, map_pow, hPowerSeriesIdentity_6 s hs, norm_mul, norm_pow] at hw
    have hpowImpl : ‖s‖ ^ (2 * g) ≤ ‖s‖ := pow_le_of_le_one (norm_nonneg _) (by linarith) (by omega)
    by_contra ht
    rw [not_lt] at ht
    have := mul_le_mul_of_nonneg_left ht (pow_nonneg (norm_nonneg s) (2 * g))
    linarith
  have hAlgebraicNumbersDistinct : ∀ s ∈ U, ev s AlgebraicNumbersImpl ≠ 0 := by
    intro s hs
    simp only [AlgebraicNumbersImpl, map_mul, map_pow, map_prod, map_sub, AlgHom.commutes, hPowerSeriesIdentity_6 s hs]
    refine mul_ne_zero (pow_ne_zero _ hs.2) (pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun i _ => ?_))
    refine sub_ne_zero.mpr fun h => ?_
    have h1 := hMatrixIdentity_110 s hs
    have h2 : ‖σ (c i)‖ ≤ 1 := by rw [← hvImpl]; exact hc i
    rw [h] at h1
    simp only [Algebra.algebraMap_self, RingHom.id_apply] at h1
    linarith
  have hf₁ := (hB complexInProof_32).2.2.2 (fun k hk => by rw [hHahnSeriesIdentity_10]; exact hahnSeriesEqZero_3 _ hk)
  have hf₂ := (hB AlgebraicNumbersImpl).2.2.2 (fun k hk => by rw [hQ]; exact hahnSeriesEqZero_3 _ hk)
  let f₁ : ℂ → ℂ := Function.update (ev · complexInProof_32) 0 ((complexInProof_32 : ℂ⸨X⸩).coeff 0)
  let f₂ : ℂ → ℂ := Function.update (ev · AlgebraicNumbersImpl) 0 ((AlgebraicNumbersImpl : ℂ⸨X⸩).coeff 0)
  have hMetricBall : ∀ s ∈ ball (0 : ℂ) (1 / 50), f₂ s ≠ 0 := by
    intro s hs
    by_cases h0 : s = 0
    · subst h0
      simp only [f₂, Function.update_self, hAevalGtElim]
      exact one_ne_zero
    · simp only [f₂, Function.update_of_ne h0]
      exact hAlgebraicNumbersDistinct s ⟨hs, h0⟩
  let h : ℂ → ℂ := fun s => f₁ s / f₂ s
  have hsub : ball (0 : ℂ) (1 / 50) ⊆ ball 0 1 := ball_subset_ball (by norm_num)
  have hDifferentiableOnEqMono : DifferentiableOn ℂ h (ball (0 : ℂ) (1 / 50)) := (hf₁.mono hsub).div (hf₂.mono hsub) hMetricBall
  have hStepEqLeISup : (⟨mvPolynomialInProof_91 σ (ι b), hι b⟩ : B) ≠ 0 := by
    intro h0
    have h1 : ι b = 0 := injectiveMvPolynomial_3 σ ((congrArg Subtype.val h0).trans (map_zero _).symm)
    have h2 := (hModularFormIdentity.2.1 b).2
    rw [h1, HahnSeries.leadingCoeff_zero] at h2
    have h3 : μ ^ (b : F⸨X⸩).order = 0 ∨ b = 0 := by simpa using h2.symm
    exact hb (h3.resolve_left (zpow_ne_zero _ hModularFormIdentity.1))
  have hZImpl := (hB ⟨mvPolynomialInProof_91 σ (ι b), hι b⟩).2.2.1 hStepEqLeISup
  have hMvPolynomialIdentity_48 : (⟨mvPolynomialInProof_91 σ (ι b), hι b⟩ : B) * complexInProof_32 = ⟨mvPolynomialInProof_91 σ (ι a), hι a⟩ * AlgebraicNumbersImpl * φ' ^ m := by
    apply Subtype.ext
    change mvPolynomialInProof_91 σ (ι b) * (complexInProof_32 : ℂ⸨X⸩) = mvPolynomialInProof_91 σ (ι a) * (AlgebraicNumbersImpl : ℂ⸨X⸩) * (φ' : ℂ⸨X⸩) ^ m
    rw [diteEqLeftOfEqTrue, mul_left_comm, hBDvdH]
    ring
  let G : ℂ → ENNReal := fun s => ‖χ s a / χ s b‖ₑ ^ (2 / m : ℝ)
  have hptImpl : ∀ s ∈ U, s ∉ {s | s ∈ ball (0 : ℂ) 1 \ {0} ∧ ev s ⟨mvPolynomialInProof_91 σ (ι b), hι b⟩ = 0} →
      ‖h s‖ₑ ^ (2 / m : ℝ) = G s * ‖deriv ϕ s‖ₑ ^ 2 := by
    intro s hs hsZ
    have hb0Impl : ev s ⟨mvPolynomialInProof_91 σ (ι b), hι b⟩ ≠ 0 := fun h0 => hsZ ⟨hUsubImpl hs, h0⟩
    have hQs := hAlgebraicNumbersDistinct s hs
    have hHUopen_2 := congrArg (ev s) hMvPolynomialIdentity_48
    simp only [map_mul, map_pow] at hHUopen_2
    have hHs : h s = ev s ⟨mvPolynomialInProof_91 σ (ι a), hι a⟩ / ev s ⟨mvPolynomialInProof_91 σ (ι b), hι b⟩ * (ev s φ') ^ m := by
      simp only [h, f₁, f₂, Function.update_of_ne (show s ≠ 0 from hs.2)]
      rw [div_mul_eq_mul_div, div_eq_div_iff hQs hb0Impl]
      linear_combination hHUopen_2
    have hm2Impl : (m : ℝ) * (2 / m) = 2 := by field_simp
    simp only [G, hHs, hDerivIdentity_6 s (hUsubImpl hs)]
    rw [enorm_mul, ENNReal.mul_rpow_of_nonneg _ _ (by positivity), enorm_pow, ← ENNReal.rpow_natCast,
      ← ENNReal.rpow_mul, hm2Impl, ENNReal.rpow_two]
    rfl
  have hDifferentiableOnIdentity_3 : DifferentiableOn ℂ ϕ U :=
    fun s hs => (hMvPolynomial_43 s (hUsubImpl hs)).differentiableAt.differentiableWithinAt
  have hAEMeasurableIdentity : AEMeasurable G (volume.restrict U) := by
    have hcont : ∀ x : A, ContinuousOn (fun s => χ s x) U := fun x s hs =>
      ((hB ⟨_, hι x⟩).2.1.choose_spec.2 s (hUsubImpl hs)).continuousAt.continuousWithinAt
    exact (((hcont a).aemeasurable hUopen.measurableSet).div
      ((hcont b).aemeasurable hUopen.measurableSet)).enorm.pow_const _
  have hsum : ∀ T, ∑' s : {s // s ∈ U ∧ ϕ s = T}, G s ≤
      ∑' x : {x : A →+* ℂ // x.comp (algebraMap F A) = σ.comp (algebraMap F E) ∧ x φ = T},
        ‖x.1 a / x.1 b‖ₑ ^ (2 / m : ℝ) := by
    intro T
    have hinjImpl : Function.Injective (fun s : {s // s ∈ U ∧ ϕ s = T} =>
        (⟨χ s.1, hAlgebraMapIdentity_59 s.1, s.2.2⟩ :
          {x : A →+* ℂ // x.comp (algebraMap F A) = σ.comp (algebraMap F E) ∧ x φ = T})) :=
      fun s s' hss => Subtype.ext (hinj s.1 s.2.1 s'.1 s'.2.1 (congrArg Subtype.val hss))
    exact ENNReal.tsum_comp_le_tsum_of_injective hinjImpl (fun x => ‖x.1 a / x.1 b‖ₑ ^ (2 / m : ℝ))
  have extInProof : ∫⁻ s in U, G s * ‖deriv ϕ s‖ₑ ^ 2 ≤ 1 :=
    (meanInProof.2 ϕ G U hUopen hDifferentiableOnIdentity_3 hAEMeasurableIdentity).trans ((lintegral_mono hsum).trans hENNRealGt)
  have spanUniv_33 := meanInProof.1 h (1 / 50) (2 / m) (by norm_num) (by positivity) hDifferentiableOnEqMono
  have hae : U =ᵐ[volume] ball (0 : ℂ) (1 / 50) := sdiff_null_ae_eq_self (measure_singleton 0)
  have hball : ∫⁻ s in ball (0 : ℂ) (1 / 50), ‖h s‖ₑ ^ (2 / m : ℝ) = ∫⁻ s in U, G s * ‖deriv ϕ s‖ₑ ^ 2 := by
    rw [← setLIntegral_congr hae]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem hUopen.measurableSet, ae_restrict_of_ae (hZImpl.ae_notMem volume)] with s hs hsZ
    exact hptImpl s hs hsZ
  have h0 : h 0 = σ (μ ^ m * algebraMap F E (η.coeff 0)) := by
    simp only [h, f₁, f₂, Function.update_self, hAevalGtElim, hCoeffEqAlgebraMap_4, div_one]
  rw [hball, h0] at spanUniv_33
  exact normLePow_14 hm (spanUniv_33.trans extInProof)

end Arithmetic.MilnorWood.MarkedCurves.ValuationSubringSubfieldDerivation
