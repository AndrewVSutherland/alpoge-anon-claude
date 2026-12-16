import P.PointedCurveHeights.DiscFormComparison.BaseChange

noncomputable section

open NumberField MeasureTheory Metric
open scoped LaurentSeries

namespace Arithmetic.MilnorWood.DiscFormComparison
open GenusImpl GenusImpl.NormalForms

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
    (hι : ∀ a : A, mvPolynomialInProof_91 σ (ι a) ∈ B) (Ψ : F⸨X⸩ →+* E⸨X⸩) (J : E⸨X⸩) (hΨ : ∀ a : A, Ψ a.1 = ι a)
    (hchain : ∀ f, LaurentSeries.derivative E (Ψ f) = Ψ (LaurentSeries.derivative F f) * J) (m : ℕ)
    {η : F⸨X⸩} (hη : η ∈ Submodule.span A (Set.range fun a : Fin m → A => ∏ i, LaurentSeries.derivative F (a i).1)) :
    mvPolynomialInProof_91 σ (Ψ η * J ^ m) ∈ B := by
  induction hη using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    have hJImpl : J ^ m = ∏ _i : Fin m, J := by simp
    rw [map_prod, hJImpl, ← Finset.prod_mul_distrib, map_prod]
    refine prod_mem fun i _ => ?_
    rw [← hchain, hΨ, ← laurentSeriesEqMvPolynomial]
    exact hderiv _ (hι _)
  | zero => simp
  | add x x' _ _ hx hx' =>
    rw [map_add, add_mul, map_add]
    exact B.add_mem hx hx'
  | smul r x _ hx =>
    have hsmulImpl : Ψ (r • x) * J ^ m = ι r * (Ψ x * J ^ m) := by
      rw [Subalgebra.smul_def, smul_eq_mul, map_mul, hΨ, mul_assoc]
    rw [hsmulImpl, map_mul]
    exact B.mul_mem (hι r) hx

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

theorem pullConvergent : ArithmeticCondition_384 := by
  intro pull convergent baseChangeInProof meanInProof F E _ _ _ g m A σ ι μ η hg hm hOrderDistinct hdisc hplImpl hENNRealGt
  obtain ⟨Ψ, J, y, z, hΨ, hchain, hvalImpl, pairInProof_27⟩ := pull F E g A (InfinitePlace.mk σ).1 ι μ hg hOrderDistinct hdisc
  obtain ⟨B, ev, hNormLeOne, hMulDistinct_3, hB⟩ := convergent
  obtain ⟨φ, a, b, hb, hrel, hENNRealGt⟩ := hENNRealGt
  have hAdjoinEqBy_4 : ExpAlgebraMapCondition (Algebra.adjoin E (Set.range ι)) {x | ‖σ x‖ ≤ 1} (2 * g) y z := by
    have hvImpl : {x | (InfinitePlace.mk σ).1 x ≤ 1} = {x | ‖σ x‖ ≤ 1} := by
      ext x
      exact Iff.of_eq (congrArg (· ≤ (1 : ℝ)) (InfinitePlace.apply σ x))
    exact hvImpl ▸ pairInProof_27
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
    refine baseChangeInProof (2 * g) (mvPolynomialInProof_91 σ y) (mvPolynomialInProof_91 σ z) s s' (ev s ⟨_, hR y hAdjoinEqBy_4.1⟩)
      (ev s ⟨_, hR z hAdjoinEqBy_4.2.1⟩) (coeffConditionMvPolynomial σ hAdjoinEqBy_4.2.2.1) (coeffConditionMvPolynomial σ hAdjoinEqBy_4.2.2.2.1)
      (fun n => hAdjoinEqBy_4.2.2.2.2.1 n) (fun n => hAdjoinEqBy_4.2.2.2.2.2.1 n) ?_
    intro t ht
    rcases ht with rfl | rfl
    · exact ⟨hs, (hB ⟨_, hR y hAdjoinEqBy_4.1⟩).1 t (hUsubImpl hs), (hB ⟨_, hR z hAdjoinEqBy_4.2.1⟩).1 t (hUsubImpl hs)⟩
    · refine ⟨hs', ?_, ?_⟩
      · rw [hagreeImpl y hAdjoinEqBy_4.1]
        exact (hB ⟨_, hR y hAdjoinEqBy_4.1⟩).1 t (hUsubImpl hs')
      · rw [hagreeImpl z hAdjoinEqBy_4.2.1]
        exact (hB ⟨_, hR z hAdjoinEqBy_4.2.1⟩).1 t (hUsubImpl hs')
  obtain ⟨φ', hToPair_3, hMvPolynomial_43⟩ := (hB ⟨mvPolynomialInProof_91 σ (ι φ), hι φ⟩).2.1
  set ϕ : ℂ → ℂ := fun s => χ s φ with hϕ
  have hDerivIdentity_6 : ∀ s ∈ ball (0 : ℂ) 1 \ {0}, deriv ϕ s = ev s φ' := fun s hs => (hMvPolynomial_43 s hs).deriv
  have hH : mvPolynomialInProof_91 σ (Ψ η * J ^ m) ∈ B :=
    mvPolynomialMemB σ B hderiv ι hι Ψ J hΨ hchain m hplImpl.2
  let H : B := ⟨_, hH⟩
  have hMvPolynomialIdentity_48 : (⟨mvPolynomialInProof_91 σ (ι b), hι b⟩ : B) * H = ⟨mvPolynomialInProof_91 σ (ι a), hι a⟩ * φ' ^ m := by
    have hprodImpl : Ψ b.1 * (Ψ η * J ^ m) = Ψ a.1 * (Ψ (LaurentSeries.derivative F φ.1) * J) ^ m := by
      rw [← mul_assoc, ← map_mul, hrel, map_mul, map_pow, mul_pow, mul_assoc]
    apply Subtype.ext
    change mvPolynomialInProof_91 σ (ι b) * mvPolynomialInProof_91 σ (Ψ η * J ^ m) = mvPolynomialInProof_91 σ (ι a) * (φ' : ℂ⸨X⸩) ^ m
    rw [hToPair_3, ← hΨ a, ← hΨ b, laurentSeriesEqMvPolynomial, ← hΨ φ, hchain, ← map_pow, ← map_mul, ← map_mul, hprodImpl]
  have hStepEqLeISup : (⟨mvPolynomialInProof_91 σ (ι b), hι b⟩ : B) ≠ 0 := by
    intro h0
    have h1 : ι b = 0 := injectiveMvPolynomial_3 σ ((congrArg Subtype.val h0).trans (map_zero _).symm)
    have h2 := (hdisc.2.1 b).2
    rw [h1, HahnSeries.leadingCoeff_zero] at h2
    have h3 : μ ^ (b : F⸨X⸩).order = 0 ∨ b = 0 := by simpa using h2.symm
    exact hb (h3.resolve_left (zpow_ne_zero _ hdisc.1))
  have hZImpl := (hB ⟨mvPolynomialInProof_91 σ (ι b), hι b⟩).2.2.1 hStepEqLeISup
  obtain ⟨hFMembership_2, hH0⟩ := hvalImpl m η hplImpl.1
  have hDifferentiableOnEqMono := (hB H).2.2.2 (fun n hn => show σ _ = 0 by rw [hFMembership_2 n hn, map_zero])
  let G : ℂ → ENNReal := fun s => ‖χ s a / χ s b‖ₑ ^ (2 / m : ℝ)
  let h : ℂ → ℂ := Function.update (fun s => ev s H) 0 ((H : ℂ⸨X⸩).coeff 0)
  have hptImpl : ∀ s ∈ U, s ∉ {s | s ∈ ball (0 : ℂ) 1 \ {0} ∧ ev s ⟨mvPolynomialInProof_91 σ (ι b), hι b⟩ = 0} →
      ‖h s‖ₑ ^ (2 / m : ℝ) = G s * ‖deriv ϕ s‖ₑ ^ 2 := by
    intro s hs hsZ
    have hb0Impl : ev s ⟨mvPolynomialInProof_91 σ (ι b), hι b⟩ ≠ 0 := fun h0 => hsZ ⟨hUsubImpl hs, h0⟩
    have hHUopen_2 := congrArg (ev s) hMvPolynomialIdentity_48
    simp only [map_mul, map_pow] at hHUopen_2
    have hHs : ev s H = ev s ⟨mvPolynomialInProof_91 σ (ι a), hι a⟩ / ev s ⟨mvPolynomialInProof_91 σ (ι b), hι b⟩ * (ev s φ') ^ m := by
      rw [div_mul_eq_mul_div, eq_div_iff hb0Impl, mul_comm]
      exact hHUopen_2
    have hm2Impl : (m : ℝ) * (2 / m) = 2 := by field_simp
    simp only [h, G, Function.update_of_ne (show s ≠ 0 from hs.2), hHs, hDerivIdentity_6 s (hUsubImpl hs)]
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
  have spanUniv_33 := meanInProof.1 h (1 / 50) (2 / m) (by norm_num) (by positivity)
    (hDifferentiableOnEqMono.mono (ball_subset_ball (by norm_num)))
  have hae : U =ᵐ[volume] ball (0 : ℂ) (1 / 50) := sdiff_null_ae_eq_self (measure_singleton 0)
  have hball : ∫⁻ s in ball (0 : ℂ) (1 / 50), ‖h s‖ₑ ^ (2 / m : ℝ) = ∫⁻ s in U, G s * ‖deriv ϕ s‖ₑ ^ 2 := by
    rw [← setLIntegral_congr hae]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem hUopen.measurableSet, ae_restrict_of_ae (hZImpl.ae_notMem volume)] with s hs hsZ
    exact hptImpl s hs hsZ
  have h0 : h 0 = σ (μ ^ m * algebraMap F E (η.coeff 0)) := by
    simp only [h, Function.update_self]
    exact congrArg σ hH0
  rw [hball, h0] at spanUniv_33
  exact normLePow_14 hm (spanUniv_33.trans extInProof)

end Arithmetic.MilnorWood.DiscFormComparison
