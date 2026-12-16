import P.PointedCurveHeights.FamilyHeightBounds.ArithmeticSmoothCurveCondition
import P.PointedCurveHeights.DiscFormComparison.OrderCondition

noncomputable section
namespace Arithmetic.SmoothCurve.lamInProof
open MilnorWood NumberField IntermediateField
open GenusImpl (CoeffCondition_2 LowStepFtopData)
open DiscFormComparison (OrderEncardCondition ExpAlgebraMapCondition)
open DiscFormComparison.LinearIndepOnIffMemSpanImageIffTheory
open LaurentSeries (derivative)
open scoped LaurentSeries

section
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


private lemma mvPolynomialEqOrder (σ : E →+* ℂ) (f : E⸨X⸩) : (mvPolynomialInProof_91 σ f).order = f.order := by
  by_cases hf : f = 0
  · subst hf; simp
  refine (orderEqLeadingCoeff_2 ?_ fun m hm => ?_).1
  · rw [mvPolynomialEqCoeff_4, map_ne_zero]
    rw [← HahnSeries.leadingCoeff_eq]
    exact mt HahnSeries.leadingCoeff_eq_zero.1 hf
  · rw [mvPolynomialEqCoeff_4, HahnSeries.coeff_eq_zero_of_lt_order hm, map_zero]

end

private lemma orderNonpos_5 {F : Type} [Field F] {A : Subalgebra F F⸨X⸩} (hA : ∀ f ∈ A, f.order ≤ 0)
    (ρ : F →+* ℂ) (Φ : F⸨X⸩ →+* ℂ⸨X⸩) (hc : ∀ c, Φ (algebraMap F _ c) = algebraMap ℂ _ (ρ c))
    (ho : ∀ a ∈ A, (Φ a).order = a.order) {f : ℂ⸨X⸩} (hf : f ∈ Algebra.adjoin ℂ (Φ '' A)) : f.order ≤ 0 := by
  set V := Submodule.span ℂ ((fun k => Φ (orderConditionLeadingCoeff A k)) '' {k | OrderCondition_5 A k}) with hV
  have h1 : ∀ a ∈ A, Φ a ∈ V := by
    intro a ha
    have := xMemSubmodule_12 hA ha
    clear ha
    induction this using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨k, hk, rfl⟩ := hx
      exact Submodule.subset_span ⟨k, hk, rfl⟩
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; exact V.add_mem hx hy
    | smul c x _ hx =>
      rw [algebraMapIdentity_7, map_mul, hc, ← algebraMapIdentity_7]
      exact V.smul_mem _ hx
  have h2 : ∀ v ∈ V, f * v ∈ V := by
    induction hf using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨a, ha, rfl⟩ := hx
      intro v hvImpl
      induction hvImpl using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨k, hk, rfl⟩ := hx
        rw [← map_mul]
        exact h1 _ (A.mul_mem ha (aMembership_31 A k))
      | zero => simp
      | add x y _ _ hx hy => rw [mul_add]; exact V.add_mem hx hy
      | smul c x _ hx =>
        rw [algebraMapIdentity_7, mul_left_comm, ← algebraMapIdentity_7]
        exact V.smul_mem _ hx
    | algebraMap c =>
      intro v hvImpl
      rw [← algebraMapIdentity_7]
      exact V.smul_mem _ hvImpl
    | add x y _ _ hx hy => intro v hvImpl; rw [add_mul]; exact V.add_mem (hx v hvImpl) (hy v hvImpl)
    | mul x y _ _ hx hy => intro v hvImpl; rw [mul_assoc]; exact hx _ (hy v hvImpl)
  have h3 : f ∈ V := by simpa using h2 _ (h1 1 A.one_mem)
  by_cases rEqZero : f = 0
  · simp [rEqZero]
  obtain ⟨l, hl, rfl⟩ := (Finsupp.mem_span_image_iff_linearCombination ℂ).1 h3
  have hNeInProof : l ≠ 0 := by rintro rfl; exact rEqZero (by simp)
  have hs : l.support.Nonempty := Finsupp.support_nonempty_iff.2 hNeInProof
  have hb : ∀ k ∈ l.support, Φ (orderConditionLeadingCoeff A k) ≠ 0 ∧ (Φ (orderConditionLeadingCoeff A k)).order = -k := fun k hk => by
    have hm := yNeOrder (coeffCondition_44 (hl hk))
    exact ⟨(map_ne_zero Φ).2 hm.1, (ho _ (aMembership_31 A k)).trans hm.2⟩
  rw [(finsuppIdentity_81 _ l hb (l.support.max'_mem hs) (fun k hk => l.support.le_max' k hk)).1]
  omega

theorem proCondition_2 : ProCondition_2 := by
  intro hG pull convergent clear rootIff g m M N hg
  obtain ⟨c, hc1, hc⟩ := rootIff (2 * g) m M N (by omega)
  refine ⟨c, hc1, ?_⟩
  intro F K _ _ _ _ logHeightInProof_9 E _ _ j n pts σ ι μ s τ hτ hOrderDistinct hdisc fMembership primeFactorsInProof_6
  have hgen := ((hG.dimensionInProof_7 F K).1 _).2 ⟨logHeightInProof_9, rfl⟩
  obtain ⟨hA, -⟩ := hG.haveIPrime F K _ j hgen ⟨τ, hτ⟩
  obtain ⟨-, -, hfr⟩ := hG.cardLeDistBound F K _ j hgen ⟨τ, hτ⟩
  have hvImpl : ∀ x, (InfinitePlace.mk σ).1 x = ‖σ x‖ := fun x => InfinitePlace.apply σ x
  obtain ⟨hModularFormIdentity, y, a, e, hHclearHdisc, hyWImpl, ha, hclear⟩ := clear F E g n m _ pts (InfinitePlace.mk σ).1 ι μ _ hdisc fMembership
  obtain ⟨Ψ, J, y₀, z₀, hΨ, hchain, hvalImpl, pairInProof_27⟩ := pull F E g _ (InfinitePlace.mk σ).1 ι μ hg hOrderDistinct hModularFormIdentity
  obtain ⟨B, ev, hconv⟩ := existsArithmeticSmoothCurve convergent
  obtain ⟨hNormLeOne, hMulDistinct_3, hB⟩ := id hconv
  have hsetImpl : {x | (InfinitePlace.mk σ).1 x ≤ 1} = {x | ‖σ x‖ ≤ 1} := by
    ext x
    exact Iff.of_eq (congrArg (· ≤ (1 : ℝ)) (hvImpl x))
  rw [hsetImpl] at pairInProof_27 hyWImpl
  have hR : ∀ f ∈ Algebra.adjoin E (Set.range ι), mvPolynomialInProof_91 σ f ∈ B :=
    fun f hf => mvPolynomialMemB_2 σ B hNormLeOne hMulDistinct_3 pairInProof_27 hf
  have hderiv : ∀ f ∈ B, LaurentSeries.derivative ℂ f ∈ B := by
    intro f hf
    obtain ⟨f', hf', -⟩ := (hB ⟨f, hf⟩).2.1
    exact hf' ▸ f'.2
  let Φ : F⸨X⸩ →+* ℂ⸨X⸩ := (mvPolynomialInProof_91 σ).comp Ψ
  let Θ : K →+* ℂ⸨X⸩ := Φ.comp (j : K →+* F⸨X⸩)
  have hΘ : ∀ f, Θ f = mvPolynomialInProof_91 σ (Ψ (j f)) := fun _ => rfl
  have coeffInProof_58 : ∀ c, Φ (algebraMap F _ c) = algebraMap ℂ _ (σ.comp (algebraMap F E) c) := by
    intro c
    have := hΨ (algebraMap F _ c)
    rw [AlgHom.commutes, algebraMapEqPowerSeries] at this
    change mvPolynomialInProof_91 σ (Ψ (algebraMap F _ c)) = _
    rw [show Ψ (algebraMap F _ c) = _ from this, mvPolynomialEqAlgebraMap_12]
    rfl
  have hη : Θ s * derivative ℂ (Θ τ) ^ m = mvPolynomialInProof_91 σ (Ψ (j s * derivative F (j τ) ^ m) * J ^ m) := by
    rw [hΘ, hΘ, laurentSeriesEqMvPolynomial, hchain]
    simp only [map_mul, map_pow, mul_pow, mul_assoc]
  obtain ⟨hFMembership_2, hH0⟩ := hvalImpl m _ fMembership.1
  have hValuationEqLeMaxRight : Transcendental F τ := by
    intro halg
    obtain ⟨b, rfl⟩ := logHeightInProof_9.2 τ halg
    have := hOrderDistinct.1 _ ((regularOff j).algebraMap_mem b)
    rw [AlgHom.commutes] at hτ
    omega
  have hU : ∀ {k : ℕ} {w : E⸨X⸩}, CoeffCondition_2 k w → LowStepFtopData {x | ‖σ x‖ ≤ 1} w → CoeffConditionCondition_3 k (mvPolynomialInProof_91 σ w) :=
    fun h1 h2 => ⟨coeffConditionMvPolynomial σ h1, fun n => h2 n⟩
  have key := hc F K logHeightInProof_9 B ev (σ.comp (algebraMap F E)) Θ (mvPolynomialInProof_91 σ y₀) (mvPolynomialInProof_91 σ z₀) s τ hconv
    (RingHom.ext fun b => by
      change Φ (j (algebraMap F K b)) = _
      rw [AlgHom.commutes, coeffInProof_58]; rfl)
    (hU pairInProof_27.2.2.1 pairInProof_27.2.2.2.2.1) (hU pairInProof_27.2.2.2.1 pairInProof_27.2.2.2.2.2.1) ?_ ?_ hValuationEqLeMaxRight ?_ primeFactorsInProof_6
  · rwa [hη, mvPolynomialEqCoeff_4, hH0] at key
  · intro f hf
    refine orderNonpos_5 hOrderDistinct.1 _ Φ coeffInProof_58 (fun a ha => ?_) (Algebra.adjoin_le ?_ hf)
    · change (mvPolynomialInProof_91 σ (Ψ a)).order = _
      rw [mvPolynomialEqOrder, hΨ ⟨a, ha⟩, (hModularFormIdentity.2.1 _).1]
    · have h : ∀ w ∈ Algebra.adjoin E (Set.range ι), mvPolynomialInProof_91 σ w ∈ Algebra.adjoin ℂ (Φ '' regularOff j) :=
        fun w hw => mvPolynomialMemB_3 σ _ (by
          rintro _ ⟨b, rfl⟩
          exact Algebra.subset_adjoin ⟨b.1, b.2, congrArg (mvPolynomialInProof_91 σ) (hΨ b)⟩) hw
      rintro _ (rfl | rfl)
      exacts [h _ pairInProof_27.1, h _ pairInProof_27.2.1]
  · apply le_antisymm
    · have hyz : ∀ w ∈ Algebra.adjoin E {y₀, z₀}, mvPolynomialInProof_91 σ w ∈ ℂ⟮mvPolynomialInProof_91 σ y₀, mvPolynomialInProof_91 σ z₀⟯ :=
        fun w hw => mvPolynomialMemB_3 σ (ℂ⟮mvPolynomialInProof_91 σ y₀, mvPolynomialInProof_91 σ z₀⟯).toSubalgebra (by
          rintro _ (rfl | rfl)
          exacts [subset_adjoin ℂ _ (Or.inl rfl), subset_adjoin ℂ _ (Or.inr rfl)]) hw
      have hoff : ∀ f, j f ∈ regularOff j → Θ f ∈ ℂ⟮mvPolynomialInProof_91 σ y₀, mvPolynomialInProof_91 σ z₀⟯ := by
        intro f hf
        obtain ⟨-, d, hd, hd0Impl, hdfImpl⟩ := pairInProof_27.2.2.2.2.2.2 (ι ⟨_, hf⟩) (Algebra.subset_adjoin ⟨_, rfl⟩)
        have h1 := hyz _ hdfImpl
        have h2 := hyz d (Algebra.adjoin_mono (by simp) hd)
        have h3 : Θ f = mvPolynomialInProof_91 σ (d * ι ⟨_, hf⟩) / mvPolynomialInProof_91 σ d := by
          rw [map_mul, mul_div_cancel_left₀ _ ((map_ne_zero _).2 hd0Impl), ← hΨ, hΘ]
        rw [h3]
        exact div_mem h1 h2
      rw [adjoin_le_iff]
      rintro _ ⟨f, rfl⟩
      obtain ⟨d, hd0Impl, hd, hdfImpl⟩ := hfr f
      have h3 : Θ f = Θ (d * f) / Θ d := by
        rw [map_mul, mul_div_cancel_left₀ _ ((map_ne_zero _).2 hd0Impl)]
      rw [h3]
      exact div_mem (hoff _ ((hA _).2 ⟨_, hdfImpl, rfl⟩)) (hoff _ ((hA _).2 ⟨_, hd, rfl⟩))
    · have h : ∀ w ∈ Algebra.adjoin E (Set.range ι), mvPolynomialInProof_91 σ w ∈ adjoin ℂ (Set.range Θ) :=
        fun w hw => mvPolynomialMemB_3 σ (adjoin ℂ (Set.range Θ)).toSubalgebra (by
          rintro _ ⟨b, rfl⟩
          obtain ⟨f, -, hf⟩ := (hA b.1).1 b.2
          exact subset_adjoin ℂ _ ⟨f, by rw [hΘ, hf, hΨ]⟩) hw
      rw [adjoin_le_iff]
      rintro _ (rfl | rfl)
      exacts [h _ pairInProof_27.1, h _ pairInProof_27.2.1]
  · rw [hη]
    refine ⟨fun k hk => by rw [mvPolynomialEqCoeff_4, hFMembership_2 k hk, map_zero], mvPolynomialInProof_91 σ y, n, e, fun i => σ (a i),
      hU hHclearHdisc hyWImpl, fun i => hvImpl (a i) ▸ ha i, ?_⟩
    have := mvPolynomialMemB σ B hderiv ι hR Ψ J hΨ hchain m (hclear Ψ hΨ)
    simpa only [map_mul, map_pow, map_prod, map_sub, mvPolynomialEqAlgebraMap_12, mul_assoc] using this

end Arithmetic.SmoothCurve.lamInProof
