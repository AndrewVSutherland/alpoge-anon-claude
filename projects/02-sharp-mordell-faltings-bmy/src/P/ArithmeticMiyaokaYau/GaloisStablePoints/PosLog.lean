import P.ArithmeticMiyaokaYau.GaloisStablePoints.Points

noncomputable section

namespace Arithmetic.Parshin.PluricanonicalDegree

open Module NumberField DynamicalSetting MvPolynomial
open scoped Classical

namespace ArithmeticConditionCondition_25

open Real IsDedekindDomain

variable {K : Type} [Field K] [NumberField K]

lemma idealBound_40 (w : FinitePlace K) {x : K} (h : 1 < w x) :
    (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) ≤ w x := by
  rw [← FinitePlace.norm_embedding_eq] at h ⊢
  set v := w.maximalIdeal
  set y := FinitePlace.embedding v x
  have hy : Valued.v y ≠ 0 := by
    intro h0
    rw [FinitePlace.norm_def, WithZeroMulInt.toNNReal_pos_apply _ h0] at h
    norm_num at h
  rw [FinitePlace.norm_def, WithZeroMulInt.toNNReal_neg_apply _ hy] at h ⊢
  have hN : (1 : ℝ) < (Ideal.absNorm v.asIdeal : ℝ) := by
    exact_mod_cast HeightOneSpectrum.one_lt_absNorm v
  push_cast at h ⊢
  set k := (WithZero.unzero hy).toAdd
  have hk : 0 < k := by
    by_contra hk
    push Not at hk
    have := zpow_le_one_of_nonpos₀ hN.le hk
    linarith
  calc (Ideal.absNorm v.asIdeal : ℝ) = (Ideal.absNorm v.asIdeal : ℝ) ^ (1 : ℤ) := by simp
    _ ≤ _ := zpow_le_zpow_right₀ hN.le (by omega)

lemma logBound_23 (w : FinitePlace K) {x : K} (hx : x ≠ 0) (h : w x ≠ 1) :
    dNotMemAdjoin w ≤ log⁺ (w x) + log⁺ (w x⁻¹) := by
  have h0 : 0 < w x := FinitePlace.pos_iff.mpr hx
  have hN : (1 : ℝ) < (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) := by
    exact_mod_cast HeightOneSpectrum.one_lt_absNorm w.maximalIdeal
  unfold dNotMemAdjoin
  rcases lt_or_gt_of_ne h with h1 | h1
  · have h2 : 1 < w x⁻¹ := by rw [map_inv₀]; exact one_lt_inv₀ h0 |>.mpr h1
    have := idealBound_40 w h2
    have := Real.log_le_log (by linarith) this
    have : log (w x⁻¹) ≤ log⁺ (w x⁻¹) := by rw [Real.posLog_apply]; exact le_max_right _ _
    have : 0 ≤ log⁺ (w x) := Real.posLog_nonneg
    linarith
  · have := idealBound_40 w h1
    have := Real.log_le_log (by linarith) this
    have : log (w x) ≤ log⁺ (w x) := by rw [Real.posLog_apply]; exact le_max_right _ _
    have : 0 ≤ log⁺ (w x⁻¹) := Real.posLog_nonneg
    linarith

end ArithmeticConditionCondition_25

namespace ArithmeticConditionCondition_25

open Real IsDedekindDomain

lemma powIff_19 {x t : ℝ} (hx : 0 ≤ x) (ht : 0 < t) : x ^ t < 1 ↔ x < 1 :=
  ⟨fun h => by
    by_contra h'
    push Not at h'
    exact absurd h (not_lt.mpr (Real.one_le_rpow h' ht.le)),
   fun h => Real.rpow_lt_one hx h ht⟩

variable {K : Type} [Field K] [NumberField K]

lemma valueNonneg_244 (l : FinitePlace K) (x : K) : 0 ≤ l x := by
  rw [FinitePlace.coe_apply]
  exact AbsoluteValue.nonneg _ _

lemma valuationIffMaximalIdeal (l : FinitePlace K) (x : 𝓞 K) : l (x : K) < 1 ↔ x ∈ l.maximalIdeal.asIdeal := by
  rw [← FinitePlace.norm_embedding_eq]
  exact FinitePlace.norm_lt_one_iff_mem (K := K) (v := l.maximalIdeal) x

lemma finitePlaceMaximalIdealInjEq (l₁ l₂ : FinitePlace K) (h : ∀ x : 𝓞 K, l₁ (x : K) < 1 ↔ l₂ (x : K) < 1) : l₁ = l₂ := by
  rw [← FinitePlace.maximalIdeal_inj]
  apply HeightOneSpectrum.asIdeal_injective
  ext x
  rw [← valuationIffMaximalIdeal, ← valuationIffMaximalIdeal, h]

lemma infinitePlaceLeFinrank_5 (U : Finset (FinitePlace K)) {c : K} (hc : c ≠ 0) :
    ∑ w ∈ U, log⁺ (w c) ≤ Height.logHeight₁ c := by
  have hs : (Function.support fun w : FinitePlace K => log⁺ (w c)).Finite := by
    refine Set.Finite.subset (FinitePlace.hasFiniteMulSupport hc) ?_
    intro w hw
    simp only [Function.mem_support, Function.mem_mulSupport] at hw ⊢
    intro h1
    exact hw (by rw [h1]; simp)
  have h1 : ∑ w ∈ U, log⁺ (w c) ≤ ∑ᶠ w : FinitePlace K, log⁺ (w c) := by
    rw [finsum_eq_sum_of_support_subset _ (s := U ∪ hs.toFinset) (by
      intro w hw
      simp only [Finset.coe_union, Set.Finite.coe_toFinset, Set.mem_union]
      exact Or.inr hw)]
    exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
      (fun _ _ _ => Real.posLog_nonneg)
  have h2 : 0 ≤ ∑ v : InfinitePlace K, (v.mult : ℝ) * log⁺ (v c) :=
    Finset.sum_nonneg (fun v _ => mul_nonneg (by positivity) Real.posLog_nonneg)
  rw [NumberField.logHeight₁_eq]
  linarith

lemma finrankBound_86 {E : Type} [Field E] [NumberField E] (l : FinitePlace K) (w : FinitePlace E)
    (p : ℕ) (hp : p.Prime) (hl : (p : 𝓞 K) ∈ l.maximalIdeal.asIdeal)
    (hw : (p : 𝓞 E) ∈ w.maximalIdeal.asIdeal) : dNotMemAdjoin l ≤ finrank ℚ K * dNotMemAdjoin w := by
  have h1 : Ideal.absNorm l.maximalIdeal.asIdeal ≤ p ^ finrank ℚ K := by
    have := Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).mpr hl)
    rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank] at this
    exact Nat.le_of_dvd (pow_pos hp.pos _) this
  have h2 : p ≤ Ideal.absNorm w.maximalIdeal.asIdeal := by
    have : Fact p.Prime := ⟨hp⟩
    have : w.maximalIdeal.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) :=
      (Ideal.liesOver_span_iff w.maximalIdeal.isPrime.ne_top (Nat.prime_iff_prime_int.mp hp)).mpr
        (by simpa using hw)
    rw [← Ideal.pow_inertiaDeg p]
    exact Nat.le_self_pow (Ideal.inertiaDeg_pos ..).ne' p
  have hl1Impl : (1 : ℝ) < (Ideal.absNorm l.maximalIdeal.asIdeal : ℝ) := by
    exact_mod_cast HeightOneSpectrum.one_lt_absNorm l.maximalIdeal
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  unfold dNotMemAdjoin
  calc log (Ideal.absNorm l.maximalIdeal.asIdeal : ℝ) ≤ log ((p : ℝ) ^ finrank ℚ K) :=
        Real.log_le_log (by linarith) (by exact_mod_cast h1)
    _ = finrank ℚ K * log p := Real.log_pow _ _
    _ ≤ finrank ℚ K * log (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) := by
        gcongr

end ArithmeticConditionCondition_25

theorem posLogInProof_2 : ArithmeticConditionCondition_25 := by
  intro MonoSubringValuationSubringData hSp d s
  obtain ⟨D, hD⟩ := hSp d s
  refine ⟨4 * d * D * (s + s * s), by positivity, ?_⟩
  intro F _ _ _ hF b hb
  obtain ⟨E, _, _, _, hWittVectorGt, hFE, hEMembership, -⟩ := hD F hF b hb
  obtain ⟨P⟩ := MonoSubringValuationSubringData.idealNeZero F
  choose cbImpl hcb using hEMembership
  have hf : ∀ a : F, ∃ c : E, up c = up a := fun a => hFE (up a) ⟨a, rfl⟩
  choose f hf using hf
  have hinj : Function.Injective (up : E → AlgebraicClosureCarrier) := (algebraMap E AlgebraicClosureCarrier).injective
  have hfp : ∀ n : ℕ, f (n : F) = (n : E) := fun n => hinj (by rw [hf]; simp)
  set X : Finset E := Finset.univ.image cbImpl ∪
    (Finset.univ.filter (fun ijImpl : Fin s × Fin s => ijImpl.1 ≠ ijImpl.2)).image (fun ijImpl => cbImpl ijImpl.1 - cbImpl ijImpl.2)
    with hAlgebraMapEqEval
  have hClosedBallMembership : ∀ c ∈ X, c ≠ 0 := by
    intro c hc
    simp only [hAlgebraMapEqEval, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_filter] at hc
    rcases hc with ⟨i, rfl⟩ | ⟨⟨i, j⟩, hij, rfl⟩
    · intro h0
      apply hb.ne i
      rw [← hcb i, h0]
      exact map_zero _
    · intro h0
      apply hij
      apply hb.inj
      rw [← hcb i, ← hcb j]
      exact congrArg up (sub_eq_zero.mp h0)
  have hCardEqBy_61 : (X.card : ℝ) ≤ s + s * s := by
    have h1 := Finset.card_union_le (Finset.univ.image cbImpl)
      ((Finset.univ.filter (fun ijImpl : Fin s × Fin s => ijImpl.1 ≠ ijImpl.2)).image
        (fun ijImpl => cbImpl ijImpl.1 - cbImpl ijImpl.2))
    have h2 := (Finset.card_image_le (s := Finset.univ) (f := cbImpl))
    have h3 := (Finset.card_image_le
      (s := Finset.univ.filter (fun ijImpl : Fin s × Fin s => ijImpl.1 ≠ ijImpl.2))
      (f := fun ijImpl => cbImpl ijImpl.1 - cbImpl ijImpl.2))
    have h4 := Finset.card_filter_le (Finset.univ : Finset (Fin s × Fin s))
      (fun ijImpl : Fin s × Fin s => ijImpl.1 ≠ ijImpl.2)
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at h2 h4
    have : X.card ≤ s + s * s := by rw [hAlgebraMapEqEval]; omega
    exact_mod_cast this
  have nonnegativeLeMax := MonoSubringValuationSubringData.part
  have hDivNonnegIdentity : 0 ≤ ht b := (nonnegativeLeMax.1 (Fin s) (Fin s) b b (fun j => Or.inr (Or.inr ⟨j, rfl⟩))).1
  have hHeightEqBy_7 : ∀ i, Height.logHeight₁ (cbImpl i) ≤ finrank ℚ E * ht b := by
    intro i
    have h1 := nonnegativeLeMax.2 E (Fin 1) (fun _ => cbImpl i) 0
    have h2 := (nonnegativeLeMax.1 (Fin s) (Fin 1) b (fun _ => b i) (fun _ => Or.inr (Or.inr ⟨i, rfl⟩))).2
    simp only [hcb] at h1
    calc Height.logHeight₁ (cbImpl i) ≤ finrank ℚ E * ht (fun _ : Fin 1 => b i) := h1
      _ ≤ finrank ℚ E * ht b := by gcongr
  have hHeightEqBy_6 : ∀ c ∈ X, Height.logHeight₁ c ≤ finrank ℚ E * (1 + 2 * ht b) := by
    have hl2Impl : Real.log 2 ≤ 1 := by
      have := Real.log_two_lt_d9
      linarith
    have hE0 : (0 : ℝ) ≤ finrank ℚ E := by positivity
    intro c hc
    simp only [hAlgebraMapEqEval, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_filter] at hc
    rcases hc with ⟨i, rfl⟩ | ⟨⟨i, j⟩, hij, rfl⟩
    · have := hHeightEqBy_7 i
      nlinarith
    · have h1 := Height.logHeight₁_sub_le (cbImpl i) (cbImpl j)
      rw [NumberField.totalWeight_eq_finrank] at h1
      have := hHeightEqBy_7 i
      have := hHeightEqBy_7 j
      nlinarith
  set W : Set (FinitePlace E) := {w | ∃ c ∈ X, w c ≠ 1} with hWdef
  have hW : W.Finite := by
    have : W = ⋃ c ∈ X, Function.mulSupport (fun w : FinitePlace E => w c) := by
      ext w
      simp [hWdef, Function.mem_mulSupport]
    rw [this]
    exact Set.Finite.biUnion X.finite_toSet
      (fun c hc => FinitePlace.hasFiniteMulSupport (hClosedBallMembership c hc))
  set R : FinitePlace F → FinitePlace E → Prop :=
    fun l w => ∀ x : 𝓞 F, l (x : F) < 1 ↔ w (f x) < 1 with hSubmoduleConditionEqMaxSubmodule
  have hPosLog_5 : ∀ w l₁ l₂, R l₁ w → R l₂ w → l₁ = l₂ := fun w l₁ l₂ h₁ h₂ =>
    ArithmeticConditionCondition_25.finitePlaceMaximalIdealInjEq l₁ l₂ (fun x => (h₁ x).trans (h₂ x).symm)
  have hSfinImpl : {l : FinitePlace F | ∃ w ∈ W, R l w}.Finite := by
    have : {l : FinitePlace F | ∃ w ∈ W, R l w} = ⋃ w ∈ W, {l | R l w} := by
      ext
      simp
    rw [this]
    exact Set.Finite.biUnion hW
      (fun w _ => Set.Subsingleton.finite (fun l₁ h₁ l₂ h₂ => hPosLog_5 w l₁ l₂ h₁ h₂))
  refine ⟨hSfinImpl.toFinset, ?_, ?_⟩
  · have hS' : ∀ l ∈ hSfinImpl.toFinset, ∃ w ∈ W, R l w := fun l hl => by simpa using hl
    choose g hgW hMulBound_24 using hS'
    set G : hSfinImpl.toFinset → FinitePlace E := fun x => g x.1 x.2 with hGdef
    have hginj : Set.InjOn G (hSfinImpl.toFinset.attach : Set hSfinImpl.toFinset) := by
      intro x₁ _ x₂ _ he
      apply Subtype.ext
      have h₂ := hMulBound_24 x₂.1 x₂.2
      have heImpl : g x₁.1 x₁.2 = g x₂.1 x₂.2 := he
      rw [← heImpl] at h₂
      exact hPosLog_5 _ _ _ (hMulBound_24 x₁.1 x₁.2) h₂
    have hLogNonnegIdentity_4 : ∀ w : FinitePlace E, 0 ≤ dNotMemAdjoin w := fun w => Real.log_nonneg
      (by exact_mod_cast (HeightOneSpectrum.one_lt_absNorm w.maximalIdeal).le)
    have hstep1 : ∀ x ∈ hSfinImpl.toFinset.attach, dNotMemAdjoin x.1 ≤ d * dNotMemAdjoin (G x) := by
      intro ⟨l, hl⟩ _
      have hR := hMulBound_24 l hl
      show dNotMemAdjoin l ≤ d * dNotMemAdjoin (g l hl)
      have hp := P.prime l
      have hl' : ((P.p l : ℕ) : 𝓞 F) ∈ l.maximalIdeal.asIdeal := by
        rw [← ArithmeticConditionCondition_25.valuationIffMaximalIdeal]
        simpa using P.lt l
      have hw' : ((P.p l : ℕ) : 𝓞 E) ∈ (g l hl).maximalIdeal.asIdeal := by
        rw [← ArithmeticConditionCondition_25.valuationIffMaximalIdeal]
        have := (hR (P.p l : 𝓞 F)).mp (by simpa using P.lt l)
        simpa [hfp] using this
      calc dNotMemAdjoin l ≤ finrank ℚ F * dNotMemAdjoin (g l hl) := ArithmeticConditionCondition_25.finrankBound_86 l (g l hl) _ hp hl' hw'
        _ ≤ d * dNotMemAdjoin (g l hl) := by
          have := hLogNonnegIdentity_4 (g l hl)
          gcongr
    have hstep2 : ∑ w ∈ hW.toFinset, dNotMemAdjoin w ≤ ∑ c ∈ X, 2 * Height.logHeight₁ c := by
      calc ∑ w ∈ hW.toFinset, dNotMemAdjoin w
          ≤ ∑ w ∈ hW.toFinset, ∑ c ∈ X, (Real.posLog (w c) + Real.posLog (w c⁻¹)) := by
            apply Finset.sum_le_sum
            intro w hw
            obtain ⟨c, hc, hwc⟩ : ∃ c ∈ X, w c ≠ 1 := by simpa [hWdef] using hw
            calc dNotMemAdjoin w ≤ Real.posLog (w c) + Real.posLog (w c⁻¹) := ArithmeticConditionCondition_25.logBound_23 w (hClosedBallMembership c hc) hwc
              _ ≤ _ := Finset.single_le_sum
                  (f := fun c => Real.posLog (w c) + Real.posLog (w c⁻¹))
                  (fun c _ => add_nonneg Real.posLog_nonneg Real.posLog_nonneg) hc
        _ = ∑ c ∈ X, ∑ w ∈ hW.toFinset, (Real.posLog (w c) + Real.posLog (w c⁻¹)) :=
            Finset.sum_comm
        _ ≤ _ := by
            apply Finset.sum_le_sum
            intro c hc
            rw [Finset.sum_add_distrib]
            have h1 := ArithmeticConditionCondition_25.infinitePlaceLeFinrank_5 hW.toFinset (hClosedBallMembership c hc)
            have h2 := ArithmeticConditionCondition_25.infinitePlaceLeFinrank_5 hW.toFinset (inv_ne_zero (hClosedBallMembership c hc))
            rw [Height.logHeight₁_inv] at h2
            linarith
    have hh1Impl : 0 ≤ 1 + 2 * ht b := by linarith
    calc ∑ l ∈ hSfinImpl.toFinset, dNotMemAdjoin l = ∑ x ∈ hSfinImpl.toFinset.attach, dNotMemAdjoin x.1 :=
          (Finset.sum_attach _ _).symm
      _ ≤ ∑ x ∈ hSfinImpl.toFinset.attach, d * dNotMemAdjoin (G x) := Finset.sum_le_sum hstep1
      _ = ∑ w ∈ hSfinImpl.toFinset.attach.image G, d * dNotMemAdjoin w :=
          (Finset.sum_image (f := fun w => (d : ℝ) * dNotMemAdjoin w) hginj).symm
      _ ≤ ∑ w ∈ hW.toFinset, d * dNotMemAdjoin w := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro w hw
            simp only [Finset.mem_image] at hw
            obtain ⟨⟨l, hl⟩, -, rfl⟩ := hw
            simpa using hgW l hl
          · intro w _ _
            exact mul_nonneg (by positivity) (hLogNonnegIdentity_4 w)
      _ = d * ∑ w ∈ hW.toFinset, dNotMemAdjoin w := (Finset.mul_sum ..).symm
      _ ≤ d * ∑ c ∈ X, 2 * Height.logHeight₁ c := by gcongr
      _ ≤ d * ∑ c ∈ X, 2 * (D * (1 + 2 * ht b)) := by
          gcongr with c hc
          calc Height.logHeight₁ c ≤ finrank ℚ E * (1 + 2 * ht b) := hHeightEqBy_6 c hc
            _ ≤ D * (1 + 2 * ht b) := by
              gcongr
      _ = d * (X.card * (2 * (D * (1 + 2 * ht b)))) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ d * ((s + s * s) * (2 * (D * (1 + 2 * ht b)))) := by gcongr
      _ ≤ 4 * d * D * (s + s * s) * (ht b + 1) := by
          have : (0 : ℝ) ≤ d * D * (s + s * s) := by positivity
          nlinarith
  · intro l hl v hvImpl
    obtain ⟨hIsNonarchimedeanEqHeightOne, t, ht, hvt⟩ := hvImpl
    have hp := P.prime l
    have hvp : v (P.p l : AlgebraicClosureCarrier) < 1 := by
      have h1 := hvt (P.p l : F)
      have e : up ((P.p l : ℕ) : F) = (P.p l : AlgebraicClosureCarrier) := map_natCast _ _
      rw [e] at h1
      rw [h1]
      exact Real.rpow_lt_one (ArithmeticConditionCondition_25.valueNonneg_244 _ _) (P.lt l) ht
    obtain ⟨w, -, t', ht', hwt⟩ := MonoSubringValuationSubringData.restrict E v hIsNonarchimedeanEqHeightOne ⟨P.p l, hp.ne_zero, hvp⟩
    have hR : R l w := by
      intro x
      have e1 := ArithmeticConditionCondition_25.powIff_19 (ArithmeticConditionCondition_25.valueNonneg_244 l (x : F)) ht
      have e2 := ArithmeticConditionCondition_25.powIff_19 (ArithmeticConditionCondition_25.valueNonneg_244 w (f x)) ht'
      rw [← e1, ← e2, ← hvt, ← hwt, hf]
    have hWBound : w ∉ W := fun hw => hl (by
      simp only [Set.Finite.mem_toFinset]
      exact ⟨w, hw, hR⟩)
    have honeImpl : ∀ c ∈ X, v (up c) = 1 := by
      intro c hc
      have : w c = 1 := by
        by_contra h
        exact hWBound ⟨c, hc, h⟩
      rw [hwt, this, Real.one_rpow]
    refine ⟨fun i => ?_, fun i j hij => ?_⟩
    · rw [← hcb i]
      exact honeImpl _ (Finset.mem_union_left _ (Finset.mem_image_of_mem cbImpl (Finset.mem_univ i)))
    · have h := honeImpl (cbImpl i - cbImpl j) (Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩, rfl⟩))
      rwa [show up (cbImpl i - cbImpl j) = up (cbImpl i) - up (cbImpl j) from map_sub _ _ _, hcb, hcb] at h

end Arithmetic.Parshin.PluricanonicalDegree
