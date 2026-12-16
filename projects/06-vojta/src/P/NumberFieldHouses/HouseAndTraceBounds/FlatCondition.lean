import P.NumberFieldHouses.HouseAndTraceBounds.NumberFieldHouseCondition

noncomputable section
namespace Arithmetic.AllDegreesForm.LeDualIffMonotoneOnPosLogTheory
open NumberField Module

variable {F : Type} [Field F] [NumberField F]

def idealInProof_23 (x : F) : Ideal (𝓞 F) where
  carrier := {s | TraceHouseCondition (id : 𝓞 F → 𝓞 F) ((s : F) * x)}
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    intro i
    obtain ⟨m, hm⟩ := ha i
    obtain ⟨n, hn⟩ := hb i
    refine ⟨m + n, ?_⟩
    simp only [id] at hm hn ⊢
    push_cast
    rw [add_mul, add_mul, map_add, hm, hn]
  zero_mem' := by
    simp only [Set.mem_ofPred_eq]
    intro i
    exact ⟨0, by simp⟩
  smul_mem' := by
    intro c s hs
    simp only [Set.mem_ofPred_eq] at hs ⊢
    intro i
    obtain ⟨m, hm⟩ := hs (c * i)
    refine ⟨m, ?_⟩
    simp only [id, smul_eq_mul] at hm ⊢
    push_cast at hm ⊢
    rw [← hm]
    congr 1
    ring

lemma iffIdeal {x : F} {s : 𝓞 F} :
    s ∈ idealInProof_23 x ↔ TraceHouseCondition (id : 𝓞 F → 𝓞 F) ((s : F) * x) := Iff.rfl

lemma subMulMapSubMap {x y : F} (hx : TraceHouseCondition (id : 𝓞 F → 𝓞 F) x)
    (hy : TraceHouseCondition (id : 𝓞 F → 𝓞 F) y) : TraceHouseCondition (id : 𝓞 F → 𝓞 F) (x - y) := by
  intro i
  obtain ⟨m, hm⟩ := hx i
  obtain ⟨n, hn⟩ := hy i
  exact ⟨m - n, by rw [sub_mul, map_sub, hm, hn]; push_cast; ring⟩

lemma idealBound_20 (x y : F) : idealInProof_23 x * idealInProof_23 (x + y) ≤ idealInProof_23 y := by
  rw [Ideal.mul_le]
  intro r hr s hs
  have h1 : r * s ∈ idealInProof_23 x := Ideal.mul_mem_right s _ hr
  have h2 : r * s ∈ idealInProof_23 (x + y) := Ideal.mul_mem_left _ r hs
  rw [iffIdeal] at h1 h2 ⊢
  have h3 := subMulMapSubMap h2 h1
  rwa [show ((r * s : 𝓞 F) : F) * (x + y) - ((r * s : 𝓞 F) : F) * x =
    ((r * s : 𝓞 F) : F) * y by ring] at h3

lemma oneLeNorm_5 {z : F} (hz : z ≠ 0) {J : Ideal (𝓞 F)} (hJImpl : J ≠ ⊥)
    (hle : J ≤ idealInProof_23 z) :
    1 ≤ |(Algebra.norm ℚ z : ℝ)| * (Ideal.absNorm J : ℝ) * |(discr F : ℝ)| := by
  set I : FractionalIdeal (nonZeroDivisors (𝓞 F)) F :=
    (J : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) with hIdef
  have hI : I ≠ 0 := by
    rw [hIdef, ne_eq, FractionalIdeal.coeIdeal_eq_zero]
    exact hJImpl
  have ht : ∀ a ∈ I, Algebra.trace ℚ F (z * a) ∈ (algebraMap ℤ ℚ).range := by
    intro a ha
    obtain ⟨s, hs, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).1 ha
    obtain ⟨m, hm⟩ := (hle hs) 1
    refine ⟨m, ?_⟩
    rw [eq_intCast, ← hm]
    change Algebra.trace ℚ F ((s : F) * z * ((1 : 𝓞 F) : F)) = Algebra.trace ℚ F (z * (s : F))
    congr 1
    rw [show ((1 : 𝓞 F) : F) = 1 from rfl, mul_one, mul_comm]
  have hmem : z ∈ FractionalIdeal.dual ℤ ℚ I :=
    (FractionalIdeal.mem_dual hI).2 (by simpa [Algebra.traceForm_apply] using ht)
  have h1 : FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) z * I ≤
      FractionalIdeal.dual ℤ ℚ 1 :=
    (FractionalIdeal.le_dual_iff ℤ ℚ hI).1 (FractionalIdeal.spanSingleton_le_iff_mem.2 hmem)
  have hd := coeIdeal_differentIdeal ℤ ℚ F (𝓞 F)
  have hNeInProof : FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) ≠ 0 :=
    FractionalIdeal.dual_ne_zero ℤ ℚ one_ne_zero
  have hX : FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) z * I *
      ↑(differentIdeal ℤ (𝓞 F)) ≤ 1 := by
    calc _ ≤ FractionalIdeal.dual ℤ ℚ 1 * ↑(differentIdeal ℤ (𝓞 F)) := by gcongr
      _ = 1 := by rw [hd, mul_inv_cancel₀ hNeInProof]
  obtain ⟨P, hP⟩ := FractionalIdeal.le_one_iff_exists_coeIdeal.1 hX
  have hClosedBallMembership : FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) z * I *
      ↑(differentIdeal ℤ (𝓞 F)) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero ?_ hI) ?_
    · rwa [ne_eq, FractionalIdeal.spanSingleton_eq_zero_iff]
    · rw [hd]
      exact inv_ne_zero hNeInProof
  have hP0 : P ≠ ⊥ := by
    rintro rfl
    exact hClosedBallMembership (by rw [← hP]; simp)
  have h4 : (1 : ℚ) ≤ Ideal.absNorm P :=
    by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Ideal.absNorm_eq_zero_iff.not.2 hP0)
  rw [← FractionalIdeal.coeIdeal_absNorm (K := F), hP, map_mul, map_mul,
    FractionalIdeal.absNorm_span_singleton, hIdef, FractionalIdeal.coeIdeal_absNorm,
    FractionalIdeal.coeIdeal_absNorm, NumberField.absNorm_differentIdeal F (𝓞 F)] at h4
  have h5 : ((1 : ℚ) : ℝ) ≤ ((|Algebra.norm ℚ z| * (Ideal.absNorm J : ℚ) *
      ((discr F).natAbs : ℚ) : ℚ) : ℝ) := by exact_mod_cast h4
  simpa [Nat.cast_natAbs] using h5

def FlatCondition (R ε D : ℝ) (g y : F) : Prop := idealInProof_23 y ≠ ⊥ ∧
  Real.log (Ideal.absNorm (idealInProof_23 y)) +
    ∑ w : InfinitePlace F, w.mult * Real.posLog (R * w (g - y) / ε) ≤ finrank ℚ F * D

lemma existsIdealIdeal {g : F} {R ε D : ℝ} (h : IdealLogCondition g R ε D) :
    ∃ y, FlatCondition R ε D g y := by
  obtain ⟨y, I, hI, hmem, hle⟩ := h
  have toExtInProof_21 : I = idealInProof_23 y := Ideal.ext fun s => (hmem s).trans iffIdeal.symm
  subst toExtInProof_21
  exact ⟨y, hI, hle⟩

lemma xLeExp_8 (x : ℝ) : x ≤ Real.exp (Real.posLog x) := by
  rcases le_or_gt x 0 with hx | hx
  · exact hx.trans (Real.exp_pos _).le
  · calc x = Real.exp (Real.log x) := (Real.exp_log hx).symm
      _ ≤ Real.exp (Real.posLog x) := by
        rw [Real.exp_le_exp, Real.posLog_def]
        exact le_max_right _ _

lemma tLeExp {R ε t : ℝ} (hR : 0 < R) (hε : 0 < ε) :
    t ≤ ε / R * Real.exp (Real.posLog (R * t / ε)) := by
  have h := xLeExp_8 (R * t / ε)
  calc t = ε / R * (R * t / ε) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)

lemma subMulMapSubMap_2 {x y : F} (hx : TraceHouseCondition (id : 𝓞 F → 𝓞 F) x)
    (hy : TraceHouseCondition (id : 𝓞 F → 𝓞 F) y) : TraceHouseCondition (id : 𝓞 F → 𝓞 F) (x - y) := by
  intro i
  obtain ⟨m, hm⟩ := hx i
  obtain ⟨n, hn⟩ := hy i
  exact ⟨m - n, by rw [sub_mul, map_sub, hm, hn]; push_cast; ring⟩

lemma finrankBound_10 {D : ℝ} (hD : 2 * logInProof_4 F + 5 ≤ D) :
    0 ≤ cfInProof F ∧ 0 ≤ Real.log (3 * finrankExp F) ∧ 2 * cfInProof F + 5 ≤ D ∧
      2 * Real.log (3 * finrankExp F) + 5 ≤ D := by
  have h1 : 0 ≤ cfInProof F := by
    unfold cfInProof
    apply div_nonneg _ (Nat.cast_nonneg _)
    apply Real.log_nonneg
    have h := NumberField.discr_ne_zero F
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs h
  have h2 : 0 ≤ Real.log (3 * finrankExp F) := by
    apply Real.log_nonneg
    unfold finrankExp
    have hd : (1 : ℝ) ≤ finrank ℚ F := Nat.one_le_cast.mpr Module.finrank_pos
    have he : 1 ≤ Real.exp (cfInProof F) := Real.one_le_exp h1
    have hd2Impl : (1 : ℝ) ≤ (finrank ℚ F : ℝ) ^ 2 := one_le_pow₀ hd
    nlinarith [mul_le_mul hd2Impl he zero_le_one (by positivity)]
  have hds : logInProof_4 F = Real.log (3 * finrankExp F) + cfInProof F := rfl
  exact ⟨h1, h2, by linarith, by linarith⟩

lemma addIdentity_197 {D ε : ℝ} (hD : 2 * logInProof_4 F + 5 ≤ D) (hε : 0 < ε) (hSubMemPow : ε ≤ 1)
    {g₁ g₂ y₁ y₂ y₃ : F} (h₁ : FlatCondition (Real.exp (7 * D)) ε D g₁ y₁)
    (h₂ : FlatCondition (Real.exp (7 * D)) ε D g₂ y₂) (h₃ : FlatCondition (Real.exp (7 * D)) ε D (g₁ + g₂) y₃) :
    y₃ = y₁ + y₂ := by
  obtain ⟨hf₁, hf₂, hPowBound_73, hPowBound_75⟩ := finrankBound_10 hD
  obtain ⟨hI₁, hb₁⟩ := h₁
  obtain ⟨hI₂, hb₂⟩ := h₂
  obtain ⟨hI₃, hMulIdentity_15⟩ := h₃
  set R := Real.exp (7 * D) with hSubmoduleConditionEqMaxSubmodule
  have hR : 0 < R := Real.exp_pos _
  by_contra hNeInProof
  set z := y₃ - y₁ - y₂ with hz
  have hz0Impl : z ≠ 0 := fun h => hNeInProof (by rw [hz] at h; linear_combination h)
  have hJ0Impl : idealInProof_23 y₁ * idealInProof_23 y₂ * idealInProof_23 y₃ ≠ ⊥ := by
    rw [Ne, Ideal.mul_eq_bot, Ideal.mul_eq_bot]
    tauto
  have hle : idealInProof_23 y₁ * idealInProof_23 y₂ * idealInProof_23 y₃ ≤ idealInProof_23 z := by
    intro s hs
    have hUnionIdentity : s ∈ idealInProof_23 y₁ * idealInProof_23 y₂ :=
      Ideal.mul_le_left (I := idealInProof_23 y₁ * idealInProof_23 y₂) (J := idealInProof_23 y₃) hs
    have e1 : s ∈ idealInProof_23 y₁ := Ideal.mul_le_left (I := idealInProof_23 y₁) (J := idealInProof_23 y₂) hUnionIdentity
    have e2 : s ∈ idealInProof_23 y₂ := Ideal.mul_le_right (I := idealInProof_23 y₁) (J := idealInProof_23 y₂) hUnionIdentity
    have e3Impl : s ∈ idealInProof_23 y₃ :=
      Ideal.mul_le_right (I := idealInProof_23 y₁ * idealInProof_23 y₂) (J := idealInProof_23 y₃) hs
    rw [iffIdeal] at e1 e2 e3Impl ⊢
    rw [hz, mul_sub, mul_sub]
    exact subMulMapSubMap_2 (subMulMapSubMap_2 e3Impl e1) e2
  have hlowImpl := oneLeNorm_5 hz0Impl hJ0Impl hle
  have hd : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.mpr Module.finrank_pos
  have hmult : ∑ w : InfinitePlace F, (w.mult : ℝ) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have hw : ∀ w : InfinitePlace F, Real.log (w z) ≤ Real.log 3 + Real.log ε - 7 * D +
      (Real.posLog (R * w (g₁ - y₁) / ε) + Real.posLog (R * w (g₂ - y₂) / ε) +
        Real.posLog (R * w (g₁ + g₂ - y₃) / ε)) := by
    intro w
    have hwz : 0 < w z := InfinitePlace.pos_iff.mpr hz0Impl
    have e : z = (g₁ - y₁) + (g₂ - y₂) - (g₁ + g₂ - y₃) := by rw [hz]; ring
    have htriImpl : w z ≤ w (g₁ - y₁) + w (g₂ - y₂) + w (g₁ + g₂ - y₃) := by
      rw [← InfinitePlace.norm_embedding_eq w z, ← InfinitePlace.norm_embedding_eq w (g₁ - y₁),
        ← InfinitePlace.norm_embedding_eq w (g₂ - y₂),
        ← InfinitePlace.norm_embedding_eq w (g₁ + g₂ - y₃), e,
        map_sub w.embedding ((g₁ - y₁) + (g₂ - y₂)), map_add]
      exact (norm_sub_le _ _).trans (by gcongr; exact norm_add_le _ _)
    set p₁ := Real.posLog (R * w (g₁ - y₁) / ε)
    set p₂ := Real.posLog (R * w (g₂ - y₂) / ε)
    set p₃ := Real.posLog (R * w (g₁ + g₂ - y₃) / ε)
    have q₁ : 0 ≤ p₁ := Real.posLog_nonneg
    have q₂ : 0 ≤ p₂ := Real.posLog_nonneg
    have q₃ : 0 ≤ p₃ := Real.posLog_nonneg
    have k₁ : Real.exp p₁ ≤ Real.exp (p₁ + p₂ + p₃) := Real.exp_le_exp.mpr (by linarith)
    have k₂ : Real.exp p₂ ≤ Real.exp (p₁ + p₂ + p₃) := Real.exp_le_exp.mpr (by linarith)
    have k₃ : Real.exp p₃ ≤ Real.exp (p₁ + p₂ + p₃) := Real.exp_le_exp.mpr (by linarith)
    have hNNRealIdentity_7 : 0 ≤ ε / R := by positivity
    have hupImpl : w z ≤ 3 * (ε / R) * Real.exp (p₁ + p₂ + p₃) := by
      have a₁ := tLeExp (t := w (g₁ - y₁)) hR hε
      have a₂ := tLeExp (t := w (g₂ - y₂)) hR hε
      have a₃ := tLeExp (t := w (g₁ + g₂ - y₃)) hR hε
      have b₁ := mul_le_mul_of_nonneg_left k₁ hNNRealIdentity_7
      have b₂ := mul_le_mul_of_nonneg_left k₂ hNNRealIdentity_7
      have b₃ := mul_le_mul_of_nonneg_left k₃ hNNRealIdentity_7
      linarith
    calc Real.log (w z) ≤ Real.log (3 * (ε / R) * Real.exp (p₁ + p₂ + p₃)) :=
          Real.log_le_log hwz hupImpl
      _ = Real.log 3 + Real.log ε - 7 * D + (p₁ + p₂ + p₃) := by
          rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp,
            Real.log_mul (by norm_num) (by positivity), Real.log_div hε.ne' hR.ne', hSubmoduleConditionEqMaxSubmodule,
            Real.log_exp]
          ring
  have hnorm : Real.log |(Algebra.norm ℚ z : ℝ)| =
      ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w z) := by
    have hp : ∏ w : InfinitePlace F, w z ^ w.mult = |(Algebra.norm ℚ z : ℝ)| := by
      rw [InfinitePlace.prod_eq_abs_norm]
      push_cast
      rfl
    rw [← hp, Real.log_prod (fun w _ => pow_ne_zero _ (InfinitePlace.pos_iff.mpr hz0Impl).ne')]
    simp only [Real.log_pow]
  have hsum : ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w z) ≤
      (finrank ℚ F : ℝ) * (Real.log 3 + Real.log ε - 7 * D) +
        ((∑ w : InfinitePlace F, (w.mult : ℝ) * Real.posLog (R * w (g₁ - y₁) / ε)) +
        (∑ w : InfinitePlace F, (w.mult : ℝ) * Real.posLog (R * w (g₂ - y₂) / ε)) +
        (∑ w : InfinitePlace F, (w.mult : ℝ) * Real.posLog (R * w (g₁ + g₂ - y₃) / ε))) := by
    calc ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w z) ≤
        ∑ w : InfinitePlace F, (w.mult : ℝ) * (Real.log 3 + Real.log ε - 7 * D +
          (Real.posLog (R * w (g₁ - y₁) / ε) + Real.posLog (R * w (g₂ - y₂) / ε) +
            Real.posLog (R * w (g₁ + g₂ - y₃) / ε))) :=
          Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hw w) (Nat.cast_nonneg _)
      _ = _ := by
          simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hmult]
  have inlInr : ∀ I : Ideal (𝓞 F), I ≠ ⊥ → (0 : ℝ) < Ideal.absNorm I := fun I hI =>
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by rwa [Ne, Ideal.absNorm_eq_zero_iff]))
  have hLogIdentity_9 : Real.log (Ideal.absNorm (idealInProof_23 y₁ * idealInProof_23 y₂ * idealInProof_23 y₃)) =
      Real.log (Ideal.absNorm (idealInProof_23 y₁)) +
      Real.log (Ideal.absNorm (idealInProof_23 y₂)) + Real.log (Ideal.absNorm (idealInProof_23 y₃)) := by
    rw [map_mul, map_mul, Nat.cast_mul, Nat.cast_mul,
      Real.log_mul (mul_pos (inlInr _ hI₁) (inlInr _ hI₂)).ne' (inlInr _ hI₃).ne',
      Real.log_mul (inlInr _ hI₁).ne' (inlInr _ hI₂).ne']
  have hDiscrDistinct : (0 : ℝ) < |(discr F : ℝ)| :=
    abs_pos.mpr (Int.cast_ne_zero.mpr (NumberField.discr_ne_zero F))
  have hLogEqLogNonneg_3 : Real.log |(discr F : ℝ)| = (finrank ℚ F : ℝ) * cfInProof F := by
    unfold cfInProof
    field_simp
  have hz' : (0 : ℝ) < |(Algebra.norm ℚ z : ℝ)| := by
    apply abs_pos.mpr
    exact_mod_cast (Algebra.norm_ne_zero_iff.mpr hz0Impl)
  have hLogNonneg : 0 ≤ Real.log |(Algebra.norm ℚ z : ℝ)| +
      Real.log (Ideal.absNorm (idealInProof_23 y₁ * idealInProof_23 y₂ * idealInProof_23 y₃)) +
      Real.log |(discr F : ℝ)| := by
    rw [← Real.log_mul hz'.ne' (inlInr _ hJ0Impl).ne',
      ← Real.log_mul (mul_pos hz' (inlInr _ hJ0Impl)).ne' hDiscrDistinct.ne']
    exact Real.log_nonneg hlowImpl
  have realInProof_36 : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
    linarith
  have hLogBound_69 : Real.log ε ≤ 0 := Real.log_nonpos hε.le hSubMemPow
  have hK : Real.log 3 + Real.log ε - 7 * D + 3 * D + cfInProof F < 0 := by linarith
  have hFinrankLeFactorial := mul_neg_of_pos_of_neg hd hK
  have hexpImpl : (finrank ℚ F : ℝ) * (Real.log 3 + Real.log ε - 7 * D + 3 * D + cfInProof F) =
      (finrank ℚ F : ℝ) * (Real.log 3 + Real.log ε - 7 * D) + 3 * ((finrank ℚ F : ℝ) * D) +
        (finrank ℚ F : ℝ) * cfInProof F := by ring
  linarith

lemma powBoundInProof_514 (P Q : Ideal (𝓞 F)) (n : ℕ) : P ^ n ⊓ Q ^ n ≤ (P ⊓ Q) ^ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  by_cases hG : P ⊔ Q = ⊥
  · have hP : P = ⊥ := le_bot_iff.mp (hG ▸ le_sup_left)
    exact (inf_le_left.trans ((Ideal.pow_le_self hn.ne').trans (le_of_eq hP))).trans bot_le
  have hG0Impl : P ⊔ Q ≠ 0 := by rwa [Ideal.zero_eq_bot]
  obtain ⟨P', hP'⟩ := Ideal.dvd_iff_le.mpr (le_sup_left : P ≤ P ⊔ Q)
  obtain ⟨Q', hQ'⟩ := Ideal.dvd_iff_le.mpr (le_sup_right : Q ≤ P ⊔ Q)
  have hcop : P' ⊔ Q' = ⊤ := by
    have h1 : (P ⊔ Q) * (P' ⊔ Q') = (P ⊔ Q) * ⊤ := by
      rw [Ideal.mul_sup, ← hP', ← hQ', Ideal.mul_top]
    exact mul_left_cancel₀ hG0Impl h1
  have hX : P ^ n ⊓ Q ^ n ≤ (P ⊔ Q) ^ n := inf_le_left.trans (Ideal.pow_right_mono le_sup_left n)
  obtain ⟨C, hC⟩ := Ideal.dvd_iff_le.mpr hX
  have hPolynomialDvdG : (P ⊔ Q) ^ n ≠ 0 := pow_ne_zero _ hG0Impl
  have scaleInProof_5 : C ≤ P' ^ n := by
    have h2 : (P ⊔ Q) ^ n * P' ^ n ∣ (P ⊔ Q) ^ n * C := by
      rw [← hC, ← mul_pow, ← hP']
      exact Ideal.dvd_iff_le.mpr inf_le_left
    exact Ideal.dvd_iff_le.mp ((mul_dvd_mul_iff_left hPolynomialDvdG).mp h2)
  have placeInProof_29 : C ≤ Q' ^ n := by
    have h2 : (P ⊔ Q) ^ n * Q' ^ n ∣ (P ⊔ Q) ^ n * C := by
      rw [← hC, ← mul_pow, ← hQ']
      exact Ideal.dvd_iff_le.mpr inf_le_right
    exact Ideal.dvd_iff_le.mp ((mul_dvd_mul_iff_left hPolynomialDvdG).mp h2)
  have hPowEqBy_201 : C ≤ P' ^ n * Q' ^ n := by
    rw [Ideal.mul_eq_inf_of_isCoprime
      (Ideal.isCoprime_iff_sup_eq.mpr (Ideal.pow_sup_pow_eq_top hcop))]
    exact le_inf scaleInProof_5 placeInProof_29
  have hle : (P ⊔ Q) * P' * Q' ≤ P ⊓ Q := by
    refine le_inf ?_ ?_
    · rw [← hP']
      exact Ideal.mul_le_left
    · rw [mul_right_comm, ← hQ']
      exact Ideal.mul_le_left
  calc P ^ n ⊓ Q ^ n = (P ⊔ Q) ^ n * C := hC
    _ ≤ (P ⊔ Q) ^ n * (P' ^ n * Q' ^ n) := Ideal.mul_mono_right hPowEqBy_201
    _ = ((P ⊔ Q) * P' * Q') ^ n := by rw [mul_pow, mul_pow, mul_assoc]
    _ ≤ (P ⊓ Q) ^ n := Ideal.pow_right_mono hle n

lemma prodBound_15 {R ι : Type} [CommSemiring R] (s : Finset ι) (f g : ι → Ideal R)
    (h : ∀ i ∈ s, f i ≤ g i) : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact Ideal.mul_mono (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma powersetLeInf (s : Finset F) (y : F → F) (b : F) :
    ∏ t ∈ s.powerset, idealInProof_23 (b + ∑ g ∈ t, y g) ^ 2 ≤
      (s.inf fun g => idealInProof_23 (y g)) ^ (2 ^ s.card) := by
  classical
  induction s using Finset.induction_on generalizing b with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_powerset_insert ha, Finset.inf_insert, Finset.card_insert_of_notMem ha]
    have hinsImpl : ∀ t ∈ s.powerset, idealInProof_23 (b + ∑ g ∈ insert a t, y g) ^ 2 =
        idealInProof_23 ((b + y a) + ∑ g ∈ t, y g) ^ 2 := by
      intro t ht
      have hat : a ∉ t := fun h => ha (Finset.mem_powerset.mp ht h)
      rw [Finset.sum_insert hat, add_assoc]
    rw [Finset.prod_congr rfl hinsImpl]
    refine le_trans (le_inf ?_ ?_) (powBoundInProof_514 _ _ _)
    · rw [← Finset.prod_mul_distrib]
      have pairInProof_27 : ∀ t ∈ s.powerset, idealInProof_23 (b + ∑ g ∈ t, y g) ^ 2 *
          idealInProof_23 ((b + y a) + ∑ g ∈ t, y g) ^ 2 ≤ idealInProof_23 (y a) ^ 2 := by
        intro t _
        rw [← mul_pow]
        refine Ideal.pow_right_mono ?_ 2
        have h3 : (b + y a) + ∑ g ∈ t, y g = (b + ∑ g ∈ t, y g) + y a := by ring
        rw [h3]
        exact idealBound_20 _ _
      refine (prodBound_15 _ _ _ pairInProof_27).trans (le_of_eq ?_)
      rw [Finset.prod_const, Finset.card_powerset, ← pow_mul, pow_succ']
    · rw [pow_succ, mul_two, pow_add]
      exact Ideal.mul_mono (ih b) (ih (b + y a))

omit [NumberField F] in
lemma cardLePowerset (s : Finset F) (ζ : F → F) (b : F) (w : InfinitePlace F)
    {c : ℝ} (hc : 0 ≤ c) {g : F} (hg : g ∈ s) :
    2 ^ s.card * Real.posLog (c * w (ζ g) / 2) ≤
      2 * ∑ t ∈ s.powerset, Real.posLog (c * w (b + ∑ h ∈ t, ζ h)) := by
  classical
  have hg0 : g ∉ s.erase g := Finset.notMem_erase g s
  have hs : s = insert g (s.erase g) := (Finset.insert_erase hg).symm
  rw [hs, Finset.sum_powerset_insert hg0, Finset.card_insert_of_notMem hg0,
    ← Finset.sum_add_distrib]
  have key : ∀ t ∈ (s.erase g).powerset, Real.posLog (c * w (ζ g) / 2) ≤
      Real.posLog (c * w (b + ∑ h ∈ t, ζ h)) +
        Real.posLog (c * w (b + ∑ h ∈ insert g t, ζ h)) := by
    intro t ht
    have hgt : g ∉ t := fun h => hg0 (Finset.mem_powerset.1 ht h)
    rw [Finset.sum_insert hgt]
    set x := b + ∑ h ∈ t, ζ h with hx
    set x' := b + (ζ g + ∑ h ∈ t, ζ h) with hx'
    have heq : ζ g = x' + -x := by rw [hx, hx']; ring
    have htriImpl : w (ζ g) ≤ w x' + w x := by
      have h1 := w.1.add_le x' (-x)
      rw [AbsoluteValue.map_neg] at h1
      rw [heq]
      exact h1
    have hw0 : 0 ≤ w (ζ g) := by positivity
    have hl : -1 ≤ c * w (ζ g) / 2 := by
      have : 0 ≤ c * w (ζ g) / 2 := by positivity
      linarith
    have hp0 := Real.posLog_nonneg (x := c * w x)
    have hConstantCoeffEqZero_3 := Real.posLog_nonneg (x := c * w x')
    rcases le_total (w (ζ g) / 2) (w x) with h | h
    · have : c * w (ζ g) / 2 ≤ c * w x := by nlinarith
      have := Real.monotoneOn_posLog hl (by simp only [Set.mem_Ici]; linarith) this
      linarith
    · have h2 : w (ζ g) / 2 ≤ w x' := by linarith
      have : c * w (ζ g) / 2 ≤ c * w x' := by nlinarith
      have := Real.monotoneOn_posLog hl (by simp only [Set.mem_Ici]; linarith) this
      linarith
  have hsum := Finset.sum_le_sum key
  rw [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul] at hsum
  push_cast at hsum ⊢
  rw [pow_succ]
  nlinarith [Real.posLog_nonneg (x := c * w (ζ g) / 2)]

omit [NumberField F] in
lemma infNeBot (I : F → Ideal (𝓞 F)) (hI : ∀ g, I g ≠ ⊥) (t : Finset F) :
    t.inf I ≠ ⊥ := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert g t _ ih =>
    rw [Finset.inf_insert]
    intro h
    have hle : I g * t.inf I ≤ I g ⊓ t.inf I := Ideal.mul_le_inf
    rw [h, le_bot_iff, Ideal.mul_eq_bot] at hle
    rcases hle with h' | h'
    · exact hI g h'
    · exact ih h'

lemma idealBound_22 {A B : Ideal (𝓞 F)} (hB : B ≠ ⊥) (hle : B ≤ A) (hNeInProof : B ≠ A) :
    2 * Ideal.absNorm A ≤ Ideal.absNorm B := by
  obtain ⟨C, hC⟩ := Ideal.dvd_iff_le.2 hle
  have hCtop : C ≠ ⊤ := by
    rintro rfl
    exact hNeInProof (by rw [hC, Ideal.mul_top])
  have hC0Impl : C ≠ ⊥ := by
    rintro rfl
    exact hB (by rw [hC, Ideal.mul_bot])
  have h1 : Ideal.absNorm C ≠ 1 := fun h => hCtop (Ideal.absNorm_eq_one_iff.1 h)
  have h0 : Ideal.absNorm C ≠ 0 := fun h => hC0Impl (Ideal.absNorm_eq_zero_iff.1 h)
  have h2 : 2 ≤ Ideal.absNorm C := by omega
  rw [hC, map_mul, mul_comm 2]
  exact Nat.mul_le_mul_left _ h2

lemma cardLeInf (S : Set F) (I : F → Ideal (𝓞 F)) (hI : ∀ g, I g ≠ ⊥) (B : ℝ)
    (k : ℕ) (hk : B < 2 ^ k)
    (hbound : ∀ t : Finset F, (t : Set F) ⊆ S → t.card ≤ k → (Ideal.absNorm (t.inf I) : ℝ) ≤ B) :
    ∃ t : Finset F, (t : Set F) ⊆ S ∧ t.card ≤ k ∧ ∀ g ∈ S, t.inf I ≤ I g := by
  classical
  have step : ∀ j ≤ k, ∃ t : Finset F, (t : Set F) ⊆ S ∧ t.card ≤ j ∧
      (2 ^ j ≤ Ideal.absNorm (t.inf I) ∨ ∀ g ∈ S, t.inf I ≤ I g) := by
    intro j
    induction j with
    | zero => intro _; exact ⟨∅, by simp, by simp, Or.inl (by simp)⟩
    | succ j ih =>
      intro hj
      obtain ⟨t, htS, htc, ht⟩ := ih (by omega)
      by_cases hallImpl : ∀ g ∈ S, t.inf I ≤ I g
      · exact ⟨t, htS, by omega, Or.inr hallImpl⟩
      rcases ht with ht | ht
      · simp only [not_forall, exists_prop] at hallImpl
        obtain ⟨g, hgSImpl, hg⟩ := hallImpl
        refine ⟨insert g t, ?_, ?_, Or.inl ?_⟩
        · rw [Finset.coe_insert]
          exact Set.insert_subset hgSImpl htS
        · exact (Finset.card_insert_le g t).trans (by omega)
        · rw [Finset.inf_insert]
          have hB : I g ⊓ t.inf I ≠ ⊥ := by
            have := infNeBot I hI (insert g t)
            rwa [Finset.inf_insert] at this
          have hNeInProof : I g ⊓ t.inf I ≠ t.inf I := by
            intro h
            exact hg (h ▸ inf_le_left)
          have := idealBound_22 hB inf_le_right hNeInProof
          rw [pow_succ]
          omega
      · exact absurd ht hallImpl
  obtain ⟨t, htS, htc, ht⟩ := step k le_rfl
  refine ⟨t, htS, htc, ?_⟩
  rcases ht with ht | ht
  · have h1 := hbound t htS htc
    have h2 : ((2 : ℕ) ^ k : ℝ) ≤ (Ideal.absNorm (t.inf I) : ℝ) := by exact_mod_cast ht
    push_cast at h2
    linarith
  · exact ht

end Arithmetic.AllDegreesForm.LeDualIffMonotoneOnPosLogTheory
