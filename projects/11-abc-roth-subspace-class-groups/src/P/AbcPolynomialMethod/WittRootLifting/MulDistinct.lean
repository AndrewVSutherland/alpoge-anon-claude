import P.AbcPolynomialMethod.WittRootLifting.ArithmeticEffectiveFormCondition2
import P.EffectiveVojtaInequality.DegreeOneTransfer.LogPos2
import P.AbcPolynomialMethod.NumberFieldAbcTriples.CanonicalEmbeddingHouse

noncomputable section
namespace ExplicitBounds.EffectiveFormSteps

open Arithmetic Arithmetic.V
open NumberField Module _root_.AbcStatement Height Arithmetic.V.DegreeOneTransfer
open Fintype (card)
open Arithmetic.V.DegreeOneTransfer.SpanMulSpanPosLogApplyTheory Arithmetic.V.DegreeOneTransfer.BotMulMemSpanSingletonMulTheory Arithmetic.V.DegreeOneTransfer.HnGeCiSupConstTheory
  Arithmetic.V.DegreeOneTransfer.LogInvLogDivTheory
open AbcToolkit.AlgOfSizeQuotOfSizeCondition (NumberFieldIdealCondition_4 NumberFieldLogCondition_13)

private theorem mulLeMulMulNonnegLe {d k p c A twoInProof_12 H N hCardEqBy_16 twoInProof_11 twoInProof_10 cUImpl cg twoInProof countableMvPolynomial cF : ℝ}
    (hd0Impl : 0 ≤ d) (hk0Impl : 0 ≤ k) (hp0 : 0 ≤ p) (hc0 : 0 ≤ c) (hA0Impl : 0 ≤ A) (expInProof_149 : 1 ≤ H)
    (isIntegralInProof_187 : d ≤ H) (hkH : k ≤ H) (hPLeSqrt : p ≤ H) (hCLeH : c ≤ H) (hComputableGt_2 : A ≤ H) (hHBound_4 : |twoInProof_12| ≤ H)
    (hN : 1000 * H ^ 5 ≤ N) (hAddIdentity_25 : hCardEqBy_16 = d * c + d * k * c + 2 * d)
    (hAddIdentity_166 : twoInProof_11 = 6 * d + 4 * A * d + 2 * d * c + 2 * p)
    (hAddIdentity_135 : twoInProof_10 = d * p * c + p + twoInProof_11 + A * hCardEqBy_16 + d * c) (hcU : cUImpl = twoInProof_10 + 2 * d)
    (hcg : cg = d * twoInProof_10 + |twoInProof_12|) (hPowIdentity_49 : twoInProof = 2 * d ^ 2 + 2 * d + cg + (1 + p))
    (hcM : countableMvPolynomial = 2 * d ^ 2) (hcF : cF = 2 * d ^ 2 * (3 + 2 * A + A * p) + d) :
    hCardEqBy_16 ≤ N ∧ twoInProof_11 ≤ N ∧ cUImpl ≤ N ∧ cg ≤ N ∧ twoInProof ≤ N ∧ countableMvPolynomial ≤ N ∧ cF ≤ N := by
  subst hAddIdentity_25 hAddIdentity_166 hAddIdentity_135 hcU hcg hPowIdentity_49 hcM hcF
  have : H ≤ H ^ 5 := le_self_pow₀ expInProof_149 (by norm_num)
  have : H ^ 2 ≤ H ^ 5 := pow_le_pow_right₀ expInProof_149 (by norm_num)
  have : H ^ 3 ≤ H ^ 5 := pow_le_pow_right₀ expInProof_149 (by norm_num)
  have : H ^ 4 ≤ H ^ 5 := pow_le_pow_right₀ expInProof_149 (by norm_num)
  have hν : d * c + d * k * c + 2 * d ≤ H * H + H * H * H + 2 * H := by gcongr
  have hν' : 6 * d + 4 * A * d + 2 * d * c + 2 * p ≤ 6 * H + 4 * H * H + 2 * H * H + 2 * H := by
    gcongr
  have hValuationIdentityIdentity_2 : d * p * c + p + (6 * d + 4 * A * d + 2 * d * c + 2 * p) +
      A * (d * c + d * k * c + 2 * d) + d * c ≤ H * H * H + H +
      (6 * H + 4 * H * H + 2 * H * H + 2 * H) + H * (H * H + H * H * H + 2 * H) + H * H := by
    gcongr
  have hMulLeMulIdentity_18 := mul_le_mul isIntegralInProof_187 hValuationIdentityIdentity_2 (by positivity) (by positivity)
  have hF : d ^ 2 * (3 + 2 * A + A * p) ≤ H ^ 2 * (3 + 2 * H + H * H) := by gcongr
  have hd2Impl : d ^ 2 ≤ H ^ 2 := by gcongr
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

private theorem sumLeExp_9 {F φ : Type} [Field F] [Fintype φ] (v : InfinitePlace F)
    (a b : F) (c r : φ → F) {α β γ : ℝ} (ha : v a ≤ Real.exp α) (hb : Real.exp β ≤ v b)
    (hc : ∀ f, v (c f) ≤ Real.exp γ) (hr : ∀ f, v (r f) ≤ 1) :
    v (a / b - ∑ f, c f * r f) ≤ Real.exp (α - β) + card φ * Real.exp γ := by
  have hb0Impl : 0 < v b := (Real.exp_pos β).trans_le hb
  have hab : v (a / b) ≤ Real.exp (α - β) := by
    rw [map_div₀, Real.exp_sub, div_le_div_iff₀ hb0Impl (Real.exp_pos β)]
    exact mul_le_mul ha hb (Real.exp_pos β).le (Real.exp_pos α).le
  have hs : ∀ f, v (c f * r f) ≤ Real.exp γ := fun f => by
    rw [map_mul]; exact (mul_le_of_le_one_right (apply_nonneg _ _) (hr f)).trans (hc f)
  calc v (a / b - ∑ f, c f * r f) ≤ v (a / b) + ∑ f, v (c f * r f) := by
        rw [sub_eq_add_neg]
        refine (v.1.add_le _ _).trans (add_le_add le_rfl ?_)
        rw [AbsoluteValue.map_neg]; exact v.1.sum_le _ _
    _ ≤ Real.exp (α - β) + card φ * Real.exp γ := by
        gcongr
        calc ∑ f, v (c f * r f) ≤ ∑ _f : φ, Real.exp γ := Finset.sum_le_sum fun f _ => hs f
          _ = card φ * Real.exp γ := by simp

set_option maxHeartbeats 400000 in
theorem mulDistinct_2 (hP : NumberFieldIdealCondition_4) (hCD : NumberFieldLogCondition_13)
    {ζ φ : Type} [Fintype ζ] [Fintype φ] (d A N : ℕ) (C twoInProof_12 H : ℝ)
    (carrierInProof_35 : ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (x : 𝓞 F) (m : ℤ),
      m ≠ 0 → ∃ y : 𝓞 F, (m : 𝓞 F) ∣ x - y ∧ modularFormCard.varLocalHeight y ≤ Arithmetic.intLogHeight m + twoInProof_12 * modularFormCard.logDiscr F)
    (expInProof_149 : 1 ≤ H) (isIntegralInProof_187 : (d : ℝ) ≤ H) (cardInProof_140 : (card ζ : ℝ) ≤ H) (cardInProof_141 : (card φ : ℝ) ≤ H)
    (hComputableGt_2 : (A : ℝ) ≤ H) (hCLeH_2 : C ≤ H) (hHBound_4 : |twoInProof_12| ≤ H) (hN : 1000 * H ^ 5 ≤ N) :
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (J : ℝ) (z : φ → ζ → F) (β : φ → F) (a : InfinitePlace F → φ) (b : FinitePlace F → φ),
    modularFormCard.logDiscr F ≤ J → (∀ f i, ht (z f i) ≤ C * J) → (∀ f, β f ≠ 0 ∧ ht (β f) ≤ C * J) →
    (∀ (w : FinitePlace F) i, w (z (b w) i) ≤ 1) →
    (∀ (v : InfinitePlace F) i, v (z (a v) i) ≤ 1) →
    ∃ (n : φ → Bool → 𝓞 F) (w : φ → Bool → ζ → 𝓞 F) (y g : φ → 𝓞 F) (U M μ : 𝓞 F) (ν ν' : ℝ),
      (∀ f s, n f s ≠ 0 ∧ modularFormCard.varLocalHeight (n f s) ≤ ν ∧
        ∀ i, (w f s i : F) = n f s * z f i ∧ modularFormCard.varLocalHeight (w f s i) ≤ ν) ∧
      (∀ f, modularFormCard.varLocalHeight (y f) ≤ ν' ∧ modularFormCard.varLocalHeight (g f) ≤ N * J) ∧ ν ≤ N * J ∧ ν' ≤ N * J ∧ U ≠ 0 ∧
      modularFormCard.varLocalHeight U ≤ N * J ∧ M ≠ 0 ∧ modularFormCard.varLocalHeight M ≤ N * modularFormCard.logDiscr F ∧ modularFormCard.varLocalHeight μ ≤ N * J ∧
      ∑ f, (y f : F) * n f true ^ A / β f ≠ 0 ∧
      (M : F) * ∑ f, (y f : F) * n f true ^ A / β f =
        U * (∑ f, (g f : F) * n f false ^ A / β f + μ * ∑ f, (y f : F) * n f true ^ A / β f) ∧
      d * (ν' + A * ν) + infinitePlaceMult_2 β a b ≤ Arithmetic.intLogHeight (Algebra.norm ℤ U) + N * modularFormCard.logDiscr F := by
  classical
  obtain ⟨k, hk⟩ : ∃ x : ℝ, x = Fintype.card ζ := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ x : ℝ, x = Fintype.card φ := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ x : ℝ, x = max C 0 := ⟨_, rfl⟩
  obtain ⟨hCardEqBy_16, hAddIdentity_25⟩ : ∃ x : ℝ, x = d * c + d * k * c + 2 * d := ⟨_, rfl⟩
  obtain ⟨twoInProof_11, hAddIdentity_166⟩ : ∃ x : ℝ, x = 6 * d + 4 * A * d + 2 * d * c + 2 * p := ⟨_, rfl⟩
  obtain ⟨twoInProof_10, hAddIdentity_135⟩ : ∃ x : ℝ, x = d * p * c + p + twoInProof_11 + A * hCardEqBy_16 + d * c := ⟨_, rfl⟩
  obtain ⟨cUImpl, hcU⟩ : ∃ x : ℝ, x = twoInProof_10 + 2 * d := ⟨_, rfl⟩
  obtain ⟨cg, hcg⟩ : ∃ x : ℝ, x = d * twoInProof_10 + |twoInProof_12| := ⟨_, rfl⟩
  obtain ⟨twoInProof, hPowIdentity_49⟩ : ∃ x : ℝ, x = 2 * d ^ 2 + 2 * d + cg + (1 + p) := ⟨_, rfl⟩
  obtain ⟨countableMvPolynomial, hcM⟩ : ∃ x : ℝ, x = 2 * d ^ 2 := ⟨_, rfl⟩
  obtain ⟨cF, hcF⟩ : ∃ x : ℝ, x = 2 * d ^ 2 * (3 + 2 * A + A * p) + d := ⟨_, rfl⟩
  have hH0 : 0 ≤ H := by linarith
  obtain ⟨hByIdentity_111, hCastNonneg, hNUImpl, hUnivGtGood_2, hMulEqLeMulOfOneLeLeft_9, hNM, hNF⟩ := mulLeMulMulNonnegLe (Nat.cast_nonneg d)
    (by rw [hk]; positivity) (by rw [hp]; positivity) (by rw [hc]; exact le_max_right _ _)
    (Nat.cast_nonneg A) expInProof_149 isIntegralInProof_187 (hk ▸ cardInProof_140) (hp ▸ cardInProof_141) (by rw [hc]; exact max_le hCLeH_2 hH0) hComputableGt_2 hHBound_4
    hN hAddIdentity_25 hAddIdentity_166 hAddIdentity_135 hcU hcg hPowIdentity_49 hcM hcF
  clear expInProof_149 cardInProof_140 cardInProof_141 hComputableGt_2 hCLeH_2 hHBound_4 hN hH0
  intro F _ _ hd J z β a b hJImpl hz hβ hzb hza
  subst hd
  have hd1Impl : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have hDPos : (0 : ℝ) < finrank ℚ F := by linarith
  have hl1Impl : 1 ≤ modularFormCard.logDiscr F := oneLeArithmetic F
  have hJ1 : 1 ≤ J := hl1Impl.trans hJImpl
  have hJ0Impl : 0 ≤ J := by linarith
  have hc0 : 0 ≤ c := by rw [hc]; exact le_max_right _ _
  have hCc : C ≤ c := by rw [hc]; exact le_max_left _ _
  have hk0Impl : 0 ≤ k := by rw [hk]; positivity
  obtain ⟨v₀⟩ : Nonempty (InfinitePlace F) := inferInstance
  have : Nonempty φ := ⟨a v₀⟩
  have hp1 : 1 ≤ p := by rw [hp]; exact_mod_cast Fintype.card_pos
  have hA0Impl : (0 : ℝ) ≤ A := Nat.cast_nonneg A
  obtain ⟨δ, hδ⟩ : ∃ x : ℝ, x = 2 * finrank ℚ F * modularFormCard.logDiscr F := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ x : ℝ, x = finrank ℚ F * c * J := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ x : ℝ, x = B + finrank ℚ F * k * c * J := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ x : ℝ, x = 2 * δ + 2 * A * δ + 2 * B + Real.log (2 * Fintype.card φ) :=
    ⟨_, rfl⟩
  have hValueNonneg : 0 ≤ δ := by rw [hδ]; exact mul_nonneg (by positivity) (by linarith)
  have hFinrankEqBy_9 : δ ≤ 2 * finrank ℚ F * J := by
    rw [hδ]; exact mul_le_mul_of_nonneg_left hJImpl (by positivity)
  have hB0 : 0 ≤ B := by rw [hB]; exact mul_nonneg (mul_nonneg (by positivity) hc0) hJ0Impl
  have hTB : 0 ≤ T - B := by rw [hT]; ring_nf; positivity
  have hLogEqLogNonneg_76 : 0 ≤ Real.log (2 * Fintype.card φ) := Real.log_nonneg (by rw [← hp]; linarith)
  have hLogEqBy_145 : Real.log (2 * Fintype.card φ) ≤ 2 * p * J := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 * Fintype.card φ by rw [← hp]; linarith)
    rw [← hp] at h ⊢
    have := mul_le_mul_of_nonneg_left hJ1 (by linarith : (0 : ℝ) ≤ 2 * p)
    linarith
  have hY0Impl : 0 ≤ Y := by rw [hY]; positivity
  have hFinrankIdentity : ∀ x : F, ht x ≤ c * J →
      ∀ v : InfinitePlace F, v x ≤ Real.exp B ∧ v x⁻¹ ≤ Real.exp B :=
    fun x hx v => by
      have h1 : (finrank ℚ F : ℝ) * ht x ≤ B := by
        rw [hB, mul_assoc]; exact mul_le_mul_of_nonneg_left hx (by positivity)
      exact ⟨(expBound_73 v x).trans (Real.exp_le_exp.mpr h1),
        (expBound_47 v x).trans (Real.exp_le_exp.mpr h1)⟩
  have hCStrictBound : ∀ f, ht (β f) ≤ c * J := fun f => (hβ f).2.trans (mul_le_mul_of_nonneg_right hCc hJ0Impl)
  have hzcImpl : ∀ f i, ht (z f i) ≤ c * J := fun f i =>
    (hz f i).trans (mul_le_mul_of_nonneg_right hCc hJ0Impl)
  have hValuationDistinct_3 : ∀ (v : InfinitePlace F) f, v (β f) ≤ Real.exp B := fun v f => (hFinrankIdentity _ (hCStrictBound f) v).1
  have hExpIdentity_67 : ∀ (v : InfinitePlace F) f, v (β f)⁻¹ ≤ Real.exp B := fun v f => (hFinrankIdentity _ (hCStrictBound f) v).2
  have hValuationEqOne_3 : ∀ (v : InfinitePlace F) f i, v (z f i) ≤ Real.exp B := fun v f i =>
    (hFinrankIdentity _ (hzcImpl f i) v).1
  have hSumEqFinrank : ∀ f, ∑ i, ht (z f i) ≤ k * (c * J) := fun f => by
    calc ∑ i, ht (z f i) ≤ ∑ _i : ζ, c * J := Finset.sum_le_sum fun i _ => hzcImpl f i
      _ = k * (c * J) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hk]
  obtain ⟨E, houseInProof_13, hE0, hLogEqBy_93, hInrIdentity_7⟩ := hCD F φ (fun f => (β f)⁻¹)
  have hEF : (E : F) ≠ 0 := by exact_mod_cast hE0.ne'
  have hUnfoldIdentity_17 : ∀ x : F, ht x⁻¹ = ht x := fun x => by unfold ht; rw [logHeight₁_inv]
  have hLogIdentity_20 : Real.log E ≤ finrank ℚ F * (p * (c * J)) := by
    refine hLogEqBy_93.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    calc ∑ f, ht (β f)⁻¹ ≤ ∑ _f : φ, c * J :=
          Finset.sum_le_sum fun f _ => by rw [hUnfoldIdentity_17]; exact hCStrictBound f
      _ = p * (c * J) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hp]
  have hLogEqLogNatCastNonneg_9 : 0 ≤ Real.log E := Real.log_nonneg (by exact_mod_cast hE0)
  choose I hI0 idealIdentity_148 hIm using fun f => idealIdentity_18 hCD (z f)
  have hLogIdentity_203 : ∀ f, Real.log (Ideal.absNorm (I f)) ≤ finrank ℚ F * (finrank ℚ F * k * c * J) :=
    fun f => by
      calc _ ≤ (finrank ℚ F : ℝ) ^ 2 * ∑ i, ht (z f i) := idealIdentity_148 f
        _ ≤ (finrank ℚ F : ℝ) ^ 2 * (k * (c * J)) :=
            mul_le_mul_of_nonneg_left (hSumEqFinrank f) (by positivity)
        _ = _ := by ring
  have hIT : ∀ f, Real.log (Ideal.absNorm (I f)) / finrank ℚ F ≤ T - B := fun f => by
    rw [div_le_iff₀ hDPos, hT]; linarith [hLogIdentity_203 f]
  choose n' absNormInProof_8 hByIdentity_141 absNormInProof_4 using fun f => uNeInfinitePlace_2 hP (I f) (hI0 f)
    (fun _ => Real.log (Ideal.absNorm (I f)) / finrank ℚ F)
    (le_of_eq (by rw [infinitePlaceEqFinrank_2]; field_simp))
  choose m hm0 hm hmN using fun f => hIm f (n' f) (absNormInProof_8 f)
  choose n hnI hn0Impl hnb using fun f => uNeInfinitePlace_2 hP (I f) (hI0 f)
    (fun v => if a v = f then T else T - B) (by
      calc Real.log (Ideal.absNorm (I f)) ≤ finrank ℚ F * (finrank ℚ F * k * c * J) := hLogIdentity_203 f
        _ = ∑ v : InfinitePlace F, (v.mult : ℝ) * (T - B) := by rw [infinitePlaceEqFinrank_2, hT]; ring
        _ ≤ ∑ v : InfinitePlace F, (v.mult : ℝ) * (if a v = f then T else T - B) :=
          Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (by split_ifs <;> linarith)
            (Nat.cast_nonneg _))
  choose mt hSubNeNormPosIff hmt absNormInProof_6 using fun f => hIm f (n f) (hnI f)
  choose y hyI hy0 hyb using fun f => uNeInfinitePlace_2 hP (⊤ : Ideal (𝓞 F)) top_ne_bot
    (fun v => if a v = f then Y else 0) (by
      rw [Ideal.absNorm_top, Nat.cast_one, Real.log_one]
      exact Finset.sum_nonneg fun v _ => mul_nonneg (Nat.cast_nonneg _) (by split_ifs <;> linarith))
  have hExpIdentity_28 : ∀ v : InfinitePlace F, Real.exp (T - δ) ≤ v (n (a v) : F) := fun v => by
    have h := (hnb (a v) v).1; rw [← hδ] at h; simpa using h
  have hExpIdentity_40 : ∀ (v : InfinitePlace F) f, v (n f : F) ≤ Real.exp (T + δ) := fun v f => by
    have h := (hnb f v).2; rw [← hδ] at h
    refine h.trans (Real.exp_le_exp.mpr ?_)
    split_ifs <;> linarith
  have hExpIdentity_24 : ∀ (v : InfinitePlace F) f, a v ≠ f → v (n f : F) ≤ Real.exp (T - B + δ) :=
      fun v f hf => by
    have h := (hnb f v).2; rw [← hδ] at h; simpa [hf] using h
  have hSumBound_4 : ∀ v : InfinitePlace F, Real.exp (Y - δ) ≤ v (y (a v) : F) := fun v => by
    have h := (hyb (a v) v).1; rw [← hδ] at h; simpa using h
  have hExpIdentity_63 : ∀ (v : InfinitePlace F) f, v (y f : F) ≤ Real.exp (Y + δ) := fun v f => by
    have h := (hyb f v).2; rw [← hδ] at h
    refine h.trans (Real.exp_le_exp.mpr ?_)
    split_ifs <;> linarith
  have hFinSuccEquivEqBy : ∀ (v : InfinitePlace F) f, f ≠ a v → v (y f : F) ≤ Real.exp δ := fun v f hf => by
    have h := (hyb f v).2; rw [← hδ] at h; simpa [Ne.symm hf] using h
  have hExpIdentity_52 : ∀ (v : InfinitePlace F) f, v (n' f : F) ≤ Real.exp (T - B + δ) := fun v f => by
    have h := (absNormInProof_4 f v).2; rw [← hδ] at h
    refine h.trans (Real.exp_le_exp.mpr ?_)
    linarith [hIT f]
  obtain ⟨Θ, hΘ⟩ : ∃ x : F, x = ∑ f, (y f : F) * (n f : F) ^ A / β f := ⟨_, rfl⟩
  have hValuePos_47 : ∀ v : InfinitePlace F, 0 < v Θ ∧
      Y - δ + A * (T - δ) - Real.log 2 ≤ Real.log (v Θ) + Real.log (v (β (a v))) := fun v => by
    rw [hΘ]
    exact logPos_17 A (fun f => (y f : F)) (fun f => (n f : F)) β v (a v) Y T δ B
      (fun f => (hβ f).1)
      (hSumBound_4 v) (hExpIdentity_28 v) (fun f hf => hFinSuccEquivEqBy v f hf) (hExpIdentity_40 v) (fun f => hValuationDistinct_3 v f)
      (fun f => hExpIdentity_67 v f) hY
  have hFrameIdentity_4 : Θ ≠ 0 := fun h => by
    have h1 := (hValuePos_47 v₀).1; rw [h, map_zero] at h1; exact lt_irrefl _ h1
  have hp0 : (0 : ℝ) < p := by linarith
  have hInfinitePlace_13 : ∀ v : InfinitePlace F,
      v Θ ≤ Real.exp (Real.log p + (Y + δ) + A * (T + δ) + B) := fun v => by
    rw [hΘ]
    calc v (∑ f, (y f : F) * (n f : F) ^ A / β f) ≤ ∑ f, v ((y f : F) * (n f : F) ^ A / β f) :=
          v.1.sum_le _ _
      _ ≤ ∑ _f : φ, Real.exp (Y + δ) * Real.exp (T + δ) ^ A * Real.exp B :=
          Finset.sum_le_sum fun f _ => by
          rw [map_div₀, map_mul, map_pow, div_eq_mul_inv, ← map_inv₀]
          exact mul_le_mul (mul_le_mul (hExpIdentity_63 v f) (pow_le_pow_left₀ (apply_nonneg _ _) (hExpIdentity_40 v f) A)
            (pow_nonneg (apply_nonneg _ _) _) (Real.exp_pos _).le) (hExpIdentity_67 v f) (apply_nonneg _ _)
            (by positivity)
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hp]
          simp only [Real.exp_add, Real.exp_log hp0, Real.exp_nat_mul]
          ring
  have hInfinitePlace_9 : ∀ v : InfinitePlace F,
      Real.exp (Y - δ + A * (T - δ) - Real.log 2 - B) ≤ v Θ := fun v => by
    have h := (hValuePos_47 v).2
    have h2 : Real.log (v (β (a v))) ≤ B := by
      rw [Real.log_le_iff_le_exp (InfinitePlace.pos_iff.mpr (hβ (a v)).1)]; exact hValuationDistinct_3 v (a v)
    rw [← Real.exp_log (hValuePos_47 v).1]
    exact Real.exp_le_exp.mpr (by linarith)
  have hMulIdentity_203 : ∀ f, (houseInProof_13 f : F) = E * (β f)⁻¹ := fun f => (hInrIdentity_7 f).1
  obtain ⟨L₀, hnGe⟩ : ∃ x : 𝓞 F, x = ∑ f, y f * n f ^ A * houseInProof_13 f := ⟨_, rfl⟩
  have hMulIdentity_121 : (L₀ : F) = E * Θ := by
    rw [hnGe, hΘ, Finset.mul_sum]; push_cast
    refine Finset.sum_congr rfl fun f _ => ?_
    linear_combination (y f : F) * (n f : F) ^ A * hMulIdentity_203 f
  obtain ⟨KInProof, frInProof_2⟩ : ∃ x : φ → 𝓞 F, x = fun f => n' f ^ A * houseInProof_13 f := ⟨_, rfl⟩
  have hPowIdentity_370 : ∀ f, (KInProof f : F) = E * (n' f : F) ^ A / β f := fun f => by
    rw [frInProof_2]; push_cast
    linear_combination (n' f : F) ^ A * hMulIdentity_203 f
  have hMulNeZeroDistinct_7 : (L₀ : F) ≠ 0 := by rw [hMulIdentity_121]; exact mul_ne_zero hEF hFrameIdentity_4
  have hValueNonneg_87 : L₀ ≠ 0 := fun h => hMulNeZeroDistinct_7 (by rw [h]; simp)
  obtain ⟨mvPolynomialEqDet, hLogEqLogNonneg_43, hIdealIdentity_99, hIdealIdentity_98⟩ := idealIdentity_21 L₀ KInProof hValueNonneg_87
  have hIdealEqBy_16 : (1 : ℝ) ≤ Ideal.absNorm mvPolynomialEqDet := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact hLogEqLogNonneg_43)
  obtain ⟨nInProof_4, htU⟩ : ∃ x : ℝ, x = Real.log (Ideal.absNorm mvPolynomialEqDet) / finrank ℚ F := ⟨_, rfl⟩
  have hFinrankEqLog : (finrank ℚ F : ℝ) * nInProof_4 = Real.log (Ideal.absNorm mvPolynomialEqDet) := by rw [htU]; field_simp
  have hDivNonnegIdentity_3 : 0 ≤ nInProof_4 := by rw [htU]; exact div_nonneg (Real.log_nonneg hIdealEqBy_16) hDPos.le
  obtain ⟨U, hAbsNorm_8, hU0Impl, hUbImpl⟩ := uNeInfinitePlace_2 hP mvPolynomialEqDet hLogEqLogNonneg_43 (fun _ => nInProof_4)
    (le_of_eq (by rw [infinitePlaceEqFinrank_2, hFinrankEqLog]))
  obtain ⟨M, g, μ, hM0Impl, hMN, hrel⟩ := hIdealIdentity_98 U hAbsNorm_8 hU0Impl
  have hNormEqBy_11 : ∀ v : InfinitePlace F, v (U : F) ≤ Real.exp (nInProof_4 + δ) := fun v => by
    have h := (hUbImpl v).2; rw [← hδ] at h; exact h
  have hExpIdentity_12 : ∀ v : InfinitePlace F, Real.exp (nInProof_4 - δ) ≤ v (U : F) := fun v => by
    have h := (hUbImpl v).1; rw [← hδ] at h; exact h
  have independentInProof_3 : (U : F) ≠ 0 := by exact_mod_cast hU0Impl
  have hInfinitePlaceIdentity_2 : ∀ v : InfinitePlace F, 0 < v (U : F) := fun v => InfinitePlace.pos_iff.mpr independentInProof_3
  have hAbsNorm_2 := normEqInfinitePlace_2 hU0Impl
  have hLogEqBy_180 : Real.log (Ideal.absNorm mvPolynomialEqDet) - finrank ℚ F * δ ≤ Arithmetic.intLogHeight (Algebra.norm ℤ U) := by
    rw [hAbsNorm_2]
    calc Real.log (Ideal.absNorm mvPolynomialEqDet) - finrank ℚ F * δ =
          ∑ v : InfinitePlace F, (v.mult : ℝ) * (nInProof_4 - δ) := by
          rw [infinitePlaceEqFinrank_2, mul_sub, hFinrankEqLog]
      _ ≤ _ := Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left
          ((Real.le_log_iff_exp_le (hInfinitePlaceIdentity_2 v)).mpr (hExpIdentity_12 v)) (Nat.cast_nonneg _)
  have hNormEqBy_16 : Arithmetic.intLogHeight (Algebra.norm ℤ U) ≤ Real.log (Ideal.absNorm mvPolynomialEqDet) + finrank ℚ F * δ := by
    rw [hAbsNorm_2]
    calc _ ≤ ∑ v : InfinitePlace F, (v.mult : ℝ) * (nInProof_4 + δ) := Finset.sum_le_sum fun v _ =>
          mul_le_mul_of_nonneg_left ((Real.log_le_iff_le_exp (hInfinitePlaceIdentity_2 v)).mpr (hNormEqBy_11 v))
            (Nat.cast_nonneg _)
      _ = _ := by rw [infinitePlaceEqFinrank_2, mul_add, hFinrankEqLog]
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM0Impl
  have hLogIdentity_195 : ∀ q : ℕ, 0 < q → Arithmetic.intLogHeight (q : ℤ) = Real.log q := fun q hq => by
    unfold Arithmetic.intLogHeight
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _), max_eq_right (by exact_mod_cast hq)]
  have hMeasureLeAdd : Real.log M ≤ finrank ℚ F * δ := by
    have h1 : Real.log M + Real.log (Ideal.absNorm mvPolynomialEqDet) = Arithmetic.intLogHeight (Algebra.norm ℤ U) := by
      rw [← Real.log_mul (by linarith) (by linarith), ← logEqNorm hU0Impl]
      congr 1; exact_mod_cast hMN
    linarith
  have hLogIdentity_56 : modularFormCard.varLocalHeight (M : 𝓞 F) = Real.log M := by
    rw [← Int.cast_natCast, arithmeticEqLog, hLogIdentity_195 M hM0Impl]
  obtain ⟨m', hm'⟩ : ∃ x : ℤ, x = (Ideal.absNorm (Ideal.span {L₀}) : ℤ) := ⟨_, rfl⟩
  have hIdealDistinct_7 : Ideal.absNorm (Ideal.span {L₀}) ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot]; exact hValueNonneg_87
  have hPderivIdentity : m' ≠ 0 := by rw [hm']; exact_mod_cast hIdealDistinct_7
  choose g' absNormInProof_5 absNormInProof_7 using fun f => carrierInProof_35 F rfl (g f) m' hPderivIdentity
  choose kkImpl hkkImpl using absNormInProof_5
  obtain ⟨algebraMapInProof, hAlgebraMapLeT⟩ : L₀ ∣ (m' : 𝓞 F) := by
    rw [hm', Int.cast_natCast]; exact Ideal.mem_span_singleton.mp (Ideal.absNorm_mem _)
  obtain ⟨μ', hμ'⟩ : ∃ x : 𝓞 F, x = μ + algebraMapInProof * ∑ f, kkImpl f * KInProof f := ⟨_, rfl⟩
  have hEvalIdentity_2 : (M : 𝓞 F) * L₀ = U * (∑ f, g' f * KInProof f + μ' * L₀) := by
    have hsum : ∑ f, g f * KInProof f = ∑ f, g' f * KInProof f + (m' : 𝓞 F) * ∑ f, kkImpl f * KInProof f := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun f _ => ?_
      linear_combination KInProof f * hkkImpl f
    rw [hμ']
    linear_combination hrel + U * hsum + U * (∑ f, kkImpl f * KInProof f) * hAlgebraMapLeT
  have hAevalIdentity_32 : (M : F) * L₀ = U * (∑ f, (g' f : F) * KInProof f + μ' * L₀) := by exact_mod_cast hEvalIdentity_2
  have hLogEqLogNonneg_2 : Real.log p ≤ p * J := by
    have h := Real.log_le_sub_one_of_pos hp0
    have := mul_le_mul_of_nonneg_left hJ1 hp0.le
    linarith
  have realInProof_32 : 0 ≤ T + δ := by linarith
  have hPairIdentityIdentity : 0 ≤ Y + δ := by linarith
  have hFinrankEqMulLeMulOfNonnegLeft : (A : ℝ) * δ ≤ A * (2 * finrank ℚ F * J) := mul_le_mul_of_nonneg_left hFinrankEqBy_9 hA0Impl
  have hAddIdentity_86 : T + δ ≤ hCardEqBy_16 * J := by rw [hAddIdentity_25, hT, hB]; linarith [hFinrankEqBy_9]
  have hAddIdentity_112 : Y + δ ≤ twoInProof_11 * J := by rw [hAddIdentity_166, hY, hB]; linarith [hFinrankEqBy_9, hFinrankEqMulLeMulOfNonnegLeft, hLogEqBy_145]
  obtain ⟨valueNeZero_21, hLamNonneg_2⟩ :
      ∃ x : ℝ, x = Real.log E + (Real.log p + (Y + δ) + A * (T + δ) + B) := ⟨_, rfl⟩
  have hMulEqBy_70 : valueNeZero_21 ≤ twoInProof_10 * J := by
    have h1 : (A : ℝ) * (T + δ) ≤ A * (hCardEqBy_16 * J) := mul_le_mul_of_nonneg_left hAddIdentity_86 hA0Impl
    rw [hLamNonneg_2, hAddIdentity_135]; linarith [hLogIdentity_20, hLogEqLogNonneg_2, hAddIdentity_112, h1, hB]
  have hByIdentity_317 : 0 ≤ valueNeZero_21 := by
    have := mul_nonneg hA0Impl realInProof_32; rw [hLamNonneg_2]; linarith [Real.log_nonneg hp1]
  have hVolumeBound : ∀ v : InfinitePlace F, v (E : F) ≤ Real.exp (Real.log E) := fun v => by
    have h := expBound_36 v ((E : ℤ) : 𝓞 F)
    rw [arithmeticEqLog, hLogIdentity_195 E hE0] at h
    simpa using h
  have hAbsNorm_3 : modularFormCard.varLocalHeight L₀ ≤ valueNeZero_21 := lBound_7 L₀ hByIdentity_317 fun v => by
    rw [hMulIdentity_121, map_mul, hLamNonneg_2, Real.exp_add]
    exact mul_le_mul (hVolumeBound v) (hInfinitePlace_13 v) (apply_nonneg _ _) (Real.exp_pos _).le
  have hLogEqBy_174 : Real.log (Ideal.absNorm (Ideal.span {L₀})) ≤ finrank ℚ F * valueNeZero_21 := by
    rw [logEqNorm hValueNonneg_87]
    exact (normLeFinrank L₀).trans (mul_le_mul_of_nonneg_left hAbsNorm_3 hDPos.le)
  have hByIdentity_155 : nInProof_4 ≤ valueNeZero_21 := by
    have h1 : Ideal.absNorm mvPolynomialEqDet ≤ Ideal.absNorm (Ideal.span {L₀}) :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero hIdealDistinct_7)
        ⟨Ideal.absNorm (Ideal.span (Set.range fun o : Option φ => Option.elim o L₀ KInProof)),
          by rw [← hIdealIdentity_99, mul_comm]⟩
    have h2 : Real.log (Ideal.absNorm mvPolynomialEqDet) ≤ Real.log (Ideal.absNorm (Ideal.span {L₀})) :=
      Real.log_le_log (by linarith) (by exact_mod_cast h1)
    rw [htU, div_le_iff₀ hDPos]; linarith
  have hLogIdentity_25 : modularFormCard.varLocalHeight U ≤ cUImpl * J := by
    have h := lBound_7 U (by linarith : 0 ≤ valueNeZero_21 + δ) fun v =>
      (hNormEqBy_11 v).trans (Real.exp_le_exp.mpr (by linarith))
    rw [hcU]; linarith [hMulEqBy_70, hFinrankEqBy_9]
  have hLogIdentity_192 : Arithmetic.intLogHeight m' = Real.log (Ideal.absNorm (Ideal.span {L₀})) := by
    rw [hm']; exact hLogIdentity_195 _ (Nat.pos_of_ne_zero hIdealDistinct_7)
  have hMulIdentity_109 : ∀ f, modularFormCard.varLocalHeight (g' f) ≤ cg * J := fun f => by
    have h1 := absNormInProof_7 f
    have h2 : twoInProof_12 * modularFormCard.logDiscr F ≤ |twoInProof_12| * J :=
      (mul_le_mul_of_nonneg_right (le_abs_self twoInProof_12) (by linarith)).trans
      (mul_le_mul_of_nonneg_left hJImpl (abs_nonneg _))
    have h3 : (finrank ℚ F : ℝ) * valueNeZero_21 ≤ finrank ℚ F * (twoInProof_10 * J) :=
      mul_le_mul_of_nonneg_left hMulEqBy_70 hDPos.le
    rw [hLogIdentity_192] at h1; rw [hcg]; linarith [hLogEqBy_174]
  have hCgNeMapZero : 0 ≤ cg * J := (valueNonneg_133 (g' (a v₀))).trans (hMulIdentity_109 (a v₀))
  have infinitePlaceInProof_41 : ∀ (v : InfinitePlace F) f, v ((KInProof f : F) / L₀) ≤ 1 := fun v f => by
    have hAevalEqMultiset := (hβ f).1
    rw [hPowIdentity_370, hMulIdentity_121]
    have e : E * (n' f : F) ^ A / β f / (E * Θ) = (n' f : F) ^ A * (β f)⁻¹ * Θ⁻¹ := by field_simp
    rw [e, map_mul, map_mul, map_pow, map_inv₀, map_inv₀]
    have h1 : v (n' f : F) ^ A ≤ Real.exp (A * (T - B + δ)) := by
      rw [Real.exp_nat_mul]; exact pow_le_pow_left₀ (apply_nonneg _ _) (hExpIdentity_52 v f) A
    have h2 : (v (β f))⁻¹ ≤ Real.exp B := by rw [← map_inv₀]; exact hExpIdentity_67 v f
    have h3 : (v Θ)⁻¹ ≤ Real.exp (-(Y - δ + A * (T - δ) - Real.log 2 - B)) := by
      rw [Real.exp_neg]; exact inv_anti₀ (Real.exp_pos _) (hInfinitePlace_9 v)
    have h4 : A * (T - B + δ) + B + -(Y - δ + A * (T - δ) - Real.log 2 - B) ≤ 0 := by
      have hl2Impl : Real.log 2 ≤ Real.log (2 * Fintype.card φ) :=
        Real.log_le_log two_pos (by rw [← hp]; linarith)
      have hAB : 0 ≤ (A : ℝ) * B := mul_nonneg hA0Impl hB0
      rw [hY]; linarith
    calc v (n' f : F) ^ A * (v (β f))⁻¹ * (v Θ)⁻¹ ≤
          Real.exp (A * (T - B + δ)) * Real.exp B *
            Real.exp (-(Y - δ + A * (T - δ) - Real.log 2 - B)) := by
          gcongr
      _ = Real.exp (A * (T - B + δ) + B + -(Y - δ + A * (T - δ) - Real.log 2 - B)) := by
          rw [Real.exp_add, Real.exp_add]
      _ ≤ 1 := by rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr h4
  have hPolynomialIdentity_18 : (μ' : F) = (M : F) / U - ∑ f, (g' f : F) * ((KInProof f : F) / L₀) := by
    have e : ∑ f, (g' f : F) * ((KInProof f : F) / L₀) = (∑ f, (g' f : F) * KInProof f) / L₀ := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun f _ => (mul_div_assoc _ _ _).symm
    rw [e]; field_simp; linear_combination -hAevalIdentity_32
  have hExpIdentity_5 : ∀ v : InfinitePlace F, v (M : F) ≤ Real.exp (finrank ℚ F * δ) := fun v => by
    have h := expBound_36 v (M : 𝓞 F)
    rw [hLogIdentity_56] at h
    have h' : v (M : F) ≤ Real.exp (Real.log M) := by simpa using h
    exact h'.trans (Real.exp_le_exp.mpr hMeasureLeAdd)
  have hFinrankIdentity_37 : (2 * (finrank ℚ F : ℝ) ^ 2 + 2 * finrank ℚ F) * J + cg * J + (1 + p) * J =
      twoInProof * J := by
    rw [hPowIdentity_49]; ring
  have hExpIdentity_74 : ∀ v : InfinitePlace F, v (μ' : F) ≤ Real.exp (twoInProof * J) := fun v => by
    obtain ⟨Q, hQ⟩ : ∃ x : ℝ, x = (2 * (finrank ℚ F : ℝ) ^ 2 + 2 * finrank ℚ F) * J := ⟨_, rfl⟩
    have hAevalGtElim : 0 ≤ Q := by rw [hQ]; positivity
    have hNatDegreeBound_3 : (finrank ℚ F : ℝ) * δ - (nInProof_4 - δ) ≤ Q := by
      have := mul_le_mul_of_nonneg_left hFinrankEqBy_9 hDPos.le; rw [hQ]; linarith
    have hp' : 1 + p ≤ Real.exp ((1 + p) * J) :=
      (by linarith [Real.add_one_le_exp p] : 1 + p ≤ Real.exp p).trans (Real.exp_le_exp.mpr (by
        have := mul_le_mul_of_nonneg_left hJ1 (by linarith : (0 : ℝ) ≤ 1 + p); linarith))
    have e1 : Real.exp (finrank ℚ F * δ - (nInProof_4 - δ)) ≤ Real.exp (Q + cg * J) :=
      Real.exp_le_exp.mpr (by linarith)
    have e2 := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith : cg * J ≤ Q + cg * J))
      hp0.le
    calc v (μ' : F) ≤ Real.exp (finrank ℚ F * δ - (nInProof_4 - δ)) + p * Real.exp (cg * J) := by
          rw [hPolynomialIdentity_18, hp]
          exact sumLeExp_9 v _ _ _ _ (hExpIdentity_5 v) (hExpIdentity_12 v)
            (fun f => (expBound_36 v (g' f)).trans (Real.exp_le_exp.mpr (hMulIdentity_109 f))) (infinitePlaceInProof_41 v)
      _ ≤ (1 + p) * Real.exp (Q + cg * J) := by linarith
      _ ≤ Real.exp ((1 + p) * J) * Real.exp (Q + cg * J) :=
          mul_le_mul_of_nonneg_right hp' (Real.exp_pos _).le
      _ = Real.exp (twoInProof * J) := by rw [← Real.exp_add, ← hFinrankIdentity_37, hQ]; congr 1; ring
  have hMulEqBy_87 : 0 ≤ twoInProof * J := by
    rw [← hFinrankIdentity_37]
    have : 0 ≤ (2 * (finrank ℚ F : ℝ) ^ 2 + 2 * finrank ℚ F) * J := by positivity
    have := mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + p) hJ0Impl
    linarith
  have hLogBound_54 : ∀ f, Real.log (Ideal.absNorm (Ideal.span (Set.range (m f)))) ≤
      finrank ℚ F * δ := fun f => by
    have hAbsNorm_4 : (n' f : F) ≠ 0 := by exact_mod_cast hByIdentity_141 f
    have hNsImpl : Ideal.absNorm (Ideal.span {n' f}) ≠ 0 := by
      rw [Ne, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot]; exact hByIdentity_141 f
    have hMatrixBound_9 : Ideal.absNorm (Ideal.span (Set.range (m f))) ≠ 0 := fun h =>
      hNsImpl (by rw [← hmN f, h, zero_mul])
    have hIdealEqPosOfNeZero_2 : Ideal.absNorm (I f) ≠ 0 := by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact hI0 f
    have h1 : Real.log (Ideal.absNorm (Ideal.span (Set.range (m f)))) +
        Real.log (Ideal.absNorm (I f)) =
        Arithmetic.intLogHeight (Algebra.norm ℤ (n' f)) := by
      rw [← Real.log_mul (by exact_mod_cast hMatrixBound_9) (by exact_mod_cast hIdealEqPosOfNeZero_2),
        ← logEqNorm (hByIdentity_141 f)]
      congr 1; exact_mod_cast hmN f
    have h2 : Arithmetic.intLogHeight (Algebra.norm ℤ (n' f)) ≤
        Real.log (Ideal.absNorm (I f)) + finrank ℚ F * δ := by
      rw [normEqInfinitePlace_2 (hByIdentity_141 f)]
      calc _ ≤ ∑ v : InfinitePlace F,
            (v.mult : ℝ) * (Real.log (Ideal.absNorm (I f)) / finrank ℚ F + δ) :=
            Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left
              ((Real.log_le_iff_le_exp (InfinitePlace.pos_iff.mpr hAbsNorm_4)).mpr
                (by have h := (absNormInProof_4 f v).2; rw [← hδ] at h; exact h)) (Nat.cast_nonneg _)
        _ = _ := by rw [infinitePlaceEqFinrank_2, mul_add]; congr 1; field_simp
    linarith
  have hfin := infinitePlaceLeLog_2 A z β a b hzb (fun f => (hβ f).1) Θ E hFrameIdentity_4 hEF n' hByIdentity_141 m hm0 hm
    L₀ KInProof hMulIdentity_121 hPowIdentity_370 mvPolynomialEqDet hIdealIdentity_99
  have hinf : (finrank ℚ F : ℝ) * (Y - δ + A * (T - δ) - Real.log 2) ≤
      ∑ v : InfinitePlace F, (v.mult : ℝ) * (Real.log (v Θ) + Real.log (v (β (a v)))) := by
    rw [← infinitePlaceEqFinrank_2]
    exact Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hValuePos_47 v).2 (Nat.cast_nonneg _)
  have hLogBound_61 : (A : ℝ) * ∑ f, Real.log (Ideal.absNorm (Ideal.span (Set.range (m f)))) ≤
      A * (p * (finrank ℚ F * δ)) := by
    apply mul_le_mul_of_nonneg_left _ hA0Impl
    calc _ ≤ ∑ _f : φ, (finrank ℚ F : ℝ) * δ := Finset.sum_le_sum fun f _ => hLogBound_54 f
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hp]
  have hkeyImpl : 3 * (finrank ℚ F : ℝ) * δ + 2 * A * finrank ℚ F * δ + A * (p * (finrank ℚ F * δ)) +
      finrank ℚ F * Real.log 2 ≤ N * modularFormCard.logDiscr F := by
    have h1 : (finrank ℚ F : ℝ) * Real.log 2 ≤ finrank ℚ F * modularFormCard.logDiscr F :=
      mul_le_mul_of_nonneg_left ((Real.log_le_sub_one_of_pos two_pos).trans (by linarith))
        hDPos.le
    have h2 : cF * modularFormCard.logDiscr F ≤ N * modularFormCard.logDiscr F := mul_le_mul_of_nonneg_right hNF (by linarith)
    rw [hcF] at h2; rw [hδ]; linarith [h1, h2]
  refine ⟨fun f s => cond s (n f) (n' f), fun f s i => cond s (mt f (some i)) (m f (some i)),
    y, g', U,
    (M : 𝓞 F), μ', T + δ, Y + δ, ?_, ?_, hAddIdentity_86.trans (mul_le_mul_of_nonneg_right hByIdentity_111 hJ0Impl),
    hAddIdentity_112.trans (mul_le_mul_of_nonneg_right hCastNonneg hJ0Impl), hU0Impl,
    hLogIdentity_25.trans (mul_le_mul_of_nonneg_right hNUImpl hJ0Impl),
    ?_, ?_, (lBound_7 μ' hMulEqBy_87 hExpIdentity_74).trans (mul_le_mul_of_nonneg_right hMulEqLeMulOfOneLeLeft_9 hJ0Impl),
    ?_, ?_, ?_⟩
  · intro f s
    cases s <;> simp only [Bool.cond_false, Bool.cond_true]
    · refine ⟨hByIdentity_141 f, ?_, fun i => ⟨hm f i, ?_⟩⟩
      · exact lBound_7 _ realInProof_32 fun v =>
          (hExpIdentity_52 v f).trans (Real.exp_le_exp.mpr (by linarith))
      · exact lBound_7 _ realInProof_32 fun v => by
          rw [hm f i, map_mul]
          calc v (n' f : F) * v (z f i) ≤ Real.exp (T - B + δ) * Real.exp B :=
                mul_le_mul (hExpIdentity_52 v f) (hValuationEqOne_3 v f i) (apply_nonneg _ _) (Real.exp_pos _).le
            _ = Real.exp (T + δ) := by rw [← Real.exp_add]; congr 1; ring
    · refine ⟨hn0Impl f, ?_, fun i => ⟨hmt f i, ?_⟩⟩
      · exact lBound_7 _ realInProof_32 fun v => hExpIdentity_40 v f
      · exact lBound_7 _ realInProof_32 fun v => by
          rw [hmt f i, map_mul]
          by_cases hav : a v = f
          · calc v (n f : F) * v (z f i) ≤ Real.exp (T + δ) * 1 :=
                  mul_le_mul (hExpIdentity_40 v f) (by rw [← hav]; exact hza v i) (apply_nonneg _ _)
                    (Real.exp_pos _).le
              _ = _ := mul_one _
          · calc v (n f : F) * v (z f i) ≤ Real.exp (T - B + δ) * Real.exp B :=
                  mul_le_mul (hExpIdentity_24 v f hav) (hValuationEqOne_3 v f i) (apply_nonneg _ _) (Real.exp_pos _).le
              _ = Real.exp (T + δ) := by rw [← Real.exp_add]; congr 1; ring
  · intro f
    exact ⟨lBound_7 _ hPairIdentityIdentity fun v => hExpIdentity_63 v f,
      (hMulIdentity_109 f).trans (mul_le_mul_of_nonneg_right hUnivGtGood_2 hJ0Impl)⟩
  · exact_mod_cast hM0Impl.ne'
  · rw [hLogIdentity_56]
    calc Real.log M ≤ finrank ℚ F * δ := hMeasureLeAdd
      _ = countableMvPolynomial * modularFormCard.logDiscr F := by rw [hcM, hδ]; ring
      _ ≤ N * modularFormCard.logDiscr F := mul_le_mul_of_nonneg_right hNM (by linarith)
  · simp only [Bool.cond_true]; rw [← hΘ]; exact hFrameIdentity_4
  · simp only [Bool.cond_true, Bool.cond_false]
    rw [← hΘ]
    have h := hAevalIdentity_32
    rw [hMulIdentity_121] at h
    simp only [hPowIdentity_370] at h
    have hs : ∑ f, (g' f : F) * (E * (n' f : F) ^ A / β f) =
        E * ∑ f, (g' f : F) * (n' f : F) ^ A / β f := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun f _ => by ring
    rw [hs] at h
    push_cast
    apply mul_left_cancel₀ hEF
    linear_combination h
  · linarith [hfin, hinf, hLogBound_61, hLogEqBy_180, hkeyImpl]

end ExplicitBounds.EffectiveFormSteps
