module
public import P.EffectiveVojtaInequality.SumProductEstimates.BGtPrimePrimeSetoidData
public import P.EffectiveVojtaInequality.SumProductEstimates.ValuationIdentityNormFinrank
public import P.EffectiveVojtaInequality.SumProductEstimates.HcDivNeZero

@[expose] public section

noncomputable section
namespace Corollaries.SumProduct.ExplicitConstantsForm
open Finset Real NumberField IsDedekindDomain Module Arithmetic.V.EffectiveForm Corollaries.SumProduct.SumPiFinsetApplyMapOrderEmbOfFinTheory
open scoped Classical

private theorem clsLeAffineHeight {K : Type} [Field K] [NumberField K]
    (cls : Finset (Finset K)) (wt : Finset K → ℝ) (S : Finset (HeightOneSpectrum (𝓞 K)))
    (Δ : HeightOneSpectrum (𝓞 K) → ℕ) (m : HeightOneSpectrum (𝓞 K) → Finset K → ℤ) (K₁ : ℝ) (R₀ : ℕ)
    (hNeInProof : ∀ Γ ∈ cls, Γ.Nonempty ∧ (0 : K) ∉ Γ) (hValueNonneg_64 : ∀ Γ, 0 ≤ wt Γ) (hClsEqOne : ∑ Γ ∈ cls, wt Γ = 1)
    (hAevalIdentity_7 : ∀ Γ ∈ cls, ∀ c ∈ Γ, ∀ c' ∈ Γ, (∀ q ∉ S, valuationIdentity q c = valuationIdentity q c') ∧ ∀ w : InfinitePlace K, w c < 2 * w c')
    (hm : ∀ q ∈ S, ∑ Γ ∈ cls, wt Γ * (∑ c ∈ Γ, |(valuationIdentity q c : ℝ) - m q Γ|) / #Γ ≤ K₁ * Δ q) :
    ∑ Γ ∈ cls with R₀ ≤ #Γ, wt Γ * (∑ c₀ ∈ Γ, ∑ c ∈ Γ, affineHeightImpl (c / c₀)) / (#Γ : ℝ) ^ 2 ≤
      Real.log 2 + 2 * K₁ * ((∑ q ∈ S, (Δ q : ℝ) * normFinrank q) / finrank ℚ K) := by
  set d : ℝ := (finrank ℚ K : ℝ) with hSubEqD
  have hd : 0 < d := Nat.cast_pos.2 Module.finrank_pos
  have differentiableOnEqExp : ∀ q : HeightOneSpectrum (𝓞 K), 0 ≤ normFinrank q := fun q => Real.log_natCast_nonneg _
  set g : Finset K → K → ℝ := fun Γ c => ∑ q ∈ S, normFinrank q * |(valuationIdentity q c : ℝ) - m q Γ| with finitePlaceLog_9
  have hLogEqBy_10 : ∀ Γ : Finset K, (∑ c ∈ Γ, g Γ c) / #Γ =
      ∑ q ∈ S, normFinrank q * ((∑ c ∈ Γ, |(valuationIdentity q c : ℝ) - m q Γ|) / #Γ) := by
    intro Γ
    rw [finitePlaceLog_9]
    simp only
    rw [sum_comm, sum_div]
    refine sum_congr rfl fun q _ => ?_
    rw [← mul_sum, mul_div_assoc]
  have hMap_294 : ∀ Γ ∈ cls, (∑ c₀ ∈ Γ, ∑ c ∈ Γ, affineHeightImpl (c / c₀)) / (#Γ : ℝ) ^ 2 ≤
      Real.log 2 + 2 * (∑ q ∈ S, normFinrank q * ((∑ c ∈ Γ, |(valuationIdentity q c : ℝ) - m q Γ|) / #Γ)) / d := by
    intro Γ hΓ
    obtain ⟨hCls_9, h0⟩ := hNeInProof Γ hΓ
    have hn : (0 : ℝ) < #Γ := by exact_mod_cast hCls_9.card_pos
    have pairInProof_27 : ∀ c₀ ∈ Γ, ∀ c ∈ Γ, affineHeightImpl (c / c₀) ≤ Real.log 2 + (g Γ c + g Γ c₀) / d := by
      intro c₀ hc₀ c hc
      have h := hcDivNeZero K S c₀ c (fun h => h0 (h ▸ hc₀)) (fun h => h0 (h ▸ hc)) (hAevalIdentity_7 Γ hΓ c₀ hc₀ c hc).1
        (hAevalIdentity_7 Γ hΓ c hc c₀ hc₀).2
      rw [← hSubEqD] at h
      refine h.trans (add_le_add le_rfl (div_le_div_of_nonneg_right ?_ hd.le))
      rw [finitePlaceLog_9]
      simp only
      rw [← sum_add_distrib]
      refine sum_le_sum fun q _ => ?_
      have := abs_sub_le (valuationIdentity q c : ℝ) (m q Γ) (valuationIdentity q c₀)
      rw [abs_sub_comm (m q Γ : ℝ)] at this
      nlinarith [differentiableOnEqExp q]
    have hsum : ∑ c₀ ∈ Γ, ∑ c ∈ Γ, affineHeightImpl (c / c₀) ≤
        ∑ c₀ ∈ Γ, ∑ c ∈ Γ, (Real.log 2 + (g Γ c + g Γ c₀) / d) :=
      sum_le_sum fun c₀ hc₀ => sum_le_sum fun c hc => pairInProof_27 c₀ hc₀ c hc
    have hcomp : ∑ c₀ ∈ Γ, ∑ c ∈ Γ, (Real.log 2 + (g Γ c + g Γ c₀) / d) =
        (#Γ : ℝ) ^ 2 * Real.log 2 + 2 * #Γ * (∑ c ∈ Γ, g Γ c) / d := by
      simp only [sum_add_distrib, sum_const, nsmul_eq_mul, div_eq_mul_inv, ← sum_mul, ← mul_sum]
      ring
    rw [← hLogEqBy_10, div_le_iff₀ (by positivity)]
    have : (Real.log 2 + 2 * ((∑ c ∈ Γ, g Γ c) / #Γ) / d) * (#Γ : ℝ) ^ 2 =
        (#Γ : ℝ) ^ 2 * Real.log 2 + 2 * #Γ * (∑ c ∈ Γ, g Γ c) / d := by
      field_simp
    linarith
  calc ∑ Γ ∈ cls with R₀ ≤ #Γ, wt Γ * (∑ c₀ ∈ Γ, ∑ c ∈ Γ, affineHeightImpl (c / c₀)) / (#Γ : ℝ) ^ 2
      ≤ ∑ Γ ∈ cls with R₀ ≤ #Γ, wt Γ * (Real.log 2 +
          2 * (∑ q ∈ S, normFinrank q * ((∑ c ∈ Γ, |(valuationIdentity q c : ℝ) - m q Γ|) / #Γ)) / d) := by
        refine sum_le_sum fun Γ hΓ => ?_
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_left (hMap_294 Γ (mem_filter.1 hΓ).1) (hValueNonneg_64 Γ)
    _ ≤ ∑ Γ ∈ cls, wt Γ * (Real.log 2 +
          2 * (∑ q ∈ S, normFinrank q * ((∑ c ∈ Γ, |(valuationIdentity q c : ℝ) - m q Γ|) / #Γ)) / d) := by
        refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun Γ _ _ => mul_nonneg (hValueNonneg_64 Γ) ?_
        have : 0 ≤ ∑ q ∈ S, normFinrank q * ((∑ c ∈ Γ, |(valuationIdentity q c : ℝ) - m q Γ|) / #Γ) :=
          sum_nonneg fun q _ => mul_nonneg (differentiableOnEqExp q) (div_nonneg (sum_nonneg fun c _ => abs_nonneg _)
            (Nat.cast_nonneg _))
        have : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
        positivity
    _ = Real.log 2 + 2 * (∑ q ∈ S, normFinrank q * ∑ Γ ∈ cls, wt Γ * (∑ c ∈ Γ, |(valuationIdentity q c : ℝ) - m q Γ|) / #Γ) / d := by
        simp only [mul_add, sum_add_distrib, ← sum_mul, hClsEqOne, one_mul]
        congr 1
        have e : ∀ Γ ∈ cls, wt Γ * (2 * (∑ q ∈ S, normFinrank q * ((∑ c ∈ Γ, |(valuationIdentity q c : ℝ) - m q Γ|) / #Γ)) / d) =
            2 * (∑ q ∈ S, normFinrank q * (wt Γ * (∑ c ∈ Γ, |(valuationIdentity q c : ℝ) - m q Γ|) / #Γ)) / d := by
          intro Γ _
          rw [show ∑ q ∈ S, normFinrank q * (wt Γ * (∑ c ∈ Γ, |(valuationIdentity q c : ℝ) - m q Γ|) / #Γ) =
              wt Γ * ∑ q ∈ S, normFinrank q * ((∑ c ∈ Γ, |(valuationIdentity q c : ℝ) - m q Γ|) / #Γ) from by
            rw [mul_sum]; exact sum_congr rfl fun q _ => by ring]
          ring
        rw [sum_congr rfl e, ← sum_div, ← mul_sum, sum_comm]
        simp_rw [← mul_sum]
    _ ≤ Real.log 2 + 2 * (∑ q ∈ S, normFinrank q * (K₁ * Δ q)) / d := by
        gcongr with q hq
        · exact differentiableOnEqExp q
        · exact hm q hq
    _ = Real.log 2 + 2 * K₁ * ((∑ q ∈ S, (Δ q : ℝ) * normFinrank q) / finrank ℚ K) := by
        simp only [mul_sum, sum_div]
        congr 1
        exact sum_congr rfl fun q _ => by ring

private theorem affineHeightBound_22 {K : Type} [Field K] [NumberField K] (Γ : Finset K) (H : ℝ) (M : ℕ)
    (hH : 0 ≤ H) (h0 : (0 : K) ∉ Γ) (hNeInProof : Γ.Nonempty)
    (hM : ∀ U : Finset K, (∀ x ∈ U, affineHeightImpl x ≤ H) → #U ≤ M) (hΓ : 2 * M ≤ #Γ) :
    H / 2 ≤ (∑ c₀ ∈ Γ, ∑ c ∈ Γ, affineHeightImpl (c / c₀)) / (#Γ : ℝ) ^ 2 := by
  have hg : ∀ x : K, 0 ≤ affineHeightImpl x := fun x => div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)
  have hProdPosIdentity : (0 : ℝ) < #Γ := by exact_mod_cast hNeInProof.card_pos
  have key : ∀ c₀ ∈ Γ, (#Γ : ℝ) * H / 2 ≤ ∑ c ∈ Γ, affineHeightImpl (c / c₀) := by
    intro c₀ hc₀
    have hPowerSeriesDistinct_2 : c₀ ≠ 0 := fun h => h0 (h ▸ hc₀)
    have finsuppSingle_53 : #(Γ.filter fun c => affineHeightImpl (c / c₀) ≤ H) ≤ M := by
      have hinj : Set.InjOn (fun c => c / c₀) (Γ.filter fun c => affineHeightImpl (c / c₀) ≤ H : Set K) := by
        intro x _ y _ hxy
        simpa [div_left_inj' hPowerSeriesDistinct_2] using hxy
      rw [← card_image_of_injOn hinj]
      apply hM
      intro x hx
      obtain ⟨c, hc, rfl⟩ := mem_image.1 hx
      exact (mem_filter.1 hc).2
    have hsplit := card_filter_add_card_filter_not (s := Γ) (fun c => affineHeightImpl (c / c₀) ≤ H)
    have expInProof_151 : ((#Γ : ℝ) - M) * H ≤ ∑ c ∈ Γ with ¬ affineHeightImpl (c / c₀) ≤ H, affineHeightImpl (c / c₀) := by
      have h1 : ∑ c ∈ Γ with ¬ affineHeightImpl (c / c₀) ≤ H, H ≤ ∑ c ∈ Γ with ¬ affineHeightImpl (c / c₀) ≤ H, affineHeightImpl (c / c₀) :=
        sum_le_sum fun c hc => le_of_lt (not_le.1 (mem_filter.1 hc).2)
      rw [sum_const, nsmul_eq_mul] at h1
      have h2 : (#Γ : ℝ) - M ≤ #(Γ.filter fun c => ¬ affineHeightImpl (c / c₀) ≤ H) := by
        have e1 : (#Γ : ℝ) = #(Γ.filter fun c => affineHeightImpl (c / c₀) ≤ H) + #(Γ.filter fun c => ¬ affineHeightImpl (c / c₀) ≤ H) := by
          exact_mod_cast hsplit.symm
        have e2 : (#(Γ.filter fun c => affineHeightImpl (c / c₀) ≤ H) : ℝ) ≤ M := by exact_mod_cast finsuppSingle_53
        linarith
      nlinarith
    have hrestImpl : ∑ c ∈ Γ with ¬ affineHeightImpl (c / c₀) ≤ H, affineHeightImpl (c / c₀) ≤ ∑ c ∈ Γ, affineHeightImpl (c / c₀) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun c _ _ => hg _
    have hM2 : (2 * M : ℝ) ≤ #Γ := by exact_mod_cast hΓ
    nlinarith
  have hallImpl : (#Γ : ℝ) * (#Γ * H / 2) ≤ ∑ c₀ ∈ Γ, ∑ c ∈ Γ, affineHeightImpl (c / c₀) := by
    have := sum_le_sum key
    rwa [sum_const, nsmul_eq_mul] at this
  rw [le_div_iff₀ (by positivity)]
  nlinarith

private theorem notLogLogPos (r : ℕ) (κ K₁ A ε clsInProof_21 : ℝ) (k E M D R₀ : ℕ) (hκ : 0 < κ) (hK₁ : 0 < K₁)
    (hA : 0 ≤ A) (hPowIdentity_24 : ε = κ ^ 2 / (384 * K₁)) (hValueNonneg_126 : 0 ≤ clsInProof_21)
    (hk : 8 * (r + 16 * A * K₁ / κ + 1) / κ ≤ k)
    (hSU : ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K ≤ r → ∀ k' ≤ k,
      ∀ (S : Finset (HeightOneSpectrum (𝓞 K))) (s : K) (u : Fin k' → K) (T : ℝ), 0 ≤ T → s ≠ 0 →
      (∀ j, u j ≠ 0 ∧ u j ≠ 1) → (∀ q ∉ S, valuationIdentity q s = 0 ∧ ∀ j, valuationIdentity q (u j) = 0) → affineHeightImpl s ≤ T →
      (∀ j, affineHeightImpl (u j) ≤ T) → ¬ Exceptional E (fun o : Option (Fin k') => o.elim s u) →
        (∑ q ∈ S, ∑ j, (max 0 (valuationIdentity q (u j - 1)) : ℝ) * normFinrank q) / finrank ℚ K ≤
          ∑ q ∈ S, normFinrank q + A * T + ε * ∑ j, affineHeightImpl (u j) + clsInProof_21)
    (hM : ∀ (K : Type) [Field K] [NumberField K] (U : Finset K), finrank ℚ K ≤ r →
      (∀ x ∈ U, affineHeightImpl x ≤ 8 * (Real.log 2 + 2 * K₁ * (8 * (A + ε * k) * Real.log 2 / κ + clsInProof_21)) + 1) → #U ≤ M)
    (hD : ∀ (K : Type) [Field K] [CharZero K] (U : Fin (k + 1) → Finset K) (R : ℕ), 1 ≤ R → (∀ j, R ≤ #(U j)) →
      (#((Fintype.piFinset U).filter fun u => Exceptional E u) : ℝ) * R ≤ D * #(Fintype.piFinset U))
    (hOneBound_53 : 1 ≤ R₀) (hMulBound_64 : 2 * M ≤ R₀) (realInProof_181 : 4 * ((D : ℝ) + k) / κ ≤ R₀)
    (K : Type) [Field K] [NumberField K] (hdegImpl : finrank ℚ K ≤ r) : ¬ HeightOneSpectrumValuationIdentity K κ K₁ R₀ := by
  have hε : 0 < ε := by rw [hPowIdentity_24]; positivity
  have hLogIdentity_3 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set ρ₁ : ℝ := 8 * (A + ε * k) * Real.log 2 / κ + clsInProof_21 with logInProof_190
  have hSizeLePow : 0 ≤ ρ₁ := by positivity
  set H₀ : ℝ := Real.log 2 + 2 * K₁ * ρ₁ with logInProof_188
  have memSpanPair : 0 ≤ H₀ := by positivity
  clear_value ρ₁ H₀
  rintro ⟨cls, wt, S, Δ, m, hNeInProof, hValueNonneg_64, hClsEqOne, hAevalIdentity_7, hbig, hS⟩
  have hd : (0 : ℝ) < finrank ℚ K := Nat.cast_pos.2 Module.finrank_pos
  have hdr : (finrank ℚ K : ℝ) ≤ r := by exact_mod_cast hdegImpl
  have hLogBound_38 : ∀ q : HeightOneSpectrum (𝓞 K), 0 ≤ normFinrank q := fun q => Real.log_natCast_nonneg _
  set ρ : ℝ := (∑ q ∈ S, (Δ q : ℝ) * normFinrank q) / finrank ℚ K with faInProof_2
  have kInProof : 0 ≤ ρ := div_nonneg (sum_nonneg fun q _ => mul_nonneg (Nat.cast_nonneg _) (hLogBound_38 q)) hd.le
  set H₁ : ℝ := Real.log 2 + 2 * K₁ * ρ with logInProof_187
  have hH₁ : 0 < H₁ := by positivity
  set T : ℝ := 8 * H₁ / κ with hSubmatrixSucc
  have hT : 0 < T := by positivity
  clear_value ρ H₁ T
  set B : ℝ := r * ρ + A * T + ε * k * T + clsInProof_21 with maxInProof_117
  have hB : 0 ≤ B := by positivity
  clear_value B
  have hLogEqBy_91 : ∑ q ∈ S, normFinrank q ≤ r * ρ := by
    have h1 : ∑ q ∈ S, normFinrank q ≤ ∑ q ∈ S, (Δ q : ℝ) * normFinrank q :=
      sum_le_sum fun q hq => le_mul_of_one_le_left (hLogBound_38 q) (by exact_mod_cast (hS q hq).1)
    have h2 : ∑ q ∈ S, (Δ q : ℝ) * normFinrank q = finrank ℚ K * ρ := by
      rw [faInProof_2]; field_simp
    nlinarith
  have hunits : ∀ k' ≤ k, ∀ (s : K) (u : Fin k' → K), s ≠ 0 → (∀ j, u j ≠ 0 ∧ u j ≠ 1) →
      (∀ q ∉ S, valuationIdentity q s = 0 ∧ ∀ j, valuationIdentity q (u j) = 0) → affineHeightImpl s ≤ T → (∀ j, affineHeightImpl (u j) ≤ T) →
      ¬ Exceptional E (fun o : Option (Fin k') => o.elim s u) →
        (∑ q ∈ S, ∑ j, (max 0 (valuationIdentity q (u j - 1)) : ℝ) * normFinrank q) / finrank ℚ K ≤ B := by
    intro k' hk' s u hs hu factInProof_2 hsTImpl logNumberField_3 hexc
    have h := hSU K hdegImpl k' hk' S s u T hT.le hs hu factInProof_2 hsTImpl logNumberField_3 hexc
    have hsum : ∑ j, affineHeightImpl (u j) ≤ k * T := by
      have h3 := sum_le_card_nsmul univ (fun j => affineHeightImpl (u j)) T fun j _ => logNumberField_3 j
      simp only [card_univ, Fintype.card_fin, nsmul_eq_mul] at h3
      have h4 : (k' : ℝ) * T ≤ k * T := mul_le_mul_of_nonneg_right (by exact_mod_cast hk') hT.le
      linarith
    have hPowStrictBound_2 : ε * ∑ j, affineHeightImpl (u j) ≤ ε * k * T := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hsum hε.le
    linarith
  set B' : ℝ := B + k * ρ / 3 * ((D + k) / R₀) with clsInProof_20
  set β : ℝ := 2 * k * ρ / (3 * T) with hKInProof_3
  have hB' : 0 ≤ B' := by positivity
  have hβ : 0 ≤ β := by positivity
  clear_value B' β
  have hMap_294 : ∀ Γ ∈ cls.filter fun Γ => R₀ ≤ #Γ,
      (k : ℝ) * ((∑ c₀ ∈ Γ, ∑ c ∈ Γ, valuationIdentityNormFinrank S Δ (c / c₀)) / (#Γ : ℝ) ^ 2) ≤
        B' + β * ((∑ c₀ ∈ Γ, ∑ c ∈ Γ, affineHeightImpl (c / c₀)) / (#Γ : ℝ) ^ 2) := by
    intro Γ hΓ
    obtain ⟨hQuotientEqCircleMap, hAddIdentity_29⟩ := mem_filter.1 hΓ
    obtain ⟨hCls_9, h0⟩ := hNeInProof Γ hQuotientEqCircleMap
    have hn : (0 : ℝ) < #Γ := by exact_mod_cast hCls_9.card_pos
    have hc : ∀ c₀ ∈ Γ, (k : ℝ) * ((∑ c ∈ Γ, valuationIdentityNormFinrank S Δ (c / c₀)) / #Γ) ≤
        B' + β * ((∑ c ∈ Γ, affineHeightImpl (c / c₀)) / #Γ) := fun c₀ hc₀ => by
      rw [clsInProof_20, hKInProof_3]
      exact sumLeAffineHeight S Δ Γ c₀ k E D R₀ ρ T B h0 hc₀
        (fun c hc q hq => (hAevalIdentity_7 Γ hQuotientEqCircleMap c hc c₀ hc₀).1 q hq) hAddIdentity_29 hOneBound_53 faInProof_2 hT hB
        (fun U R hR hU => hD K U R hR hU) hunits
    have e1 : (k : ℝ) * ((∑ c₀ ∈ Γ, ∑ c ∈ Γ, valuationIdentityNormFinrank S Δ (c / c₀)) / (#Γ : ℝ) ^ 2) =
        (∑ c₀ ∈ Γ, (k : ℝ) * ((∑ c ∈ Γ, valuationIdentityNormFinrank S Δ (c / c₀)) / #Γ)) / #Γ := by
      rw [← mul_sum, ← sum_div]; field_simp
    have e2 : B' + β * ((∑ c₀ ∈ Γ, ∑ c ∈ Γ, affineHeightImpl (c / c₀)) / (#Γ : ℝ) ^ 2) =
        (∑ c₀ ∈ Γ, (B' + β * ((∑ c ∈ Γ, affineHeightImpl (c / c₀)) / #Γ))) / #Γ := by
      rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum, ← sum_div]; field_simp
    rw [e1, e2]
    exact div_le_div_of_nonneg_right (sum_le_sum hc) hn.le
  have hClsIdentity_2 := normFinrankLeCls cls wt S Δ κ R₀ hNeInProof fun q hq => (hS q hq).2.2
  have hClsIdentity_3 := clsLeAffineHeight cls wt S Δ m K₁ R₀ hNeInProof hValueNonneg_64 hClsEqOne hAevalIdentity_7 fun q hq => (hS q hq).2.1
  rw [← faInProof_2] at hClsIdentity_2 hClsIdentity_3
  rw [← logInProof_187] at hClsIdentity_3
  have withTopInProof_6 : ∑ Γ ∈ cls with R₀ ≤ #Γ, wt Γ ≤ 1 :=
    hClsEqOne ▸ sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun Γ _ _ => hValueNonneg_64 Γ
  have hCombIdentity : (k : ℝ) * (κ * ρ / 3) ≤ B' + β * H₁ := by
    calc (k : ℝ) * (κ * ρ / 3)
        ≤ k * ∑ Γ ∈ cls with R₀ ≤ #Γ, wt Γ * (∑ c₀ ∈ Γ, ∑ c ∈ Γ, valuationIdentityNormFinrank S Δ (c / c₀)) / (#Γ : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left hClsIdentity_2 (Nat.cast_nonneg _)
      _ = ∑ Γ ∈ cls with R₀ ≤ #Γ,
            wt Γ * ((k : ℝ) * ((∑ c₀ ∈ Γ, ∑ c ∈ Γ, valuationIdentityNormFinrank S Δ (c / c₀)) / (#Γ : ℝ) ^ 2)) := by
          rw [mul_sum]; exact sum_congr rfl fun Γ _ => by ring
      _ ≤ ∑ Γ ∈ cls with R₀ ≤ #Γ, wt Γ * (B' + β * ((∑ c₀ ∈ Γ, ∑ c ∈ Γ, affineHeightImpl (c / c₀)) / (#Γ : ℝ) ^ 2)) :=
          sum_le_sum fun Γ hΓ => mul_le_mul_of_nonneg_left (hMap_294 Γ hΓ) (hValueNonneg_64 Γ)
      _ = B' * ∑ Γ ∈ cls with R₀ ≤ #Γ, wt Γ +
            β * ∑ Γ ∈ cls with R₀ ≤ #Γ, wt Γ * (∑ c₀ ∈ Γ, ∑ c ∈ Γ, affineHeightImpl (c / c₀)) / (#Γ : ℝ) ^ 2 := by
          rw [mul_sum, mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun Γ _ => by ring
      _ ≤ B' * 1 + β * H₁ :=
          add_le_add (mul_le_mul_of_nonneg_left withTopInProof_6 hB') (mul_le_mul_of_nonneg_left hClsIdentity_3 hβ)
      _ = B' + β * H₁ := by ring
  have hHBound_2 : β * H₁ = k * κ * ρ / 12 := by
    rw [hKInProof_3, hSubmatrixSucc]; field_simp; ring
  have hValueEqZero_19 : k * ρ / 3 * (((D : ℝ) + k) / R₀) ≤ k * κ * ρ / 12 := by
    have hR : (0 : ℝ) < R₀ := by exact_mod_cast hOneBound_53
    have h1 : ((D : ℝ) + k) / R₀ ≤ κ / 4 := by
      rw [div_le_iff₀ hR]
      rw [div_le_iff₀ hκ] at realInProof_181
      linarith
    calc k * ρ / 3 * (((D : ℝ) + k) / R₀) ≤ k * ρ / 3 * (κ / 4) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = k * κ * ρ / 12 := by ring
  have hMulEqLog_4 : ε * k * T = 8 * ε * k * Real.log 2 / κ + k * κ * ρ / 24 := by
    rw [hPowIdentity_24, hSubmatrixSucc, logInProof_187]; field_simp; ring
  have hMulNonneg_2 : A * T = 8 * A * Real.log 2 / κ + 16 * A * K₁ / κ * ρ := by
    rw [hSubmatrixSucc, logInProof_187]; field_simp; ring
  have hk' : (r : ℝ) + 16 * A * K₁ / κ + 1 ≤ k * κ / 8 := by
    rw [div_le_iff₀ hκ] at hk
    linarith
  have hBallEqBallSubsetBall : ρ ≤ ρ₁ := by
    have h1 : (k : ℝ) * κ * ρ / 6 ≤ B := by
      have := hCombIdentity
      rw [clsInProof_20, hHBound_2] at this
      linarith [hValueEqZero_19]
    rw [maxInProof_117, hMulEqLog_4, hMulNonneg_2] at h1
    have h2 := mul_le_mul_of_nonneg_right hk' kInProof
    rw [logInProof_190]
    have h3 : 8 * ε * k * Real.log 2 / κ + 8 * A * Real.log 2 / κ = 8 * (A + ε * k) * Real.log 2 / κ := by ring
    linarith
  have hupImpl : ∑ Γ ∈ cls with R₀ ≤ #Γ, wt Γ * (∑ c₀ ∈ Γ, ∑ c ∈ Γ, affineHeightImpl (c / c₀)) / (#Γ : ℝ) ^ 2 ≤ H₀ := by
    refine hClsIdentity_3.trans ?_
    rw [logInProof_188]
    have := mul_le_mul_of_nonneg_left hBallEqBallSubsetBall (by positivity : (0 : ℝ) ≤ 2 * K₁)
    linarith
  have hlowImpl : (8 * H₀ + 1) / 2 * ∑ Γ ∈ cls with R₀ ≤ #Γ, wt Γ ≤
      ∑ Γ ∈ cls with R₀ ≤ #Γ, wt Γ * (∑ c₀ ∈ Γ, ∑ c ∈ Γ, affineHeightImpl (c / c₀)) / (#Γ : ℝ) ^ 2 := by
    rw [mul_sum]
    refine sum_le_sum fun Γ hΓ => ?_
    obtain ⟨hQuotientEqCircleMap, hAddIdentity_29⟩ := mem_filter.1 hΓ
    obtain ⟨hCls_9, h0⟩ := hNeInProof Γ hQuotientEqCircleMap
    have h := affineHeightBound_22 Γ (8 * H₀ + 1) M (by positivity) h0 hCls_9
      (fun U hU => hM K U hdegImpl hU) (hMulBound_64.trans hAddIdentity_29)
    rw [mul_div_assoc]
    calc (8 * H₀ + 1) / 2 * wt Γ = wt Γ * ((8 * H₀ + 1) / 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h (hValueNonneg_64 Γ)
  have h8Impl : (8 * H₀ + 1) / 2 * (1 / 4) ≤ (8 * H₀ + 1) / 2 * ∑ Γ ∈ cls with R₀ ≤ #Γ, wt Γ :=
    mul_le_mul_of_nonneg_left hbig (by positivity)
  linarith

theorem corollariesSumProduct : CorollariesSumProductCondition := by
  intro hN supportedInProof_2 G hU u g hu hg hDerivativeIdentity_2 K _ _ hdegImpl
  obtain ⟨E, hE⟩ : ∃ E, E = G g := ⟨_, rfl⟩
  rw [← hE] at hDerivativeIdentity_2 ⊢
  obtain ⟨k, hk⟩ : ∃ k, k = 656 * u ^ 5 := ⟨_, rfl⟩
  obtain ⟨R₀, hR₀⟩ : ∃ R₀, R₀ = 2 ^ (E + 2) ^ g := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = (E + 2) ^ (k + 3) := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = 2 ^ P := ⟨_, rfl⟩
  rw [← hR₀]
  have hPowEqLeSelfPow_12 : u ≤ u ^ 5 := Nat.le_self_pow (by norm_num) u
  have hPowEqPowLePowRight_174 : u ^ 3 ≤ u ^ 5 := Nat.pow_le_pow_right hu (by norm_num)
  have hPowEqOneLePow_46 : 1 ≤ u ^ 5 := Nat.one_le_pow _ _ hu
  have hKLeG : k + 4 ≤ g := by omega
  have hCls_2 : 2000 ≤ E := by omega
  have naturalInProof_41 : 2 * 2 ^ (10 * (u + 1) ^ 3 * (E ^ 2 + 1)) ≤ R₀ := by
    rw [hR₀, ← pow_succ']
    refine Nat.pow_le_pow_right (by norm_num) ?_
    have h1 : (u + 1) ^ 3 ≤ E := by
      have : (u + 1) ^ 3 ≤ (2 * u) ^ 3 := Nat.pow_le_pow_left (by omega) 3
      have h8Impl : (2 * u) ^ 3 = 8 * u ^ 3 := by ring
      omega
    have h2 : 10 * E * (E ^ 2 + 1) + 1 ≤ (E + 2) ^ 4 := by nlinarith [Nat.mul_le_mul_right (E ^ 3) hCls_2]
    have h3 : (E + 2) ^ 4 ≤ (E + 2) ^ g := Nat.pow_le_pow_right (by omega) (by omega)
    have h4 : 10 * (u + 1) ^ 3 * (E ^ 2 + 1) ≤ 10 * E * (E ^ 2 + 1) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 10 h1)
    omega
  have hRMembership : 4 * (D + k) * u ≤ R₀ := by
    have numInProof_6 : E + 2 ≤ P := hP ▸ Nat.le_self_pow (by omega) _
    have hdInProof : P < D := hD ▸ Nat.lt_two_pow_self
    have hValueNeZero_24 : 2 * P ≤ (E + 2) ^ g := by
      calc 2 * P ≤ (E + 2) * P := Nat.mul_le_mul_right _ (by omega)
        _ = (E + 2) ^ (k + 4) := by rw [hP]; ring
        _ ≤ (E + 2) ^ g := Nat.pow_le_pow_right (by omega) hKLeG
    have hDD : D * D ≤ R₀ := by
      rw [hD, hR₀, ← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have hAddBound_22 : k ≤ D := by omega
    have hMulIdentity_489 : 8 * u ≤ D := by omega
    nlinarith [Nat.mul_le_mul_right u hAddBound_22, Nat.mul_le_mul_left D hMulIdentity_489]
  have hx : (1 : ℝ) ≤ u := by exact_mod_cast hu
  have hx0 : (0 : ℝ) < u := by linarith
  have hx2 : (u : ℝ) ^ 2 ≤ (u : ℝ) ^ 5 := pow_le_pow_right₀ hx (by norm_num)
  have hx3 : (u : ℝ) ^ 3 ≤ (u : ℝ) ^ 5 := pow_le_pow_right₀ hx (by norm_num)
  have hx1 : (u : ℝ) ≤ (u : ℝ) ^ 5 := by simpa using pow_le_pow_right₀ hx (by norm_num : 1 ≤ 5)
  have hValueEqZero_15 : (k : ℝ) = 656 * (u : ℝ) ^ 5 := by rw [hk]; push_cast; ring
  have hMulBound_24 : (g : ℝ) = 2000 * (u : ℝ) ^ 5 := by rw [hg]; push_cast; ring
  have hAlgebraMapMembership : 2000 * (u : ℝ) ^ 5 ≤ E := by rw [← hMulBound_24]; exact_mod_cast hDerivativeIdentity_2
  have hdivImpl : ∀ a : ℝ, a / (1 / (u : ℝ)) = a * u := fun a => by rw [div_div_eq_mul_div, div_one]
  have hL1Impl : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
  have hL0Impl : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  refine notLogLogPos u (1 / u) u (4 * (u : ℝ) ^ 2 + 1) (1 / (384 * (u : ℝ) ^ 3)) (2 * (u : ℝ) ^ 2 + 2 * k + E)
    k E (2 ^ (10 * (u + 1) ^ 3 * (E ^ 2 + 1))) D R₀ (by positivity) hx0 (by positivity)
    (by field_simp) (by positivity) ?_ ?_ ?_ ?_ (hR₀ ▸ Nat.one_le_two_pow) naturalInProof_41 ?_ K hdegImpl
  · rw [hdivImpl, hdivImpl, hValueEqZero_15]
    nlinarith
  · intro K' _ _ coeffInProof_54 k' hk' S s v T hT hs hvImpl hCNeAdd hsTImpl hvT hexc
    have h3 : 3 ≤ 1 / (384 * (u : ℝ) ^ 3) * g := by
      rw [hMulBound_24, div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
      nlinarith
    have h := hU u k' g _ (by omega) (by omega) h3 K' coeffInProof_54 S s v T hT hs hvImpl hCNeAdd hsTImpl hvT (hE ▸ hexc)
    have hHkIdentity : (k' : ℝ) ≤ k := by exact_mod_cast hk'
    rw [← hE] at h
    linarith
  · intro K' _ _ U coeffInProof_54 hUbImpl
    refine hN u (E ^ 2) K' U coeffInProof_54 fun y hy => (hUbImpl y hy).trans ?_
    have hPowEqPowLeOfLeOne : 1 / (384 * (u : ℝ) ^ 3) * k = 41 / 24 * (u : ℝ) ^ 2 := by rw [hValueEqZero_15]; field_simp; ring
    rw [hPowEqPowLeOfLeOne, hdivImpl, hValueEqZero_15]
    have hA : 0 ≤ 8 * (4 * (u : ℝ) ^ 2 + 1 + 41 / 24 * (u : ℝ) ^ 2) * (u : ℝ) := by positivity
    have locInProof_63 := mul_le_mul_of_nonneg_left hL1Impl hA
    have hρ : 8 * (4 * (u : ℝ) ^ 2 + 1 + 41 / 24 * (u : ℝ) ^ 2) * Real.log 2 * u +
        (2 * (u : ℝ) ^ 2 + 2 * (656 * (u : ℝ) ^ 5) + E) ≤ 2 * E := by nlinarith
    have hE0 : (2000 : ℝ) ≤ E := by nlinarith
    push_cast
    nlinarith
  · intro K' _ _ U R hR hUInclusion
    have h := supportedInProof_2 E (k + 1) K' U R hR hUInclusion
    rwa [show k + 1 + 2 = k + 3 by ring, ← hP, ← hD] at h
  · rw [hdivImpl]
    exact_mod_cast hRMembership

end Corollaries.SumProduct.ExplicitConstantsForm
