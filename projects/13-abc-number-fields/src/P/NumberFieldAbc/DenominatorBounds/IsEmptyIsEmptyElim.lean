import P.NumberFieldAbc.DenominatorBounds.ArithmeticAllDegreesFormCondition

noncomputable section
namespace Arithmetic.AllDegreesForm.UniformVojtaSteps
open ArithmeticProofFramework NumberField Module Arithmetic.V Arithmetic.WittVectorMethod.RationalPointInProof modularFormCard

private def mixedEmbeddingMixedSpace {F : Type} [Field F] [NumberField F] (g : InfinitePlace F → ℝ) :
    mixedEmbedding.mixedSpace F :=
  (fun w => g w.1, fun w => (g w.1 : ℂ))

private lemma mixedEmbeddingIdentity_2 {F : Type} [Field F] [NumberField F] (g : InfinitePlace F → ℝ)
    (w : InfinitePlace F) : mixedEmbedding.normAtPlace w (mixedEmbeddingMixedSpace g) = |g w| := by
  rcases w.isReal_or_isComplex with hw | hw
  · rw [mixedEmbedding.normAtPlace_apply_of_isReal hw]
    simp [mixedEmbeddingMixedSpace, Real.norm_eq_abs]
  · rw [mixedEmbedding.normAtPlace_apply_of_isComplex hw]
    simp [mixedEmbeddingMixedSpace]

private lemma genEqAeval (hI : NumberFieldFractionalIdealCondition_2) {F : Type} [Field F] [NumberField F]
    (g : InfinitePlace F → ℝ) :
    ∃ u : 𝓞 F, ∀ w : InfinitePlace F,
      w (u : F) ≤ |g w| + finrankExp F ∧ |g w| - finrankExp F ≤ w (u : F) := by
  obtain ⟨u, hu, aevalInProof_80⟩ := hI F 1 (fun _ => 1) one_ne_zero (fun _ => one_pos) (by simp)
      (mixedEmbeddingMixedSpace g)
  obtain ⟨a, rfl⟩ := (FractionalIdeal.mem_one_iff _).mp hu
  refine ⟨a, fun w => ?_⟩
  have h := aevalInProof_80 w
  rw [mul_one] at h
  have hE : mixedEmbedding.normAtPlace w (mixedEmbedding F (algebraMap (𝓞 F) F a)) = w (a : F) :=
    mixedEmbedding.normAtPlace_apply w _
  have hP := mixedEmbeddingIdentity_2 g w
  have h1 := mixedEmbedding.normAtPlace_add_le w (mixedEmbeddingMixedSpace g)
    (-(mixedEmbeddingMixedSpace g - mixedEmbedding F (algebraMap (𝓞 F) F a)))
  have h2 := mixedEmbedding.normAtPlace_add_le w (mixedEmbedding F (algebraMap (𝓞 F) F a))
    (mixedEmbeddingMixedSpace g - mixedEmbedding F (algebraMap (𝓞 F) F a))
  rw [mixedEmbedding.normAtPlace_neg, ← sub_eq_add_neg, sub_sub_cancel] at h1
  rw [add_sub_cancel] at h2
  change _ = w (algebraMap (𝓞 F) F a) at hE
  constructor <;> linarith

private lemma houseLeR_2 {F : Type} [Field F] [NumberField F] {x : F} {B : ℝ}
    (h : ∀ w : InfinitePlace F, w x ≤ B) : house x ≤ B := by
  obtain ⟨σ⟩ : Nonempty (F →+* ℂ) := inferInstance
  have hB : 0 ≤ B := (AbsoluteValue.nonneg _ _).trans (h (InfinitePlace.mk σ))
  unfold house
  refine (pi_norm_le_iff_of_nonneg hB).mpr fun τ => ?_
  rw [canonicalEmbedding.apply_at, ← InfinitePlace.apply]
  exact h _

private lemma logLeMul_13 {F : Type} [Field F] [NumberField F] (n : ℕ) :
    Real.log (1 + (n + 1) * finrankExp F) ≤ (n + 2) * cfInProof_2 F := by
  have hL : 0 ≤ cfInProof F := by
    unfold cfInProof
    apply div_nonneg _ (Nat.cast_nonneg _)
    apply Real.log_nonneg
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hLdNonneg : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg hd
  have hμ : 2 ≤ finrankExp F := by
    unfold finrankExp
    have := Real.one_le_exp hL
    nlinarith
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hmono : Real.log (1 + (n + 1) * finrankExp F) ≤ Real.log (finrankExp F * (n + 3 / 2)) :=
    Real.log_le_log (by positivity) (by nlinarith)
  have hsplit : Real.log (finrankExp F * (n + 3 / 2))
      = Real.log 2 + 2 * Real.log (finrank ℚ F) + cfInProof F + Real.log (n + 3 / 2) := by
    unfold finrankExp
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_exp]
    push_cast
    ring
  have h2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have h3 : Real.log (n + 3 / 2) ≤ n + 1 / 2 := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < n + 3 / 2)
    linarith
  unfold cfInProof_2
  have hprodImpl : 0 ≤ Real.log (finrank ℚ F) * cfInProof F := mul_nonneg hLdNonneg hL
  nlinarith

theorem isEmptyIsEmptyElim : ArithmeticAllDegreesFormCondition_70 := by
  classical
  intro hI F _ _ φ _ x
  by_cases hφ : IsEmpty φ
  · exact ⟨0, fun f => isEmptyElim f, fun _ f => isEmptyElim f⟩
  rw [not_isEmpty_iff] at hφ
  set μ := finrankExp F
  set n : ℕ := Fintype.card φ
  have hμ : 0 ≤ μ := by unfold μ finrankExp; positivity
  have hn1 : 1 ≤ n := Fintype.card_pos
  set T : ℝ := 1 + n * μ
  have hT : 0 ≤ T := by positivity
  have hmax : ∀ w : InfinitePlace F, ∃ c, ∀ f, w (x f) ≤ w (x c) := fun w => by
    obtain ⟨c, -, hc⟩ := Finset.exists_max_image Finset.univ (fun f => w (x f)) Finset.univ_nonempty
    exact ⟨c, fun f => hc f (Finset.mem_univ f)⟩
  choose c hc using hmax
  have valuationAlgebraMap_5 : ∀ f : φ, ∃ u : 𝓞 F, ∀ w : InfinitePlace F,
      w (u : F) ≤ |if c w = f then T else 0| + μ ∧ |if c w = f then T else 0| - μ ≤ w (u : F) :=
    fun f => genEqAeval hI (fun w => if c w = f then T else 0)
  choose y hy using valuationAlgebraMap_5
  refine ⟨y, fun f => ?_, fun w f => ?_⟩
  · have hle : ∀ w : InfinitePlace F, w (y f : F) ≤ 1 + (n + 1) * μ := fun w => by
      have := (hy f w).1
      split_ifs at this <;> simp [abs_of_nonneg hT] at this <;> nlinarith
    exact (Real.log_le_log (lt_max_of_lt_left one_pos)
      (max_le (by nlinarith) (houseLeR_2 hle))).trans (logLeMul_13 n)
  · set M := w (x (c w))
    have hM : 0 ≤ M := AbsoluteValue.nonneg _ _
    have hbig : T - μ ≤ w (y (c w) : F) := by
      have := (hy (c w) w).2
      simpa [abs_of_nonneg hT] using this
    have finsuppSingle_53 : ∀ f' ∈ Finset.univ.erase (c w), w ((y f' : F) * x f') ≤ μ * M := fun f' hf' => by
      have hNeInProof : c w ≠ f' := fun h => (Finset.ne_of_mem_erase hf') h.symm
      have := (hy f' w).1
      simp only [hNeInProof, ↓reduceIte, abs_zero, zero_add] at this
      rw [map_mul]
      exact mul_le_mul this (hc w f') (AbsoluteValue.nonneg _ _) hμ
    have hsum : w (∑ f' ∈ Finset.univ.erase (c w), (y f' : F) * x f') ≤
        ((n : ℝ) - 1) * (μ * M) := by
      refine (AbsoluteValue.sum_le _ _ _).trans ((Finset.sum_le_sum finsuppSingle_53).trans ?_)
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ,
        Nat.cast_sub hn1, Nat.cast_one]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (c w))]
    have htriImpl := AbsoluteValue.add_le w.1
        ((y (c w) : F) * x (c w) + ∑ f' ∈ Finset.univ.erase (c w), (y f' : F) * x f')
      (-∑ f' ∈ Finset.univ.erase (c w), (y f' : F) * x f')
    rw [add_neg_cancel_right, AbsoluteValue.map_neg, map_mul] at htriImpl
    change w (y (c w) : F) * M ≤ w _ + w _ at htriImpl
    have := hc w f
    nlinarith
