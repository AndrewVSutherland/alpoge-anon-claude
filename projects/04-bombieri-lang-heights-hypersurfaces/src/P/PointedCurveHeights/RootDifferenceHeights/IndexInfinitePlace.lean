import P.PointedCurveHeights.RootDifferenceHeights.FinitePlaceDiscr

noncomputable section

namespace Arithmetic.MilnorWood.CurvesImpl

open NumberField Height Module Polynomial
open CoversAndRothBounds
open Arithmetic.MilnorWood.CoversAndRothBounds

namespace hsuppToFinset

open IsDedekindDomain

theorem idealBound_30 {K : Type} [Field K] [NumberField K] (w : FinitePlace K) (x : K)
    (h : 1 < w x) : (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) ≤ w x := by
  rw [← FinitePlace.norm_embedding_eq] at h ⊢
  have hk := Valued.toNormedField.one_lt_norm_iff.1 h
  rw [FinitePlace.norm_def, WithZeroMulInt.toNNReal_neg_apply (HeightOneSpectrum.absNorm_ne_zero _)
    (by aesop)]
  push_cast
  conv_lhs => rw [← zpow_one ((Ideal.absNorm w.maximalIdeal.asIdeal : ℝ))]
  apply zpow_le_zpow_right₀ (by exact_mod_cast (HeightOneSpectrum.one_lt_absNorm _).le)
  simpa [← Int.sub_one_lt_iff, sub_self, ← toAdd_one, Multiplicative.toAdd_lt,
    WithZero.lt_unzero_iff] using hk

theorem algebraMapEqMaximalIdeal_2 {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] (w : FinitePlace F) (v : FinitePlace E)
    (h : v.maximalIdeal.asIdeal.under (𝓞 F) = w.maximalIdeal.asIdeal) (x : F) :
    v (algebraMap F E x) = w x ^ (v.maximalIdeal.asIdeal.ramificationIdx (𝓞 F) *
      v.maximalIdeal.asIdeal.inertiaDeg (𝓞 F)) := by
  have : v.maximalIdeal.asIdeal.LiesOver w.maximalIdeal.asIdeal := ⟨h.symm⟩
  have := FinitePlace.equivHeightOneSpectrum_symm_apply_algebraMap w.maximalIdeal v.maximalIdeal x
  simpa [FinitePlace.equivHeightOneSpectrum, FinitePlace.mk_maximalIdeal] using this

def indexInfinitePlace {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (w : FinitePlace F) (q : w.maximalIdeal.asIdeal.primesOver (𝓞 E)) : FinitePlace E :=
  FinitePlace.mk ⟨q.1, q.2.1, by
    have := q.2.2
    exact Ideal.ne_bot_of_liesOver_of_ne_bot w.maximalIdeal.ne_bot q.1⟩

theorem maximalIdealIff_2 {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (w : FinitePlace F) (v : FinitePlace E) :
    v ∈ aevalEqZero_3 E {w} ↔ v.maximalIdeal.asIdeal.under (𝓞 F) = w.maximalIdeal.asIdeal := by
  simp [aevalEqZero_3]

open Classical in
theorem finrankLeFilter {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (w : FinitePlace F) (t : F) (ht0Impl : t ≠ 0) (htwImpl : w t < 1) (u : FinitePlace E → ℝ)
    (T : Finset (FinitePlace E)) (hT : ∀ v, u v ≠ 0 → v ∈ T)
    (hu : ∀ v ∈ aevalEqZero_3 E {w}, -Real.log (v (algebraMap F E t)) ≤ u v) :
    (finrank F E : ℝ) * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤
      ∑ v ∈ T.filter (· ∈ aevalEqZero_3 E {w}), u v := by
  classical
  set p := w.maximalIdeal.asIdeal with hp
  set L := Real.log (Ideal.absNorm p) with hL
  have hN1 : (1 : ℝ) < Ideal.absNorm p := by
    exact_mod_cast HeightOneSpectrum.one_lt_absNorm w.maximalIdeal
  have hAbsPosIdentity : 0 < L := Real.log_pos hN1
  have hValueNonneg_64 : 0 < w t := FinitePlace.pos_iff.mpr ht0Impl
  have hinv : (Ideal.absNorm p : ℝ) ≤ w t⁻¹ :=
    idealBound_30 w t⁻¹ (by rw [map_inv₀]; exact one_lt_inv₀ hValueNonneg_64 |>.mpr htwImpl)
  have hLogIdentity_19 : L ≤ -Real.log (w t) := by
    rw [← Real.log_inv, ← map_inv₀]
    exact Real.log_le_log (by linarith) hinv
  have hbound : ∀ v ∈ aevalEqZero_3 E {w}, ((v.maximalIdeal.asIdeal.ramificationIdx (𝓞 F) *
      v.maximalIdeal.asIdeal.inertiaDeg (𝓞 F) : ℕ) : ℝ) * L ≤ u v := by
    intro v hvImpl
    refine le_trans ?_ (hu v hvImpl)
    rw [algebraMapEqMaximalIdeal_2 w v ((maximalIdealIff_2 w v).mp hvImpl) t, Real.log_pow]
    have : (0 : ℝ) ≤ ((v.maximalIdeal.asIdeal.ramificationIdx (𝓞 F) *
      v.maximalIdeal.asIdeal.inertiaDeg (𝓞 F) : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hpos : ∀ v ∈ aevalEqZero_3 E {w}, 0 < v.maximalIdeal.asIdeal.ramificationIdx (𝓞 F) *
      v.maximalIdeal.asIdeal.inertiaDeg (𝓞 F) := by
    intro v hvImpl
    have : v.maximalIdeal.asIdeal.LiesOver p := ⟨((maximalIdealIff_2 w v).mp hvImpl).symm⟩
    exact Nat.mul_pos (v.maximalIdeal.asIdeal.ramificationIdx_pos (𝓞 F))
      (v.maximalIdeal.asIdeal.inertiaDeg_pos (𝓞 F))
  have : Fintype (p.primesOver (𝓞 E)) := Fintype.ofFinite _
  have hsum := Ideal.sum_ramification_inertia_eq_finrank p (𝓞 E)
  rw [← IsFractionRing.finrank_eq (𝓞 F) F (𝓞 E) E] at hsum
  have hmemT : ∀ v ∈ aevalEqZero_3 E {w}, v ∈ T := fun v hvImpl ↦ hT v (by
    have h1 := hbound v hvImpl
    have h2 : (0 : ℝ) < ((v.maximalIdeal.asIdeal.ramificationIdx (𝓞 F) *
      v.maximalIdeal.asIdeal.inertiaDeg (𝓞 F) : ℕ) : ℝ) := by exact_mod_cast hpos v hvImpl
    have := mul_pos h2 hAbsPosIdentity
    linarith)
  have hmkImpl : ∀ q : p.primesOver (𝓞 E), (indexInfinitePlace w q).maximalIdeal.asIdeal = q.1 := by
    intro q
    simp [indexInfinitePlace, FinitePlace.maximalIdeal_mk]
  have hcast : (finrank F E : ℝ) * L = ∑ q : p.primesOver (𝓞 E),
      ((q.1.ramificationIdx (𝓞 F) * q.1.inertiaDeg (𝓞 F) : ℕ) : ℝ) * L := by
    rw [← Finset.sum_mul, ← hsum]
    push_cast
    rfl
  rw [hcast]
  calc ∑ q : p.primesOver (𝓞 E), ((q.1.ramificationIdx (𝓞 F) * q.1.inertiaDeg (𝓞 F) : ℕ) : ℝ) * L
      = ∑ v ∈ T.filter (· ∈ aevalEqZero_3 E {w}), ((v.maximalIdeal.asIdeal.ramificationIdx (𝓞 F) *
          v.maximalIdeal.asIdeal.inertiaDeg (𝓞 F) : ℕ) : ℝ) * L := by
        refine Finset.sum_bij (fun q _ ↦ indexInfinitePlace w q) ?_ ?_ ?_ ?_
        · intro q _
          have hvImpl : indexInfinitePlace w q ∈ aevalEqZero_3 E {w} := by
            rw [maximalIdealIff_2, hmkImpl]
            exact q.2.2.over.symm
          exact Finset.mem_filter.mpr ⟨hmemT _ hvImpl, hvImpl⟩
        · intro q₁ _ q₂ _ h
          apply Subtype.ext
          rw [← hmkImpl q₁, ← hmkImpl q₂, h]
        · intro v hvImpl
          have hv' := (maximalIdealIff_2 w v).mp (Finset.mem_filter.mp hvImpl).2
          refine ⟨⟨v.maximalIdeal.asIdeal, v.maximalIdeal.isPrime, ⟨hv'.symm⟩⟩,
            Finset.mem_univ _, ?_⟩
          simp only [indexInfinitePlace]
          exact FinitePlace.mk_maximalIdeal v
        · intro q _
          rw [hmkImpl]
    _ ≤ ∑ v ∈ T.filter (· ∈ aevalEqZero_3 E {w}), u v :=
        Finset.sum_le_sum fun v hvImpl ↦ hbound v (Finset.mem_filter.mp hvImpl).2

end hsuppToFinset

theorem hsuppToFinset : NumberFieldFinitePlaceCondition_19 := by
  intro F E _ _ _ _ _ S u hS hu0 hsupp ht
  classical
  set T := hsupp.toFinset with hTdef
  have hT : ∀ v, u v ≠ 0 → v ∈ T := fun v h ↦ hsupp.mem_toFinset.mpr h
  have hfin : ∑ᶠ v, u v = ∑ v ∈ T, u v :=
    finsum_eq_sum_of_support_subset u (by simp [hTdef])
  rw [hfin, primeSum, finsum_mem_eq_finite_toFinset_sum _ hS, Finset.mul_sum]
  calc ∑ w ∈ hS.toFinset, (finrank F E : ℝ) * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)
      ≤ ∑ w ∈ hS.toFinset, ∑ v ∈ T.filter (· ∈ aevalEqZero_3 E {w}), u v := by
        refine Finset.sum_le_sum fun w hw ↦ ?_
        obtain ⟨t, ht0Impl, htwImpl, htu⟩ := ht w (hS.mem_toFinset.mp hw)
        exact hsuppToFinset.finrankLeFilter w t ht0Impl htwImpl u T hT htu
    _ = ∑ v ∈ hS.toFinset.biUnion (fun w ↦ T.filter (· ∈ aevalEqZero_3 E {w})), u v := by
        rw [Finset.sum_biUnion]
        intro w₁ _ w₂ _ hNeInProof
        simp only [Function.onFun]
        rw [Finset.disjoint_filter]
        intro v _ h₁ h₂
        apply hNeInProof
        rw [hsuppToFinset.maximalIdealIff_2] at h₁ h₂
        exact FinitePlace.maximalIdeal_injective
          (IsDedekindDomain.HeightOneSpectrum.asIdeal_injective (h₁.symm.trans h₂))
    _ ≤ ∑ v ∈ T, u v := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun v _ _ ↦ hu0 v
        intro v hvImpl
        obtain ⟨w, -, hvImpl⟩ := Finset.mem_biUnion.mp hvImpl
        exact (Finset.mem_filter.mp hvImpl).1

end Arithmetic.MilnorWood.CurvesImpl
