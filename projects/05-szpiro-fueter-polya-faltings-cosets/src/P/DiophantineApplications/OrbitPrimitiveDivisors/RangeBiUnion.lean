module
public import P.DiophantineApplications.OrbitPrimitiveDivisors.FinrankConditionCondition
import P.DiophantineApplications.SuperellipticHeights.HeightOneSpectrum
import P.DiophantineApplications.OrbitPrimitiveDivisors.FinCasesAbcStatement

@[expose] public section

noncomputable section

namespace Corollaries.EffectiveNumberFieldBounds

open NumberField IsDedekindDomain AbcStatement FormMvPolynomialHomogeneousFormData

variable {F : Type} [Field F] [NumberField F]

private lemma aLeWithZero {a : WithZero (Multiplicative ℤ)} (h0 : a ≠ 0)
    (h : a < 1) : a ≤ WithZero.exp (-1) := by
  rw [← WithZero.exp_log h0] at h ⊢
  rw [WithZero.exp_lt_one_iff] at h
  rw [WithZero.exp_le_exp]
  omega

open Classical in
private def heightOneSpectrum_34 (β : F) (x : Fin 2 → F) : Finset (HeightOneSpectrum (𝓞 F)) :=
  if x 1 ≠ 0 ∧ x 0 ≠ β * x 1 then
    (heightOneSpectrum (natDegreeLtDerivative x - β)).filter fun v ↦ v.valuation F (natDegreeLtDerivative x - β) < 1
  else ∅

private lemma valueNonneg_234 (x : Fin 2 → F) : 0 ≤ heightLogHeight_5 x :=
  div_nonneg (Height.logHeight_nonneg x) (Nat.cast_nonneg _)

private lemma logIdealLeAdd (β : F) (x : Fin 2 → F) :
    logIdeal_2 (heightOneSpectrum_34 β x) ≤ heightLogHeight_5 x + (ht β + 1) := by
  classical
  unfold heightOneSpectrum_34
  split_ifs with h
  · obtain ⟨h1, h0⟩ := h
    have hy : natDegreeLtDerivative x - β ≠ 0 := by
      rw [natDegreeLtDerivative, sub_ne_zero, Ne, div_eq_iff h1]
      exact h0
    have hT := logIdealBound_3 hy
      ((heightOneSpectrum (natDegreeLtDerivative x - β)).filter fun v ↦ v.valuation F (natDegreeLtDerivative x - β) < 1) 1
      fun v hvImpl ↦ aLeWithZero (by simpa using hy) (Finset.mem_filter.mp hvImpl).2
    have hsub := subLeLog (natDegreeLtDerivative x) β
    rw [finCasesAbcStatement F x h1] at hsub
    have differentiableOnEqExp : Real.log 2 ≤ 1 := by
      have := Real.log_two_lt_d9
      norm_num at this
      linarith
    push_cast at hT
    linarith
  · simp only [logIdeal_2, Finset.sum_empty, zero_div]
    have := valueNonneg_234 x
    have := valueNonneg_2 β
    linarith

private lemma vMembership_38 {β : F} {x : Fin 2 → F} {v : HeightOneSpectrum (𝓞 F)}
    (h0 : x 0 ≠ β * x 1) (hvImpl : SupportedCondition v β x) : v ∈ heightOneSpectrum_34 β x := by
  classical
  have h1 : x 1 ≠ 0 := by
    rintro h
    rw [SupportedCondition, h, map_zero] at hvImpl
    exact not_lt_zero hvImpl
  have hy : natDegreeLtDerivative x - β = (x 0 - β * x 1) / x 1 := by
    rw [natDegreeLtDerivative]
    field_simp
  have hlt : v.valuation F (natDegreeLtDerivative x - β) < 1 := by
    rw [hy, map_div₀, div_lt_one₀ ((Valuation.pos_iff _).mpr h1)]
    exact hvImpl
  have hNeInProof : natDegreeLtDerivative x - β ≠ 0 := by
    rw [hy]
    exact div_ne_zero (sub_ne_zero.mpr h0) h1
  simp only [heightOneSpectrum_34, ne_eq, h1, h0, not_false_eq_true, and_self, ↓reduceIte,
    Finset.mem_filter, valuationIff_6 hNeInProof]
  exact ⟨hlt.ne, hlt⟩

theorem rangeBiUnion_3 : NumberFieldHeightOneSpectrum_67 := by
  intro F _ _ x β N
  classical
  refine ⟨(Finset.range N).biUnion fun m ↦ heightOneSpectrum_34 β (x m), ?_, ?_⟩
  · induction N with
    | zero => simp [logIdeal_2]
    | succ N ih =>
      rw [Finset.sum_range_succ, Finset.range_add_one, Finset.biUnion_insert]
      have hu := logIdealBound (heightOneSpectrum_34 β (x N))
        ((Finset.range N).biUnion fun m ↦ heightOneSpectrum_34 β (x m))
      have hN := logIdealLeAdd β (x N)
      push_cast
      linarith
  · intro v hvImpl m hm h0 rangeInProof_117
    exact hvImpl (Finset.mem_biUnion.mpr ⟨m, Finset.mem_range.mpr hm, vMembership_38 h0 rangeInProof_117⟩)

end Corollaries.EffectiveNumberFieldBounds
