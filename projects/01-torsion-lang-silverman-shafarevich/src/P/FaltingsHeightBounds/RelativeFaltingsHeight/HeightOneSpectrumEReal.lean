module

public import P.FaltingsHeightBounds.RelativeFaltingsHeight.ArithmeticAbelianHeightsCondition2

noncomputable section

namespace Arithmetic.AbelianHeights

open NumberField IsDedekindDomain

private lemma eRealIdentity_9 {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ((∑ i ∈ s, f i : ℝ) : EReal) = ∑ i ∈ s, (f i : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, EReal.coe_add, ih]

private lemma eRealEqMax {ι : Type*} (t : ι → ℝ) (S : Finset ι) (hS : ∀ i ∉ S, t i = 0) :
    ((∑' i, ((t i : EReal)).toENNReal : ENNReal) : EReal) = ((∑ i ∈ S, max (t i) 0 : ℝ) : EReal) := by
  have h₁ : ∀ i, ((t i : EReal)).toENNReal = ENNReal.ofReal (max (t i) 0) := fun i => by
    rw [EReal.toENNReal_of_ne_top (EReal.coe_ne_top _), EReal.toReal_coe]
    rcases le_total (t i) 0 with h | h
    · simp [h, ENNReal.ofReal_of_nonpos]
    · simp [h]
  simp only [h₁]
  rw [tsum_eq_sum (s := S) (fun i hi => by simp [hS i hi]),
    ← ENNReal.ofReal_sum_of_nonneg (fun i _ => le_max_right _ _), EReal.coe_ennreal_ofReal,
    max_eq_left (Finset.sum_nonneg fun i _ => le_max_right _ _)]

private lemma eRealIdentity_10 {ι : Type*} (t : ι → ℝ) (ht : (Function.support t).Finite) :
    ((∑' i, ((t i : EReal)).toENNReal : ENNReal) : EReal) -
        ((∑' i, (-(t i : EReal)).toENNReal : ENNReal) : EReal) = ((∑ᶠ i, t i : ℝ) : EReal) := by
  set S := ht.toFinset with hSdef
  have hS : ∀ i ∉ S, t i = 0 := fun i hi => by
    simpa [hSdef, Function.mem_support] using hi
  have hneg : ∀ i, -(t i : EReal) = ((-t i : ℝ) : EReal) := fun i => (EReal.coe_neg _).symm
  simp only [hneg]
  rw [eRealEqMax t S hS, eRealEqMax (fun i => -t i) S (fun i hi => by simp [hS i hi]),
    ← EReal.coe_sub, ← Finset.sum_sub_distrib, finsum_eq_sum_of_support_subset t (s := S)
      fun i hi => by_contra fun h => hi (hS i h)]
  simp only [max_zero_sub_eq_self]

public theorem heightOneSpectrumEReal : NumberFieldTopFormModelCondition_14 := by
  intro g L K _ _ _ _ m hreg hfin hvalImpl
  set t : HeightOneSpectrum (𝓞 L) → ℝ := fun w => (m.eReal_2 w).toReal with htdef
  have hF : ∀ w, m.eReal_2 w = (t w : EReal) :=
    fun w => (EReal.coe_toReal (hvalImpl w).1 (hvalImpl w).2).symm
  have ht : (Function.support t).Finite :=
    hfin.subset fun w hw => by
      simp only [Function.mem_support, htdef] at hw ⊢
      intro h
      exact hw (by rw [h, EReal.toReal_zero])
  have hLogIdentity_21 : m.eReal_4 = ((∑ᶠ w, t w : ℝ) : EReal) := by
    unfold TopFormModel.eReal_4
    simp only [hF]
    exact eRealIdentity_10 t ht
  have hExpBound_8 : ∀ s : L →+* ℂ, ((1 / 2 : ℝ) : EReal) * ENNReal.log (m.eNNReal s) =
      (((1 / 2 : ℝ) * Real.log (m.eNNReal s).toReal : ℝ) : EReal) := fun s => by
    rw [ENNReal.log_pos_real (hreg s).1.ne' (hreg s).2.ne, ← EReal.coe_mul]
  unfold TopFormModel.eReal
  rw [hLogIdentity_21, Finset.sum_congr rfl fun s _ => hExpBound_8 s, ← eRealIdentity_9, ← EReal.coe_add,
    ← EReal.coe_neg]

end Arithmetic.AbelianHeights
