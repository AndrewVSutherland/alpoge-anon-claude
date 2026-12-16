module
public import P.EffectiveVojtaInequality.IteratedDerivatives.ArithmeticCondition

@[expose] public section

noncomputable section
namespace Arithmetic.V.UltrafilterLogDerivatives.ContinuousDifferentiableAtCondition
open NumberField AbcStatement Filter

variable {U : Ultrafilter ℕ} {J : ℕ → ℝ} {F : ℕ → Type} [∀ i, Field (F i)] [∀ i, NumberField (F i)]

private def ArithmeticCondition_638 (U : Ultrafilter ℕ) (J : ℕ → ℝ) (a : ∀ i, F i) : Prop :=
  ∃ C : ℝ, ∀ᶠ i in U, ht (a i) ≤ C * J i

private def subringInProof_171 (U : Ultrafilter ℕ) (J : ℕ → ℝ) (F : ℕ → Type) [∀ i, Field (F i)]
    [∀ i, NumberField (F i)] (hL : NumberFieldAlgebraMapCondition) (hJImpl : ∀ᶠ i in U, 1 ≤ J i) : Subring (∀ i, F i) where
  carrier := {a | ArithmeticCondition_638 U J a}
  mul_mem' := by
    rintro a b ⟨C, hC⟩ ⟨D, hD⟩
    refine ⟨C + D, ?_⟩
    filter_upwards [hC, hD] with i indepInProof_40 hDi
    have := ((hL.1 (F i)).2.2 (a i) (b i)).2.2.1
    simp only [Pi.mul_apply]
    linarith
  one_mem' := ⟨0, Eventually.of_forall fun i => by simp [(hL.1 (F i)).2.1]⟩
  add_mem' := by
    rintro a b ⟨C, hC⟩ ⟨D, hD⟩
    refine ⟨C + D + 1, ?_⟩
    filter_upwards [hC, hD, hJImpl] with i indepInProof_40 hDi hJi
    have := ((hL.1 (F i)).2.2 (a i) (b i)).2.1
    simp only [Pi.add_apply]
    linarith
  zero_mem' := ⟨0, Eventually.of_forall fun i => by simp [(hL.1 (F i)).1]⟩
  neg_mem' := by
    rintro a ⟨C, hC⟩
    refine ⟨C, ?_⟩
    filter_upwards [hC] with i indepInProof_40
    simpa [((hL.1 (F i)).2.2 (a i) (a i)).2.2.2.1] using indepInProof_40

private def idealMvPolynomial_15 (hL : NumberFieldAlgebraMapCondition) (hJImpl : ∀ᶠ i in U, 1 ≤ J i) : Ideal (subringInProof_171 U J F hL hJImpl) where
  carrier := {a | ∀ᶠ i in U, (a : ∀ i, F i) i = 0}
  add_mem' := by
    intro a b ha hb
    filter_upwards [ha, hb] with i hai hbiImpl
    simp [hai, hbiImpl]
  zero_mem' := Eventually.of_forall fun i => by simp
  smul_mem' := by
    intro c a ha
    filter_upwards [ha] with i hai
    simp [hai]

private lemma filterIff_18 {hL : NumberFieldAlgebraMapCondition} {hJImpl : ∀ᶠ i in U, 1 ≤ J i} (a : subringInProof_171 U J F hL hJImpl) :
    a ∈ idealMvPolynomial_15 (F := F) hL hJImpl ↔ ∀ᶠ i in U, (a : ∀ i, F i) i = 0 := Iff.rfl

private lemma isFieldSubring (hL : NumberFieldAlgebraMapCondition) (hJImpl : ∀ᶠ i in U, 1 ≤ J i) :
    IsField (subringInProof_171 U J F hL hJImpl ⧸ idealMvPolynomial_15 (F := F) hL hJImpl) where
  exists_pair_ne := by
    refine ⟨0, 1, Ideal.Quotient.zero_ne_one_iff.mpr ((Ideal.ne_top_iff_one _).mpr fun h => ?_)⟩
    obtain ⟨i, hi⟩ := ((filterIff_18 _).mp h).exists
    exact one_ne_zero (α := F i) (by simpa using hi)
  mul_comm := mul_comm
  mul_inv_cancel := by
    intro x hx
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hna : ∀ᶠ i in U, (a : ∀ i, F i) i ≠ 0 := by
      refine Ultrafilter.eventually_not.mpr fun h => hx ?_
      exact Ideal.Quotient.eq_zero_iff_mem.mpr ((filterIff_18 a).mpr h)
    obtain ⟨C, hC⟩ := a.2
    have hb : ArithmeticCondition_638 U J (fun i => ((a : ∀ i, F i) i)⁻¹) := by
      refine ⟨C, ?_⟩
      filter_upwards [hC] with i indepInProof_40
      rw [((hL.1 (F i)).2.2 ((a : ∀ i, F i) i) 0).2.2.2.2]
      exact indepInProof_40
    refine ⟨Ideal.Quotient.mk _ ⟨_, hb⟩, ?_⟩
    rw [← map_mul, ← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq, filterIff_18]
    filter_upwards [hna] with i hi
    simp [hi]

private def idealQuotient_13 (hL : NumberFieldAlgebraMapCondition) (hJImpl : ∀ᶠ i in U, 1 ≤ J i) (i : ℕ)
    (x : subringInProof_171 U J F hL hJImpl ⧸ idealMvPolynomial_15 (F := F) hL hJImpl) : F i :=
  ((Ideal.Quotient.mk_surjective x).choose : ∀ i, F i) i

private lemma idealQuotientIdentity_4 (hL : NumberFieldAlgebraMapCondition) (hJImpl : ∀ᶠ i in U, 1 ≤ J i) (a : subringInProof_171 U J F hL hJImpl) :
    ∀ᶠ i in U, idealQuotient_13 hL hJImpl i (Ideal.Quotient.mk _ a) = (a : ∀ i, F i) i := by
  have h := (Ideal.Quotient.mk_surjective (Ideal.Quotient.mk (idealMvPolynomial_15 (F := F) hL hJImpl) a)).choose_spec
  rw [Ideal.Quotient.eq, filterIff_18] at h
  filter_upwards [h] with i hi
  exact sub_eq_zero.mp (by simpa [idealQuotient_13] using hi)

theorem eventuallyGeAtTopIsMaximal : DualConditionCondition_9 := by
  intro hL U J F _ _ hJImpl
  have h1 : ∀ᶠ i in U, (1 : ℝ) ≤ J i := hJImpl.eventually_ge_atTop 1
  have hmax : (idealMvPolynomial_15 (U := U) (F := F) hL h1).IsMaximal :=
    Ideal.Quotient.maximal_of_isField _ (isFieldSubring hL h1)
  letI : Field (subringInProof_171 U J F hL h1 ⧸ idealMvPolynomial_15 (F := F) hL h1) := Ideal.Quotient.field _
  haveI : CharZero (subringInProof_171 U J F hL h1 ⧸ idealMvPolynomial_15 (F := F) hL h1) := by
    refine charZero_of_inj_zero fun n hn => ?_
    rw [← map_natCast (Ideal.Quotient.mk (idealMvPolynomial_15 (F := F) hL h1)), Ideal.Quotient.eq_zero_iff_mem, filterIff_18] at hn
    obtain ⟨i, hi⟩ := hn.exists
    exact_mod_cast (by simpa using hi : ((n : F i)) = 0)
  refine ⟨UltrafilterNumberFieldFieldCharData.mk (subringInProof_171 U J F hL h1 ⧸ idealMvPolynomial_15 (F := F) hL h1) (idealQuotient_13 hL h1) ?_ ?_ ?_ ?_ ?_⟩
  · have := idealQuotientIdentity_4 (F := F) hL h1 1
    rw [map_one] at this
    simpa using this
  · intro x y
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    have h := idealQuotientIdentity_4 (F := F) hL h1 (a + b)
    rw [map_add] at h
    filter_upwards [h, idealQuotientIdentity_4 (F := F) hL h1 a, idealQuotientIdentity_4 (F := F) hL h1 b] with i hi ha hb
    rw [hi, ha, hb]
    rfl
  · intro x y
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    have h := idealQuotientIdentity_4 (F := F) hL h1 (a * b)
    rw [map_mul] at h
    filter_upwards [h, idealQuotientIdentity_4 (F := F) hL h1 a, idealQuotientIdentity_4 (F := F) hL h1 b] with i hi ha hb
    rw [hi, ha, hb]
    rfl
  · intro x
    exact (Ideal.Quotient.mk_surjective x).choose.2
  · intro a C ha
    refine ⟨Ideal.Quotient.mk _ ⟨a, C, ha⟩, ?_⟩
    exact idealQuotientIdentity_4 (F := F) hL h1 ⟨a, C, ha⟩

end Arithmetic.V.UltrafilterLogDerivatives.ContinuousDifferentiableAtCondition
