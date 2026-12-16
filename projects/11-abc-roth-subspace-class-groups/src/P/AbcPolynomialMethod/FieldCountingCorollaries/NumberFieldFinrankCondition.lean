import P.AbcPolynomialMethod.FieldCountingCorollaries.UnramifiedOutsideWith2
import P.AbcPolynomialMethod.FieldCountingCorollaries.Subfields
import P.AbcPolynomialMethod.FieldCountingCorollaries.HunifValuationLeOneIff
import P.AbcPolynomialMethod.FieldCountingCorollaries.ExplicitBounds
import P.AbcPolynomialMethod.FieldCountingCorollaries.CountingFieldsCondition
import P.AbcPolynomialMethod.FieldCountingCorollaries.Rep

section

namespace ExplicitBounds.CountingFieldsBounds.ArithmeticCondition_3
open CountingFields
open _root_.NumberField Module

def NumberFieldFinrankCondition_207 (C : ℕ → ℕ) : Prop :=
    ∀ g l : ℕ, 0 < l → l ≤ g → ∀ (K ι : Type) [Field K] [NumberField K]
  [Fintype ι] (m : ℕ) (z : ι → K), finrank ℚ K ≤ g → 0 < m →
      (∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr K → p ∣ m) →
    (∀ i, z i ≠ 0 ∧ CycleTypeRingOfIntegersTheory.CycleTypeUnderTheory.HeightOneSpectrumAsIdealCondition_2 m l (z i)) → (∀ i j, (∃ y : K, z i = z
        j * y ^ l) → i = j) →
    (Fintype.card ι : ℝ) ≤ C g * (m : ℝ) ^ (1 / (g + 1) : ℝ)

theorem powBoundInProof_156 {g l m : ℕ} (hl : 0 < l) (hlg : l ≤ g) (hm : 0 < m) :
    ((l * m : ℕ) : ℝ) ^ (1 / ((g ^ 2 : ℕ) + 1) : ℝ) ≤ (g + 1) * (m : ℝ) ^ (1 / (g + 1) : ℝ) := by
  have hl1Impl : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hg : (g : ℝ) ≤ (g ^ 2 : ℕ) := by exact_mod_cast Nat.le_self_pow two_ne_zero g
  have h0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have hAckMembershipIdentity_2 : (l : ℝ) ≤ g := by exact_mod_cast hlg
  rw [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
  refine mul_le_mul ?_ (Real.rpow_le_rpow_of_exponent_le hm1 ?_) (by positivity) (by positivity)
  · refine (Real.rpow_le_self_of_one_le hl1Impl ?_).trans (by linarith)
    rw [div_le_one (by positivity)]
    linarith
  · exact one_div_le_one_div_of_le (by positivity) (by linarith)

theorem torsionBoundInProof_2 {C : ℕ → ℕ} (h : UnramifiedOutsideWith C) : NumberFieldFinrankCondition_207
    (torsionBoundImpl C) := by
  intro g l hl hlg K ι _ _ _ m z hd hm hD hz hdist
  classical
  have := NumberField.isAlgebraic K
  let τ : K →ₐ[ℚ] AlgebraicClosure ℚ := IsAlgClosed.lift
  let _ : Algebra K (AlgebraicClosure ℚ) := τ.toRingHom.toAlgebra
  have : IsScalarTower ℚ K (AlgebraicClosure ℚ) :=
      IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  choose θ hθ using fun i => IsAlgClosed.exists_pow_nat_eq
      (algebraMap K (AlgebraicClosure ℚ) (z i)) hl
  let Φ : ι → Subfields :=
      fun i => CycleTypeRingOfIntegersTheory.CycleTypeUnderTheory.CountingFieldsCondition_6.subfieldsInProof hl (z i) (hθ i)
  let T := Finset.univ.image Φ
  have hSLeUniv : ∀ b ∈ T, (Finset.univ.filter fun i => Φ i = b).card ≤ (g + 1) ^ g := fun b hb => by
    obtain ⟨i₀, -, rfl⟩ := Finset.mem_image.1 hb
    exact (CycleTypeRingOfIntegersTheory.CycleTypeUnderTheory.CountingFieldsCondition_6.aevalEqEncard
        CycleTypeRingOfIntegersTheory.CycleTypeUnderTheory.explicitBounds_60 hl (fun i => (hz i).1) hdist hθ i₀).trans
      ((Nat.pow_le_pow_right hl hlg).trans (Nat.pow_le_pow_left (hlg.trans (Nat.le_succ g)) g))
  have hcard : Fintype.card ι ≤ T.card * (g + 1) ^ g := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_image Φ Finset.univ]
    exact Finset.sum_le_card_nsmul _ _ _ hSLeUniv
  have hsub : ∀ e ∈ Finset.range (g ^ 2 + 1),
      ((T.filter fun F : Subfields => finrank ℚ F.1 = e).card : ℝ) ≤
      C (g ^ 2) * ((g + 1) * (m : ℝ) ^ (1 / (g + 1) : ℝ)) := by
    intro e he
    obtain ⟨hfin, hle⟩ := h (g ^ 2) e (Nat.lt_succ_iff.1 (Finset.mem_range.1 he)) (l * m)
        (Nat.mul_pos hl hm)
    refine le_trans ?_ (hle.trans
        (mul_le_mul_of_nonneg_left (powBoundInProof_156 hl hlg hm) (Nat.cast_nonneg _)))
    rw [← Set.ncard_coe_finset]
    refine Nat.cast_le.2 (Set.ncard_le_ncard (fun F hF => ?_) hfin)
    obtain ⟨onePointZMod_41, hSubIdentity_3⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hF)
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 onePointZMod_41
    exact ⟨hSubIdentity_3, CycleTypeRingOfIntegersTheory.CycleTypeUnderTheory.CountingFieldsCondition_6.pDvdMul
        CycleTypeRingOfIntegersTheory.CycleTypeUnderTheory.hunifValuationLeOneIff hl (hz i).1 (hz i).2 hD (hθ i)⟩
  have hmaps : (T : Set Subfields).MapsTo (fun F : Subfields => finrank ℚ F.1)
      (Finset.range (g ^ 2 + 1)) := by
    intro F hF
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hF)
    exact Finset.mem_range.2 (Nat.lt_succ_of_le
        ((CycleTypeRingOfIntegersTheory.CycleTypeUnderTheory.CountingFieldsCondition_6.finrankBound_74 hl (hθ i)).trans
      ((Nat.mul_le_mul hd hlg).trans (sq g).ge)))
  have hT : (T.card : ℝ) ≤ (g + 1) ^ 2 * (C (g ^ 2) * ((g + 1) * (m : ℝ) ^ (1 / (g + 1) : ℝ))) := by
    rw [Finset.card_eq_sum_card_fiberwise hmaps, Nat.cast_sum]
    refine (Finset.sum_le_card_nsmul _ _ _ hsub).trans ?_
    rw [Finset.card_range, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have h0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
    push_cast
    nlinarith
  have h1 : (Fintype.card ι : ℝ) ≤ (T.card : ℝ) * ((g : ℝ) + 1) ^ g := by exact_mod_cast hcard
  refine (h1.trans (mul_le_mul_of_nonneg_right hT (by positivity))).trans (le_of_eq ?_)
  rw [torsionBoundImpl]
  push_cast
  ring

theorem classGroupTorsionWith {C : ℕ → ℕ} (h : NumberFieldFinrankCondition_207 C) : ClassGroupTorsionWith C := by
  intro g l hl hlg K _ _ hd
  classical
  have hbound := h g l hl hlg K {c : ClassGroup (𝓞 K) // c ^ l = 1} (discr K).natAbs
    (fun c => algebraMap (𝓞 K) K (CycleTypeRingOfIntegersTheory.CycleTypeUnderTheory.CountingFieldsCondition_2.gen l c)) hd
        (Int.natAbs_pos.mpr (discr_ne_zero K))
    (fun p _ h => by simpa using Int.natAbs_dvd_natAbs.mpr h)
    (fun c => ⟨by simpa using CycleTypeRingOfIntegersTheory.CycleTypeUnderTheory.CountingFieldsCondition_2.adjoinSimpleNeZero l c,
        CycleTypeRingOfIntegersTheory.CycleTypeUnderTheory.CountingFieldsCondition_2.algebraMapGen _ l c⟩)
    (fun i j h => CycleTypeRingOfIntegersTheory.CycleTypeUnderTheory.CountingFieldsCondition_2.iEqJ_5 l hl i j h)
  have habs : ((discr K).natAbs : ℝ) = |(discr K : ℝ)| := by
    rw [Nat.cast_natAbs, Int.cast_abs]
  rw [Nat.card_eq_fintype_card, ← habs]
  exact hbound

end ExplicitBounds.CountingFieldsBounds.ArithmeticCondition_3
