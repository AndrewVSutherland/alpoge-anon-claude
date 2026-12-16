module
public import P.GaloisReductionEstimates.PrimeDigitCones.DigitsCore
public import P.GaloisReductionEstimates.PrimeDigitCones.DivLeDivIffLe
public import P.GaloisReductionEstimates.PrimeDigitCones.Submodule

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry

theorem zModLeSubmodule_2 {q₁ qYImpl : ℕ} [NeZero q₁] [NeZero qYImpl] {X : MixedSampleSpace → ZMod q₁} {Y : MixedSampleSpace → ZMod qYImpl}
    (hXY : IsUniformLocal (pairVariables X Y)) (m : ℕ) [NeZero m] (hm₁ : m ≤ q₁) (hMBound_7 : m ≤ qYImpl) :
    ∃ E₆ E' : MixedSampleSpace → ZMod m, IsUniformLocal (pairVariables E₆ E') ∧
      Indep E' (pairVariables (lieLeNorm (mvPolynomialPolynomial_2 X fun ω => 6 * lieLeNorm Y ω)) E₆) ∧
      eventProbability (fun ω => E₆ ω ≠ submoduleInProof_2 m (lieLeNorm (mvPolynomialPolynomial_2 X fun ω => 6 * lieLeNorm Y ω)) ω) ≤ (m : ℝ) / q₁ ∧
      eventProbability (fun ω => E' ω ≠ submoduleInProof_2 m (lieLeNorm Y) ω) ≤ (m : ℝ) / qYImpl := by
  classical
  obtain ⟨hX, hY, hIndepEqIndepIff⟩ := indepIff.1 hXY
  set Z : MixedSampleSpace → ZMod q₁ := mvPolynomialPolynomial_2 X fun ω => 6 * lieLeNorm Y ω with spaceInProof_38
  have hZImpl : IsUniformLocal Z ∧ Indep Z Y := by
    exact Indep.mvPolynomialDvdAeval hX hIndepEqIndepIff fun y : ZMod qYImpl => Equiv.addRight (((6 : ℤ) * ((y.val : ℕ) : ℤ) : ℤ) : ZMod q₁)
  obtain ⟨naturalInProof_61, arithmeticCondition_177, hZMod_21⟩ := isRatLeSqrt (ZMod m) hXY.1
  obtain ⟨F', hF', hHFZMod⟩ := isRatLeSqrt (ZMod m) (hXY.1.evalEqZero arithmeticCondition_177.1)
  have hA : IsUniformLocal (pairVariables (pairVariables Z Y) naturalInProof_61) := by
    refine indepIff.2 ⟨indepIff.2 ⟨hZImpl.1, hY, hZImpl.2⟩, arithmeticCondition_177, ?_⟩
    refine (hZMod_21.symm).mono ?_ (ExportDependsOnTheory.submoduleInjectiveSubmodule _)
    intro ω ω' e
    simp only [pairVariables, Prod.mk.injEq] at e ⊢
    simp [spaceInProof_38, mvPolynomialPolynomial_2, lieLeNorm, e.1, e.2]
  have hB : IsUniformLocal (pairVariables (pairVariables (pairVariables Z Y) naturalInProof_61) F') := by
    refine indepIff.2 ⟨hA, hF', ?_⟩
    refine (hHFZMod.symm).mono ?_ (ExportDependsOnTheory.submoduleInjectiveSubmodule _)
    intro ω ω' e
    simp only [pairVariables, Prod.mk.injEq] at e ⊢
    simp [spaceInProof_38, mvPolynomialPolynomial_2, lieLeNorm, e.1.1, e.1.2, e.2]
  let eqv : ((ZMod q₁ × ZMod qYImpl) × ZMod m) × ZMod m ≃ (ZMod qYImpl × ZMod m) × (ZMod q₁ × ZMod m) :=
    { toFun := fun x => ((x.1.1.2, x.2), (x.1.1.1, x.1.2))
      invFun := fun y => (((y.2.1, y.1.1), y.2.2), y.1.2)
      left_inv := fun x => rfl
      right_inv := fun y => rfl }
  have hC : IsUniformLocal (pairVariables (pairVariables Y F') (pairVariables Z naturalInProof_61)) := by
    have := ExportDependsOnTheory.submoduleIndep hB eqv
    exact this
  obtain ⟨edgeInProof_8, hZF, hind⟩ := indepIff.1 hC
  obtain ⟨-, -, hIndepIff_42⟩ := indepIff.1 hZF
  obtain ⟨-, -, hIndepIff_36⟩ := indepIff.1 edgeInProof_8
  have hψ : ∀ c : ZMod m, ∃ v, v < m ∧ ((v : ℕ) : ZMod m) = c ∧ ∀ v', v' < m → ((v' : ℕ) : ZMod m) = c → v' = v := by
    intro c
    refine ⟨c.val, ZMod.val_lt c, ZMod.natCast_zmod_val c, fun v' hv' e => ?_⟩
    rw [← e, ZMod.val_natCast_of_lt hv']
  have hm0 : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  set E₆ := MeasureRealUnionCardBijTheory.submoduleInProof_212 m (q₁ / m) (fun v : ℕ => (v : ZMod m)) Z naturalInProof_61 with hModularFormDistinct
  set E' := MeasureRealUnionCardBijTheory.submoduleInProof_212 m (qYImpl / m) (fun v : ℕ => (v : ZMod m)) Y F' with hEImpl
  have u₆ : IsUniformLocal E₆ := MeasureRealUnionCardBijTheory.submoduleInProof_203 (ZMod.card m) (Nat.mul_div_le q₁ m) hψ hZImpl.1 arithmeticCondition_177 hIndepIff_42
  have u' : IsUniformLocal E' := MeasureRealUnionCardBijTheory.submoduleInProof_203 (ZMod.card m) (Nat.mul_div_le qYImpl m) hψ hY hF' hIndepIff_36
  have f₆ : IsDeterminedBy (pairVariables (lieLeNorm Z) E₆) (pairVariables Z naturalInProof_61) := by
    intro ω ω' e
    simp only [pairVariables, Prod.mk.injEq] at e ⊢
    simp [hModularFormDistinct, MeasureRealUnionCardBijTheory.submoduleInProof_212, lieLeNorm, e.1, e.2]
  have f' : IsDeterminedBy E' (pairVariables Y F') := by
    intro ω ω' e
    simp only [pairVariables, Prod.mk.injEq] at e
    simp [hEImpl, MeasureRealUnionCardBijTheory.submoduleInProof_212, e.1, e.2]
  have linearIndependentInProof_55 : Indep E' (pairVariables (lieLeNorm Z) E₆) := hind.mono f' f₆
  have hIndepEqMono_20 : Indep E₆ E' := (linearIndependentInProof_55.mono (ExportDependsOnTheory.submoduleInjectiveSubmodule _) (ExportDependsOnTheory.submoduleInjective_2 (lieLeNorm Z) E₆)).symm
  refine ⟨E₆, E', indepIff.2 ⟨u₆, u', hIndepEqMono_20⟩, linearIndependentInProof_55, ?_, ?_⟩
  · refine (MeasureRealUnionCardBijTheory.measureRealMonoMeasureNeTopLe (B := fun ω => m * (q₁ / m) ≤ (Z ω).val) fun ω h => ?_).trans ?_
    · by_contra hlt
      push_neg at hlt
      apply h
      rw [hModularFormDistinct, MeasureRealUnionCardBijTheory.submoduleIdentity_41 hlt]
      simp [submoduleInProof_2, lieLeNorm, ZMod.natCast_mod]
    · rw [MeasureRealUnionCardBijTheory.subIdentity_28 hZImpl.1 (Nat.mul_div_le q₁ m)]
      have h1 : q₁ - m * (q₁ / m) < m := by
        have := Nat.mod_lt q₁ hm0
        rw [← Nat.mod_eq_sub_mul_div] at *
        omega
      have hq : (0 : ℝ) < q₁ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q₁)
      rw [div_le_div_iff_of_pos_right hq]
      exact_mod_cast h1.le
  · refine (MeasureRealUnionCardBijTheory.measureRealMonoMeasureNeTopLe (B := fun ω => m * (qYImpl / m) ≤ (Y ω).val) fun ω h => ?_).trans ?_
    · by_contra hlt
      push_neg at hlt
      apply h
      rw [hEImpl, MeasureRealUnionCardBijTheory.submoduleIdentity_41 hlt]
      simp [submoduleInProof_2, lieLeNorm, ZMod.natCast_mod]
    · rw [MeasureRealUnionCardBijTheory.subIdentity_28 hY (Nat.mul_div_le qYImpl m)]
      have h1 : qYImpl - m * (qYImpl / m) < m := by
        have := Nat.mod_lt qYImpl hm0
        rw [← Nat.mod_eq_sub_mul_div] at *
        omega
      have hq : (0 : ℝ) < qYImpl := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne qYImpl)
      rw [div_le_div_iff_of_pos_right hq]
      exact_mod_cast h1.le

theorem zModLeSubmodule_3 {q₁ qYImpl : ℕ} [NeZero q₁] [NeZero qYImpl] {X : MixedSampleSpace → ZMod q₁} {Y : MixedSampleSpace → ZMod qYImpl}
    (hXY : IsUniformLocal (pairVariables X Y)) {m : ℕ} [NeZero m] {E₆ E' : MixedSampleSpace → ZMod m} (v : ℕ) (hvImpl : v ≤ 6) :
    eventProbability (fun ω => E₆ ω - ((6 - v : ℕ) : ZMod m) * E' ω ≠ submoduleInProof_2 m (lieLeNorm (mvPolynomialPolynomial_2 X fun ω => (v : ℤ) * lieLeNorm Y ω)) ω) ≤
      eventProbability (fun ω => E₆ ω ≠ submoduleInProof_2 m (lieLeNorm (mvPolynomialPolynomial_2 X fun ω => 6 * lieLeNorm Y ω)) ω) +
        eventProbability (fun ω => E' ω ≠ submoduleInProof_2 m (lieLeNorm Y) ω) + 12 * (qYImpl : ℝ) / q₁ := by
  classical
  obtain ⟨hX, -, -⟩ := indepIff.1 hXY
  have hcast : ∀ (a : ZMod q₁) (y c : ℕ), a.val + c * y < q₁ →
      (a + (((c : ℤ) * (y : ℤ) : ℤ) : ZMod q₁)).val = a.val + c * y := by
    intro a y c h
    have e : a + (((c : ℤ) * (y : ℤ) : ℤ) : ZMod q₁) = ((a.val + c * y : ℕ) : ZMod q₁) := by
      rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val]
      push_cast
      ring
    rw [e, ZMod.val_natCast_of_lt h]
  have key : ∀ ω, E₆ ω - ((6 - v : ℕ) : ZMod m) * E' ω ≠ submoduleInProof_2 m (lieLeNorm (mvPolynomialPolynomial_2 X fun ω => (v : ℤ) * lieLeNorm Y ω)) ω →
      (E₆ ω ≠ submoduleInProof_2 m (lieLeNorm (mvPolynomialPolynomial_2 X fun ω => 6 * lieLeNorm Y ω)) ω ∨ E' ω ≠ submoduleInProof_2 m (lieLeNorm Y) ω) ∨
        q₁ - 6 * qYImpl ≤ (X ω).val := by
    intro ω h
    by_contra hc
    simp only [not_or, ne_eq, not_not, not_le] at hc
    obtain ⟨⟨h₆, h'⟩, hlt⟩ := hc
    apply h
    have hy : (Y ω).val < qYImpl := ZMod.val_lt _
    have hvy : v * (Y ω).val ≤ 6 * (Y ω).val := Nat.mul_le_mul_right _ hvImpl
    have hw : (X ω).val + 6 * (Y ω).val < q₁ := by omega
    have hwv : (X ω).val + v * (Y ω).val < q₁ := by omega
    have v6 : (mvPolynomialPolynomial_2 X (fun ω => 6 * lieLeNorm Y ω) ω).val = (X ω).val + 6 * (Y ω).val := by
      show (X ω + ((6 * ((Y ω).val : ℤ) : ℤ) : ZMod q₁)).val = _
      simpa only [Nat.cast_ofNat] using hcast (X ω) (Y ω).val 6 hw
    have morGt : (mvPolynomialPolynomial_2 X (fun ω => (v : ℤ) * lieLeNorm Y ω) ω).val = (X ω).val + v * (Y ω).val := by
      show (X ω + (((v : ℤ) * ((Y ω).val : ℤ) : ℤ) : ZMod q₁)).val = _
      exact hcast (X ω) (Y ω).val v hwv
    rw [h₆, h']
    show (((mvPolynomialPolynomial_2 X (fun ω => 6 * lieLeNorm Y ω) ω).val : ℤ) : ZMod m) -
        ((6 - v : ℕ) : ZMod m) * (((Y ω).val : ℤ) : ZMod m) =
      (((mvPolynomialPolynomial_2 X (fun ω => (v : ℤ) * lieLeNorm Y ω) ω).val : ℤ) : ZMod m)
    rw [v6, morGt]
    push_cast [Nat.cast_sub hvImpl]
    ring
  have hW : eventProbability (fun ω => q₁ - 6 * qYImpl ≤ (X ω).val) ≤ 12 * (qYImpl : ℝ) / q₁ := by
    rw [MeasureRealUnionCardBijTheory.subIdentity_28 hX (Nat.sub_le q₁ (6 * qYImpl))]
    have hq : (0 : ℝ) < q₁ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q₁)
    rw [div_le_div_iff_of_pos_right hq]
    have h12 : q₁ - (q₁ - 6 * qYImpl) ≤ 12 * qYImpl := by omega
    exact_mod_cast h12
  exact (MeasureRealUnionCardBijTheory.measureRealMonoMeasureNeTopLe key).trans ((MeasureRealUnionCardBijTheory.addBound_33 _ _).trans
    (add_le_add (MeasureRealUnionCardBijTheory.addBound_33 _ _) hW))

end ZeroFreeHalfPlane
