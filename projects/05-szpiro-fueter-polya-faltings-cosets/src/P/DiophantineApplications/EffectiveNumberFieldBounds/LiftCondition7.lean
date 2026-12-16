module
public import P.DiophantineApplications.EffectiveNumberFieldBounds.ComputableJumpCondition
public import P.DiophantineApplications.RationalDistanceHeights.NatDegreeLeMaxLeft

@[expose] public section

namespace Corollaries.EffectiveNumberFieldBounds

open NumberField Polynomial AbcStatement Arithmetic.V.EffectiveForm

variable {F : Type} [Field F] [NumberField F]

private theorem opensCondition_3 (g : ℕ) : OpensCondition g (0 : F[X]) :=
  ⟨by simp, fun _ => by simp⟩

private theorem opensConditionPolynomial (g : ℕ) : OpensCondition g (1 : F[X]) :=
  ⟨by simp, fun k => by rw [coeff_one]; split_ifs <;> simp⟩

private theorem natDegreeEqOne {K : Type} [Field K] {A B : K[X]} {g : ℕ}
    (hA : A.natDegree ≤ g) (hB : B.natDegree ≤ g) (h : IsCoprime A B) :
    ∃ u v : K[X], u.natDegree ≤ g ∧ v.natDegree ≤ g ∧ u * A + v * B = 1 := by
  have hmax := max_le hA hB
  rcases Nat.eq_zero_or_pos (max A.natDegree B.natDegree) with h0 | hn
  · have hA0Impl : A.natDegree = 0 := Nat.eq_zero_of_le_zero (h0 ▸ le_max_left _ _)
    have hB0 : B.natDegree = 0 := Nat.eq_zero_of_le_zero (h0 ▸ le_max_right _ _)
    obtain ⟨u₀, v₀, huv⟩ := h
    rw [eq_C_of_natDegree_eq_zero hA0Impl, eq_C_of_natDegree_eq_zero hB0] at huv ⊢
    refine ⟨C (u₀.coeff 0), C (v₀.coeff 0), by simp, by simp, ?_⟩
    have h₀ := congr_arg (coeff · 0) huv
    simp only [coeff_add, coeff_mul_C, coeff_one_zero] at h₀
    rw [← C_mul, ← C_mul, ← C_add, h₀, C_1]
  · obtain ⟨u, v, huv, hu, hvImpl⟩ := Corollaries.HeightOneSpectrumIsDedekindDomainTheory.natDegreeLeMaxLeft K A B _ h hn rfl
    exact ⟨u, v, hu.trans (by omega), hvImpl.trans (by omega), huv⟩

theorem liftCondition_138 : LiftCondition_198 := by
  intro G G' hL hC
  have hG (g : ℕ) : G g ≤ G' g := hL.le (i := 1) le_rfl (by norm_num)
  refine ⟨fun g F _ _ A B hA hB hAB => ?_, fun g F _ _ A q hA0Impl hA hALeAdd => ?_⟩
  · obtain ⟨u₀, v₀, minimalPeriodInProof, hv₀, h₀⟩ := natDegreeEqOne hA.1 hB.1 hAB
    obtain ⟨u, v, -, -, hu, hvImpl, h⟩ :=
      hC g g F A B 1 le_rfl hA hB (opensConditionPolynomial g) ⟨u₀, v₀, minimalPeriodInProof, hv₀, h₀⟩
    exact ⟨u, v, hu.mono (hG g), hvImpl.mono (hG g), h⟩
  · have hq : q.natDegree ≤ g := by
      rcases eq_or_ne q 0 with rfl | hq0Impl
      · simp
      · have := hALeAdd.1
        rw [natDegree_mul hA0Impl hq0Impl] at this
        omega
    obtain ⟨u, v, -, -, hu, -, h⟩ := hC g q.natDegree F A 0 (A * q) hq hA (opensCondition_3 g) hALeAdd
      ⟨q, 0, le_rfl, by simp, by ring⟩
    rw [mul_zero, add_zero, mul_comm] at h
    obtain rfl := mul_left_cancel₀ hA0Impl h
    exact hu.mono (hG g)

end Corollaries.EffectiveNumberFieldBounds
