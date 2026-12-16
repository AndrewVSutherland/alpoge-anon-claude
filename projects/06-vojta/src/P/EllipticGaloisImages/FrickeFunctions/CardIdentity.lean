module
public import P.EllipticGaloisImages.FrickeFunctions.PrimeZModCondition

@[expose] public section

namespace Corollaries

open UpperHalfPlane Real Complex Filter Topology
open scoped MatrixGroups

private lemma upperHalfPlaneIff (g : SL(2, ℤ)) :
    g • UpperHalfPlane.I = UpperHalfPlane.I ↔ g 0 0 = g 1 1 ∧ g 0 1 = -g 1 0 := by
  have hdetImpl : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    rw [← Matrix.det_fin_two]; exact g.det_coe
  have hden : ((g 1 0 : ℂ) * Complex.I + (g 1 1 : ℂ)) ≠ 0 := by
    intro h
    have h1 := congrArg Complex.re h
    have h2 := congrArg Complex.im h
    simp only [Fin.isValue, add_re, mul_re, intCast_re, Complex.I_re, mul_zero, intCast_im,
      Complex.I_im, mul_one, sub_self, zero_add, zero_re, Int.cast_eq_zero, add_im, mul_im,
      add_zero, zero_im] at h1 h2
    rw [h1, h2] at hdetImpl
    simp at hdetImpl
  rw [UpperHalfPlane.ext_iff, coe_specialLinearGroup_apply, coe_I]
  simp only [eq_intCast, Complex.ofReal_intCast]
  rw [div_eq_iff hden, Complex.ext_iff]
  simp only [Fin.isValue, add_re, mul_re, intCast_re, Complex.I_re, mul_zero, intCast_im,
    Complex.I_im, mul_one, sub_self, zero_add, zero_mul, add_im, mul_im, add_zero, one_mul,
    zero_sub, Int.cast_inj]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h2, by exact_mod_cast h1⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by exact_mod_cast h2, h1⟩

private lemma upperHalfPlaneIffModularGroup (g : SL(2, ℤ)) :
    g • UpperHalfPlane.I = UpperHalfPlane.I ↔
      g ∈ ({1, -1, ModularGroup.S, -ModularGroup.S} : Finset SL(2, ℤ)) := by
  classical
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro h
    obtain ⟨sumBound, hbc⟩ := (upperHalfPlaneIff g).1 h
    have hdetImpl : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
      rw [← Matrix.det_fin_two]; exact g.det_coe
    rw [← sumBound, hbc] at hdetImpl
    have ha1Impl : g 0 0 ≤ 1 := by nlinarith [sq_nonneg (g 1 0)]
    have ha2Impl : -1 ≤ g 0 0 := by nlinarith [sq_nonneg (g 1 0)]
    have hc1 : g 1 0 ≤ 1 := by nlinarith [sq_nonneg (g 0 0)]
    have hc2Impl : -1 ≤ g 1 0 := by nlinarith [sq_nonneg (g 0 0)]
    have fIdentity : ∀ M : SL(2, ℤ), M 0 0 = g 0 0 → M 0 1 = g 0 1 → M 1 0 = g 1 0 →
        M 1 1 = g 1 1 → g = M := by
      intro M h00Impl h01Impl h10Impl h11Impl
      ext i j
      fin_cases i <;> fin_cases j <;> simp [h00Impl, h01Impl, h10Impl, h11Impl]
    interval_cases hA : g 0 0 <;> interval_cases hC : g 1 0 <;> simp at hdetImpl
    · exact Or.inr (Or.inl (fIdentity _ (by simp) (by simp [hbc]) (by simp) (by simp [← sumBound])))
    · exact Or.inr (Or.inr (Or.inr (fIdentity _ (by simp [ModularGroup.coe_S])
        (by simp [ModularGroup.coe_S, hbc]) (by simp [ModularGroup.coe_S])
        (by simp [ModularGroup.coe_S, ← sumBound]))))
    · exact Or.inr (Or.inr (Or.inl (fIdentity _ (by simp [ModularGroup.coe_S])
        (by simp [ModularGroup.coe_S, hbc]) (by simp [ModularGroup.coe_S])
        (by simp [ModularGroup.coe_S, ← sumBound]))))
    · exact Or.inl (fIdentity _ (by simp) (by simp [hbc]) (by simp) (by simp [← sumBound]))
  · rintro (rfl | rfl | rfl | rfl)
    · exact one_smul _ _
    · rw [ModularGroup.SL_neg_smul, one_smul]
    · rw [upperHalfPlaneIff, ModularGroup.coe_S]; simp
    · rw [ModularGroup.SL_neg_smul, upperHalfPlaneIff, ModularGroup.coe_S]; simp

theorem cardIdentity_75 :
    Nat.card {g : SL(2, ℤ) // g • UpperHalfPlane.I = UpperHalfPlane.I} = 4 := by
  classical
  rw [Nat.card_congr (Equiv.subtypeEquivRight upperHalfPlaneIffModularGroup), Nat.card_eq_fintype_card,
    Fintype.card_coe]
  decide

end Corollaries
