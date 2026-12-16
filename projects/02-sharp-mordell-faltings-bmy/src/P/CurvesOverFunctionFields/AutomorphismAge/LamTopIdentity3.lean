import P.CurvesOverFunctionFields.AutomorphismAge.SchemeSetting
import P.CurvesOverFunctionFields.AutomorphismAge.EtaleCoordinatesRing

noncomputable section

namespace Arithmetic.FunctionFieldCurves.AutomorphismAge

open Module Finset
open scoped NNReal Classical

theorem lamTopIdentity_2 : ArithmeticCondition_41 := by
  intro hS hA hR hO hK hC L _ S G e ζ lam D β hβ
  obtain ⟨-, -, -, hfarImpl, hPar_8, -, -⟩ := hS L S
  obtain ⟨-, -, k1Impl, k2Impl, k3, k4, k5, -⟩ := hK L S G e ζ lam D
  have hf : ∀ β ∈ S.topIdentity, S.signIdentity (S.signIdentity β) = β ∧ S.signIdentity β ∈ S.topIdentity := fun β hβ =>
    have hn := (mem_filter.1 hβ).1
    have h := (hPar_8 D.primInProof β hn).2 hβ
    ⟨(hfarImpl β hn h.1).2.2.1, h.2⟩
  have hfix : ∀ β : S.endInProof, G.submoduleMatrix_2 β.1 → G.π β = β := fun β h => by
    have := h.2.2 β.2
    rwa [((hA L _ (S.X β.1)).1 β.2).1] at this
  have hΛ : 0 < lam β + lam (S.signIdentity β) := Nat.add_pos_left (D.len β (mem_filter.1 hβ).1).1 _
  have he : (0 : ℝ) < e := by exact_mod_cast D.pos
  obtain ⟨c1, -⟩ := hC L S G e ζ lam D β hβ
  refine ⟨fun h1 h2 => ?_, fun h => ?_, fun h h1 h2 => ?_⟩
  · have := c1 1 1 1 (hfix β h1) h1 h2
    rw [((hA L _ (S.X _)).1 _).2, ((hA L _ (S.X _)).1 _).2, one_mul, one_mul] at this
    rw [normLeN, one_le_div he]
    exact_mod_cast Nat.le_of_dvd hΛ (D.prim.dvd_of_pow_eq_one _ this.symm)
  · rw [← (hf _ ((k2Impl β).2.2 hβ)).1, k3 β hβ, hfix _ h, (hf β hβ).1]
  · have h0 : (G.π ^ 2) β = β ∧ (G.π ^ 2) (S.signIdentity β) = S.signIdentity β := by
      rw [pow_two, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ← k3 β hβ]
      by_cases h3 : G.π β = β
      · rw [h3, h3, ← k3 β hβ, h3]
        exact ⟨rfl, rfl⟩
      · have h4 : G.π β = S.signIdentity β := by_contra fun h4 => h (mem_filter.2 ⟨hβ, h3, h4⟩)
        rw [h4, ← k3 β hβ, h4, (hf β hβ).1, h4]
        exact ⟨rfl, rfl⟩
    have one : ∀ γ ∈ S.topIdentity, (G.π ^ 2) γ = γ → (G.submoduleMatrix_2 γ.1 ∨ S.d γ.1 < 5000) →
        ∃ φ n, G.RelativeInequalityAt 2 γ.1 φ ∧ 0 < n ∧ n ≤ 80000 ∧ aevalIdentity_12 φ γ.2 ^ n = 1 := fun γ hγ h5 h6Impl => by
      obtain ⟨φ, hφ⟩ := k4 2 γ.1 (by rw [← (k1Impl 2 γ).1, h5])
      have hp := (k5 2 _ φ hφ).2.2 (mem_filter.1 hγ).2
      have hfin : IsOfFinOrder φ := isOfFinOrder_iff_pow_eq_one.2 ⟨e, D.pos, hp.pow⟩
      have ha : arithmeticActionImpl φ γ.2 = γ.2 := by
        have := (hφ.2.2 γ.2).symm.trans h5
        obtain ⟨i, P⟩ := γ
        simpa using this
      refine ⟨φ, orderOf φ, hφ, hfin.orderOf_pos, ?_, (hR L _ φ _ hfin ha).pow_eq_one⟩
      rcases h6Impl with h6Impl | h6Impl
      · rw [← (k5 2 _ φ hφ).1 _ ((k5 1 _ 1 h6Impl).2.1 2), one_pow, orderOf_one]
        norm_num
      · have : orderOf φ ≤ 16 * (S.d γ.1).toNat := hO L _ _ _ φ e ζ _ _ hp
        omega
    obtain ⟨φ, n, a1, a2, a3, a4Impl⟩ := one β hβ h0.1 h1
    obtain ⟨φ', n', b1Impl, b2Impl, b3Impl, b4Impl⟩ := one _ (hf β hβ).2 h0.2 h2
    have h7 : ζ ^ (2 * (lam β + lam (S.signIdentity β)) * (n * n')) = 1 := by
      rw [pow_mul, ← c1 2 φ φ' h0.1 a1 b1Impl, mul_pow, pow_mul, a4Impl, mul_comm n, pow_mul, b4Impl]
      simp
    have h8Impl := Nat.le_of_dvd (by positivity) (D.prim.dvd_of_pow_eq_one _ h7)
    have h9Impl : e ≤ (lam β + lam (S.signIdentity β)) * 10 ^ 11 := by
      have := Nat.mul_le_mul_left (2 * (lam β + lam (S.signIdentity β))) (Nat.mul_le_mul a3 b3Impl)
      omega
    rw [normLeN, div_le_div_iff₀ (by norm_num) he, one_mul]
    exact_mod_cast h9Impl

end Arithmetic.FunctionFieldCurves.AutomorphismAge
