import P.MilnorWoodMethod.FiberDiscriminants.ExpBound

noncomputable section

open Set Filter Polynomial
open scoped LaurentSeries

namespace Arithmetic.MilnorWood.PointedCurveAlgebra
open GenusImpl

variable {A : Subalgebra ℂ ℂ⸨X⸩} {γ k d : ℕ} {φ f : A} {b : Fin k → A} {u : ComputableIrreducibleCondition k d}

private theorem aevalIdentity_692 (hA : OrderEncardCondition A γ) (hφ : CoeffCondition_2 k φ.1) {n : Fin k → ℕ}
    (hb : ∀ a, CoeffCondition_2 (n a) (b a).1) (hn : ∀ (j : ℕ) (z : A), CoeffCondition_2 j z.1 → ∃ a e, e * k + n a = j) (m : ℕ)
    (y : A) (hy : AbsoluteValueMvPolynomialCondition (m - 1) y.1) : ∃ q : Fin k → ℂ[X], y = ∑ a, aeval φ (q a) * b a := by
  classical
  induction m generalizing y with
  | zero => exact ⟨0, by simpa using hA.aEqZero y.2 (by simpa using hy)⟩
  | succ m ih =>
    replace hy : AbsoluteValueMvPolynomialCondition m y.1 := hy.mono (by omega)
    by_cases hc : y.1.coeff (-m) = 0
    · exact ih y (hy.succAevalIff hc)
    obtain ⟨a, e, he⟩ := hn m ((y.1.coeff (-m))⁻¹ • y) (by
      rw [smulDefSubalgebraEq]
      exact ⟨by rw [HahnSeries.coeff_smul, smul_eq_mul, inv_mul_cancel₀ hc], hy.smul _⟩)
    have hz : CoeffCondition_2 m (φ ^ e * b a).1 := he ▸ (hφ.pow e).mul (hb a)
    obtain ⟨q, hq⟩ := ih (y - y.1.coeff (-m) • (φ ^ e * b a)) (by
      rw [Subalgebra.coe_sub, smulDefSubalgebraEq]
      exact hz.coeffInProof_8 hy)
    refine ⟨q + Pi.single a (C (y.1.coeff (-m)) * X ^ e), ?_⟩
    simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib, ← hq]
    rw [Finset.sum_eq_single a (fun a' _ h => by simp [h]) (by simp)]
    simp [Algebra.smul_def, mul_assoc]

theorem existsCoeffConditionMulSucc (hA : OrderEncardCondition A γ) (hk : 0 < k) (hφ : CoeffCondition_2 k φ.1) (hf : CoeffCondition_2 (k + 1) f.1) :
    ∃ (n : Fin k → ℕ) (b : Fin k → A), MonicCoeffConditionInjMulAddModData n (fun a => (b a).1) ∧ BijectiveOfRealCondition φ b := by
  classical
  have hex : ∀ a : Fin k, ∃ n : ℕ, n % k = a ∧ ∃ y : A, CoeffCondition_2 n y.1 := fun a =>
    ⟨a * (k + 1), by rw [Nat.mul_succ, Nat.mul_add_mod', Nat.mod_eq_of_lt a.2], f ^ (a : ℕ), hf.pow a⟩
  choose b hb using fun a => (Nat.find_spec (hex a)).2
  have hn : ∀ a, Nat.find (hex a) % k = a := fun a => (Nat.find_spec (hex a)).1
  have hg : MonicCoeffConditionInjMulAddModData (fun a => Nat.find (hex a)) fun a => (b a).1 :=
    ⟨hb, fun a a' h => Fin.ext ((hn a).symm.trans (Eq.trans h (hn a')))⟩
  refine ⟨_, b, hg, fun y => existsUnique_of_exists_of_unique ?_ fun q q' hq hq' => ?_⟩
  · obtain ⟨m, hm⟩ := existsOrderToNat y.1
    refine aevalIdentity_692 hA hφ hb (fun j z hz => ?_) (m + 1) y (hm.mono (by omega))
    let a : Fin k := ⟨j % k, Nat.mod_lt j hk⟩
    obtain ⟨e, he⟩ := (Nat.modEq_iff_dvd' (Nat.find_min' (hex a) ⟨rfl, z, hz⟩)).1 (hn a)
    have hle : Nat.find (hex a) ≤ j := Nat.find_min' (hex a) ⟨rfl, z, hz⟩
    exact ⟨a, e, by rw [mul_comm, ← he, Nat.sub_add_cancel hle]⟩
  · refine sub_eq_zero.1 (hg.aEqZero hφ ?_)
    have h := congrArg Subtype.val (hq.symm.trans hq')
    simp only [AddSubmonoidClass.coe_finsetSum, Subalgebra.coe_mul, polynomialIdentity_6] at h
    simp only [Pi.sub_apply, map_sub, sub_mul, Finset.sum_sub_distrib, h, sub_self]

end Arithmetic.MilnorWood.PointedCurveAlgebra
