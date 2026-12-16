import P.MilnorWoodMethod.LaurentPlaneModels.Isomorphic

noncomputable section

open Set Filter Polynomial
open scoped LaurentSeries

namespace Arithmetic.MilnorWood.PointedCurveAlgebra
open GenusImpl

variable {R : Type} [CommRing R] {k : ℕ}

structure MonicCoeffConditionInjMulAddModData (n : Fin k → ℕ) (b : Fin k → R⸨X⸩) : Prop where
  monic : ∀ a, CoeffCondition_2 (n a) (b a)
  inj : ∀ a a', n a ≡ n a' [MOD k] → a = a'

variable {φ f : R⸨X⸩} {n : Fin k → ℕ} {b : Fin k → R⸨X⸩} {q : Fin k → R[X]} {m : ℤ}

private theorem aevalEqUniv_2 (φ : R⸨X⸩) (b : Fin k → R⸨X⸩) (q : Fin k → R[X]) (e : ℕ) :
    ∃ N, e < N ∧ ∑ a, aeval φ (q a) * b a =
      ∑ p ∈ Finset.univ ×ˢ Finset.range N, (q p.1).coeff p.2 • (φ ^ p.2 * b p.1) := by
  refine ⟨(Finset.univ.sup fun a => (q a).natDegree) + e + 1, by omega, ?_⟩
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl fun a ha => ?_
  have := Finset.le_sup (f := fun a => (q a).natDegree) ha
  rw [aevalEqRange_2 φ (n := (Finset.univ.sup fun a => (q a).natDegree) + e + 1) (by omega), Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => mulIdentity_302 _ _ _

private theorem MonicCoeffConditionInjMulAddModData.injectiveAlgebraMap (hb : MonicCoeffConditionInjMulAddModData n b) :
    Function.Injective fun p : Fin k × ℕ => p.2 * k + n p.1 := by
  rintro ⟨a, e⟩ ⟨a', e'⟩ h
  simp only at h
  obtain rfl : a = a' := hb.inj a a' (by
    have := congrArg (· % k) h
    simpa only [Nat.ModEq, Nat.mul_add_mod_of_lt, Nat.mul_add_mod'] using this)
  rw [Nat.eq_of_mul_eq_mul_right a.pos (Nat.add_right_cancel h)]

theorem MonicCoeffConditionInjMulAddModData.coeffEqZero_2 (hb : MonicCoeffConditionInjMulAddModData n b) (hφ : CoeffCondition_2 k φ) (h : AbsoluteValueMvPolynomialCondition m (∑ a, aeval φ (q a) * b a))
    {a : Fin k} {e : ℕ} (hm : m < (e * k + n a : ℕ)) : (q a).coeff e = 0 := by
  obtain ⟨N, hN, h'⟩ := aevalEqUniv_2 φ b q e
  rw [h'] at h
  exact valueEqZero_614 hb.injectiveAlgebraMap.injOn (fun p _ => (hφ.pow p.2).mul (hb.monic p.1)) h (a, e)
    (by simpa using hN) hm

theorem MonicCoeffConditionInjMulAddModData.qExpansionIdentity (hb : MonicCoeffConditionInjMulAddModData n b) (hφ : CoeffCondition_2 k φ) {a : Fin k} {e : ℕ}
    (h : AbsoluteValueMvPolynomialCondition (e * k + n a : ℕ) (∑ a, aeval φ (q a) * b a)) :
    (∑ a, aeval φ (q a) * b a).coeff (-(e * k + n a : ℕ)) = (q a).coeff e := by
  obtain ⟨N, hN, h'⟩ := aevalEqUniv_2 φ b q e
  rw [h']
  exact coeffIdentity_43 hb.injectiveAlgebraMap.injOn (fun p _ => (hφ.pow p.2).mul (hb.monic p.1)) (i := (a, e))
    (by simpa using hN) fun p _ hp => hb.coeffEqZero_2 hφ h (Int.ofNat_lt.2 hp)

theorem MonicCoeffConditionInjMulAddModData.aEqZero (hb : MonicCoeffConditionInjMulAddModData n b) (hφ : CoeffCondition_2 k φ) (h : ∑ a, aeval φ (q a) * b a = 0) : q = 0 := by
  ext a e
  exact hb.coeffEqZero_2 (m := -1) hφ (h ▸ AbsoluteValueMvPolynomialCondition.aevalIff) (by omega)

private theorem aIdentity_162 {a a' : Fin k} (h : a * (k + 1) ≡ a' * (k + 1) [MOD k]) : a = a' :=
  Fin.ext (by simpa only [Nat.ModEq, Nat.mul_succ, Nat.mul_add_mod', Nat.mod_eq_of_lt a.2, Nat.mod_eq_of_lt a'.2]
    using h)

theorem addGtPow_2 (hf : CoeffCondition_2 (k + 1) f) : MonicCoeffConditionInjMulAddModData (fun j : Fin k => j * (k + 1)) fun j => f ^ (j : ℕ) :=
  ⟨fun j => hf.pow j, fun _ _ => aIdentity_162⟩

theorem addGt_98 {l : ℕ} (hb : ∀ a : Fin k, CoeffCondition_2 (l + a) (b a)) : MonicCoeffConditionInjMulAddModData (fun a : Fin k => l + a) b :=
  ⟨hb, fun a a' h => Fin.ext (Nat.ModEq.eq_of_lt_of_lt (Nat.ModEq.add_left_cancel' l h) a.2 a'.2)⟩

def expBound (p : CardZModCondition k) : ℕ := p.1.1 * k + p.1.2 * (k + 1)

theorem injectiveExpBound : Function.Injective (expBound : CardZModCondition k → ℕ) := by
  rintro ⟨⟨i, j⟩, _⟩ ⟨⟨i', j'⟩, _⟩ h
  simp only [expBound] at h
  obtain rfl : j = j' := aIdentity_162 (by
    have := congrArg (· % k) h
    simpa only [Nat.ModEq, Nat.mul_add_mod'] using this)
  obtain rfl : i = i' := Fin.ext (Nat.eq_of_mul_eq_mul_right j.pos (Nat.add_right_cancel h))
  rfl

theorem coeffCondition_17 (hφ : CoeffCondition_2 k φ) (hf : CoeffCondition_2 (k + 1) f) (p : CardZModCondition k) :
    CoeffCondition_2 (expBound p) (φ ^ (p.1.1 : ℕ) * f ^ (p.1.2 : ℕ)) :=
  (hφ.pow _).mul (hf.pow _)

end Arithmetic.MilnorWood.PointedCurveAlgebra
