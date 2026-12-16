module
public import P.DiophantineApplications.AbcStatementSettings.Pair

@[expose] public section

noncomputable section

namespace Arithmetic.V.PairForm.NumDivDenomAlgebraMapXTheory
open Polynomial

theorem algebraMapIdentity_179 (a : ℚ) :
    algebraMap ℚ[X] (RatFunc ℚ) (C a) = algebraMap ℚ (RatFunc ℚ) a := by
  rw [IsScalarTower.algebraMap_apply ℚ ℚ[X] (RatFunc ℚ), Polynomial.algebraMap_eq]

theorem algebraMapNeZero_5 {p : ℚ[X]} (hp : p ≠ 0) : algebraMap ℚ[X] (RatFunc ℚ) p ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective ℚ[X] (RatFunc ℚ))).mpr hp

theorem ratFuncNeZero_3 : (RatFunc.X : RatFunc ℚ) - 1 ≠ 0 := by
  rw [← RatFunc.algebraMap_X, ← map_one (algebraMap ℚ[X] (RatFunc ℚ)), ← map_sub]
  exact algebraMapNeZero_5 (by simpa using X_sub_C_ne_zero (1 : ℚ))

def ratFunc_79 (p q : ℚ[X]) : RatFunc ℚ :=
  (algebraMap ℚ[X] (RatFunc ℚ) (derivative p) * algebraMap ℚ[X] (RatFunc ℚ) q -
    algebraMap ℚ[X] (RatFunc ℚ) p * algebraMap ℚ[X] (RatFunc ℚ) (derivative q)) /
    algebraMap ℚ[X] (RatFunc ℚ) q ^ 2

def ratFunc_72 (f : RatFunc ℚ) : RatFunc ℚ := ratFunc_79 f.num f.denom

theorem ratFuncIdentity_18 {p q p₁ q₁ : ℚ[X]} (hq : q ≠ 0) (hq₁ : q₁ ≠ 0) (h : p * q₁ = p₁ * q) :
    ratFunc_79 p q = ratFunc_79 p₁ q₁ := by
  have e2 : derivative p * q₁ + p * derivative q₁ = derivative p₁ * q + p₁ * derivative q := by
    have := congrArg derivative h
    rwa [derivative_mul, derivative_mul] at this
  have E1Impl := congrArg (algebraMap ℚ[X] (RatFunc ℚ)) h
  have E2 := congrArg (algebraMap ℚ[X] (RatFunc ℚ)) e2
  simp only [map_mul, map_add] at E1Impl E2
  unfold ratFunc_79
  rw [div_eq_div_iff (pow_ne_zero _ (algebraMapNeZero_5 hq)) (pow_ne_zero _ (algebraMapNeZero_5 hq₁))]
  linear_combination (algebraMap ℚ[X] (RatFunc ℚ) q * algebraMap ℚ[X] (RatFunc ℚ) q₁) * E2 -
    (algebraMap ℚ[X] (RatFunc ℚ) (derivative q₁) * algebraMap ℚ[X] (RatFunc ℚ) q +
      algebraMap ℚ[X] (RatFunc ℚ) (derivative q) * algebraMap ℚ[X] (RatFunc ℚ) q₁) * E1Impl

theorem ratFuncIdentity_12 (p : ℚ[X]) {q : ℚ[X]} (hq : q ≠ 0) :
    ratFunc_72 (algebraMap ℚ[X] (RatFunc ℚ) p / algebraMap ℚ[X] (RatFunc ℚ) q) = ratFunc_79 p q := by
  apply ratFuncIdentity_18 (RatFunc.denom_ne_zero _) hq
  apply IsFractionRing.injective ℚ[X] (RatFunc ℚ)
  have h1 := RatFunc.num_div_denom (algebraMap ℚ[X] (RatFunc ℚ) p / algebraMap ℚ[X] (RatFunc ℚ) q)
  rw [div_eq_div_iff (algebraMapNeZero_5 (RatFunc.denom_ne_zero _)) (algebraMapNeZero_5 hq)] at h1
  rw [map_mul, map_mul]
  exact h1

theorem ratFuncIdentity_6 (f : RatFunc ℚ) :
    ratFunc_72 f = ratFunc_79 f.num f.denom := rfl

theorem ratFuncIdentity_7 (a b c e : ℚ[X]) (hb : b ≠ 0) (he : e ≠ 0) :
    ratFunc_79 (a * e + b * c) (b * e) = ratFunc_79 a b + ratFunc_79 c e := by
  have hb' := algebraMapNeZero_5 hb
  have heImpl := algebraMapNeZero_5 he
  unfold ratFunc_79
  simp only [map_mul, map_add, derivative_mul, derivative_add]
  field_simp
  ring

theorem ratFuncEqAlgebraMap_3 (a b c e : ℚ[X]) (hb : b ≠ 0) (he : e ≠ 0) :
    ratFunc_79 (a * c) (b * e) =
      algebraMap ℚ[X] (RatFunc ℚ) a / algebraMap ℚ[X] (RatFunc ℚ) b * ratFunc_79 c e +
        algebraMap ℚ[X] (RatFunc ℚ) c / algebraMap ℚ[X] (RatFunc ℚ) e * ratFunc_79 a b := by
  have hb' := algebraMapNeZero_5 hb
  have heImpl := algebraMapNeZero_5 he
  unfold ratFunc_79
  simp only [map_mul, map_add, derivative_mul]
  field_simp
  ring

theorem ratFuncIdentity_21 (f g : RatFunc ℚ) : ratFunc_72 (f + g) = ratFunc_72 f + ratFunc_72 g := by
  have hf := RatFunc.num_div_denom f
  have hg := RatFunc.num_div_denom g
  have hb := algebraMapNeZero_5 (RatFunc.denom_ne_zero f)
  have he := algebraMapNeZero_5 (RatFunc.denom_ne_zero g)
  have hsum : f + g = algebraMap ℚ[X] (RatFunc ℚ) (f.num * g.denom + f.denom * g.num) /
      algebraMap ℚ[X] (RatFunc ℚ) (f.denom * g.denom) := by
    conv_lhs => rw [← hf, ← hg]
    rw [div_add_div _ _ hb he, map_add, map_mul, map_mul, map_mul]
  rw [hsum, ratFuncIdentity_12 _ (mul_ne_zero (RatFunc.denom_ne_zero f) (RatFunc.denom_ne_zero g)),
    ratFuncIdentity_7 _ _ _ _ (RatFunc.denom_ne_zero f) (RatFunc.denom_ne_zero g)]
  rfl

theorem ratFuncIdentity_13 (f g : RatFunc ℚ) :
    ratFunc_72 (f * g) = f * ratFunc_72 g + g * ratFunc_72 f := by
  have hf := RatFunc.num_div_denom f
  have hg := RatFunc.num_div_denom g
  have hprodImpl : f * g = algebraMap ℚ[X] (RatFunc ℚ) (f.num * g.num) /
      algebraMap ℚ[X] (RatFunc ℚ) (f.denom * g.denom) := by
    conv_lhs => rw [← hf, ← hg]
    rw [div_mul_div_comm, map_mul, map_mul]
  rw [hprodImpl, ratFuncIdentity_12 _ (mul_ne_zero (RatFunc.denom_ne_zero f) (RatFunc.denom_ne_zero g)),
    ratFuncEqAlgebraMap_3 _ _ _ _ (RatFunc.denom_ne_zero f) (RatFunc.denom_ne_zero g), hf, hg]
  rfl

theorem ratFuncEqZero_4 (r : ℚ) : ratFunc_72 (algebraMap ℚ (RatFunc ℚ) r) = 0 := by
  have h : algebraMap ℚ (RatFunc ℚ) r = algebraMap ℚ[X] (RatFunc ℚ) (C r) / algebraMap ℚ[X] (RatFunc ℚ) 1 := by
    rw [map_one, div_one, algebraMapIdentity_179]
  rw [h, ratFuncIdentity_12 _ one_ne_zero]
  simp [ratFunc_79]

def derivationRatFunc : Derivation ℚ (RatFunc ℚ) (RatFunc ℚ) :=
  Derivation.mk'
    { toFun := ratFunc_72
      map_add' := ratFuncIdentity_21
      map_smul' := fun r f => by
        rw [Algebra.smul_def, ratFuncIdentity_13, ratFuncEqZero_4, mul_zero, add_zero,
          RingHom.id_apply, Algebra.smul_def] }
    (fun f g => by
      show ratFunc_72 (f * g) = f • ratFunc_72 g + g • ratFunc_72 f
      rw [ratFuncIdentity_13, smul_eq_mul, smul_eq_mul])

theorem ratFuncIdentity_11 (f : RatFunc ℚ) : derivationRatFunc f = ratFunc_72 f := rfl

theorem ratFuncEqOne_4 : derivationRatFunc RatFunc.X = 1 := by
  have h : (RatFunc.X : RatFunc ℚ) = algebraMap ℚ[X] (RatFunc ℚ) X / algebraMap ℚ[X] (RatFunc ℚ) 1 := by
    rw [map_one, div_one, RatFunc.algebraMap_X]
  rw [ratFuncIdentity_11, h, ratFuncIdentity_12 _ one_ne_zero]
  simp [ratFunc_79]

theorem algebraMapEqZero_5 (D : Derivation ℚ (RatFunc ℚ) (RatFunc ℚ)) (hD : D RatFunc.X = 0)
    (p : ℚ[X]) : D (algebraMap ℚ[X] (RatFunc ℚ) p) = 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq, add_zero]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, RatFunc.algebraMap_X, algebraMapIdentity_179,
      Derivation.leibniz, Derivation.leibniz_pow, hD, Derivation.map_algebraMap]
    simp

theorem dEqZero (D : Derivation ℚ (RatFunc ℚ) (RatFunc ℚ)) (hD : D RatFunc.X = 0)
    (f : RatFunc ℚ) : D f = 0 := by
  have hb := algebraMapNeZero_5 (RatFunc.denom_ne_zero f)
  have h1 := (div_eq_iff hb).mp (RatFunc.num_div_denom f)
  have h2 := congrArg D h1
  rw [Derivation.leibniz, algebraMapEqZero_5 D hD, algebraMapEqZero_5 D hD,
    smul_zero, zero_add, smul_eq_mul] at h2
  exact (mul_eq_zero.mp h2.symm).resolve_left hb

theorem valueNeZero_98 : derivationRatFunc ≠ 0 := by
  intro h
  have := ratFuncEqOne_4
  rw [h, Derivation.zero_apply] at this
  exact zero_ne_one this

def basisRatFunc : Module.Basis (Fin 1) (RatFunc ℚ) (Derivation ℚ (RatFunc ℚ) (RatFunc ℚ)) :=
  Module.Basis.mk (v := fun _ => derivationRatFunc) (linearIndependent_unique_iff.mpr valueNeZero_98) (by
    intro D _
    have hD : D = D RatFunc.X • derivationRatFunc := by
      have h := dEqZero (D - D RatFunc.X • derivationRatFunc) (by
        rw [Derivation.sub_apply, Derivation.smul_apply, ratFuncEqOne_4, smul_eq_mul, mul_one, sub_self])
      ext f
      have hf := h f
      rw [Derivation.sub_apply, sub_eq_zero] at hf
      exact hf
    rw [hD]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))

theorem arithmeticEq_13 (i : Fin 1) : basisRatFunc i = derivationRatFunc := by
  simp [basisRatFunc]

end Arithmetic.V.PairForm.NumDivDenomAlgebraMapXTheory
