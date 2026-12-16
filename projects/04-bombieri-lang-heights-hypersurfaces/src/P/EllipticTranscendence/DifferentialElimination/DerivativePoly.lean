import Mathlib
import P.EllipticTranscendence.DifferentialElimination.PowerSeriesDerivation

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimates.M.FalseMainTheory

open Polynomial

noncomputable section

section Field

variable {zilberPinkHeightsIdentity K : Type} [Field zilberPinkHeightsIdentity] [Field K] [Algebra zilberPinkHeightsIdentity K]

theorem transcendentalInProof_20 [CharZero zilberPinkHeightsIdentity] (ddImpl : Derivation zilberPinkHeightsIdentity K K) (l : K) (hdl : ddImpl l ≠ 0) :
    Transcendental zilberPinkHeightsIdentity l := by
  intro halg
  have hint : IsIntegral zilberPinkHeightsIdentity l := halg.isIntegral
  have hsep : (minpoly zilberPinkHeightsIdentity l).Separable := (minpoly.irreducible hint).separable
  have h1 := ddImpl.map_aeval (minpoly zilberPinkHeightsIdentity l) l
  rw [minpoly.aeval, map_zero, smul_eq_mul] at h1
  exact hdl ((mul_eq_zero.mp h1.symm).resolve_left
    (hsep.aeval_derivative_ne_zero (minpoly.aeval zilberPinkHeightsIdentity l)))

open IntermediateField.algebraAdjoinAdjoin in
theorem isAlgebraicAdjoin_22 (s l : K)
    (hfin : Module.Finite (IntermediateField.adjoin zilberPinkHeightsIdentity {s}) K) (hl : Transcendental zilberPinkHeightsIdentity l)
    (r : K) : IsAlgebraic (Algebra.adjoin zilberPinkHeightsIdentity {l}) r := by
  have h1 : Algebra.IsAlgebraic (Algebra.adjoin zilberPinkHeightsIdentity {s}) K := by
    have : Algebra.IsAlgebraic (IntermediateField.adjoin zilberPinkHeightsIdentity {s}) K :=
      Algebra.IsAlgebraic.of_finite _ _
    exact Algebra.IsAlgebraic.trans (Algebra.adjoin zilberPinkHeightsIdentity {s}) (IntermediateField.adjoin zilberPinkHeightsIdentity {s}) K
  have h2 : Algebra.trdeg zilberPinkHeightsIdentity K ≤ 1 := by
    have := Algebra.IsAlgebraic.trdeg_le_cardinalMk zilberPinkHeightsIdentity ({s} : Set K)
    simpa using this
  have h3 : ¬ AlgebraicIndependent zilberPinkHeightsIdentity (fun o : Option Unit => o.elim r (fun _ => l)) := by
    intro hx
    have h4 := hx.cardinalMk_le_trdeg
    have h5 : Cardinal.mk (Option Unit) = 2 := by simp
    rw [h5] at h4
    have := h4.trans h2
    norm_num at this
  rw [AlgebraicIndependent.option_iff] at h3
  have h4 : AlgebraicIndependent zilberPinkHeightsIdentity (fun _ : Unit => l) := algebraicIndependent_unique_type_iff.mpr hl
  have h5 : ¬ Transcendental (Algebra.adjoin zilberPinkHeightsIdentity (Set.range fun _ : Unit => l)) r :=
    fun h => h3 ⟨h4, h⟩
  rw [Set.range_const] at h5
  exact not_not.mp h5


def ev (l r : K) (G : (zilberPinkHeightsIdentity[X])[X]) : K := G.eval₂ (aeval l : zilberPinkHeightsIdentity[X] →ₐ[zilberPinkHeightsIdentity] K).toRingHom r

def rangeNatDegree_2 (G : (zilberPinkHeightsIdentity[X])[X]) : (zilberPinkHeightsIdentity[X])[X] :=
  ∑ i ∈ Finset.range (G.natDegree + 1), monomial i (derivative (G.coeff i))

omit [Field K] [Algebra zilberPinkHeightsIdentity K] in
theorem coeffEqDerivative_8 (G : (zilberPinkHeightsIdentity[X])[X]) (i : ℕ) : (rangeNatDegree_2 G).coeff i = derivative (G.coeff i) := by
  simp only [rangeNatDegree_2, finsetSum_coeff, coeff_monomial]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [hj]
  · intro hi
    simp only [Finset.mem_range, not_lt] at hi
    rw [coeff_eq_zero_of_natDegree_lt (by omega)]; simp

theorem powerSeriesEqAeval (l r : K) (c : zilberPinkHeightsIdentity[X]) : ev l r (C c) = aeval l c := by simp [ev]

theorem depEqCoeff (l r : K) : ev l r (X : (zilberPinkHeightsIdentity[X])[X]) = r := by simp [ev]

theorem addIdentity_16 (l r : K) (G H : (zilberPinkHeightsIdentity[X])[X]) : ev l r (G + H) = ev l r G + ev l r H := by
  simp [ev]

theorem searchProcedureMvPolynomial (l r : K) (G H : (zilberPinkHeightsIdentity[X])[X]) : ev l r (G * H) = ev l r G * ev l r H := by
  simp [ev, eval₂_mul]

theorem evalIdentity_16 (l r : K) (G H : (zilberPinkHeightsIdentity[X])[X]) : ev l r (G - H) = ev l r G - ev l r H := by
  simp [ev, eval₂_sub]

theorem powIdentity_1143 (l r : K) : ev l r ((X : (zilberPinkHeightsIdentity[X])[X]) ^ 2) = r ^ 2 := by simp [ev]

theorem depEqSupport (l r : K) (n : ℕ) (c : zilberPinkHeightsIdentity[X]) : ev l r (monomial n c) = aeval l c * r ^ n := by
  simp [ev]

theorem derivativeIdentity_46 (ddImpl : Derivation zilberPinkHeightsIdentity K K) (l r : K) (G : (zilberPinkHeightsIdentity[X])[X]) :
    ddImpl (ev l r G) = ev l r (rangeNatDegree_2 G) * ddImpl l + ev l r (derivative G) * ddImpl r := by
  induction G using Polynomial.induction_on' with
  | add p q hp hq =>
    have : rangeNatDegree_2 (p + q) = rangeNatDegree_2 p + rangeNatDegree_2 q := by ext i; simp [coeffEqDerivative_8]
    rw [addIdentity_16, map_add, hp, hq, this, derivative_add, addIdentity_16, addIdentity_16]; ring
  | monomial n c =>
    have : rangeNatDegree_2 (monomial n c) = monomial n (derivative c) := by
      ext i; simp only [coeffEqDerivative_8, coeff_monomial]; split_ifs <;> simp
    rw [this, derivative_monomial, depEqSupport, depEqSupport, depEqSupport, Derivation.leibniz,
      Derivation.leibniz_pow, ddImpl.map_aeval]
    simp only [smul_eq_mul, nsmul_eq_mul, map_mul, map_natCast]
    ring

def ratFuncSubmodule_4 (G : (zilberPinkHeightsIdentity[X])[X]) : (zilberPinkHeightsIdentity[X])[X] :=
  C (2 * X * (X - 1)) * rangeNatDegree_2 G - (C (X ^ 2 - X) + X ^ 2) * derivative G

theorem valueEqZero_513 [CharZero zilberPinkHeightsIdentity] (ddImpl : Derivation zilberPinkHeightsIdentity K K) (l r : K) (hdl : ddImpl l ≠ 0)
    (derivativeInProof_33 : 2 * l * (l - 1) * ddImpl r + ddImpl l * (l ^ 2 - l + r ^ 2) = 0) (G : (zilberPinkHeightsIdentity[X])[X])
    (hG : ev l r G = 0) : ev l r (ratFuncSubmodule_4 G) = 0 := by
  have hE := derivativeIdentity_46 ddImpl l r G
  rw [hG, map_zero] at hE
  have h1 : ev l r (ratFuncSubmodule_4 G) = 2 * l * (l - 1) * ev l r (rangeNatDegree_2 G)
      - (l ^ 2 - l + r ^ 2) * ev l r (derivative G) := by
    rw [ratFuncSubmodule_4, evalIdentity_16, searchProcedureMvPolynomial, searchProcedureMvPolynomial, addIdentity_16, powerSeriesEqAeval, powerSeriesEqAeval, powIdentity_1143]
    simp only [map_mul, map_sub, map_pow, aeval_X, map_ofNat, map_one]
  have h2 : ddImpl l * ev l r (ratFuncSubmodule_4 G) = 0 := by
    rw [h1]; linear_combination (-(2 * l * (l - 1))) * hE - ev l r (derivative G) * derivativeInProof_33
  exact (mul_eq_zero.mp h2).resolve_left hdl

theorem coeffNeBinaryPolynomial (l r : K) (hl : Transcendental zilberPinkHeightsIdentity l) (hr : IsAlgebraic (Algebra.adjoin zilberPinkHeightsIdentity {l}) r) :
    ∃ G : (zilberPinkHeightsIdentity[X])[X], G ≠ 0 ∧ ev l r G = 0 := by
  have hinj : Function.Injective (aeval l : zilberPinkHeightsIdentity[X] →ₐ[zilberPinkHeightsIdentity] K) := transcendental_iff_injective.mp hl
  let e := AlgEquiv.ofInjective (aeval l : zilberPinkHeightsIdentity[X] →ₐ[zilberPinkHeightsIdentity] K) hinj
  have heq : Algebra.adjoin zilberPinkHeightsIdentity {l} = (aeval l : zilberPinkHeightsIdentity[X] →ₐ[zilberPinkHeightsIdentity] K).range :=
    Algebra.adjoin_singleton_eq_range_aeval zilberPinkHeightsIdentity l
  let ψ : Algebra.adjoin zilberPinkHeightsIdentity {l} →+* zilberPinkHeightsIdentity[X] :=
    (e.symm.toRingHom).comp (Subalgebra.equivOfEq _ _ heq).toRingHom
  have key : ∀ c, aeval l (ψ c) = (c : K) := by
    intro c
    have h := congrArg Subtype.val (e.apply_symm_apply (Subalgebra.equivOfEq _ _ heq c))
    simp only [e, AlgEquiv.ofInjective_apply] at h
    simpa [ψ] using h
  have hψ : Function.Injective ψ := by
    intro x y hxy
    have := congrArg (aeval l) hxy
    rw [key, key] at this
    exact Subtype.ext this
  obtain ⟨p, hp0, hp⟩ := hr
  refine ⟨p.map ψ, (Polynomial.map_ne_zero_iff hψ).mpr hp0, ?_⟩
  rw [ev, eval₂_map]
  have : ((aeval l : zilberPinkHeightsIdentity[X] →ₐ[zilberPinkHeightsIdentity] K).toRingHom).comp ψ = algebraMap (Algebra.adjoin zilberPinkHeightsIdentity {l}) K := by
    ext c; simp [key]
  rw [this, ← aeval_def, hp]

end Field

section Poly

variable {zilberPinkHeightsIdentity : Type} [Field zilberPinkHeightsIdentity]

theorem algebraicIndependentIdentity (G : (zilberPinkHeightsIdentity[X])[X]) (hprim : ∀ c : zilberPinkHeightsIdentity[X], C c ∣ G → IsUnit c) (g : zilberPinkHeightsIdentity[X]) :
    g ≠ 0 → ∀ h : zilberPinkHeightsIdentity[X], C g ∣ C h * G → g ∣ h := by
  refine UniqueFactorizationMonoid.induction_on_prime g ?_ ?_ ?_
  · intro h0; exact absurd rfl h0
  · intro x hx _ h _; exact hx.dvd
  · intro a p ha hp ih _ h hd
    have resInProof_17 : C p ∣ C h * G := dvd_trans ⟨C a, by rw [C_mul]⟩ hd
    have hPowLeJ_6 : Prime (C p) := Polynomial.prime_C_iff.mpr hp
    rcases hPowLeJ_6.dvd_or_dvd resInProof_17 with h1 | h1
    · obtain ⟨h₁, rfl⟩ : p ∣ h := by simpa using (Polynomial.C_dvd_iff_dvd_coeff _ _).mp h1 0
      have : C a ∣ C h₁ * G := by
        rw [C_mul, C_mul, mul_assoc] at hd
        exact (mul_dvd_mul_iff_left (by simpa using hp.ne_zero)).mp hd
      exact mul_dvd_mul_left p (ih ha h₁ this)
    · exact absurd (hprim p h1) hp.not_isUnit

theorem derivativeEqPow_13 (e : ℕ) :
    derivative ((X + C (1 : zilberPinkHeightsIdentity)) ^ e) * (X + C 1) = C (e : zilberPinkHeightsIdentity) * (X + C 1) ^ e := by
  cases e with
  | zero => simp
  | succ e => rw [derivative_X_add_C_pow]; simp [pow_succ]; ring

theorem existsEqPowRootMultiplicityMulAnd (A : zilberPinkHeightsIdentity[X]) (hA : A ≠ 0) (c₁ c₂ : zilberPinkHeightsIdentity)
    (h : (X + C 1) ^ 2 * derivative A = (C c₁ + C c₂ * X) * A) (hc : c₁ - c₂ ≠ 0) : False := by
  obtain ⟨q, hq, hnd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd A hA (-1)
  have hX : (X - C (-1) : zilberPinkHeightsIdentity[X]) = X + C 1 := by simp [sub_eq_add_neg]
  rw [hX] at hq hnd
  set e := rootMultiplicity (-1) A
  have hq1Impl : q.eval (-1) ≠ 0 := by
    intro h0; apply hnd
    have := (dvd_iff_isRoot (p := q) (a := -1)).mpr h0
    simpa [sub_eq_add_neg] using this
  have hNeInProof : ((X + C 1 : zilberPinkHeightsIdentity[X]) ^ e) ≠ 0 := pow_ne_zero _ (X_add_C_ne_zero 1)
  have key : (X + C 1) ^ e * ((X + C 1) * (C (e : zilberPinkHeightsIdentity) * q + (X + C 1) * derivative q)) =
      (X + C 1) ^ e * ((C c₁ + C c₂ * X) * q) := by
    have h2 : (X + C 1) ^ 2 * derivative A =
        (X + C 1) ^ e * ((X + C 1) * (C (e : zilberPinkHeightsIdentity) * q + (X + C 1) * derivative q)) := by
      rw [hq, derivative_mul]
      linear_combination (X + C 1) * q * derivativeEqPow_13 (zilberPinkHeightsIdentity := zilberPinkHeightsIdentity) e
    rw [← h2, h, hq]; ring
  have k2Impl := congrArg (eval (-1)) (mul_left_cancel₀ hNeInProof key)
  simp at k2Impl
  rcases k2Impl with k2Impl | k2Impl
  · exact hc (by linear_combination k2Impl)
  · exact hq1Impl k2Impl

end Poly

end

end IsogenyEstimates.M.FalseMainTheory
