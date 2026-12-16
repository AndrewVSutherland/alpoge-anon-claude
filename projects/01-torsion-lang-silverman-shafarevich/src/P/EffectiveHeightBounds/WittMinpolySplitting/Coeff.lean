module
public import P.EffectiveHeightBounds.WittMinpolySplitting.PrimeMvPolynomialCondition
import Mathlib.RingTheory.WittVector.Complete
import Mathlib.RingTheory.WittVector.DiscreteValuationRing
import Mathlib.RingTheory.Henselian
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Separable

public section

namespace Arithmetic.AbelianHeights

open Polynomial

private theorem matrixIdentity_982 {R : Type*} [CommRing R] [Nontrivial R]
    {c : R[X]} {d : ℕ} (hc : c.Monic) (hd : c.natDegree = d) (hd0Impl : d ≠ 0) {ρ : Fin d → R}
    (oneLeExpExp : ∀ σ, c.eval (ρ σ) = 0) (h : R[X]) :
    Matrix.vandermonde ρ * matrixInProof_175 c d h =
      Matrix.diagonal (fun σ => h.eval (ρ σ)) * Matrix.vandermonde ρ := by
  ext σ j
  rw [Matrix.mul_apply, Matrix.diagonal_mul, Matrix.vandermonde_apply]
  have hc1 : c ≠ 1 := by
    rintro rfl
    exact hd0Impl (by simpa using hd.symm)
  have hlt : (X ^ (j : ℕ) * h %ₘ c).natDegree < d :=
    (natDegree_modByMonic_lt _ hc hc1).trans_eq hd
  have heval : (X ^ (j : ℕ) * h %ₘ c).eval (ρ σ) = ρ σ ^ (j : ℕ) * h.eval (ρ σ) := by
    have := aeval_modByMonic_eq_self_of_root (p := X ^ (j : ℕ) * h) (x := ρ σ)
      (by rw [coe_aeval_eq_eval]; exact oneLeExpExp σ)
    simpa [coe_aeval_eq_eval] using this
  rw [eval_eq_sum_range' hlt, Finset.sum_range] at heval
  simp only [Matrix.vandermonde_apply, matrixInProof_175, coeffInProof_2, Matrix.of_apply]
  rw [mul_comm (h.eval _), ← heval]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

private theorem matrixDetEqEval_2 {R : Type*} [CommRing R] [IsDomain R] {c : R[X]} {d : ℕ}
    (hc : c.Monic) (hd : c.natDegree = d) {ρ : Fin d → R} (oneLeExpExp : ∀ σ, c.eval (ρ σ) = 0)
    (hinj : Function.Injective ρ) (h : R[X]) : matrixDet_4 c d h = ∏ σ, h.eval (ρ σ) := by
  unfold matrixDet_4
  rcases Nat.eq_zero_or_pos d with rfl | hpos
  · simp
  have key := congrArg Matrix.det (matrixIdentity_982 hc hd hpos.ne' oneLeExpExp h)
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal,
    mul_comm _ (Matrix.vandermonde ρ).det] at key
  exact mul_left_cancel₀ (Matrix.det_vandermonde_ne_zero_iff.mpr hinj) key

private theorem separableWittVector (p : ℕ) [Fact p.Prime] (S : Type) [Field S]
    [CharP S p] [IsAlgClosed S] (d : ℕ) (c : (WittVector p S)[X]) (hc : c.Monic)
    (hd : c.natDegree = d)
    (hsep : (c.map (WittVector.constantCoeff (p := p) (R := S))).Separable) :
    ∃ ρ : Fin d → WittVector p S, (∀ σ, c.eval (ρ σ) = 0) ∧
      Function.Injective (fun σ => (ρ σ).coeff 0) := by
  classical
  set φ : WittVector p S →+* S := WittVector.constantCoeff
  set cbImpl := c.map φ with hcb
  have hNatDegreeEqNatDegreeMap_5 : cbImpl.natDegree = d := by rw [hcb, hc.natDegree_map, hd]
  have hcard : cbImpl.roots.toFinset.card = d := by
    rw [Multiset.toFinset_card_of_nodup (nodup_roots hsep), IsAlgClosed.card_roots_eq_natDegree,
      hNatDegreeEqNatDegreeMap_5]
  let e := cbImpl.roots.toFinset.equivFinOfCardEq hcard
  let r : Fin d → S := fun σ => (e.symm σ : S)
  have hr : ∀ σ, cbImpl.eval (r σ) = 0 := fun σ => by
    have hmem := (e.symm σ).2
    rw [Multiset.mem_toFinset, mem_roots (hc.map φ).ne_zero] at hmem
    exact hmem
  have hInjectiveIdentity_26 : Function.Injective r := fun a b hab => e.symm.injective (Subtype.ext hab)
  have hlift : ∀ σ, ∃ a : WittVector p S, c.eval a = 0 ∧ φ a = r σ := by
    intro σ
    obtain ⟨a₀, ha₀⟩ := WittVector.constantCoeff_surjective p (r σ)
    have logHeightLeFinrank : φ (c.eval a₀) = cbImpl.eval (r σ) := by
      rw [hcb, eval_map, ← ha₀, eval₂_at_apply]
    have hderImpl : φ ((derivative c).eval a₀) = (derivative cbImpl).eval (r σ) := by
      rw [hcb, derivative_map, eval_map, ← ha₀, eval₂_at_apply]
    have hI : c.eval a₀ ∈ Ideal.span {(p : WittVector p S)} := by
      rw [← WittVector.ker_constantCoeff, RingHom.mem_ker]
      exact logHeightLeFinrank.trans (hr σ)
    have hunit : IsUnit ((derivative c).eval a₀) := by
      apply WittVector.isUnit_of_coeff_zero_ne_zero
      change φ _ ≠ 0
      rw [hderImpl]
      have := hsep.aeval_derivative_ne_zero (x := r σ) (by rw [coe_aeval_eq_eval]; exact hr σ)
      rwa [coe_aeval_eq_eval] at this
    obtain ⟨a, ha, hsub⟩ := HenselianRing.is_henselian (I := Ideal.span {(p : WittVector p S)})
      c hc a₀ hI (hunit.map _)
    refine ⟨a, ha, ?_⟩
    rw [← WittVector.ker_constantCoeff, RingHom.mem_ker, map_sub, sub_eq_zero] at hsub
    exact hsub.trans ha₀
  choose ρ hρ hAevalIdentity_46 using hlift
  refine ⟨ρ, hρ, fun a b hab => hInjectiveIdentity_26 ?_⟩
  have : φ (ρ a) = φ (ρ b) := hab
  rwa [hAevalIdentity_46, hAevalIdentity_46] at this

theorem coeffInProof_24 : PrimeCharPCondition_144 := by
  intro p _ S _ _ _ d c hc hd hsep
  obtain ⟨ρ, oneLeExpExp, hinj⟩ := separableWittVector p S d c hc hd hsep
  exact ⟨ρ, oneLeExpExp, hinj, matrixDetEqEval_2 hc hd oneLeExpExp
    (fun a b hab => hinj (congrArg (fun x => x.coeff 0) hab))⟩

end Arithmetic.AbelianHeights
