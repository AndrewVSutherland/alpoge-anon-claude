module
public import P.EffectiveHeightBounds.FueterPolyaRationalCase.Closed

@[expose] public section

noncomputable section
namespace Arithmetic.Deduction.RationalValues
open Polynomial Differential Matrix

namespace GermCondition_2

variable {K : Type} [Field K] [CharZero K] (D : Derivation ℚ K K)

def evalEqZero {n : ℕ} (φ c : Fin n → K) (j m : ℕ) : K := ∑ i, D^[j] (φ i) * D^[m] (c i)

theorem addIdentity_827 {n : ℕ} (φ c : Fin n → K) (j m : ℕ) :
    D (evalEqZero D φ c j m) = evalEqZero D φ c (j + 1) m + evalEqZero D φ c j (m + 1) := by
  simp only [evalEqZero, map_sum, Derivation.leibniz, smul_eq_mul, Function.iterate_succ_apply',
    Finset.sum_add_distrib]
  rw [add_comm]
  congr 1
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem withLpIdentity {n : ℕ} (φ c : Fin (n + 1) → K) (h0 : ∀ j < n, evalEqZero D φ c j 0 = 0)
    (h1 : evalEqZero D φ c n 0 = 1) :
    ∀ m j, j + m ≤ n → evalEqZero D φ c j m = if j + m = n then (-1) ^ m else 0 := by
  intro m
  induction m with
  | zero =>
    intro j hj
    rcases hj.lt_or_eq with h | h
    · simp only [add_zero] at h ⊢
      rw [h0 j h]
      simp [h.ne]
    · simp only [add_zero] at h
      subst h
      simp [h1]
  | succ m ih =>
    intro j hj
    have e := addIdentity_827 D φ c j m
    have hNeInProof : ¬ j + m = n := by omega
    rw [ih j (by omega), ih (j + 1) (by omega)] at e
    simp only [hNeInProof, ↓reduceIte, map_zero] at e
    split_ifs at e ⊢ with h h' h' <;> first | omega | skip
    · rw [pow_succ]; linear_combination (-1 : K) * e
    · linear_combination (-1 : K) * e

end GermCondition_2

open GermCondition_2 in
theorem matrixDet_15 : GermCondition_2 := by
  intro hW K _ _ D k n φ hk hφ
  set M : Matrix (Fin (n + 1)) (Fin (n + 1)) K := Matrix.of fun j i : Fin (n + 1) => D^[j] (φ i)
  have hdetImpl : M.det ≠ 0 := by
    refine (hW K D (n + 1) φ).1 fun c hc hs => ?_
    have := Fintype.linearIndependent_iff.1 hφ (fun i => ⟨c i, (hk _).1 (hc i)⟩) (by exact hs)
    funext i
    simpa using congrArg Subtype.val (this i)
  set c : Fin (n + 1) → K := M⁻¹ *ᵥ Pi.single (Fin.last n) 1 with hc
  have hMc : M *ᵥ c = Pi.single (Fin.last n) 1 := by
    rw [hc, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdetImpl),
      Matrix.one_mulVec]
  have hDifferential : ∀ j (hj : j ≤ n),
      evalEqZero D φ c j 0 = (Pi.single (Fin.last n) (1 : K) : Fin (n + 1) → K) ⟨j, by omega⟩ := by
    intro j hj
    rw [← hMc]
    simp [evalEqZero, Matrix.mulVec, dotProduct, M]
  have h0 : ∀ j < n, evalEqZero D φ c j 0 = 0 := fun j hj => by
    rw [hDifferential j hj.le]
    simp [Fin.ext_iff, hj.ne]
  have h1 : evalEqZero D φ c n 0 = 1 := by
    rw [hDifferential n le_rfl]
    simp [Pi.single_apply, Fin.ext_iff]
  have hP := withLpIdentity D φ c h0 h1
  refine ⟨c, fun j hj => ?_, ?_, ?_⟩
  · simpa [evalEqZero, mul_comm] using h0 j hj
  · simpa [evalEqZero, mul_comm] using h1.trans_ne one_ne_zero
  intro Ω _ _ γ hγ halg hsum
  set C : Matrix (Fin (n + 1)) (Fin (n + 1)) K := Matrix.of fun i m : Fin (n + 1) => D^[n - m] (c i)
  have hMC : ∀ j m : Fin (n + 1), (M * C) j m = evalEqZero D φ c j (n - m) := fun j m => by
    simp [Matrix.mul_apply, M, C, evalEqZero]
  have hlowImpl : (M * C).IsLowerTriangular := by
    intro j m h
    have h' : j < m := h
    rw [hMC, hP _ _ (by omega)]
    simp only [show ¬ (j : ℕ) + (n - m) = n by omega, ↓reduceIte]
  have hMatrixIdentity_23 : C.det ≠ 0 := by
    have h2 : (M * C).det ≠ 0 := by
      rw [Matrix.det_of_isLowerTriangular _ hlowImpl]
      refine Finset.prod_ne_zero_iff.2 fun j _ => ?_
      rw [hMC, hP _ _ (by omega)]
      simp only [show (j : ℕ) + (n - j) = n by omega, ↓reduceIte]
      exact pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)
    rw [Matrix.det_mul] at h2
    exact right_ne_zero_of_mul h2
  set L : IntermediateField K Ω := IntermediateField.adjoin K (Set.range γ)
  have hint : ∀ i, IsIntegral K (γ i) := fun i => ((halg i).tower_top K).isIntegral
  have : FiniteDimensional K L :=
    IntermediateField.finiteDimensional_adjoin (by rintro _ ⟨i, rfl⟩; exact hint i)
  let : Differential K := ⟨D.restrictScalars ℤ⟩
  have algebraMapInProof_152 : ∀ x : K, x′ = D x := fun _ => rfl
  let g : Fin (n + 1) → L := fun i => ⟨γ i, IntermediateField.subset_adjoin K _ ⟨i, rfl⟩⟩
  have hAlgebraMapIdentity_132 : ∀ i, algebraMap L Ω (g i) = γ i := fun _ => rfl
  have hg' : ∀ i, (g i)′ = 0 := by
    intro i
    set p := minpoly k (γ i)
    set q : K[X] := p.map (algebraMap k K) with hq
    have hQEqMul : ∀ r : k[X],
        algebraMap L Ω (aeval (g i) (r.map (algebraMap k K))) = aeval (γ i) r := by
      intro r
      rw [← Polynomial.aeval_algebraMap_apply, hAlgebraMapIdentity_132, Polynomial.aeval_map_algebraMap]
    have hq0Impl : aeval (g i) q = 0 := by
      apply (algebraMap L Ω).injective
      rw [hq, hQEqMul, minpoly.aeval, map_zero]
    have hmapImpl : mapCoeffs q = 0 := by
      ext j
      rw [coeff_mapCoeffs, hq, Polynomial.coeff_map, algebraMapInProof_152, coeff_zero]
      exact (hk _).2 (SetLike.coe_mem _)
    have hsep : p.Separable := (minpoly.irreducible (halg i).isIntegral).separable
    have hderImpl : aeval (g i) (derivative q) ≠ 0 := by
      intro h0
      have := congrArg (algebraMap L Ω) h0
      rw [hq, Polynomial.derivative_map, hQEqMul, map_zero] at this
      exact hsep.aeval_derivative_ne_zero (minpoly.aeval k (γ i)) this
    have e := deriv_aeval_eq (g i) q
    rw [hq0Impl, hmapImpl, map_zero, map_zero, zero_add] at e
    exact (mul_eq_zero.1 e.symm).resolve_left hderImpl
  have hUnivEqLog : ∀ m : ℕ, ∑ i, algebraMap K L (D^[m] (c i)) * g i = 0 := by
    intro m
    induction m with
    | zero =>
      apply (algebraMap L Ω).injective
      simpa [map_sum, ← IsScalarTower.algebraMap_apply, hAlgebraMapIdentity_132] using hsum
    | succ m ih =>
      have e := congrArg (fun x : L => x′) ih
      simp only [map_sum, Derivation.leibniz, smul_eq_mul, hg', mul_zero, zero_add, map_zero,
        deriv_algebraMap, algebraMapInProof_152] at e
      rw [← e]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Function.iterate_succ_apply', mul_comm]
  have hvImpl : g ᵥ* C.map (algebraMap K L) = 0 := by
    funext m
    simpa [Matrix.vecMul, dotProduct, C, mul_comm] using hUnivEqLog (n - m)
  have hDetIdentity_6 : (C.map (algebraMap K L)).det ≠ 0 := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact (_root_.map_ne_zero _).2 hMatrixIdentity_23
  have hg0 : g ≠ 0 := by
    intro h
    apply hγ
    funext i
    rw [← hAlgebraMapIdentity_132, h, Pi.zero_apply, map_zero, Pi.zero_apply]
  exact hDetIdentity_6 (Matrix.exists_vecMul_eq_zero_iff.1 ⟨g, hg0, hvImpl⟩)

end Arithmetic.Deduction.RationalValues

end
