module
public import P.SmallPlaneModels.ChartEquations.SizeLePow
public import P.SmallPlaneModels.ChartEquations.Arithmetic

@[expose] public section

noncomputable section

namespace Arithmetic.CurveReduction
open Arithmetic.V.EffectiveForm Polynomial
open scoped Polynomial.Bivariate

namespace ProjectiveVarietiesCondition_2

section Level
variable {R : Type} [CommRing R] (ν : ProjectiveVarietiesCondition_2 R) {G : ℕ → ℕ} (hG : ValuationCondition G) {i b n m : ℕ} {p q : R[X]}
include hG

private theorem sizeLePow_58 (hp : ν.starRingEndEqPadicAlgCl.size p ≤ G^[i] b) (hq : ν.starRingEndEqPadicAlgCl.size q ≤ G^[i] b)
    (k l : Fin (m + n)) : ν.size (sylvester p q m n k l) ≤ G^[i + 1] b := by
  induction l using Fin.addCases with
  | left j =>
    simp only [sylvester, Matrix.of_apply, Fin.addCases_left]
    exact ν.sizeLePow_10 hG (ν.aevalIdentityLeMax hG hq _) (ν.sizeLePow hG)
  | right j =>
    simp only [sylvester, Matrix.of_apply, Fin.addCases_right]
    exact ν.sizeLePow_10 hG (ν.aevalIdentityLeMax hG hp _) (ν.sizeLePow hG)

private theorem sizeLePow_57 {N j : ℕ} (f : R[X]_N) (hN : N ≤ G^[j] b)
    (hf : ∀ k, ν.size ((degreeLT.basis R N).repr f k) ≤ G^[j] b) : ν.starRingEndEqPadicAlgCl.size (f : R[X]) ≤ G^[j + 1] b := by
  have hdegImpl : (f : R[X]).degree < N := mem_degreeLT.1 f.2
  refine ν.sizeLePow_11 hG ?_ fun k => ?_
  · exact (natDegree_le_of_degree_le hdegImpl.le).trans hN
  · by_cases hk : k < N
    · simpa using hf ⟨k, hk⟩
    · rw [coeff_eq_zero_of_degree_lt (hdegImpl.trans_le (by exact_mod_cast not_lt.1 hk))]
      exact ν.sizeLePow hG

theorem sizeLePow_17 (hp : ν.starRingEndEqPadicAlgCl.size p ≤ G^[i] b) (hq : ν.starRingEndEqPadicAlgCl.size q ≤ G^[i] b) (hm : m ≤ G^[i] b)
    (hn : n ≤ G^[i] b) : ν.size (resultant p q m n) ≤ G^[i + 5] b := by
  have h := ν.valuationBound_19 hG (hG.cardLePow_4 (hG.add_memInProof hm hn)) (ν.sizeLePow_58 hG hp hq)
  exact hG.up h (by omega)

theorem degreeEqResultant (hp : ν.starRingEndEqPadicAlgCl.size p ≤ G^[i] b) (hq : ν.starRingEndEqPadicAlgCl.size q ≤ G^[i] b) (hm : m ≤ G^[i] b)
    (hn : n ≤ G^[i] b) (hpmImpl : p.natDegree ≤ m) (hqnImpl : q.natDegree ≤ n) (h : m ≠ 0 ∨ n ≠ 0) :
    ∃ u v : R[X], u.degree < n ∧ v.degree < m ∧ p * u + q * v = C (resultant p q m n) ∧
      ν.starRingEndEqPadicAlgCl.size u ≤ G^[i + 9] b ∧ ν.starRingEndEqPadicAlgCl.size v ≤ G^[i + 9] b := by
  have h1 : (1 : R[X]) ∈ degreeLT R (m + n) := by
    rw [mem_degreeLT]
    refine degree_one_le.trans_lt ?_
    exact_mod_cast Nat.pos_of_ne_zero (by omega)
  set w := adjSylvester (m := m) (n := n) p q ⟨1, h1⟩ with hw
  have heq : ((sylvesterMap p q hpmImpl hqnImpl w)).1 = _ :=
    congr(($(sylveserMap_comp_adjSylvester p q hpmImpl hqnImpl) ⟨1, h1⟩).1)
  have hsum : p * (w.2 : R[X]) + q * (w.1 : R[X]) = C (resultant p q m n) := by
    simpa [Algebra.smul_def] using heq
  have hcard : Nat.card (Fin (m + n)) ≤ G^[i + 4] b :=
    hG.cardLePow_4 (hG.up (hG.add_memInProof hm hn) (by omega))
  have hrep : ∀ j, ν.size ((((degreeLT.basis R m).prod (degreeLT.basis R n)).reindex finSumFinEquiv).repr w j)
      ≤ G^[i + 6] b := by
    intro j
    rw [hw, adjSylvester, Matrix.repr_toLin]
    refine ν.sizeLePow_28 hG hcard (fun k l => ?_) (fun l => ?_) j
    · exact ν.sizeLePow_16 hG (hG.cardLePow_4 (hG.add_memInProof hm hn)) (ν.sizeLePow_58 hG hp hq) k l
    · rw [degreeLT.basis_repr, coeff_one]
      exact ν.sizeLePow_10 hG (ν.logBound_2 hG) (ν.sizeLePow hG)
  refine ⟨w.2, w.1, mem_degreeLT.1 w.2.2, mem_degreeLT.1 w.1.2, hsum, ?_, ?_⟩
  · refine hG.up (ν.sizeLePow_57 hG w.2 (hG.up (j := i + 6) hn (by omega)) fun k => ?_) (by omega)
    have := hrep (finSumFinEquiv (Sum.inr k))
    rwa [Module.Basis.repr_reindex_apply, Equiv.symm_apply_apply, Module.Basis.prod_repr_inr] at this
  · refine hG.up (ν.sizeLePow_57 hG w.1 (hG.up (j := i + 6) hm (by omega)) fun k => ?_) (by omega)
    have := hrep (finSumFinEquiv (Sum.inl k))
    rwa [Module.Basis.repr_reindex_apply, Equiv.symm_apply_apply, Module.Basis.prod_repr_inl] at this

theorem sizeLePow_66 {α : Type*} [Fintype α] [DecidableEq α] {M : Matrix α α R} (hα : Nat.card α ≤ G^[i] b)
    (hM : ∀ k l, ν.size (M k l) ≤ G^[i] b) : ν.starRingEndEqPadicAlgCl.size M.charpoly ≤ G^[i + 6] b := by
  have hNormLeX : ∀ k l, ν.starRingEndEqPadicAlgCl.size (M.charmatrix k l) ≤ G^[i + 2] b := by
    intro k l
    rw [Matrix.charmatrix_apply]
    refine ν.starRingEndEqPadicAlgCl.coordLeWithZero hG ?_ (hG.up (ν.sizeLePow_2 hG (hM k l)) (by omega))
    rw [Matrix.diagonal_apply]
    exact ν.starRingEndEqPadicAlgCl.sizeLePow_10 hG (ν.sizeLePow_4 hG) (ν.starRingEndEqPadicAlgCl.sizeLePow hG)
  exact hG.up (ν.starRingEndEqPadicAlgCl.valuationBound_19 hG (hG.up hα (by omega)) hNormLeX) (by omega)

theorem sizeLePow_22 {E : R[X][Y]} (hn : n ≤ G^[i] b) (hE : ν.finsuppEqAdd.size E ≤ G^[i] b) :
    ν.starRingEndEqPadicAlgCl.size (resultantDerivative n E) ≤ G^[i + 9] b := by
  have hd : ν.starRingEndEqPadicAlgCl.starRingEndEqPadicAlgCl.size (derivative E) ≤ G^[i + 4] b := ν.starRingEndEqPadicAlgCl.sizeLePow_3 hG hE
  have h := ν.starRingEndEqPadicAlgCl.sizeLePow_17 hG (hG.up hE (by omega)) hd (hG.up hn (by omega))
    (hG.coordLeWithZero (y := 1) (hG.up hn (by omega)))
  simpa [resultantDerivative] using h

theorem sizeLePow_59 [Algebra ℚ R] (hν : ∀ j : ℕ, ν.size (algebraMap ℚ R (j : ℚ)⁻¹) ≤ j) (hn : n ≤ G^[i] b)
    (hp : ν.starRingEndEqPadicAlgCl.size p ≤ G^[i] b) : ν.starRingEndEqPadicAlgCl.size (matrixCharpoly_2 n p) ≤ G^[i + 22] b := by
  have hc : ν.size (algebraMap ℚ R ((n + 1 : ℚ)⁻¹)) ≤ G^[i + 1] b := by
    have := hν (n + 1)
    push_cast at this
    exact this.trans (hG.succLeCastSucc hn)
  have hdivImpl : ν.starRingEndEqPadicAlgCl.size (C (algebraMap ℚ R ((n + 1 : ℚ)⁻¹)) * derivative p) ≤ G^[i + 5] b :=
    ν.starRingEndEqPadicAlgCl.mulLeMax hG (hG.up (ν.sizeLePow_2 hG hc) (by omega)) (ν.sizeLePow_3 hG hp)
  have hNormLeX : ∀ k l : Fin n, ν.size (((p * X ^ (l : ℕ)) %ₘ
      (C (algebraMap ℚ R ((n + 1 : ℚ)⁻¹)) * derivative p)).coeff k) ≤ G^[i + 14] b := by
    intro k l
    have hX : ν.starRingEndEqPadicAlgCl.size ((X : R[X]) ^ (l : ℕ)) ≤ G^[i + 2] b :=
      ν.starRingEndEqPadicAlgCl.derivIdealSheafIterate_pow_le hG (ν.sizeLePow_4 hG) (hG.up (l.2.le.trans hn) (by omega))
    have hmul : ν.starRingEndEqPadicAlgCl.size (p * X ^ (l : ℕ)) ≤ G^[i + 3] b :=
      ν.starRingEndEqPadicAlgCl.mulLeMax hG (hG.up hp (by omega)) hX
    exact ν.aevalIdentityLeMax hG (ν.sizeLePow_7 hG (hG.up hmul (by omega)) hdivImpl) k
  have h := ν.sizeLePow_66 hG (hG.cardLePow_4 (hG.up hn (by omega))) hNormLeX
  exact hG.up h (by omega)

end Level

private theorem sizeBound_28 {R : Type} [CommRing R] [Algebra ℚ R] (ν : ProjectiveVarietiesCondition_2 R) {G : ℕ → ℕ} (hG : ValuationCondition G)
    (hν : ∀ j : ℕ, ν.size (algebraMap ℚ R (j : ℚ)⁻¹) ≤ j) (r : ℕ) :
    ∀ (i b : ℕ) (p : R[X]), r ≤ G^[i] b → ν.starRingEndEqPadicAlgCl.size p ≤ G^[i] b →
      ν.starRingEndEqPadicAlgCl.size (matrixCharpoly r p) ≤ G^[26 * r + i + 1] b ∧
        ∀ a, ν.size (consMatrixCharpoly r p a) ≤ G^[26 * r + i + 1] b := by
  induction r with
  | zero =>
    intro i b p _ _
    refine ⟨?_, fun a => a.elim0⟩
    simpa [matrixCharpoly] using ν.sizeLePow_4 hG (i := i) (b := b)
  | succ r ih =>
    intro i b p hr hp
    have hs := ν.sizeLePow_59 hG hν ((Nat.le_succ r).trans hr) hp
    obtain ⟨h₁, h₂⟩ := ih (i + 22) b (matrixCharpoly_2 r p) (hG.up ((Nat.le_succ r).trans hr) (by omega)) hs
    have hlev : 26 * r + (i + 22) + 1 ≤ 26 * (r + 1) + i + 1 - 4 := by omega
    have hp' : ν.starRingEndEqPadicAlgCl.size p ≤ G^[26 * (r + 1) + i + 1 - 4] b := hG.up hp (by omega)
    have h₁' := hG.up h₁ hlev
    refine ⟨?_, fun a => ?_⟩
    · have := ν.sizeLePow_5 hG h₁' hp'
      simp only [matrixCharpoly]
      exact hG.up this (by omega)
    · refine Fin.cases ?_ (fun a => ?_) a
      · have := ν.evalLeRange_2 hG h₁' (ν.sizeLePow hG)
        simp only [consMatrixCharpoly, Fin.cons_zero]
        exact hG.up this (by omega)
      · simp only [consMatrixCharpoly, Fin.cons_succ]
        exact hG.up (h₂ a) (by omega)

theorem sizeLeJump_2 {R : Type} [CommRing R] [Algebra ℚ R] (ν : ProjectiveVarietiesCondition_2 R) {G : ℕ → ℕ} (hG : ValuationCondition G)
    (hν : ∀ j : ℕ, ν.size (algebraMap ℚ R (j : ℚ)⁻¹) ≤ j) {b r : ℕ} {p : R[X]} (hr : r ≤ b)
    (hp : ν.starRingEndEqPadicAlgCl.size p ≤ b) :
    ν.starRingEndEqPadicAlgCl.size (matrixCharpoly r p) ≤ jump G b ∧ ∀ a, ν.size (consMatrixCharpoly r p a) ≤ jump G b := by
  obtain ⟨h₁, h₂⟩ := sizeBound_28 ν hG hν r 0 b p hr hp
  have hle : 26 * r + 0 + 1 ≤ G^[99] b :=
    hG.up (hG.succLeCastSucc (hG.mulLeMax (hG.subalgebraBound (i := 0) (x := 26) (by norm_num)) (hG.lamInProof_2 2 hr))) (by norm_num)
  exact ⟨h₁.trans (hG.powLeJump_2 hle), fun a => (h₂ a).trans (hG.powLeJump_2 hle)⟩

end ProjectiveVarietiesCondition_2

end Arithmetic.CurveReduction
