module
public import P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.RangeEqMul
public import P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.AppSub

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
namespace SubVecMulTheory
open RadialMetricAction IsCompleteCAT0 BinaryForms SubmoduleSystem.Sub FiniteMassSubmoduleSystem
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {n : ℕ}

abbrev MvPolynomialMatrixCarrier (K : Type) [Field K] : Type := MvPolynomial (Fin 3) K
def natDegreeNeEval (l : Fin 3 → K) : MvPolynomialMatrixCarrier K := ∑ i, MvPolynomial.C (l i) * MvPolynomial.X i
def mvPolynomialMatrix_2 (g : Matrix (Fin 3) (Fin 3) K) (m : Fin 3 → ℕ) : MvPolynomialMatrixCarrier K := ∏ r, natDegreeNeEval (g r) ^ m r
def optionEquivLeftEqZero (K : Type) [Field K] (m : Fin 3 → ℕ) : MvPolynomialMatrixCarrier K := ∏ r, MvPolynomial.X r ^ m r
def matrixInProof_305 {ι : Type} (f : ι → MvPolynomialMatrixCarrier K) (n : ℕ) : Matrix (ProjectiveVarietiesCondition n) ι K := fun m j =>
  (f j).coeff (Finsupp.equivFunOnFinite.symm m.1)

theorem matrixIdentity_376 (g : Matrix (Fin 3) (Fin 3) K) (n : ℕ) : matrixInProof_210 g n = matrixInProof_305 (fun m : ProjectiveVarietiesCondition n => mvPolynomialMatrix_2 g m.1) n := rfl

theorem pEqRange (m : ProjectiveVarietiesCondition n) : m.1 0 + m.1 1 + m.1 2 = n := by
  simpa [Fin.sum_univ_three] using (Finset.mem_piAntidiag.1 m.2).1

theorem mvPolynomialIdentity_25 (m : Fin 3 → ℕ) : optionEquivLeftEqZero K m = MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm m) 1 := by
  simp [optionEquivLeftEqZero, MvPolynomial.monomial_eq, Finsupp.prod_fintype]

theorem isHomogeneousInProof_6 (l : Fin 3 → K) : (natDegreeNeEval l).IsHomogeneous 1 :=
  MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ => MvPolynomial.isHomogeneous_C_mul_X (l i) i

theorem isHomogeneousInProof_32 (l : Fin 3 → K) (j : ℕ) : (natDegreeNeEval l ^ j).IsHomogeneous j := by simpa using (isHomogeneousInProof_6 l).pow j

theorem isHomogeneousInProof_12 (g : Matrix (Fin 3) (Fin 3) K) (m : ProjectiveVarietiesCondition n) : (mvPolynomialMatrix_2 g m.1).IsHomogeneous n := by
  simpa [mvPolynomialMatrix_2, Fin.sum_univ_three, pEqRange m] using
    MvPolynomial.IsHomogeneous.prod Finset.univ _ (fun r => m.1 r) fun r _ => isHomogeneousInProof_32 (g r) (m.1 r)

private def memPiAntidiagFinsupp (d : Fin 3 →₀ ℕ) (hd : d.degree = n) : ProjectiveVarietiesCondition n :=
  ⟨fun i => d i, Finset.mem_piAntidiag.2 ⟨by rw [← hd, Finsupp.degree_eq_sum], fun _ _ => Finset.mem_univ _⟩⟩

theorem fEqCoeff_2 {F : MvPolynomialMatrixCarrier K} (hF : F.IsHomogeneous n) :
    F = ∑ m : ProjectiveVarietiesCondition n, F.coeff (Finsupp.equivFunOnFinite.symm m.1) • optionEquivLeftEqZero K m.1 := by
  ext d
  simp only [mvPolynomialIdentity_25, MvPolynomial.smul_monomial, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  by_cases hd : d.degree = n
  · rw [Fintype.sum_eq_single (memPiAntidiagFinsupp d hd) fun m hm =>
      ite_eq_right fun h => hm (Subtype.ext (funext fun i => by simp [memPiAntidiagFinsupp, ← h]))]
    simp [memPiAntidiagFinsupp]
  · rw [hF.coeff_eq_zero hd, eq_comm]
    refine Finset.sum_eq_zero fun m _ => ite_eq_right ?_
    rintro rfl
    exact hd (by simpa [Finsupp.degree_eq_sum] using (Finset.mem_piAntidiag.1 m.2).1)

theorem coeffIdentity_89 (T : MvPolynomialMatrixCarrier K →ₗ[K] K) {F : MvPolynomialMatrixCarrier K} (hF : F.IsHomogeneous n) :
    ∑ m : ProjectiveVarietiesCondition n, T (optionEquivLeftEqZero K m.1) * F.coeff (Finsupp.equivFunOnFinite.symm m.1) = T F := by
  conv_rhs => rw [fEqCoeff_2 hF]
  simp [map_sum, mul_comm]

theorem aevalEqAlgebraMap_8 {A : Type} [CommRing A] [Algebra K A] (f : Fin 3 → A) (m : Fin 3 → ℕ) :
    MvPolynomial.aeval f (optionEquivLeftEqZero K m) = ∏ r, f r ^ m r := by simp [optionEquivLeftEqZero, map_prod, _root_.map_pow]

theorem mvPolynomialEqMatrix_3 (γ : Matrix (Fin 3) (Fin 3) K) (l : Fin 3 → K) :
    MvPolynomial.aeval (fun r => natDegreeNeEval (γ r)) (natDegreeNeEval l) = natDegreeNeEval (Matrix.vecMul l γ) := by
  simp [natDegreeNeEval, Matrix.vecMul, dotProduct, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

private theorem mvPolynomialEqMul_25 (g γ : Matrix (Fin 3) (Fin 3) K) (a : Fin 3 → ℕ) :
    MvPolynomial.aeval (fun r => natDegreeNeEval (γ r)) (mvPolynomialMatrix_2 g a) = mvPolynomialMatrix_2 (g * γ) a := by
  simp only [mvPolynomialMatrix_2, map_prod, _root_.map_pow, mvPolynomialEqMatrix_3]; rfl

theorem mulIdentity_107 (g γ : Matrix (Fin 3) (Fin 3) K) (n : ℕ) : matrixInProof_210 (g * γ) n = matrixInProof_210 γ n * matrixInProof_210 g n := by
  ext m m'
  rw [Matrix.mul_apply, matrixIdentity_376, matrixInProof_305, ← mvPolynomialEqMul_25, fEqCoeff_2 (isHomogeneousInProof_12 g m'),
    map_sum, MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, aevalEqAlgebraMap_8, MvPolynomial.coeff_smul, smul_eq_mul, mul_comm]
  rfl

theorem matrixEqOne_22 (n : ℕ) : matrixInProof_210 (1 : Matrix (Fin 3) (Fin 3) K) n = 1 := by
  ext m m'
  rw [matrixIdentity_376, matrixInProof_305, show mvPolynomialMatrix_2 1 m'.1 = optionEquivLeftEqZero K m'.1 by simp [mvPolynomialMatrix_2, optionEquivLeftEqZero, natDegreeNeEval, Matrix.one_apply],
    mvPolynomialIdentity_25, MvPolynomial.coeff_monomial, Matrix.one_apply]
  simp only [EmbeddingLike.apply_eq_iff_eq, Subtype.ext_iff, eq_comm]

theorem comapSubmoduleEqBot_10 {g : Matrix (Fin 3) (Fin 3) K} (hg : g.det ≠ 0) (n : ℕ) :
    comap (matrixInProof_210 g n) (⊥ : M.Sub (ProjectiveVarietiesCondition n)) = ⊥ := by
  refine le_antisymm (fun y hy => ?_) bot_le
  have h : arithmeticAction M.W (matrixInProof_210 g⁻¹ n) (arithmeticAction M.W (matrixInProof_210 g n) y) = y := by
    rw [arithmeticActionIdentity_4, ← mulIdentity_107, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hg), matrixEqOne_22, arithmeticActionEqLinearMap]; rfl
  simpa [show arithmeticAction M.W (matrixInProof_210 g n) y = 0 from hy] using h.symm

theorem sumEqRange_4 (f : ℕ → ℝ) (n : ℕ) :
    ∑ m : ProjectiveVarietiesCondition n, f (m.1 0) = ∑ d ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (d + 1), f j := by
  rw [Finset.sum_sigma']
  refine Finset.sum_bij' (fun m _ => ⟨m.1 0 + m.1 1, m.1 0⟩)
    (fun x hx => ⟨![x.2, x.1 - x.2, n - x.1], Finset.mem_piAntidiag.2 ⟨?_, fun _ _ => Finset.mem_univ _⟩⟩)
    (fun m _ => ?_) (fun _ _ => Finset.mem_univ _) (fun m _ => ?_) (fun x hx => ?_) fun _ _ => rfl
  · simp [Fin.sum_univ_three] at hx ⊢
    omega
  · have := pEqRange m
    simp
    omega
  · have := pEqRange m
    refine Subtype.ext (funext fun k => ?_)
    fin_cases k <;> simp <;> omega
  · simp at hx ⊢
    congr 1
    omega

theorem cardEqAdd_3 (n : ℕ) : (Fintype.card (ProjectiveVarietiesCondition n) : ℝ) = ((n + 2).choose 2 : ℕ) := by
  simpa [← Nat.sum_range_add_choose] using sumEqRange_4 (fun _ => (1 : ℝ)) n

theorem subEqAdd_2 {g : Matrix (Fin 3) (Fin 3) K} (hg : g.det ≠ 0) {z : M.F} {R : ℕ} (hz : IsIntegerStepWithin z R)
    (hn : 2 * R ≤ n + 1) :
    rank (⊤ : M.Sub (ProjectiveVarietiesCondition n)) - rank (subInProof_63 g z R n) = (n + 1) * onePoint_11 z R - onePoint_10 z R := by
  rw [show subInProof_63 g z R n = (piSubspace fun m : ProjectiveVarietiesCondition n => z.step (R - m.1 0)).map (matrixInProof_210 g n) from rfl,
    ComapEqTruncTheory.subInfBotEq (comapSubmoduleEqBot_10 hg n), sumIdentity_7, rank_top_eq_card_mul_mass, ← Finset.card_univ,
    ← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_sub_distrib,
    sumEqRange_4 (fun j => M.mass - rank (z.step (R - j))) n]
  exact_mod_cast rangeEqMul hz (q := n + 1) hn

end SubVecMulTheory
end ArithmeticProofFramework.ResidueGeometry
