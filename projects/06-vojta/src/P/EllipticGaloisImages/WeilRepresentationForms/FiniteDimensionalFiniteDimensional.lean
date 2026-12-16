module
public import P.EllipticGaloisImages.WeilRepresentationForms.FiniteDimensional
public import P.EllipticGaloisImages.WeilRepresentationForms.ExistsLamFinsuppLam
public import P.EllipticGaloisImages.WeilRepresentationForms.HasSumGtExp
public import P.EllipticGaloisImages.WeilRepresentationForms.ExistsHcCoeffIdentity
public import P.EllipticGaloisImages.WeilRepresentationForms.ExistsModularFormMDiff
public import P.EllipticGaloisImages.AuxiliaryFunctionBounds.RangeArithmeticFunctionCondition

@[expose] public section

namespace Corollaries

open UpperHalfPlane Matrix Real
open scoped MatrixGroups

section Classes

variable {p : ℕ} [Fact p.Prime] {hOMembership_4 hMinpolyIdentity_7 : ℕ → ℝ} {q : ℚ}

private lemma iffDetMatrix (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (i : ℕ)
    (X : Matrix (Fin 2) (Fin 2) (ZMod p)) : DepthCondition ψ i (-X) ↔ DepthCondition ψ i X := by
  have hdetImpl : (-X).det = X.det := by simp [Matrix.det_neg]
  have pairInProof_27 : zMod_12 (-X) ψ = -zMod_12 X ψ := by simp [zMod_12, Matrix.trace_neg]
  have hLogBound_36 : (∃ k : ZMod p, -X = k • ψ) ↔ ∃ k : ZMod p, X = k • ψ := by
    constructor
    · rintro ⟨k, hk⟩
      exact ⟨-k, by rw [_root_.neg_smul, ← hk, neg_neg]⟩
    · rintro ⟨k, hk⟩
      exact ⟨-k, by rw [_root_.neg_smul, hk]⟩
  simp only [DepthCondition, hdetImpl, pairInProof_27, neg_eq_zero, ne_eq, hLogBound_36]

open Classical in
private lemma matrixZModIdentity_14 (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (i m : ℕ)
    (X : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    matrixZMod_11 ψ i (m, X) = if corollariesInProof_32 i = m ∧ DepthCondition ψ i X then 1 else 0 := by
  simp [matrixZMod_11, Finsupp.finsetSum_apply, Finsupp.single_apply, Prod.mk.injEq, ite_and]

open Classical in
private lemma matrixZModEqDet (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (m : ℕ)
    (X : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    matrixZMod_10 q ψ (m, X) = (if 0 = m ∧ X.det = 0 ∧ zMod_12 X ψ = 0 then 1 else 0) +
      (if 0 = m ∧ (0 : Matrix (Fin 2) (Fin 2) (ZMod p)) = X then q else 0) := by
  simp [matrixZMod_10, Finsupp.single_apply, Prod.mk.injEq, ite_and]

open Classical in
private lemma matrixZModIdentity_36 (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (m : ℕ)
    (X : Matrix (Fin 2) (Fin 2) (ZMod p)) : matrixZMod_10 q ψ (m, -X) = matrixZMod_10 q ψ (m, X) := by
  have hd : (-X).det = X.det := by simp [Matrix.det_neg]
  have hq : zMod_12 (-X) ψ = 0 ↔ zMod_12 X ψ = 0 := by simp [zMod_12, Matrix.trace_neg]
  rw [matrixZModEqDet, matrixZModEqDet, hd]
  simp only [hq, zero_eq_neg, @eq_comm _ (0 : Matrix (Fin 2) (Fin 2) (ZMod p)) X]

private lemma matrixZModIdentity_30 (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (i m : ℕ)
    (X : Matrix (Fin 2) (Fin 2) (ZMod p)) : matrixZMod_11 ψ i (m, -X) = matrixZMod_11 ψ i (m, X) := by
  classical
  simp only [matrixZModIdentity_14, iffDetMatrix]

theorem existsExpLtOfLtOfLe
    (hL : PrimeMatrixCondition_3) (hW : PrimeZModCondition_2) (hE : PrimeZModCondition) (hG : PrimeZModCondition_5)
    (hS : PrimeZModCondition_3) (hJImpl : PeriodPairCondition) (hR : PrimeZModCondition_4) (withTopInProof_7 : CorollariesCondition) (hO : AnalyticOrderAtOfComplexCondition)
    (hT : FiniteDimensionalDualCondition) {t : ZMod p} (hp : 37 ≤ p) (ht : t ≠ 0)
    (hw : MvPolynomialAevalCondition_4 (rootSharpMordellConjecture_3 t) hOMembership_4 hMinpolyIdentity_7) (h1 : hOMembership_4 0 = 1) (hq : hMinpolyIdentity_7 0 = q)
    (hwO : ∀ n : ℕ, 0 < n → exp (-2 * π * n / √p) / 1000 ≤ hOMembership_4 n ∧ hOMembership_4 n ≤ 39 * exp (-(n : ℝ) / √p))
    (hValuePos_33 : ∀ n : ℕ, 0 < n →
      exp (-2 * π * n / (p * √p)) / 1000 ≤ hMinpolyIdentity_7 n ∧ hMinpolyIdentity_7 n ≤ 39 * exp (-(n : ℝ) / (p * √p))) :
    ∃ N₀ m₀ c F, DetModularGroupCondition t N₀ m₀ c F ∧ DetZModCondition hOMembership_4 hMinpolyIdentity_7 t N₀ m₀ c := by
  have hpos : ∀ i, 0 < expInProof_34 hOMembership_4 hMinpolyIdentity_7 i := fun i => by
    have h2 : 0 < hOMembership_4 (corollariesInProof_32 i) := lt_of_lt_of_le (by positivity) (hwO _ (Nat.succ_pos _)).1
    have h3 : 0 < hMinpolyIdentity_7 (corollariesInProof_32 i) := lt_of_lt_of_le (by positivity) (hValuePos_33 _ (Nat.succ_pos _)).1
    unfold expInProof_34
    split_ifs <;> first | omega | linarith
  obtain ⟨a, ha0, ha⟩ := existsModularFormMDiff
  have : FiniteDimensional ℚ (MatrixZModCarrier p) :=
    finiteDimensionalInProof_4 hW hE hG hS hJImpl withTopInProof_7 ha ha0
  have hp2 : p ≠ 2 := by omega
  have hsum := hasSumGtExp hp2
    (fun lam hlam => existsLamFinsuppLam hL hW hE hG hS hJImpl hR withTopInProof_7 hO hp ha ha0 lam hlam) ht hw h1 hq
  obtain ⟨m₀, hm₀, hk, w', hw', hrel⟩ := hT (MatrixZModCarrier p)
    (Submodule.Quotient.mk (matrixZMod_10 q (rootSharpMordellConjecture_3 t)))
    (fun i => Submodule.Quotient.mk (matrixZMod_11 (rootSharpMordellConjecture_3 t) i)) (expInProof_34 hOMembership_4 hMinpolyIdentity_7)
    hpos hsum (3 * p ^ 2) 3 (by norm_num)
  obtain ⟨M₀, hOneBound_23⟩ := hk
  have hM : p ^ 2 ≤ M₀ := by
    generalize p ^ 2 = x at hm₀ ⊢
    omega
  have hw'' : ∀ i < 3 * M₀, 9999 / 10000 * expInProof_34 hOMembership_4 hMinpolyIdentity_7 i ≤ (w' i : ℝ) ∧
      (w' i : ℝ) ≤ 10001 / 10000 * expInProof_34 hOMembership_4 hMinpolyIdentity_7 i := fun i hi => hw' i (by omega)
  have hmem : matrixZMod_16 q (rootSharpMordellConjecture_3 t) (3 * M₀) w' ∈ submoduleMatrix_26 p ⊔ submoduleMatrix_27 p := by
    rw [← Submodule.Quotient.mk_eq_zero, ← hOneBound_23, ← hrel, matrixZMod_16, Submodule.Quotient.mk_add]
    congr 1
    exact (map_sum (submoduleMatrix_26 p ⊔ submoduleMatrix_27 p).mkQ _ _).trans (by simp)
  have heven : ∀ m X, matrixZMod_16 q (rootSharpMordellConjecture_3 t) (3 * M₀) w' (m, -X) = matrixZMod_16 q (rootSharpMordellConjecture_3 t) (3 * M₀) w' (m, X) := by
    intro m X
    classical
    simp only [matrixZMod_16, Finsupp.coe_add, Pi.add_apply, Finsupp.finsetSum_apply, Finsupp.smul_apply,
      matrixZModIdentity_30, matrixZModIdentity_36]
  have hcongrImpl : ∀ m X, matrixZMod_16 q (rootSharpMordellConjecture_3 t) (3 * M₀) w' (m, X) ≠ 0 → (m : ZMod p) = X.det := by
    intro m X hNeInProof
    by_contra hc
    apply hNeInProof
    classical
    simp only [matrixZMod_16, Finsupp.coe_add, Pi.add_apply, Finsupp.finsetSum_apply, Finsupp.smul_apply,
      matrixZModIdentity_14, matrixZModEqDet]
    have hz : ∀ i, ¬(corollariesInProof_32 i = m ∧ DepthCondition (rootSharpMordellConjecture_3 t) i X) := by
      rintro i ⟨rfl, h, -⟩
      exact hc h.symm
    have h1 : ¬(0 = m ∧ X.det = 0 ∧ zMod_12 X (rootSharpMordellConjecture_3 t) = 0) := by
      rintro ⟨rfl, h, -⟩
      exact hc (by simp [h])
    have h2 : ¬(0 = m ∧ (0 : Matrix (Fin 2) (Fin 2) (ZMod p)) = X) := by
      rintro ⟨rfl, rfl⟩
      exact hc (by simp)
    simp only [hz, h1, h2, ↓reduceIte, smul_zero, Finset.sum_const_zero, add_zero]
  obtain ⟨F, hF, hP⟩ := existsSubmoduleMemSup hL heven hcongrImpl hmem
  obtain ⟨N₀, c, F', h⟩ := existsHcCoeffIdentity ht hp hM hw'' hwO hValuePos_33 hF hP
  exact ⟨N₀, M₀, c, F', h⟩

end Classes

theorem expBound_206 {b : ℝ} (hb : 0 ≤ b) (n : ℕ) : exp (-2 * π * n / b) / 1000 ≤ exp (-2 * π * n / b) ∧
    exp (-2 * π * n / b) ≤ 39 * exp (-(n : ℝ) / b) := by
  have h : exp (-2 * π * n / b) ≤ exp (-(n : ℝ) / b) := exp_le_exp.2
    (div_le_div_of_nonneg_right (by nlinarith [pi_gt_three, n.cast_nonneg (α := ℝ)]) hb)
  exact ⟨by linarith [exp_pos (-2 * π * n / b)], by linarith [exp_pos (-(n : ℝ) / b)]⟩

theorem finiteDimensionalFiniteDimensional (hL : PrimeMatrixCondition_3) (hW : PrimeZModCondition_2) (hE : PrimeZModCondition) (hG : PrimeZModCondition_5)
    (hS : PrimeZModCondition_3) (hJImpl : PeriodPairCondition) (hR : PrimeZModCondition_4) (withTopInProof_7 : CorollariesCondition) (hO : AnalyticOrderAtOfComplexCondition)
    (hT : FiniteDimensionalDualCondition) : DenCofCondition := fun p _ t hp ht => by
  obtain ⟨N₀, m₀, c, F, h, -⟩ := existsExpLtOfLtOfLe (q := 1)
    (hOMembership_4 := fun n => exp (-2 * π * n / √p)) (hMinpolyIdentity_7 := fun n => exp (-2 * π * n / (p * √p)))
    hL hW hE hG hS hJImpl hR withTopInProof_7 hO hT hp ht
    (fun _ _ hG => (hG.summableGtHasSum hL (valueNeZero_127 t)).2) (by simp) (by simp)
    (fun n _ => expBound_206 (by positivity) n) (fun n _ => expBound_206 (by positivity) n)
  exact ⟨N₀, m₀, c, F, h⟩

end Corollaries
