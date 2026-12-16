module
public import P.ThetaNullHeights.SpecialisedColumns.MatrixIdentity
public import P.ThetaNullHeights.SpecialisedColumns.HspanSubmodule

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights.ThetaNullHeight.LiftCondition_5

open Matrix

theorem adjugateEqDet_6 {K : Type} [CommRing K] {k : ℕ} (M : Matrix (Fin k) (Fin k) K) (r : Fin k → K) :
    r ᵥ* M.adjugate ᵥ* M = M.det • r := by
  rw [vecMul_vecMul, adjugate_mul, vecMul_smul, vecMul_one]

public theorem colHdiag : ColMatrixCondition := by
  intro K Q E _ g k A C E₀ P col hP hdiag hrank
  classical
  have mulLeAdd : ∀ i q, P⁻¹ * ∑ j, C (E₀ i) j * A j q = A i q := by
    intro i q
    simp only [hdiag, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [← mul_assoc, inv_mul_cancel₀ hP, one_mul]
  obtain ⟨I, hI⟩ : ∃ I, matrixGt (fun e q => P⁻¹ * ∑ j, C e j * A j q) col I ≠ 0 := by
    by_contra h
    push_neg at h
    exact hrank.1 (funext h)
  have hI' : ((Matrix.of fun a j => C (I a) j) * Matrix.of fun j b => A j (col b)).det ≠ 0 := by
    intro h0
    apply hI
    have h : (Matrix.of fun a b => P⁻¹ * ∑ j, C (I a) j * A j (col b)) =
        P⁻¹ • ((Matrix.of fun a j => C (I a) j) * Matrix.of fun j b => A j (col b)) := by
      ext a b
      simp [Matrix.mul_apply]
    rw [matrixGt, h, det_smul, h0, mul_zero]
  have hind : LinearIndependent K fun b : Fin k => fun j : Fin g => A j (col b) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hasCompactSupportInProof_5 : (Matrix.of fun j b => A j (col b)) *ᵥ c = 0 := by
      ext j
      have h := congrFun hc j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h
      simp only [mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
      rw [← h]
      exact Finset.sum_congr rfl fun b _ => mul_comm _ _
    have h := Matrix.eq_zero_of_mulVec_eq_zero hI' (by rw [← mulVec_mulVec, hasCompactSupportInProof_5, mulVec_zero])
    exact congrFun h
  obtain ⟨mvPolynomialIffEval, hrows⟩ := ConeCharZeroCondition.hspanSubmodule_2 K (Fin g) k _ hind
  have hinj : Function.Injective mvPolynomialIffEval := by
    intro a a' h
    by_contra hNeInProof
    exact hrows (Matrix.det_zero_of_column_eq hNeInProof fun i => by simp [h])
  have hk : k ≤ g := by simpa using Fintype.card_le_of_injective mvPolynomialIffEval hinj
  have hcard : Fintype.card {j // j ∉ Set.range mvPolynomialIffEval} = g - k := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin]
    congr 1
    have h := Set.card_range_of_injective hinj
    rw [Fintype.card_fin] at h
    convert h using 1
  let σ : Fin (g - k) ⊕ Fin k ≃ Fin g := (Equiv.sumComm _ _).trans ((Equiv.sumCongr (Equiv.ofInjective mvPolynomialIffEval hinj)
    (Fintype.equivFinOfCardEq hcard).symm).trans (Equiv.sumCompl (· ∈ Set.range mvPolynomialIffEval)))
  have hRevIdentity : ∀ i, σ (.inr i) = mvPolynomialIffEval i := fun i => rfl
  have sumApply : matrixInProof_285 A col σ = (Matrix.of fun i i' => A (mvPolynomialIffEval i') (col i))ᵀ := by
    ext i j
    simp [matrixInProof_285, hRevIdentity]
  have hμ : (matrixInProof_285 A col σ).det ≠ 0 := by
    rw [sumApply, det_transpose]
    exact hrows
  refine ⟨hk, σ, hμ, ?_, ?_⟩
  · intro i q
    haveI : Invertible (matrixInProof_285 A col σ) := (matrixInProof_285 A col σ).invertibleOfIsUnitDet (isUnit_iff_ne_zero.mpr hμ)
    have hN : (Matrix.fromBlocks (matrixInProof_285 A col σ) (Matrix.of fun s (_ : Unit) => A (σ (.inr s)) q)
        (Matrix.of fun (_ : Unit) t => A (σ (.inl i)) (col t))
        (Matrix.of fun (_ : Unit) (_ : Unit) => A (σ (.inl i)) q)).det = 0 := by
      let e : Fin k ⊕ Unit ≃ Fin (k + 1) := (Equiv.sumCongr (Equiv.refl _) finOneEquiv.symm).trans finSumFinEquiv
      let lamIdentityMatrix : Fin k ⊕ Unit → Fin g := Sum.elim (fun s => σ (.inr s)) fun _ => σ (.inl i)
      let cN : Fin k ⊕ Unit → Q := Sum.elim col fun _ => q
      have h0 := congrFun (hrank.2 (cN ∘ e.symm)) (E₀ ∘ lamIdentityMatrix ∘ e.symm)
      have hfb : Matrix.fromBlocks (matrixInProof_285 A col σ) (Matrix.of fun s (_ : Unit) => A (σ (.inr s)) q)
          (Matrix.of fun (_ : Unit) t => A (σ (.inl i)) (col t))
          (Matrix.of fun (_ : Unit) (_ : Unit) => A (σ (.inl i)) q) = Matrix.of fun a b => A (lamIdentityMatrix a) (cN b) := by
        ext a b
        rcases a with a | a <;> rcases b with b | b <;> rfl
      rw [hfb, ← det_reindex_self e]
      rw [matrixGt, Pi.zero_apply] at h0
      rw [← h0]
      congr 1
      ext a b
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply, Function.comp_apply, mulLeAdd]
    rw [det_fromBlocks₁₁, invOf_eq_nonsing_inv] at hN
    have h1 := (mul_eq_zero.mp hN).resolve_left hμ
    rw [det_unique] at h1
    simp only [Matrix.sub_apply, Matrix.of_apply, Matrix.mul_apply, Matrix.inv_def, Ring.inverse_eq_inv',
      Matrix.smul_apply, smul_eq_mul] at h1
    have hd := sub_eq_zero.mp h1
    rw [← Equiv.sum_comp σ, Fintype.sum_sum_type]
    simp only [elimMatrix_2, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true, vecMul, dotProduct]
    rw [hd, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun s _ => ?_
    have h3 : ∑ t, A (σ (.inl i)) (col t) * ((matrixInProof_285 A col σ).det⁻¹ * (matrixInProof_285 A col σ).adjugate t s) =
        (matrixInProof_285 A col σ).det⁻¹ * ∑ t, A (σ (.inl i)) (col t) * (matrixInProof_285 A col σ).adjugate t s := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun t _ => by ring
    rw [h3]
    field_simp
    ring
  · intro I
    set matrixInProof_20 : Matrix (Fin (g - k)) (Fin k) K :=
      Matrix.of fun i s => elimMatrix_2 A col σ i (σ (.inr s)) / (matrixInProof_285 A col σ).det with hMatrixBound_2
    set subgroupEquiv_3 : Matrix (Fin k) (Fin (g - k)) K := Matrix.of fun a i => C (I a) (σ (.inl i)) with hCm
    set TrdegOverCondition : Matrix (Fin k) (Fin k) K := Matrix.of fun a s => C (I a) (σ (.inr s)) with hMaxBound_2
    have hMatrixGtElim : (Matrix.of fun a b => Sum.elim (fun i j => elimMatrix_2 A col σ i j / (matrixInProof_285 A col σ).det)
        (fun i => C (I i)) a (σ b)) = Matrix.fromBlocks 1 matrixInProof_20 subgroupEquiv_3 TrdegOverCondition := by
      ext a b
      rcases a with i | a <;> rcases b with i' | s
      · simp only [Matrix.of_apply, Sum.elim_inl, elimMatrix_2, Equiv.symm_apply_apply, Matrix.fromBlocks_apply₁₁,
          Matrix.one_apply]
        split_ifs
        · exact div_self hμ
        · exact zero_div _
      · rfl
      · rfl
      · rfl
    have hdetImpl := matrixIdentity_443 σ (elimMatrix_2 A col σ) (fun i => C (I i)) hμ
    rw [hMatrixGtElim, det_fromBlocks_one₁₁] at hdetImpl
    have hValueEqZero_16 : ∀ i b, ∑ s, ((fun t => A (σ (.inl i)) (col t)) ᵥ* (matrixInProof_285 A col σ).adjugate) s *
        A (σ (.inr s)) (col b) = (matrixInProof_285 A col σ).det * A (σ (.inl i)) (col b) := by
      intro i b
      have h := congrFun (adjugateEqDet_6 (matrixInProof_285 A col σ) fun t => A (σ (.inl i)) (col t)) b
      simpa [vecMul, dotProduct, matrixInProof_285] using h
    have hprodImpl : (Matrix.of fun a b => ∑ j, C (I a) j * A j (col b)) = (TrdegOverCondition - subgroupEquiv_3 * matrixInProof_20) * matrixInProof_285 A col σ := by
      ext a b
      rw [Matrix.of_apply, ← Equiv.sum_comp σ, Fintype.sum_sum_type, Matrix.mul_apply]
      simp only [Matrix.sub_apply, Matrix.mul_apply, hMatrixBound_2, hCm, hMaxBound_2, Matrix.of_apply, sub_mul, Finset.sum_sub_distrib]
      have hkeyImpl : ∑ s, (∑ i, C (I a) (σ (.inl i)) * (elimMatrix_2 A col σ i (σ (.inr s)) /
          (matrixInProof_285 A col σ).det)) * matrixInProof_285 A col σ s b = -∑ i, C (I a) (σ (.inl i)) * A (σ (.inl i)) (col b) := by
        simp only [elimMatrix_2, Equiv.symm_apply_apply, Sum.elim_inr]
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        have h := hValueEqZero_16 i b
        calc ∑ s, C (I a) (σ (.inl i)) * (-((fun t => A (σ (.inl i)) (col t)) ᵥ* (matrixInProof_285 A col σ).adjugate) s /
              (matrixInProof_285 A col σ).det) * matrixInProof_285 A col σ s b =
            -(C (I a) (σ (.inl i)) / (matrixInProof_285 A col σ).det) * ∑ s, ((fun t => A (σ (.inl i)) (col t)) ᵥ*
              (matrixInProof_285 A col σ).adjugate) s * A (σ (.inr s)) (col b) := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun s _ => by simp only [matrixInProof_285, Matrix.of_apply]; ring
          _ = _ := by
              rw [h]
              field_simp
      rw [hkeyImpl]
      simp only [matrixInProof_285, Matrix.of_apply]
      ring
    rw [hprodImpl, det_mul, ← hdetImpl]
    ring

end Arithmetic.AbelianHeights.ThetaNullHeight.LiftCondition_5
