module
public import P.BinaryFormInterpolation.RationalMapPullbacks.InlInr

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
namespace ZeroFreeHalfPlane.Field.IsGaloisSubTheory.NatDegreeMulLeIsGaloisTheory
open ArithmeticProofFramework Polynomial
open ZeroFreeHalfPlane.NatDegreeMulLeReflectMulTheory (supportCoeff_4 reflectMul_2 univEqSum supportCoeffLeSum reflectEqSupportCoeff coeffIdentity_15 coeffIdentity_12 natDegreeLeJ natDegreeLeSum reflectIdentity reflectEqPow reflectEqProd isCoprimeInProof notNatDegreeLeOfDvdCNeZero dEqZero_2)

section ZXCondition
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : SubmoduleMaskElimMaskData L} {k : ℕ} (E : h.SupportMonomialDataMatrixExtData k) {s : Fin k → ℕ} {W : ℤ → h.W.M.Sub Unit}

theorem stepMembership_2 (hW : h.SubAntiAntitoneErrData E s W) (n : ℤ) (w : Fin k) {y : h.W.M.W}
    (hy : (fun _ : Unit => y) ∈ (W (n - 1)).1) :
    (fun _ : Unit => y) ∈ ((E.z w).step (((n - 2 : ℤ) * s w : ℤ) : ℝ)).1 := by
  have h := hW.le w (n - 2)
  rw [show n - 2 + 1 = n - 1 by ring] at h
  have := SubmoduleSystem.Sub.iffIffConst.1 h hy
  simpa using this

theorem subMembership_9 (hW : h.SubAntiAntitoneErrData E s W) (n : ℤ) (p : Σ v, Fin (s v)) {y : h.W.M.W}
    (hy : (fun _ : Unit => y) ∈ ((E.z p.1).step (((n + 1 : ℤ) : ℝ) * s p.1 - p.2)).1) :
    (fun _ : Unit => y) ∈ (W (n - 1)).1 := by
  have hi : ((p.2 : ℕ) : ℝ) + 1 ≤ s p.1 := by exact_mod_cast p.2.2
  have h1 := stepMembership_5 (E.z p.1) (a := (n : ℝ) * s p.1) (by push_cast; linarith) hy
  exact SubmoduleSystem.Sub.iffIffConst.1 (hW.ge p.1 n) h1

theorem coeffMemSum_2 (hW : h.SubAntiAntitoneErrData E s W) (n : ℤ) {e : ℕ} (he : 2 * ∑ v, s v + 1 ≤ e)
    (p : Σ v, Fin (s v)) {y : h.W.M.W}
    (hy : (fun _ : Unit => y) ∈ ((E.z p.1).step (((n + 1 : ℤ) : ℝ) * s p.1 - p.2)).1) (w : Fin k) :
    coeffInProof (e + ∑ v, s v) (supportCoeff_4 s e (reflectMul E) p) y ∈ (subInProof_26 E w ((n + 1) * s w) (e + ∑ v, s v)).1 := by
  have hsum := univEqSum he p
  have hd1Impl : (1 : L[X]).natDegree < 1 := by simp
  obtain ⟨v, i⟩ := p
  by_cases hw : w = v
  · subst hw
    have hy' : (fun _ : Unit => y) ∈ ((E.z w).step (((n + 1) * s w - i : ℤ) : ℝ)).1 := by
      convert hy using 3
      push_cast
      ring_nf
    have h0 := coeffMembership_2 E w hy'
    have h1 := coeffMemSum E w hd1Impl h0 (Finset.univ.erase w) (fun u => reflectMul E u 0) (fun u => 3 * s u)
    have hd2Impl : ((∏ u ∈ Finset.univ.erase w, natDegreeLinearLe (reflectMul E u 0) ^ (3 * s u)) * 1).natDegree <
        1 + ∑ u ∈ Finset.univ.erase w, 3 * s u := by
      rw [mul_one]
      exact (natDegreeLeSum _ _ _).trans_lt (by omega)
    have h2 := coeffMemAdd_3 E w hd2Impl h1 (reflectMul E w 1) (reflectMul_2 s e w - i)
    have hD3EqAdd : (natDegreeLinearLe (reflectMul E w 1) ^ (reflectMul_2 s e w - i) *
        ((∏ u ∈ Finset.univ.erase w, natDegreeLinearLe (reflectMul E u 0) ^ (3 * s u)) * 1)).natDegree <
        1 + ∑ u ∈ Finset.univ.erase w, 3 * s u + (reflectMul_2 s e w - i) := by
      rw [mul_one]
      exact natDegree_mul_le.trans_lt (Nat.add_le_add (natDegreeLeJ _ _)
        (natDegreeLeSum _ _ _) |>.trans_lt (by omega))
    have h3 := coeffMemAdd_2 E w hD3EqAdd h2 i
    have hQ : natDegreeLinearLe (E.g w 0 0, E.g w 0 1) ^ (i : ℕ) * (natDegreeLinearLe (reflectMul E w 1) ^ (reflectMul_2 s e w - i) *
        ((∏ u ∈ Finset.univ.erase w, natDegreeLinearLe (reflectMul E u 0) ^ (3 * s u)) * 1)) = supportCoeff_4 s e (reflectMul E) ⟨w, i⟩ := by
      simp only [supportCoeff_4, reflectMul, mul_one, mul_assoc]
    rw [hQ, show (n + 1) * (s w : ℤ) - i + i = (n + 1) * s w by ring] at h3
    exact (coeffIff_4 E w (by simp only at hsum; omega)).1 h3
  · have hwv : w ∈ Finset.univ.erase v := Finset.mem_erase.2 ⟨hw, Finset.mem_univ w⟩
    have hy' := stepMembership_2 E hW n w (subMembership_9 E hW n ⟨v, i⟩ hy)
    have h0 := coeffMembership_2 E w hy'
    have h1 := coeffMemSum E w hd1Impl h0 ((Finset.univ.erase v).erase w) (fun u => reflectMul E u 0)
      (fun u => 3 * s u)
    set T := ∑ u ∈ (Finset.univ.erase v).erase w, 3 * s u with hT
    set P := (∏ u ∈ (Finset.univ.erase v).erase w, natDegreeLinearLe (reflectMul E u 0) ^ (3 * s u)) * 1 with hP
    have hdP : P.natDegree < 1 + T := by
      rw [hP, mul_one]
      exact (natDegreeLeSum _ _ _).trans_lt (by omega)
    have h2 := coeffMemAdd_3 E w hdP h1 (reflectMul E v 1) (reflectMul_2 s e v - i)
    have hD3EqAdd : (natDegreeLinearLe (reflectMul E v 1) ^ (reflectMul_2 s e v - i) * P).natDegree < 1 + T + (reflectMul_2 s e v - i) :=
      natDegree_mul_le.trans_lt (by have := natDegreeLeJ (reflectMul E v 1) (reflectMul_2 s e v - i); omega)
    have h3 := coeffMemAdd_3 E w hD3EqAdd h2 (reflectMul E v 0) i
    have distInProof_14 : (natDegreeLinearLe (reflectMul E v 0) ^ (i : ℕ) * (natDegreeLinearLe (reflectMul E v 1) ^ (reflectMul_2 s e v - i) * P)).natDegree <
        1 + T + (reflectMul_2 s e v - i) + i :=
      natDegree_mul_le.trans_lt (by have := natDegreeLeJ (reflectMul E v 0) i; omega)
    have h4 := coeffMemAdd_2 E w distInProof_14 h3 (3 * s w)
    have hQ : natDegreeLinearLe (E.g w 0 0, E.g w 0 1) ^ (3 * s w) * (natDegreeLinearLe (reflectMul E v 0) ^ (i : ℕ) *
        (natDegreeLinearLe (reflectMul E v 1) ^ (reflectMul_2 s e v - i) * P)) = supportCoeff_4 s e (reflectMul E) ⟨v, i⟩ := by
      rw [hP, supportCoeff_4, ← Finset.mul_prod_erase (Finset.univ.erase v) (fun u => natDegreeLinearLe (reflectMul E u 0) ^ (3 * s u)) hwv]
      simp only [reflectMul]
      ring
    have hT' : T + 3 * s w = ∑ u ∈ Finset.univ.erase v, 3 * s u :=
      Finset.sum_erase_add _ (fun u => 3 * s u) hwv
    rw [hQ, show (n - 2) * (s w : ℤ) + ((3 * s w : ℕ) : ℤ) = (n + 1) * s w by push_cast; ring] at h4
    exact (coeffIff_4 E w (by simp only at hsum; omega)).1 h4

theorem submoduleSystemLeSum (hW : h.SubAntiAntitoneErrData E s W) (n : ℤ) {e : ℕ} (he : 2 * ∑ v, s v + 1 ≤ e) :
    SubmoduleSystem.Sub.map (matrixInProof_142 E s e) (SubmoduleSystem.Sub.directSum (subInProof_20 E s n e)
      (BinaryForms.piSubspace fun p : (Σ v, Fin (s v)) => (E.z p.1).step (((n + 1 : ℤ) : ℝ) * s p.1 - p.2))) ≤
      subInProof_20 E s (n + 1) (e + ∑ v, s v) := by
  refine le_iInf fun w => ?_
  rw [SubmoduleSystem.Sub.comapSubmoduleIff, SubmoduleSystem.Sub.iffIffConst]
  intro x hx
  rw [SubmoduleSystem.Sub.directSumSubmodulesIffInl] at hx
  rw [SubmoduleSystem.Sub.submoduleSystemIffArithmeticAction, arithmeticActionIdentity_29]
  refine Submodule.add_mem _ ?_ (Submodule.sum_mem _ fun p _ => ?_)
  · have h1 := hx.1
    rw [← submoduleSystemIdentity_6 E s n e] at h1
    exact SubmoduleSystem.Sub.iffIffConst.1 (iInf_le (fun v => subInProof_26 E v ((n + 1) * s v) (e + ∑ v, s v)) w)
      (SubmoduleSystem.Sub.submoduleSystemIffArithmeticAction.1 h1)
  · exact coeffMemSum_2 E hW n he p ((BinaryForms.iffEquivIdentity _ _).1 hx.2 p) w

end ZXCondition

end ZeroFreeHalfPlane.Field.IsGaloisSubTheory.NatDegreeMulLeIsGaloisTheory
