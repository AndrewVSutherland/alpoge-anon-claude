module
public import P.BinaryFormInterpolation.RationalMapPullbacks.SubmoduleSystemLeSum

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
namespace ZeroFreeHalfPlane.Field.IsGaloisSubTheory.NatDegreeMulLeIsGaloisTheory
open ArithmeticProofFramework Polynomial
open ZeroFreeHalfPlane.NatDegreeMulLeReflectMulTheory (supportCoeff_4 reflectMul_2 univEqSum supportCoeffLeSum reflectEqSupportCoeff coeffIdentity_15 coeffIdentity_12 natDegreeLeJ natDegreeLeSum reflectIdentity reflectEqPow reflectEqProd isCoprimeInProof notNatDegreeLeOfDvdCNeZero dEqZero_2)

section Values
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : SubmoduleMaskElimMaskData L} {k : ℕ} (E : h.SupportMonomialDataMatrixExtData k) {s : Fin k → ℕ} {W : ℤ → h.W.M.Sub Unit}

theorem mulIff_24 {n : ℤ} {e : ℕ} {x : Fin e → h.W.M.W} :
    x ∈ (subInProof_20 E s n e).1 ↔ ∀ v, x ∈ (subInProof_26 E v (n * s v) e).1 := by
  rw [subInProof_20, ← Finset.inf_univ_eq_iInf, SubmoduleSystem.Sub.infIdentity, Finset.inf_univ_eq_iInf, Submodule.mem_iInf]

theorem submoduleSystemEqSum_2 (h₀ : E.subalgebraMvPolynomial (0, 1)) (hW : h.SubAntiAntitoneErrData E s W) (n : ℤ) {e : ℕ}
    (he : 2 * ∑ v, s v + 1 ≤ e) :
    SubmoduleSystem.Sub.map (matrixInProof_142 E s e) (SubmoduleSystem.Sub.directSum (subInProof_20 E s n e)
      (BinaryForms.piSubspace fun p : (Σ v, Fin (s v)) => (E.z p.1).step (((n + 1 : ℤ) : ℝ) * s p.1 - p.2))) =
      subInProof_20 E s (n + 1) (e + ∑ v, s v) := by
  have hle := submoduleSystemLeSum E hW n he
  have hkerImpl : ∀ S : h.W.M.Sub (Fin e ⊕ (Σ v, Fin (s v))),
      S ⊓ SubmoduleSystem.Sub.comap (matrixInProof_142 E s e) ⊥ = ⊥ := by
    intro S
    refine eq_bot_iff.2 (SubmoduleSystem.Sub.iffIffConst.2 fun x hx => ?_)
    have h2 : arithmeticAction h.W.M.W (matrixInProof_142 E s e) x = 0 := by
      have := (Submodule.mem_inf.1 hx).2
      rw [SubmoduleSystem.Sub.submoduleSystemIffArithmeticAction] at this
      simpa using this
    rw [xEqZero_8 E h₀ he h2]
    exact Submodule.zero_mem _
  have hlg : FiniteMassSubmoduleSystem.rank (subInProof_20 E s (n + 1) (e + ∑ v, s v)) ≤ FiniteMassSubmoduleSystem.rank (SubmoduleSystem.Sub.map (matrixInProof_142 E s e)
      (SubmoduleSystem.Sub.directSum (subInProof_20 E s n e)
        (BinaryForms.piSubspace fun p : (Σ v, Fin (s v)) => (E.z p.1).step (((n + 1 : ℤ) : ℝ) * s p.1 - p.2)))) := by
    refine (sumLeRange E s n e).trans (le_of_eq ?_)
    have hmapImpl := FiniteMassSubmoduleSystem.rank_eq_rank_map_add_rank_inf_ker (matrixInProof_142 E s e) (SubmoduleSystem.Sub.directSum (subInProof_20 E s n e)
      (BinaryForms.piSubspace fun p : (Σ v, Fin (s v)) => (E.z p.1).step (((n + 1 : ℤ) : ℝ) * s p.1 - p.2)))
    rw [hkerImpl, FiniteMassSubmoduleSystem.rank_bot, add_zero] at hmapImpl
    rw [← hmapImpl, FiniteMassSubmoduleSystem.rank_directSum, BinaryForms.sumIdentity_7, Fintype.sum_sigma]
    congr 1
    exact Finset.sum_congr rfl fun v _ =>
      (Fin.sum_univ_eq_sum_range (fun i => FiniteMassSubmoduleSystem.rank ((E.z v).step (((n + 1 : ℤ) : ℝ) * s v - i))) (s v)).symm
  exact hle.lt_or_eq.resolve_left fun hlt => absurd (FiniteMassSubmoduleSystem.strictMono_rank hlt) (not_lt.2 hlg)

theorem arithmeticActionIdentity_42 {e : ℕ} (he : 0 < e) (x : Fin e → h.W.M.W) :
    arithmeticAction h.W.M.W (BinaryForms.monomialRow ((0 : L), (1 : L)) e) x = fun _ => x ⟨0, he⟩ := by
  funext u
  rw [arithmeticActionEqSum, Finset.sum_eq_single ⟨0, he⟩]
  · simp [BinaryForms.monomialRow]
  · intro j _ hj
    have : (j : ℕ) ≠ 0 := fun h => hj (Fin.ext h)
    simp [BinaryForms.monomialRow, zero_pow this]
  · simp

theorem arithmeticActionEqCoeff (Q : L[X]) {e N : ℕ} (he : 0 < e) (hN : 0 < N) (x : Fin e → h.W.M.W) :
    arithmeticAction h.W.M.W (BinaryForms.polyMulMatrix Q e N) x ⟨0, hN⟩ = Q.coeff 0 • x ⟨0, he⟩ := by
  rw [arithmeticActionEqSum, Finset.sum_eq_single ⟨0, he⟩]
  · simp [BinaryForms.polyMulMatrix]
  · intro j _ hj
    have hj0 : (0 : ℕ) ≠ j := fun h => hj (Fin.ext h.symm)
    simp [BinaryForms.polyMulMatrix, hj0]
  · simp

theorem coeffNeZero_5 (h₀ : E.subalgebraMvPolynomial (0, 1)) : (subInProof_47 E s).coeff 0 ≠ 0 := by
  rw [coeff_zero_eq_eval_zero, subInProof_47, eval_prod]
  exact Finset.prod_ne_zero_iff.2 fun v _ => by
    rw [eval_pow]
    exact pow_ne_zero _ (by simpa using valueNeZero_75 E h₀ v)

theorem coeffMembership_6 (hW : h.SubAntiAntitoneErrData E s W) (n : ℤ) {e : ℕ} (he : 2 * ∑ v, s v + 1 ≤ e) {y : h.W.M.W}
    (hy : (fun _ : Unit => y) ∈ (W (n - 1)).1) : coeffInProof e (subInProof_47 E s ^ 2) y ∈ (subInProof_20 E s n e).1 := by
  rw [mulIff_24]
  intro w
  have hd1Impl : (1 : L[X]).natDegree < 1 := by simp
  have hw : w ∈ (Finset.univ : Finset (Fin k)) := Finset.mem_univ w
  have h0 := coeffMembership_2 E w (stepMembership_2 E hW n w hy)
  have h1 := coeffMemSum E w hd1Impl h0 (Finset.univ.erase w) (fun u => reflectMul E u 0) (fun u => s u * 2)
  set T := ∑ u ∈ Finset.univ.erase w, s u * 2 with hT
  set P := (∏ u ∈ Finset.univ.erase w, natDegreeLinearLe (reflectMul E u 0) ^ (s u * 2)) * 1 with hP
  have hdP : P.natDegree < 1 + T := by
    rw [hP, mul_one]
    exact (natDegreeLeSum _ _ _).trans_lt (by omega)
  have h2 := coeffMemAdd_2 E w hdP h1 (s w * 2)
  have hD3EqAdd : (natDegreeLinearLe (E.g w 0 0, E.g w 0 1) ^ (s w * 2) * P).natDegree < 1 + T + s w * 2 :=
    natDegree_mul_le.trans_lt (by have := natDegreeLeJ (E.g w 0 0, E.g w 0 1) (s w * 2); omega)
  have hT' : T + s w * 2 = (∑ v, s v) * 2 := by
    rw [hT, Finset.sum_erase_add _ (fun u => s u * 2) hw, Finset.sum_mul]
  have h3 := coeffMemAdd_3 E w hD3EqAdd h2 ((0 : L), (1 : L)) (e - 1 - 2 * ∑ v, s v)
  have hQ : natDegreeLinearLe ((0 : L), (1 : L)) ^ (e - 1 - 2 * ∑ v, s v) * (natDegreeLinearLe (E.g w 0 0, E.g w 0 1) ^ (s w * 2) * P) =
      subInProof_47 E s ^ 2 := by
    have e1 : natDegreeLinearLe ((0 : L), (1 : L)) = 1 := by simp [natDegreeLinearLe]
    rw [e1, one_pow, one_mul, hP, mul_one, reflectMulIdentity,
      ← Finset.mul_prod_erase Finset.univ (fun u => natDegreeLinearLe (reflectMul E u 0) ^ s u) hw, mul_pow, ← Finset.prod_pow]
    simp only [← pow_mul]
    rfl
  rw [hQ, show (n - 2) * (s w : ℤ) + ((s w * 2 : ℕ) : ℤ) = n * s w by push_cast; ring] at h3
  exact (coeffIff_4 E w (by omega)).1 h3

theorem subLeSubmoduleSystem (h₀ : E.subalgebraMvPolynomial (0, 1)) (hW : h.SubAntiAntitoneErrData E s W) (n : ℤ) {e : ℕ} (he : 2 * ∑ v, s v + 1 ≤ e) :
    W (n - 1) ≤ SubmoduleSystem.Sub.map (BinaryForms.monomialRow ((0 : L), (1 : L)) e) (subInProof_20 E s n e) := by
  have he0 : 0 < e := by omega
  have hc : (subInProof_47 E s ^ 2).coeff 0 ≠ 0 := by
    rw [pow_two, mul_coeff_zero]
    exact mul_ne_zero (coeffNeZero_5 E h₀) (coeffNeZero_5 E h₀)
  rw [SubmoduleSystem.Sub.iffIffConst]
  intro y hy
  have hy' : (fun _ : Unit => y ()) ∈ (W (n - 1)).1 := hy
  refine SubmoduleSystem.Sub.specIffTop.2 ⟨((subInProof_47 E s ^ 2).coeff 0)⁻¹ • coeffInProof e (subInProof_47 E s ^ 2) (y ()),
    Submodule.smul_mem _ _ (coeffMembership_6 E hW n he hy'), ?_⟩
  rw [map_smul, arithmeticActionIdentity_42 he0]
  funext u
  simp [coeffInProof, smul_smul, inv_mul_cancel₀ hc]

end Values

end ZeroFreeHalfPlane.Field.IsGaloisSubTheory.NatDegreeMulLeIsGaloisTheory
