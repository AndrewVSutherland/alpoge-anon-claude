module

public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.IntegralFinsetSumMeasureBotUnique
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.DirectedE
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.FreeAlgebraLePow2

@[expose] public section

noncomputable section
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework

section Frame
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

def subInProof_97 (z : M.F) (c : ℤ) (e : ℕ) : M.Sub (Fin e) :=
  BinaryForms.piSubspace fun i : Fin e => z.step ((c : ℝ) - (i : ℝ))

theorem stepIff_6 {z : M.F} {c : ℤ} {e : ℕ} {x : Fin e → M.W} :
    x ∈ (subInProof_97 z c e).1 ↔ ∀ j : Fin e, (fun _ : Unit => x j) ∈ (z.step ((c : ℝ) - (j : ℝ))).1 :=
  BinaryForms.iffEquivIdentity _ _

theorem arithmeticActionEqSub_2 (α β : K) {e : ℕ} (x : Fin e → M.W) (i : Fin (e + 1)) :
    arithmeticAction M.W (BinaryForms.linearMulMatrix α β e) x i =
      (if h : 0 < (i : ℕ) then α • x ⟨(i : ℕ) - 1, by omega⟩ else 0) +
        (if h : (i : ℕ) < e then β • x ⟨i, h⟩ else 0) := by
  rw [arithmeticActionEqSum]
  simp only [BinaryForms.linearMulMatrix, add_smul, ite_smul, zero_smul, Finset.sum_add_distrib]
  congr 1
  · split_ifs with h
    · rw [Finset.sum_eq_single ⟨(i : ℕ) - 1, by omega⟩]
      · rw [if_pos (by simp; omega)]
      · intro b _ hb
        rw [if_neg]
        intro h'
        apply hb
        ext
        simp
        omega
      · intro h'
        exact absurd (Finset.mem_univ _) h'
    · rw [Finset.sum_eq_zero]
      intro j _
      rw [if_neg]
      omega
  · split_ifs with h
    · rw [Finset.sum_eq_single ⟨i, h⟩]
      · rw [if_pos rfl]
      · intro b _ hb
        rw [if_neg]
        intro h'
        apply hb
        ext
        simp
        omega
      · intro h'
        exact absurd (Finset.mem_univ _) h'
    · rw [Finset.sum_eq_zero]
      intro j _
      rw [if_neg]
      omega

end Frame

section CoeffCondition
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

theorem addMembership_51 {S : M.Sub Unit} {u w : M.W} (hu : (fun _ : Unit => u) ∈ S.1)
    (hw : (fun _ : Unit => w) ∈ S.1) : (fun _ : Unit => u + w) ∈ S.1 :=
  S.1.add_mem hu hw

theorem smulMemMem_3 {S : M.Sub Unit} (c : K) {u : M.W} (hu : (fun _ : Unit => u) ∈ S.1) :
    (fun _ : Unit => c • u) ∈ S.1 :=
  S.1.smul_mem c hu

theorem subMembership_46 {S : M.Sub Unit} {u w : M.W} (hu : (fun _ : Unit => u) ∈ S.1)
    (hw : (fun _ : Unit => w) ∈ S.1) : (fun _ : Unit => u - w) ∈ S.1 :=
  S.1.sub_mem hu hw

theorem zeroMemMem_2 (S : M.Sub Unit) : (fun _ : Unit => (0 : M.W)) ∈ S.1 :=
  S.1.zero_mem

theorem stepMembership_5 (z : M.F) {a b : ℝ} (h : a ≤ b) {u : M.W} (hu : (fun _ : Unit => u) ∈ (z.step b).1) :
    (fun _ : Unit => u) ∈ (z.step a).1 :=
  SubmoduleSystem.Sub.iffIffConst.1 (z.anti h) hu

theorem submoduleSystemBound_3 (z : M.F) (c : ℤ) (e : ℕ) (α β : K) :
    subInProof_97 z c e ≤ SubmoduleSystem.Sub.comap (BinaryForms.linearMulMatrix α β e) (subInProof_97 z c (e + 1)) := by
  rw [SubmoduleSystem.Sub.iffIffConst]
  intro x hx
  rw [stepIff_6] at hx
  rw [SubmoduleSystem.Sub.submoduleSystemIffArithmeticAction, stepIff_6]
  intro i
  rw [arithmeticActionEqSub_2]
  apply addMembership_51
  · split_ifs with h
    · apply smulMemMem_3
      refine stepMembership_5 z ?_ (hx ⟨(i : ℕ) - 1, by omega⟩)
      simp only [Fin.val_mk]
      rw [Nat.cast_sub (by omega)]
      push_cast
      linarith
    · exact zeroMemMem_2 _
  · split_ifs with h
    · exact smulMemMem_3 β (hx ⟨i, h⟩)
    · exact zeroMemMem_2 _

theorem submoduleSystemIdentity_16 (z : M.F) (c : ℤ) (e : ℕ) :
    SubmoduleSystem.Sub.comap (BinaryForms.linearMulMatrix (1 : K) 0 e) (subInProof_97 z (c + 1) (e + 1)) = subInProof_97 z c e := by
  apply le_antisymm
  · rw [SubmoduleSystem.Sub.iffIffConst]
    intro x hx
    rw [SubmoduleSystem.Sub.submoduleSystemIffArithmeticAction, stepIff_6] at hx
    rw [stepIff_6]
    intro j
    have hvImpl : arithmeticAction M.W (BinaryForms.linearMulMatrix (1 : K) 0 e) x ⟨(j : ℕ) + 1, by omega⟩ = x j := by
      rw [arithmeticActionEqSub_2, dif_pos (by simp)]
      simp
    have h1 := hx ⟨(j : ℕ) + 1, by omega⟩
    rw [hvImpl] at h1
    convert h1 using 3
    simp only [Fin.val_mk]
    push_cast
    ring
  · rw [SubmoduleSystem.Sub.iffIffConst]
    intro x hx
    rw [stepIff_6] at hx
    rw [SubmoduleSystem.Sub.submoduleSystemIffArithmeticAction, stepIff_6]
    intro i
    rw [arithmeticActionEqSub_2]
    apply addMembership_51
    · split_ifs with h
      · apply smulMemMem_3
        have h2 := hx ⟨(i : ℕ) - 1, by omega⟩
        convert h2 using 3
        simp only [Fin.val_mk]
        rw [Nat.cast_sub (by omega)]
        push_cast
        ring
      · exact zeroMemMem_2 _
    · split_ifs with h
      · rw [zero_smul]; exact zeroMemMem_2 _
      · exact zeroMemMem_2 _

end CoeffCondition

section subalgebraMvPolynomial
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

theorem submoduleSystemIdentity_23 (z : M.F) (c : ℤ) (e : ℕ) (α : K) {β : K} (hβ : β ≠ 0) :
    SubmoduleSystem.Sub.comap (BinaryForms.linearMulMatrix α β e) (subInProof_97 z c (e + 1)) = subInProof_97 z c e := by
  refine le_antisymm ?_ (submoduleSystemBound_3 z c e α β)
  rw [SubmoduleSystem.Sub.iffIffConst]
  intro x hx
  rw [SubmoduleSystem.Sub.submoduleSystemIffArithmeticAction, stepIff_6] at hx
  rw [stepIff_6]
  have key : ∀ (j : ℕ) (hj : j < e), (fun _ : Unit => x ⟨j, hj⟩) ∈ (z.step ((c : ℝ) - (j : ℝ))).1 := by
    intro j
    induction j with
    | zero =>
      intro hj
      have h1 := hx ⟨0, by omega⟩
      rw [arithmeticActionEqSub_2, dif_neg (by simp), dif_pos (by simpa using hj), zero_add] at h1
      have h2 := smulMemMem_3 β⁻¹ h1
      simp only [smul_smul, inv_mul_cancel₀ hβ, one_smul] at h2
      simpa using h2
    | succ j ih =>
      intro hj
      have h1 := hx ⟨j + 1, by omega⟩
      rw [arithmeticActionEqSub_2, dif_pos (by simp), dif_pos (by simpa using hj)] at h1
      have hprev : (fun _ : Unit => α • x ⟨j, by omega⟩) ∈
          (z.step ((c : ℝ) - (((⟨j + 1, by omega⟩ : Fin (e + 1)) : ℕ) : ℝ))).1 := by
        apply smulMemMem_3
        refine stepMembership_5 z ?_ (ih (by omega))
        simp only [Fin.val_mk]
        push_cast
        linarith
      have h3 : (fun _ : Unit => β • x ⟨j + 1, hj⟩) ∈
          (z.step ((c : ℝ) - (((⟨j + 1, by omega⟩ : Fin (e + 1)) : ℕ) : ℝ))).1 := by
        have h4 := subMembership_46 h1 hprev
        have e4 : (fun _ : Unit => β • x ⟨j + 1, hj⟩) =
            (fun _ : Unit => α • x ⟨j, by omega⟩ + β • x ⟨j + 1, hj⟩ - α • x ⟨j, by omega⟩) := by
          funext
          abel
        rw [e4]
        exact h4
      have h5 := smulMemMem_3 β⁻¹ h3
      simp only [smul_smul, inv_mul_cancel₀ hβ, one_smul] at h5
      simpa using h5
  intro j
  exact key j j.2

end subalgebraMvPolynomial

section Transport
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

theorem submoduleSystemIdentity_14 {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (α β : K) (e : ℕ)
    (D : M.Sub (Fin (e + 1))) :
    SubmoduleSystem.Sub.comap (BinaryForms.linearMulMatrix α β e) (SubmoduleSystem.Sub.map (BinaryForms.symPowMatrix g (e + 1)) D) =
      SubmoduleSystem.Sub.map (BinaryForms.symPowMatrix g e)
        (SubmoduleSystem.Sub.comap (BinaryForms.linearMulMatrix (α * g⁻¹ 0 0 + β * g⁻¹ 1 0) (α * g⁻¹ 0 1 + β * g⁻¹ 1 1) e) D) := by
  rw [BinaryForms.SubSatTheory.matrixEqComapSubmodule hg, BinaryForms.SubSatTheory.matrixEqComapSubmodule hg, SubmoduleSystem.Sub.comapEqV,
    SubmoduleSystem.Sub.comapEqV, BinaryForms.ValCastSuccValSuccTheory.addIdentity_104]

end Transport

end ZeroFreeHalfPlane
