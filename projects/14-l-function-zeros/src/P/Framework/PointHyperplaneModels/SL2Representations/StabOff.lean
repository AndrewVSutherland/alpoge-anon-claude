module
public import P.Framework.PointHyperplaneModels.SL2Representations.StabSpecialLinearGroup
public import P.Framework.PointHyperplaneModels.SL2Representations.StabGeIffLe

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open SubmoduleSystem
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

theorem valueEqZero_606 [Infinite K] {V : Type*} [AddCommGroup V] [Module K V] {n : ℕ} {c : ℕ → V}
    (h : ∀ α : K, ∑ l ∈ Finset.range n, α ^ l • c l = 0) {l : ℕ} (hl : l < n) : c l = 0 := by
  refine (Module.forall_dual_apply_eq_zero_iff K (c l)).1 fun φ => ?_
  have hp : ∑ k ∈ Finset.range n, Polynomial.C (φ (c k)) * Polynomial.X ^ k = 0 := Polynomial.funext fun α => by
    have := congrArg φ (h α)
    simp only [map_sum, map_smul, smul_eq_mul, map_zero] at this
    simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_zero]
    rw [← this]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  have := congrArg (Polynomial.coeff · l) hp
  simpa [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, hl] using this

structure SubalgebraEndSignDegStabData (G : SubalgebraEndIdemSupportIdentityData_2 M) (ε : ℤ) (U : ℕ → M.toSubmoduleSystem.subalgebraEnd) (u : K → M.toSubmoduleSystem.subalgebraEnd) : Prop where
  sign : ε = 1 ∨ ε = -1
  zero : U 0 = 1
  deg : ∀ i (l : ℕ), G.π i * U l = U l * G.π (i + ε * l)
  detEqFromCols : ∀ α i (l : ℕ), G.π i * u α * G.π (i + ε * l) = α ^ l • (U l * G.π (i + ε * l))
  off : ∀ α i j, ε * (j - i) < 0 → G.π i * u α * G.π j = 0
  add : ∀ α β, u (α + β) = u α * u β

theorem SubalgebraEndUZeroStabData.signInl (S : SubalgebraEndUZeroStabData M) : SubalgebraEndSignDegStabData S.toSubalgebraEndIdemSupportIdentityData_2 1 S.U S.u where
  sign := .inl rfl
  zero := S.U_zero
  deg i l := by simpa using S.natDegreeLeD i l
  detEqFromCols α i l := by simpa using S.hAddEqPow α i l
  off α i j hij := S.updateMembership α i j (by omega)
  add := S.addEqMul_3

theorem SubalgebraEndUZeroStabData.signInr (S : SubalgebraEndUZeroStabData M) : SubalgebraEndSignDegStabData S.toSubalgebraEndIdemSupportIdentityData_2 (-1) S.V S.v where
  sign := .inr rfl
  zero := S.valueEqZero_93
  deg i l := by
    rw [neg_one_mul, ← sub_eq_add_neg]
    simpa using S.hAddEqMul (i - l) l
  detEqFromCols α i l := by
    rw [neg_one_mul, ← sub_eq_add_neg]
    simpa using S.hAddEqPow_2 α (i - l) l
  off α i j hij := S.hMulEqZero α i j (by omega)
  add := S.hAddEqMul_2

namespace SubalgebraEndSignDegStabData
variable {G : SubalgebraEndIdemSupportIdentityData_2 M} {ε : ℤ} {U : ℕ → M.toSubmoduleSystem.subalgebraEnd} {u : K → M.toSubmoduleSystem.subalgebraEnd} (h : SubalgebraEndSignDegStabData G ε U u)
include h

theorem cases (i j : ℤ) : ε * (j - i) < 0 ∨ ∃ l : ℕ, j = i + ε * l := by
  rcases h.sign with rfl | rfl
  · exact if hj : j < i then .inl (by omega) else .inr ⟨(j - i).toNat, by omega⟩
  · exact if hj : i < j then .inl (by omega) else .inr ⟨(i - j).toNat, by omega⟩

private theorem mulEqOne_104 : ε * ε = 1 := by rcases h.sign with rfl | rfl <;> rfl

private theorem iNeAdd (i : ℤ) {l : ℕ} (hl : 0 < l) : i ≠ i + ε * l := by rcases h.sign with rfl | rfl <;> omega

theorem wittVector_3 (α : K) (i : ℤ) : G.π i * u α * G.π i = G.π i := by simpa [h.zero, G.idem] using h.detEqFromCols α i 0

theorem valuationLeGam : u 0 = 1 := G.fEqG_3 fun a b => by
  rw [mul_one, G.mulIdentity_76]
  rcases h.cases a b with hab | ⟨l, rfl⟩
  · rw [h.off 0 a b hab, ite_eq_right]
    rintro rfl
    simp at hab
  · rcases l.eq_zero_or_pos with rfl | hl
    · simpa [h.zero, G.idem] using h.detEqFromCols 0 a 0
    · rw [h.detEqFromCols, zero_pow hl.ne', zero_smul, ite_eq_right (h.iNeAdd a hl)]

def mvPolynomialIdentity (α : K) : M.toSubmoduleSystem.subalgebraEndˣ where
  val := u α
  inv := u (-α)
  val_inv := by rw [← h.add, add_neg_cancel, h.valuationLeGam]
  inv_val := by rw [← h.add, neg_add_cancel, h.valuationLeGam]

theorem isUnitInProof_6 (α β : K) : h.mvPolynomialIdentity (α + β) = h.mvPolynomialIdentity α * h.mvPolynomialIdentity β := Units.ext (h.add α β)

theorem oneIdentity_79 : h.mvPolynomialIdentity 0 = 1 := Units.ext h.valuationLeGam

theorem unitsEq (α : K) : h.mvPolynomialIdentity (-α) = (h.mvPolynomialIdentity α)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← h.isUnitInProof_6, neg_add_cancel, h.oneIdentity_79])

theorem mulIdentity_306 {τ : ℤ → K} {t : K} (hτ : ∀ i (l : ℕ), τ (i + ε * l) = τ i * t ^ l) (α : K) :
    G.instMulIdentityCard τ * u (α * t) = u α * G.instMulIdentityCard τ := G.fEqG_3 fun a b => by
  rw [G.mulIdentity_278, G.mulIdentity_263]
  rcases h.cases a b with hab | ⟨l, rfl⟩
  · simp [h.off _ a b hab]
  · rw [h.detEqFromCols, h.detEqFromCols, hτ, smul_smul, smul_smul]
    congr 1
    ring

theorem adjoinLeSubmodule {T : M.Sub Unit} (hπ : ∀ i, Stab (G.π i) T) (hU : ∀ l, Stab (U l) T) (α : K) : Stab (u α) T :=
  G.stabInProof_6 fun i j => by
    rcases h.cases i j with hij | ⟨l, rfl⟩
    · rw [h.off α i j hij]
      exact Stab.aevalIff T
    · rw [h.detEqFromCols]
      exact ((hU l).mul (hπ _)).smul _

theorem fromBlocksIdentity_2 (α β : K) (i : ℤ) (n : ℕ) : G.π i * (u α * u β) * G.π (i + ε * n) =
    ∑ l ∈ Finset.range (n + 1), (α ^ l * β ^ (n - l)) • (U l * U (n - l) * G.π (i + ε * n)) := by
  have inj : Set.InjOn (fun l : ℕ => i + ε * l) (Finset.range (n + 1)) := fun a _ b _ e => by
    have := congrArg (ε * ·) (add_left_cancel e)
    simp only [← mul_assoc, h.mulEqOne_104, one_mul] at this
    exact_mod_cast this
  have side : ∀ m ∉ (Finset.range (n + 1)).image (fun l : ℕ => i + ε * l),
      G.π i * u α * G.π m = 0 ∨ G.π m * (u β * G.π (i + ε * n)) = 0 := fun m hm => by
    rcases h.cases i m with hm' | ⟨l, rfl⟩
    · exact .inl (h.off α i _ hm')
    · have hl : n < l := by
        by_contra hl
        exact hm (Finset.mem_image.2 ⟨l, Finset.mem_range.2 (by omega), rfl⟩)
      have e : ε * (i + ε * n - (i + ε * l)) = (n : ℤ) - l := by
        linear_combination (↑n - ↑l : ℤ) * h.mulEqOne_104
      exact .inr (by rw [← mul_assoc]; exact h.off β _ _ (by rw [e]; omega))
  rw [← mul_assoc, mul_assoc _ (u β), G.mulEqSupport _ side, Finset.sum_image inj]
  refine Finset.sum_congr rfl fun l hl => ?_
  have e : i + ε * n = i + ε * l + ε * ↑(n - l) := by
    rw [Nat.cast_sub (Nat.lt_succ_iff.1 (Finset.mem_range.1 hl))]
    ring
  have h2 := h.detEqFromCols β (i + ε * l) (n - l)
  rw [← e] at h2
  calc G.π i * u α * G.π (i + ε * l) * (u β * G.π (i + ε * n))
      = (G.π i * u α * G.π (i + ε * l)) * (G.π (i + ε * l) * u β * G.π (i + ε * n)) := by
        conv_lhs => rw [← G.idem (i + ε * l)]
        simp only [mul_assoc]
    _ = _ := by
      rw [h.detEqFromCols, h2, smul_mul_smul_comm, mul_assoc (U l), ← mul_assoc (G.π _), h.deg, ← e,
        mul_assoc (U _), G.idem]
      simp only [mul_assoc]

theorem mul [Infinite K] (l m : ℕ) : U l * U m = ((l + m).choose m : K) • U (l + m) := G.fEqG fun b => by
  obtain ⟨i, rfl⟩ : ∃ i, b = i + ε * ↑(l + m) := ⟨b - ε * ↑(l + m), by ring⟩
  have hsum : ∀ α : K, ∑ k ∈ Finset.range (l + m + 1),
      α ^ k • (U k * U (l + m - k) * G.π (i + ε * ↑(l + m)) -
      ((l + m).choose k : K) • (U (l + m) * G.π (i + ε * ↑(l + m)))) = 0 := fun α => by
    have e1 := h.fromBlocksIdentity_2 α 1 i (l + m)
    rw [← h.add, h.detEqFromCols, add_pow] at e1
    simp only [one_pow, mul_one, Finset.sum_smul, smul_sub, Finset.sum_sub_distrib, smul_smul] at e1 ⊢
    rw [← e1, sub_self]
  have := valueEqZero_606 hsum (l := l) (by omega)
  rw [Nat.add_sub_cancel_left, Nat.choose_symm_add, sub_eq_zero] at this
  rw [this, smul_mul_assoc]

theorem mulIdentity_303 (s : Set ℤ) :
    ⨆ i, ((G.oneLeValuation s).subInProof_3 (u 1)).subInProof_3 (G.π i) = ⨆ l ∈ s, ⨆ m, integrableGtNorm (U m * G.π l) := by
  simp only [G.mulIdentity_284, FiniteMassSubmoduleSystem.subIdentity_11, ← mulIdentity_48, ← mul_assoc]
  refine le_antisymm (iSup_le fun i => iSup₂_le fun l hl => ?_)
    (iSup₂_le fun l hl => iSup_le fun k => ?_)
  · rcases h.cases i l with hilImpl | ⟨k, rfl⟩
    · rw [h.off 1 i _ hilImpl, subalgebraEndEqBot]
      exact bot_le
    · rw [h.detEqFromCols, one_pow, one_smul]
      exact le_iSup₂_of_le _ hl (le_iSup_of_le k le_rfl)
  · have := h.detEqFromCols 1 (l - ε * k) k
    rw [sub_add_cancel, one_pow, one_smul] at this
    exact le_iSup_of_le (l - ε * k) (le_iSup₂_of_le l hl (congrArg integrableGtNorm this).ge)

theorem stabMemMul [Infinite K] (s : Set ℤ) :
    (∀ i, Stab (G.π i) (⨆ l ∈ s, ⨆ m, integrableGtNorm (U m * G.π l))) ∧ ∀ k, Stab (U k) (⨆ l ∈ s, ⨆ m, integrableGtNorm (U m * G.π l)) := by
  simp only [Stab, FiniteMassSubmoduleSystem.subIdentity_11, ← mulIdentity_48]
  refine ⟨fun i => iSup₂_le fun l hl => iSup_le fun m => ?_,
    fun k => iSup₂_le fun l hl => iSup_le fun m => ?_⟩
  · rw [← mul_assoc, h.deg, mul_assoc, G.mulIdentity_76]
    split_ifs with e
    · rw [e]
      exact le_iSup₂_of_le l hl (le_iSup_of_le m le_rfl)
    · rw [mul_zero, subalgebraEndEqBot]
      exact bot_le
  · rw [← mul_assoc, h.mul, smul_mul_assoc]
    exact (subLe_2 _ _).trans (le_iSup₂_of_le l hl (le_iSup_of_le (k + m) le_rfl))
end SubalgebraEndSignDegStabData
end ArithmeticProofFramework.ResidueGeometry
