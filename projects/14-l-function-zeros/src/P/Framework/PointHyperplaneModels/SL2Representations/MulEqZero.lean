module
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.StabImC

@[expose] public section

open Filter Topology
open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.IdemStabTheory
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} (G : SubalgebraEndIdemSupportIdentityData_2 M) {f g : M.toSubmoduleSystem.subalgebraEnd}

theorem fEqG_3 (h : ∀ a b, G.π a * f * G.π b = G.π a * g * G.π b) : f = g :=
  G.fEqG_2 fun a => G.fEqG fun b => h a b

theorem mulEqZero_7 (h : ∀ d, f * G.π d * g = 0) : f * g = 0 := by
  refine fEqZero_3 G.tendstoGtAtTop_14 (.of_forall fun s => ?_)
  rw [show f * g = f * (1 - ∑ i ∈ s, G.π i) * g by simp [mul_sub, sub_mul, Finset.mul_sum, Finset.sum_mul, h]]
  exact (FiniteMassSubmoduleSystem.mulBoundInProof_19 _ _).1.trans (FiniteMassSubmoduleSystem.mulBoundInProof_19 _ _).2

theorem mulEqSupport (s : Finset ℤ) (h : ∀ c ∉ s, f * G.π c * g = 0) : f * g = ∑ c ∈ s, f * G.π c * g := by
  rw [← sub_eq_zero, show f * g - ∑ c ∈ s, f * G.π c * g = f * (1 - ∑ c ∈ s, G.π c) * g by
    simp [mul_sub, sub_mul, Finset.mul_sum, Finset.sum_mul]]
  refine mulEqZero_7 G fun d => ?_
  by_cases hd : d ∈ s
  · simp [mul_assoc f, sub_mul, G.sumIdentity_191 hd]
  · simpa [sub_mul, Finset.sum_mul, Finset.sum_eq_zero fun c hc => G.supportIdentity c d fun e => hd (e ▸ hc), mul_assoc]
      using h d hd

theorem mulIdentity_167 (c : ℤ) (h : ∀ d ≠ c, f * G.π d * g = 0) : f * g = f * G.π c * g :=
  (mulEqSupport G {c} fun d hd => h d (Finset.notMem_singleton.1 hd)).trans (Finset.sum_singleton _ _)

theorem mulEqZero_46 {s : Set ℤ} (h : integrableGtNorm f ≤ integrableGtNorm (G.degreeOfEqMinpoly s)) {a : ℤ} (ha : a ∉ s) : G.π a * f = 0 := by
  rw [← (mulIff (G.mulIdentity_67 s)).1 h, ← mul_assoc, SubalgebraEndIdemSupportIdentityData_2.degreeOfEqMinpoly, SubalgebraEndIdemSupportIdentityData_2.mulIdentity_78]
  simp [ha]

theorem mulEqZero_42 {c a : ℤ} (h : integrableGtNorm f ≤ G.valuationStrictBound_2 c) (ha : c ≤ a) : G.π a * f = 0 :=
  mulEqZero_46 G (h.trans (G.iioIdentity c).le) (by simpa using ha)

theorem mulEqZero_14 {c a : ℤ} (h : integrableGtNorm f ≤ G.oneLeFinrank c) (ha : a < c) : G.π a * f = 0 :=
  mulEqZero_46 G (h.trans (G.iciIdentity c).le) (by simpa using ha)

theorem mulIdentity_164 (φ ψ : ℤ → K) (f : M.toSubmoduleSystem.subalgebraEnd) (a b : ℤ) :
    G.π a * (G.instMulIdentityCard φ * f * G.instMulIdentityCard ψ) * G.π b = (φ a * ψ b) • (G.π a * f * G.π b) := by
  simp only [← mul_assoc, G.mulIdentity_78, smul_mul_assoc]
  rw [mul_assoc _ (G.instMulIdentityCard ψ), G.mulIdentity_39, mul_smul_comm, smul_smul]

theorem stabInProof_8 (φ : ℤ → K) (j : ℤ) : Stab (G.instMulIdentityCard φ) (G.oneLeFinrank j) := by
  refine G.stabInProof (fun i => ?_) φ
  show (G.oneLeFinrank j).subInProof_3 (G.π i) ≤ G.oneLeFinrank j
  rw [G.mulIdentity_142]
  refine iSup₂_le fun l hl => ?_
  rw [G.mulIdentity_76]
  split_ifs
  exacts [G.leISupOfLeLe (by omega), (botIff.2 rfl).trans_le bot_le]

theorem leAntisymmISupEq_2 (i : ℤ) : G.evalEqZero_8.valuationStrictBound_2 i = G.oneLeFinrank (-i) :=
  le_antisymm (iSup₂_le fun l hl => G.leISupOfLeLe (by omega))
    (iSup₂_le fun l hl => le_iSup₂_of_le (-l - 1) (by omega) (by simp [SubalgebraEndIdemSupportIdentityData_2.evalEqZero_8]))
theorem subIdentity_104 (i : ℤ) : G.evalEqZero_8.π (-i - 1) = G.π i :=
  show G.π (-(-i - 1) - 1) = G.π i from congrArg G.π (by omega)
theorem subIdentity_64 (φ : ℤ → K) : G.evalEqZero_8.instMulIdentityCard φ = G.instMulIdentityCard fun i => φ (-i - 1) := G.evalEqZero_8.fEqG fun i => by
  simp [SubalgebraEndIdemSupportIdentityData_2.mulIdentity_39, SubalgebraEndIdemSupportIdentityData_2.evalEqZero_8]

theorem addIdentity_554 (i : ℤ) : FiniteMassSubmoduleSystem.rank (G.oneLeFinrank i) - FiniteMassSubmoduleSystem.rank (G.oneLeFinrank (i + 1)) = FiniteMassSubmoduleSystem.rank (integrableGtNorm (G.π i)) := by
  rw [G.iciIdentity, G.iciIdentity, stabEq, stabEq, stabEq, eq_add_of_sub_eq (G.iciIdentity_2 i),
    FiniteMassSubmoduleSystem.addIdentity_145 (G.idem i) (G.mulIdentity_67 (Set.Ici (i + 1))) (by simp [SubalgebraEndIdemSupportIdentityData_2.degreeOfEqMinpoly, SubalgebraEndIdemSupportIdentityData_2.mulIdentity_78])
      (by simp [SubalgebraEndIdemSupportIdentityData_2.mulIdentity_88])]
  ring

theorem algebraMapMemCardIdentity {P : ℤ → M.Sub Unit} (anti : Antitone P) (c : ∀ i, IsCompl (P i) (G.valuationStrictBound_2 i)) :
    ∃ G' : SubalgebraEndIdemSupportIdentityData_2 M, (∀ i, G'.oneLeFinrank i = P i) ∧ ∀ i, G'.valuationStrictBound_2 i = G.valuationStrictBound_2 i := by
  have hLim : ∀ i, FiniteMassSubmoduleSystem.rank (P i) = FiniteMassSubmoduleSystem.rank (G.oneLeFinrank i) := fun i => by
    linarith [FiniteMassSubmoduleSystem.addIdentity_64 (c i), FiniteMassSubmoduleSystem.addIdentity_64 (G.isComplLinearMap i)]
  have small : ∀ H : SubalgebraEndIdemSupportIdentityData_2 M, Tendsto (fun i => FiniteMassSubmoduleSystem.rank (H.oneLeFinrank i)) atTop (𝓝 0) := fun H => by
    simpa only [H.botIdentity_15, FiniteMassSubmoduleSystem.subCardEq, FiniteMassSubmoduleSystem.rank_bot] using CompleteRankLattice.tendstoGtAtTop_6 H.antitoneInProof_7
  refine SubalgebraEndIdemSupportIdentityData_2.existsImCIdem anti G.monotoneInProof_21 c ?_ ?_ (by simpa only [hLim, addIdentity_554 G] using G.sq)
  · refine top_le_iff.1 (FiniteMassSubmoduleSystem.aLeB_4 (small G.evalEqZero_8) (.of_forall fun i => ?_))
    rw [SubalgebraEndIdemSupportIdentityData_2.leAntisymmISupEq, ← (c (-i)).sup_eq_top]
    exact sup_le_sup_right (le_iSup P (-i)) _
  · exact CompleteRankLattice.aEqBot (ge_of_tendsto (small G)
      (.of_forall fun i => (FiniteMassSubmoduleSystem.powLePowLeftSuccLeSuccLe (iInf_le P i)).trans (hLim i).le))

section Pair
variable {G} {G' : SubalgebraEndIdemSupportIdentityData_2 M} (h : ∀ i, G'.valuationStrictBound_2 i = G.valuationStrictBound_2 i)
include h

theorem mulEqZero_18 {a b : ℤ} (hab : b < a) : G.π a * G'.π b = 0 :=
  mulEqZero_42 G ((G'.leISupOfLeLe_2 hab).trans (h a).le) le_rfl

private theorem mulEqZero_60 {i c : ℤ} (hic : i < c) : G'.π c * G.π i = 0 :=
  mulEqZero_42 G' ((G.leISupOfLeLe_2 (lt_add_one i)).trans (h (i + 1)).ge) (by omega)

theorem mulIdentity_297 (i : ℤ) : G.π i * G'.π i * G.π i = G.π i := by
  refine (mulIdentity_167 G' (f := G.π i) (g := G.π i) i fun d hd => ?_).symm.trans (G.idem i)
  rcases lt_or_gt_of_ne hd with hd | hd
  · simp [mulEqZero_18 h hd]
  · simp [mul_assoc, mulEqZero_60 h hd]

variable {u w : M.toSubmoduleSystem.subalgebraEnd} (hu : ∀ i, u * G.π i = G'.π i * G.π i)
include hu

theorem mulEqOne_43 (hw : ∀ i, w * G'.π i = G.π i * G'.π i) : w * u = 1 :=
  G.fEqG fun i => by rw [one_mul, mul_assoc, hu, ← mul_assoc, hw, mulIdentity_297 h]

theorem mulIdentityISupCongrEq (i : ℤ) : (G.oneLeFinrank i).subInProof_3 u = G'.oneLeFinrank i := by
  obtain ⟨w, hw⟩ := G'.existsSpanUniv G.π
  have hSupportMonomialIdentity_2 := FiniteMassSubmoduleSystem.addIdentity_64 (G'.isComplLinearMap i)
  rw [h i] at hSupportMonomialIdentity_2
  refine FiniteMassSubmoduleSystem.aEqB_4 ?_ ?_
  · rw [G.mulIdentity_142]
    exact iSup₂_le fun l hl => by rw [hu]; exact (mulBoundInProof_24 _ _).trans (G'.leISupOfLeLe hl)
  · calc FiniteMassSubmoduleSystem.rank (G'.oneLeFinrank i) = FiniteMassSubmoduleSystem.rank (((G.oneLeFinrank i).subInProof_3 u).subInProof_3 w) := by
          rw [← SubmoduleSystem.Sub.mulIdentity_15, mulEqOne_43 h hu hw, SubmoduleSystem.Sub.aIdentity_4]
          linarith [FiniteMassSubmoduleSystem.addIdentity_64 (G.isComplLinearMap i)]
      _ ≤ _ := FiniteMassSubmoduleSystem.valueNonneg_51 _ _

theorem mulEqZero_20 {a b : ℤ} (hab : b < a) : G.π a * u * G.π b = 0 := by
  rw [mul_assoc, hu, ← mul_assoc, mulEqZero_18 h hab, zero_mul]
theorem mulIdentity_269 (a : ℤ) : G.π a * u * G.π a = G.π a := by
  rw [mul_assoc, hu, ← mul_assoc, mulIdentity_297 h]

omit hu in
theorem mulEqZero_16 (hw : ∀ i, w * G'.π i = G.π i * G'.π i) {a b : ℤ} (hab : b < a) :
    G.π a * w * G.π b = 0 := by
  refine mulEqZero_7 G' fun d => ?_
  rcases le_or_gt d b with hd | hd
  · simp [mul_assoc (G.π a), hw, ← mul_assoc, G.supportIdentity a d (by omega)]
  · simp [mul_assoc, mulEqZero_60 h hd]
end Pair

end ArithmeticProofFramework.ResidueGeometry.IdemStabTheory
