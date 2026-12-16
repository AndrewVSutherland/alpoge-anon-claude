module
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.StabImC

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open SubmoduleSystem
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

theorem subLe_2 (c : K) (f : M.toSubmoduleSystem.subalgebraEnd) : integrableGtNorm (c • f) ≤ integrableGtNorm f := SubmoduleSystem.Sub.smulMemLe c f ⊤
theorem subalgebraEndEqBot : integrableGtNorm (0 : M.toSubmoduleSystem.subalgebraEnd) = ⊥ := botIff.2 rfl

namespace Stab
variable {S : M.Sub Unit}

theorem top (f : M.toSubmoduleSystem.subalgebraEnd) : Stab f ⊤ := le_top
theorem numberFieldEqOne (f : M.toSubmoduleSystem.subalgebraEnd) : Stab f ⊥ := (SubmoduleSystem.Sub.subEqBot_5 f).le

theorem sIdentity_19 {u : M.toSubmoduleSystem.subalgebraEndˣ} (h : Stab u.1 S) : S.subInProof_3 u.1 = S :=
  FiniteMassSubmoduleSystem.aEqB_4 h (appIdentitySubalgebraEnd u S).ge

theorem fderivIdentity {u : M.toSubmoduleSystem.subalgebraEndˣ} (h : Stab u.1 S) : Stab (u⁻¹).1 S :=
  ((congrArg (fun T => T.subInProof_3 (u⁻¹).1) (sIdentity_19 h)).symm.trans (SubmoduleSystem.Sub.aIdentity_30 u S)).le
end Stab

def subalgebraSubalgebraEnd_2 (S : M.Sub Unit) : Subalgebra K M.toSubmoduleSystem.subalgebraEnd where
  carrier := {f | Stab f S}
  mul_mem' := Stab.mul
  add_mem' := Stab.add
  algebraMap_mem' c := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact (Stab.ackMembership S).smul c

namespace SubalgebraEndIdemSupportIdentityData_2
variable (G : SubalgebraEndIdemSupportIdentityData_2 M) {f g : M.toSubmoduleSystem.subalgebraEnd}

theorem fEqG_3 (h : ∀ a b, G.π a * f * G.π b = G.π a * g * G.π b) : f = g :=
  G.fEqG_2 fun a => G.fEqG fun b => h a b

theorem mulIdentity_278 (φ : ℤ → K) (f : M.toSubmoduleSystem.subalgebraEnd) (a b : ℤ) :
    G.π a * (G.instMulIdentityCard φ * f) * G.π b = φ a • (G.π a * f * G.π b) := by
  rw [← mul_assoc, G.mulIdentity_78, smul_mul_assoc, smul_mul_assoc]

theorem mulIdentity_263 (φ : ℤ → K) (f : M.toSubmoduleSystem.subalgebraEnd) (a b : ℤ) :
    G.π a * (f * G.instMulIdentityCard φ) * G.π b = φ b • (G.π a * f * G.π b) := by
  rw [← mul_assoc, mul_assoc _ (G.instMulIdentityCard φ), G.mulIdentity_39, mul_smul_comm]

theorem mulEqSupport (s : Finset ℤ) (h : ∀ m ∉ s, f * G.π m = 0 ∨ G.π m * g = 0) :
    f * g = ∑ m ∈ s, f * G.π m * g := by
  have zero : ∀ m ∉ s, f * G.π m * g = 0 := fun m hm =>
    (h m hm).elim (fun h => by rw [h, zero_mul]) fun h => by rw [mul_assoc, h, mul_zero]
  rw [← sub_eq_zero]
  refine fEqZero_3 G.tendstoGtAtTop_14 ((Filter.eventually_ge_atTop s).mono fun t ht => ?_)
  have : f * g - ∑ m ∈ s, f * G.π m * g = f * (1 - ∑ i ∈ t, G.π i) * g := by
    rw [Finset.sum_subset ht fun m _ hm => zero m hm, mul_sub, sub_mul, mul_one, Finset.mul_sum, Finset.sum_mul]
  exact this ▸ (FiniteMassSubmoduleSystem.mulBoundInProof_19 _ _).1.trans (FiniteMassSubmoduleSystem.mulBoundInProof_19 _ _).2

theorem mulIdentity_271 {σ : ℤ → ℤ} (h : ∀ a b, a ≠ σ b → G.π a * f * G.π b = 0) (hσ : Function.Injective σ)
    (b : ℤ) : f * G.π b = G.π (σ b) * f := G.fEqG_2 fun a => by
  rw [← mul_assoc, ← mul_assoc, G.mulIdentity_76]
  split_ifs with ha
  · subst ha
    refine G.fEqG fun c => ?_
    by_cases hc : c = b
    · rw [hc, mul_assoc _ (G.π b), G.idem]
    · rw [mul_assoc _ (G.π b), G.supportIdentity b c (Ne.symm hc), mul_zero, h (σ b) c fun e => hc (hσ e).symm]
  · rw [zero_mul]
    exact h a b ha

def oneLeValuation (s : Set ℤ) : M.Sub Unit := ⨆ l ∈ s, integrableGtNorm (G.π l)
theorem iciIdentity_3 (i : ℤ) : G.oneLeFinrank i = G.oneLeValuation (Set.Ici i) := rfl
theorem iioIdentity_2 (i : ℤ) : G.valuationStrictBound_2 i = G.oneLeValuation (Set.Iio i) := rfl
theorem mulIdentity_284 (f : M.toSubmoduleSystem.subalgebraEnd) (s : Set ℤ) : (G.oneLeValuation s).subInProof_3 f = ⨆ l ∈ s, integrableGtNorm (f * G.π l) := by
  rw [oneLeValuation, ← G.framePreIdentity_3, G.mulIdentity_451]

theorem leISupLe {s : Set ℤ} {l : ℤ} (h : l ∈ s) : integrableGtNorm (G.π l) ≤ G.oneLeValuation s := le_iSup₂_of_le l h le_rfl
theorem mulIff_40 {s : Set ℤ} : integrableGtNorm f ≤ G.oneLeValuation s ↔ ∀ a ∉ s, G.π a * f = 0 := by
  refine ⟨fun h a ha => ?_, fun h => ?_⟩
  · rw [← botIff, mulIdentity_48, ← le_bot_iff]
    refine (SubmoduleSystem.Sub.monotoneLLe _ h).trans ?_
    rw [G.mulIdentity_284]
    exact iSup₂_le fun l hl => le_of_eq (by rw [G.supportIdentity a l (ne_of_mem_of_not_mem hl ha).symm, subalgebraEndEqBot])
  · rw [oneLeValuation, ← G.framePreIdentity_3, mulIff (G.mulIdentity_67 s)]
    refine G.fEqG_2 fun a => ?_
    rw [← mul_assoc, degreeOfEqMinpoly, mulIdentity_78]
    by_cases ha : a ∈ s
    · rw [Set.indicator_of_mem ha, Pi.one_apply, one_smul]
    · rw [Set.indicator_of_notMem ha, zero_smul, zero_mul, h a ha]

theorem mulIff_15 {s t : Set ℤ} :
    (G.oneLeValuation s).subInProof_3 f ≤ G.oneLeValuation t ↔ ∀ a ∉ t, ∀ b ∈ s, G.π a * f * G.π b = 0 := by
  rw [G.mulIdentity_284, iSup₂_le_iff]
  simp only [G.mulIff_40, ← mul_assoc]
  exact ⟨fun h a ha b hb => h b hb a ha, fun h b hb a ha => h a ha b hb⟩

theorem mulIff_39 {i j : ℤ} :
    (G.oneLeFinrank i).subInProof_3 f ≤ G.oneLeFinrank j ↔ ∀ a < j, ∀ b ≥ i, G.π a * f * G.π b = 0 := by
  rw [G.iciIdentity_3 i, G.iciIdentity_3 j, mulIff_15]
  simp only [Set.mem_Ici, not_le, ge_iff_le]

theorem mulIff_18 {i j : ℤ} :
    (G.valuationStrictBound_2 i).subInProof_3 f ≤ G.valuationStrictBound_2 j ↔ ∀ a ≥ j, ∀ b < i, G.π a * f * G.π b = 0 := by
  rw [G.iioIdentity_2 i, G.iioIdentity_2 j, mulIff_15]
  simp only [Set.mem_Iio, not_lt, ge_iff_le]

theorem stabInProof_13 (φ : ℤ → K) (s : Set ℤ) : Stab (G.instMulIdentityCard φ) (G.oneLeValuation s) := by
  refine G.stabInProof (fun i => ?_) φ
  rw [Stab, G.mulIdentity_284]
  refine iSup₂_le fun l hl => ?_
  rw [G.mulIdentity_76]
  split_ifs with h
  · exact G.leISupLe (by rwa [h])
  · rw [subalgebraEndEqBot]
    exact bot_le

def submonoidInProof_5 (g : M.toSubmoduleSystem.subalgebraEnd) : Prop := ∀ a b, a ≤ b → G.π a * g * G.π b = G.π a * G.π b

variable {G}

theorem submonoidIffAdd : G.submonoidInProof_5 g ↔ ∀ i, (G.oneLeFinrank i).subInProof_3 (g - 1) ≤ G.oneLeFinrank (i + 1) := by
  simp only [submonoidInProof_5, mulIff_39, mul_sub, sub_mul, mul_one, sub_eq_zero]
  exact ⟨fun h i a ha b hb => h a b (by omega), fun h a b hab => h b a (by omega) b le_rfl⟩

theorem submonoidInProof_5.adjoinLeSubmodule (h : G.submonoidInProof_5 g) (i : ℤ) : Stab g (G.oneLeFinrank i) :=
  G.mulIff_39.2 fun a ha b hb => by rw [h a b (by omega), G.supportIdentity a b (by omega)]

theorem submonoidInProof_5.mul (hf : G.submonoidInProof_5 f) (hg : G.submonoidInProof_5 g) : G.submonoidInProof_5 (f * g) := by
  intro a b hab
  have key : G.π a * (f * g) * G.π b = ∑ m ∈ Finset.Icc b a, G.π a * f * G.π m * (g * G.π b) := by
    rw [← mul_assoc, mul_assoc _ g]
    refine G.mulEqSupport _ fun m hm => ?_
    simp only [Finset.mem_Icc, not_and_or, not_le] at hm
    rcases hm with hm | hm
    · exact .inr (by rw [← mul_assoc, hg m b (by omega), G.supportIdentity m b (by omega)])
    · exact .inl (by rw [hf a m (by omega), G.supportIdentity a m (by omega)])
  rw [key]
  rcases hab.lt_or_eq with hab | rfl
  · rw [Finset.Icc_eq_empty_of_lt hab, Finset.sum_empty, G.supportIdentity a b hab.ne]
  · rw [Finset.Icc_self, Finset.sum_singleton, hf a a le_rfl, G.idem, ← mul_assoc, hg a a le_rfl, G.idem]

theorem submonoidInProof_5.cEqOne (h : G.submonoidInProof_5 g) (h' : ∀ i, Stab g (G.valuationStrictBound_2 i)) : g = 1 := G.fEqG_3 fun a b => by
  rw [mul_one]
  rcases le_or_gt a b with hab | hab
  · exact h a b hab
  · rw [G.mulIff_18.1 (h' a) a le_rfl b hab, G.supportIdentity a b hab.ne']
end SubalgebraEndIdemSupportIdentityData_2
end ArithmeticProofFramework.ResidueGeometry
