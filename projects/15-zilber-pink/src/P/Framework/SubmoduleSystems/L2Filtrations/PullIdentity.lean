module
public import P.Framework.SubmoduleSystems.L2Filtrations.HgMatrixEq

@[expose] public section

open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0 SubmoduleSystem SubmoduleSystem.Sub
namespace BinaryForms.IntSubTheory
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

variable {g : Matrix (Fin 2) (Fin 2) K}

section Hom
variable {N : FiniteMassSubmoduleSystem.{0} K} (φ : M.toSubmoduleSystem.Hom N.toSubmoduleSystem)

private theorem appIdentity_25 {J : Type} [Fintype J] (A : J → M.Sub Unit) :
    φ.app J (piSubspace A) = piSubspace (M := N) fun j => φ.app Unit (A j) := by
  simp only [piSubspace, ← Finset.inf_univ_eq_iInf, SubmoduleSystem.Hom.appEqInf]
  exact Finset.inf_congr rfl fun j _ => φ.app_comap _ _

private theorem appIdentity_7 {J : Type} [Fintype J] (A : J → M.Sub Unit) :
    φ.app Unit (⨆ j, A j) = ⨆ j, (φ.app Unit (A j) : N.Sub Unit) := by
  simp only [← Finset.sup_univ_eq_iSup, SubmoduleSystem.Hom.appEqSup]

theorem appHz (hg : g.det ≠ 0) (𝔟 : SaturatedFamily M) (c : TopIntSmulSubData M)
    (hφ : ∀ A : M.Sub Unit, FiniteMassSubmoduleSystem.rank (M := N) (φ.app Unit A) = FiniteMassSubmoduleSystem.rank A) (c' : TopIntSmulSubData N)
    (hz : c'.z = FiniteMassSubmoduleSystem.mapFiltration φ hφ c.z) (hz' : c'.z' = FiniteMassSubmoduleSystem.mapFiltration φ hφ c.z') :
    (𝔟.hom φ).subInProof_12 g c' = φ.app Unit (𝔟.subInProof_12 g c) := by
  have hR : IsIntegerStepWithin (FiniteMassSubmoduleSystem.mapFiltration φ hφ c.z) c.R :=
    ⟨fun a => by simp only [FiniteMassSubmoduleSystem.coneEqApp, c.int.1 a], by simp [c.int.2.1], by simp [c.int.2.2]⟩
  rw [hzEq_2 hg _ (c := ⟨_, _, c.R, FiniteMassSubmoduleSystem.coneInProof_5 φ hφ c.topInProof, hR⟩) hz hz', SaturatedFamily.subInProof_12,
      SaturatedFamily.subInProof_12, appIdentity_7]
  refine iSup_congr fun j => ?_
  simp only [SaturatedFamily.oneLeValuation, φ.appIdentity, φ.appIdentity_3, φ.app_map, appIdentity_25, SaturatedFamily.appIdentity_22 _ φ hφ,
      FiniteMassSubmoduleSystem.coneEqApp]
end Hom

private theorem repIdentity_12 {z : M.F} {R : ℕ} (hz : IsIntegerStepWithin z R) {q : ℕ} (hq : 0 < q) {k : ℤ} (a : ℤ)
    (h₁ : q * (a - 1) < k := by (try split_ifs) <;> push_cast <;> linarith)
    (h₂ : k ≤ q * a := by (try split_ifs) <;> push_cast <;> linarith) :
    mulEqDiagonal ((q : ℝ≥0) • z) k = mulEqDiagonal z a := by
  have hq' : (0 : ℝ) < q := Nat.cast_pos.2 hq
  have ha : ⌈(k : ℝ) / q⌉ = a := by
    rw [Int.ceil_eq_iff, lt_div_iff₀ hq', div_le_iff₀ hq']
    norm_cast
    constructor <;> linarith
  rw [mulEqDiagonal, mulEqDiagonal, L2Filtration.stepBoundInProof (by exact_mod_cast hq.ne'), NNReal.coe_natCast, hz.1 (_ / _), ha]

private theorem arithmeticActionIdentity_83 {q r e : ℕ} (x : Fin e → M.W) (j : Fin ((e + q - 1 - r) / q)) (k : Fin e)
    (h : (k : ℕ) = q * j + r) : arithmeticAction M.W (comapEqValuation K q r e) x j = x k := by
  rw [arithmeticActionEqSum, Finset.sum_eq_single k (fun i _ hi => by
    simp [comapEqValuation, show (i : ℕ) ≠ q * j + r from fun e => hi (Fin.ext (e.trans h.symm))]) (by simp)]
  simp [comapEqValuation, h]

private theorem addMembership_25 (hg : g.det ≠ 0) (𝔟 : SaturatedFamily M) {q : ℕ} (hq : 0 < q) {R : ℕ}
    {x : Fin (2 * (q * R) + 1) → M.W} (hx : x ∈ (GradedFamily.pull q (𝔟.supportMemIdeal g) _).1)
    (f : Fin (2 * R + 1) → Fin (2 * (q * R) + 1)) (hf : ∀ i, (f i : ℕ) = q * i) :
    (fun i => x (f i)) ∈ (𝔟.supportMemIdeal g (2 * R + 1)).1 := by
  have hy := (iInf_le _ ⟨0, hq⟩ : GradedFamily.pull q (𝔟.supportMemIdeal g) _ ≤ _) hx
  have hn : 2 * R + 1 ≤ (2 * (q * R) + 1 + q - 1 - 0) / q := by
    rw [Nat.le_div_iff_mul_le hq]
    ring_nf
    omega
  rw [← SaturatedFamily.truncIdentity 𝔟 hg hn]
  refine ⟨_, hy, funext fun i => ?_⟩
  rw [arithmeticActionEqCastLE hn]
  exact arithmeticActionIdentity_83 x _ (f i) (by simp [hf])

theorem pullIdentity_4 (𝔟 : SaturatedFamily M) (c : TopIntSmulSubData M) (Λ : Frobenius K) (s : OnePoint K) :
    (𝔟.pull Λ).subInProof_12 (toZeroMatrix s) (c.smul Λ.q) = 𝔟.subInProof_12 (toZeroMatrix (Λ.up 1 s)) c := by
  have hg : ∀ t : OnePoint K, (toZeroMatrix t).det ≠ 0 := fun t => by simp [matrixEqOne_2]
  have hq := Λ.q_pos
  refine FiniteMassSubmoduleSystem.aEqB_4 ?_ (by rw [swapIdentityEq (hg _), swapIdentityEq (hg _), (𝔟.pullIdentity_2 Λ).1])
  rw [addIdentity_133, addIdentity_133]
  refine iSup_le fun j => Sub.uLeV fun w hw => ?_
  obtain ⟨x, hx, hxi, hxj⟩ := stepIffAdd.1 hw.1
  have hs : w ∈ (mulEqDiagonal ((Λ.q : ℝ≥0) • c.z') _).analyticAtIdentity := hw.2
  have h1 := Sub.hALe (expLeRange _ _ _ j) hw.1
  dsimp only [TopIntSmulSubData.smul] at hxj hs h1
  rw [SaturatedFamily.pullEqFam] at hx
  obtain ⟨j', r, hr, hj⟩ : ∃ j' r, r < Λ.q ∧ (j : ℕ) = Λ.q * j' + r :=
    ⟨j / Λ.q, j % Λ.q, Nat.mod_lt _ hq, (Nat.div_add_mod _ _).symm⟩
  rcases Nat.eq_zero_or_pos r with rfl | hr0
  ·
    have hj' : j' < 2 * c.R + 1 := by
      have := j.2
      simp only [TopIntSmulSubData.smul, hj] at this
      nlinarith
    have hf : ∀ i : Fin (2 * c.R + 1), Λ.q * (i : ℕ) < 2 * (Λ.q * c.R) + 1 := fun i => by
      nlinarith [i.2]
    have hy := addMembership_25 (hg _) 𝔟 hq hx (fun i => ⟨_, hf i⟩) fun _ => rfl
    have hjj : (⟨Λ.q * j', hf ⟨j', hj'⟩⟩ : Fin (2 * (Λ.q * c.R) + 1)) = j := Fin.ext (by simp [hj])
    apply Sub.hALe (le_iSup _ (⟨j', hj'⟩ : Fin (2 * c.R + 1)))
    refine Sub.iffIffAddIff.2 ⟨stepIffAdd.2 ⟨_, hy, fun i => ?_, ?_⟩, ?_⟩
    · have key : (⟨_, hf i⟩ : Fin (2 * (c.smul Λ.q).R + 1)) < j ↔ i < ⟨j', hj'⟩ := by
        simp [Fin.lt_def, hj, hq]
      have := hxi ⟨_, hf i⟩
      simp only [key] at this
      dsimp only [TopIntSmulSubData.smul] at this
      rwa [repIdentity_12 c.int hq (c.R - i + if i < ⟨j', hj'⟩ then 1 else 0)] at this
    · dsimp only
      rw [hjj]
      rwa [repIdentity_12 c.int hq (c.R - j' + 1)] at hxj
    · rwa [repIdentity_12 c.isIntegralIff hq (-(c.R - j'))] at hs
  ·
    rw [repIdentity_12 c.int hq (c.R - j' - 1 + 1)] at h1
    rw [repIdentity_12 c.isIntegralIff hq (-(c.R - j' - 1))] at hs
    exact valueEqZero_134 h1 hs ▸ zero_mem _

end BinaryForms.IntSubTheory
end ArithmeticProofFramework
