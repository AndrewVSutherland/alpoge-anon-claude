module
public import P.Framework.PointHyperplaneModels.SL2Representations.StabSpecialLinearGroup
public import P.Framework.PointHyperplaneModels.SL2Representations.StepHz
public import P.Framework.PointHyperplaneModels.SL2Representations.MulEqZero

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.IdemStabTheory
open BinaryForms
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

structure SubAntiAntitoneFlagData (G : SubalgebraEndIdemSupportIdentityData_2 M) (P : ℤ → M.Sub Unit) (u w : M.toSubmoduleSystem.subalgebraEnd) : Prop where
  anti : Antitone P
  stepBoundInProof_2 : ∀ (n : ℕ) j, (P j).subInProof_3 (G.instMulIdentityCard (stabInProof_2 K (-1) 0 n)) ≤ P (j - n)
  flag : ∀ i, (G.oneLeFinrank i).subInProof_3 u = P i
  mul_inv : u * w = 1
  inv_mul : w * u = 1
  up : ∀ a b, b < a → G.π a * u * G.π b = 0
  hMulEqZero_7 : ∀ a b, b < a → G.π a * w * G.π b = 0
  diag : ∀ a, G.π a * u * G.π a = G.π a

def homogeneousComponentMemV (G : SubalgebraEndIdemSupportIdentityData_2 M) (u : M.toSubmoduleSystem.subalgebraEnd) (n : ℕ) : M.toSubmoduleSystem.subalgebraEnd :=
  ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, G.instMulIdentityCard (stabInProof_2 K (-1) 0 p.1) * u * G.instMulIdentityCard (stabInProof_2 K 1 0 p.2)

variable {G : SubalgebraEndIdemSupportIdentityData_2 M} {P : ℤ → M.Sub Unit} {u w : M.toSubmoduleSystem.subalgebraEnd}

theorem mulIdentity_624 (n : ℕ) (a b : ℤ) :
    G.π a * homogeneousComponentMemV G u n * G.π b = ((Ring.choose (b - a) n : ℤ) : K) • (G.π a * u * G.π b) := by
  have hvImpl : Ring.choose (b - a) n = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
      Ring.choose (-a) p.1 * Ring.choose b p.2 := by
    rw [sub_eq_neg_add]; exact Ring.add_choose_eq n (Commute.all _ _)
  simp only [homogeneousComponentMemV, Finset.mul_sum, Finset.sum_mul, mulIdentity_164, hvImpl, Int.cast_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp [stabInProof_2]

namespace SubAntiAntitoneFlagData
variable (h : SubAntiAntitoneFlagData G P u w)
include h

theorem mulEqZero_34 (n : ℕ) {a b : ℤ} (hab : b - n < a) : G.π a * homogeneousComponentMemV G u n * G.π b = 0 := by
  rw [mulIdentity_624]
  rcases lt_or_ge b a with hba | hba
  · rw [h.up a b hba, smul_zero]
  · lift b - a to ℕ using sub_nonneg.2 hba with m hm
    rw [Ring.choose_natCast, Nat.choose_eq_zero_of_lt (by omega)]
    simp

theorem mulLeSub (n : ℕ) (j : ℤ) : (G.oneLeFinrank j).subInProof_3 (w * homogeneousComponentMemV G u n) ≤ G.oneLeFinrank (j - n) := by
  rw [SubmoduleSystem.Sub.mulIdentity_15, ← SubmoduleSystem.Sub.aIdentity_4 (G.oneLeFinrank (j - n)), ← h.inv_mul, SubmoduleSystem.Sub.mulIdentity_15, h.flag]
  refine SubmoduleSystem.Sub.monotoneLLe w (SubmoduleSystem.Sub.sumLeB fun p hp => ?_)
  calc _ = (((G.oneLeFinrank j).subInProof_3 (G.instMulIdentityCard (stabInProof_2 K 1 0 p.2))).subInProof_3 u).subInProof_3 (G.instMulIdentityCard (stabInProof_2 K (-1) 0 p.1)) := by
          simp only [SubmoduleSystem.Sub.mulIdentity_15]
    _ ≤ (P j).subInProof_3 (G.instMulIdentityCard (stabInProof_2 K (-1) 0 p.1)) :=
          h.flag j ▸ SubmoduleSystem.Sub.monotoneLLe _ (SubmoduleSystem.Sub.monotoneLLe _ (stabInProof_8 G _ j))
    _ ≤ P (j - p.1) := h.stepBoundInProof_2 _ _
    _ ≤ P (j - n) := h.anti (by have := Finset.HasAntidiagonal.mem_antidiagonal.1 hp; omega)

theorem mulEqZero_47 (n : ℕ) {a b : ℤ} (hab : a ≠ b - n) : G.π a * (w * homogeneousComponentMemV G u n * G.π b) = 0 := by
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · refine mulEqZero_14 G ?_ hlt
    rw [mulIdentity_48]
    exact (SubmoduleSystem.Sub.monotoneLLe _ (G.leISupOfLeLe le_rfl)).trans (h.mulLeSub n b)
  · rw [mul_assoc w, ← mul_assoc]
    refine mulEqZero_7 G fun d => ?_
    rcases lt_or_ge d a with hd | hd
    · rw [h.hMulEqZero_7 a d hd, zero_mul]
    · rw [mul_assoc, ← mul_assoc (G.π d), h.mulEqZero_34 n (by omega), mul_zero]

private theorem mulIdentity_862 {c : ℤ} {X : M.toSubmoduleSystem.subalgebraEnd} (hX : ∀ d, c < d → G.π d * X = 0) :
    G.π c * w * X = G.π c * w * G.π c * X :=
  mulIdentity_167 G c fun d hd => by
    rcases lt_or_gt_of_ne hd with hd | hd
    · rw [h.hMulEqZero_7 c d hd, zero_mul]
    · rw [mul_assoc, hX d hd, mul_zero]

private theorem mulIdentity_1458 (c : ℤ) : G.π c * w * G.π c = G.π c := by
  have e := h.mulIdentity_862 (X := u * G.π c) fun d hd => by rw [← mul_assoc, h.up d c hd]
  simp only [mul_assoc] at e
  rw [← mul_assoc (G.π c) u, h.diag, ← mul_assoc w, h.inv_mul, one_mul, G.idem] at e
  rw [mul_assoc, ← e]

theorem mulEqSupport_3 (n : ℕ) (a b : ℤ) : G.π a * u * G.π (b - n) * u * G.π b =
    ((Ring.choose (b - a) n : ℤ) : K) • (G.π a * u * G.π b) := by
  have top : G.π (b - n) * (w * homogeneousComponentMemV G u n * G.π b) = G.π (b - n) * u * G.π b := by
    simp only [← mul_assoc]
    rw [mul_assoc (G.π (b - n) * w), h.mulIdentity_862 (X := homogeneousComponentMemV G u n * G.π b) fun d hd => by
        rw [← mul_assoc, h.mulEqZero_34 n (by omega)],
      h.mulIdentity_1458, ← mul_assoc, mulIdentity_624, sub_sub_cancel]
    simp [Ring.choose_natCast]
  calc _ = G.π a * u * G.π (b - n) * (w * homogeneousComponentMemV G u n * G.π b) := by
        simp only [mul_assoc] at top ⊢
        rw [top]
    _ = G.π a * (u * w) * homogeneousComponentMemV G u n * G.π b := by
        rw [← mulIdentity_167 G (b - n) fun d hd => by rw [mul_assoc, h.mulEqZero_47 n hd, mul_zero]]
        simp only [mul_assoc]
    _ = _ := by rw [h.mul_inv, mul_one, mulIdentity_624]

theorem genEqAlgebraMap (α : K) : ∃ f : M.toSubmoduleSystem.subalgebraEnd,
    ∀ a b, G.π a * f * G.π b = α ^ (b - a).toNat • (G.π a * u * G.π b) := by
  by_cases hα : α = 0
  · refine ⟨1, fun a b => ?_⟩
    rcases lt_trichotomy a b with hab | rfl | hab
    · simp [G.supportIdentity a b hab.ne, hα, show (b - a).toNat ≠ 0 by omega]
    · simp [G.idem, h.diag]
    · simp [G.supportIdentity a b hab.ne', h.up a b hab]
  · refine ⟨G.instMulIdentityCard (fun i => α ^ (-i)) * u * G.instMulIdentityCard (fun i => α ^ i), fun a b => ?_⟩
    rw [mulIdentity_164]
    rcases lt_or_ge b a with hab | hab
    · rw [h.up a b hab, smul_zero, smul_zero]
    · rw [← zpow_add₀ hα, ← zpow_natCast, Int.toNat_of_nonneg (sub_nonneg.2 hab), neg_add_eq_sub]

theorem addEqMul_14 {f : K → M.toSubmoduleSystem.subalgebraEnd}
    (hf : ∀ α a b, G.π a * f α * G.π b = α ^ (b - a).toNat • (G.π a * u * G.π b)) (α β : K) :
    f (α + β) = f α * f β := by
  have detEqFromCols : ∀ a c b, G.π a * f α * G.π c * (f β * G.π b) =
      (α ^ (c - a).toNat * β ^ (b - c).toNat) • (G.π a * u * G.π c * u * G.π b) := fun a c b => by
    have := congrArg₂ (· * ·) (hf α a c) (hf β c b)
    simpa only [smul_mul_smul_comm, mul_assoc, ← mul_assoc (G.π c) (G.π c), G.idem] using this
  have out : ∀ a c b, c < a ∨ b < c → G.π a * f α * G.π c * (f β * G.π b) = 0 := fun a c b hc => by
    rw [detEqFromCols]
    rcases hc with hc | hc
    · simp [h.up a c hc]
    · simp only [mul_assoc]
      simp [← mul_assoc (G.π c), h.up c b hc]
  refine fEqG_3 G fun a b => ?_
  rw [hf, show G.π a * (f α * f β) * G.π b = G.π a * f α * (f β * G.π b) by simp only [mul_assoc]]
  rcases lt_or_ge b a with hab | hab
  · rw [h.up a b hab, smul_zero, eq_comm]
    exact mulEqZero_7 G fun c => out a c b (by omega)
  obtain ⟨N, rfl⟩ : ∃ N : ℕ, b = a + N := ⟨(b - a).toNat, by omega⟩
  have hs := mulEqSupport G (f := G.π a * f α) (g := f β * G.π (a + N))
    ((Finset.range (N + 1)).image fun m : ℕ => a + m) fun c hc => out a c _ <| by
      by_contra hn
      exact hc (Finset.mem_image.2 ⟨(c - a).toNat, Finset.mem_range.2 (by omega), by omega⟩)
  rw [hs, Finset.sum_image (by simp),
    show (a + N - a).toNat = N by omega, add_pow, Finset.sum_smul]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm : m ≤ N := Finset.mem_range_succ_iff.1 hm
  have hb := h.mulEqSupport_3 (N - m) a (a + N)
  rw [show a + (N : ℤ) - ((N - m : ℕ) : ℤ) = a + m by omega] at hb
  rw [detEqFromCols, hb, smul_smul, show (a + m - a).toNat = m by omega, show (a + N - (a + m)).toNat = N - m by omega,
    add_sub_cancel_left]
  simp [Ring.choose_natCast, Nat.choose_symm hm]
end SubAntiAntitoneFlagData

structure SubDegLowFlagData (G : SubalgebraEndIdemSupportIdentityData_2 M) (P : ℤ → M.Sub Unit) (U : ℕ → M.toSubmoduleSystem.subalgebraEnd) (u : K → M.toSubmoduleSystem.subalgebraEnd) : Prop where
  zero : U 0 = 1
  deg : ∀ i (l : ℕ), G.π i * U l = U l * G.π (i + l)
  low : ∀ α i (l : ℕ), G.π i * u α * G.π (i + l) = α ^ l • (U l * G.π (i + l))
  up : ∀ α i j, j < i → G.π i * u α * G.π j = 0
  add : ∀ α β, u (α + β) = u α * u β
  flag : ∀ i, (G.oneLeFinrank i).subInProof_3 (u 1) = P i
  adjoinLeSubmodule : ∀ T, (∀ i, Stab (G.π i) T) → (∀ i, LowOrbitRangeActionData (P i) (G.valuationStrictBound_2 i) T) → ∀ l, Stab (U l) T

theorem appBound (G : SubalgebraEndIdemSupportIdentityData_2 M) {P : ℤ → M.Sub Unit} (anti : Antitone P) (c : ∀ i, IsCompl (P i) (G.valuationStrictBound_2 i))
    (k : ∀ (n : ℕ) j, (P j).subInProof_3 (G.instMulIdentityCard (stabInProof_2 K (-1) 0 n)) ≤ P (j - n)) : ∃ U u, SubDegLowFlagData G P U u := by
  obtain ⟨G', hgeImpl, hlt⟩ := algebraMapMemCardIdentity G anti c
  obtain ⟨u₀, hu⟩ := G.existsSpanUniv G'.π
  obtain ⟨w₀, hw⟩ := G'.existsSpanUniv G.π
  have h : SubAntiAntitoneFlagData G P u₀ w₀ :=
    { anti, stepBoundInProof_2 := k
      flag := fun i => (mulIdentityISupCongrEq hlt hu i).trans (hgeImpl i)
      mul_inv := mulEqOne_43 (fun i => (hlt i).symm) hw hu
      inv_mul := mulEqOne_43 hlt hu hw
      up := fun _ _ hab => mulEqZero_20 hlt hu hab
      hMulEqZero_7 := fun _ _ hab => mulEqZero_16 hlt hw hab
      diag := mulIdentity_269 hlt hu }
  choose U hU using fun l : ℕ => G.existsSpanUniv fun j => G.π (j - l) * u₀
  choose f hf using h.genEqAlgebraMap
  refine ⟨U, f, G.fEqG fun i => by simp [hU, h.diag],
    fun i l => G.fEqG fun j => ?_, fun α i l => ?_, fun α i j hij => by rw [hf, h.up i j hij, smul_zero],
    h.addEqMul_14 hf, fun i => ?_, fun T hT hS l => ?_⟩
  · rw [mul_assoc (G.π i), hU, mul_assoc (U l), G.mulIdentity_76]
    split_ifs with hj
    · rw [← hj, hU, add_sub_cancel_right, ← mul_assoc, ← mul_assoc, G.idem]
    · rw [mul_zero, ← mul_assoc, ← mul_assoc, G.supportIdentity _ _ (by omega), zero_mul, zero_mul]
  · rw [hf, hU, add_sub_cancel_right, add_sub_cancel_left]; simp
  · rw [show f 1 = u₀ from fEqG_3 G fun a b => by simp [hf]]
    exact h.flag i
  · have hT' : ∀ i, Stab (G'.π i) T := (G'.stabIff_2 T).2 fun i => by rw [hgeImpl, hlt]; exact hS i
    refine G.stabInProof_6 fun a b => ?_
    rw [mul_assoc, hU, mul_assoc _ u₀, hu]
    exact (hT a).mul ((hT _).mul ((hT' b).mul (hT b)))

end ArithmeticProofFramework.ResidueGeometry.IdemStabTheory
