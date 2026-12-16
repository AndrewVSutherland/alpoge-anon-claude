module
public import P.Framework.DyadicCycleBound.EqualityGadgets.OrderReductionHypotheses
public import P.Framework.DyadicCycleBound.EqualityGadgets.ImpIntermediateField
import P.Framework.DyadicCycleBound.EqualityGadgets.AevalIff
import P.Framework.DyadicCycleBound.EqualityGadgets.ToXAcc

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.LevelReduction
open Finset hPowIdentity_7 Classical
open MulUnusedSectionVarsTheory (zMod)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne kIdentity powStrictBound injectiveInProof sumIdentity)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

def RowSideCondition [Val] (D j : ℕ) (p : AddMonoidAlgebraData) (l s : ℕ) : Prop := ∃ A : IsCompactIsOpenCondition (submoduleInProof_6 l), SubmoduleElimCondition_3 D j p A ∧
  ∀ row st side, submoduleBinaryPolynomial s (A row st side) ∧ ∀ a, CoeffSupportCondition j (j + 1) (A row st side a) ∧ idealEqLog D (A row st side a) ≤ 2 ^ (2 * s)
def SubmoduleCondition_16 [Val] (D j : ℕ) (p : AddMonoidAlgebraData) (l s : ℕ) {H G : Type} [Fintype H] [Fintype G] [AddCommGroup H]
    (fl : G → Equiv.Perm H) (β ld : ℕ) : Prop := ∀ q : H, ∃ A : LogHeightCondition (submoduleInProof_6 l) H G β ld, ElimCardCardCondition D j p fl (· + q) A ∧
  ∀ st v, submoduleBinaryPolynomial s (A st v) ∧ ∀ a, CoeffSupportCondition j (j + 1) (A st v a) ∧ idealEqLog D (A st v a) ≤ 2 ^ (2 * s)

theorem sideInProof [Val] {D j l s : ℕ} {p : AddMonoidAlgebraData} (h : arithmeticAbelianHeights_3 D j p 4 (2 ^ l) s) :
    RowSideCondition D j p l (1000 * (s + 2 ^ l)) := by
  obtain ⟨A, hA, hW⟩ := existsRowSide h
  exact ⟨A, hA, hW⟩

def ValEquivCondition {k d : ℕ} (g : Fin d → zMod k) (β ld K C C' b n : ℕ) (φ : (Fin (K * n) → F) → SignType × ℤ) : Prop :=
  (∀ v, |(φ v).2| ≤ ((C + C' + b) * n : ℕ)) ∧ ∀ (V : Val) (D j l : ℕ), V.SrcCompatAevalIffTgtData j φ → (C + C' + b) * n ≤ D →
    n ∣ 2 ^ l → K * n ≤ 2 ^ l → SubmoduleCondition_16 D j ⟨C * 2 ^ l / K, (C + b) * 2 ^ l, C' * 2 ^ l / K, K * 2 ^ l * logLeNatAbs (2 ^ l)⟩ l
      (K * 2 ^ l * logLeNatAbs (2 ^ l)) (fun i => Equiv.addRight (g i)) β ld

theorem existsUnfoldAddMul (h : SubmoduleSpanCondition_8) : ∃ K₀ : ℕ, ∀ ν k₀ : ℕ, ∃ k ≥ k₀, ∃ (d : ℕ) (g : Fin d → zMod k) (β ld : ℕ),
    0 < d ∧ d ^ ν ≤ 2 ^ k ∧ 0 < β ∧ (ld + 1) * d ≤ K₀ * β ∧ ∃ n₀ b K : ℕ, 0 < K ∧ ∀ C C' n : ℕ, 1 ≤ C →
      K * (C + b) ≤ C' → n₀ * (C + C') ^ 3 ≤ n → ∃ φ, ValEquivCondition g β ld K C C' b n φ := by
  obtain ⟨mvPolynomialInProof_23, hR⟩ := h
  refine ⟨mvPolynomialInProof_23 + 1, fun ν k₀ => ?_⟩
  obtain ⟨k, hk, d, g, β, ld, hd, hDegreeEqAdd, hNormLePadicAlgCl, hg, hLdNonneg, n₀, b, hN⟩ := hR ν k₀
  obtain ⟨n₁, hn₁⟩ := FailCompTheory.cardLeSqrt_3 b
  have hβ : 0 < β := lt_of_lt_of_le hd hNormLePadicAlgCl
  set K := FailCompTheory.toXInProof (2 ^ k) d β ld with hLogIdentity_4
  have hK0 : 0 < K := by simp only [hLogIdentity_4, FailCompTheory.toXInProof]; omega
  refine ⟨k, hk, d, g, β, ld, hd, hDegreeEqAdd, hβ, by nlinarith, n₀ + n₁ + 2 * K, b, K, hK0, fun C C' n hC hC' hn => ?_⟩
  have hS : 1 ≤ (C + C') ^ 3 := Nat.one_le_pow _ _ (by omega)
  have hHCIdentity : 1 ≤ C' := le_trans (by nlinarith) hC'
  have e := Nat.mul_le_mul_left (n₀ + n₁ + 2 * K) hS
  obtain ⟨φ, hφ, hA⟩ := FailCompTheory.submoduleLePow_5 (J := (C + C' + b) * n) hd hβ hg
    (hN C C' n hC hHCIdentity (by nlinarith) ) le_rfl hC hC' (by nlinarith) (hn₁ (C + C') n (by omega) (by nlinarith))
  exact ⟨φ, hφ, fun V D j l hV hD hm hl q => hA V D j l hV hD hm hl q⟩

lemma RowSideCondition.mono [Val] {D j l s s' : ℕ} {p p' : AddMonoidAlgebraData} (h : RowSideCondition D j p l s) (h0 : s ≤ s') (h1 : p'.e ≤ p.e)
    (h2 : p.b ≤ p'.b) (h3 : p'.ζ ≤ p.ζ) (h4 : p.m ≤ p'.m) : RowSideCondition D j p' l s' := by
  obtain ⟨A, ⟨ψ, hψ, hA⟩, hW⟩ := h
  refine ⟨A, ⟨ψ, fun x => (hψ x).mono h1 h2 h3 h4, hA⟩, fun row st side => ⟨submoduleInProof_27 (hW row st side).1 h0, fun a => ?_⟩⟩
  obtain ⟨he, hn⟩ := (hW row st side).2 a
  exact ⟨he, hn.trans (pow_le_pow_right₀ (by norm_num) (by omega))⟩
lemma SubmoduleCondition_16.mono [Val] {D j l s s' β ld : ℕ} {p p' : AddMonoidAlgebraData} {H G : Type} [Fintype H] [Fintype G] [AddCommGroup H]
    {fl : G → Equiv.Perm H} (h : SubmoduleCondition_16 D j p l s fl β ld) (h0 : s ≤ s') (h1 : p'.e ≤ p.e) (h2 : p.b ≤ p'.b)
    (h3 : p'.ζ ≤ p.ζ) (h4 : p.m ≤ p'.m) : SubmoduleCondition_16 D j p' l s' fl β ld := by
  intro q
  obtain ⟨A, hA, hW⟩ := h q
  refine ⟨A, fun x => (hA x).mono h1 h2 h3 h4, fun st v => ⟨submoduleInProof_27 (hW st v).1 h0, fun a => ?_⟩⟩
  obtain ⟨he, hn⟩ := (hW st v).2 a
  exact ⟨he, hn.trans (pow_le_pow_right₀ (by norm_num) (by omega))⟩

end
end ArithmeticProofFramework.DyadicCycleBound.LevelReduction
