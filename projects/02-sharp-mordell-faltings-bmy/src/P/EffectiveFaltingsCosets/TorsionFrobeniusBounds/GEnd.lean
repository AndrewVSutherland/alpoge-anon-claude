module
public import P.EffectiveFaltingsCosets.FiniteRankCosets.SNeFractionalIdeal
public import P.EffectiveFaltingsCosets.GaloisActionOnPoints.SubNeG

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open MvPolynomial Arithmetic.V.EffectiveForm

namespace GPointConditionCondition_3

theorem powIff_68 {M : Type} [AddCommGroup M] (f : Module.End ℤ M) (H : AddSubgroup M)
    (hH : ∀ b, b ∈ H ↔ f b ∈ H) (j : ℕ) (b : M) : b ∈ H ↔ (f ^ j) b ∈ H := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ', Module.End.mul_apply, ← hH, ih]

end GPointConditionCondition_3

open GPointConditionCondition_3 in
theorem gHJ : GPointConditionCondition_3 := by
  intro tInProof_3 dualNumber_36 G G' G'' hJImpl hJ' hT logMax_19 argumentInProof_3 hLogBound_47 submoduleFrame_2 hdescInProof_3 S g θ hS Ω _ _ _ _ _ _ P o ξ T Ψ σ Φ x w hTIdentity hΦ hΦs
    hxw hgen polynomialAeval_27
  have hH : ∀ b, b ∈ Ψ.H ↔ S.arithmeticActionImpl σ b ∈ Ψ.H := fun b => (Ψ.ofBasisInProof σ hTIdentity b).2
  obtain ⟨Φ₁, hn, h0, hs₁, hΦ₁⟩ := sNeFractionalIdeal (S.arithmeticActionImpl σ) Ψ.H hH hΦ hΦs
  obtain ⟨q, N, hxq, hN, hNdImpl, hq⟩ := subNeG tInProof_3 dualNumber_36 hJImpl hJ' hT logMax_19 argumentInProof_3 hLogBound_47 submoduleFrame_2 hdescInProof_3 S g θ hS Ω P
    o ξ T Ψ σ hTIdentity Φ₁ hn h0 hs₁ x w hxw hgen (hΦ₁ x polynomialAeval_27)
  obtain ⟨c, hc⟩ := hNdImpl
  have hMStrictBound : (S.arithmeticActionImpl σ ^ (G'' g).factorial) q = q := by
    rw [hc, pow_mul]
    clear hc
    induction c with
    | zero => simp
    | succ c ih => rw [pow_succ, Module.End.mul_apply, hq, ih]
  have groupInProof_3 := (powIff_68 (S.arithmeticActionImpl σ) Ψ.H hH (G'' g).factorial (x - q)).1 hxq
  have key : (S.arithmeticActionImpl σ ^ (G'' g).factorial) x - x =
      (S.arithmeticActionImpl σ ^ (G'' g).factorial) (x - q) - (x - q) := by
    rw [map_sub, hMStrictBound]
    abel
  rw [key]
  exact Ψ.H.sub_mem groupInProof_3 hxq

end Corollaries.LogCotangent
