import P.GaussianGeometryMethod.DependencyMatrices.BirationalData
import P.GaussianGeometryMethod.DependencyMatrices.MulBound

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.RuleSystemTransfer
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction Arithmetic.E.InlCondition Arithmetic.E.ValuationSubringMvPolynomial
open Arithmetic.G (FamElimInrDepNilData matrixInProof_2)

variable {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : RealDepData d n}
  {dep : ι → ℕ} {τ : ι → ℝ≥0}

theorem DepPrimesMatrixDepData.DepSubMembershipFinDepData.finrankIdentityGeDep (hR : ArithmeticCondition_7) {a : DepPrimesMatrixDepData K dep τ} (hK : K.LamLowDepData) (V : a.DepSubMembershipFinDepData)
    {g : subgroupEquiv} {z : ι → ℤ} {s t : FamElimInrDepNilData dep → ℝ≥0} (hst : ∀ β, s β ≤ 1 ∧ t β ≤ 1)
    (hoff : subalgebraMvPolynomial (submoduleInProof_21 g a.F) (G.finrankIdentity dep z a.F) K.π) :
    K.subsemiringMvPolynomial (G.finrankIdentity dep z a.F) (((1 : ℕ) : ℝ≥0) • G.wt dep s t) (g • V.x s t) ((1 : ℕ) * K.erImpl 52) 90 1 := by
  have L := hR K hK (matrixInProof_2 dep)
  have h₁ := L.mv a.F _ _ _ _ _ g a.hElimGt.1 (V.rep s t hst).2.1
  have h₂ := L.off _ _ _ _ _ 99 _ hoff h₁
  have h₃ := L.mono _ _ _ _ _ _ 90 _ 1 h₂ (hK.powLePowOfLeOneInvPosLe (i := 52) (j := 60) (by norm_num)) (by norm_num) le_rfl
  simpa using h₃

theorem DepPrimesMatrixDepData.DepSubMembershipFinDepData.stepSpecialisesElim (hS : DepCondition_7) {a : DepPrimesMatrixDepData K dep τ} (hK : K.LamLowDepData)
    (depInProof_133 : DepTauCardDepData K dep τ) (V : a.DepSubMembershipFinDepData) {g : subgroupEquiv} {z : ι → ℤ} {s t : FamElimInrDepNilData dep → ℝ≥0} (l : ℤ)
    (hw : DepCondition_2 s t)
    (h : K.subsemiringMvPolynomial (G.finrankIdentity dep z a.F) (((1 : ℕ) : ℝ≥0) • G.wt dep s t) (g • V.x s t) ((1 : ℕ) * K.erImpl 52) 90 1) :
    a.submoduleInProof_47 (cardPos_2 A g ((V.x s t).step l)) (a.specialisesElim z s t l) (1 / (K.Q : ℝ) ^ 32) 3 := by
  have h₁ := hS a hK depInProof_133 1 1 z s t (g • V.x s t) l (l : ℝ) 0 one_pos hw h (by simp)
  have e : (1 / (K.Q : ℝ) ^ 32 + 2 * 0 / K.lam) = 1 / (K.Q : ℝ) ^ 32 := by simp
  rw [e] at h₁
  exact h₁

theorem depSubgroupEquiv : DepConditionCondition_21 := by
  intro _ hR hF hS hO A d n ι _ _ K dep τ a hK depInProof_133 V
  have existsMatrixFull : ∀ (g : subgroupEquiv) z s t (l : ℤ), DepCondition_2 s t → subalgebraMvPolynomial (submoduleInProof_21 g a.F) (G.finrankIdentity dep z a.F) K.π →
      a.submoduleInProof_47 (cardPos_2 A g ((V.x s t).step l)) (a.specialisesElim z s t l) (1 / (K.Q : ℝ) ^ 32) 3 ∧
      (s ≤ t → a.submoduleInProof_47 (cardPos_2 A g ((V.x s t).step l)) (a.specialisesElim 0 s t l) (1 / (K.Q : ℝ) ^ 32) 3) := by
    intro g z s t l hw hoff
    have hrp := V.finrankIdentityGeDep hR hK hw.1 hoff
    refine ⟨V.stepSpecialisesElim hS hK depInProof_133 l hw hrp, fun hle => V.stepSpecialisesElim hS hK depInProof_133 l hw ?_⟩
    have h₀ := (hF K a.F z s t _ _ _ _ _ fun β => Or.inl (hle β)).1 hrp
    exact (hF K a.F 0 s t _ _ _ _ _ fun β => Or.inr rfl).2 h₀
  refine ⟨existsMatrixFull, fun x hx => ⟨(existsMatrixFull (a.mv x.y) x.y x.s x.t _ hx.2 (a.submoduleMatrixDep x.y hx.1)).1, ?_⟩⟩
  have hrp := V.finrankIdentityGeDep hR hK hx.2.1 (a.submoduleMatrixDep x.y hx.1)
  have hIcoInclusion := V.subInProof x.s x.t x.β
  have hb : |((V.subMembership x.s x.t x.β : ℤ) : ℝ) / ((1 : ℕ) : ℝ) - x.β * K.sig| ≤ 2 * K.erImpl 4 := by
    rw [Nat.cast_one, div_one, abs_le]
    constructor <;> linarith [hIcoInclusion.1, hIcoInclusion.2]
  have h₁ := hS a hK depInProof_133 1 1 x.y x.s x.t _ _ _ _ one_pos hx.2 hrp hb
  have e : 2 * (2 * K.erImpl 4) / K.lam = 4 / (K.Q : ℝ) ^ 4 := by
    rw [RealDepData.LamLowDepData.lamIdentity_4]
    field_simp [hK.lamStrictBound.ne', (hK.powStrictBound_2 4).ne']
    ring
  have h32 : 1 / (K.Q : ℝ) ^ 32 ≤ 1 / (K.Q : ℝ) ^ 4 :=
    one_div_le_one_div_of_le (hK.powStrictBound_2 4) (hK.relLe (by norm_num))
  have hle : 1 / (K.Q : ℝ) ^ 32 + 2 * (2 * K.erImpl 4) / K.lam ≤ 5 / (K.Q : ℝ) ^ 4 := by
    rw [e]
    have : 1 / (K.Q : ℝ) ^ 4 + 4 / (K.Q : ℝ) ^ 4 = 5 / (K.Q : ℝ) ^ 4 := by ring
    linarith
  exact (hO a hK depInProof_133 _ (V.val x) _ (V.valuationBound_2 x) _ _ _ _ h₁).1 hle le_rfl

end Arithmetic.E.RuleSystemTransfer
