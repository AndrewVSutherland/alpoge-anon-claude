import P.GaussianGeometryMethod.DependencyLiftSteps.BirationalData
import P.GaussianGeometryMethod.DependencyLiftSteps.MulBound

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction NumberField modularFormCard
open Arithmetic.E (submoduleInProof_16 LocMeasureCondition subalgebraMvPolynomial submoduleInProof_21 ZModCondition)
open Arithmetic.E.RuleSystemTransfer (eNNRealIdentity DepCondition_2)
open Arithmetic.G (FamElimInrDepNilData matrixInProof_2)

variable {A : SubmoduleMaskElimMaskData} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : RealDepData A n}
  {dep : ι → ℕ} {τ : ι → ℝ≥0}

private theorem depGe (hR : ArithmeticCondition_7) (hF : DepMatrixDepCondition) {a : DepPrimesMatrixDepData K dep τ} (hK : K.LamLowDepData)
    (V : a.DepSubMembershipFinDepData) {g : subgroupEquiv} {z : ι → K.C → ℤ} {s t : FamElimInrDepNilData dep → ℝ≥0} (hst : ∀ β, s β ≤ 1 ∧ t β ≤ 1)
    (hoff : subalgebraMvPolynomial (submoduleInProof_21 g a.F) (eNNRealIdentity (matrixDep_3 K dep z) a.F) K.π) :
    K.subsemiringMvPolynomial a.F (matrixDep_4 K dep z) (((1 : ℕ) : ℝ≥0) • G.wt dep s t) (g • V.x s t) ((1 : ℕ) * K.erImpl 52)
      90 1 := by
  obtain ⟨h₀, -, -, hpullImpl, -⟩ := (hF K).2 dep z 0
  rw [h₀, zero_add] at hpullImpl
  have hoff' : subalgebraMvPolynomial (submoduleInProof_21 g a.F) (eNNRealIdentity (matrixDep_3 K dep z) a.F) (((1 : ℕ) : ℝ) * K.π) := by
    rwa [Nat.cast_one, one_mul]
  have h₁ := (hR K hK a.F (K.mvPolynomialIffEval (matrixInProof_2 dep))).carry a.F (matrixDep_3 K dep z) (matrixDep_4 K dep z) g
    (G.wt dep s t) (V.x s t) (K.erImpl 60) 99 1 1 a.hElimGt.1 hoff' hpullImpl (V.rep s t hst).2.1
  have h₂ := (hR K hK a.F (matrixDep_4 K dep z)).mono _ _ _ _ _ 90 _ 1 h₁
    (hK.powLePowOfLeOneInvPosLe (i := 52) (j := 60) (by norm_num)) (by norm_num) le_rfl
  simpa using h₂

private theorem stepSpecialisesElim (hS : DepCondition_7) {a : DepPrimesMatrixDepData K dep τ} (hK : K.LamLowDepData)
    (depInProof_133 : DepTauCardDepData K dep τ) (V : a.DepSubMembershipFinDepData) {g : subgroupEquiv} {z : ι → K.C → ℤ} {s t : FamElimInrDepNilData dep → ℝ≥0} (l : ℤ)
    (hw : DepCondition_2 s t)
    (h : K.subsemiringMvPolynomial a.F (matrixDep_4 K dep z) (((1 : ℕ) : ℝ≥0) • G.wt dep s t) (g • V.x s t)
      ((1 : ℕ) * K.erImpl 52) 90 1) :
    a.submoduleInProof_47 (A.cardPos_2 g ((V.x s t).step l)) (specialisesElim K z s t l) (1 / (K.Q : ℝ) ^ 32) 3 := by
  have h₁ := hS a hK depInProof_133 1 1 z s t (g • V.x s t) l (l : ℝ) 0 one_pos hw h (by simp)
  have e : (1 / (K.Q : ℝ) ^ 32 + 2 * 0 / K.lam) = 1 / (K.Q : ℝ) ^ 32 := by simp
  rw [e] at h₁
  exact h₁

theorem depSubgroupEquiv : DepConditionCondition_21 := by
  intro hR hF hP hS hO A n ι _ _ K dep τ a hK depInProof_133 V
  have existsMatrixFull : ∀ (g : subgroupEquiv) z s t (l : ℤ), DepCondition_2 s t →
      subalgebraMvPolynomial (submoduleInProof_21 g a.F) (eNNRealIdentity (matrixDep_3 K dep z) a.F) K.π →
      a.submoduleInProof_47 (A.cardPos_2 g ((V.x s t).step l)) (specialisesElim K z s t l) (1 / (K.Q : ℝ) ^ 32) 3 ∧
      (s ≤ t → a.submoduleInProof_47 (A.cardPos_2 g ((V.x s t).step l)) (specialisesElim K 0 s t l) (1 / (K.Q : ℝ) ^ 32) 3) := by
    intro g z s t l hw hoff
    have hrp := depGe hR hF hK V hw.1 hoff
    refine ⟨stepSpecialisesElim hS hK depInProof_133 V l hw hrp, fun hle => stepSpecialisesElim hS hK depInProof_133 V l hw ?_⟩
    exact hP K hK a.F z 0 s t _ _ _ _ _ (fun β => Or.inl (hle β)) hrp
  have hadm : ∀ x, a.SubringLamCondition x → ExpLogCondition K a.q a.PrimrecConstCondition 2 x.y := fun x hx l I =>
    (hx.1 l I).trans (by gcongr; norm_num)
  refine ⟨existsMatrixFull, fun x hx => ⟨(existsMatrixFull (a.mv x.y) x.y x.s x.t _ hx.2 (a.submoduleMatrixDep x.y (hadm x hx))).1,
    ?_⟩⟩
  have hrp := depGe hR hF hK V hx.2.1 (a.submoduleMatrixDep x.y (hadm x hx))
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

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
