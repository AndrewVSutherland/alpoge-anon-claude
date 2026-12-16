import P.ResidueGeometry.WittLinearExtensions.LamCondition2


open MeasureTheory Filter
open scoped NNReal
noncomputable section
namespace Arithmetic.AllDegreesForm.ModFibreTransportBotData
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction ArithmeticProofFramework.PrimePowerModules Arithmetic.AllDegreesForm

namespace ToLpAddSubAddEqSubSubTheory
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

theorem torInProof_5 {p D : ℕ} (hp : p ≠ 0) {N₁ N₂ : MatrixZModCondition M}
    (hC : L2Filtration.TopComapBoundConstData (fun b : Bool => if b then N₂.up else N₁.up) (fun b => if b then N₂.totalDegreeIffEval else N₁.totalDegreeIffEval))
    {y : M.F} (hk : L2Filtration.PairingsCancelOnSteps (N₁.up ⊞₂ N₂.up) (N₁.totalDegreeIffEval ⊞₂ N₂.totalDegreeIffEval) y) {c : ℝ} (hF : N₁.TorCondition p D c y) (t : Kˣ) :
    CondSuccCondition (subgroupSub (N₁.tor p D t⁻¹) • y) (subgroupSub (N₂.tor p D t) • y) ((c + c) / (p : ℝ) ^ D) := by
  obtain ⟨C, coord, -⟩ := hC.cellIff
  have H₁ : SubMeasurableMemCellData C fun q => q false :=
    ⟨measurable_pi_apply _, MeasurableSetIciMeasureRealComplTheory.memLpInProof_3 C (measurable_pi_apply _) fun a => (coord false a).1⟩
  have H₂ : SubMeasurableMemCellData C fun q => q true :=
    ⟨measurable_pi_apply _, MeasurableSetIciMeasureRealComplTheory.memLpInProof_3 C (measurable_pi_apply _) fun a => (coord true a).1⟩
  have e₁ : subMembershipMem H₁ = N₁ := nIdentity_8 H₁ (fun a => (coord false a).1) fun a => (coord false a).2
  have e₂ : subMembershipMem H₂ = N₂ := nIdentity_8 H₂ (fun a => (coord true a).1) fun a => (coord true a).2
  have eL : (H₁.add H₂).mem.toLp (fun q => q false + q true) = H₁.mem.toLp _ + H₂.mem.toLp _ :=
    H₁.mem.toLp_add H₂.mem
  have up : (subMembershipMem (H₁.add H₂)).up = N₁.up ⊞₂ N₂.up := by
    rw [← e₁, ← e₂]
    show C.subMembership _ = C.subMembership _ ⊞₂ C.subMembership _
    rw [← C.subMembershipIdentity]
    exact congrArg C.subMembership eL
  have totalDegreeIffEval : (subMembershipMem (H₁.add H₂)).totalDegreeIffEval = N₁.totalDegreeIffEval ⊞₂ N₂.totalDegreeIffEval := by
    rw [← e₁, ← e₂]
    show C.subMembership _ = C.subMembership _ ⊞₂ C.subMembership _
    rw [← C.subMembershipIdentity, ← neg_add]
    exact congrArg (fun f => C.subMembership (-f)) eL
  have comapBound : (subMembershipMem (H₁.add H₂)).DifferentiableOnIccCondition y := by
    show L2Filtration.PairingsCancelOnSteps _ _ y
    rw [up, totalDegreeIffEval]
    exact hk
  have F₀ : (subMembershipMem (H₁.add H₂)).TorCondition p D 0 y := MatrixZModCondition.TorCondition.zeroDivStab comapBound
  have F₁ : (subMembershipMem H₁).TorCondition p D c y := e₁ ▸ hF
  have F₂ : (subMembershipMem H₂).TorCondition p D c y := by
    intro f hf hper
    have back : ∀ a, f (a - 1 / (p : ℝ) ^ D) = f a := fun a => by
      rw [← hper (a - 1 / (p : ℝ) ^ D), sub_add_cancel]
    have sh := powGt_18 H₁ (H₁.add H₂) F₁ F₀ (φ := fun q : ℝ × ℝ => f (q.2 - q.1))
      (hf.comp (measurable_snd.sub measurable_fst))
      (fun b a => by simp only; rw [sub_add_eq_sub_sub, back])
      (fun a b => by simp only; rw [add_sub_right_comm, hper])
    rw [add_zero] at sh
    rw [comapSubmoduleCellEq H₂ hf]
    convert sh using 2
    funext q
    simp
  have fix : subgroupSub ((subMembershipMem (H₁.add H₂)).tor p D t) • y = y :=
    subgroupSubEqX fun a => by rw [MatrixZModCondition.torEqPow]; exact MatrixZModCondition.stabInProof (comapBound a) _
  have isOpenMemTarget := torInProof H₁ H₂ hp F₁ F₂ t
  rw [fix, e₁, e₂, map_mul, mul_smul] at isOpenMemTarget
  have := isOpenMemTarget.symm.smul (subgroupSub (N₁.tor p D t))⁻¹
  rw [inv_smul_smul, ← map_inv, ← map_inv] at this
  exact this.symm

end ToLpAddSubAddEqSubSubTheory
end Arithmetic.AllDegreesForm.ModFibreTransportBotData
