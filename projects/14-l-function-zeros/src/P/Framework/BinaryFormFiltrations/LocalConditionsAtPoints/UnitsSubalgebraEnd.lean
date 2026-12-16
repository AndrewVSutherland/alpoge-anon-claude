module
public import P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.SubmoduleRatFunc
public import P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.Clear
public import P.Framework.PointHyperplaneModels.SL2Representations.AevalDistinct
import P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.SqEqSqValueNonnegLe
import P.Framework.PointHyperplaneModels.ModelAxioms.DistLeMeasure

@[expose] public section

open Polynomial Matrix
open scoped NNReal
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.RatFuncOnePointTheory
open BinaryForms RadialMetricAction
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {m : ℕ}

theorem stabIff_3 {f : M.toSubmoduleSystem.subalgebraEnd} {T : M.Sub Unit} : Stab f T ↔ ∀ x ∈ analyticAtIdentity T, f.1 x ∈ analyticAtIdentity T := by
  simp only [Stab, SubmoduleSystem.Sub.iffSub_2, iffIffSub_4]
  exact ⟨fun h x hx => h _ hx, fun h x hx => h (x ()) hx⟩
theorem iffSubalgebraEndIff {f : M.toSubmoduleSystem.subalgebraEnd} {T : M.Sub Unit} {y : M.W} :
    y ∈ analyticAtIdentity (T.subInProof_3 f) ↔ ∃ x ∈ analyticAtIdentity T, f.1 x = y := by
  rw [iffIffSub_4]
  exact ⟨fun ⟨x, hx, e⟩ => ⟨x (), iffIffSub_4.2 hx, congrFun e ()⟩, fun ⟨x, hx, e⟩ => ⟨_, iffIffSub_4.1 hx, funext fun _ => e⟩⟩

private theorem submoduleMemTopMem (f : M.toSubmoduleSystem.subalgebraEnd) (x : M.W) : f.1 x ∈ analyticAtIdentity (integrableGtNorm f) :=
  iffIffSub_4.2 ⟨fun _ => x, Submodule.mem_top, rfl⟩

section Cells
variable {G : SubalgebraEndIdemSupportIdentityData_2 M}
theorem valueEqZero_751 (hG : G.lamInProof_5 m) {i : ℤ} (hi : i ∉ Finset.Ico (-(m : ℤ)) m) : G.π i = 0 :=
  hG i (by rw [Finset.mem_Ico] at hi; omega)
theorem icoIdentity_3 (hG : G.lamInProof_5 m) (f : ℤ → K) : G.instMulIdentityCard f = ∑ i ∈ Finset.Ico (-(m : ℤ)) m, f i • G.π i :=
  G.fEqG fun j => by
    simp only [SubalgebraEndIdemSupportIdentityData_2.mulIdentity_39, Finset.sum_mul, smul_mul_assoc, SubalgebraEndIdemSupportIdentityData_2.mulIdentity_76, smul_ite, _root_.smul_zero,
      Finset.sum_ite_eq']
    split_ifs with h
    · rfl
    · rw [valueEqZero_751 hG h, _root_.smul_zero]
theorem supportEqOne_2 (hG : G.lamInProof_5 m) (x : M.W) : ∑ i ∈ Finset.Ico (-(m : ℤ)) m, (G.π i).1 x = x := by
  simpa using congrArg (fun f : M.toSubmoduleSystem.subalgebraEnd => f.1 x) ((icoIdentity_3 hG 1).symm.trans G.oneIdentity_22)
theorem leRflMem (i : ℤ) (x : M.W) : (G.π i).1 x ∈ analyticAtIdentity (G.oneLeFinrank i) := hALe (G.leISupOfLeLe le_rfl) (submoduleMemTopMem _ x)
theorem valueEqZero_679 {i j : ℤ} (h : i < j) {x : M.W} (hx : x ∈ analyticAtIdentity (G.oneLeFinrank j)) : (G.π i).1 x = 0 := by
  rw [SubalgebraEndIdemSupportIdentityData_2.iciIdentity, iffIffSub_4] at hx
  obtain ⟨y, -, hy⟩ := hx
  have e : G.π i * G.degreeOfEqMinpoly (Set.Ici j) = 0 := by
    rw [SubalgebraEndIdemSupportIdentityData_2.degreeOfEqMinpoly, SubalgebraEndIdemSupportIdentityData_2.mulIdentity_78, Set.indicator_of_notMem (fun h' => absurd (Set.mem_Ici.1 h') (not_le.2 h)), zero_smul]
  rw [← congrFun hy ()]
  simpa using congrArg (fun z : M.toSubmoduleSystem.subalgebraEnd => z.1 (y ())) e
theorem valuationEqMul {n : ℕ} (hn : n ≠ 0) (a : ℝ) :
    (((2 * n : ℕ) : ℝ≥0) • G.valuationInProof_2).step a = G.oneLeFinrank ⌈a / (2 * n) - 1 / 2⌉ := by
  rw [L2Filtration.stepBoundInProof (by exact_mod_cast Nat.mul_ne_zero two_ne_zero hn), SubalgebraEndIdemSupportIdentityData_2.valuationEqSub]
  simp
private theorem valuationEqZero_6 : (((2 * 0 : ℕ) : ℝ≥0) • G.valuationInProof_2) = 0 := by simp
theorem valuationMembership_5 (n : ℕ) (i : ℤ) (x : M.W) :
    (G.π i).1 x ∈ analyticAtIdentity ((((2 * n : ℕ) : ℝ≥0) • G.valuationInProof_2).step (n * (2 * i + 1))) := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [valuationEqZero_6, L2Filtration.stepEqBot]
    split_ifs with h
    · exact iffIffSub_4.2 Submodule.mem_top
    · simp at h
  · have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    have e : (n : ℝ) * (2 * i + 1) / (2 * n) - 1 / 2 = i := by field_simp; ring
    rw [valuationEqMul hn, e, Int.ceil_intCast]
    exact leRflMem i x
theorem aLeAdd {n : ℕ} {a : ℝ} {x : M.W} (hx : x ∈ analyticAtIdentity ((((2 * n : ℕ) : ℝ≥0) • G.valuationInProof_2).step a)) {i : ℤ}
    (hi : (G.π i).1 x ≠ 0) : a ≤ n * (2 * i + 1) := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [valuationEqZero_6, L2Filtration.stepEqBot] at hx
    split_ifs at hx with h
    · simpa using h
    · exact absurd (by rw [congrFun ((Submodule.mem_bot _).1 (iffIffSub_4.1 hx)) (), Pi.zero_apply, map_zero]) hi
  · rw [valuationEqMul hn] at hx
    have hc : ⌈a / (2 * n) - 1 / 2⌉ ≤ i := not_lt.1 fun h => hi (valueEqZero_679 h hx)
    have hn' : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
    rw [Int.ceil_le, sub_le_iff_le_add, div_le_iff₀ (by linarith)] at hc
    linarith
end Cells

section Pre
variable {S : SubalgebraEndUZeroStabData M} (hS : S.toSubalgebraEndIdemSupportIdentityData_2.lamInProof_5 m)
include hS
theorem rangeIdentity_8 (α : K) : S.u α = ∑ l ∈ Finset.range (2 * m + 1), α ^ l • S.U l := by
  refine S.toSubalgebraEndIdemSupportIdentityData_2.fEqG fun j => S.toSubalgebraEndIdemSupportIdentityData_2.fEqG_2 fun i => ?_
  rw [← mul_assoc, ← mul_assoc, Finset.mul_sum, Finset.sum_mul]
  rcases lt_or_ge j i with h | h
  · rw [S.updateMembership α i j h]
    refine (Finset.sum_eq_zero fun l _ => ?_).symm
    rw [mul_smul_comm, smul_mul_assoc, S.natDegreeLeD, mul_assoc, S.supportIdentity _ _ (by omega), mul_zero, _root_.smul_zero]
  · obtain ⟨l₀, rfl⟩ := Int.le.dest h
    rw [S.hAddEqPow, Finset.sum_eq_single l₀ (fun l _ hl => by
        rw [mul_smul_comm, smul_mul_assoc, S.natDegreeLeD, mul_assoc, S.supportIdentity _ _ (by omega), mul_zero, _root_.smul_zero])
      (fun hl => ?_), mul_smul_comm, smul_mul_assoc, S.natDegreeLeD, mul_assoc, S.idem]
    rcases lt_or_ge i (-m) with hi | hi
    · rw [hS i (.inl hi), zero_mul, zero_mul]
    · rw [hS (i + l₀) (.inr (by rw [Finset.mem_range] at hl; omega)), mul_zero]
theorem subtypeIdentity (β : K) : S.v β = ∑ l ∈ Finset.range (2 * m + 1), β ^ l • S.V l := by
  refine S.toSubalgebraEndIdemSupportIdentityData_2.fEqG fun j => S.toSubalgebraEndIdemSupportIdentityData_2.fEqG_2 fun i => ?_
  rw [← mul_assoc, ← mul_assoc, Finset.mul_sum, Finset.sum_mul]
  rcases lt_or_ge i j with h | h
  · rw [S.hMulEqZero β i j h]
    refine (Finset.sum_eq_zero fun l _ => ?_).symm
    rw [mul_smul_comm, smul_mul_assoc, mul_assoc, ← S.hAddEqMul, ← mul_assoc, S.supportIdentity _ _ (by omega), zero_mul, _root_.smul_zero]
  · obtain ⟨l₀, rfl⟩ := Int.le.dest h
    rw [S.hAddEqPow_2, Finset.sum_eq_single l₀ (fun l _ hl => by
        rw [mul_smul_comm, smul_mul_assoc, mul_assoc, ← S.hAddEqMul, ← mul_assoc, S.supportIdentity _ _ (by omega), zero_mul,
          _root_.smul_zero])
      (fun hl => ?_), mul_smul_comm, smul_mul_assoc, mul_assoc, ← S.hAddEqMul, ← mul_assoc, S.idem, S.hAddEqMul]
    rcases lt_or_ge j (-m) with hj | hj
    · rw [hS j (.inl hj), mul_zero]
    · rw [hS (j + l₀) (.inr (by rw [Finset.mem_range] at hl; omega)), zero_mul, zero_mul]
end Pre

variable (S : SpecialLinearGroupSubalgebraEndOne M)
def unitsSubalgebraEnd (hS : S.toSubalgebraEndIdemSupportIdentityData_2.lamInProof_5 m) : EndSpecialLinearGroupRangeRatFunc K M.W m where
  π i := (S.π i).1
  U l := (S.U l).1
  V l := (S.V l).1
  ρ := (Units.map M.toSubmoduleSystem.subalgebraEnd.val.toRingHom.toMonoidHom).comp S.ρ
  hRangeIdentity_2 α := (congrArg Subtype.val ((S.hRangeIdentity_2 α).trans (rangeIdentity_8 hS α))).trans (by simp)
  hRangeIdentity β := (congrArg Subtype.val ((S.hRangeIdentity β).trans (subtypeIdentity hS β))).trans (by simp)
  hIcoIdentity t := (congrArg Subtype.val ((S.hIcoIdentity t).trans (icoIdentity_3 hS _))).trans (by simp)

theorem idealBound_2 [Infinite K] (hS : S.toSubalgebraEndIdemSupportIdentityData_2.lamInProof_5 m) : ∃ R : InlCondition K M.W m, R.toEndSpecialLinearGroupRangeRatFunc = unitsSubalgebraEnd S hS := by
  obtain ⟨ϱ, hc, hvImpl, hd, hl, hvalImpl⟩ := (unitsSubalgebraEnd S hS).intermediateFieldEqAlgebraMap
  exact ⟨{ unitsSubalgebraEnd S hS with
    idem := fun i => congrArg Subtype.val (S.idem i)
    supportIdentity := fun i j h => congrArg Subtype.val (S.supportIdentity i j h)
    out := fun i hi => congrArg Subtype.val (valueEqZero_751 hS hi)
    hAddEqMul := fun i l => congrArg Subtype.val (S.hAddEqMul i l)
    ϱ := ϱ, hBaseChangeIdentity := hc, hRangeIdentity_3 := hvImpl, ratFunc_53 := hd
    hMem_12 := fun s g hg => hl s g fun i j => genMembership_2.1 (hg i j)
    specialLinearGroupRatFunc := hvalImpl }, rfl⟩

theorem iffSubSubalgebraEnd (hS : S.toSubalgebraEndIdemSupportIdentityData_2.lamInProof_5 m) {T : M.Sub Unit} (hT : S.DerivationIntermediateFieldCondition T) : (unitsSubalgebraEnd S hS).DerivationIntermediateFieldCondition (analyticAtIdentity T) :=
  fun l => ⟨stabIff_3.1 (hT.2 l).1, stabIff_3.1 (hT.2 l).2⟩

theorem valuationMembership_3 (g : SpecialLinearGroup (Fin 2) K) (n : ℕ) {y : M.F} {a : ℝ} (hy : S.DerivationIntermediateFieldCondition (y.step a)) (i : ℤ)
    {x : M.W} (hx : x ∈ analyticAtIdentity (y.step a)) : (S.ρ g).1.1 ((S.π i).1 x) ∈
      analyticAtIdentity ((((2 * n : ℕ) : ℝ≥0) • subalgebraEndStep (S.ρ g) S.toSubalgebraEndIdemSupportIdentityData_2.valuationInProof_2 ⊞₂ y).step (n * (2 * i + 1) + a)) := by
  have h₁ : (S.ρ g).1.1 ((S.π i).1 x) ∈ analyticAtIdentity ((((2 * n : ℕ) : ℝ≥0) • subalgebraEndStep (S.ρ g) S.toSubalgebraEndIdemSupportIdentityData_2.valuationInProof_2).step (n * (2 * i + 1))) := by
    rw [← subalgebraEndMatrixEq, stepIdentity_6]
    exact iffSubalgebraEndIff.2 ⟨_, valuationMembership_5 n i x, rfl⟩
  have h₂ : (S.ρ g).1.1 ((S.π i).1 x) ∈ analyticAtIdentity (y.step a) := stabIff_3.1 (S.stabInProof_9 hy g) _ (stabIff_3.1 (hy.1 i) x hx)
  exact hALe (L2Filtration.stepBoundInProof_3 _ _ _ _) (iffIffSub_4.2 ⟨iffIffSub_4.1 h₁, iffIffSub_4.1 h₂⟩)

theorem coneOnePointEq (u : M.toSubmoduleSystem.subalgebraEndˣ) (x : M.F) : (subalgebraEndStep u x).firstMoment = x.firstMoment := by
  unfold subalgebraEndStep FiniteMassSubmoduleSystem.mapFiltration
  exact L2Filtration.measurableSndEq _ _ _ x
theorem valueEqZero_267 (s : OnePoint K) : (S.isWeightedHomogeneousIffFilter s).firstMoment = 0 := by
  have h := S.toSubalgebraEndIdemSupportIdentityData_2.valuationInProof_9.eNNRealLeBall
  rw [← S.onePointIdentity_13, SpecialLinearGroupSubalgebraEndOne.isWeightedHomogeneousIffFilter, coneOnePointEq] at h
  rw [SpecialLinearGroupSubalgebraEndOne.isWeightedHomogeneousIffFilter, coneOnePointEq]
  linarith

end ArithmeticProofFramework.ResidueGeometry.RatFuncOnePointTheory
