module
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.PullEqMul
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.AnalyticAtIdentity

@[expose] public section

open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0 SubmoduleSystem SubmoduleSystem.Sub
namespace BinaryForms.IntSubTheory
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

def mulEqDiagonal (z : M.F) (m : ℤ) : M.Sub Unit := z.step m

theorem antitoneInProof_2 (z : M.F) : Antitone (mulEqDiagonal z) := fun _ _ h => z.anti (Int.cast_le.2 h)

theorem stepIdentity_25 (z : M.F) {a : ℝ} {m : ℤ} (h : a = m) : z.step a = mulEqDiagonal z m := by rw [h]; rfl
theorem topIdentity_8 {z : M.F} {R : ℕ} (h : IsIntegerStepWithin z R) {m : ℤ} (hm : m ≤ -R) : mulEqDiagonal z m = ⊤ :=
  top_unique (h.2.1.symm.le.trans (z.anti (by exact_mod_cast hm)))
theorem botIdentity_6 {z : M.F} {R : ℕ} (h : IsIntegerStepWithin z R) {m : ℤ} (hm : (R : ℤ) < m) : mulEqDiagonal z m = ⊥ := by
  have hm' : (R : ℤ) + 1 ≤ m := Int.add_one_le_iff.2 hm
  exact eq_bot_iff.2 ((z.anti (by exact_mod_cast hm')).trans h.2.2.le)

private theorem aIdentity_141 (A : M.Sub Unit) : (piSubspace fun _ : Unit => A) = A :=
  Subtype.ext (Submodule.ext fun x => (iffEquivIdentity _ x).trans ⟨fun h => h (), fun h _ => h⟩)

variable (c : TopIntSmulSubData M)

def swap : TopIntSmulSubData M := ⟨c.z', c.z, c.R, (boxMidIdentityEq _ _).trans c.topInProof, c.isIntegralIff⟩

def traceLeCard (m : ℤ) : M.toSubmoduleSystem.subalgebraEnd := c.iccIff.choose m

def degreeOfEqMinpoly (m : ℤ) : M.W →ₗ[K] M.W := (traceLeCard c m).1
theorem linearMapCongrFunEq (m : ℤ) (w : M.W) : (traceLeCard c m).1 w = degreeOfEqMinpoly c m w := rfl
theorem linearMapCongrFunEq_2 (m : ℤ) (w : M.W) : degreeOfEqMinpoly c m (degreeOfEqMinpoly c m w) = degreeOfEqMinpoly c m w :=
  LinearMap.congr_fun (congrArg Subtype.val (c.iccIff.choose_spec.1 m)) w
theorem valueEqZero_144 {l m : ℤ} (h : l ≠ m) (w : M.W) : degreeOfEqMinpoly c l (degreeOfEqMinpoly c m w) = 0 :=
  LinearMap.congr_fun (congrArg Subtype.val (c.iccIff.choose_spec.2.1 l m h)) w
theorem iccEqW (w : M.W) : ∑ m ∈ Finset.Icc (-(c.R : ℤ)) c.R, degreeOfEqMinpoly c m w = w := by
  have h := LinearMap.congr_fun (congrArg Subtype.val c.iccIff.choose_spec.2.2.1) w
  simpa [degreeOfEqMinpoly, traceLeCard, LinearMap.sum_apply] using h

private theorem stepMembership_6 (m : ℤ) (w : M.W) : degreeOfEqMinpoly c m w ∈ (c.z.step m ⊓ c.z'.step (-m)).analyticAtIdentity := by
  rw [← c.iccIff.choose_spec.2.2.2.1 m]
  exact iffSubalgebraEndIff.2 ⟨w, wMemSub w, rfl⟩
theorem stepMembershipMem (m : ℤ) (w : M.W) : degreeOfEqMinpoly c m w ∈ (mulEqDiagonal c.z m).analyticAtIdentity := (iffIffAddIff.1 (stepMembership_6 c m w)).1
theorem stepIdentityCastNegMem (m : ℤ) (w : M.W) : degreeOfEqMinpoly c m w ∈ (mulEqDiagonal c.z' (-m)).analyticAtIdentity := by
  simpa [mulEqDiagonal] using (iffIffAddIff.1 (stepMembership_6 c m w)).2

private theorem subBound_34 {l m : ℤ} (h : l ≠ m) :
    Sub.subInProof_3 (c.iccIff.choose m) (⊤ : M.Sub Unit) ≤ Sub.subInProof_18 (traceLeCard c l) ⊥ :=
  uLeV fun _ hw => by
    obtain ⟨v, -, rfl⟩ := iffSubalgebraEndIff.1 hw
    exact subIff_11.2 (valueEqZero_144 c h v)

variable {c} {m : ℤ} {w : M.W}
theorem iffSubIccIff : w ∈ (mulEqDiagonal c.z m).analyticAtIdentity ↔ ∀ l < m, degreeOfEqMinpoly c l w = 0 := by
  refine ⟨fun h l hl => ?_, fun h => ?_⟩
  · have hle : mulEqDiagonal c.z m ≤ Sub.subInProof_18 (traceLeCard c l) ⊥ := by
      rw [mulEqDiagonal, c.iccIff.choose_spec.2.2.2.2.1 m]
      exact iSup₂_le fun i hi => subBound_34 c (by omega)
    exact subIff_11.1 (hALe hle h)
  · rw [← iccEqW c w]
    refine Submodule.sum_mem _ fun i _ => ?_
    rcases lt_or_ge i m with hi | hi
    · rw [h i hi]
      exact Submodule.zero_mem _
    · exact hALe (antitoneInProof_2 c.z hi) (stepMembershipMem c i w)
theorem iffSubStepIdentity : w ∈ (mulEqDiagonal c.z' (-m)).analyticAtIdentity ↔ ∀ l > m, degreeOfEqMinpoly c l w = 0 := by
  refine ⟨fun h l hl => ?_, fun h => ?_⟩
  · have hle : mulEqDiagonal c.z' (-m) ≤ Sub.subInProof_18 (traceLeCard c l) ⊥ := by
      rw [mulEqDiagonal, Int.cast_neg, c.iccIff.choose_spec.2.2.2.2.2.1 m]
      exact iSup₂_le fun i hi => subBound_34 c (by omega)
    exact subIff_11.1 (hALe hle h)
  · rw [← iccEqW c w]
    refine Submodule.sum_mem _ fun i _ => ?_
    rcases lt_or_ge m i with hi | hi
    · rw [h i hi]
      exact Submodule.zero_mem _
    · exact hALe (antitoneInProof_2 c.z' (neg_le_neg hi)) (stepIdentityCastNegMem c i w)

theorem wIdentity_36 {w' : M.W} (h : ∀ l, -(c.R : ℤ) ≤ l → l ≤ c.R → degreeOfEqMinpoly c l w = degreeOfEqMinpoly c l w') : w = w' := by
  rw [← iccEqW c w, ← iccEqW c w']
  exact Finset.sum_congr rfl fun l hl => h l (Finset.mem_Icc.1 hl).1 (Finset.mem_Icc.1 hl).2
theorem valueEqZero_281 (h : (c.R : ℤ) < m) (w : M.W) : degreeOfEqMinpoly c m w = 0 := by
  have hw := stepMembershipMem c m w
  rwa [botIdentity_6 c.int h, subIff_11] at hw
theorem valueEqZero_175 (h : m < -(c.R : ℤ)) (w : M.W) : degreeOfEqMinpoly c m w = 0 := by
  have hw := stepIdentityCastNegMem c m w
  rwa [botIdentity_6 c.isIntegralIff (by omega), subIff_11] at hw

theorem valueEqZero_134 (h : w ∈ (mulEqDiagonal c.z (m + 1)).analyticAtIdentity) (h' : w ∈ (mulEqDiagonal c.z' (-m)).analyticAtIdentity) : w = 0 :=
  wIdentity_36 (c := c) fun l _ _ => by
    rw [map_zero]
    rcases lt_or_ge l (m + 1) with hl | hl
    exacts [iffSubIccIff.1 h l hl, iffSubStepIdentity.1 h' l (by omega)]
theorem subMemAdd (h : w ∈ (mulEqDiagonal c.z m).analyticAtIdentity) : w - degreeOfEqMinpoly c m w ∈ (mulEqDiagonal c.z (m + 1)).analyticAtIdentity :=
  iffSubIccIff.2 fun l hl => by
    rw [map_sub]
    rcases eq_or_ne l m with rfl | hNeInProof
    · rw [linearMapCongrFunEq_2, sub_self]
    · rw [valueEqZero_144 c hNeInProof, iffSubIccIff.1 h l (by omega), sub_zero]
theorem subMembership_12 (h : w ∈ (mulEqDiagonal c.z' (-m)).analyticAtIdentity) : w - degreeOfEqMinpoly c m w ∈ (mulEqDiagonal c.z' (-(m - 1))).analyticAtIdentity :=
  iffSubStepIdentity.2 fun l hl => by
    rw [map_sub]
    rcases eq_or_ne l m with rfl | hNeInProof
    · rw [linearMapCongrFunEq_2, sub_self]
    · rw [valueEqZero_144 c hNeInProof, iffSubStepIdentity.1 h l (by omega), sub_zero]

theorem wIdentity_6 (h : w ∈ (mulEqDiagonal c.z m).analyticAtIdentity) (h' : w ∈ (mulEqDiagonal c.z' (-m)).analyticAtIdentity) : degreeOfEqMinpoly c m w = w :=
  wIdentity_36 (c := c) fun l _ _ => by
    rcases lt_trichotomy l m with hl | rfl | hl
    · rw [valueEqZero_144 c hl.ne, iffSubIccIff.1 h l hl]
    · exact linearMapCongrFunEq_2 c _ w
    · rw [valueEqZero_144 c hl.ne', iffSubStepIdentity.1 h' l hl]
theorem swapIff {S : M.Sub Unit} : L2Filtration.PairingsCancelAt (swap c).z (swap c).z' S ↔ L2Filtration.PairingsCancelAt c.z c.z' S :=
  Iff.of_eq (congrArg (· = (0 : ℝ)) (add_comm _ _))

theorem addIdentity_96 (c : TopIntSmulSubData M) (S : M.Sub Unit) :
    c.subInProof_27 Unit S = ⨆ m : ℤ, ((S ⊓ mulEqDiagonal c.z m) ⊔ mulEqDiagonal c.z (m + 1)) ⊓ mulEqDiagonal c.z' (-m) := by
  delta TopIntSmulSubData.subInProof_27
  simp only [aIdentity_141, mulEqDiagonal, Int.cast_add, Int.cast_one, Int.cast_neg]

theorem addIdentityLeISupMem {S : M.Sub Unit} (h : w ∈ S.analyticAtIdentity) (h' : w ∈ (mulEqDiagonal c.z m).analyticAtIdentity) : degreeOfEqMinpoly c m w ∈ (c.subInProof_27 Unit S).analyticAtIdentity := by
  rw [addIdentity_96]
  refine hALe (le_iSup (fun m : ℤ => ((S ⊓ mulEqDiagonal c.z m) ⊔ mulEqDiagonal c.z (m + 1)) ⊓ mulEqDiagonal c.z' (-m)) m)
    (iffIffAddIff.2 ⟨subIff_16.2 ⟨w, iffIffAddIff.2 ⟨h, h'⟩, ?_⟩, stepIdentityCastNegMem c m w⟩)
  rw [← neg_sub]
  exact Submodule.neg_mem _ (subMemAdd h')

end BinaryForms.IntSubTheory
end ArithmeticProofFramework
