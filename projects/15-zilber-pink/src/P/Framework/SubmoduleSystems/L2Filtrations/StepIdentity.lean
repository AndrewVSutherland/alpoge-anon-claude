module
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.LeadInit

@[expose] public section

open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0 SubmoduleSystem SubmoduleSystem.Sub
namespace BinaryForms.IntSubTheory
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

variable {g : Matrix (Fin 2) (Fin 2) K} {𝔟 : SaturatedFamily M}

theorem stepIffAdd {z : M.F} {R : ℕ} {j : Fin (2 * R + 1)} {w : M.W} :
    w ∈ (𝔟.oneLeValuation g z R j).analyticAtIdentity ↔ ∃ x ∈ (𝔟.supportMemIdeal g (2 * R + 1)).1,
      (∀ i : Fin (2 * R + 1), x i ∈ (mulEqDiagonal z (R - i + if i < j then 1 else 0)).analyticAtIdentity) ∧
        w - x j ∈ (mulEqDiagonal z (R - j + 1)).analyticAtIdentity := by
  unfold SaturatedFamily.oneLeValuation
  simp only [subIff_16, arithmeticActionIff_3, iffIff, iffEquivIdentity, iffIffSub_3, arithmeticActionIdentity_23, mulEqDiagonal, Int.cast_add,
      Int.cast_sub,
    Int.cast_natCast, Int.cast_ite, Int.cast_one, Int.cast_zero, Fin.lt_def]
  exact ⟨fun ⟨_, ⟨x, ⟨hx, hi⟩, rfl⟩, hw⟩ => ⟨x, hx, hi, hw⟩, fun ⟨x, hx, hi, hw⟩ =>
      ⟨_, ⟨x, ⟨hx, hi⟩, rfl⟩, hw⟩⟩

theorem addBound_444 (𝔟 : SaturatedFamily M) (g : Matrix (Fin 2) (Fin 2) K) (z : M.F) (R j : ℕ) :
    mulEqDiagonal z (R - j + 1) ≤ 𝔟.oneLeValuation g z R j := by
  unfold SaturatedFamily.oneLeValuation
  simp only [mulEqDiagonal, Int.cast_add, Int.cast_sub, Int.cast_natCast, Int.cast_one]
  exact le_sup_right

theorem expLeRange (𝔟 : SaturatedFamily M) (g : Matrix (Fin 2) (Fin 2) K) (z : M.F) {R : ℕ} (j : Fin (2 * R + 1)) :
    𝔟.oneLeValuation g z R j ≤ mulEqDiagonal z (R - j) := by
  refine uLeV fun w hw => ?_
  obtain ⟨x, -, hx, hw⟩ := stepIffAdd.1 hw
  have h := add_mem (by simpa using hx j)
      (hALe (antitoneInProof_2 z (by omega : (R : ℤ) - j ≤ R - j + 1)) hw)
  rwa [add_sub_cancel] at h

theorem addIdentity_133 (𝔟 : SaturatedFamily M) (g : Matrix (Fin 2) (Fin 2) K) (c : TopIntSmulSubData M) :
    𝔟.subInProof_12 g c = ⨆ j : Fin (2 * c.R + 1), 𝔟.oneLeValuation g c.z c.R j ⊓ mulEqDiagonal c.z' (-(c.R - j)) := by
  unfold SaturatedFamily.subInProof_12
  congr 1
  funext j
  rw [mulEqDiagonal]
  congr 2
  push_cast
  ring

variable {c : TopIntSmulSubData M}

theorem pairIff {w : M.W} : w ∈ (detLogIff 𝔟 g c).analyticAtIdentity ↔ ∃ x ∈ (𝔟.supportMemIdeal g (2 * c.R + 1)).1,
    (∀ i : Fin (2 * c.R + 1), x i ∈ (mulEqDiagonal c.z (c.R - i)).analyticAtIdentity) ∧ supportMonomial_16 c _ c.R x = w := by
  unfold detLogIff
  rw [leadIff (infLeRightLe 𝔟 (mulEqDiagonal c.z))]
  simp only [freeAlgebraLePow, iffIff, primeLePow]
  exact ⟨fun ⟨x, ⟨hx, hi⟩, e⟩ => ⟨x, hx, hi, e⟩, fun ⟨x, hx, hi, e⟩ => ⟨x, ⟨hx, hi⟩, e⟩⟩

private theorem subLeSwap (j : Fin (2 * c.R + 1)) :
    𝔟.oneLeValuation g c.z c.R j ⊓ mulEqDiagonal c.z' (-(c.R - j)) ≤ (swap c).subInProof_27 Unit (detLogIff 𝔟 g c) := by
  rw [addIdentity_96]
  refine le_iSup_of_le (-((c.R : ℤ) - j)) (uLeV fun w hw => ?_)
  obtain ⟨hwc, hw'⟩ := iffIffAddIff.1 hw
  obtain ⟨x, hx, hi, hxj⟩ := stepIffAdd.1 hwc
  have hlowImpl : ∀ i : Fin (2 * c.R + 1), x i ∈ (mulEqDiagonal c.z (c.R - i)).analyticAtIdentity := fun i =>
    hALe (antitoneInProof_2 c.z (by split_ifs <;> omega)) (hi i)
  have hvImpl : supportMonomial_16 c _ c.R x ∈ (mulEqDiagonal c.z' (-(c.R - j))).analyticAtIdentity := by
    unfold supportMonomial_16
    refine Submodule.sum_mem _ fun i _ => ?_
    by_cases hij : i < j
    · have h0 : x i ∈ (mulEqDiagonal c.z (c.R - i + 1)).analyticAtIdentity := by simpa [hij] using hi i
      rw [iffSubIccIff.1 h0 (c.R - i) (by omega)]
      exact zero_mem _
    · rw [Fin.lt_def] at hij
      exact hALe (antitoneInProof_2 c.z' (by omega)) (stepIdentityCastNegMem c _ _)
  have hpvImpl : degreeOfEqMinpoly c (c.R - j) (supportMonomial_16 c _ c.R x) = w := by
    have h := iffSubIccIff.1 hxj (c.R - j) (by omega)
    rw [map_sub, sub_eq_zero] at h
    rw [subIdentity_63, ← h, wIdentity_6 (hALe (expLeRange 𝔟 g c.z j) hwc) hw']
  have hd : w - supportMonomial_16 c _ c.R x ∈ (mulEqDiagonal c.z' (-((c.R : ℤ) - j - 1))).analyticAtIdentity := by
    have h := neg_mem (subMembership_12 hvImpl)
    rwa [hpvImpl, neg_sub (supportMonomial_16 c _ c.R x)] at h
  refine iffIffAddIff.2 ⟨subIff_16.2 ⟨_, iffIffAddIff.2 ⟨pairIff.2 ⟨x, hx, hlowImpl, rfl⟩, hvImpl⟩, ?_⟩, ?_⟩
  · show _ ∈ (mulEqDiagonal c.z' _).analyticAtIdentity
    rwa [show -((c.R : ℤ) - j) + 1 = -(c.R - j - 1) by ring]
  · show _ ∈ (mulEqDiagonal c.z _).analyticAtIdentity
    rw [neg_neg]
    exact hALe (expLeRange 𝔟 g c.z j) hwc

private theorem swapBound : (swap c).subInProof_27 Unit (detLogIff 𝔟 g c) ≤ 𝔟.subInProof_12 g c := by
  rw [addIdentity_96, addIdentity_133]
  refine iSup_le fun m => ?_
  show ((detLogIff 𝔟 g c ⊓ mulEqDiagonal c.z' m) ⊔ mulEqDiagonal c.z' (m + 1)) ⊓ mulEqDiagonal c.z (-m) ≤ _
  rcases lt_or_ge (c.R : ℤ) m with hm | hm
  · rw [botIdentity_6 c.isIntegralIff hm, botIdentity_6 c.isIntegralIff (by omega)]
    simp
  rcases lt_or_ge m (-c.R) with hm' | hm'
  · rw [botIdentity_6 c.int (by omega : (c.R : ℤ) < -m)]
    simp
  obtain ⟨j, hj⟩ : ∃ j : Fin (2 * c.R + 1), ((j : ℕ) : ℤ) = m + c.R :=
    ⟨⟨(m + c.R).toNat, by omega⟩, Int.toNat_of_nonneg (by omega)⟩
  refine le_iSup_of_le j (uLeV fun w hw => ?_)
  obtain ⟨hw, hwz⟩ := iffIffAddIff.1 hw
  obtain ⟨v, hvImpl, hwv⟩ := subIff_16.1 hw
  obtain ⟨hFInProof_2, hValuationEqOne_3⟩ := iffIffAddIff.1 hvImpl
  obtain ⟨x, hx, hlowImpl, rfl⟩ := pairIff.1 hFInProof_2
  have hSupportMonomialEqBy_3 : supportMonomial_16 c _ c.R x ∈ (mulEqDiagonal c.z' (-(c.R - j))).analyticAtIdentity := by
    rwa [show -((c.R : ℤ) - j) = m by omega]
  refine iffIffAddIff.2 ⟨stepIffAdd.2 ⟨x, hx, fun i => ?_, ?_⟩, ?_⟩
  · split_ifs with hij
    · have h0 : degreeOfEqMinpoly c (c.R - i) (x i) = 0 := by
        rw [← subIdentity_63 (c := c) (N := c.R) x i]
        exact iffSubStepIdentity.1 hSupportMonomialEqBy_3 _ (by rw [Fin.lt_def] at hij; omega)
      simpa [h0] using subMemAdd (hlowImpl i)
    · simpa using hlowImpl i
  · refine iffSubIccIff.2 fun l hl => ?_
    rw [map_sub, sub_eq_zero]
    rcases (Int.lt_add_one_iff.1 hl).lt_or_eq with hl | rfl
    · rw [iffSubIccIff.1 hwz l (by omega), iffSubIccIff.1 (hlowImpl j) l hl]
    · have h1 := iffSubStepIdentity.1 (show w - supportMonomial_16 c _ c.R x ∈ (mulEqDiagonal c.z' (-((c.R : ℤ) - j - 1))).analyticAtIdentity by
        rwa [show -((c.R : ℤ) - j - 1) = m + 1 by omega]) (c.R - j) (by omega)
      rwa [map_sub, sub_eq_zero, subIdentity_63] at h1
  · rw [show -((c.R : ℤ) - j) = m by omega]
    have h2 := add_mem hValuationEqOne_3 (hALe (antitoneInProof_2 c.z' (by omega : m ≤ m + 1)) hwv)
    rwa [add_sub_cancel] at h2

private theorem subMembership_41 (j : Fin (2 * c.R + 1)) {w : M.W} (hw : w ∈ (𝔟.subInProof_12 g c).analyticAtIdentity) :
    degreeOfEqMinpoly c (c.R - j) w ∈ (𝔟.oneLeValuation g c.z c.R j).analyticAtIdentity := by
  rw [addIdentity_133] at hw
  refine hALe ?_ (iffSubalgebraEndIff.2 ⟨w, hw, linearMapCongrFunEq c _ w⟩)
  refine (Sub.galoisConnectionSub _).l_le (iSup_le fun i => (Sub.galoisConnectionSub _).le_u (uLeV fun u hu => ?_))
  obtain ⟨v, hvImpl, rfl⟩ := iffSubalgebraEndIff.1 hu
  obtain ⟨hvc, hv'⟩ := iffIffAddIff.1 hvImpl
  have hself := wIdentity_6 (hALe (expLeRange 𝔟 g c.z i) hvc) hv'
  rw [linearMapCongrFunEq]
  by_cases hij : i = j
  · subst hij
    rwa [hself]
  · rw [← hself, valueEqZero_144 c (fun h => hij (Fin.ext (by omega)))]
    exact zero_mem _

theorem swapIdentity (𝔟 : SaturatedFamily M) (g : Matrix (Fin 2) (Fin 2) K) (c : TopIntSmulSubData M) :
    𝔟.subInProof_12 g c = (swap c).subInProof_27 Unit (detLogIff 𝔟 g c) :=
  le_antisymm (by rw [addIdentity_133]; exact iSup_le subLeSwap) swapBound

theorem swapIdentityEq (hg : g.det ≠ 0) (𝔟 : SaturatedFamily M) (c : TopIntSmulSubData M) : FiniteMassSubmoduleSystem.rank (𝔟.subInProof_12 g c) = 𝔟.rank := by
  rw [swapIdentity, TopIntSmulSubData.topIntMatrixEq, addIdentityBotIdentityEq 𝔟 hg]

theorem submonoidEndComapBound (𝔟 : SaturatedFamily M) (g : Matrix (Fin 2) (Fin 2) K) (c : TopIntSmulSubData M) :
    L2Filtration.PairingsCancelAt c.z c.z' (𝔟.subInProof_12 g c) := by
  rw [swapIdentity]
  exact swapIff.1 ((swap c).topIntSub _)

theorem stepIdentity_29 (𝔟 : SaturatedFamily M) (g : Matrix (Fin 2) (Fin 2) K) (c : TopIntSmulSubData M)
    (j : Fin (2 * c.R + 1)) :
    (𝔟.subInProof_12 g c ⊓ mulEqDiagonal c.z (c.R - j)) ⊔ mulEqDiagonal c.z (c.R - j + 1) = 𝔟.oneLeValuation g c.z c.R j := by
  refine le_antisymm (sup_le (uLeV fun w hw => ?_) (addBound_444 𝔟 g c.z c.R j))
      (uLeV fun w hw => ?_)
  · obtain ⟨hw, hwz⟩ := iffIffAddIff.1 hw
    have h := add_mem (subMembership_41 j hw) (hALe (addBound_444 𝔟 g c.z c.R j) (subMemAdd hwz))
    rwa [add_sub_cancel] at h
  · have hs := subMemAdd (hALe (expLeRange 𝔟 g c.z j) hw)
    refine subIff_16.2 ⟨degreeOfEqMinpoly c (c.R - j) w, iffIffAddIff.2 ⟨?_, stepMembershipMem c _ w⟩, hs⟩
    rw [addIdentity_133]
    refine hALe (le_iSup (fun i : Fin (2 * c.R + 1) => 𝔟.oneLeValuation g c.z c.R i ⊓ mulEqDiagonal c.z' (-(c.R - i)))
        j) (iffIffAddIff.2 ⟨?_, stepIdentityCastNegMem c _ w⟩)
    have h := sub_mem hw (hALe (addBound_444 𝔟 g c.z c.R j) hs)
    rwa [sub_sub_cancel] at h

end BinaryForms.IntSubTheory
end ArithmeticProofFramework
