module
public import P.BinaryFormInterpolation.InterpolationDegreeBounds.SubStep
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.IntegralFinsetSumMeasureBotUnique
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.IntegrableOnLim
public import P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.SIdentity
public import P.Framework.SubmoduleSystems.L2Filtrations.TopComapBoundConstData
public import P.Framework.SubmoduleSystems.L2Filtrations.CompStep

@[expose] public section

noncomputable section

namespace ArtinLSeries.NodeInterpolation.mvPolynomialInProof_54.BoundCondition

open ArithmeticProofFramework ArithmeticProofFramework.ArithmeticGaussianGeometry ArithmeticProofFramework.BinaryForms Matrix Polynomial RadialMetricAction

variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

theorem stepEqBot_20 {z : M.F} {intermediateFieldFrame : ℕ} (hz : IsIntegerStepWithin z intermediateFieldFrame) {a : ℝ} (ha : (intermediateFieldFrame : ℝ) + 1 ≤ a) :
    z.step a = ⊥ := by
  have h := z.anti ha
  rw [hz.2.2] at h
  exact le_bot_iff.1 h

theorem stepEqTop_10 {z : M.F} {intermediateFieldFrame : ℕ} (hz : IsIntegerStepWithin z intermediateFieldFrame) {a : ℝ} (ha : a ≤ -(intermediateFieldFrame : ℝ)) :
    z.step a = ⊤ := by
  have h := z.anti ha
  rw [hz.2.1] at h
  exact top_le_iff.1 h

theorem natAbsEqStep_2 (z : M.F) (intermediateFieldFrame q : ℕ) (a : ℝ) :
    (subInProof_25 (z.shift intermediateFieldFrame) q).step a = piSubspace fun i : Fin q => z.step (a - (i : ℕ) - intermediateFieldFrame) := by
  rw [stepIdentity_13]
  congr 1

theorem arithmeticActionEqSub_3 (k e q : ℕ) (y : Fin e → M.W) (i : Fin q) :
    arithmeticAction M.W (polyMulMatrix ((X : K[X]) ^ k) e q) y i =
      if h : k ≤ (i : ℕ) ∧ (i : ℕ) - k < e then y ⟨(i : ℕ) - k, h.2⟩ else 0 := by
  rw [arithmeticActionEqSum]
  simp only [polyMulMatrix, ← pow_add, coeff_X_pow]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨(i : ℕ) - k, h.2⟩]
    · rw [if_pos (by simp only; omega), one_smul]
    · intro j _ hj
      rw [if_neg, zero_smul]
      intro hij
      apply hj
      ext
      simp only
      omega
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  · refine Finset.sum_eq_zero fun j _ => ?_
    rw [if_neg, zero_smul]
    intro hij
    exact h ⟨by omega, by have := j.isLt; omega⟩

theorem wEqZero_16 {S : M.Sub Unit} (hS : S = ⊥) {w : M.W} (hw : (fun _ : Unit => w) ∈ S.1) :
    w = 0 := by
  subst hS
  exact congrFun (SubmoduleSystem.Sub.subIff_3.1 hw) ()

theorem natAbsEqMul_3 {z : M.F} {intermediateFieldFrame : ℕ} (hz : IsIntegerStepWithin z intermediateFieldFrame) {q c : ℕ} (hc : 2 * intermediateFieldFrame ≤ c) (hcqImpl : c ≤ q) :
    (subInProof_25 (z.shift intermediateFieldFrame) q).step (c : ℝ) = subInProof_102 q intermediateFieldFrame (c - 2 * intermediateFieldFrame) (mulEqPrime z intermediateFieldFrame) := by
  obtain ⟨k, rfl⟩ : ∃ k, c = k + 2 * intermediateFieldFrame := ⟨c - 2 * intermediateFieldFrame, by omega⟩
  rw [Nat.add_sub_cancel]
  unfold subInProof_102 mulEqPrime
  rw [natAbsEqStep_2, stepIdentity_13]
  apply SubmoduleSystem.Sub.aEqB
  intro x
  rw [BinaryForms.iffEquivIdentity, SubmoduleSystem.Sub.addIff_3]
  constructor
  · intro hx
    refine ⟨arithmeticAction M.W (polyMulMatrix ((X : K[X]) ^ k) (2 * intermediateFieldFrame) q)
      (fun j => if h : k + (j : ℕ) < q then x ⟨k + j, h⟩ else 0), ?_,
      fun i => if k + 2 * intermediateFieldFrame ≤ (i : ℕ) then x i else 0, ?_, ?_⟩
    · refine Submodule.mem_map_of_mem ((BinaryForms.iffEquivIdentity _ _).2 fun j => ?_)
      have h : k + (j : ℕ) < q := by have := j.isLt; omega
      have hj := hx ⟨k + j, h⟩
      have e : ((k + 2 * intermediateFieldFrame : ℕ) : ℝ) - (((⟨k + j, h⟩ : Fin q) : ℕ) : ℝ) - intermediateFieldFrame = intermediateFieldFrame - ((j : ℕ) : ℝ) := by
        push_cast
        ring
      rw [e] at hj
      simpa only [dif_pos h] using hj
    · rw [BinaryForms.iffEquivIdentity]
      intro i
      by_cases hi : k + 2 * intermediateFieldFrame ≤ (i : ℕ)
      · have hle : ((k + 2 * intermediateFieldFrame : ℕ) : ℝ) - ((i : ℕ) : ℝ) ≤ 0 := by
          have : ((k + 2 * intermediateFieldFrame : ℕ) : ℝ) ≤ ((i : ℕ) : ℝ) := by exact_mod_cast hi
          linarith
        rw [L2Filtration.stepEqBot, if_pos hle]
        exact SubmoduleSystem.Sub.xMemSub _
      · simp only [if_neg hi]
        exact Submodule.zero_mem _
    · funext i
      rw [Pi.add_apply, arithmeticActionEqSub_3]
      by_cases hi : k + 2 * intermediateFieldFrame ≤ (i : ℕ)
      · rw [dif_neg (by omega), if_pos hi, zero_add]
      · rw [if_neg hi, add_zero]
        by_cases hk : k ≤ (i : ℕ)
        · rw [dif_pos ⟨hk, by omega⟩, dif_pos (by omega)]
          congr 1
          ext
          simp only
          omega
        · rw [dif_neg (by omega)]
          refine (wEqZero_16 (stepEqBot_20 hz ?_) (hx i)).symm
          have : ((i : ℕ) : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast (by omega : (i : ℕ) + 1 ≤ k)
          push_cast
          linarith
  · rintro ⟨u, hu, w, hw, rfl⟩ i
    obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.1 hu
    rw [BinaryForms.iffEquivIdentity] at hy hw
    have hsplit : (fun _ : Unit => (arithmeticAction M.W (polyMulMatrix ((X : K[X]) ^ k) (2 * intermediateFieldFrame) q) y + w) i) =
        (fun _ : Unit => arithmeticAction M.W (polyMulMatrix ((X : K[X]) ^ k) (2 * intermediateFieldFrame) q) y i) + fun _ : Unit => w i := rfl
    rw [hsplit]
    refine Submodule.add_mem _ ?_ ?_
    · rw [arithmeticActionEqSub_3]
      split_ifs with h
      · have hyjImpl := hy ⟨(i : ℕ) - k, h.2⟩
        have e : (intermediateFieldFrame : ℝ) - (((⟨(i : ℕ) - k, h.2⟩ : Fin (2 * intermediateFieldFrame)) : ℕ) : ℝ) =
            ((k + 2 * intermediateFieldFrame : ℕ) : ℝ) - ((i : ℕ) : ℝ) - intermediateFieldFrame := by
          simp only [Nat.cast_sub h.1]
          push_cast
          ring
        rw [e] at hyjImpl
        exact hyjImpl
      · exact Submodule.zero_mem _
    · have hle : (0 : M.F).step (((k + 2 * intermediateFieldFrame : ℕ) : ℝ) - ((i : ℕ) : ℝ)) ≤
          z.step (((k + 2 * intermediateFieldFrame : ℕ) : ℝ) - ((i : ℕ) : ℝ) - intermediateFieldFrame) := by
        rw [L2Filtration.stepEqBot]
        split_ifs with h0
        · rw [stepEqTop_10 hz (by linarith)]
        · exact bot_le
      exact SubmoduleSystem.Sub.xMembership_4.1 hle _ (hw i)

theorem natAbsIdentity_22 {z : M.F} {intermediateFieldFrame : ℕ} (hz : IsIntegerStepWithin z intermediateFieldFrame) (q : ℕ) (a : ℝ) :
    (subInProof_25 (z.shift intermediateFieldFrame) q).step a = (subInProof_25 (z.shift intermediateFieldFrame) q).step ((⌈a⌉ : ℤ) : ℝ) := by
  rw [natAbsEqStep_2, natAbsEqStep_2]
  congr 1
  funext i
  rw [hz.1 (a - ((i : ℕ) : ℝ) - intermediateFieldFrame), hz.1 (((⌈a⌉ : ℤ) : ℝ) - ((i : ℕ) : ℝ) - intermediateFieldFrame)]
  simp only [Int.ceil_sub_natCast, Int.ceil_intCast]

end ArtinLSeries.NodeInterpolation.mvPolynomialInProof_54.BoundCondition
