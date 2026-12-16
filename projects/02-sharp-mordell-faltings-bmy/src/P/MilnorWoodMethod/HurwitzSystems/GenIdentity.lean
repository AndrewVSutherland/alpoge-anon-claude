import P.MilnorWoodMethod.HurwitzSystems.CarryLiftFlatNormalFormData

namespace Arithmetic.MilnorWood.TranspositionSystems.MetricBallTheory.ForAllDataCondition_3.SwapApplyApplyMapMkTheory
open Arithmetic.MilnorWood.Order Arithmetic.MilnorWood.TranspositionSystems Equiv

variable {d : ℕ} {V : Type} [DecidableEq V]

private theorem genEqOrder (i : Fin d) : gen i * gen i = (1 : Order.DualNumberInProof d) := by
  have h := PresentedGroup.one_of_mem
    (rels := Set.range fun i : Fin d => FreeGroup.of i * FreeGroup.of i) (Set.mem_range_self i)
  rwa [map_mul] at h

private theorem genIdentity_10 (i : Fin d) : (gen i)⁻¹ = (gen i : Order.DualNumberInProof d) :=
  inv_eq_of_mul_eq_one_right (genEqOrder i)

private theorem genEqX_2 (i : Fin d) (x : Order.DualNumberInProof d) : gen i * (gen i * x) = x := by
  rw [← mul_assoc, genEqOrder, one_mul]

private theorem eMembership_8 {e : Sym2 V} {v : V} (h : v ∈ e) : matrixGeneralLinearGroup e v ∈ e := by
  induction e using Sym2.ind with
  | h p q =>
    simp only [matrixGeneralLinearGroup, Sym2.lift_mk] at *
    rcases Sym2.mem_iff.1 h with rfl | rfl <;> simp

private theorem vIdentity_20 {e : Sym2 V} {v : V} (h : v ∉ e) : matrixGeneralLinearGroup e v = v := by
  induction e using Sym2.ind with
  | h p q =>
    simp only [matrixGeneralLinearGroup, Sym2.lift_mk, Sym2.mem_iff, not_or] at *
    exact swap_apply_of_ne_of_ne h.1 h.2

private theorem eIdentity_4 (e : Sym2 V) (v : V) : matrixGeneralLinearGroup e (matrixGeneralLinearGroup e v) = v := by
  induction e using Sym2.ind with
  | h p q => simp [matrixGeneralLinearGroup]

private theorem iffEIdentityEMembership (e : Sym2 V) (v : V) : matrixGeneralLinearGroup e v ∈ e ↔ v ∈ e :=
  ⟨fun h => eIdentity_4 e v ▸ eMembership_8 h, eMembership_8⟩

private theorem permInvEqIffEqEq (e : Sym2 V) (v : V) : (matrixGeneralLinearGroup e)⁻¹ v = matrixGeneralLinearGroup e v := by
  rw [Perm.inv_eq_iff_eq, eIdentity_4]

private theorem indMapMkEq (e : Sym2 V) (σ : Perm V) (v : V) :
    matrixGeneralLinearGroup (e.map σ) v = σ (matrixGeneralLinearGroup e (σ⁻¹ v)) := by
  induction e using Sym2.ind with
  | h p q =>
    simp only [matrixGeneralLinearGroup, Sym2.map_mk, Sym2.lift_mk]
    rw [Equiv.swap_apply_apply]
    simp

omit [DecidableEq V] in
private theorem algebraMapIffProdGt (e : Sym2 V) (σ : Perm V) (v : V) : v ∈ e.map σ ↔ σ⁻¹ v ∈ e := by
  rw [Sym2.mem_map]
  constructor
  · rintro ⟨w, hw, rfl⟩
    simpa using hw
  · intro h
    exact ⟨_, h, by simp⟩

variable [Fintype V]

private theorem mulIdentity_1065 (hW : ForAllDataGenCondition) (ε ε' : Fin (d + 2) → Sym2 V) (a b : Fin (d + 2))
    (φ : MulAut (Order.DualNumberInProof (d + 2))) (hφ : EquivSwapCondition a b φ) (h1 : ε' b = ε a)
    (h2 : ε' a = (ε b).map (matrixGeneralLinearGroup (ε a))) (c : V → Order.DualNumberInProof (d + 2))
    (hc : ∀ w, c w = if w ∈ ε b ∧ w ∉ ε a then gen b else 1) (g : Order.DualNumberInProof (d + 2))
    (hg : g ∈ intermediateFieldGt {a, b}) : ∀ v,
    subalgebraMatrixInl ε' v (φ g) = subalgebraMatrixInl ε v g ∧ endInProof_2 ε' v (φ g) = (c v)⁻¹ * φ (endInProof_2 ε v g) * c (subalgebraMatrixInl ε v g) := by
  have d1 : ∀ e w, subalgebraMatrixInl e w 1 = w := fun e w => (hW d V e w).2.1
  have l1 : ∀ e w, endInProof_2 e w 1 = 1 := fun e w => (hW d V e w).2.2.1
  have dg : ∀ e w i, subalgebraMatrixInl e w (gen i) = matrixGeneralLinearGroup (e i) w := fun e w i => ((hW d V e w).2.2.2.1 i).1
  have logLeNatAbs : ∀ e w i, endInProof_2 e w (gen i) = if w ∈ e i then gen i else 1 :=
    fun e w i => ((hW d V e w).2.2.2.1 i).2
  have zilberPinkConjectureEqToL : ∀ e w x y, subalgebraMatrixInl e w (x * y) = subalgebraMatrixInl e (subalgebraMatrixInl e w x) y :=
    fun e w x y => (((hW d V e w).2.2.2.2 x).1 y).1
  have lm : ∀ e w x y, endInProof_2 e w (x * y) = endInProof_2 e w x * endInProof_2 e (subalgebraMatrixInl e w x) y :=
    fun e w x y => (((hW d V e w).2.2.2.2 x).1 y).2
  have hgen : ∀ i, i = a ∨ i = b → ∀ v, subalgebraMatrixInl ε' v (φ (gen i)) = subalgebraMatrixInl ε v (gen i) ∧
      endInProof_2 ε' v (φ (gen i)) = (c v)⁻¹ * φ (endInProof_2 ε v (gen i)) * c (subalgebraMatrixInl ε v (gen i)) := by
    rintro i (rfl | rfl) v
    · rw [hφ.2.1, dg, dg, h1, logLeNatAbs, logLeNatAbs, h1]
      refine ⟨rfl, ?_⟩
      by_cases hA : v ∈ ε i
      · simp [hA, hc, eMembership_8 hA, hφ.2.1]
      · simp [hA, vIdentity_20 hA]
    · rw [hφ.2.2.1]
      simp only [zilberPinkConjectureEqToL, lm, dg, logLeNatAbs, h1, h2, algebraMapIffProdGt, indMapMkEq, permInvEqIffEqEq, eIdentity_4, iffEIdentityEMembership]
      refine ⟨by trivial, ?_⟩
      by_cases hB : v ∈ ε i
      · have hBBound_12 := eMembership_8 hB
        by_cases hA : v ∈ ε a <;> by_cases hτ : matrixGeneralLinearGroup (ε i) v ∈ ε a <;>
          simp [hA, hB, hτ, hBBound_12, hc, hφ.2.2.1, genIdentity_10, genEqX_2, mul_assoc, genEqOrder]
      · rw [vIdentity_20 hB]
        by_cases hA : v ∈ ε a <;>
          simp [hA, hB, hc, genEqOrder]
  unfold intermediateFieldGt at hg
  induction hg using Subgroup.closure_induction'' with
  | mem x hx =>
    obtain ⟨i, hi, rfl⟩ := hx
    exact hgen i (by simpa using hi)
  | inv_mem x hx =>
    obtain ⟨i, hi, rfl⟩ := hx
    rw [genIdentity_10]
    exact hgen i (by simpa using hi)
  | one =>
    intro v
    simp [d1, l1]
  | mul x y _ _ ihx ihy =>
    intro v
    obtain ⟨hd1Impl, hl1Impl⟩ := ihx v
    obtain ⟨hd2Impl, hl2Impl⟩ := ihy (subalgebraMatrixInl ε v x)
    rw [map_mul, zilberPinkConjectureEqToL, hd1Impl, hd2Impl, zilberPinkConjectureEqToL, lm, hd1Impl, hl1Impl, hl2Impl, lm, map_mul]
    refine ⟨rfl, ?_⟩
    group

theorem genIdentity_27 (hW : ForAllDataGenCondition) {d : ℕ} {V : Type} [DecidableEq V] [Fintype V]
    (ε ε' : Fin (d + 2) → Sym2 V) (a b : Fin (d + 2)) (φ : MulAut (Order.DualNumberInProof (d + 2)))
    (hφ : EquivSwapCondition a b φ) (h1 : ε' b = ε a) (h2 : ε' a = (ε b).map (matrixGeneralLinearGroup (ε a))) (v : V)
    (g : Order.DualNumberInProof (d + 2)) (hg : g ∈ intermediateFieldGt {a, b}) :
    subalgebraMatrixInl ε' v (φ g) = subalgebraMatrixInl ε v g ∧
      endInProof_2 ε' v (φ g) = (if v ∈ ε b ∧ v ∉ ε a then gen b else 1)⁻¹ * φ (endInProof_2 ε v g) *
        (if subalgebraMatrixInl ε v g ∈ ε b ∧ subalgebraMatrixInl ε v g ∉ ε a then gen b else 1) :=
  mulIdentity_1065 hW ε ε' a b φ hφ h1 h2 _ (fun _ => rfl) g hg v

end Arithmetic.MilnorWood.TranspositionSystems.MetricBallTheory.ForAllDataCondition_3.SwapApplyApplyMapMkTheory
