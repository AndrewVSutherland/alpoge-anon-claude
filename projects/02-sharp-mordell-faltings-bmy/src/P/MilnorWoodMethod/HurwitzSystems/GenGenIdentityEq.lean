import P.MilnorWoodMethod.HurwitzSystems.CarryLiftFlatNormalFormData

namespace Arithmetic.MilnorWood.TranspositionSystems.SwapApplyApplyMapMkTheory_2
open Arithmetic.MilnorWood.Order Equiv

variable {d : ℕ} {V : Type} [DecidableEq V]

lemma genEqOrder (x : Fin d) : gen x * gen x = 1 := by
  show PresentedGroup.mk _ (FreeGroup.of x) * PresentedGroup.mk _ (FreeGroup.of x) = 1
  rw [← map_mul]
  exact PresentedGroup.one_of_mem ⟨x, rfl⟩

lemma genIdentity_3 (x : Fin d) (l : List (Fin d)) : matrixNeNatAbs (x :: l) = gen x * matrixNeNatAbs l := by
  simp [matrixNeNatAbs]

lemma mulIdentity_80 (l m : List (Fin d)) : matrixNeNatAbs (l ++ m) = matrixNeNatAbs l * matrixNeNatAbs m := by
  simp [matrixNeNatAbs]

lemma gIdentity_7 (hN : MvPolynomialHouseExpHouseData) (g : DualNumberInProof d) : KillingFormToSubmoduleCondition (existsNumberFieldFinrank g) ∧ matrixNeNatAbs (existsNumberFieldFinrank g) = g :=
  Classical.epsilon_spec (hN d g).exists

lemma lIdentity_8 (hN : MvPolynomialHouseExpHouseData) {g : DualNumberInProof d} {l : List (Fin d)} (hl : KillingFormToSubmoduleCondition l) (h : matrixNeNatAbs l = g) :
    existsNumberFieldFinrank g = l :=
  (hN d g).unique (gIdentity_7 hN g) ⟨hl, h⟩

lemma dualNumberIdentity_2 (hN : MvPolynomialHouseExpHouseData) : existsNumberFieldFinrank (1 : DualNumberInProof d) = [] :=
  lIdentity_8 hN List.isChain_nil (by simp [matrixNeNatAbs])

lemma lIdentity_12 (hN : MvPolynomialHouseExpHouseData) {l : List (Fin d)} (hl : KillingFormToSubmoduleCondition l) (h : matrixNeNatAbs l = 1) :
    l = [] := by
  rw [← lIdentity_8 hN hl h, dualNumberIdentity_2 hN]

lemma epsilonIdentity_2 (g : DualNumberInProof d) : epsilonInProof g = toFunInvFun (existsNumberFieldFinrank g) := rfl

lemma lIdentityEq (hN : MvPolynomialHouseExpHouseData) {l : List (Fin d)} (hl : KillingFormToSubmoduleCondition l) : epsilonInProof (matrixNeNatAbs l) = toFunInvFun l := by
  rw [epsilonIdentity_2, lIdentity_8 hN hl rfl]

lemma indMapMkEq (e : Sym2 V) (σ : Perm V) : matrixGeneralLinearGroup (e.map σ) = σ * matrixGeneralLinearGroup e * σ⁻¹ := by
  induction e using Sym2.ind with
  | h p q => simp [matrixGeneralLinearGroup, Sym2.map_mk, Sym2.lift_mk, swap_apply_apply]

lemma eIdentity_4 (e : Sym2 V) (v : V) : matrixGeneralLinearGroup e (matrixGeneralLinearGroup e v) = v := by
  induction e using Sym2.ind with
  | h p q => simp [matrixGeneralLinearGroup, Sym2.lift_mk, swap_apply_self]

lemma vIdentity_20 {e : Sym2 V} {v : V} (hvImpl : v ∉ e) : matrixGeneralLinearGroup e v = v := by
  induction e using Sym2.ind with
  | h p q =>
    simp only [Sym2.mem_iff, not_or] at hvImpl
    simp [matrixGeneralLinearGroup, Sym2.lift_mk, swap_apply_of_ne_of_ne hvImpl.1 hvImpl.2]

section Laws
variable [Fintype V] (hw : ForAllDataGenCondition) (ε : Fin (d + 2) → Sym2 V)
include hw

lemma mulIdentity_121 (v : V) (g h : Order.DualNumberInProof (d + 2)) : subalgebraMatrixInl ε v (g * h) = subalgebraMatrixInl ε (subalgebraMatrixInl ε v g) h :=
  (((hw d V ε v).2.2.2.2 g).1 h).1

lemma mulEqAdd_8 (v : V) (g h : Order.DualNumberInProof (d + 2)) :
    endInProof_2 ε v (g * h) = endInProof_2 ε v g * endInProof_2 ε (subalgebraMatrixInl ε v g) h :=
  (((hw d V ε v).2.2.2.2 g).1 h).2

lemma vIdentity_8 (v : V) : subalgebraMatrixInl ε v 1 = v := (hw d V ε v).2.1

lemma oneIdentity_38 (v : V) : endInProof_2 ε v 1 = 1 := (hw d V ε v).2.2.1

lemma genIdentity_20 (v : V) (i : Fin (d + 2)) : subalgebraMatrixInl ε v (gen i) = matrixGeneralLinearGroup (ε i) v :=
  ((hw d V ε v).2.2.2.1 i).1

lemma genIdentity_21 (v : V) (i : Fin (d + 2)) : endInProof_2 ε v (gen i) = if v ∈ ε i then gen i else 1 :=
  ((hw d V ε v).2.2.2.1 i).2

lemma vIdentity_35 {v : V} {g : Order.DualNumberInProof (d + 2)} (h : endInProof_2 ε v g = 1) : subalgebraMatrixInl ε v g = v := by
  rw [← ((hw d V ε v).2.2.2.2 g).2.1, h, vIdentity_8 hw]

lemma arithmeticMem_5 {S : Finset (Fin (d + 2))} {v : V} {g : Order.DualNumberInProof (d + 2)} (hg : g ∈ intermediateFieldGt S) :
    endInProof_2 ε v g ∈ intermediateFieldGt S ∧ ∀ i ∈ existsNumberFieldFinrank (endInProof_2 ε v g), i ∈ S := by
  have h1 := (((hw d V ε v).2.2.2.2 g).2.2.2.2.2 S hg).1
  exact ⟨h1, (((hw d V ε v).2.2.2.2 (endInProof_2 ε v g)).2.2.2.2.2 S h1).2⟩

end Laws

section Swap
variable [Fintype V] {a b : Fin (d + 2)} {φ : MulAut (Order.DualNumberInProof (d + 2))} {ε ε' : Fin (d + 2) → Sym2 V}

lemma genGenIdentityEq (hN : MvPolynomialHouseExpHouseData) (hw : ForAllDataGenCondition) (hφ : EquivSwapCondition a b φ) (hb : ε' b = ε a)
    (ha : ε' a = (ε b).map (matrixGeneralLinearGroup (ε a))) (ho : ∀ i, i ≠ a → i ≠ b → ε' i = ε i) (v : V)
    (g : Order.DualNumberInProof (d + 2)) : subalgebraMatrixInl ε' v (φ g) = subalgebraMatrixInl ε v g := by
  have hgen : ∀ (i : Fin (d + 2)) (v : V), subalgebraMatrixInl ε' v (φ (gen i)) = matrixGeneralLinearGroup (ε i) v := by
    intro i v
    by_cases hia : i = a
    · subst hia
      rw [hφ.2.1, genIdentity_20 hw, hb]
    by_cases hib : i = b
    · subst hib
      rw [hφ.2.2.1, mulIdentity_121 hw, mulIdentity_121 hw, genIdentity_20 hw, genIdentity_20 hw, genIdentity_20 hw, hb, ha, indMapMkEq]
      simp [Perm.mul_apply, eIdentity_4]
    rw [(hφ.2.2.2 i hia hib), genIdentity_20 hw, ho i hia hib]
  have key : ∀ (l : List (Fin (d + 2))) (v : V), subalgebraMatrixInl ε' v (φ (matrixNeNatAbs l)) = subalgebraMatrixInl ε v (matrixNeNatAbs l) := by
    intro l
    induction l with
    | nil => intro v; simp [matrixNeNatAbs, vIdentity_8 hw]
    | cons i l ih =>
      intro v
      rw [genIdentity_3, map_mul, mulIdentity_121 hw, mulIdentity_121 hw, hgen, genIdentity_20 hw, ih]
  rw [← (gIdentity_7 hN g).2]
  exact key _ v

end Swap

end Arithmetic.MilnorWood.TranspositionSystems.SwapApplyApplyMapMkTheory_2
