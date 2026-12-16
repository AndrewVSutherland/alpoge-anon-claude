import P.GaussianGeometryMethod.DependencyLiftSteps.BirationalData
import P.GaussianGeometryMethod.DependencyLiftSteps.MulBound

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction
open Arithmetic.G (FamElimInrDepNilData matrixInProof_2)

variable {A : SubmoduleMaskElimMaskData} {n : ℕ} {ι : Type} [Fintype ι]
  {K : RealDepData A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}

private theorem rangeInclusionEqDep (hR : RangeInclusionDepDepData K dep τ) (β : FamElimInrDepNilData dep) :
    ∃ i : Fin (K.Q ^ 13 + 1), rangeInclusion K τ (G.FamElimInrDepNilData.submatrixIdentity β) = (i : ℕ) + 1 ∧
      algebraMapIdentity K dep τ (β, false) = .inl (β, i) := by
  refine ⟨Fin.ofNat _ ⌈(τ (G.FamElimInrDepNilData.submatrixIdentity β) : ℝ) * (K.Q : ℝ) ^ 13⌉₊, ?_, rfl⟩
  have h := (hR.ringHomMembership_2 (G.FamElimInrDepNilData.submatrixIdentity β)).2.1
  unfold rangeInclusion at h ⊢
  rw [Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)]

omit [Fintype ι] in
private theorem depEqRange_3 (u : ℤ) (β : FamElimInrDepNilData dep) {i : Fin (K.Q ^ 13 + 1)}
    (hrrImpl : rangeInclusion K τ (G.FamElimInrDepNilData.submatrixIdentity β) = (i : ℕ) + 1) (hb : algebraMapIdentity K dep τ (β, false) = .inl (β, i))
    (w : toLexInProof K dep → ℤ) :
    depInProof_8 K dep τ u w (algebraMapIdentity K dep τ (β, false)) =
      (∑ k ∈ Finset.range ((i : ℕ) + 1),
        u ^ ((i : ℕ) + 1 - (k + 1)) * w (zModGtSub K dep β (k + 1))) +
        u ^ ((i : ℕ) + 1) * w (.inr (β, false)) := by
  simp only [hb, depInProof_8, hrrImpl, le_refl, ↓reduceIte]
  rw [show (i : ℕ) + 2 = (i : ℕ) + 1 + 1 from rfl, Finset.sum_range_succ']
  simp only [zModGtSub, Nat.sub_zero]

section REqIsGaloisTheory
variable [DecidableEq ι]

private theorem depEqInl (y : ι → K.C → ℤ) (v : toLexInProof K dep × K.C → ℤ) (x : DepMatrixCarrier K dep)
    (c : K.C) :
    depInProof_21 K dep y v (.inl x, c) = v (.inl x, c) := by
  simp [depInProof_21, topBot_2]

private theorem depEqInr (y : ι → K.C → ℤ) (v : toLexInProof K dep × K.C → ℤ)
    (β : FamElimInrDepNilData dep) (c : K.C) :
    depInProof_21 K dep y v (.inr (β, false), c) =
      v (.inr (β, false), c) + y (G.FamElimInrDepNilData.submatrixIdentity β) c * v (.inr (β, true), ∅) := by
  simp [depInProof_21, topBot_2]

private theorem depEqInr_2 (y : ι → K.C → ℤ) (v : toLexInProof K dep × K.C → ℤ)
    (β : FamElimInrDepNilData dep) (c : K.C) :
    depInProof_21 K dep y v (.inr (β, true), c) = v (.inr (β, true), c) := by
  simp [depInProof_21, topBot_2]

private theorem depIdentity_42 (hR : RangeInclusionDepDepData K dep τ) (z : ι → K.C → ℤ)
    (v : toLexInProof K dep × K.C → ℤ) :
    depInProof_11 K dep τ z v ∘ Prod.map (algebraMapIdentity K dep τ) id =
      matrixDep_3 K dep z (v ∘ Prod.map (algebraMapIdentity K dep τ) id) := by
  funext ⟨α, c⟩
  simp only [Function.comp_apply, Prod.map, id, depInProof_11, matrixDep_3, topBot_2, hR.injectiveInProof_2.eq_iff]
  rfl

private theorem depIdentity_31 (hR : RangeInclusionDepDepData K dep τ) (u : ℤ) (y : ι → K.C → ℤ)
    (v : toLexInProof K dep × K.C → ℤ) :
    powNeZero (depInProof_8 K dep τ u) (depInProof_21 K dep y v) ∘ Prod.map (algebraMapIdentity K dep τ) id =
      matrixDep_3 K dep (fun l I => y l I * u ^ rangeInclusion K τ l)
        (powNeZero (depInProof_8 K dep τ u) v ∘ Prod.map (algebraMapIdentity K dep τ) id) := by
  funext ⟨⟨β, b⟩, c⟩
  cases b with
  | false =>
    obtain ⟨i, hrrImpl, hb⟩ := rangeInclusionEqDep hR β
    have hsum : ∀ β' : FamElimInrDepNilData dep, ((β', false) : matrixInProof_2 dep) = (β, false) ↔ β' = β := fun β' => by simp
    simp only [Function.comp_apply, Prod.map, id, powNeZero, matrixDep_3, topBot_2, hsum]
    rw [depEqRange_3 u β hrrImpl hb, depEqRange_3 u β hrrImpl hb]
    simp only [zModGtSub, depEqInl, depEqInr, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true, hrrImpl]
    simp only [algebraMapIdentity, depInProof_8]
    ring
  | true =>
    simp only [Function.comp_apply, Prod.map, id, powNeZero, matrixDep_3, topBot_2, algebraMapIdentity, depInProof_8, depEqInr_2]
    simp

end REqIsGaloisTheory

private theorem depEqInl_4 (hR : RangeInclusionDepDepData K dep τ) (u : ℤ) (β : FamElimInrDepNilData dep) :
    ∃ f : (DepMatrixCarrier K dep → ℤ) → ℤ, ∀ v, depInProof_8 K dep τ u v (algebraMapIdentity K dep τ (β, false)) =
      f (v ∘ Sum.inl) + u ^ rangeInclusion K τ (G.FamElimInrDepNilData.submatrixIdentity β) * v (.inr (β, false)) := by
  obtain ⟨i, hrrImpl, hb⟩ := rangeInclusionEqDep hR β
  refine ⟨fun w => ∑ k ∈ Finset.range ((i : ℕ) + 1),
    u ^ ((i : ℕ) + 1 - (k + 1)) * w (β, Fin.ofNat _ k), fun v => ?_⟩
  rw [depEqRange_3 u β hrrImpl hb, hrrImpl]
  rfl

theorem depDepIdentity_2 : DepConditionHeightTransferCondition_6 := by
  intro hR A n ι _ _ K dep τ hN hS
  have h : RangeInclusionDepDepData K dep τ := hR K dep τ hN hS
  exact ⟨depIdentity_42 h, fun y v x c => depEqInl y v x c, depIdentity_31 h,
    depEqInl_4 h⟩

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
