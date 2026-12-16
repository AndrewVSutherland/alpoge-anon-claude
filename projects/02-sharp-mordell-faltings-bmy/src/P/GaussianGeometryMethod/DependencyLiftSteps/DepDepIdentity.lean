import P.GaussianGeometryMethod.DependencyLiftSteps.BirationalData
import P.GaussianGeometryMethod.DependencyLiftSteps.MulBound

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction
open Arithmetic.G (FamElimInrDepNilData matrixInProof_2)

variable {A : SubmoduleMaskElimMaskData} {n : ℕ} {ι : Type} [Fintype ι]
  {K : RealDepData A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}

omit [Fintype ι] in
private theorem depEqInl_9 (β : FamElimInrDepNilData dep) : algebraMapIdentity K dep τ (β, false) = .inl (β, 0) := by
  obtain ⟨c, hc⟩ : ∃ c, top K τ (G.FamElimInrDepNilData.submatrixIdentity β) = c + 1 :=
    Nat.exists_eq_succ_of_ne_zero ((Nat.succ_pos _).trans_le (le_max_left _ _)).ne'
  show zModGtSub K dep τ β (top K τ (G.FamElimInrDepNilData.submatrixIdentity β)) = _
  rw [hc, zModGtSub, hc, Nat.sub_self]
  rfl

omit [Fintype ι] in
private theorem depEqRange_3 (u : ℤ) (β : FamElimInrDepNilData dep) (w : toLexInProof K dep → ℤ) :
    depInProof_8 K dep τ u w (.inl (β, 0)) = (∑ k ∈ Finset.range (top K τ (G.FamElimInrDepNilData.submatrixIdentity β)),
      u ^ (top K τ (G.FamElimInrDepNilData.submatrixIdentity β) - (k + 1)) * w (zModGtSub K dep τ β (k + 1))) + u ^ top K τ (G.FamElimInrDepNilData.submatrixIdentity β) * w (.inr (β, false)) :=
  (if_pos ((Nat.succ_pos _).trans_le (le_max_left _ _))).trans (Finset.sum_range_succ' _ _)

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

private theorem depIdentity_31 (u : ℤ) (y : ι → K.C → ℤ) (v : toLexInProof K dep × K.C → ℤ) (hy : ∀ l I, I ≠ ∅ → y l I = 0) :
    updateTopUpdate (depInProof_8 K dep τ u) (depInProof_21 K dep y v) ∘ Prod.map (algebraMapIdentity K dep τ) id =
      matrixDep_3 K dep (fun l I => y l I * u ^ top K τ l) (updateTopUpdate (depInProof_8 K dep τ u) v ∘ Prod.map (algebraMapIdentity K dep τ) id) := by
  funext ⟨⟨β, b⟩, c⟩
  cases b with
  | false =>
    have hsum : ∀ β' : FamElimInrDepNilData dep, ((β', false) : matrixInProof_2 dep) = (β, false) ↔ β' = β := fun β' => by simp
    simp only [Function.comp_apply, Prod.map, id, updateTopUpdate, matrixDep_3, topBot_2, hsum, depEqInl_9, depEqRange_3,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    by_cases hc : c = ∅
    · simp only [hc, ite_true, zModGtSub, depEqInl, depEqInr, algebraMapIdentity, depInProof_8]
      ring
    · simp [hc, depEqInl, hy _ c hc]
  | true =>
    simp only [Function.comp_apply, Prod.map, id, updateTopUpdate, matrixDep_3, topBot_2, algebraMapIdentity, depInProof_8, depEqInr_2]
    simp

end REqIsGaloisTheory

theorem depDepIdentity_2 : DepConditionHeightTransferCondition_6 := by
  intro hR A n ι _ _ K dep τ hN hS
  have h : RangeInclusionDepDepData K dep τ := hR K dep τ hN hS
  exact ⟨depIdentity_42 h, fun y v x c => depEqInl y v x c, depIdentity_31, fun u β =>
    ⟨fun w => ∑ k ∈ Finset.range (top K τ (G.FamElimInrDepNilData.submatrixIdentity β)), u ^ (top K τ (G.FamElimInrDepNilData.submatrixIdentity β) - (k + 1)) *
      w (β, Fin.ofNat _ (top K τ (G.FamElimInrDepNilData.submatrixIdentity β) - (k + 1))), fun v => depEqInl_9 (K := K) (τ := τ) β ▸ depEqRange_3 u β v⟩⟩

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
