import P.GaussianGeometryMethod.DependencyMatrices.BirationalData
import P.GaussianGeometryMethod.DependencyMatrices.MulBound

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.RuleSystemTransfer
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction Arithmetic.E.InlCondition Arithmetic.E.ValuationSubringMvPolynomial
open Arithmetic.G (FamElimInrDepNilData matrixInProof_2)

variable {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : RealDepData d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}

theorem rangeInclusionEqDep (hR : RangeInclusionDepDepData K dep τ) (β : FamElimInrDepNilData dep) :
    ∃ i : Fin (K.Q ^ 13 + 1), rangeInclusion K τ (G.FamElimInrDepNilData.submatrixIdentity β) = (i : ℕ) + 1 ∧ algebraMapIdentity K dep τ (β, false) = .inl (β, i) := by
  refine ⟨Fin.ofNat _ ⌈(τ (G.FamElimInrDepNilData.submatrixIdentity β) : ℝ) * (K.Q : ℝ) ^ 13⌉₊, ?_, rfl⟩
  have h := (hR.ringHomMembership_2 (G.FamElimInrDepNilData.submatrixIdentity β)).2.1
  unfold rangeInclusion at h ⊢
  rw [Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)]

theorem depEqInr_4 (β : FamElimInrDepNilData dep) : algebraMapIdentity K dep τ (β, true) = .inr (β, true) := rfl

theorem depEqInl (y : ι → ℤ) (v : toLexInProof K dep → ℤ) (x : DepMatrixCarrier K dep) : depInProof_21 K dep y v (.inl x) = v (.inl x) := by
  simp [depInProof_21, topBot]

theorem depEqInr (y : ι → ℤ) (v : toLexInProof K dep → ℤ) (β : FamElimInrDepNilData dep) :
    depInProof_21 K dep y v (.inr (β, false)) = v (.inr (β, false)) + y (G.FamElimInrDepNilData.submatrixIdentity β) * v (.inr (β, true)) := by
  simp [depInProof_21, topBot]

theorem depIdentity_42 (hR : RangeInclusionDepDepData K dep τ) (z : ι → ℤ) (v : toLexInProof K dep → ℤ) :
    depInProof_11 K dep τ z v ∘ algebraMapIdentity K dep τ = G.finrankIdentity dep z (v ∘ algebraMapIdentity K dep τ) := by
  funext α
  rcases α with ⟨β, _ | _⟩
  · have hinj : ∀ b : FamElimInrDepNilData dep, algebraMapIdentity K dep τ (b, false) = algebraMapIdentity K dep τ (β, false) ↔ b = β := fun b =>
      ⟨fun h => by simpa using hR.injectiveInProof_2 h, fun h => h ▸ rfl⟩
    simp only [Function.comp_apply, depInProof_11, topBot, hinj, G.finrankIdentity, smul_eq_mul]
    simp [depEqInr_4]
  · have hNeInProof : ∀ b : FamElimInrDepNilData dep, algebraMapIdentity K dep τ (b, false) ≠ .inr (β, true) := fun b => by
      obtain ⟨i, -, hb⟩ := rangeInclusionEqDep hR b
      rw [hb]
      exact Sum.inl_ne_inr
    simp only [Function.comp_apply, depInProof_11, topBot, G.finrankIdentity, depEqInr_4]
    simp [hNeInProof]

theorem depIdentity_31 (hR : RangeInclusionDepDepData K dep τ) (u : ℤ) (y : ι → ℤ) (v : toLexInProof K dep → ℤ) :
    depInProof_8 K dep τ u (depInProof_21 K dep y v) ∘ algebraMapIdentity K dep τ =
      G.finrankIdentity dep (fun l => y l * u ^ rangeInclusion K τ l) (depInProof_8 K dep τ u v ∘ algebraMapIdentity K dep τ) := by
  funext α
  rcases α with ⟨β, _ | _⟩
  · obtain ⟨i, hrrImpl, hb⟩ := rangeInclusionEqDep hR β
    simp only [Function.comp_apply, G.finrankIdentity, smul_eq_mul, hb, depEqInr_4, depInProof_8, hrrImpl, le_refl, ite_true, ↓reduceIte]
    rw [show (i : ℕ) + 2 = (i : ℕ) + 1 + 1 from rfl]
    simp only [Finset.sum_range_succ', zModGtSub, depEqInl, depEqInr, Nat.sub_zero]
    ring
  · simp [depEqInr_4, depInProof_8, depInProof_21, topBot, G.finrankIdentity]

theorem depEqInl_4 (hR : RangeInclusionDepDepData K dep τ) (u : ℤ) (β : FamElimInrDepNilData dep) :
    ∃ f : (DepMatrixCarrier K dep → ℤ) → ℤ, ∀ v, depInProof_8 K dep τ u v (algebraMapIdentity K dep τ (β, false)) =
      f (v ∘ Sum.inl) + u ^ rangeInclusion K τ (G.FamElimInrDepNilData.submatrixIdentity β) * v (.inr (β, false)) := by
  obtain ⟨i, hrrImpl, hb⟩ := rangeInclusionEqDep hR β
  refine ⟨fun w => ∑ k ∈ Finset.range ((i : ℕ) + 1), u ^ ((i : ℕ) + 1 - (k + 1)) * w (β, Fin.ofNat _ k),
    fun v => ?_⟩
  simp only [hb, depInProof_8, hrrImpl, le_refl, ite_true, ↓reduceIte]
  rw [show (i : ℕ) + 2 = (i : ℕ) + 1 + 1 from rfl]
  simp only [Finset.sum_range_succ', zModGtSub, Nat.sub_zero, Function.comp_apply]

theorem depDepIdentity_2 : DepConditionHeightTransferCondition_6 := by
  intro _ hR A d n ι _ _ K dep τ hN hS
  have h : RangeInclusionDepDepData K dep τ := hR K dep τ hN hS
  exact ⟨depIdentity_42 h, depEqInl, depIdentity_31 h, depEqInl_4 h⟩

end Arithmetic.E.RuleSystemTransfer
