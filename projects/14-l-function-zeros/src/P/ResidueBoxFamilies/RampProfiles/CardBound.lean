module

public import P.ResidueBoxFamilies.RampProfiles.BigOperatorsElim
public import P.ResidueBoxFamilies.RampProfiles.NeZeroMatrixSubringBoxData
public import P.ResidueBoxFamilies.RampProfiles.ThinNEq
public import P.ResidueBoxFamilies.RampProfiles.AddBoundThinThinData
public import P.ResidueBoxFamilies.RampProfiles.Quantitative
public import P.ResidueBoxFamilies.RampProfiles.ArtinLSeriesCondition

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.RampProfiles.SqrtRpowLeRpowOfExponentLeTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.BoxShearEstimates ArtinLSeries.FilterExpCondition ArtinLSeries.RampProfiles

open Classical

theorem valueNonneg_240 {h η : ℝ} {m : ℕ} {Λ : Type} [Fintype Λ] (f : Λ → ℤ → ℕ) (e : ℕ → ℕ) {E : ℝ} (hh : 0 ≤ h)
    (hη : 0 < η) (hE : 0 ≤ E) : 0 ≤ matrixMatrix_3 h η m f e E := by
  have hw : ∀ α : Λ × Fin (m + 1), 0 ≤ MatrixInProof.wt (matrixInProof_106 m f α) η m 0 (logInProof_3 η) := fun α =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun k _ =>
      mul_nonneg (NNReal.coe_nonneg _) (sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith)))
  unfold matrixMatrix_3
  refine add_nonneg (mul_nonneg hh (Finset.sum_nonneg fun α _ => ?_)) (mul_nonneg (mul_nonneg hh (Nat.cast_nonneg _)) hE)
  exact mul_nonneg (mul_nonneg (hw α) (Nat.cast_nonneg _)) (Real.log_nonneg (by norm_num))

theorem sideEqMatrix {h η : ℝ} {m r : ℕ} {Λ : Type} [Fintype Λ] [DecidableEq Λ] (f : Λ → ℤ → ℕ) (e₀ side : ℕ)
    (E : ℝ) (hf : ∀ ℓ k, f ℓ k ≤ m) (hr : r < m) :
    matrixMatrix_3 h η m f (fun s => if s = 0 then e₀ else side) E =
      h * (∑ α : DerivationParCondition m r Λ, MatrixInProof.wt (MatrixInProof.matrixInProof_42 (artinLSeries_20 f α)) η m 0 (logInProof_3 η)) * (side * Real.log 2) +
        h * (∑ i : ArtinLSeriesCarrier m r Λ, MatrixInProof.wt (MatrixInProof.matrixInProof_42 (elimInProof_38 f (Sum.inr i))) η m 0 (logInProof_3 η)) *
          (side * Real.log 2) +
        h * Fintype.card (Λ × Fin (m + 1)) * E := by
  have hSubringIdentityNeValuation : ∀ α : Λ × Fin (m + 1), MatrixInProof.wt (matrixInProof_106 m f α) η m 0 (logInProof_3 η) *
      ((if (α.2 : ℕ) = 0 then e₀ else side : ℕ) : ℝ) * Real.log 2 =
      (if m ≤ (α.2 : ℕ) + r then MatrixInProof.wt (matrixInProof_106 m f α) η m 0 (logInProof_3 η) * (side * Real.log 2) else 0) +
      (if 1 ≤ (α.2 : ℕ) ∧ (α.2 : ℕ) + r < m then
        MatrixInProof.wt (matrixInProof_106 m f α) η m 0 (logInProof_3 η) * (side * Real.log 2) else 0) := by
    intro α
    by_cases h0 : (α.2 : ℕ) = 0
    · have hd : ∀ k, artinLSeries_10 m f α k = 0 := fun k => by
        simp only [artinLSeries_10]
        have := hf α.1 k
        omega
      have hz : MatrixInProof.wt (matrixInProof_106 m f α) η m 0 (logInProof_3 η) = 0 := by
        unfold matrixInProof_106
        simp only [MatrixInProof.wt, MatrixInProof.matrixInProof_42, hd]
        simp
      rw [hz]
      simp
    · rw [if_neg h0]
      by_cases hk : m ≤ (α.2 : ℕ) + r
      · rw [if_pos hk, if_neg (by omega)]
        ring
      · rw [if_neg hk, if_pos (by omega)]
        ring
  have hK : ∑ α ∈ Finset.univ.filter (fun α : Λ × Fin (m + 1) => m ≤ (α.2 : ℕ) + r),
      MatrixInProof.wt (matrixInProof_106 m f α) η m 0 (logInProof_3 η) * (side * Real.log 2) =
      (∑ α : DerivationParCondition m r Λ, MatrixInProof.wt (MatrixInProof.matrixInProof_42 (artinLSeries_20 f α)) η m 0 (logInProof_3 η)) * (side * Real.log 2) := by
    rw [Finset.sum_mul, Finset.sum_subtype (p := fun α : Λ × Fin (m + 1) => m ≤ (α.2 : ℕ) + r) _
      (fun α => by simp)]
    rfl
  have hD : ∑ α ∈ Finset.univ.filter (fun α : Λ × Fin (m + 1) => 1 ≤ (α.2 : ℕ) ∧ (α.2 : ℕ) + r < m),
      MatrixInProof.wt (matrixInProof_106 m f α) η m 0 (logInProof_3 η) * (side * Real.log 2) =
      (∑ i : ArtinLSeriesCarrier m r Λ, MatrixInProof.wt (MatrixInProof.matrixInProof_42 (elimInProof_38 f (Sum.inr i))) η m 0 (logInProof_3 η)) * (side * Real.log 2) := by
    rw [Finset.sum_mul, Finset.sum_subtype (p := fun α : Λ × Fin (m + 1) => 1 ≤ (α.2 : ℕ) ∧ (α.2 : ℕ) + r < m) _
      (fun α => by simp)]
    rfl
  have hsum : ∑ α : Λ × Fin (m + 1), MatrixInProof.wt (matrixInProof_106 m f α) η m 0 (logInProof_3 η) *
      ((if (α.2 : ℕ) = 0 then e₀ else side : ℕ) : ℝ) * Real.log 2 =
      (∑ α : DerivationParCondition m r Λ, MatrixInProof.wt (MatrixInProof.matrixInProof_42 (artinLSeries_20 f α)) η m 0 (logInProof_3 η)) * (side * Real.log 2) +
      (∑ i : ArtinLSeriesCarrier m r Λ, MatrixInProof.wt (MatrixInProof.matrixInProof_42 (elimInProof_38 f (Sum.inr i))) η m 0 (logInProof_3 η)) * (side * Real.log 2) := by
    rw [Finset.sum_congr rfl (fun α _ => hSubringIdentityNeValuation α), Finset.sum_add_distrib, ← Finset.sum_filter,
      ← Finset.sum_filter, hK, hD]
  unfold matrixMatrix_3
  rw [hsum]
  ring

theorem cardBound_185 (m r : ℕ) (Λ : Type) [Fintype Λ] [DecidableEq Λ] :
    Fintype.card (DerivationParCondition m r Λ ⊕ ArtinLSeriesCarrier m r Λ) ≤ Fintype.card (Λ × Fin (m + 1)) := by
  refine Fintype.card_le_of_injective (Sum.elim Subtype.val Subtype.val) ?_
  rintro (⟨a, ha⟩ | ⟨a, ha⟩) (⟨b, hb⟩ | ⟨b, hb⟩) hab <;> simp only [Sum.elim_inl, Sum.elim_inr] at hab
  · subst hab
    rfl
  · subst hab
    omega
  · subst hab
    omega
  · subst hab
    rfl

theorem cardBound_158 {cp : ℝ} (hcp : 0 < cp) {m r : ℕ} (Λ : Type) [Fintype Λ] [DecidableEq Λ]
    (hm : cp * m ≤ 3 * r) (hr : r < m) :
    (Fintype.card (DerivationParCondition m r Λ ⊕ ArtinLSeriesCarrier m r Λ) : ℝ) ≤ 3 / cp * Fintype.card (DerivationParCondition m r Λ) := by
  have hL : (0 : ℝ) ≤ Fintype.card Λ := Nat.cast_nonneg _
  have h1 : (Fintype.card (DerivationParCondition m r Λ ⊕ ArtinLSeriesCarrier m r Λ) : ℝ) ≤ (m + 1) * Fintype.card Λ := by
    have h := cardBound_185 m r Λ
    simp only [Fintype.card_prod, Fintype.card_fin] at h
    have h' : (Fintype.card (DerivationParCondition m r Λ ⊕ ArtinLSeriesCarrier m r Λ) : ℝ) ≤ ((Fintype.card Λ * (m + 1) : ℕ) : ℝ) := by
      exact_mod_cast h
    push_cast at h'
    linarith
  have h2 : ((r : ℝ) + 1) * Fintype.card Λ ≤ Fintype.card (DerivationParCondition m r Λ) := by
    have hinj : Function.Injective (fun p : Λ × Fin (r + 1) =>
        (⟨(p.1, ⟨m - r + p.2, by have := p.2.isLt; omega⟩), by
          show m ≤ m - r + (p.2 : ℕ) + r
          omega⟩ : DerivationParCondition m r Λ)) := by
      intro p q h
      have h1 := congrArg (fun x : DerivationParCondition m r Λ => x.1.1) h
      have h2 := congrArg (fun x : DerivationParCondition m r Λ => (x.1.2 : ℕ)) h
      simp only at h1 h2
      exact Prod.ext h1 (Fin.ext (by omega))
    have h := Fintype.card_le_of_injective _ hinj
    simp only [Fintype.card_prod, Fintype.card_fin] at h
    have h' : ((Fintype.card Λ * (r + 1) : ℕ) : ℝ) ≤ Fintype.card (DerivationParCondition m r Λ) := by exact_mod_cast h
    push_cast at h'
    linarith
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hrm : (r : ℝ) < m := by exact_mod_cast hr
  have hByIdentity_212 : cp < 3 := by
    by_contra hc
    push_neg at hc
    have := mul_le_mul_of_nonneg_right hc hm0.le
    linarith
  have h3 : cp * ((m + 1) * Fintype.card Λ) ≤ 3 * ((r + 1) * Fintype.card Λ) := by
    have h4 : cp * (m + 1) ≤ 3 * (r + 1) := by linarith
    have := mul_le_mul_of_nonneg_right h4 hL
    linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hcp]
  have h5 := mul_le_mul_of_nonneg_right h1 hcp.le
  linarith

end ArtinLSeries.RampProfiles.SqrtRpowLeRpowOfExponentLeTheory
