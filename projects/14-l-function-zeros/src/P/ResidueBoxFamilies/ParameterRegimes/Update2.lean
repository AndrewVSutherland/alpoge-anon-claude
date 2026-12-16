module
public import P.ResidueBoxFamilies.RampProfiles.ArtinLSeriesCondition

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.FilterExpCondition
open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.BoxShearEstimates

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ] {m : ℕ}

def ArtinLSeriesCarrier_5 (m s : ℕ) (Λ : Type) : Type := {α : Λ × Fin (m + 1) // (α.2 : ℕ) ≠ s ∧ (α.2 : ℕ) ≠ s + 1}

def toFunInl_4 (m s : ℕ) (hs : s < m) (Λ : Type) [DecidableEq Λ] : InjectiveElimCondition Λ (ArtinLSeriesCarrier_5 m s Λ) (Λ × Fin (m + 1)) where
  toFun := fun x => match x with
    | Sum.inl (ℓ, i) => (ℓ, if i = 0 then ⟨s + 1, by omega⟩ else ⟨s, by omega⟩)
    | Sum.inr a => a.1
  invFun := fun α =>
    if h1 : (α.2 : ℕ) = s + 1 then Sum.inl (α.1, 0)
    else if h0 : (α.2 : ℕ) = s then Sum.inl (α.1, 1) else Sum.inr ⟨α, h0, h1⟩
  left_inv := by
    intro x
    rcases x with ⟨ℓ, i⟩ | ⟨α, h0, h1⟩
    · fin_cases i <;> simp
    · simp [h0, h1]
  right_inv := by
    intro α
    obtain ⟨ℓ, i⟩ := α
    by_cases h1 : (i : ℕ) = s + 1
    · simp only [h1, dite_true]
      simp [Fin.ext_iff, h1]
    · by_cases h0 : (i : ℕ) = s
      · simp [h1, h0, Fin.ext_iff]
      · simp [h1, h0]

def updateInProof_2 (e : ℕ → ℕ) (s : ℕ) : ℕ → ℕ :=
  Function.update (Function.update e (s + 1) (e (s + 1) + 1)) s (e s - 1)

theorem addIdentity_374 (s : ℕ) (hs : s < m) (ℓ : Λ) :
    (toFunInl_4 m s hs Λ).up ℓ = (ℓ, ⟨s + 1, by omega⟩) ∧ (toFunInl_4 m s hs Λ).lo ℓ = (ℓ, ⟨s, by omega⟩) := by
  constructor
  · first
      | rfl
      | simp [InjectiveElimCondition.up, toFunInl_4]
  · first
      | rfl
      | simp [InjectiveElimCondition.lo, toFunInl_4]

theorem matrixEqUpdate_4 (s : ℕ) (hs : s < m) {e : ℕ → ℕ} (he : 1 ≤ e s) :
    (toFunInl_4 m s hs Λ).SignIdentityWittVectorCondition 2 (artinLSeries_13 m e) ∧
      (toFunInl_4 m s hs Λ).matrixInProof_10 2 (artinLSeries_13 m e) = artinLSeries_13 m (updateInProof_2 e s) := by
  obtain ⟨k, hk⟩ : ∃ k, e s = k + 1 := ⟨e s - 1, by omega⟩
  refine ⟨⟨by norm_num, fun π => ?_⟩, ?_⟩
  · rw [(addIdentity_374 (Λ := Λ) s hs π).2]
    show 2 ∣ 2 ^ e s
    rw [hk, pow_succ]
    exact dvd_mul_left 2 _
  · funext α
    obtain ⟨ℓ, i⟩ := α
    have hsymm : (toFunInl_4 m s hs Λ).symm (ℓ, i) =
        if h1 : (i : ℕ) = s + 1 then Sum.inl (ℓ, 0)
        else if h0 : (i : ℕ) = s then Sum.inl (ℓ, 1) else Sum.inr ⟨(ℓ, i), h0, h1⟩ := rfl
    by_cases h1 : (i : ℕ) = s + 1
    · have hNeInProof : s + 1 ≠ s := by omega
      simp only [InjectiveElimCondition.matrixInProof_10, hsymm, h1, dite_true, artinLSeries_13, updateInProof_2, Function.update_apply, hNeInProof,
        if_false, if_true]
      rw [pow_succ, mul_comm]
    · by_cases h0 : (i : ℕ) = s
      · simp only [InjectiveElimCondition.matrixInProof_10, hsymm, h1, h0, dite_true, dite_false, artinLSeries_13, updateInProof_2,
          Function.update_apply, if_true]
        rw [hk, pow_succ, Nat.mul_div_cancel _ two_pos, Nat.add_sub_cancel]
        simp
      · simp only [InjectiveElimCondition.matrixInProof_10, hsymm, h1, h0, dite_false, artinLSeries_13, updateInProof_2, Function.update_apply,
          if_false]

theorem valMkMap (s : ℕ) (hs : s < m) (f : Λ → ℤ → ℕ) (ℓ : Λ) (k : ℤ) :
    let g : Λ × Fin (m + 1) → ℤ → ℕ := fun α k => f α.1 k + α.2 - m
    g ((toFunInl_4 m s hs Λ).lo ℓ) k ≤ g ((toFunInl_4 m s hs Λ).up ℓ) k ∧
      g ((toFunInl_4 m s hs Λ).up ℓ) k ≤ g ((toFunInl_4 m s hs Λ).lo ℓ) k + 1 := by
  intro g
  obtain ⟨hu, hl⟩ := addIdentity_374 (Λ := Λ) s hs ℓ
  simp only [g, hu, hl, Fin.val_mk]
  constructor <;> omega

end ArtinLSeries.FilterExpCondition
