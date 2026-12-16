module
public import P.ResidueBoxProfiles.ScaleIndicatorProfiles.LeTransPushNeg
public import P.WittLinearExtension.TeichmullerFibres.MatrixZMod
public import P.ResidueConePoints.ProfileSpans.SqrtBound

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.IndicatorProfiles.MeasurableSetNNRealTheory

open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction ArtinLSeries.ProjectiveLineCones ArtinLSeries.GaloisConjugateShifts ArtinLSeries.IndicatorProfiles

section Equivs

variable {R : Type*} [AddCommGroup R] {σ : Type*} [DecidableEq σ]

def toFunElim_13 (s : Finset σ) : (σ → R) × (σ → R) ≃ (σ ⊕ σ → R) where
  toFun q := Sum.elim (fun α => q.1 α + if α ∈ s then q.2 α else 0) q.2
  invFun f := (fun α => f (Sum.inl α) - if α ∈ s then f (Sum.inr α) else 0, fun α => f (Sum.inr α))
  left_inv q := by
    ext α <;> simp
  right_inv f := by
    ext (α | α) <;> simp

end Equivs

def zMod_69 {R : Type*} [CommRing R] (r : ℕ) (s : R) : (Fin (r + 1) → R) ≃ (Fin (r + 1) → R) where
  toFun x := aevalIdentity_6 s x
  invFun x := aevalIdentity_6 (-s) x
  left_inv x := by
    simp only [aevalIdentity_6, Matrix.mulVec_mulVec, matrixIdentity_46, neg_add_cancel, matrixEqOne_7, Matrix.one_mulVec]
  right_inv x := by
    simp only [aevalIdentity_6, Matrix.mulVec_mulVec, matrixIdentity_46, add_neg_cancel, matrixEqOne_7, Matrix.one_mulVec]

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D) {r n : ℕ}
  {Z : MixedSampleSpace → Fin (r + 1) → ZMod (p ^ n)}

section IsClosedIsOpenCondition

variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem coneIdentity_81 {A B : σ → ℕ → ℝ → ℝ≥0} (hA : ∀ α, ZeroFreeHalfPlane.MeasurableCondition n (A α))
    (hB : ∀ α, ZeroFreeHalfPlane.MeasurableCondition n (B α)) (hle : ∀ α j, ∀ μ ∈ windowRange p, A α j μ ≤ B α j μ)
    {X Y : MixedSampleSpace → σ → ZMod (p ^ n)} (hXY : IsUniformLocal fun ω => (X ω, Y ω)) :
    ZeroFreeHalfPlane.Cone.lNeCard S n A X ⊞₂ ZeroFreeHalfPlane.Cone.lNeCard S n B Y =
      ZeroFreeHalfPlane.Cone.lNeCard S n A (fun ω => X ω + Y ω) ⊞₂ ZeroFreeHalfPlane.Cone.lNeCard S n B Y := by
  have hC : ∀ α, ZeroFreeHalfPlane.MeasurableCondition n (Sum.elim A B α) := fun α => by
    cases α with
    | inl α => exact hA α
    | inr α => exact hB α
  have hU : ∀ s : Finset σ, IsUniformLocal fun ω => toFunElim_13 s (X ω, Y ω) := fun s =>
    hXY.comp (uniqueApplySymmApply (toFunElim_13 s))
  have key : ∀ s : Finset σ,
      ZeroFreeHalfPlane.Cone.lNeCard S n (Sum.elim A B) (fun ω => toFunElim_13 s (X ω, Y ω)) =
        ZeroFreeHalfPlane.Cone.lNeCard S n (Sum.elim A B) (fun ω => toFunElim_13 ∅ (X ω, Y ω)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => rfl
    | insert a s hasImpl ih =>
      rw [← ih]
      have hsh := ZeroFreeHalfPlane.Cone.updateIdentity S hC (α := Sum.inl a) (γ := Sum.inr a) Sum.inl_ne_inr 0
        (fun j μ hμ => by simpa using hle a j μ hμ) 1 1 (hU s)
      rw [← hsh]
      congr 1
      funext ω
      ext (b | b)
      · by_cases hb : b = a
        · subst hb
          simp [toFunElim_13, hasImpl]
        · simp [toFunElim_13, Function.update_apply, hb]
      · simp [toFunElim_13, Function.update_apply]
  have e0 := ZeroFreeHalfPlane.Cone.inlIdentity_7 S hC (hU ∅)
  have e1 := ZeroFreeHalfPlane.Cone.inlIdentity_7 S hC (hU Finset.univ)
  have pairIdentity : (fun ω α => toFunElim_13 (∅ : Finset σ) (X ω, Y ω) (Sum.inl α)) = X := by
    funext ω α
    simp [toFunElim_13]
  have f1 : (fun ω α => toFunElim_13 (Finset.univ : Finset σ) (X ω, Y ω) (Sum.inl α)) =
      fun ω => X ω + Y ω := by
    funext ω α
    simp [toFunElim_13]
  rw [pairIdentity] at e0
  rw [f1] at e1
  rw [key] at e1
  exact e0.symm.trans e1

end IsClosedIsOpenCondition

theorem coneRevIdentity_7 {t m : FinSignTypeAttributeData r} (ht : MeasurableConditionCondition n t) (hm : MeasurableConditionCondition n m)
    (hle : ∀ i j, ∀ μ ∈ windowRange p, t i j μ ≤ m i j μ) {Z₁ : MixedSampleSpace → Fin (r + 1) → ZMod (p ^ n)}
    (hGt_19 : IsUniformLocal fun ω => (Z ω, Z₁ ω)) (u : SpecAlgebraicClosureCarrier) :
    coneRev S n t Z u ⊞₂ coneRev S n m Z₁ u = coneRev S n t (fun ω => Z ω + Z₁ ω) u ⊞₂ coneRev S n m Z₁ u := by
  cases u with
  | none =>
    simp only [coneRev, coneRev_2]
    exact coneIdentity_81 S (A := t ∘ Fin.rev) (B := m ∘ Fin.rev) (fun i => ht (Fin.rev i))
      (fun i => hm (Fin.rev i)) (fun i j μ hμ => hle (Fin.rev i) j μ hμ) hGt_19
  | some v =>
    have hT : IsUniformLocal fun ω => (aevalIdentity_6 (v : ZMod (p ^ n)) (Z ω), aevalIdentity_6 (v : ZMod (p ^ n)) (Z₁ ω)) :=
      hGt_19.comp (uniqueApplySymmApply ((zMod_69 r (v : ZMod (p ^ n))).prodCongr (zMod_69 r (v : ZMod (p ^ n)))))
    have haddImpl : (fun ω => aevalIdentity_6 (v : ZMod (p ^ n)) (Z ω + Z₁ ω)) =
        fun ω => aevalIdentity_6 (v : ZMod (p ^ n)) (Z ω) + aevalIdentity_6 (v : ZMod (p ^ n)) (Z₁ ω) :=
      funext fun ω => Matrix.mulVec_add _ _ _
    simp only [coneRev, coneAevalIdentity]
    rw [haddImpl]
    exact coneIdentity_81 S ht hm hle hT

end ArtinLSeries.IndicatorProfiles.MeasurableSetNNRealTheory
