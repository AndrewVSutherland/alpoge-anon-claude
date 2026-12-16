module

public import P.ResidueConePoints.ProfileSpans.SqrtBound
public import P.GaloisPrimeEstimates.ModulusChanges.MulEqAdd

@[expose] public section

noncomputable section
open scoped BigOperators NNReal
namespace ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.BijectiveIffHasInverseBijectiveTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction ZeroFreeHalfPlane

def fieldIdentity {κ T : Type} [DecidableEq κ] {m : ℕ} (k : κ) (X : MixedSampleSpace → κ × T → ZMod m) : MixedSampleSpace → κ × T → ZMod m :=
  fun ω α => if α.1 = k then X ω α else X ω α - X ω (k, α.2)

def submoduleZMod_106 {κ T : Type} [DecidableEq κ] [DecidableEq T] {m : ℕ} (k : κ) (s : Finset (κ × T))
    (X : MixedSampleSpace → κ × T → ZMod m) : MixedSampleSpace → κ × T → ZMod m :=
  fun ω α => if α ∈ s then X ω α - X ω (k, α.2) else X ω α

theorem zModGtUpdate {σ : Type} [DecidableEq σ] {m : ℕ} {α γ : σ} (h : γ ≠ α) :
    Function.Bijective fun v : σ → ZMod m => Function.update v α (v α - v γ) := by
  refine Function.bijective_iff_has_inverse.2 ⟨fun v => Function.update v α (v α + v γ), fun v => ?_, fun v => ?_⟩
  · funext β
    by_cases hβ : β = α
    · subst hβ
      simp [Function.update_of_ne h]
    · simp [Function.update_of_ne hβ]
  · funext β
    by_cases hβ : β = α
    · subst hβ
      simp [Function.update_of_ne h]
    · simp [Function.update_of_ne hβ]

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D) {n : ℕ}

theorem submoduleZModEqCone [NeZero (p ^ n)] {κ T : Type} [Fintype κ] [DecidableEq κ] [Fintype T] [DecidableEq T]
    (k : κ) {X : MixedSampleSpace → κ × T → ZMod (p ^ n)} (hX : IsUniformLocal X) {A : κ × T → ℕ → ℝ → ℝ≥0}
    (hA : ∀ α, MeasurableCondition n (A α)) (hle : ∀ i τ m, ∀ μ ∈ windowRange p, A (i, τ) m μ ≤ A (k, τ) m μ)
    (s : Finset (κ × T)) (hs : ∀ α ∈ s, α.1 ≠ k) :
    IsUniformLocal (submoduleZMod_106 k s X) ∧ ZeroFreeHalfPlane.Cone.lNeCard S n A (submoduleZMod_106 k s X) = ZeroFreeHalfPlane.Cone.lNeCard S n A X := by
  induction s using Finset.induction_on with
  | empty =>
    have h0 : submoduleZMod_106 k (∅ : Finset (κ × T)) X = X := by
      funext ω α
      simp [submoduleZMod_106]
    rw [h0]
    exact ⟨hX, rfl⟩
  | insert α s hAddIdentity_19 ih =>
    have hIsIntegralEqPolynomial_3 : α.1 ≠ k := hs α (Finset.mem_insert_self α s)
    obtain ⟨hU, hM⟩ := ih fun β hβ => hs β (Finset.mem_insert_of_mem hβ)
    have hMemInsertSelfIdentity : ((k, α.2) : κ × T) ≠ α := fun h => hIsIntegralEqPolynomial_3 (by rw [← h])
    have hγs : ((k, α.2) : κ × T) ∉ s := fun h => hs _ (Finset.mem_insert_of_mem h) rfl
    have hupd : submoduleZMod_106 k (insert α s) X = fun ω => Function.update (submoduleZMod_106 k s X ω) α
        ((((1 : (ZMod (p ^ n))ˣ) : ZMod (p ^ n))) * submoduleZMod_106 k s X ω α +
          (p : ZMod (p ^ n)) ^ (((0 : Fin 2) : ℕ)) * (-1) * submoduleZMod_106 k s X ω (k, α.2)) := by
      funext ω β
      by_cases hβ : β = α
      · subst hβ
        simp [submoduleZMod_106, hAddIdentity_19, hγs, sub_eq_add_neg]
      · rw [Function.update_of_ne hβ]
        simp [submoduleZMod_106, Finset.mem_insert, hβ]
    have hcomp : submoduleZMod_106 k (insert α s) X =
        (fun v : κ × T → ZMod (p ^ n) => Function.update v α (v α - v (k, α.2))) ∘ submoduleZMod_106 k s X := by
      rw [hupd]
      funext ω β
      simp [sub_eq_add_neg]
    refine ⟨?_, ?_⟩
    · rw [hcomp]
      exact ZeroFreeHalfPlane.Field.ModModOfDvdValNatCastTheory.equivOfBijective_2 hU (zModGtUpdate hMemInsertSelfIdentity)
    · rw [hupd, ZeroFreeHalfPlane.Cone.updateIdentity S hA hMemInsertSelfIdentity.symm 0 (fun m μ hμ => by simpa using hle α.1 α.2 m μ hμ) 1 (-1) hU]
      exact hM

theorem fieldIdentityEqCone [NeZero (p ^ n)] {κ T : Type} [Fintype κ] [DecidableEq κ] [Fintype T] [DecidableEq T]
    (k : κ) {X : MixedSampleSpace → κ × T → ZMod (p ^ n)} (hX : IsUniformLocal X) {A : κ × T → ℕ → ℝ → ℝ≥0}
    (hA : ∀ α, MeasurableCondition n (A α)) (hle : ∀ i τ m, ∀ μ ∈ windowRange p, A (i, τ) m μ ≤ A (k, τ) m μ) :
    IsUniformLocal (fieldIdentity k X) ∧ ZeroFreeHalfPlane.Cone.lNeCard S n A (fieldIdentity k X) = ZeroFreeHalfPlane.Cone.lNeCard S n A X := by
  have h : fieldIdentity k X = submoduleZMod_106 k (Finset.univ.filter fun α : κ × T => α.1 ≠ k) X := by
    funext ω α
    by_cases hα : α.1 = k <;> simp [fieldIdentity, submoduleZMod_106, hα]
  rw [h]
  exact submoduleZModEqCone S k hX hA hle _ fun α hα => (Finset.mem_filter.1 hα).2

end ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.BijectiveIffHasInverseBijectiveTheory
