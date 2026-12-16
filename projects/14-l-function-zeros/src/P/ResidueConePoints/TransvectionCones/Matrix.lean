module
public import P.ResidueConePoints.TransvectionCones.TransvectionCone
public import P.ResidueConePoints.TransvectionCones.SubmoduleGtSpan

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl.EnvBoxTheory.EnvBoxTheory_2.InvValRightInvTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W}
variable {σ : Type} [Fintype σ] [DecidableEq σ]

def zMod_230 {N : ℕ} (x : (σ → ZMod N) × (σ → ZMod N)) : σ × Fin 2 → ZMod N :=
  fun q => if q.2 = 0 then x.1 q.1 else x.2 q.1

def zMod_204 (N : ℕ) : ((σ → ZMod N) × (σ → ZMod N)) ≃ (σ × Fin 2 → ZMod N) where
  toFun := zMod_230
  invFun f := (fun a => f (a, 0), fun a => f (a, 1))
  left_inv x := by
    obtain ⟨x, y⟩ := x
    simp [zMod_230]
  right_inv f := by
    funext q
    obtain ⟨a, i⟩ := q
    fin_cases i <;> simp [zMod_230]

theorem zModGt_93 {N : ℕ} [NeZero N] {F₁ F₂ : MixedSampleSpace → σ → ZMod N} (h : IsUniformLocal fun o => (F₁ o, F₂ o)) :
    IsUniformLocal fun o => zMod_230 (F₁ o, F₂ o) :=
  ExportDependsOnTheory.submoduleIndep h (zMod_204 N)

theorem coneIdentity_63 (S : PrimePowerFiltrationSystem D) {n : ℕ} {A : σ → ℕ → ℝ → ℝ≥0} (hA : ∀ α, MeasurableCondition n (A α))
    {F₁ F₂ : MixedSampleSpace → σ → ZMod (p ^ n)} (h : IsUniformLocal fun o => (F₁ o, F₂ o)) :
    Cone.lNeCard S n (fun x : σ × Fin 2 => A x.1) (fun o => zMod_230 (F₁ o, F₂ o)) =
      Cone.lNeCard S n A F₁ ⊞₂ Cone.lNeCard S n A F₂ := by
  have hG := zModGt_93 h
  obtain ⟨ℒ, coneInProof_45, hmem, -, -⟩ := S.matrixEqZero_5 (E := fun x o => zMod_230 (F₁ o, F₂ o) x) hG
  have hu : ∀ x : σ × Fin 2, spanRange S n (A x.1) (fun o => zMod_230 (F₁ o, F₂ o) x) ∈ ℒ :=
    fun x => hmem x _ (ZeroFreeHalfPlane.Cone.coneSpanRange S (hA x.1))
  rw [Cone.lNeCard, coneInProof_45.spanIdentity_15 hu, ZeroFreeHalfPlane.Cone.Order.spanIdentity_48 coneInProof_45 _ _ fun a _ i _ => hu (a, i), LevelLift.spanIdentity_6]
  simp [Cone.lNeCard, zMod_230]

def matrixInProof_748 (R : Type) [CommRing R] : (Matrix (Fin 2) (Fin 2) R)ˣ where
  val := !![1, 0; 1, 1]
  inv := !![1, 0; -1, 1]
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem coneIdentity_49 (S : PrimePowerFiltrationSystem D) {n : ℕ} {A : σ → ℕ → ℝ → ℝ≥0} (hA : ∀ α, MeasurableCondition n (A α))
    {F₁ F₂ : MixedSampleSpace → σ → ZMod (p ^ n)} (h : IsUniformLocal fun o => (F₁ o, F₂ o)) :
    Cone.lNeCard S n A F₁ ⊞₂ Cone.lNeCard S n A F₂ = Cone.lNeCard S n A F₁ ⊞₂ Cone.lNeCard S n A (fun o => F₁ o + F₂ o) := by
  have h' : IsUniformLocal fun o => (F₁ o, F₁ o + F₂ o) :=
    ExportDependsOnTheory.submoduleIndep h
      { toFun := fun x => (x.1, x.1 + x.2)
        invFun := fun x => (x.1, x.2 - x.1)
        left_inv := fun x => by simp
        right_inv := fun x => by simp }
  rw [← coneIdentity_63 S hA h, ← coneIdentity_63 S hA h',
    ← GaloisConjugateShifts.coneIdentity_30 S hA (matrixInProof_748 (ZMod (p ^ n))) (zModGt_93 h)]
  congr 1
  funext o x
  obtain ⟨a, i⟩ := x
  fin_cases i <;> simp [matrixInProof_748, zMod_230, Fin.sum_univ_two]

end ArtinLSeries.CutOutInWeightImpl.EnvBoxTheory.EnvBoxTheory_2.InvValRightInvTheory
