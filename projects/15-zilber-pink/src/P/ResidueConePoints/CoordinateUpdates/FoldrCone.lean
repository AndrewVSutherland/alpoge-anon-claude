module
public import P.ResidueConePoints.CoordinateUpdates.MatrixCard
public import P.ResidueConePoints.ProfileSpans.SqrtBound
public import P.ResidueConePoints.CoordinateUpdates.PowLeDist

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : ArithmeticProofFramework.PrimePowerModules.PrimePowerFiltrationSystem D) {n : ℕ}
  {σ : Type} [Fintype σ] [DecidableEq σ] (b : σ → ℕ → ℝ → ℝ≥0)

theorem updateOfNeHi'iEq {m : ℕ} (E : σ → MixedSampleSpace → ZMod m) {i j i' j' : σ} (hi'i : i' ≠ i) (hJDistinct_2 : i' ≠ j)
    (hNeInProof_10 : j' ≠ i) (s χ : ZMod m) :
    submoduleZMod_3 (submoduleZMod_3 E i' j' χ) i j s = submoduleZMod_3 (submoduleZMod_3 E i j s) i' j' χ := by
  funext α ω
  by_cases hα : α = i
  · subst hα
    simp [submoduleZMod_3, Function.update_of_ne hi'i.symm, Function.update_of_ne hJDistinct_2.symm, Function.update_of_ne hi'i]
  · by_cases hα' : α = i'
    · subst hα'
      simp [submoduleZMod_3, Function.update_of_ne hi'i, Function.update_of_ne hNeInProof_10]
    · simp [submoduleZMod_3, Function.update_of_ne hα, Function.update_of_ne hα']

theorem coneIdentity_41 (hb : ∀ α, MeasurableCondition n (b α)) {i' j' : σ} (hi'j' : i' ≠ j') (hbbImpl : b i' = b j')
    (χ : ZMod (p ^ n)) (E : σ → MixedSampleSpace → ZMod (p ^ n)) (hE : IsUniformLocal fun ω α => E α ω) :
    Cone.lNeCard S n b (fun ω α => submoduleZMod_3 E i' j' χ α ω) = Cone.lNeCard S n b (fun ω α => E α ω) := by
  have key := Cone.updateIdentity S hb hi'j' 0 (fun m μ _ => by simp [hbbImpl]) 1 χ hE
  convert key using 2
  funext ω α
  by_cases hα : α = i'
  · subst hα; simp [submoduleZMod_3]
  · simp [submoduleZMod_3, Function.update_of_ne hα]

theorem coneIdentity_37 (hb : ∀ α, MeasurableCondition n (b α)) {i j i' j' : σ} (hij : i ≠ j) (hi'i : i' ≠ i) (hJDistinct_2 : i' ≠ j) (hNeInProof_10 : j' ≠ i)
    (hJDistinct : j' ≠ j) (hi'j' : i' ≠ j') (hbbImpl : b i' = b j') (χ : ZMod (p ^ n)) (E : σ → MixedSampleSpace → ZMod (p ^ n))
    (hE : IsUniformLocal fun ω α => E α ω) :
    (IsUniformLocal fun ω α => submoduleZMod_3 E i' j' χ α ω) ∧
      Cone.lNeCard S n b (fun ω α => submoduleZMod_3 E i' j' χ α ω) = Cone.lNeCard S n b (fun ω α => E α ω) ∧
      ∀ s : ℤ, coneSubmoduleZMod S n b (submoduleZMod_3 E i' j' χ) i j s = coneSubmoduleZMod S n b E i j s := by
  refine ⟨zModToFunGt hi'j' hE χ, coneIdentity_41 S b hb hi'j' hbbImpl χ E hE, fun s => ?_⟩
  unfold coneSubmoduleZMod
  rw [updateOfNeHi'iEq E hi'i hJDistinct_2 hNeInProof_10]
  exact coneIdentity_41 S b hb hi'j' hbbImpl χ _ (zModToFunGt hij hE _)

theorem foldrCone (hb : ∀ α, MeasurableCondition n (b α)) {i j : σ} (hij : i ≠ j) (qs : List (σ × σ × ZMod (p ^ n)))
    (hoff : ∀ q ∈ qs, q.1 ≠ i ∧ q.1 ≠ j ∧ q.2.1 ≠ i ∧ q.2.1 ≠ j) (hbbImpl : ∀ q ∈ qs, b q.1 = b q.2.1)
    (hdisj : (qs.flatMap fun q => [q.1, q.2.1]).Nodup) (E : σ → MixedSampleSpace → ZMod (p ^ n))
    (hE : IsUniformLocal fun ω α => E α ω) :
    let E' := qs.foldr (fun q F => submoduleZMod_3 F q.1 q.2.1 q.2.2) E
    (IsUniformLocal fun ω α => E' α ω) ∧ Cone.lNeCard S n b (fun ω α => E' α ω) = Cone.lNeCard S n b (fun ω α => E α ω) ∧
      ∀ s : ℤ, coneSubmoduleZMod S n b E' i j s = coneSubmoduleZMod S n b E i j s := by
  dsimp only
  induction qs with
  | nil => exact ⟨hE, rfl, fun _ => rfl⟩
  | cons q qs ih =>
    rw [List.flatMap_cons] at hdisj
    have hq : q.1 ≠ q.2.1 := by
      have h1 := (List.nodup_append.1 hdisj).1
      simpa using h1
    obtain ⟨hU, hM, hL⟩ := ih (fun r hr => hoff r (List.mem_cons_of_mem q hr))
      (fun r hr => hbbImpl r (List.mem_cons_of_mem q hr)) (List.nodup_append.1 hdisj).2.1
    obtain ⟨h1, h2, h3, h4⟩ := hoff q (List.mem_cons_self ..)
    obtain ⟨hU', hM', hL'⟩ := coneIdentity_37 S b hb hij h1 h2 h3 h4 hq (hbbImpl q (List.mem_cons_self ..)) q.2.2 _ hU
    simp only [List.foldr_cons]
    exact ⟨hU', hM'.trans hM, fun s => (hL' s).trans (hL s)⟩

end ZeroFreeHalfPlane.Field
