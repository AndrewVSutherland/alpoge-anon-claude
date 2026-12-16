module
public import P.WittLinearExtension.TeichmullerWords.EvalEqZero
public import P.WittLinearExtension.ProjectiveLineCones.ConeRevIdentity2
public import P.WittLinearExtension.ProjectiveLineCones.ConeRevLeBound2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.ProjectiveLineCones
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction IsCompleteCAT0 BinaryForms

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D) {r n : ℕ}
  {Z : MixedSampleSpace → Fin (r + 1) → ZMod (p ^ n)}

def artinLSeries_21 (r : ℕ) (ω c : ℕ → ℝ → ℝ≥0) : FinSignTypeAttributeData r := fun i j => (r - (i : ℕ)) • ω j + c j

def coneToNNReal (p r : ℕ) [Fact p.Prime] (N : Finset (OnePoint (ZMod p))) (ω c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0)
    (j : ℕ) : ℝ :=
  ∫ μ in windowRange p, ∑ i : Fin (r + 1), ((ZeroFreeHalfPlane.Cone.toNNRealInProof_5 N ω j μ : ℝ) * matrixZMod r i +
    ∑ v ∈ N, ((c v j μ : ℝ) + r * (ω v j μ : ℝ) / 2)) ^ 2 ∂logMeasure p

theorem coneRevLeCone (hW : ZeroFreeHalfPlane.IooCondition) {Z : MixedSampleSpace → Fin (r + 1) → ZMod (p ^ 1)} (hZImpl : IsUniformLocal Z)
    {Δ : Type} {Z' : MixedSampleSpace → Δ} (indepInProof_43 : Indep Z Z') (N : Finset (OnePoint (ZMod p)))
    (ω c : OnePoint (ZMod p) → ℝ → ℝ≥0) (hω : ∀ v, IsBoundedWeight p (ω v)) (hc : ∀ v, IsBoundedWeight p (c v))
    (ℓ : OnePoint (ZMod p) → SpecAlgebraicClosureCarrier) (hℓ : ∀ v, (ℓ v).idealInclusion p = v) {y : OnePoint (ZMod p) → W.M.F}
    (hy : ∀ v ∈ N, IsFixedByStabilizer Z' (y v)) (s : OnePoint (ZMod p)) :
    radius (fibZMod p N (fun v => coneRev S 1 (artinLSeries_21 r (ZeroFreeHalfPlane.Cone.coneInProof_2 1 (ω v)) (ZeroFreeHalfPlane.Cone.coneInProof_2 1 (c v))) Z (ℓ v)
            ⊞₂ y v) s) ^ 2 ≤
      coneToNNReal p r N (fun v => ZeroFreeHalfPlane.Cone.coneInProof_2 1 (ω v)) (fun v => ZeroFreeHalfPlane.Cone.coneInProof_2 1 (c v)) 0 +
        radius (fibZMod p N y s) ^ 2 := by
  obtain ⟨ι, g, hg, hoff⟩ := IsDenseOnePointTheory.locEqSubmoduleZMod_3 hZImpl indepInProof_43
  have key := IsDenseOnePointTheory.coneRevLeBound S hW N ω c hω hc ι ℓ hℓ hoff
    (y := fun v => g • y v) (fun v hvImpl => (hy v hvImpl).smul g) s
  have hn : ∀ x : W.M.F, radius (g • x) ^ 2 = radius x ^ 2 := fun x => by
    rw [← matrixEqPow, ← matrixEqPow, matrixIdentity_11]
  have e1 : g • fibZMod p N (fun v => coneRev S 1 (artinLSeries_21 r (ZeroFreeHalfPlane.Cone.coneInProof_2 1 (ω v)) (ZeroFreeHalfPlane.Cone.coneInProof_2 1 (c v))) Z (ℓ v) ⊞₂
      y v) s = fibZMod p N (fun v => coneRev S 1 (IsDenseOnePointTheory.artinLSeries_15 r (ZeroFreeHalfPlane.Cone.coneInProof_2 1 (ω v))
        (ZeroFreeHalfPlane.Cone.coneInProof_2 1 (c v))) (submoduleZMod_53 ι r) (ℓ v) ⊞₂ g • y v) s := by
    rw [actSubmoduleGt]
    congr 1
    funext v
    rw [isometrySmulLipschitzWithEq, ← hg]
    exact congrArg (· ⊞₂ g • y v) (IsDenseOnePointTheory.coneRevIdentity_5 S hZImpl (hω v) (hc v) g (ℓ v))
  rw [← hn, e1, ← hn (fibZMod p N y s), actSubmoduleGt]
  exact key

end ArtinLSeries.ProjectiveLineCones
