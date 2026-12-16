module

public import P.ResidueConePoints.CoordinateUpdates.MatrixCard
public import P.ResidueConePoints.ProfileSpans.SqrtBound
public import P.GaloisReductionEstimates.RationalBoxSums.InsertIdentity
public import P.PrimeDigitModels.StableGLModPrimePower.CardMapLeOfEqGt
public import P.Framework.PrimePowerFiltrations.EquivariantRules.TacticTraceDivisibilityY
public import P.GaloisReductionEstimates.EquivariantFamilies.MatrixDerivationCondition
public import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.Setoid
public import P.Framework.SubmoduleSystems.CAT0Geometry.BoxMatrixIdentityEq

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroFreeHalfPlane.MeasurableIndicatorConstIffMemMapTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction BinaryForms

def zMod_26 {σ : Type} [DecidableEq σ] {m : ℕ} (i j : σ) (hij : i ≠ j) (s : ZMod m) :
    (σ → ZMod m) ≃ (σ → ZMod m) where
  toFun f := Function.update f i (f i + s * f j)
  invFun f := Function.update f i (f i - s * f j)
  left_inv f := by
    funext α
    by_cases h : α = i
    · subst h; simp [Function.update, hij.symm]
    · simp [Function.update, h]
  right_inv f := by
    funext α
    by_cases h : α = i
    · subst h; simp [Function.update, hij.symm]
    · simp [Function.update, h]

theorem zModIdentity_155 {σ : Type} [DecidableEq σ] {m : ℕ} (E : σ → MixedSampleSpace → ZMod m) {i j : σ} (hij : i ≠ j)
    (s : ZMod m) : (fun ω α => submoduleZMod_3 E i j s α ω) = fun ω => zMod_26 i j hij s fun α => E α ω := by
  funext ω α
  by_cases hα : α = i
  · subst hα; simp [submoduleZMod_3, zMod_26, Function.update]
  · simp [submoduleZMod_3, zMod_26, Function.update, hα]

theorem updateGt {σ : Type} [Fintype σ] [DecidableEq σ] {m : ℕ} [NeZero m] {E : σ → MixedSampleSpace → ZMod m}
    (hE : IsUniformLocal fun ω α => E α ω) {i j : σ} (hij : i ≠ j) (s : ZMod m) :
    IsUniformLocal fun ω α => submoduleZMod_3 E i j s α ω := by
  rw [zModIdentity_155 E hij s]
  exact ExportDependsOnTheory.submoduleIndep hE (zMod_26 i j hij s)

theorem zModGt_48 {σ : Type} [DecidableEq σ] {m : ℕ} (E : σ → MixedSampleSpace → ZMod m) {i j : σ} (hij : i ≠ j)
    (s : ZMod m) : IsDeterminedBy (fun ω α => submoduleZMod_3 E i j s α ω) (fun ω α => E α ω) := by
  rw [zModIdentity_155 E hij s]
  exact ExportDependsOnTheory.dependsOnGt (fun ω α => E α ω) (zMod_26 i j hij s)

theorem updateEq {K : Type} [Field K] {W : GaussianGeometry K} {Γ Δ : Type} {Z : MixedSampleSpace → Γ} {Z' : MixedSampleSpace → Δ}
    (h : IsDeterminedBy Z Z') (h' : IsDeterminedBy Z' Z) : entropyFiltration W Z = entropyFiltration W Z' := leAntisymmSetoidBoundEq h h'

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : ArithmeticProofFramework.PrimePowerModules.PrimePowerFiltrationSystem D)

open Classical in
theorem insertIdentity_7 (N : Finset (OnePoint (ZMod p))) {v : OnePoint (ZMod p)} (hvImpl : v ∉ N)
    (z : OnePoint (ZMod p) → W.M.F) {Γ₁ Γ Θ : Type} [Fintype Γ] {T : MixedSampleSpace → Γ₁} {R : MixedSampleSpace → Γ} {Z₀ : MixedSampleSpace → Θ}
    (hT : Loc T) (aevalInProof_82 : IsUniformLocal R) (hi : Indep Z₀ R) (hfix : ∀ w ∈ N, IsFixedByStabilizer Z₀ (z w)) (updateInProof_20 : IsDeterminedBy T Z₀) (t : ℝ≥0)
    (r : OnePoint (ZMod p)) :
    radius (fibZMod p (insert v N) (Function.update z v (t • entropyFiltration W (pairVariables T R))) r) ^ 2 =
      radius (fibZMod p (insert v N) (Function.update z v (t • entropyFiltration W T)) r) ^ 2 + (t : ℝ) ^ 2 * H R := by
  have hTR : Indep T R := hi.mono updateInProof_20 (ExportDependsOnTheory.submoduleInjectiveSubmodule R)
  have hF : t • entropyFiltration W (pairVariables T R) = t • entropyFiltration W T ⊞₂ t • entropyFiltration W R := by
    rw [(entropyFiltration_pair_and_orthogonal_of_indep hTR).1, ZeroSmulMetricSpaceTheory.boxIdentity]
  rw [hF]
  let ρ := onePointEmbedding (K := PrimeFieldClosure p) p
  have hlift : ∀ u : W.M.F, (fun w => Function.update (Function.extend ρ z 0) (ρ v) u (ρ w)) =
      Function.update z v u := by
    intro u; funext w
    by_cases hw : w = v
    · subst hw; simp
    · rw [Function.update_of_ne hw, Function.update_of_ne (fun h => hw (ρ.injective h)),
        ρ.injective.extend_apply]
  have hconv : ∀ u : W.M.F, fibZMod p (insert v N) (Function.update z v u) r =
      frobeniusLimit p (insert (ρ v) (Finset.map ρ N)) (Function.update (Function.extend ρ z 0) (ρ v) u) (ρ r) := by
    intro u
    rw [← Finset.map_insert, PrimePowerModules.InftyIsDenseTheory.memMapLeftInverseInvFunGt, hlift u]
  rw [hconv, hconv]
  have hw : ρ v ∉ Finset.map ρ N := by
    rw [Finset.mem_map' ρ]; exact hvImpl
  have hCastToBlocks : ∀ w ∈ Finset.map ρ N, IsFixedByStabilizer Z₀ (Function.extend ρ z 0 w) := by
    intro w hw'
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hw'
    rw [ρ.injective.extend_apply]
    exact hfix a ha
  exact insertIdentity_2 p (Finset.map ρ N) (Function.extend ρ z 0) hw hT aevalInProof_82 hi hCastToBlocks updateInProof_20 t (ρ r)

section OnePointZModCondition
variable {n : ℕ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁)
  (b : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0)

theorem submoduleMatrixGtInr (hb : ∀ α, MeasurableCondition n (b α)) {E : Option (σ₀ ⊕ σ₁) → MixedSampleSpace → ZMod (p ^ n)}
    (hE : IsUniformLocal fun ω α => E α ω) (s : ℤ) :
    IsFixedByStabilizer (fun ω α => E α ω) (coneSubmoduleZMod S n b E none (some (.inr j)) s) := by
  have hNeInProof : (none : Option (σ₀ ⊕ σ₁)) ≠ some (.inr j) := (Option.some_ne_none _).symm
  exact (Cone.submoduleMatrix_15 S hb (updateGt hE hNeInProof _)).mono (zModGt_48 E hNeInProof _)

theorem submoduleMatrixOnePoint_2 (hb : ∀ α, MeasurableCondition n (b α)) {E : Option (σ₀ ⊕ σ₁) → MixedSampleSpace → ZMod (p ^ n)}
    (hE : IsUniformLocal fun ω α => E α ω) {Θ : Type} {Z₀ : MixedSampleSpace → Θ} (hEZ : IsDeterminedBy (fun ω α => E α ω) Z₀)
    (w : OnePoint (ZMod p)) : IsFixedByStabilizer Z₀ (onePoint_5 (coneSubmoduleZMod S n b E none (some (.inr j))) w) := by
  induction w using OnePoint.rec with
  | infty => simp only [onePoint_5]; rw [OnePoint.elim_infty]; exact MvPolynomialReflMoveIntegerCases.submoduleMatrix_12 Z₀
  | coe a =>
    simp only [onePoint_5]
    exact (submoduleMatrixGtInr S j b hb hE _).mono hEZ

open Classical in
theorem insertIdentity_3 (N : Finset (OnePoint (ZMod p))) {v : OnePoint (ZMod p)} (hvImpl : v ∉ N)
    (hb : ∀ α, MeasurableCondition n (b α)) {E : Option (σ₀ ⊕ σ₁) → MixedSampleSpace → ZMod (p ^ n)} (hE : IsUniformLocal fun ω α => E α ω)
    {Γ₁ Γ Θ : Type} [Fintype Γ] {T : MixedSampleSpace → Γ₁} {R : MixedSampleSpace → Γ} {Z₀ : MixedSampleSpace → Θ} (hT : Loc T) (aevalInProof_82 : IsUniformLocal R)
    (hi : Indep Z₀ R) (hEZ : IsDeterminedBy (fun ω α => E α ω) Z₀) (updateInProof_20 : IsDeterminedBy T Z₀) (t : ℝ≥0) (r : OnePoint (ZMod p)) :
    radius (fibZMod p (insert v N) (Function.update (onePoint_5 (coneSubmoduleZMod S n b E none (some (.inr j)))) v
            (t • entropyFiltration W (pairVariables T R))) r) ^ 2 =
      radius (fibZMod p (insert v N) (Function.update (onePoint_5 (coneSubmoduleZMod S n b E none (some (.inr j)))) v
        (t • entropyFiltration W T)) r) ^ 2 + (t : ℝ) ^ 2 * H R :=
  insertIdentity_7 N hvImpl _ hT aevalInProof_82 hi (fun w _ => submoduleMatrixOnePoint_2 S j b hb hE hEZ w) updateInProof_20 t r

end OnePointZModCondition

end ZeroFreeHalfPlane.MeasurableIndicatorConstIffMemMapTheory
