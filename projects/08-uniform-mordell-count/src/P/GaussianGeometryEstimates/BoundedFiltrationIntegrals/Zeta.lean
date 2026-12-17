module

public import P.ResidueGeometry.ResidueApproximation.ZModInr
import P.Framework.PrimePowerFiltrations.EquivariantRules.MoveMulUnionComm

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace ArithmeticProofFramework.Ultralimits.NatCastModDivLtOfLtMulTheory
open RadialMetricAction ResidueGeometry

section Weights
variable {n : ℕ} {σ : Type}
def topLevelWeight (n : ℕ) (t : σ → ℝ≥0) : σ × Fin n → ℝ≥0 := fun q => top n (t q.1) q.2

theorem topEqLast (t : ℝ≥0) (j : Fin (n + 1)) : top (n + 1) t j = if j = Fin.last n then t else 0 := by
  simp [top, Fin.ext_iff]
theorem szpiroCountIdentity (s t : σ → ℝ≥0) : topLevelWeight n (s + t) = topLevelWeight n s + topLevelWeight n t := by
  funext q
  simp only [topLevelWeight, top, Pi.add_apply]
  split_ifs <;> simp
theorem topLeOne : ∑ j, top n 1 j ≤ 1 := by
  cases n <;> simp [topEqLast]
theorem topEqMul (κ : ℝ) : eNNRealLeMetric n κ (top n 1) = n * κ := by
  cases n <;> simp [eNNRealLeMetric, topEqLast, apply_ite NNReal.toReal]
theorem szpiroCountEqSum [Fintype σ] [DecidableEq σ] (κ : ℝ) (s t : σ → ℝ≥0) :
    ∑ x, ∑ y, (topLevelWeight n s x : ℝ) * cardEqT σ n κ x y * topLevelWeight n t y = (∑ α, (s α : ℝ) * t α) * (n * κ) := by
  cases n with
  | zero => simp
  | succ n =>
    simp only [Fintype.sum_prod_type, topLevelWeight, topEqLast, apply_ite NNReal.toReal, cardEqT, Finset.sum_mul]
    refine Finset.sum_congr rfl fun α _ => ?_
    simp
    ring
end Weights

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGaussianGeometry p} {n : ℕ} {ζ : BotStepLinesCases W n} {κ κ₁ : ℝ} {l : ℝ≥0}
def zeta (ζ : BotStepLinesCases W n) (E : MixedSampleSpace → ZMod (p ^ n)) : W.M.F := ζ (fun _ : Unit => E) fun q => top n 1 q.2

omit [NeZero p] in
theorem lab_7 (c : ℝ≥0) {Δ : Type} {Z : MixedSampleSpace → Δ} (h : Loc Z) : SubmoduleMatrixCombCondition W Z (lab W c Z) :=
  ⟨(topBot_7 _).stepBoundInProof c fun t => FiniteMassSubmoduleSystem.sMembership_3 (.gen ⟨_, t, setoidKer h, rfl⟩),
    fun g hg => by rw [labEqZIdentity W g c h, hg]⟩
omit [NeZero p] in
theorem topBot_9 {Δ : Type} (Z : MixedSampleSpace → Δ) : SubmoduleMatrixCombCondition W Z 0 := ⟨(topBot_7 _).stepEqBot, fun g _ => valueEqZero_4 g⟩

variable (h : SubmoduleZModSmulOnePointData ζ κ κ₁ l)
include h

section Family
variable {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → MixedSampleSpace → ZMod (p ^ n)} (hE : IsUniformLocal fun ω α => E α ω)
include hE
theorem valueEqZero_87 : ζ E 0 = 0 := by
  rw [← RadialMetricAction.valueEqZero_3 (ζ E 0), ← h.smul E 0 0 hE, _root_.smul_zero]
theorem matrixEqSum_12 (s t : σ → ℝ≥0) :
    RadialMetricAction.conePairing (ζ E (topLevelWeight n s)) (ζ E (topLevelWeight n t)) = (∑ α, (s α : ℝ) * t α) * (n * κ) := by
  rw [h.gram E _ _ hE, szpiroCountEqSum]
theorem matrixIdentity_173 (a b c : σ × Fin n → ℝ≥0) :
    RadialMetricAction.conePairing (ζ E a) (ζ E (b + c)) = RadialMetricAction.conePairing (ζ E a) (ζ E b) + RadialMetricAction.conePairing (ζ E a) (ζ E c) := by
  simp only [h.gram E _ _ hE, Pi.add_apply, NNReal.coe_add, mul_add, Finset.sum_add_distrib]
theorem szpiroCountEqZeta (α : σ) : ζ E (topLevelWeight n (Pi.single α 1)) = zeta ζ (E α) := by
  rw [h.sub E ⟨fun _ : Unit => α, fun _ _ _ => rfl⟩ _ hE fun q hq => ?_]
  · exact congrArg (ζ _) (funext fun q => congrArg (top n · q.2) (Pi.single_eq_same α 1))
  · have : q.1 ≠ α := fun e => hq ⟨(), e.symm⟩
    simp [topLevelWeight, top, this]

variable {Δ : Type} {Z : MixedSampleSpace → Δ} (hi : Indep (fun ω α => E α ω) Z) {y y' : W.M.F}
include hi
theorem matrixIdentity_287 (hy : SubmoduleMatrixCombCondition W Z y) (hy' : SubmoduleMatrixCombCondition W Z y') (a b : σ × Fin n → ℝ≥0) :
    RadialMetricAction.conePairing (ζ E a ⊞₂ y) (ζ E b ⊞₂ y') = RadialMetricAction.conePairing (ζ E a) (ζ E b) + RadialMetricAction.conePairing y y' := by
  have norm : ∀ a {y}, SubmoduleMatrixCombCondition W Z y → RadialMetricAction.radius (ζ E a ⊞₂ y) ^ 2 = RadialMetricAction.radius (ζ E a) ^ 2 + RadialMetricAction.radius y ^ 2 := by
    intro a y hy
    have := h.prod E Z a 0 y 0 hE hi hy (topBot_9 Z)
    rwa [valueEqZero_87 h hE, boxEqTop] at this
  rw [RadialMetricAction.conePairing, RadialMetricAction.conePairing, RadialMetricAction.conePairing, norm a hy, norm b hy', h.prod E Z a b y y' hE hi hy hy']
  ring
theorem addIdentity_278 (hy : SubmoduleMatrixCombCondition W Z y) (a b : σ × Fin n → ℝ≥0) : ζ E a ⊞₂ y ⊞₂ ζ E b = ζ E (a + b) ⊞₂ y := by
  have left := fun a => matrixIdentity_287 h hE hi hy hy a
  have right := fun a b => matrixIdentity_287 h hE hi hy (topBot_9 Z) a b
  simp only [boxEqTop, matrixEqZero, add_zero] at right
  have add := matrixIdentity_173 h hE (a + b) a b
  have sq : RadialMetricAction.radius (ζ E a ⊞₂ y ⊞₂ ζ E b) ^ 2 = RadialMetricAction.radius (ζ E (a + b) ⊞₂ y) ^ 2 := by
    rw [powEqMatrix, ← matrixEqPow, ← matrixEqPow (_ ⊞₂ y), left, left, right, matrixEqPow (ζ E (a + b)), h.add E a b hE,
      powEqMatrix, matrixEqPow]
    ring
  refine (wIdentity ((sq_le_sq₀ (valueNonneg _) (valueNonneg _)).1 sq.ge) (le_of_eq ?_)).symm
  rw [sq, ← matrixEqPow, left, left, right, add]
  ring
end Family

section One
variable {E : MixedSampleSpace → ZMod (p ^ n)} (hE : IsUniformLocal E)
include hE
theorem zetaEqMul : RadialMetricAction.radius (zeta ζ E) ^ 2 = n * κ := by
  simpa [matrixEqPow] using! matrixEqSum_12 h (E := fun _ : Unit => E) (singleSumEqSingleGt hE) 1 1
theorem zetaEqMul_2 : RadialMetricAction.radius (zeta ζ E) = √(n * κ) := by
  rw [← zetaEqMul h hE, Real.sqrt_sq (valueNonneg _)]
theorem zetaIdentity (g : subgroupEquiv) : g • zeta ζ E = zeta ζ (moveVar g E) := h.zMod_5 _ _ g (singleSumEqSingleGt hE)
theorem zetaInProof_3 {Δ : Type} {Z : MixedSampleSpace → Δ} (hZImpl : IsDeterminedBy E Z) : SubmoduleMatrixCombCondition W Z (zeta ζ E) :=
  ⟨h.yMembership _ _ (singleSumEqSingleGt hE), IsFixedByStabilizer.mono (fun g hg => by rw [zetaIdentity h hE, hg]) hZImpl⟩
theorem zetaIdentity_3 {Δ : Type} {Z : MixedSampleSpace → Δ} (hi : Indep E Z) (f : Δ → ZMod (p ^ n)) :
    zeta ζ (fun ω => E ω + f (Z ω)) ⊞₂ lab W l Z = zeta ζ E ⊞₂ lab W l Z := h.submoduleZMod_22 E Z f _ hE hi topLeOne
theorem distLeMul_36 {E' : MixedSampleSpace → ZMod (p ^ n)} (hEImpl : IsUniformLocal E') :
    dist (zeta ζ E) (zeta ζ E') ≤ 4 * l * √(H fun ω => E ω - E' ω) := by
  refine (h.mod E E' _ hE hEImpl).trans ?_
  have : ((∑ j, top n 1 j : ℝ≥0) : ℝ) ≤ 1 := by exact_mod_cast topLeOne
  gcongr
  exact mul_le_of_le_one_right l.2 this
theorem matrixEqMul_31 {Δ : Type} {Z : MixedSampleSpace → Δ} (hi : Indep E Z) (c : ℝ≥0) :
    RadialMetricAction.conePairing (zeta ζ E) (lab W c (pairVariables E Z)) = c * (n * κ₁) := by
  have := h.submoduleZMod_45 E Z (fun q => top n 1 q.2) hE hi
  rw [lab, one_smul, topEqMul] at this
  rw [lab, matrixIdentity_2, ← this]
  rfl
end One

section Two
theorem zetaEqSzpiroCount {E : Fin 2 → MixedSampleSpace → ZMod (p ^ n)} (hE : IsUniformLocal fun ω α => E α ω) :
    zeta ζ (E 0) ⊞₂ zeta ζ (E 1) = ζ E (topLevelWeight n 1) := by
  rw [← szpiroCountEqZeta h hE, ← szpiroCountEqZeta h hE, ← h.add E _ _ hE, ← szpiroCountIdentity]
  congr 2
  funext α
  fin_cases α <;> simp
theorem zetaIdentity_2 {A B : MixedSampleSpace → ZMod (p ^ n)} (hu : IsUniformLocal (pairVariables A B)) :
    zeta ζ (fun ω => A ω + B ω) ⊞₂ zeta ζ B = zeta ζ A ⊞₂ zeta ζ B := by
  have h₁ : IsUniformLocal fun ω α => ![A, B] α ω := coordGt_2.2 hu
  have h₂ : IsUniformLocal fun ω α => ![fun ω => A ω + B ω, B] α ω := coordGt_2.2 (addGt_2 hu)
  refine (zetaEqSzpiroCount h h₂).trans (Eq.trans ?_ (zetaEqSzpiroCount h h₁).symm)
  rw [← h.mvPolynomialDvdAeval ![A, B] (topLevelWeight n 1) 0 1 1 1 zero_ne_one isUnit_one h₁ fun _ => le_rfl]
  congr 1
  funext α
  fin_cases α <;> simp
end Two

end ArithmeticProofFramework.Ultralimits.NatCastModDivLtOfLtMulTheory
