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
  simp only [top, Fin.ext_iff, Fin.val_last, Nat.add_right_cancel_iff]
theorem szpiroCountIdentity (s t : σ → ℝ≥0) : topLevelWeight n (s + t) = topLevelWeight n s + topLevelWeight n t := by
  funext q
  simp only [topLevelWeight, top, Pi.add_apply]
  split_ifs <;> simp
theorem topLeOne : ∑ j, top n 1 j ≤ 1 := by
  cases n with
  | zero => simp
  | succ n => simp [topEqLast]
theorem topEqMul (κ : ℝ) : eNNRealLeMetric n κ (top n 1) = n * κ := by
  cases n with
  | zero => simp [eNNRealLeMetric]
  | succ n => simp [eNNRealLeMetric, topEqLast, apply_ite (fun x : ℝ≥0 => (x : ℝ)), ite_mul]
theorem szpiroCountEqSum [Fintype σ] [DecidableEq σ] (κ : ℝ) (s t : σ → ℝ≥0) :
    ∑ x, ∑ y, (topLevelWeight n s x : ℝ) * cardEqT σ n κ x y * topLevelWeight n t y = (∑ α, (s α : ℝ) * t α) * (n * κ) := by
  cases n with
  | zero => simp
  | succ n =>
    simp only [Fintype.sum_prod_type, topLevelWeight, topEqLast, cardEqT, apply_ite (fun x : ℝ≥0 => (x : ℝ)), NNReal.coe_zero,
      ite_mul, mul_ite, zero_mul, mul_zero, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      Fin.val_last, min_self, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by
      push_cast
      ring
end Weights

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGaussianGeometry p} {n : ℕ} {ζ : BotStepLinesCases W n} {κ κ₁ : ℝ} {l : ℝ≥0}
def zeta (ζ : BotStepLinesCases W n) (E : MixedSampleSpace → ZMod (p ^ n)) : W.M.F := ζ (fun _ : Unit => E) fun q => top n 1 q.2

omit [NeZero p] in
private theorem closureIffIsAlgebraic {U : W.M.Sub Unit} (hU : U ∈ W.stepSubspaces) : U ∈ W.M.genClosure W.stepSubspaces Unit :=
  fun _ hε => ⟨U, SubmoduleSystem.GeneratedBy.gen hU, by rwa [RealValuedLattice.valueEqZero_30]⟩
omit [NeZero p] in
private theorem subMembershipNeZero_2 : StepSubCondition W (0 : W.M.F) := fun t => by
  rw [L2Filtration.stepEqBot]
  split_ifs
  · exact closureIffIsAlgebraic W.subMembership_2
  · exact closureIffIsAlgebraic W.subMembership_3
omit [NeZero p] in
theorem lab_7 (c : ℝ≥0) {Δ : Type} {Z : MixedSampleSpace → Δ} (h : Loc Z) : SubmoduleMatrixCombCondition W Z (lab W c Z) := by
  refine ⟨fun t => ?_, fun g hg => ?_⟩
  · by_cases hc : c = 0
    · subst hc
      rw [lab, RadialMetricAction.zero_smul']
      exact subMembershipNeZero_2 t
    · rw [lab, L2Filtration.stepBoundInProof hc]
      exact closureIffIsAlgebraic ⟨_, _, setoidKer h, rfl⟩
  · rw [lab, sMulCommClassGe, ← entropyFiltration, locIdentity g h, hg]
omit [NeZero p] in
theorem topBot_9 {Δ : Type} (Z : MixedSampleSpace → Δ) : SubmoduleMatrixCombCondition W Z 0 := ⟨subMembershipNeZero_2, fun g _ => valueEqZero_4 g⟩

variable (h : SubmoduleZModSmulOnePointData ζ κ κ₁ l)
include h

section Family
variable {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → MixedSampleSpace → ZMod (p ^ n)} (hE : IsUniformLocal fun ω α => E α ω)
include hE
theorem valueEqZero_87 : ζ E 0 = 0 := by
  calc ζ E 0 = ζ E ((0 : ℝ≥0) • 0) := by rw [_root_.smul_zero]
    _ = 0 := by rw [h.smul E 0 0 hE, RadialMetricAction.zero_smul']
theorem matrixEqSum_12 (s t : σ → ℝ≥0) :
    RadialMetricAction.conePairing (ζ E (topLevelWeight n s)) (ζ E (topLevelWeight n t)) = (∑ α, (s α : ℝ) * t α) * (n * κ) := by rw [h.gram E _ _ hE, szpiroCountEqSum]
theorem matrixIdentity_173 (a b c : σ × Fin n → ℝ≥0) :
    RadialMetricAction.conePairing (ζ E a) (ζ E (b + c)) = RadialMetricAction.conePairing (ζ E a) (ζ E b) + RadialMetricAction.conePairing (ζ E a) (ζ E c) := by
  simp only [h.gram E _ _ hE, Pi.add_apply, NNReal.coe_add, mul_add, Finset.sum_add_distrib]
theorem szpiroCountEqZeta (α : σ) : ζ E (topLevelWeight n (Pi.single α 1)) = zeta ζ (E α) := by
  rw [h.sub E ⟨fun _ : Unit => α, fun _ _ _ => Subsingleton.elim _ _⟩ _ hE]
  · show ζ (fun _ : Unit => E α) (fun q => top n ((Pi.single α (1 : ℝ≥0) : σ → ℝ≥0) α) q.2) = _
    rw [Pi.single_eq_same]
    rfl
  · rintro ⟨β, j⟩ hβ
    have hNeInProof : β ≠ α := fun e => hβ ⟨(), e.symm⟩
    simp [topLevelWeight, top, hNeInProof]

variable {Δ : Type} {Z : MixedSampleSpace → Δ} (hi : Indep (fun ω α => E α ω) Z) {y y' : W.M.F}
include hi
private theorem powIdentity_925 {u : W.M.F} (hu : SubmoduleMatrixCombCondition W Z u) (c : σ × Fin n → ℝ≥0) :
    RadialMetricAction.radius (ζ E c ⊞₂ u) ^ 2 = RadialMetricAction.radius (ζ E c) ^ 2 + RadialMetricAction.radius u ^ 2 := by
  have := h.prod E Z c 0 u 0 hE hi hu (topBot_9 Z)
  rwa [valueEqZero_87 h hE, RadialMetricAction.boxEqTop] at this
theorem matrixIdentity_287 (hy : SubmoduleMatrixCombCondition W Z y) (hy' : SubmoduleMatrixCombCondition W Z y') (a b : σ × Fin n → ℝ≥0) :
    RadialMetricAction.conePairing (ζ E a ⊞₂ y) (ζ E b ⊞₂ y') = RadialMetricAction.conePairing (ζ E a) (ζ E b) + RadialMetricAction.conePairing y y' := by
  simp only [RadialMetricAction.conePairing]
  rw [powIdentity_925 h hE hi hy, powIdentity_925 h hE hi hy', h.prod E Z a b y y' hE hi hy hy']
  ring
theorem addIdentity_278 (hy : SubmoduleMatrixCombCondition W Z y) (a b : σ × Fin n → ℝ≥0) : ζ E a ⊞₂ y ⊞₂ ζ E b = ζ E (a + b) ⊞₂ y := by
  have h0 : SubmoduleMatrixCombCondition W Z (0 : W.M.F) := topBot_9 Z
  have matrixNeZero_16 : ∀ c c' (u u' : W.M.F), SubmoduleMatrixCombCondition W Z u → SubmoduleMatrixCombCondition W Z u' →
      RadialMetricAction.conePairing (ζ E c ⊞₂ u) (ζ E c' ⊞₂ u') = RadialMetricAction.conePairing (ζ E c) (ζ E c') + RadialMetricAction.conePairing u u' :=
    fun c c' u u' hu hu' => matrixIdentity_287 h hE hi hu hu' c c'
  have hz := valueEqZero_87 h hE
  have e₁ : RadialMetricAction.conePairing (ζ E a ⊞₂ y) (ζ E b) = RadialMetricAction.conePairing (ζ E a) (ζ E b) := by
    simpa [RadialMetricAction.boxEqTop, RadialMetricAction.matrixEqZero] using matrixNeZero_16 a b y 0 hy h0
  have e₂ : RadialMetricAction.conePairing (ζ E (a + b)) (ζ E a ⊞₂ y) = RadialMetricAction.conePairing (ζ E (a + b)) (ζ E a) := by
    simpa [RadialMetricAction.boxEqTop, RadialMetricAction.matrixEqZero_2] using matrixNeZero_16 (a + b) a 0 y h0 hy
  have e₃ : RadialMetricAction.conePairing y (ζ E a ⊞₂ y) = RadialMetricAction.radius y ^ 2 := by
    simpa [hz, RadialMetricAction.boxMidIdentityEq 0 y, RadialMetricAction.boxEqTop, RadialMetricAction.matrixEqZero_2, RadialMetricAction.matrixEqPow]
      using matrixNeZero_16 0 a y y hy hy
  have e₄ : RadialMetricAction.conePairing y (ζ E b) = 0 := by
    simpa [hz, RadialMetricAction.boxMidIdentityEq 0 y, RadialMetricAction.boxEqTop, RadialMetricAction.matrixEqZero_2, RadialMetricAction.matrixEqZero]
      using matrixNeZero_16 0 b y 0 hy h0
  have hab := matrixIdentity_173 h hE (a + b) a b
  have hsq : RadialMetricAction.radius (ζ E (a + b)) ^ 2 = RadialMetricAction.radius (ζ E a) ^ 2 + RadialMetricAction.radius (ζ E b) ^ 2 +
      2 * RadialMetricAction.conePairing (ζ E a) (ζ E b) := by
    rw [← RadialMetricAction.matrixEqPow, ← RadialMetricAction.matrixEqPow, ← RadialMetricAction.matrixEqPow, matrixIdentity_173 h hE, RadialMetricAction.matrixIdentity (ζ E (a + b)),
      RadialMetricAction.matrixIdentity (ζ E (a + b)), matrixIdentity_173 h hE, matrixIdentity_173 h hE, RadialMetricAction.matrixIdentity (ζ E b) (ζ E a)]
    ring
  have hw : RadialMetricAction.radius (ζ E a ⊞₂ y ⊞₂ ζ E b) ^ 2 = RadialMetricAction.radius (ζ E (a + b) ⊞₂ y) ^ 2 := by
    rw [RadialMetricAction.powEqMatrix, powIdentity_925 h hE hi hy, powIdentity_925 h hE hi hy, e₁, hsq]
    ring
  apply RadialMetricAction.wIdentity
  · exact ((pow_left_inj₀ (RadialMetricAction.valueNonneg _) (RadialMetricAction.valueNonneg _) two_ne_zero).1 hw).le
  · rw [powIdentity_925 h hE hi hy]
    have i₁ := RadialMetricAction.matrixBound (ζ E (a + b)) (ζ E a ⊞₂ y) (ζ E b)
    have i₂ := RadialMetricAction.matrixBound y (ζ E a ⊞₂ y) (ζ E b)
    rw [RadialMetricAction.matrixIdentity (ζ E a ⊞₂ y ⊞₂ ζ E b), RadialMetricAction.matrixIdentity (ζ E a ⊞₂ y ⊞₂ ζ E b)]
    rw [e₂, e₃, e₄, RadialMetricAction.matrixEqPow] at *
    linarith
end Family

section One
variable {E : MixedSampleSpace → ZMod (p ^ n)} (hE : IsUniformLocal E)
include hE
theorem zetaEqMul : RadialMetricAction.radius (zeta ζ E) ^ 2 = n * κ := by
  rw [← RadialMetricAction.matrixEqPow, show zeta ζ E = ζ (fun _ : Unit => E) (topLevelWeight n 1) from rfl,
    matrixEqSum_12 h (singleSumEqSingleGt hE)]
  simp
theorem zetaEqMul_2 : RadialMetricAction.radius (zeta ζ E) = √(n * κ) := by
  rw [← zetaEqMul h hE, Real.sqrt_sq (RadialMetricAction.valueNonneg _)]
theorem zetaIdentity (g : subgroupEquiv) : g • zeta ζ E = zeta ζ (moveVar g E) := h.zMod_5 (fun _ : Unit => E) _ g (singleSumEqSingleGt hE)
theorem zetaInProof_3 {Δ : Type} {Z : MixedSampleSpace → Δ} (hZImpl : IsDeterminedBy E Z) : SubmoduleMatrixCombCondition W Z (zeta ζ E) := by
  refine ⟨h.yMembership (fun _ : Unit => E) _ (singleSumEqSingleGt hE), fun g hg => ?_⟩
  rw [zetaIdentity h hE]
  congr 1
  funext ω
  exact hZImpl _ _ (congrFun hg ω)
theorem zetaIdentity_3 {Δ : Type} {Z : MixedSampleSpace → Δ} (hi : Indep E Z) (f : Δ → ZMod (p ^ n)) :
    zeta ζ (fun ω => E ω + f (Z ω)) ⊞₂ lab W l Z = zeta ζ E ⊞₂ lab W l Z := h.submoduleZMod_22 E Z f _ hE hi topLeOne
theorem distLeMul_36 {E' : MixedSampleSpace → ZMod (p ^ n)} (hEImpl : IsUniformLocal E') :
    dist (zeta ζ E) (zeta ζ E') ≤ 4 * l * √(H fun ω => E ω - E' ω) := by
  refine (h.mod E E' _ hE hEImpl).trans ?_
  gcongr
  calc _ ≤ (l : ℝ) * 1 := by
        gcongr
        exact_mod_cast topLeOne
    _ = l := mul_one _
theorem matrixEqMul_31 {Δ : Type} {Z : MixedSampleSpace → Δ} (hi : Indep E Z) (c : ℝ≥0) :
    RadialMetricAction.conePairing (zeta ζ E) (lab W c (pairVariables E Z)) = c * (n * κ₁) := by
  rw [show lab W c (pairVariables E Z) = c • lab W 1 (pairVariables E Z) by simp only [lab, one_smul],
    RadialMetricAction.matrixIdentity_2]
  rw [show zeta ζ E = ζ (fun _ : Unit => E) fun q => top n 1 q.2 from rfl, h.submoduleZMod_45 E Z _ hE hi,
    topEqMul]
end One

section Two
theorem zetaEqSzpiroCount {E : Fin 2 → MixedSampleSpace → ZMod (p ^ n)} (hE : IsUniformLocal fun ω α => E α ω) :
    zeta ζ (E 0) ⊞₂ zeta ζ (E 1) = ζ E (topLevelWeight n 1) := by
  have e : (1 : Fin 2 → ℝ≥0) = Pi.single 0 1 + Pi.single 1 1 := by
    funext i
    fin_cases i <;> simp
  rw [e, szpiroCountIdentity, h.add E _ _ hE, szpiroCountEqZeta h hE, szpiroCountEqZeta h hE]
theorem zetaIdentity_2 {A B : MixedSampleSpace → ZMod (p ^ n)} (hu : IsUniformLocal (pairVariables A B)) :
    zeta ζ (fun ω => A ω + B ω) ⊞₂ zeta ζ B = zeta ζ A ⊞₂ zeta ζ B := by
  have hAB : IsUniformLocal fun ω α => (![A, B] : Fin 2 → MixedSampleSpace → ZMod (p ^ n)) α ω := coordGt_2.2 hu
  have hSB : IsUniformLocal fun ω α => (![fun ω => A ω + B ω, B] : Fin 2 → MixedSampleSpace → ZMod (p ^ n)) α ω :=
    coordGt_2.2 (addGt_2 hu)
  have hupImpl : Function.update ![A, B] 0 (fun ω => 1 * (![A, B] : Fin 2 → MixedSampleSpace → ZMod (p ^ n)) 0 ω +
      1 * (![A, B] : Fin 2 → MixedSampleSpace → ZMod (p ^ n)) 1 ω) = ![fun ω => A ω + B ω, B] := by
    funext i
    fin_cases i <;> simp
  have := h.mvPolynomialDvdAeval ![A, B] (topLevelWeight n 1) 0 1 1 1 (by decide) isUnit_one hAB fun _ => le_rfl
  rw [hupImpl] at this
  have l₁ := zetaEqSzpiroCount h hSB
  have l₂ := zetaEqSzpiroCount h hAB
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at l₁ l₂
  rw [l₁, l₂, this]
end Two

end ArithmeticProofFramework.Ultralimits.NatCastModDivLtOfLtMulTheory
