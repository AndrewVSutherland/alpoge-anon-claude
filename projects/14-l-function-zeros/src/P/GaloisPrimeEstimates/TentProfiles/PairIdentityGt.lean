module
public import P.LogMeasureWeights.InterlacedWeightRecursion.SubmoduleZModCondition
public import P.GaloisPrimeEstimates.TowerConstants.PairIdentityEqZero

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

theorem PairMemDomUpperData.pairIdentityGt_2 (w : PairMemDomUpperData) {ω : TotalDegreeRegularCondition} {S G : ℝ} (hreg : UltrafilterFilterAtTopUniformOnData ω S G) {n : ℕ} {V : Fin 2 → MixedSampleSpace → ℤ}
    {γ : ℝ → ℝ} (measurableInProof_42 : Measurable γ) (hγ : ∀ μ, γ μ ≤ 1) {e : ℝ} (he₀ : 0 ≤ e) (he : e ≤ 1) {N i₀ : ℕ}
    (hi₀ : i₀ + 1 ≤ n) (hz : ∀ r < N, ∀ i, i₀ ≤ i → ∀ μ, pairIdentity_3 γ e r i μ = 0) (hN : 4 * (N : ℝ) + 2 ≤ S) {h : ℝ}
    (hh : 0 ≤ h) (hG : N * (h + S ^ 30) ≤ G) (hswap : MeasurableConditionCondition_2 w ω S G n V)
    (hstepImpl : ∀ r < N, ∀ B e', 0 ≤ B → B ≤ G → e' ≤ 4 * r / S →
      w.FamilyCondition ω S n (fun _ => ![pairIdentity_3 γ e r, pairIdentity_3 γ e r]) V B e' →
        w.FamilyCondition ω S n (fun _ => ![toNNRealInProof_2 γ e (pairIdentity_3 γ e r), toNNRealInProof_3 e (pairIdentity_3 γ e r)]) V (B + h) (e' + 2 / S)) :
    w.FamilyCondition ω S n (fun _ => ![pairIdentity_3 γ e N, pairIdentity_3 γ e N]) V (N * (h + S ^ 30)) (4 * N / S) := by
  have hS : (0 : ℝ) < S := by linarith [hreg.1]
  have hT : 0 ≤ h + S ^ 30 := add_nonneg hh (pow_nonneg hS.le 30)
  have key : ∀ r, r ≤ N →
      w.FamilyCondition ω S n (fun _ => ![pairIdentity_3 γ e r, pairIdentity_3 γ e r]) V (r * (h + S ^ 30)) (4 * r / S) := by
    intro r
    induction r with
    | zero =>
      intro _
      have h0 : (fun _ : Nat.Primes => ![pairIdentity_3 γ e 0, pairIdentity_3 γ e 0]) = 0 := by
        rw [pairIdentityEqZero_2]
        funext P k
        fin_cases k <;> rfl
      rw [h0]
      exact (w.isRatExt ω hS.le n V).mono (by simp) (by simp)
    | succ r ih =>
      intro hr
      have hrN : r < N := by omega
      have hr1 : (r : ℝ) + 1 ≤ N := by exact_mod_cast hrN
      have hB0 : 0 ≤ (r : ℝ) * (h + S ^ 30) := mul_nonneg (Nat.cast_nonneg r) hT
      have hBN : (r : ℝ) * (h + S ^ 30) + h + S ^ 30 ≤ N * (h + S ^ 30) := by
        have := mul_le_mul_of_nonneg_right hr1 hT
        linarith
      have hPowLeA : 0 ≤ S ^ 30 := pow_nonneg hS.le 30
      have h1 := ih (by omega)
      have h2 := hstepImpl r hrN _ _ hB0 (by linarith) le_rfl h1
      have hzr := hz r hrN
      have hbdImpl : ∀ i μ, ((toNNRealInProof_2 γ e (pairIdentity_3 γ e r) i μ : ℝ≥0) : ℝ) ≤ S := by
        intro i μ
        rw [toNNRealIdentity_11]
        refine (MaxLeMaxAntitoneTheory.toNNRealLeAdd (fun j => MaxLeMaxAntitoneTheory.pairIdentityBound (hγ μ) he₀ r j) (hγ μ) he₀ (by positivity) i).trans ?_
        linarith
      have he1 : 4 * (r : ℝ) / S + 2 / S ≤ 1 := by
        rw [← add_div, div_le_one hS]
        linarith
      have h3 := hswap _ _ _ _ (measurableConditionToNNReal_4 measurableInProof_42 hγ he₀ hi₀ hzr) (measurableConditionToNNReal_3 measurableInProof_42 hγ he₀ hi₀ hzr) hbdImpl
        (toNNRealBound he₀ r) (by linarith) he1 h2
      rw [toNNRealEqPairIdentity] at h3
      exact h3.mono (le_of_eq (by push_cast; ring)) (le_of_eq (by push_cast; ring))
  exact key N le_rfl

theorem PairMemDomUpperData.pairIdentityGt (w : PairMemDomUpperData) {ω : TotalDegreeRegularCondition} {S G : ℝ} (hreg : UltrafilterFilterAtTopUniformOnData ω S G) {n : ℕ} {V : Fin 2 → MixedSampleSpace → ℤ}
    {γ : ℝ → ℝ} (measurableInProof_42 : Measurable γ) (hγ : ∀ μ, γ μ ≤ 1) {e : ℝ} (he₀ : 0 ≤ e) (he : e ≤ 1) {N i₀ : ℕ}
    (hi₀ : i₀ + 1 ≤ n) (hz : ∀ r < N, ∀ i, i₀ ≤ i → ∀ μ, pairIdentity_3 γ e r i μ = 0) (hN : 4 * (N : ℝ) + 2 ≤ S) {h : ℝ}
    (hh : 0 ≤ h) (hG : N * (h + S ^ 30) ≤ G) (hswap : MeasurableConditionCondition_2 w ω S G n V) {q : ℕ} [NeZero q]
    (hswapInProof : MeasurableConditionCondition_3 w ω S G n V q)
    (hstepImpl : ∀ r < N, ∀ B e', 0 ≤ B → B ≤ G → e' ≤ 4 * r / S →
      w.FamilyCondition ω S n (fun _ => ![pairIdentity_3 γ e r, pairIdentity_3 γ e r]) V B e' →
        w.FamilyCondition ω S n (fun _ => ![toNNRealInProof_2 γ e (pairIdentity_3 γ e r), toNNRealInProof_3 e (pairIdentity_3 γ e r)]) V (B + h) (e' + 2 / S)) :
    w.SrcCompatAevalIffTgtData ω S n (fun _ (_ : Unit) => pairIdentity_3 γ e N) (fun _ : Unit => q) (N * (h + S ^ 30) + S ^ 30) ((4 * N + 1) / S) := by
  have hS : (0 : ℝ) < S := by linarith [hreg.1]
  have hA := w.pairIdentityGt_2 hreg measurableInProof_42 hγ he₀ he hi₀ hz hN hh hG hswap hstepImpl
  have hst : MeasurableCondition n (pairIdentity_3 γ e N) := measurableConditionPairIdentity measurableInProof_42 hγ he₀ hi₀ (pairIdentityEqZero_5 he₀ hz)
  have hbdImpl : ∀ i μ, ((pairIdentity_3 γ e N i μ : ℝ≥0) : ℝ) ≤ S := by
    intro i μ
    rw [pairIdentityIdentity]
    have := MaxLeMaxAntitoneTheory.pairIdentityBound (hγ μ) he₀ N i
    linarith
  have he1 : 4 * (N : ℝ) / S ≤ 1 := by
    rw [div_le_one hS]
    linarith
  have hx := hswapInProof _ _ _ _ hst hst hbdImpl le_rfl hG he1 hA
  rw [add_div]
  exact hx

end ZeroFreeHalfPlane
