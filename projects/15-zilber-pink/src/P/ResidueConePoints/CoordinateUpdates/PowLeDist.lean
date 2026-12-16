module

public import P.ResidueConePoints.CoordinateUpdates.MatrixCard
public import P.ResidueConePoints.ProfileSpans.SqrtBound
public import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.OnePointForallMemMap

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory ArithmeticProofFramework.PrimePowerModules RadialMetricAction BinaryForms ZeroFreeHalfPlane.Cone

section eInProof_6
variable {σ Γ : Type} [Fintype σ] [DecidableEq σ]

theorem cardBound_91 (F : MixedSampleSpace → σ → Γ) (hF : ∀ α, Loc fun ω => F ω α) : H F ≤ ∑ α, H fun ω => F ω α := by
  have key : ∀ s : Finset σ, H (fun ω (x : s) => F ω x) ≤ ∑ α ∈ s, H fun ω => F ω α := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have hc : Loc fun _ : MixedSampleSpace => () := ⟨∅, fun _ _ _ => rfl⟩
      have h0 := binEntropyBound_2 hc ()
      have hpr : eventProbability (fun _ : MixedSampleSpace => () ≠ ()) = 0 := by simp [eventProbability]
      rw [hpr] at h0
      simp only [Real.binEntropy_zero, zero_mul, add_zero] at h0
      have h1 : H (fun ω (x : (∅ : Finset σ)) => F ω x) ≤ H fun _ : MixedSampleSpace => () :=
        logIdentityCardBoundLe hc fun ω ω' _ => funext fun x => absurd x.2 (Finset.notMem_empty _)
      simpa using h1.trans h0
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      have hs : Loc fun ω (x : s) => F ω x := Loc.productSubmodules (Z := fun (x : s) ω => F ω x) fun x => hF x
      have hfunImpl : IsDeterminedBy (fun ω (x : (insert a s : Finset σ)) => F ω x)
          (pairVariables (fun ω => F ω a) fun ω (x : s) => F ω x) := by
        intro ω ω' h
        obtain ⟨h1, h2⟩ := Prod.ext_iff.mp h
        funext ⟨x, hx⟩
        rcases Finset.mem_insert.1 hx with rfl | hx'
        · exact h1
        · exact congrFun h2 ⟨x, hx'⟩
      calc H (fun ω (x : (insert a s : Finset σ)) => F ω x)
          ≤ H (pairVariables (fun ω => F ω a) fun ω (x : s) => F ω x) := logIdentityCardBoundLe ((hF a).evalEqZero hs) hfunImpl
        _ ≤ H (fun ω => F ω a) + H (fun ω (x : s) => F ω x) := addBound_24 (hF a) hs
        _ ≤ _ := by linarith
  calc H F ≤ H (fun ω (x : (Finset.univ : Finset σ)) => F ω x) :=
        logIdentityCardBoundLe (Loc.productSubmodules (Z := fun (x : (Finset.univ : Finset σ)) ω => F ω x) fun x => hF x)
          fun ω ω' h => funext fun α => congrFun h ⟨α, Finset.mem_univ α⟩
    _ ≤ _ := key _

theorem zModToFunGt {m : ℕ} [NeZero m] {i j : σ} (hij : i ≠ j) {E : σ → MixedSampleSpace → ZMod m}
    (hE : IsUniformLocal fun ω α => E α ω) (s : ZMod m) : IsUniformLocal fun ω α => submoduleZMod_3 E i j s α ω := by
  let e : (σ → ZMod m) ≃ (σ → ZMod m) :=
    { toFun := fun x => Function.update x i (x i + s * x j)
      invFun := fun x => Function.update x i (x i - s * x j)
      left_inv := fun x => by
        funext α
        by_cases h : α = i
        · subst h; simp [Function.update_of_ne hij.symm]
        · simp [Function.update_of_ne h]
      right_inv := fun x => by
        funext α
        by_cases h : α = i
        · subst h; simp [Function.update_of_ne hij.symm]
        · simp [Function.update_of_ne h] }
  have h := submoduleIndep hE e
  convert h using 1
  funext ω α
  by_cases h : α = i
  · subst h; simp [e, submoduleZMod_3, Function.update_of_ne hij.symm]
  · simp [e, submoduleZMod_3, Function.update_of_ne h]

end eInProof_6

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : ArithmeticProofFramework.PrimePowerModules.PrimePowerFiltrationSystem D)
  {σ : Type} [Fintype σ] [DecidableEq σ]

theorem distLeCard_2 {n : ℕ} (b : σ → ℕ → ℝ → ℝ≥0) (hb : ∀ α, MeasurableCondition n (b α)) {ϱ : ℝ≥0}
    (hLamBound_3 : ∀ α, ∀ μ ∈ windowRange p, b α 0 μ ≤ ϱ) {i j : σ} (hij : i ≠ j) {E E'' : σ → MixedSampleSpace → ZMod (p ^ n)}
    (hE : IsUniformLocal fun ω α => E α ω) (hE'' : IsUniformLocal fun ω α => E'' α ω) {ε : ℝ} (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 2)
    (h : ∀ (s : ZMod (p ^ n)) α, eventProbability (fun ω => submoduleZMod_3 E i j s α ω ≠ submoduleZMod_3 E'' i j s α ω) ≤ ε)
    (s : ℤ) :
    dist (coneSubmoduleZMod S n b E i j s) (coneSubmoduleZMod S n b E'' i j s) ≤
      4 * ϱ * (√(Fintype.card σ) * binEntropyBound ε (n * Real.log p)) := by
  have h₁ := zModToFunGt hij hE (s : ZMod (p ^ n))
  have h₂ := zModToFunGt hij hE'' (s : ZMod (p ^ n))
  refine (distLeMul_19 S hb hLamBound_3 h₁ h₂).trans ?_
  gcongr
  rw [binEntropyBound, ← Real.sqrt_mul (Nat.cast_nonneg _)]
  apply Real.sqrt_le_sqrt
  have hloc : ∀ α, Loc fun ω => submoduleZMod_3 E i j (s : ZMod (p ^ n)) α ω -
      submoduleZMod_3 E'' i j (s : ZMod (p ^ n)) α ω := fun α =>
    (h₁.1.evalEqZero h₂.1).comp fun x : (σ → ZMod (p ^ n)) × (σ → ZMod (p ^ n)) => x.1 α - x.2 α
  refine (cardBound_91 _ hloc).trans ?_
  have hcard : Real.log (Fintype.card (ZMod (p ^ n))) = n * Real.log p := by
    rw [ZMod.card, Nat.cast_pow, Real.log_pow]
  have differentiableOnEqExp : 0 ≤ (n : ℝ) * Real.log p :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le))
  calc ∑ α, H (fun ω => submoduleZMod_3 E i j (s : ZMod (p ^ n)) α ω - submoduleZMod_3 E'' i j (s : ZMod (p ^ n)) α ω)
      ≤ ∑ _α : σ, (Real.binEntropy ε + ε * (n * Real.log p)) := by
        refine Finset.sum_le_sum fun α _ => ?_
        refine (binEntropyBound_2 (hloc α) 0).trans ?_
        have hq : eventProbability (fun ω => submoduleZMod_3 E i j (s : ZMod (p ^ n)) α ω -
            submoduleZMod_3 E'' i j (s : ZMod (p ^ n)) α ω ≠ 0) ≤ ε := by
          simpa only [ne_eq, sub_eq_zero] using h (s : ZMod (p ^ n)) α
        have hq0Impl : 0 ≤ eventProbability (fun ω => submoduleZMod_3 E i j (s : ZMod (p ^ n)) α ω -
            submoduleZMod_3 E'' i j (s : ZMod (p ^ n)) α ω ≠ 0) := by
          unfold eventProbability; exact MeasureTheory.measureReal_nonneg
        rw [hcard]
        gcongr
        exact Real.binEntropy_strictMonoOn.monotoneOn ⟨hq0Impl, by linarith⟩ ⟨hε, by linarith⟩ hq
    _ = Fintype.card σ * (Real.binEntropy ε + ε * (n * Real.log p)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem powLeDist_3 {M : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} (N : Finset (OnePoint (ZMod p))) (z z' : OnePoint (ZMod p) → M.F)
    (r : OnePoint (ZMod p)) :
    radius (fibZMod p N z r) ^ 2 - radius (fibZMod p N z' r) ^ 2 ≤
      (∑ v ∈ N, dist (z v) (z' v)) * ∑ v ∈ N, (radius (z v) + radius (z' v)) := by
  have hd := OnePointMeasurableRealToNNRealTheory.distBound_33 N r (z := z) (z' := z')
  have hn : ∀ y : OnePoint (ZMod p) → M.F, radius (fibZMod p N y r) ≤ ∑ v ∈ N, radius (y v) := fun y => by
    have h := OnePointMeasurableRealToNNRealTheory.distBound_33 N r (z := y) (z' := fun _ => 0)
    rw [OnePointMeasurableRealToNNRealTheory.valueEqZero_38] at h
    exact h
  have ha := hn z
  have hb := hn z'
  have h0 : 0 ≤ radius (fibZMod p N z' r) := dist_nonneg
  have h0Impl : 0 ≤ radius (fibZMod p N z r) := dist_nonneg
  have htriImpl : radius (fibZMod p N z r) - radius (fibZMod p N z' r) ≤ ∑ v ∈ N, dist (z v) (z' v) := by
    have := dist_triangle (fibZMod p N z r) (fibZMod p N z' r) 0
    unfold radius
    linarith
  rw [Finset.sum_add_distrib]
  have hD : 0 ≤ ∑ v ∈ N, dist (z v) (z' v) := Finset.sum_nonneg fun _ _ => dist_nonneg
  nlinarith [mul_le_mul_of_nonneg_right htriImpl (add_nonneg h0Impl h0), mul_le_mul_of_nonneg_left (add_le_add ha hb) hD]

end ZeroFreeHalfPlane
