module
public import P.GaloisPrimeEstimates.BumpProfiles.NeZeroAlgebraMapCondition
public import P.GaloisReductionEstimates.PrimeDigitCones.ZModLeSubmodule
public import P.ResidueConePoints.PrimewiseSpans.SrcCompatAevalIffTgtData
public import P.ResidueConePoints.PrimewiseSpans.MeasurableConditionCardCondition
public import P.ResidueConePoints.PrimewiseSpans.PolynomialIdentityIdentity
public import P.GaloisPrimeEstimates.BumpProfiles.ConeIdentity
public import P.ResidueGeometry.ScaleRegimes.DerivIdealSheafIteratePowLe

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

namespace PrimesRightInvTheory

theorem locInProof_25 {Γ Δ : Type} {Z : MixedSampleSpace → Γ} {Y : MixedSampleSpace → Δ} (h : Loc Z) (hY : IsDeterminedBy Y Z) : Loc Y := by
  obtain ⟨I, hI⟩ := h
  exact ⟨I, fun x y hxy => hY x y (hI hxy)⟩

theorem existsSubmoduleZMod_3 (q₁ qYImpl : ℕ) [NeZero q₁] [NeZero qYImpl] :
    ∃ (X : MixedSampleSpace → ZMod q₁) (Y : MixedSampleSpace → ZMod qYImpl), IsUniformLocal (pairVariables X Y) ∧ Loc (pairVariables X Y) := by
  obtain ⟨E, J, -, hE, -⟩ := finsuppIdentity (ZMod q₁ × ZMod qYImpl) ∅
  exact ⟨fun ω => (E ω).1, fun ω => (E ω).2, hE, hE.1⟩

theorem zModInfty {q₁ qYImpl : ℕ} [NeZero q₁] [NeZero qYImpl] {X : MixedSampleSpace → ZMod q₁} {Y : MixedSampleSpace → ZMod qYImpl}
    (h : IsUniformLocal (pairVariables X Y)) (k : ℤ) : IsUniformLocal (mvPolynomialPolynomial_2 X fun ω => k * lieLeNorm Y ω) := by
  obtain ⟨hX, -, hXY⟩ := indepIff.mp h
  refine ArithmeticProofFramework.ResidueGeometry.MvPolynomialReflMoveIntegerCases.indepEquiv hX (hXY.mono (ExportDependsOnTheory.submoduleInjectiveSubmodule X) ?_)
  intro ω ω' he
  simp only [lieLeNorm, he]

theorem locGtMul {q₁ qYImpl : ℕ} {X : MixedSampleSpace → ZMod q₁} {Y : MixedSampleSpace → ZMod qYImpl} (h : Loc (pairVariables X Y)) (k : ℤ) :
    Loc (lieLeNorm (mvPolynomialPolynomial_2 X fun ω => k * lieLeNorm Y ω)) := by
  refine locInProof_25 h ?_
  intro ω ω' he
  simp only [pairVariables, Prod.mk.injEq] at he
  simp only [lieLeNorm, mvPolynomialPolynomial_2, he.1, he.2]

theorem singleSumEqSingleGt {Γ : Type} [Fintype Γ] {Z : MixedSampleSpace → Γ} (h : IsUniformLocal Z) : IsUniformLocal fun o (_ : Unit) => Z o := by
  let e : Γ ≃ (Unit → Γ) :=
    { toFun := fun x _ => x, invFun := fun f => f (), left_inv := fun _ => rfl,
      right_inv := fun f => funext fun u => by cases u; rfl }
  exact ExportDependsOnTheory.submoduleIndep h e

def zMod_106 {R : Type} [CommRing R] (u : Rˣ) (c : R) : R ≃ R :=
  (Units.mulLeft u).trans (Equiv.subLeft c)

theorem zModEqMul_5 {R : Type} [CommRing R] (u : Rˣ) (c b : R) :
    zMod_106 u c b = c - (u : R) * b := rfl

def castAddEqV (P : Nat.Primes) (hP : 7 ≤ (P : ℕ)) : (ZMod ((P : ℕ) ^ 1))ˣ :=
  ZMod.unitOfCoprime 4 (by
    have h2 : Nat.Coprime 2 (P : ℕ) := (Nat.coprime_primes Nat.prime_two P.2).mpr (by omega)
    have h4 : Nat.Coprime (2 ^ 2) ((P : ℕ) ^ 1) := Nat.Coprime.pow 2 1 h2
    simpa using h4)

theorem zModIdentity_157 (P : Nat.Primes) (hP : 7 ≤ (P : ℕ)) : ((castAddEqV P hP : (ZMod ((P : ℕ) ^ 1))ˣ) : ZMod ((P : ℕ) ^ 1)) = 4 := by
  unfold castAddEqV
  rw [ZMod.coe_unitOfCoprime]
  norm_num

theorem valueNonneg_62 (A : MixedSampleSpace → Prop) : 0 ≤ eventProbability A := by
  unfold eventProbability
  exact measureReal_nonneg

theorem submoduleConditionGtZMod {q₁ qYImpl : ℕ} [NeZero q₁] [NeZero qYImpl] {X : MixedSampleSpace → ZMod q₁} {Y : MixedSampleSpace → ZMod qYImpl}
    (hXY : IsUniformLocal (pairVariables X Y)) {m : ℕ} [NeZero m] {E₆ E' : MixedSampleSpace → ZMod m} (hE : IsUniformLocal (pairVariables E₆ E')) {τ : ℝ}
    (hτ : eventProbability (fun ω => E₆ ω ≠ submoduleInProof_2 m (lieLeNorm (mvPolynomialPolynomial_2 X fun ω => 6 * lieLeNorm Y ω)) ω) + eventProbability (fun ω => E' ω ≠ submoduleInProof_2 m (lieLeNorm Y) ω) +
      12 * (qYImpl : ℝ) / q₁ ≤ τ) (v : ℕ) (hvImpl : v ≤ 6) :
    SubmoduleCondition_2 τ (fun (_ : Unit) ω => E₆ ω - ((6 - v : ℕ) : ZMod m) * E' ω)
      (fun _ => lieLeNorm (mvPolynomialPolynomial_2 X fun ω => (v : ℤ) * lieLeNorm Y ω)) := by
  obtain ⟨h6Impl, -, hMulLeOne_2⟩ := indepIff.mp hE
  have hu := (Indep.mvPolynomialDvdAeval h6Impl hMulLeOne_2.symm.symm (fun b => Equiv.subRight (((6 - v : ℕ) : ZMod m) * b))).1
  refine ⟨singleSumEqSingleGt hu, fun _ => ?_⟩
  exact (zModLeSubmodule_3 hXY v hvImpl).trans hτ

theorem submoduleConditionGtMul {q₁ qYImpl : ℕ} [NeZero q₁] [NeZero qYImpl] {X : MixedSampleSpace → ZMod q₁} {Y : MixedSampleSpace → ZMod qYImpl}
    (hXY : IsUniformLocal (pairVariables X Y)) {P : Nat.Primes} (hP : 7 ≤ (P : ℕ)) {E₆ E' : MixedSampleSpace → ZMod ((P : ℕ) ^ 1)}
    (hE : IsUniformLocal (pairVariables E₆ E')) (hind : Indep E' (pairVariables (lieLeNorm (mvPolynomialPolynomial_2 X fun ω => 6 * lieLeNorm Y ω)) E₆)) {τ : ℝ}
    (hτ : eventProbability (fun ω => E₆ ω ≠ submoduleInProof_2 ((P : ℕ) ^ 1) (lieLeNorm (mvPolynomialPolynomial_2 X fun ω => 6 * lieLeNorm Y ω)) ω) +
      eventProbability (fun ω => E' ω ≠ submoduleInProof_2 ((P : ℕ) ^ 1) (lieLeNorm Y) ω) + 12 * (qYImpl : ℝ) / q₁ ≤ τ) :
    SubmoduleCondition_2 τ (Sum.elim (fun (_ : Unit) => E₆) (fun (_ : Unit) ω => E₆ ω - 4 * E' ω))
        (Sum.elim (fun (_ : Unit) => lieLeNorm (mvPolynomialPolynomial_2 X fun ω => 6 * lieLeNorm Y ω))
          (fun (_ : Unit) => lieLeNorm (mvPolynomialPolynomial_2 X fun ω => ((2 : ℕ) : ℤ) * lieLeNorm Y ω))) ∧
      Indep (fun o (_ : Unit) => E₆ o - 4 * E' o)
        (pairVariables (fun o (_ : Unit) => lieLeNorm (mvPolynomialPolynomial_2 X fun ω => 6 * lieLeNorm Y ω) o) (fun o (_ : Unit) => E₆ o)) := by
  set u := castAddEqV P hP with hu
  have hPowIdentity_10 : (u : ZMod ((P : ℕ) ^ 1)) = 4 := zModIdentity_157 P hP
  let e : ZMod ((P : ℕ) ^ 1) × ZMod ((P : ℕ) ^ 1) ≃ (Unit ⊕ Unit → ZMod ((P : ℕ) ^ 1)) :=
    { toFun := fun x α => Sum.elim (fun _ => x.1) (fun _ => x.1 - 4 * x.2) α
      invFun := fun f => (f (Sum.inl ()), (u⁻¹ : (ZMod ((P : ℕ) ^ 1))ˣ) * (f (Sum.inl ()) - f (Sum.inr ())))
      left_inv := fun x => by
        obtain ⟨a, b⟩ := x
        simp only [Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq, true_and]
        rw [← hPowIdentity_10, sub_sub_cancel, ← mul_assoc, Units.inv_mul, one_mul]
      right_inv := fun f => by
        funext α
        rcases α with ⟨⟩ | ⟨⟩
        · rfl
        · simp only [Sum.elim_inr]
          rw [← hPowIdentity_10, ← mul_assoc, Units.mul_inv, one_mul, sub_sub_cancel] }
  have hAlgebraMapIdentity_20 : (fun o α => Sum.elim (fun (_ : Unit) => E₆) (fun (_ : Unit) ω => E₆ ω - 4 * E' ω) α o) =
      fun ω => e (pairVariables E₆ E' ω) := by
    funext o α
    rcases α with ⟨⟩ | ⟨⟩ <;> rfl
  refine ⟨⟨?_, fun α => ?_⟩, ?_⟩
  · rw [hAlgebraMapIdentity_20]
    exact ExportDependsOnTheory.submoduleIndep hE e
  · rcases α with ⟨⟩ | ⟨⟩
    · have h1 := valueNonneg_62 (fun ω => E' ω ≠ submoduleInProof_2 ((P : ℕ) ^ 1) (lieLeNorm Y) ω)
      have h2 : (0 : ℝ) ≤ 12 * (qYImpl : ℝ) / q₁ := by positivity
      simp only [Sum.elim_inl]
      linarith
    · have h := (zModLeSubmodule_3 (m := (P : ℕ) ^ 1) (E₆ := E₆) (E' := E') hXY 2 (by norm_num)).trans hτ
      simp only [Sum.elim_inr]
      convert h using 4
  ·
    obtain ⟨-, h', -⟩ := indepIff.mp hE
    have hsh := (Indep.mvPolynomialDvdAeval h' hind fun w => zMod_106 u w.2).2
    refine hsh.mono ?_ ?_
    · intro ω ω' h
      funext _
      simp only [zModEqMul_5, hPowIdentity_10] at h
      exact h
    · intro ω ω' h
      simp only [pairVariables, Prod.mk.injEq] at h ⊢
      exact ⟨funext fun _ => h.1, funext fun _ => h.2⟩

theorem lamInProof_22 {σ : Type} [Fintype σ] [DecidableEq σ] {ω : TotalDegreeRegularCondition} {S : ℝ} {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} (hst : MeasurableConditionCardCondition ω S n a) {V : σ → MixedSampleSpace → ℤ} (hV : ∀ α, Loc (V α))
    (hE : ∀ P ∈ ω.S, ∃ E : σ → MixedSampleSpace → ZMod ((P : ℕ) ^ n), SubmoduleCondition_2 (rankLeMinpoly S) E V) : lamInProof ω S n a V :=
  ⟨hV, hst.2.1, fun P hP => ⟨(hst.1 P hP).1, (hst.1 P hP).2, hst.2.2 P hP, hE P hP⟩⟩

theorem primesGt {ω : TotalDegreeRegularCondition} {S r : ℝ} (hS : 1 ≤ S) (hrS : r ≤ S)
    (differentiableOnEqExp : ∀ P ∈ ω.S, Real.log P ≤ S) {γ : Nat.Primes → ℝ → ℝ≥0}
    (hγ : ∀ P ∈ ω.S, Measurable (γ P) ∧ ∀ μ, (γ P μ : ℝ) ≤ r) :
    MeasurableConditionCardCondition ω S 1 fun P (_ : Unit) => digitsInProof (γ P) := by
  refine ⟨fun P hP => ⟨fun _ => ?_, fun _ m μ => ?_⟩, by simpa using hS, fun P hP => by simpa using differentiableOnEqExp P hP⟩
  · have hr : 0 ≤ r := le_trans (γ P 0).2 ((hγ P hP).2 0)
    exact measurableCondition (hγ P hP).1 ⟨r.toNNReal, fun μ => by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hr]; exact (hγ P hP).2 μ⟩
  · by_cases hm : m = 0
    · simp only [digitsInProof, hm, if_true]
      exact ((hγ P hP).2 μ).trans hrS
    · simp only [digitsInProof, hm, if_false, Pi.zero_apply, NNReal.coe_zero]
      linarith [(hγ P hP).2 0, (γ P 0).2]

end PrimesRightInvTheory

end ZeroFreeHalfPlane
