module
public import P.ResidueConePoints.ProfileSpans.AddEqMin
public import P.ResidueConePoints.ProfileSpans.XEqZMod

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane.Cone
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction IsCompleteCAT0

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D)
  {n : ℕ} {a b c e : ℕ → ℝ → ℝ≥0} {E : MixedSampleSpace → ZMod (p ^ n)}

def MatrixCondition_2 (E₁ E₂ : MixedSampleSpace → ZMod (p ^ n)) (v : OnePoint (ZMod p)) (L L' : MixedSampleSpace → ZMod (p ^ n)) : Prop :=
  ∃ g : Matrix (Fin 2) (Fin 2) (ZMod (p ^ n)), IsUnit g.det ∧ L = natDegreeNeEval (g 0) ![E₁, E₂] ∧
    L' = natDegreeNeEval (g 1) ![E₁, E₂] ∧ ∃ u : (ZMod p)ˣ, ∀ ω, digitAt p 0 (L ω) = u * digitAt p 0 (onePointZMod E₁ E₂ v ω)

omit [W.IsDense] in
theorem spanRangeIdentity_7 (h : ∀ i, ∀ μ ∈ windowRange p, a i μ = b i μ) : spanRange S n a = spanRange S n b := by
  have hc : ∀ m, ZeroFreeHalfPlane.aevalEqRange p (a m - a (m + 1)) = ZeroFreeHalfPlane.aevalEqRange p (b m - b (m + 1)) := by
    intro m
    funext μ
    by_cases hμ : μ ∈ windowRange p
    · simp [ZeroFreeHalfPlane.aevalEqRange, hμ, h m μ hμ, h (m + 1) μ hμ]
    · simp [ZeroFreeHalfPlane.aevalEqRange, hμ]
  funext E
  simp only [spanRange, hc]

theorem spanRangeIdentity_6 (hb : MeasurableCondition n b) (he : MeasurableCondition n e)
    (hint : ∀ m, ∀ μ ∈ windowRange p, e m μ ≤ b m μ ∧ b (m + 1) μ ≤ e m μ) {E₁ E₂ : MixedSampleSpace → ZMod (p ^ n)}
    (hE : IsUniformLocal (pairVariables E₁ E₂)) {v : OnePoint (ZMod p)} {L L' : MixedSampleSpace → ZMod (p ^ n)} (hF : MatrixCondition_2 E₁ E₂ v L L') :
    labSpanRange S n b e E₁ E₂ v = spanRange S n b L ⊞₂ spanRange S n e L' := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : ∀ (c : ℕ → ℝ → ℝ≥0) (F : MixedSampleSpace → ZMod (p ^ 0)), spanRange S 0 c F = 0 := by
      intro c F
      simp [spanRange, boxSum]
    simp only [labSpanRange, lab, h0]
  obtain ⟨g, hg, rfl, rfl, u, hu⟩ := hF
  obtain ⟨α, β, γ, δ, hL, hL', hdetImpl⟩ := isUnitIdentity_2 g hg E₁ E₂ v
  set X := onePointZMod E₁ E₂ v with hAlgebraMapEqEval
  set Y := onePointZMod_2 E₁ E₂ v with hAlgebraMapEqAeval
  have hXY : IsUniformLocal (pairVariables X Y) := (zModInfty hE v).1
  haveI : Fact (1 < p ^ n) := ⟨Nat.one_lt_pow hn.ne' (Fact.out : p.Prime).one_lt⟩
  obtain ⟨ω₁, hω₁⟩ := existsSurjectiveInjEq hXY 1 0
  obtain ⟨dimInProof_29, hSubalgebraIdentity_6⟩ := existsSurjectiveInjEq hXY 0 1
  have hα : IsUnit α := by
    apply isUnitInProof_10
    have h := hu ω₁
    rw [hL ω₁, hω₁.1, hω₁.2] at h
    simp only [mul_one, mul_zero, add_zero] at h
    rw [h, zModIdentity_8 (1 : ZMod (p ^ n)), ZMod.val_one]
    simp
  obtain ⟨k, hk⟩ : ∃ k : ZMod (p ^ n), β = (p : ZMod (p ^ n)) * k := by
    apply xEqZMod
    have h := hu dimInProof_29
    rw [hL dimInProof_29, hSubalgebraIdentity_6.1, hSubalgebraIdentity_6.2] at h
    simp only [mul_one, mul_zero, zero_add] at h
    rw [h, zModIdentity_8 (0 : ZMod (p ^ n)), ZMod.val_zero]
    simp
  have hUnitEqValInvMul : ((hα.unit⁻¹ : (ZMod (p ^ n))ˣ) : ZMod (p ^ n)) * α = 1 := hα.val_inv_mul
  have h1 : ∀ m, ∀ μ ∈ windowRange p, b (m + ((1 : Fin 2) : ℕ)) μ ≤ e m μ := fun m μ hμ => by
    simpa using (hint m μ hμ).2
  have s1 := spanRangeIdentity_4 S hb he 1 h1 hα.unit k hXY
  have hUnitIdentity_3 : (fun ω => (hα.unit : ZMod (p ^ n)) * X ω + (p : ZMod (p ^ n)) ^ ((1 : Fin 2) : ℕ) * k * Y ω) =
      natDegreeNeEval (g 0) ![E₁, E₂] := by
    funext ω
    rw [hL ω, hk]
    simp only [IsUnit.unit_spec, Fin.val_one, pow_one]
  rw [hUnitIdentity_3] at s1
  have hAevalIdentity_19 : IsUniformLocal (pairVariables Y (natDegreeNeEval (g 0) ![E₁, E₂])) := by
    refine IsUniformLocal.surjectiveHasRightInverse hXY fun ω ω' => ?_
    simp only [pairVariables, Prod.mk.injEq, hL]
    constructor
    · rintro ⟨hx, hy⟩
      exact ⟨hy, by rw [hx, hy]⟩
    · rintro ⟨hy, hx⟩
      refine ⟨?_, hy⟩
      have h2 : α * X ω = α * X ω' := by
        rw [hy] at hx
        linear_combination hx
      have h3 := congrArg (fun t => ((hα.unit⁻¹ : (ZMod (p ^ n))ˣ) : ZMod (p ^ n)) * t) h2
      simpa [← mul_assoc, hUnitEqValInvMul] using h3
  have hIsUnitIdentity_3 : IsUnit (((hα.unit⁻¹ : (ZMod (p ^ n))ˣ) : ZMod (p ^ n)) * (α * δ - β * γ)) :=
    (Units.isUnit _).mul hdetImpl
  have h0 : ∀ m, ∀ μ ∈ windowRange p, e (m + ((0 : Fin 2) : ℕ)) μ ≤ b m μ := fun m μ hμ => by
    simpa using (hint m μ hμ).1
  have s2 := spanRangeIdentity_4 S he hb 0 h0 hIsUnitIdentity_3.unit (γ * ((hα.unit⁻¹ : (ZMod (p ^ n))ˣ) : ZMod (p ^ n))) hAevalIdentity_19
  have hUnitGt_2 : (fun ω => (hIsUnitIdentity_3.unit : ZMod (p ^ n)) * Y ω + (p : ZMod (p ^ n)) ^ ((0 : Fin 2) : ℕ) *
      (γ * ((hα.unit⁻¹ : (ZMod (p ^ n))ˣ) : ZMod (p ^ n))) * natDegreeNeEval (g 0) ![E₁, E₂] ω) = natDegreeNeEval (g 1) ![E₁, E₂] := by
    funext ω
    simp only [IsUnit.unit_spec, Fin.val_zero, pow_zero, one_mul, hL ω, hL' ω]
    linear_combination (δ * Y ω + γ * X ω) * hUnitEqValInvMul
  rw [hUnitGt_2] at s2
  show spanRange S n b X ⊞₂ spanRange S n e Y = _
  rw [← s1, boxMidIdentityEq, ← s2, boxMidIdentityEq]

end ZeroFreeHalfPlane.Cone
