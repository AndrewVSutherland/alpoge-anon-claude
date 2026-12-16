module
public import P.ResidueConePoints.ProfileSpans.LabSpanRange
public import P.GaloisReductionEstimates.LiftingModels.Surjective

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane.Cone
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem existsSurjectiveInjEq {E₁ E₂ : MixedSampleSpace → ZMod (p ^ n)} (h : IsUniformLocal (pairVariables E₁ E₂)) (x y : ZMod (p ^ n)) :
    ∃ ω, E₁ ω = x ∧ E₂ ω = y := by
  obtain ⟨ω, hω⟩ := IsUniformLocal.surjective h (x, y)
  simp only [pairVariables, Prod.mk.injEq] at hω
  exact ⟨ω, hω.1, hω.2⟩

theorem isUnitIdentity_2 (g : Matrix (Fin 2) (Fin 2) (ZMod (p ^ n))) (hg : IsUnit g.det)
    (E₁ E₂ : MixedSampleSpace → ZMod (p ^ n)) (v : OnePoint (ZMod p)) :
    ∃ α β γ δ : ZMod (p ^ n),
      (∀ ω, natDegreeNeEval (g 0) ![E₁, E₂] ω = α * onePointZMod E₁ E₂ v ω + β * onePointZMod_2 E₁ E₂ v ω) ∧
      (∀ ω, natDegreeNeEval (g 1) ![E₁, E₂] ω = γ * onePointZMod E₁ E₂ v ω + δ * onePointZMod_2 E₁ E₂ v ω) ∧
      IsUnit (α * δ - β * γ) := by
  rw [Matrix.det_fin_two] at hg
  induction v using OnePoint.rec with
  | infty =>
    refine ⟨g 0 1, g 0 0, g 1 1, g 1 0, fun ω => ?_, fun ω => ?_, ?_⟩
    · simp [natDegreeNeEval, onePointZMod, onePointZMod_2, Fin.sum_univ_two]
      ring
    · simp [natDegreeNeEval, onePointZMod, onePointZMod_2, Fin.sum_univ_two]
      ring
    · have : g 0 1 * g 1 0 - g 0 0 * g 1 1 = -(g 0 0 * g 1 1 - g 0 1 * g 1 0) := by ring
      rw [this]
      exact hg.neg
  | coe s =>
    refine ⟨g 0 0, g 0 1 - g 0 0 * (s.val : ZMod (p ^ n)), g 1 0, g 1 1 - g 1 0 * (s.val : ZMod (p ^ n)),
      fun ω => ?_, fun ω => ?_, ?_⟩
    · simp [natDegreeNeEval, onePointZMod, onePointZMod_2, Fin.sum_univ_two]
      ring
    · simp [natDegreeNeEval, onePointZMod, onePointZMod_2, Fin.sum_univ_two]
      ring
    · have : g 0 0 * (g 1 1 - g 1 0 * (s.val : ZMod (p ^ n))) - (g 0 1 - g 0 0 * (s.val : ZMod (p ^ n))) * g 1 0 =
          g 0 0 * g 1 1 - g 0 1 * g 1 0 := by ring
      rw [this]
      exact hg

theorem zModIdentity_8 (x : ZMod (p ^ n)) : digitAt p 0 x = (x.val : ZMod p) := by
  simp [digitAt]

theorem isUnitInProof_10 (x : ZMod (p ^ n)) (hx : digitAt p 0 x ≠ 0) : IsUnit x := by
  rw [zModIdentity_8] at hx
  have hp : p.Prime := Fact.out
  have hnd : ¬ p ∣ x.val := fun h => hx ((ZMod.natCast_eq_zero_iff x.val p).2 h)
  have hcop : Nat.Coprime x.val (p ^ n) :=
    Nat.Coprime.pow_right n ((Nat.coprime_comm).1 ((Nat.Prime.coprime_iff_not_dvd hp).2 hnd))
  have := (ZMod.isUnit_iff_coprime x.val (p ^ n)).2 hcop
  rwa [ZMod.natCast_zmod_val] at this

theorem xEqZMod (x : ZMod (p ^ n)) (hx : digitAt p 0 x = 0) : ∃ k : ZMod (p ^ n), x = (p : ZMod (p ^ n)) * k := by
  rw [zModIdentity_8] at hx
  obtain ⟨k, hk⟩ := (ZMod.natCast_eq_zero_iff x.val p).1 hx
  refine ⟨(k : ZMod (p ^ n)), ?_⟩
  rw [← ZMod.natCast_zmod_val x, hk]
  push_cast
  rfl

end ZeroFreeHalfPlane.Cone
