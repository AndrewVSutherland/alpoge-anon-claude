module
public import P.GaloisGeometryBaseChange.RestrictionOfScalars.MatrixDistinct
public import P.GaloisGeometryBaseChange.IntegralBasisCoordinates.NormEqZeroIffCondition

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework

namespace NumberFieldBasisFinrankActData
variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  {b : Module.Basis D ℚ L} {A : ArithmeticGaussianGeometry} (evalIdentity_4 : NumberFieldBasisFinrankActData L b A) (ω : Module.Basis D ℤ (𝓞 L))
  {κ : Type} [Fintype κ] [DecidableEq κ]

theorem evalIdentityEqPadicValInt (hb : ∀ j, b j = (ω j : L)) (deg : ArakelovDegree A) (ℓ : Nat.Primes) (S : evalIdentity_4.W.M.Sub κ)
    (hS : evalIdentity_4.W.IsStepGenerated S) (a : 𝓞 L) (ha : a ≠ 0) :
    evalIdentity_4.matrixEvalIdentity_2 ω ℓ a S = (padicValInt ℓ (Algebra.norm ℤ a) : ℝ≥0∞) * ENNReal.ofReal (FiniteMassSubmoduleSystem.rank S) := by
  classical
  haveI : Fact (ℓ : ℕ).Prime := ⟨ℓ.2⟩
  have hLogEqLogPos : 0 < Real.log (ℓ : ℕ) := Real.log_pos (by exact_mod_cast ℓ.2.one_lt)
  have hlg : 0 ≤ FiniteMassSubmoduleSystem.rank S := FiniteMassSubmoduleSystem.valueNonneg_5 S
  have hd : (Module.finrank ℚ L : ℝ) = Fintype.card D := by
    rw [Module.finrank_eq_card_basis b]
  have hDPos : (0 : ℝ) < Fintype.card D := by
    rw [← hd]; exact_mod_cast Module.finrank_pos
  obtain ⟨C, hC⟩ := evalIdentity_4.matrixDistinct_5 ω hb deg S hS
  set χ : 𝓞 L → ℝ := fun x => Real.log (ℓ : ℕ) * (evalIdentity_4.matrixEvalIdentity_2 ω ℓ x S).toReal with linearMapCharpoly
  have hχ : NormEqZeroIffCondition χ := by
    intro x y hx hy
    simp only [linearMapCharpoly]
    rw [evalIdentity_4.evalIdentityIdentity_22 ω hb ℓ x y hx hy S,
      ENNReal.toReal_add (evalIdentity_4.evalIdentityNeTop ω hb ℓ x hx S) (evalIdentity_4.evalIdentityNeTop ω hb ℓ y hy S)]
    ring
  have hnn : ∀ x : 𝓞 L, x ≠ 0 → 0 ≤ χ x := fun x _ =>
    mul_nonneg hLogEqLogPos.le ENNReal.toReal_nonneg
  have hupImpl : ∀ x : 𝓞 L, x ≠ 0 →
      χ x ≤ (Fintype.card D * FiniteMassSubmoduleSystem.rank S) * Real.log (NumberField.house (x : L)) + C := by
    intro x hx
    have hw : A.IsStepGenerated (evalIdentity_4.e κ S) := evalIdentity_4.submoduleSystemFinrank S hS
    have hs := deg.summable (idealMemAdjoin ω (x • (1 : Matrix κ κ (𝓞 L)))) (evalIdentity_4.e κ S) hw
    have hsum := A.summableGtLog hs
    have hle : Real.log (ℓ : ℕ) * A.localImageDefect ℓ (idealMemAdjoin ω (x • (1 : Matrix κ κ (𝓞 L)))) (evalIdentity_4.e κ S) ≤
        A.globalImageDefect (idealMemAdjoin ω (x • (1 : Matrix κ κ (𝓞 L)))) (evalIdentity_4.e κ S) :=
      hsum.le_tsum ℓ (fun j _ => mul_nonneg (Real.log_nonneg (by exact_mod_cast j.2.one_lt.le))
        (by rw [A.toRealIdentity]; exact ENNReal.toReal_nonneg))
    have h1 : χ x = Real.log (ℓ : ℕ) * A.localImageDefect ℓ (idealMemAdjoin ω (x • (1 : Matrix κ κ (𝓞 L)))) (evalIdentity_4.e κ S) := by
      simp only [linearMapCharpoly]; rw [A.toRealIdentity]; rfl
    rw [h1]
    exact hle.trans (hC x hx)
  have hint : ∀ q : ℤ, q ≠ 0 →
      χ (q : 𝓞 L) = (Fintype.card D * FiniteMassSubmoduleSystem.rank S) * (padicValInt ℓ q : ℝ) * Real.log (ℓ : ℕ) := by
    intro q hq
    simp only [linearMapCharpoly]
    rw [evalIdentity_4.evalIdentityEqENNReal ω ℓ q hq S, ENNReal.toReal_ofReal (by positivity)]
    ring
  have key := hχ.aNePadicValInt_2 (ℓ := (ℓ : ℕ)) hnn hupImpl hint a ha
  simp only [linearMapCharpoly] at key
  rw [hd] at key
  have hT : (evalIdentity_4.matrixEvalIdentity_2 ω ℓ a S).toReal =
      (padicValInt ℓ (Algebra.norm ℤ a) : ℝ) * FiniteMassSubmoduleSystem.rank S := by
    have h2 : Real.log (ℓ : ℕ) * (evalIdentity_4.matrixEvalIdentity_2 ω ℓ a S).toReal =
        Real.log (ℓ : ℕ) * ((padicValInt ℓ (Algebra.norm ℤ a) : ℝ) * FiniteMassSubmoduleSystem.rank S) := by
      rw [key]; field_simp
    exact mul_left_cancel₀ hLogEqLogPos.ne' h2
  rw [← ENNReal.ofReal_toReal (evalIdentity_4.evalIdentityNeTop ω hb ℓ a ha S), hT,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]

end NumberFieldBasisFinrankActData

end ZeroFreeHalfPlane.Field
