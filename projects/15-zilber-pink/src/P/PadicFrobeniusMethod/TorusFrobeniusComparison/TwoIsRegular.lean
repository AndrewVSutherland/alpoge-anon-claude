import P.PadicFrobeniusMethod.WeightSupportedMatrices.JacobsonFactorial
import P.PadicFrobeniusMethod.EffectiveSizeLevels.AnalyticAtFderivCondition
import P.PadicFrobeniusMethod.EffectiveSizeLevels.MatrixSubring3
import P.PadicFrobeniusMethod.FormalEtaleness.MvPowerSeriesConstantCoeff
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.EffectiveWitnesses.MvPolynomialCarrier_2]
set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicEtaleCharts.GMemOfEqOfMemTheory
open Matrix PadicFrobenius PadicFrobenius.FrobeniusMatrices
open SubgroupZModCondition (SingleSubmoduleSpanCoprimeData)
open Lie (IsUnitCondition)
open ChevalleyGroups (G submoduleInProof_7 StdIsUnitSepData)
variable {n l p c : ℕ} {H : SingleSubmoduleSpanCoprimeData n l} {μ : Fin l → ℤ} {Λ : ChevalleyGroups.LtImpl l} {A B : Type} [CommRing A] [CommRing B] {g g' : FlipCondition n A}
theorem matrixGtPolynomial (h : ChevalleyGroups.MvPolynomialTopCondition_3) (σ : ChevalleyGroups.Std H) : PureShimuraBounds.Y.matrixInProof_7 ((PureShimuraBounds.Y.subringInProof_5 n).depGt ((PureShimuraBounds.Y.subringInProof_5 l).depGt (PureShimuraBounds.Y.subringInProof_5 H))) (PureShimuraBounds.Y.mvPolynomialInProof_3 2) PureShimuraBounds.Y.subringInProof_5 fun c => 0 < c ∧ polynomialInProof_3 H c := by
  obtain ⟨c, c0, hc⟩ := h n l H σ
  obtain ⟨𝒟, -, hD⟩ := hc ⊤
  obtain ⟨c', -, existsIsUnitFactorial⟩ := σ.matrixSubring_3
  refine ⟨c + c', by omega, existsIsUnitFactorial _ (by omega), fun R _ _ u g a F _ f hf => ?_⟩
  have γ := (existsIsUnitFactorial _ (by omega) R u).1
  have v : IsUnit (c.factorial : R) := isUnitFactorial (by omega) u
  obtain ⟨δ, ⟨d, k, hk, e⟩, -⟩ := (hD R (subalgebraSubring v) g).1 a
  obtain ⟨δ₁, ⟨d₁, k₁, hk₁, e₁⟩, -⟩ := (hD R (subalgebraSubring v) 1).1 (isUnitOneDiagonal (Λ := ⊤)).1
  rw [ChevalleyGroups.valuationIdentityIdentity_5 γ.two] at hk hk₁
  have t : ∀ {δ : FlipCondition n ℤ} {g k : FlipCondition n R}, (c.factorial : R) • g = δ.map Int.cast * k →
      (c.factorial : F) • g.map f = δ.map Int.cast * k.map f := fun e => Matrix.ext fun i j => by
    simpa [mul_apply] using congrArg f (congrFun₂ e i j)
  obtain rfl : δ = δ₁ := ((hD F (subalgebraSubring (isUnitFactorial_3 v f)) _).1 (mapMatrixInProof_2 a f)).unique
    ⟨d, _, ChevalleyGroups.valuationIdentityIdentity_5 (γ.map f).two ▸ ChevalleyGroups.mapMatrixMemTop f γ.two hk, t e⟩
    ⟨d₁, _, ChevalleyGroups.valuationIdentityIdentity_5 (γ.map f).two ▸ mul_mem (ChevalleyGroups.mapMatrixMemTop f γ.two hk₁) hf, by
      rw [RingHom.mapMatrix_apply, ← Matrix.mul_assoc, ← t e₁, Matrix.map_one _ (map_zero f) (map_one f), smul_mul_assoc, one_mul]⟩
  obtain ⟨k', hk', e', -⟩ := γ.toTwoFamGenSymData.mulEqOne hk₁
  have : g = k' * k := gIdentity_2 v.isRegular (by
    rw [e, ← one_mul (k' * k), ← smul_mul_assoc, e₁, mul_assoc, ← mul_assoc k₁, e', one_mul])
  exact this ▸ mul_mem hk' hk
theorem twoInProof_6 (h : ChevalleyGroups.MvPolynomialTopCondition_3) : MvPolynomialTopCondition_84 := fun _ _ _ σ => let (.intro (b := _) c ⟨c0, κ⟩) := matrixGtPolynomial h σ
  ⟨c, c0, fun _ _ _ hp hc _ _ _ _ _ j a _ _ f hf =>
    ⟨a, fun _ _ f' => (κ.mvPolynomialEqAdjoin (isUnitFactorial_2 hp hc j) a f').2 ((κ.mvPolynomialEqAdjoin (isUnitFactorial_2 hp hc j) a f).1 hf)⟩⟩
end PureShimura.PadicEtaleCharts.GMemOfEqOfMemTheory
