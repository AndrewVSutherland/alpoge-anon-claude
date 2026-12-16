module
public import P.GaloisReductionEstimates.FiltrationReduction.CurRes

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.CurDistTriangleLeftTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction BinaryForms ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {w : PairMemDomUpperData L} {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {carrierInProof_13 carrierInProof_14 : Type} [Fintype carrierInProof_13] [DecidableEq carrierInProof_13] [Fintype carrierInProof_14] [DecidableEq carrierInProof_14] {N : ℕ} [NeZero N]
  {AlgebraicNumbersImpl : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (AlgebraicNumbersImpl γ)] {C : Type} [Fintype C] [DecidableEq C] {p : valuationSubringInProof L}

theorem distBound_24 (D : NeZeroAlgebraicNumbersCurData w sc g c σ₀ carrierInProof_13 carrierInProof_14 N AlgebraicNumbersImpl C p) (m : 𝓞 L) (isHomogeneousGt : D.divisorsImage.τ • m ∈ D.F)
    (hm0 : p.1.ι (D.divisorsImage.τ • m) = 0) (hh : Real.log (1 + NumberField.house (m : L)) ≤ sc.T ^ 2)
    (V₀ V₁ : MixedSampleSpace → 𝓞 L) (locInl : Loc V₀) (hV₁ : Loc V₁)
    (h₀ : eventProbability (fun o => V₀ o ≠ D.divisorsImage.V none o) ≤ sc.τ / 4)
    (h₁ : eventProbability (fun o => V₁ o ≠ D.divisorsImage.V none o + m * D.divisorsImage.V (some (.inr ())) o) ≤ sc.τ / 4) (x x' : w.W.M.F)
    (hx : w.SubmoduleZModCondition sc D.divisorsImage.a (fun α => α.elim V₀ fun γ => w.submoduleInProof_5 1 (D.divisorsImage.U γ)) x)
    (hx' : w.SubmoduleZModCondition sc D.divisorsImage.a (fun α => α.elim V₁ fun γ => w.submoduleInProof_5 1 (D.divisorsImage.U γ)) x') :
    dist (w.resInProof p x') (w.resInProof p x) ≤ 2 * D.curInProof := by
  have hz : p.1.ι (D.divisorsImage.τ • m) = p.1.ι (D.divisorsImage.τ • D.ul D.c₀) := by
    rw [hm0, D.hValueEqZero, _root_.smul_zero, map_zero]
  have hz0Impl : p.1.ι (D.divisorsImage.τ • (0 : 𝓞 L)) = p.1.ι (D.divisorsImage.τ • D.ul D.c₀) := by
    rw [D.hValueEqZero]
  have hum : ∀ v', D.divisorsImage.τ • m ≠ (D.cur.cN v' : 𝓞 L) := by
    intro v' h
    exact D.cur.hFNotMem v' (h ▸ isHomogeneousGt)
  have hu0 : ∀ v', D.divisorsImage.τ • (0 : 𝓞 L) ≠ (D.cur.cN v' : 𝓞 L) := by
    intro v' h
    rw [_root_.smul_zero] at h
    have h1 := (D.cur.hAddBound v').2
    have h2 : D.cur.cN v' = 0 := by exact_mod_cast h.symm
    omega
  have listHeightLog : Real.log (1 + NumberField.house ((0 : 𝓞 L) : L)) ≤ sc.T ^ 2 := by
    have h0 : NumberField.house ((0 : 𝓞 L) : L) = 0 := by simp [NumberField.house]
    rw [h0, add_zero, Real.log_one]
    positivity
  have e₁ := D.distBound_32 m hum hh D.c₀ hz V₁ hV₁ h₁ x' hx'
  have e₀ := D.distBound_32 0 hu0 listHeightLog D.c₀ hz0Impl V₀ locInl (by simpa using h₀) x hx
  calc dist (w.resInProof p x') (w.resInProof p x)
      ≤ dist (D.submonoidEndRes.ringHomBound (D.mvPolynomialEqAeval D.c₀)) (w.resInProof p x') + dist (D.submonoidEndRes.ringHomBound (D.mvPolynomialEqAeval D.c₀)) (w.resInProof p x) :=
        dist_triangle_left _ _ _
    _ ≤ D.curInProof + D.curInProof := add_le_add e₁ e₀
    _ = 2 * D.curInProof := by ring

end ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.CurDistTriangleLeftTheory
