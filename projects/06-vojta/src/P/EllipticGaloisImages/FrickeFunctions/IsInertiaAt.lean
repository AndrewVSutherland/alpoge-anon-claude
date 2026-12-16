module
public import P.EllipticGaloisImages.ProductFormula.NumberFieldPrimeCondition

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

section primeAlgebraicNumbers

variable {F : Type} [Field F] [NumberField F]

def heightOneSpectrum_19 (M p : ℕ) (j : F) : Set (HeightOneSpectrum (𝓞 F)) :=
  {v | vAdd v (6 * p : F) = 0 ∧
    ((0 < -vAdd v j ∧ -vAdd v j < M) ∨ (0 < vAdd v j ∧ ¬ (3 : ℤ) ∣ vAdd v j) ∨
      (0 < vAdd v (j - 1728) ∧ ¬ (2 : ℤ) ∣ vAdd v (j - 1728)))}

variable {L : Type} [Field L] [NumberField L] [Algebra F L]

def AsIdealComapCondition (w : HeightOneSpectrum (𝓞 L)) (v : HeightOneSpectrum (𝓞 F)) : Prop :=
  w.asIdeal.comap (algebraMap (𝓞 F) (𝓞 L)) = v.asIdeal

noncomputable def asIdealRamificationIdx (w : HeightOneSpectrum (𝓞 L)) : ℕ :=
  w.asIdeal.ramificationIdx (𝓞 F)

def IsInertiaAtImpl (w : HeightOneSpectrum (𝓞 L)) (σ : L ≃ₐ[F] L) : Prop :=
  ∀ x : L, w.valuation L x ≤ 1 → w.valuation L (σ x - x) < 1

end primeAlgebraicNumbers

section Torsion

variable {F L : Type} [Field F] [Field L] [Algebra F L]

open Classical in
def WeierstrassCurveAffineCondition {W : WeierstrassCurve F} {p : ℕ}
    (e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point) (σ : L ≃ₐ[F] L)
    (M : Matrix (Fin 2) (Fin 2) (ZMod p)) : Prop :=
  ∀ v, WeierstrassCurve.Affine.Point.map (W' := W) (σ : L →ₐ[F] L) (e v) = e (M.mulVec v)

open Classical in
def subgroupZMod_28 {W : WeierstrassCurve F} {p : ℕ}
    (e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point) :
    Subgroup (GL (Fin 2) (ZMod p)) :=
  Subgroup.closure {g | ∃ σ : L ≃ₐ[F] L, WeierstrassCurveAffineCondition e σ (g : Matrix (Fin 2) (Fin 2) (ZMod p))}

end Torsion

open Classical in
structure NumberFieldMvPolynomialCondition (F L : Type) [Field F] [Field L] [Algebra F L] (W : WeierstrassCurve F) (p : ℕ)
    (ι : L →+* ℂ) (ζ : L) where
  e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point
  injectiveInProof_7 : Function.Injective e
  hTMemRange : ∀ T, p • T = 0 → T ∈ e.range
  τ : ℍ
  lattice : ∃ Λ : PeriodPair, CorollariesCondition_2 (W.map (ι.comp (algebraMap F L))) Λ ∧
    (τ : ℂ) = Λ.ω₁ / Λ.ω₂ ∧ ∀ v, v ≠ 0 → ι ((e v).xRep 0) =
      Λ.weierstrassP (((v 0).val * Λ.ω₂ - (v 1).val * Λ.ω₁) / p) - ι (algebraMap F L W.b₂) / 12
  cyclotomic : ∀ (σ : L ≃ₐ[F] L) (M : Matrix (Fin 2) (Fin 2) (ZMod p)),
    WeierstrassCurveAffineCondition e σ M → σ ζ = ζ ^ M.det.val

def ZModTraceCondition {p : ℕ} (ψ M₁ M₂ : Matrix (Fin 2) (Fin 2) (ZMod p)) : Prop :=
  ψ * M₁ = M₂ * ψ ∨ (M₁ = M₂ ∧ ∃ c : ZMod p,
    M₁ * ((2 : ZMod p) • ψ - ψ.trace • 1) = c • (((2 : ZMod p) • ψ - ψ.trace • 1) * M₁))

def heightOneSpectrum_17 {F : Type} [Field F] [NumberField F] (M p : ℕ) (j₁ j₂ : F) :
    Set (HeightOneSpectrum (𝓞 F)) :=
  {v | vAdd v (6 * p : F) = 0 ∧ -(M : ℤ) < vAdd v j₁ ∧ -(M : ℤ) < vAdd v j₂ ∧
    (VAddCondition_2 v j₁ ∨ VAddCondition_2 v j₂)}

noncomputable def corollariesInProof_25 (p : ℕ) : ℝ := ⌊(p : ℝ) ^ (1 / 4 : ℝ) / 3⌋₊ / 3

noncomputable def corollariesInProof_26 (p : ℕ) : ℝ := (p : ℝ) ^ (1 / 2 : ℝ) / 10

end Corollaries
