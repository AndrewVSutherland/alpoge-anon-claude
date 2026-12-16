module
public import P.EllipticGaloisImages.LargeImageFrames.Frame

@[expose] public section

namespace Corollaries.LargeModPImage

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

def corollariesInProof_137 {K : Type} [Field K] (k : Fin 3) (c₄ c₆ b₂ x : K) : K :=
  match k with
  | 0 => c₄ * c₆ * (x + b₂ / 12) / ((c₄ ^ 3 - c₆ ^ 2) / 1728)
  | 1 => c₄ ^ 2 * (x + b₂ / 12) ^ 2 / ((c₄ ^ 3 - c₆ ^ 2) / 1728)
  | 2 => c₆ * (x + b₂ / 12) ^ 3 / ((c₄ ^ 3 - c₆ ^ 2) / 1728)

theorem finCasesMapDivEq {K K' : Type} [Field K] [Field K'] (f : K →+* K') (k : Fin 3) (c₄ c₆ b₂ x : K) :
    f (corollariesInProof_137 k c₄ c₆ b₂ x) = corollariesInProof_137 k (f c₄) (f c₆) (f b₂) (f x) := by
  fin_cases k <;> simp [corollariesInProof_137, map_div₀, map_ofNat]

variable {p : ℕ} [Fact p.Prime]

theorem valueEqZero_210 (k : Fin 3) (τ : ℍ) : periodPair_2 k p 0 τ = 0 := by
  fin_cases k <;> simp [periodPair_2, periodPairWeierstrassP, elimCexp, PeriodPair.weierstrassP_zero]

def MulVecCondition (σ : ℂ ≃+* ℂ) (τ₁ τ₂ : ℍ) (S : Matrix (Fin 2) (Fin 2) (ZMod p)) : Prop :=
  ∀ k v, σ (periodPair_2 k p v τ₁) = periodPair_2 k p (S.mulVec v) τ₂

def DetCondition_6 (σ : ℂ ≃+* ℂ) (τ₁ τ₂ : ℍ) (S : Matrix (Fin 2) (Fin 2) (ZMod p)) : Prop :=
  σ (zModStdAddChar p) = zModStdAddChar p ^ S.det.val ∧ MulVecCondition σ τ₁ τ₂ S

structure WeierstrassCurvePrimeNumberFieldData {F : Type} [Field F] (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime] (L : Type)
    [Field L] [NumberField L] where
  ι : L →+* ℂ
  ζ : L
  τ : (F →+* L) → ℍ
  ξ : (F →+* L) → Fin 3 → (Fin 2 → ZMod p) → L
  S : (L ≃ₐ[ℚ] L) → (F →+* L) → Matrix (Fin 2) (Fin 2) (ZMod p)
  detIdentityLeM : IsGalois ℚ L
  embeds : Nonempty (F →+* L)
  root : ι ζ = zModStdAddChar p
  invariant : ∀ a, ι (a (W.c₄ ^ 3 / W.Δ)) = modularFormDiscriminant (τ a)
  hPeriodPairIdentity : ∀ a k v, ι (ξ a k v) = periodPair_2 k p v (τ a)
  basis : ∀ a, ∃ e : (Fin 2 → ZMod p) →+ (W.map (ι.comp a)).toAffine.Point, Function.Injective e ∧
    (∀ T, p • T = 0 → T ∈ e.range) ∧ ∀ k v, v ≠ 0 →
      periodPair_2 k p v (τ a) = corollariesInProof_137 k (ι (a W.c₄)) (ι (a W.c₆)) (ι (a W.b₂)) ((e v).xRep 0)
  conj : ∀ (s : L ≃ₐ[ℚ] L) a, ∃ σ : ℂ ≃+* ℂ, (∀ x, σ (ι x) = ι (s x)) ∧
    DetCondition_6 σ (τ a) (τ ((s : L →+* L).comp a)) (S s a)

end Corollaries.LargeModPImage
