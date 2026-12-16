import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.SubmoduleCondition
import P.EffectiveAbelianVarieties.ComplexTori.LawMvPolynomialIsWeightedData
import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.IsOpenEmbeddingAway

namespace subgroupInProof_3.J

open Matrix AlgebraicNumberSetting ComplexTori ComplexTori.T ChartsAndUniformization ThetaCharacteristics.K Filter Topology
open scoped ComplexOrder
variable {g : ℕ} {Ω H : Matrix (Fin g) (Fin g) ℂ} {Λ : AddSubgroup (Fin g → ℂ)} {σ : RingAut ℂ} {M : snocLast}
  {e : AlgebraicNumbers →+* ℂ} {A : Type} [AddCommGroup A] {K : AddSubgroup (V (Fin g))}
  {G : AddSubgroup ((Fin g → ℂ) × V (Fin g))}

structure expSym (Ω : Matrix (Fin g) (Fin g) ℂ) (σ : RingAut ℂ) (Λ : AddSubgroup (Fin g → ℂ))
    (K : AddSubgroup (V (Fin g))) (G : AddSubgroup ((Fin g → ℂ) × V (Fin g))) : Prop where
  sg : subringMvPolynomial Ω
  weierstrassPIdentity : PeriodPairMatrixPrimData Λ
  le : K ≤ addSubgroupInProof g ∧ ∃ m : ℕ, m ≠ 0 ∧ ∀ l ∈ addSubgroupInProof g, m • l ∈ K
  left : ∀ z, ∃ a, (z, a) ∈ G
  right : ∀ a, ∃ z, (z, a) ∈ G
  fst : ∀ z, (z, 0) ∈ G ↔ z ∈ Λ
  snd : ∀ a, (0, a) ∈ G ↔ a ∈ K
  differentiableAtGtTop : ∀ x, ∃ q : (Fin g → ℂ) → toLexInProof (Fin g) 4 → ℂ, ∀ᶠ z in 𝓝 x, DifferentiableAt ℂ q z ∧
    ∀ a, (z, a) ∈ G → ∃ c : ℂ, (fun b => σ (inlIdentity 4 Ω a b)) = c • q z

def DifferentiableAtInlIdentityCondition (Ω : Matrix (Fin g) (Fin g) ℂ) (j : V (Fin g) →+ A) (σ : RingAut ℂ) (φ : A → A) : Prop :=
  ∀ x, ∃ q : (Fin g → ℂ) → toLexInProof (Fin g) 4 → ℂ, ∀ᶠ z in 𝓝 x, DifferentiableAt ℂ q z ∧
    ∀ a a', φ (j a) = j a' → mapsToIdentity Ω a' = z → ∃ c : ℂ, (fun b => σ (inlIdentity 4 Ω a b)) = c • q z

structure ValuationMvPolynomialCondition (Ω : Matrix (Fin g) (Fin g) ℂ) (j : V (Fin g) →+ A)
    (φ : AlgebraicNumberSetting.submoduleMatrix_2 (e '' M) →* Module.End ℤ A) : Prop where
  sg : subringMvPolynomial Ω
  ker : j.ker ≤ addSubgroupInProof g ∧ ∃ m : ℕ, m ≠ 0 ∧ ∀ l ∈ addSubgroupInProof g, j (m • l) = 0
  mem : ∀ σ a, φ σ (j a) ∈ j.range
  tor : ∀ (n : ℕ) y, n ≠ 0 → n • y = 0 → ∃ S : Finset AlgebraicNumbers, ∀ σ : AlgebraicNumberSetting.submoduleMatrix_2 (e '' M),
    (∀ z ∈ S, σ.1 (e z) = e z) → φ σ y = y
  differentiableAtGtTop : ∀ σ, DifferentiableAtInlIdentityCondition Ω j σ.1 (φ σ)

structure IsOpenIsConnectedCondition {n : Type} [Fintype n] [DecidableEq n] (E : ℚ → AlgebraicNumbers) (θ : ZmultiplesCarrier n → AlgebraicNumbers)
    (Φ : DualCondition M →* AddMonoid.End (ZmultiplesCarrier n ⧸ submoduleInProof_19 n)) : Prop where
  law : ∀ g (N : ℕ), N ≠ 0 → ∃ U, SubmoduleCondition_5 E θ g.1 N U ∧ ∀ a : ZmultiplesCarrier n, N • a ∈ submoduleInProof_19 n → Φ g a = U a
  cont : ∀ N : ℕ, N ≠ 0 → ∃ S : Finset AlgebraicNumbers, ∀ g : DualCondition M, (∀ z ∈ S, g.1 z = z) →
    ∀ y, N • y = 0 → Φ g y = y

end subgroupInProof_3.J
