import P.PureShimuraVarieties.LieLattices.ContainsSpecialLinear2
import P.PureShimuraVarieties.LieLattices.Pair
import P.PureShimuraVarieties.LieLattices.Std
import P.PureShimuraVarieties.LieLattices.ModelSequenceOfBlowupsCondition

set_option autoImplicit false
noncomputable section
namespace PureShimura.E
open Matrix Complex NumberField Filter Topology
open SubgroupZModCondition (MatrixSubmoduleArithmeticAction isAlgebraicIff MvPolynomialIsHomogeneousCondition_2 Eqv subringInProof)
open W (aevalIff_2 PrimeMatrixCondition IsStarProjectionCondition PlaceValuationIdentityCondition ForAllDataMatrixCondition ZsImpl EtaleCoordinates KeepKeepData PowLePowRightOneLeTwoCondition)
abbrev snocLast := IntermediateField ℚ ℂ

variable {D : Dt} (C : D.BaseBaseIsAlgebraicYData)
def DualCondition (k : snocLast) (y : MatrixMvPolynomialCondition D.n ℝ) (u : ℕ → FlipCondition D.n ℤ) : Prop := ∃ σ : ℂ ≃+* ℂ, (∀ a ∈ k, σ a = a) ∧ C.SrcTgtCoreConditionToRData σ y y u
def SubfieldExplicitInequalities (D : Dt) : Prop := ∀ a, (∀ y ∈ D.X, ad D.L ℝ y *ᵥ isAdicCompleteIdeal a = 0) → a = 0
def submoduleInProof_6 (D : Dt) : Prop := IsStarProjectionCondition D ∧ PlaceValuationIdentityCondition D ∧ ForAllDataMatrixCondition D
variable (S : EvenAevalIdentityValuationData)

def NumberFieldPrimeCondition : Prop := ∀ D, Top.CastAddCondition D → ∃ c : ℕ, ∀ y k η, (S.C D).subalgebraInProof k y → (S.C D).DerivationMvPolynomialCondition k y η → ∃ r : ℕ, 0 < r ∧
  Real.log r ≤ (Module.finrank ℚ k + η + 2) ^ c ∧ ∀ (N q : ℕ) (O : ValuationSubring ℂ) σ u, 0 < N → q.Prime → ¬ q ∣ r →
    (∀ l : ℕ, l.Prime → l ∣ N → ¬ q ∣ l * Nat.card (GL (Fin D.n) (ZMod l))) → O.valuation (q : ℂ) < 1 →
    (∀ a ∈ O, IsAlgebraic ℚ a → O.valuation (σ a - a) < 1) → (∀ a ∈ k, σ a = a) → (S.C D).SrcTgtCoreConditionToRData σ y y u → expSym N (u N) 1
def MatrixSubmoduleCondition_3 : Prop := ∀ D₁ : Dt, IsStarProjectionCondition D₁ → (¬ ∃ g m, Nonempty (SymplecticEmbeddingZilberPink.UniformlyEncardCondition D₁.L D₁.y₀ g m)) →
  ∃ (D : Dt) (ι : Matrix (Fin D.n) (Fin D₁.n) ℚ) (X : ℕ), Top.SubmoduleForAllDataCondition D (LinearMap.range ι.mulVecLin) ∧ submoduleInProof_6 D ∧ PrimeMatrixCondition D₁ D ι 1 X
def SubalgebraFinrankCondition_2 : Prop := ∀ (D D' : Dt) α, D.Hom D' α → ∃ c : ℕ, ∀ y k η, (S.C D).subalgebraInProof k y → (S.C D).DerivationMvPolynomialCondition k y η →
  ∃ k', k ≤ k' ∧ Module.finrank ℚ k' ≤ c * Module.finrank ℚ k ∧ (S.C D').subalgebraInProof k' (aevalIff_2 α y) ∧
    (S.C D').DerivationMvPolynomialCondition k' (aevalIff_2 α y) ((Module.finrank ℚ k + η + 2) ^ c)
def MinimalValuationPrimesCondition : Prop := ∀ (D : Dt) U y, Minimal (fun V => D.valuationPrimes V y ∧ V ≠ ⊥) U → ∃ (D₁ : Dt) (φ : Matrix (Fin D.n) (Fin D₁.n) ℤ),
  IsStarProjectionCondition D₁ ∧ Lie.RankMatrixCondition D.L D₁.L φ ∧ (∀ x, zeroLocusGt x ∈ U ↔ ∃ x₁, x = φ *ᵥ x₁) ∧ ad D.L ℝ (y - Lie.matrixInProof_65 φ *ᵥ D₁.y₀) * Lie.matrixInProof_65 φ = 0 ∧
    ∀ k, (S.C D).subalgebraInProof k y → ∃ k', k ≤ k' ∧ (S.C D₁).subalgebraInProof k' D₁.y₀ ∧ ∀ σ u u₁, (∀ a ∈ k', σ a = a) → (S.C D).SrcTgtCoreConditionToRData σ y y u →
      (S.C D₁).SrcTgtCoreConditionToRData σ D₁.y₀ D₁.y₀ u₁ → ∀ N, 0 < N → expSym N (u N * φ) (φ * u₁ N)
def IsAlgClosedCondition_2 : Prop := ∀ D₀ : Dt, IsStarProjectionCondition D₀ → ∀ f, ∃ c : ℕ, ∀ (F : snocLast) [NumberField F] [IsTotallyReal F] (j : FlipCondition D₀.n ℚ → F),
  Module.finrank ℚ F ≤ f → j 1 = 1 → (∀ a ∈ W.TrdegOverCondition_2 D₀, ∀ b ∈ W.TrdegOverCondition_2 D₀, j (a + b) = j a + j b ∧ j (a * b) = j a * j b) →
  ∃ (D : Dt) (ι : Matrix (Fin D.n) (Fin D₀.n) ℚ) (X : ℕ) (ω : F →+* FlipCondition D.n ℚ), IsStarProjectionCondition D ∧ D.n ≤ c ∧ PrimeMatrixCondition D₀ D ι 1 X ∧
    X ≤ ((discr F).natAbs + 2) ^ c ∧ Set.range ω = W.TrdegOverCondition_2 D ∧ (∀ a ∈ W.TrdegOverCondition_2 D₀, ι * a = ω (j a) * ι) ∧
    Set.range zeroLocusGt = (Submodule.span ℤ {v | ∃ (b : 𝓞 F) (x : MatrixMvPolynomialCondition D₀.n ℤ), v = ω b *ᵥ ι *ᵥ zeroLocusGt x} : Set (MatrixMvPolynomialCondition D.n ℚ))
def SubmoduleLiftCondition (D : Dt) (M w : ℕ) {r : ℕ} (z : MatrixMvPolynomialCondition D.n ℝ → Fin r → ℂ) (Δ : ℕ) : Prop :=
  (∀ y ∈ D.X, ∀ y' ∈ D.X, SiegelModularVarieties.IdealIndRenameBindData (z y) (z y') → ∃ γ ∈ D.subMembership M, y' = arithmeticAction γ y) ∧
  (∀ M' k f, 0 < M' → D.subringInProof_4 M' (w * k) f → ∃ P : Polynomial (MvPolynomial (Fin r) ℂ), P.Monic ∧
    (∀ m, (P.coeff m).IsHomogeneous ((P.natDegree - m) * k)) ∧ ∀ y ∈ D.X, P.eval₂ (MvPolynomial.eval (z y)) (f y) = 0) ∧
  ∀ k m (f : Fin m → MatrixMvPolynomialCondition D.n ℝ → ℂ), (∀ i, D.subringInProof_4 M k (f i)) → LinearIndependent ℂ (fun i (y : D.X) => f i y) →
    m ≤ Δ * (k + 1) ^ complexDimension D.L D.y₀
def AlgEtaleCoordinatesCondition : Prop := ∀ D₀, submoduleInProof_6 D₀ → ∀ n, ∃ (c : ℕ) (r : Dt → ℕ → ℕ)
  (z : ∀ D M, MatrixMvPolynomialCondition D.n ℝ → Fin (r D M) → ℂ), ∀ D ι X M, IsStarProjectionCondition D → D.n ≤ n → PrimeMatrixCondition D₀ D ι X X → 0 < M → 3 ∣ M → M ≤ X →
  (∃ w, w + r D M ≤ (X + 2) ^ c ∧ SubmoduleLiftCondition D M w (z D M) ((X + 2) ^ c) ∧ ZsImpl D M w ((S.C D).θ M) (z D M)) ∧
  (∀ Ξ : Finset _, ↑Ξ ⊆ D.X → ∃ s 𝔇, EtaleCoordinates D (z D M) Ξ ((X + Real.log (1 + Ξ.card) + 2) ^ c) s 𝔇) ∧
  ∀ D' ι' M', IsStarProjectionCondition D' → PrimeMatrixCondition D₀ D' ι' X X → 0 < M' → 3 ∣ M' → M' ≤ X → ∃ w w' : ℕ, 0 < w ∧ 0 < w' ∧ w + w' ≤ (X + 2) ^ c ∧
    ∀ N : ℕ, 0 < N → ∃ d, d ≠ 0 ∧ PowLePowRightOneLeTwoCondition ((X + Real.log N + 2) ^ c) d ∧ ∀ α, PrimeMatrixCondition D' D α N X → (∀ i k, (α i k).den ∣ N) →
      ∃ j, D'.OpensDifferentiableAtToMulData j ∧ KeepKeepData D'.X ((X + Real.log N + 2) ^ c) d w w' (fun y => j y • z D M (aevalIff_2 α y)) (z D' M')

def PrimeMatrixCondition_10 : Prop := ∀ (n l : ℕ) [Fact l.Prime], ∃ c : ℕ, ∀ (G : Type) [Group G] (ϱ : G →* Matrix (Fin n) (Fin n) ℤ_[l])
  (ξ : Matrix (Fin n) (Fin n) ℤ_[l] →ₗ[ℤ_[l]] ℤ_[l]) (G₂ : Subgroup G) (s : G), G₂.Normal → (∃ g ∈ G₂, ξ (ϱ (s * g)) ≠ 0) →
  ∃ g₁ ∈ G₂, ∃ (N : Subgroup G) (M : ℕ), N.Normal ∧ N ≤ G₂ ∧ N.relIndex G₂ ≠ 0 ∧ N.relIndex G₂ ≤ c ∧
    (∀ g ∈ G₂, (∀ i j, (l : ℤ_[l]) ^ M ∣ (ϱ g - 1) i j) → g ∈ N) ∧ ∀ g ∈ N, ξ (ϱ (s * g₁ * g)) ≠ 0

section
variable {𝔤 𝔰 : Type} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [LieRing 𝔰] [LieAlgebra ℂ 𝔰] (f : 𝔰 →ₗ⁅ℂ⁆ 𝔤)
def commuteCast : Submodule ℂ 𝔤 := ⨅ y : 𝔰, LinearMap.ker (LieAlgebra.ad ℂ 𝔤 (f y))
def valuationBound_9 {r : ℕ} (e : Fin r → 𝔤) (𝓜 : Set 𝔤) : Set (Fin r → ℤ) := {μ | ∃ x ∈ 𝓜, ∀ i, ⁅x, e i⁆ = μ i • e i}
end
def SubalgebraEndCondition_2 : Prop := Lie.LieRingLieAlgebraCondition fun {𝔤 _ _ H _} b => Lie.LieRingLieAlgebraCondition fun {𝔰 _ _ H' _} b' => ∀ (f : 𝔰 →ₗ⁅ℂ⁆ 𝔤) (𝓜 : Set 𝔤), f ≠ 0 →
  H'.map f ≤ H → (∀ x ∈ 𝓜, x ∈ H ∧ LieAlgebra.ad ℂ 𝔤 x ^ 3 = LieAlgebra.ad ℂ 𝔤 x ∧ x ∈ f.range.normalizer) →
  (∃ x ∈ 𝓜, x ∉ commuteCast f) → ¬ Lie.Ab b'.A (valuationBound_9 (fun i => f (b'.e i)) 𝓜) →
  b.A.IsSymm ∧ 4 ≤ Module.finrank ℂ H' ∧ H ≤ f.range.normalizer ∧
    (∀ y, (∀ x ∈ H', ⁅f x, y⁆ = 0) → y ∈ f.range.toSubmodule ⊔ commuteCast f) ∧ ∃ μ ∈ 𝓜, ∃ ν ∈ H, Lie.aevalEqU ν = ⊤ ∧
      Module.finrank ℂ ↥(commuteCast f ⊓ Module.End.eigenspace (LieAlgebra.ad ℂ 𝔤 μ) 1) <
        Module.finrank ℂ ↥(f.range.toSubmodule ⊓ Module.End.eigenspace (LieAlgebra.ad ℂ 𝔤 μ) 1) ∧
      ((μ ∈ f.range ∧ Lie.aevalEqU ((2 : ℂ)⁻¹ • ν) = f.range.toSubmodule ⊔ commuteCast f) ∨
        (LinearMap.ker (LieAlgebra.ad ℂ 𝔤 ν) = f.range.toSubmodule ⊔ H.toSubmodule ∧ Module.finrank ℂ H ≤ 7))

section
variable {l : ℕ} [Fact l.Prime] {n : ℕ}
def subringInProof_13 (ε : ℝ) (A B : FlipCondition n ℚ_[l]) : Prop := ∀ i j, ‖(A - B) i j‖ < ε
def canonicalHeights_3 (α : FlipCondition n ℚ) : FlipCondition n ℚ_[l] := α.map Rat.cast
end
def subfieldInProof_2 (D : Dt) (l M : ℕ) : Set (FlipCondition D.n ℚ) := {α | D.Hom D α ∧ (∃ j, MvPolynomialIsHomogeneousCondition_2 (l ^ j) α) ∧ Eqv l M α 1}
def StdSingleCondition : Prop := ∀ (D : Dt) (l : ℕ) [Fact l.Prime], ∀ Γ ≤ D.subMembership 3,
  (∀ x, ad D.L ℚ x ∈ Submodule.span ℚ {A | ∃ γ ∈ Γ, A = isAlgebraicIff γ.1 - 1}) → ∃ ε > 0, ∀ g : FlipCondition D.n ℚ_[l], Lie.IsUnitCondition D.L g →
    subringInProof_13 ε g 1 → ∀ ε' > 0, ∃ γ ∈ Γ, subringInProof_13 ε' (canonicalHeights_3 (isAlgebraicIff γ.1)) g
def ContinuousUncurryCondition : Prop := ∀ (D : Dt) (l : ℕ) [Fact l.Prime] (M : ℕ) (s : FlipCondition D.n ℚ_[l]) (a : MatrixMvPolynomialCondition D.n ℚ_[l]), 0 < M → M.Coprime l →
  Lie.IsUnitCondition D.L s → (minpoly ℚ_[l] (ad D.L ℚ_[l] a)).Separable → (∀ b, ad D.L ℚ_[l] a *ᵥ b = 0 → s *ᵥ b = b ∧
    ∀ b', ad D.L ℚ_[l] a *ᵥ b' = 0 → ad D.L ℚ_[l] b *ᵥ b' = 0) → ∀ ε > 0, ∃ τ ∈ subfieldInProof_2 D l M, ∃ (j : ℕ) (v v' : FlipCondition D.n ℚ_[l]),
      0 < j ∧ (∃ x ∈ D.X, aevalIff_2 τ x = x) ∧ Lie.IsUnitCondition D.L v ∧ Lie.IsUnitCondition D.L v' ∧ subringInProof_13 ε v 1 ∧ subringInProof_13 ε v' 1 ∧ canonicalHeights_3 τ * v = v * s ^ j * v' ∧
        s * v' = v' * s
def DerivationCondition : Prop := ∀ (D : Dt) (l : ℕ) [Fact l.Prime] (M : ℕ) (Z : MatrixMvPolynomialCondition D.n ℚ_[l]), SubfieldExplicitInequalities D → 0 < M → M.Coprime l →
  IsNilpotent (ad D.L ℚ_[l] Z) → ∀ ε > 0, ∃ α ∈ subfieldInProof_2 D l M, subringInProof_13 ε (canonicalHeights_3 α) (IsNilpotent.exp (ad D.L ℚ_[l] Z))

def SubalgebraForAllDataCondition_6 : Prop := ChevalleyGroups.ForAllDataInProof fun {n _} H _ _ => ∀ (K : Type) [Field K] [CharZero K] (O : ValuationSubring K) ϖ, ChevalleyGroups.IsNoetherianRingMaximalIdeal O ϖ →
  ∃ c : ℕ, ∀ Δ ≤ ChevalleyGroups.G H ⊤ (⊤ : Subring K), (∀ g ∈ Δ, g⁻¹ ∈ Δ) → (∃ j : ℕ, ∀ g ∈ Δ, ∀ a b, ϖ.1 ^ j * g a b ∈ O) →
    ∃ h ∈ ChevalleyGroups.U H (⊤ : Subring K) Set.univ, ∀ g ∈ Δ, ∀ a b, ϖ.1 ^ c * (h⁻¹ * g * h : FlipCondition n K) a b ∈ O

def SubalgebraNumberFieldCondition : Prop := ∀ D : Dt, ∃ c : ℕ, ∀ y k η, (S.C D).subalgebraInProof k y → (S.C D).DerivationMvPolynomialCondition k y η → ∃ (k₀ : snocLast) (_ : NumberField k₀),
  k₀ ≤ k ∧ (S.C D).subalgebraInProof k₀ y ∧ (S.C D).DerivationMvPolynomialCondition k₀ y (Module.finrank ℚ k * η) ∧
    Real.log |(discr k₀ : ℝ)| ≤ (Module.finrank ℚ k + η + 2) ^ c
def TrdegOverCondition_2 (D : Dt) (U : CoeffConstantZeroCondition D.n) (z : FlipCondition D.n ℤ) : Prop := ∀ a, zeroLocusGt a ∈ U → zeroLocusGt (z *ᵥ a) ∈ U ∧
  ∀ b, zeroLocusGt b ∈ U → z *ᵥ ad D.L ℤ a *ᵥ b = ad D.L ℤ a *ᵥ z *ᵥ b
def SubMembershipValuationCondition : Prop := ∀ D : Dt, ∃ c : ℕ, ∀ y k η, (S.C D).subalgebraInProof k y → (S.C D).DerivationMvPolynomialCondition k y η → ∃ r : ℕ, 0 < r ∧
  Real.log r ≤ (Module.finrank ℚ k + η + 2) ^ c ∧ ∀ p (v : MatrixSubmoduleArithmeticAction p), ¬ p ∣ r → (∀ a ∈ k, v.σ a = a) → MulFinTwoEtaFinTwoTheory.ValuationCondition (S.C D) v y
def ContainsSpecialLinearCardCondition_2 : Prop := ∀ D, submoduleInProof_6 D → ∃ c : ℕ, ∀ x δ N, D.Hom D δ → MvPolynomialIsHomogeneousCondition_2 N δ → x ∈ D.X → (∀ y ∈ D.X, aevalIff_2 δ y = y ↔ y = x) →
  ∃ k, (S.C D).subalgebraInProof k x ∧ Module.finrank ℚ k ≤ (N + 2) ^ c ∧ (S.C D).DerivationMvPolynomialCondition k x ((N + 2) ^ c)
def CoreConditionGeneralPosition (D : Dt) (U : CoeffConstantZeroCondition D.n) : Prop := ∃ a ∈ U, ∀ b, ad D.L ℚ a *ᵥ b = 0 → b ∈ U ⊔ D.cenImpl U
def IntermediateFieldMatrixSubmoduleData (D : Dt) (V : CoeffConstantZeroCondition D.n) (t : MatrixMvPolynomialCondition D.n ℤ) (x : MatrixMvPolynomialCondition D.n ℝ) : Prop :=
  zeroLocusGt t ∈ V ∧ ∀ a ∈ V, ad D.L ℚ a *ᵥ zeroLocusGt t = 0 → ad D.L ℝ x *ᵥ isAdicCompleteIdeal a = 0
def SubalgebraValuationPrimesCondition : Prop := ∀ D, submoduleInProof_6 D → ∃ c : ℕ, ∀ y k η U t x (B : ℕ), (S.C D).subalgebraInProof k y → (S.C D).DerivationMvPolynomialCondition k y η → D.valuationPrimes U y →
  D.MatrixSubmoduleCondition U B → CoreConditionGeneralPosition D U → x ∈ D.submoduleSubmodule (D.cenImpl U) y → IntermediateFieldMatrixSubmoduleData D (D.cenImpl U) t x → |t ⬝ᵥ isKillingDistinct D.L ℤ *ᵥ t| ≤ B →
  let X : ℝ := (Module.finrank ℚ k + η + B + 2) ^ c
  ∃ k', k ≤ k' ∧ (Module.finrank ℚ k' : ℝ) ≤ X ∧ (S.C D).subalgebraInProof k' x ∧ (S.C D).DerivationMvPolynomialCondition k' x X ∧ ∀ σ u u', (∀ a ∈ k', σ a = a) →
    (S.C D).SrcTgtCoreConditionToRData σ y y u → (S.C D).SrcTgtCoreConditionToRData σ x x u' → ∀ N : ℕ, 0 < N → ∀ a, zeroLocusGt a ∈ U → ∀ i, (N : ℤ) ∣ ((u N - u' N) *ᵥ a) i

def SubmoduleValuationSubringCondition : Prop := ∀ D, Top.CastAddCondition D → ∀ (r₀ : ℕ) [Fact r₀.Prime], 2 < r₀ → ∃ (c : ℕ) (ζ : ℂ), IsAlgebraic ℚ ζ ∧
  ∀ p (v : MatrixSubmoduleArithmeticAction p) y γ, MulFinTwoEtaFinTwoTheory.subringInProof_5 D r₀ y → expSym r₀ (γ r₀) 1 → c < p → v.σ ζ = ζ →
  MulFinTwoEtaFinTwoTheory.ValuationCondition (S.C D) v y → (S.C D).SrcTgtCoreConditionToRData v.σ y y γ → ∀ l : ℕ, l.Prime → ∃ (e q : ℕ) (w : ℕ → memPts D.n) (δ η : FlipCondition D.n ℚ),
    0 < e ∧ q ≤ p ^ c ∧ (l ∣ q → l = p) ∧
    D.Hom D η ∧ (∃ x ∈ D.X, aevalIff_2 η x = x) ∧ (∃ j, MvPolynomialIsHomogeneousCondition_2 (q * p ^ j) η) ∧ IsIntegral ℤ ((q : ℚ) • η) ∧ δ ∈ Algebra.adjoin ℚ {η} ∧ (minpoly ℚ η).Separable ∧
    (∀ Q : MvPolynomial (Fin D.n × Fin D.n) ℚ, (∀ i : ℕ, MvPolynomial.eval (fun a => (δ ^ i) a.1 a.2) Q = 0) →
      MvPolynomial.eval (fun a => η a.1 a.2) Q = 0) ∧
    ∀ M, subringInProof p M → w M ∈ D.subMembership 3 ∧ (∀ M', subringInProof p M' → M ∣ M' → expSym M (w M).1 (w M').1) ∧
      Eqv p M (isAlgebraicIff (w M).1 * δ) (isAlgebraicIff (γ M ^ e * (w M).1))
def PushLamCondition (D : Dt) (U : CoeffConstantZeroCondition D.n) (y : MatrixMvPolynomialCondition D.n ℝ) : Prop := D.valuationPrimes U y ∧ U ≤ D.subDep y ∧
  ∀ U' ≤ U, U' ≠ ⊥ → ∀ (g : ℕ) (ρ : MatrixMvPolynomialCondition D.n ℚ →ₗ[ℚ] SiegelModularVarieties.matrixSymplecticGroup g ℚ) τ, ¬ Real D U' ρ y τ
def ratFuncAlgebraicClosure : Prop := ∀ (D : Dt) y k U, (S.C D).subalgebraInProof k y → PushLamCondition D U y → ∀ l (v : MatrixSubmoduleArithmeticAction l) (e : FlipCondition D.n ℂ) (Z : MatrixMvPolynomialCondition D.n ℂ),
  e * e = e → (∀ x, e * ad D.L ℂ x = ad D.L ℂ x * e) → (∀ z, TrdegOverCondition_2 D ⊤ z → ∃ t : ℂ, e * z.map (Int.cast : ℤ → ℂ) = t • e) →
  Z ∈ Submodule.span ℂ (comapIdentity '' (submoduleInProof_2 U : Set (MatrixMvPolynomialCondition D.n ℝ))) → (e * ad D.L ℂ Z) ^ 3 = 0 →
  ∀ Q : MvPolynomial (Fin D.n × Fin D.n) ℂ, (∀ u, DualCondition (S.C D) k y u → Tendsto (fun j => v.ν (MvPolynomial.eval
    (fun i => (e * (u (l ^ j)).map (Int.cast : ℤ → ℂ)) i.1 i.2) Q)) atTop (𝓝 0)) →
    MvPolynomial.eval (fun i => (e * D.e2 Z) i.1 i.2) Q = 0
def subringInProof_36 : Prop := ∀ (D : Dt) y k U, (S.C D).subalgebraInProof k y → PushLamCondition D U y → ∀ l : ℕ, l.Prime → ∀ e : ℕ → FlipCondition D.n ℤ,
  (∀ j, TrdegOverCondition_2 D U (e j) ∧ expSym (l ^ j) (e (j + 1)) (e j) ∧ ∀ z, TrdegOverCondition_2 D U z → ∃ t : ℤ, ∀ a, zeroLocusGt a ∈ U →
    ∀ i, (l : ℤ) ^ j ∣ (e j *ᵥ (z *ᵥ a - t • a)) i) →
  ∃ m : ℕ, ∀ j ≥ m, ∀ a, zeroLocusGt a ∈ U → ∃ u, DualCondition (S.C D) k y u ∧ ∀ b, zeroLocusGt b ∈ U →
    ∀ i, (l : ℤ) ^ (2 * j - m) ∣ (e (2 * j) *ᵥ (u (l ^ (2 * j)) - 1 - (l : ℤ) ^ j • ad D.L ℤ a) *ᵥ b) i
def subalgebraInProof_25 : Prop := ∀ D : Dt, ∃ c : ℕ, ∀ y k η U, (S.C D).subalgebraInProof k y → (S.C D).DerivationMvPolynomialCondition k y η → PushLamCondition D U y →
  ∃ N, D.MatrixSubmoduleCondition U N ∧ (N : ℝ) ≤ (Module.finrank ℚ k + η + 2) ^ c
structure Ext : Prop where
  fr : SubmoduleIsHomogeneousCondition ∧ LieDerivationCondition ∧ CharZeroFamCondition ∧ CharZeroFamCondition_2 ∧ TorCondition ∧ LieValuationPrimesCondition_2 ∧ YUCondition ∧ CoreConditionSpanInsertCondition
  lie : Lie.PtsBijOnCondition ∧ Lie.TailGtPolynomialCondition ∧ Lie.PtsTailGtCondition ∧ Lie.SubringContainsSpecialLinear_3 ∧ Lie.PtsCondition ∧ Lie.SubringCharZeroCondition ∧ Lie.CharZeroCardCondition ∧ Lie.RangeBoundLieSubalgebraCondition ∧ Lie.IsDomainHenselianLocalRingCondition ∧ SubalgebraEndCondition_2 ∧ IsAlgClosedCondition_2
  selImpl : MatrixSubmoduleCondition_3 ∧ SubalgebraFinrankCondition_2 S ∧ MinimalValuationPrimesCondition S ∧ Top.MatrixLieCondition
  prodEqZero : MulFinTwoEtaFinTwoTheory.TopPrimeCondition ∧ MulFinTwoEtaFinTwoTheory.PrimeTopCondition S ∧ MulFinTwoEtaFinTwoTheory.BoxSubmoduleCondition S ∧ MulFinTwoEtaFinTwoTheory.SubalgebraSubmoduleCondition S ∧ MulFinTwoEtaFinTwoTheory.TopPrimeCondition_2 S ∧ NumberFieldPrimeCondition S
  w : AlgEtaleCoordinatesCondition S ∧ W.CharZeroFiniteDimensionalCondition
def ExtCondition : Prop := NumberFieldDifferentiableOnCondition → MulFinTwoEtaFinTwoTheory.PrimeTopCondition S → SubmoduleValuationSubringCondition S
def AddSubgroupCondition_6 : Prop := Ext S → EqvSymCondition → submoduleField → LieSubgroupCondition → StdSingleCondition → ContinuousUncurryCondition → DerivationCondition → SubalgebraForAllDataCondition_6 → SubalgebraNumberFieldCondition S → SubMembershipValuationCondition S → ContainsSpecialLinearCardCondition_2 S → ratFuncAlgebraicClosure S
def ExtCondition_2 : Prop := Ext S → submoduleField → SubalgebraValuationPrimesCondition S
def ExtSubringCondition : Prop := Ext S → ratFuncAlgebraicClosure S → subringInProof_36 S
def ExtSubmoduleFieldCondition_2 : Prop := Ext S → NumberFieldDifferentiableOnCondition → EqvSymCondition → ForAllDataIsLocalRingCondition_2 → submoduleField → LieSubgroupCondition → PrimeMatrixCondition_10 → ModelSequenceOfBlowupsCondition_2 → DerivationCondition → SubalgebraNumberFieldCondition S → SubMembershipValuationCondition S → ContainsSpecialLinearCardCondition_2 S → SubalgebraValuationPrimesCondition S →
  SubmoduleValuationSubringCondition S → ratFuncAlgebraicClosure S → subringInProof_36 S → subalgebraInProof_25 S
end PureShimura.E
