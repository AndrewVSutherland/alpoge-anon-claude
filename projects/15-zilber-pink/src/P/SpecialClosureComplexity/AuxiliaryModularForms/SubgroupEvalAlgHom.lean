import P.SpecialClosureComplexity.AuxiliaryModularForms.IsIntegralElemCondition
import P.SpecialClosureComplexity.AuxiliaryModularForms.EqvAsymptotics
import P.SpecialClosureComplexity.Eigenspaces.GeneralPosition

set_option autoImplicit false
noncomputable section
namespace PureShimura.AuxiliaryModularForms
open Matrix MvPolynomial Classical
open SubgroupZModCondition (ValuationLamCondition isAlgebraicIff MvPolynomialIsHomogeneousCondition_2 Eqv)
open W (aevalIff_2 PrimeMatrixCondition IsStarProjectionCondition RankMatrixCondition ZsImpl EtaleCoordinates BsImpl pderivDivisibility pderivEqTotalDegree existsFderivContDiff CardCondition SubmoduleMvPolynomialCondition)
open SpecialClosureComplexity (submoduleInProof_31 ArithmeticActionCastGtCondition MatrixZModCondition AtTopHQCondition SubmoduleSubmoduleCondition)

section
variable (D : Dt) (M w : ℕ)
abbrev mvPolynomialSubring_2 := Fin (existsFderivContDiff D + 1)
def submoduleInProof_53 (s : MatrixMvPolynomialCondition D.n ℝ → mvPolynomialSubring_2 D → ℂ) (𝔇 : MvPolynomial (mvPolynomialSubring_2 D) ℂ) (β : Fin (existsFderivContDiff D) → MatrixMvPolynomialCondition D.n ℂ) (h : MatrixMvPolynomialCondition D.n ℝ → ℂ) : Prop := BsImpl D β ∧
  (∃ m, D.subringInProof_4 M m h ∧ m + (w * (existsFderivContDiff D + 1) + 1) = w * 𝔇.totalDegree) ∧ ∀ y ∈ D.X, eval (s y) 𝔇 = h y * pderivDivisibility D β s y
def hat (k : ℕ) (f : MatrixMvPolynomialCondition D.n ℝ → ℂ) : D.X × ℂ → ℂ := fun p => p.2 ^ k * f p.1
def subringPadicAlgCl : Subalgebra ℂ (D.X × ℂ → ℂ) := Algebra.adjoin ℂ {g | ∃ k f, D.subringInProof_4 M (w * k) f ∧ g = hat D k f}
variable {D}
def submoduleInProof_9 (Γ : Subgroup (memPts D.n)) (k : ℕ) : Submodule ℂ (subringPadicAlgCl D M w) := .span ℂ {r | ∃ f, ArithmeticActionCastGtCondition D Γ (w * k) f ∧ r.1 = hat D k f}
variable {M w}
def mvPolynomialGerm (y : D.X) (t : ℂ) : subringPadicAlgCl D M w →ₐ[ℂ] ℂ := (Pi.evalAlgHom ℂ _ (y, t)).comp (subringPadicAlgCl D M w).val
def instMulIdentityCard (r : subringPadicAlgCl D M w) (y : MatrixMvPolynomialCondition D.n ℝ) : ℂ := if h : y ∈ D.X then r.1 (⟨y, h⟩, 1) else 0
def submoduleMvPowerSeries (y : D.X) (j : ℕ) : Ideal (subringPadicAlgCl D M w) := .span {r | ValuationLamCondition D (instMulIdentityCard r) y j}
def colIdentity (β : Fin (existsFderivContDiff D) → MatrixMvPolynomialCondition D.n ℂ) (s : MatrixMvPolynomialCondition D.n ℝ → mvPolynomialSubring_2 D → ℂ) (i : mvPolynomialSubring_2 D) (k : ℕ) (f : MatrixMvPolynomialCondition D.n ℝ → ℂ) (y : MatrixMvPolynomialCondition D.n ℝ) : ℂ :=
  ((Matrix.of fun j => (Fin.cons (s y j) fun a => pderivEqTotalDegree D (β a) (s · j) y : mvPolynomialSubring_2 D → ℂ)).updateRow i
    (Fin.cons (k * f y) fun a => pderivEqTotalDegree D (β a) f y)).det
end
variable (S : EvenAevalIdentityValuationData)
structure HasDerivAtCondition (D : Dt) (Γ : Subgroup (memPts D.n)) (M w : ℕ) (Ξ : Finset (MatrixMvPolynomialCondition D.n ℝ)) (Y : ℝ) (s : MatrixMvPolynomialCondition D.n ℝ → mvPolynomialSubring_2 D → ℂ)
    (𝔇 : MvPolynomial (mvPolynomialSubring_2 D) ℂ) (β : Fin (existsFderivContDiff D) → MatrixMvPolynomialCondition D.n ℂ) (h : MatrixMvPolynomialCondition D.n ℝ → ℂ) : Prop where
  emb : ∃ (r Δ : ℕ) (z : _ → Fin r → ℂ), Δ ≤ Y ∧ RankMatrixCondition D 3 w z Δ ∧ ZsImpl D 3 w ((S.C D).θ 3) z ∧ EtaleCoordinates D z Ξ Y s 𝔇
  analyticAtLeTrans : submoduleInProof_53 D 3 w s 𝔇 β h
  subMembership : MatrixZModCondition D Γ M ∧ Real.log M ≤ Y ∧ 2 ≤ Y ∧ ↑Ξ ⊆ D.X ∧ ∃ b ∈ Ξ, CardCondition Y (s b)
def endInProof_3 {D : Dt} {M w : ℕ} (s : MatrixMvPolynomialCondition D.n ℝ → mvPolynomialSubring_2 D → ℂ) (β : Fin (existsFderivContDiff D) → MatrixMvPolynomialCondition D.n ℂ) (h : MatrixMvPolynomialCondition D.n ℝ → ℂ) (x : mvPolynomialSubring_2 D → subringPadicAlgCl D M w)
    (δ : mvPolynomialSubring_2 D → Derivation ℂ (subringPadicAlgCl D M w) (subringPadicAlgCl D M w)) : Prop := ∀ i, (x i).1 = hat D 1 (s · i) ∧
  ∀ k, ∀ r ∈ submoduleInProof_9 M w (D.subMembership M) k, ∀ y ∈ D.X, instMulIdentityCard (δ i r) y = h y * colIdentity β s i k (instMulIdentityCard r) y
def UniformBoundsGeneralPosition_2 (P : ℕ → ∀ (D : Dt) (_ : Subgroup (memPts D.n)) (M w : ℕ), ℝ → MvPolynomial (mvPolynomialSubring_2 D) ℂ → (mvPolynomialSubring_2 D → subringPadicAlgCl D M w) →
    (mvPolynomialSubring_2 D → Derivation ℂ (subringPadicAlgCl D M w) (subringPadicAlgCl D M w)) → Prop) : Prop := ∀ n, ∃ c, ∀ (D : Dt) Γ M w Ξ Y s 𝔇 β h x δ, D.n ≤ n →
  HasDerivAtCondition S D Γ M w Ξ Y s 𝔇 β h → endInProof_3 s β h x δ → recInl (submoduleInProof_9 M w Γ) x δ 𝔇 (𝔇.totalDegree - 1) → P c D Γ M w Y 𝔇 x δ

def IsDomainSubmoduleCondition : Prop := ∀ (D : Dt) M w, IsDomain (subringPadicAlgCl D M w) ∧ (∀ r : subringPadicAlgCl D M w, instMulIdentityCard r ∈ D.castGtDet) ∧ ⨆ k, submoduleInProof_9 M w (D.subMembership M) k = ⊤ ∧
  (∀ (s : Finset ℕ) (v : ℕ → subringPadicAlgCl D M w), (∀ k, v k ∈ submoduleInProof_9 M w (D.subMembership M) k) → ∑ k ∈ s, v k = 0 → ∀ k ∈ s, v k = 0) ∧
  ∀ Γ ≤ D.subMembership 3, ∀ k r, r ∈ submoduleInProof_9 M w Γ k ↔ ArithmeticActionCastGtCondition D Γ (w * k) (instMulIdentityCard r) ∧ r.1 = hat D k (instMulIdentityCard r)
def SubringCharZeroCondition_5 : Prop := ∀ (D : Dt) β, BsImpl D β → (∀ a f g (c : ℂ), D.OpensDifferentiableAtToMulData f → D.OpensDifferentiableAtToMulData g → D.OpensDifferentiableAtToMulData (pderivEqTotalDegree D (β a) f) ∧ ∀ y ∈ D.X,
    pderivEqTotalDegree D (β a) (f * g) y = f y * pderivEqTotalDegree D (β a) g y + g y * pderivEqTotalDegree D (β a) f y ∧ ∀ u, Set.EqOn u (c • f + g) D.X →
      pderivEqTotalDegree D (β a) u y = c * pderivEqTotalDegree D (β a) f y + pderivEqTotalDegree D (β a) g y) ∧ ∀ Γ ≤ D.subMembership 3, ∀ w k s f i, (∀ j, ArithmeticActionCastGtCondition D Γ w (s · j)) →
    ArithmeticActionCastGtCondition D Γ (w * k) f → ArithmeticActionCastGtCondition D Γ (w * (k + existsFderivContDiff D) + 1) (colIdentity β s i k f)
def UniformBoundsSubringCondition : Prop := ∀ (D : Dt) Γ M w Ξ Y s 𝔇 β h, HasDerivAtCondition S D Γ M w Ξ Y s 𝔇 β h →
  ∃ x δ, endInProof_3 s β h x δ ∧ recInl (submoduleInProof_9 M w Γ) x δ 𝔇 (𝔇.totalDegree - 1)
def SubMembershipCondition_3 : Prop := ∀ D : Dt, (∀ β f, BsImpl D β → D.OpensDifferentiableAtToMulData f → ∀ y ∈ D.X, ValuationLamCondition D f y 0 ∧ ∀ j,
    ValuationLamCondition D f y (j + 1) ↔ f y = 0 ∧ ∀ a, ValuationLamCondition D (pderivEqTotalDegree D (β a) f) y j) ∧ (∀ f, D.OpensDifferentiableAtToMulData f → ∀ y ∈ D.X, (∀ j, ValuationLamCondition D f y j) → ∀ x ∈ D.X, f x = 0) ∧
  ∀ Γ ≤ D.subMembership 3, ∀ k f, ArithmeticActionCastGtCondition D Γ k f → ∀ γ ∈ Γ, ∀ y ∈ D.X, ∀ j, ValuationLamCondition D f (arithmeticAction γ y) j ↔ ValuationLamCondition D f y j
def SubmoduleSubmoduleSubmoduleCondition_2 : Prop := UniformBoundsGeneralPosition_2 S fun _ D Γ M w _ 𝔇 x δ => mvPolynomialWittVector_2 (submoduleInProof_9 M w Γ) x δ 𝔇 mvPolynomialGerm submoduleMvPowerSeries ∧ ∀ (r : subringPadicAlgCl D M w) y j, r ∈ submoduleMvPowerSeries y j ↔ ValuationLamCondition D (instMulIdentityCard r) y j
def UltrafilterDerivationCondition : Prop := UniformBoundsGeneralPosition_2 S fun _ D Γ M w _ 𝔇 x δ => ∀ U y₀, D.SubSubmoduleCondition U y₀ → (∃ y ∈ D.submoduleSubmodule U y₀, instMulIdentityCard (aeval x 𝔇) y ≠ 0) →
  ∃ J : Finset (mvPolynomialSubring_2 D), J.card + D.minpolyIdentity U y₀ ≤ existsFderivContDiff D ∧ ∀ k, ∀ g ∈ submoduleInProof_9 M w Γ k, (∀ y ∈ D.submoduleSubmodule U y₀, instMulIdentityCard g y = 0 ∧ ∀ i ∈ J, instMulIdentityCard (δ i g) y = 0) →
    ∀ i, ∀ y ∈ D.submoduleSubmodule U y₀, instMulIdentityCard (δ i g) y = 0
def ValuationSubringCondition_2 : Prop := UniformBoundsGeneralPosition_2 S fun c D Γ M w Y _ x _ => ∃ Δ : ℕ, Δ ≤ Y ^ c ∧ IsAlgebraicSubfieldCondition (submoduleInProof_9 M w Γ) x Δ (Δ * M ^ D.n ^ 2)
def SubmoduleAdjoinCondition : Prop := UniformBoundsGeneralPosition_2 S fun _ _ Γ M w _ _ x _ => ∃ q, 0 < q ∧ ∀ k, q ∣ k →
  submoduleInProof_9 M w Γ k ≤ Submodule.span ℂ {r ∈ submoduleInProof_9 M w Γ k | ValuationSubringValuationCondition x subringInProof_41 r}
def SubringPderivGtCondition : Prop := ∀ n, ∃ c : ℕ, ∀ (D : Dt) Γ M w Ξ Y s 𝔇 β h, D.n ≤ n → HasDerivAtCondition S D Γ M w Ξ Y s 𝔇 β h → ∀ fixInProof_5 ⊆ Ξ, ∀ d : ℕ, SubmoduleSubmoduleCondition D Γ fixInProof_5 d →
  ∀ k j : ℕ, ∃ (ρ : ℕ) (Λ : subringPadicAlgCl D M w →ₗ[ℂ] Fin ρ → ℂ), (ρ : ℝ) ≤ d * (k + j + 1) ^ existsFderivContDiff D * Y ^ c ∧
    ∀ r ∈ submoduleInProof_9 M w Γ k, Λ r = 0 → ∀ b ∈ fixInProof_5, ValuationLamCondition D (instMulIdentityCard r) b j

def NumberFieldPolynomialCondition_2 : Prop := ∀ n, ∃ c : ℕ, ∀ (D : Dt) Γ M w Ξ Y s 𝔇 β h, D.n ≤ n → HasDerivAtCondition S D Γ M w Ξ Y s 𝔇 β h → ∀ fixInProof_5 ⊆ Ξ,
  ∀ (finiteSet_5 : Finset (MatrixMvPolynomialCondition D.n ℝ)) (d Z R m k₀ : ℕ), (∀ b ∈ fixInProof_5, CardCondition Y (s b)) → SubmoduleSubmoduleCondition D Γ fixInProof_5 d → d * (Y + Z + m) ^ c < R → ∃ k : ℕ, k₀ < k ∧ ∃ F,
    ArithmeticActionCastGtCondition D Γ (w * k) F ∧ (∀ b ∈ fixInProof_5, ValuationLamCondition D F b (m * k)) ∧
    (∀ hyInProof_2 : Finset _, ↑hyInProof_2 ⊆ fixedFieldMemIcc Γ finiteSet_5 → R ≤ hyInProof_2.card → AtTopHQCondition D Γ Z hyInProof_2 → ∃ b ∈ hyInProof_2, ¬ ValuationLamCondition D F b (w * k)) ∧
    (∀ j : ℕ, ∀ T ⊆ Ξ, (∀ b ∈ T, ¬ ValuationLamCondition D F b j) → ∃ (k' : ℕ) (G : _), k' ≤ (k + j) * Y ∧ ArithmeticActionCastGtCondition D Γ (w * k') G ∧
      SubmoduleMvPolynomialCondition D.X ((k + j) * Y ^ c) k' G s ∧ (∀ b ∈ T, G b ≠ 0) ∧ ∀ y ∈ D.X, ∀ i, ValuationLamCondition D F y (i + j) → ValuationLamCondition D G y i) ∧
    ((∃ y ∈ D.X, F y ≠ 0) → ∃ (j : ℕ) (G : _), j ≤ (Y * M) ^ c ∧ D.subringInProof_4 3 j G ∧ (∃ y ∈ D.X, G y ≠ 0) ∧
      ∀ b ∈ Ξ, ValuationLamCondition D F b k → G b = 0)
def SubmoduleSubMembershipCondition_4 : Prop := ProConditionCharPCondition → SubringCondition_12 → CoeffLogCondition → LinearMapRangeCondition → IntermediateFieldInrInlCondition → UnivAevalCondition → IsDomainSubmoduleCondition → UniformBoundsSubringCondition S → SubMembershipCondition_3 → SubmoduleSubmoduleSubmoduleCondition_2 S → ValuationSubringCondition_2 S → SubmoduleAdjoinCondition S → SubringPderivGtCondition S → IsAlgebraicSubringCondition_2.CardCondition_4 → NumberFieldPolynomialCondition_2 S
def SubmoduleSubMembershipCondition_3 : Prop := ∀ (D₀ D : Dt) n X Γ M (A : Finset (submoduleInProof_31 D₀ D)), IsStarProjectionCondition D₀ → SpecialClosureComplexity.LogCardCondition_3 Γ M A n X → ∀ α ∈ A,
  (∀ γ₀ ∈ D₀.subMembership (M ^ 3), ∃ γ ∈ D.subMembership M, α * isAlgebraicIff γ₀.1 = isAlgebraicIff γ.1 * α) ∧
    ∀ p E, p.Prime → M.Coprime p → ∀ g₀ ∈ IsAlgebraicSubringCondition_2.submoduleResidueField D₀ p E (M ^ 3), ∃ g ∈ IsAlgebraicSubringCondition_2.submoduleResidueField D p E M, α * g₀ = g * α
def AlgEtaleCoordinatesCondition : Prop := ∀ D₀, InvariantKernel.PlaceValuationIdentityCondition D₀ → IsAlgebraicSubringCondition_2.AlgImpl (S.C D₀) → ∀ n, ∃ c : ℕ, ∀ D ι (X : ℕ), IsStarProjectionCondition D → D.n ≤ n → PrimeMatrixCondition D₀ D ι X X →
  ∃ (r w : ℕ) (z : MatrixMvPolynomialCondition D.n ℝ → Fin r → ℂ), RankMatrixCondition D 3 w z ((X + 2) ^ c) ∧ ZsImpl D 3 w ((S.C D).θ 3) z ∧
    (∀ Ξ : Finset _, ↑Ξ ⊆ D.X → ∃ s 𝔇 β h, EtaleCoordinates D z Ξ ((X + Real.log (1 + Ξ.card) + 2) ^ c) s 𝔇 ∧ submoduleInProof_53 D 3 w s 𝔇 β h) ∧
    ∃ w₁ w₂ : ℕ, w₁ + w₂ ≤ (X + 2) ^ c ∧ ∀ (N : ℕ) α, PrimeMatrixCondition D₀ D α N X → (∀ i k, (α i k).den ∣ N) → 0 < N →
      IsAlgebraicSubringCondition_2.PbImpl ((S.C D₀).θ 3) z α w₁ w₂ ((X + Real.log N + 2) ^ c)
def SubgroupCondition_6 : Prop := AlgEtaleCoordinatesCondition S → NumberFieldPolynomialCondition_2 S → SubmoduleSubMembershipCondition_3 → SubMembershipCondition_3 → IsAlgebraicSubringCondition_2.MatrixPullCondition → IsAlgebraicSubringCondition_2.SubringSubalgebraCondition_6 S → IsAlgebraicSubringCondition_2.SubringNumberFieldCondition → InvariantKernel.SpanCondition → SpecialClosureComplexity.SubmoduleCoprimeCondition S
def SubgroupCondition_8 : Prop := AlgEtaleCoordinatesCondition S → NumberFieldPolynomialCondition_2 S → SubmoduleSubMembershipCondition_3 → SubMembershipCondition_3 → IsAlgebraicSubringCondition_2.MatrixPullCondition → IsAlgebraicSubringCondition_2.SubringSubalgebraCondition_6 S → IsAlgebraicSubringCondition_2.SubringNumberFieldCondition → InvariantKernel.SpanCondition → SpecialClosureComplexity.SubmoduleCompletionBaseCondition → SpecialClosureComplexity.SubmoduleInsertCondition S

end PureShimura.AuxiliaryModularForms
