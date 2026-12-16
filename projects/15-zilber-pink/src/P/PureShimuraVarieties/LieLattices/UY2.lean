import P.PureShimuraVarieties.LieLattices.ContainsSpecialLinear
import P.PureShimuraVarieties.LieLattices.Std

set_option autoImplicit false
noncomputable section
namespace PureShimura.matrixInProof_3
open Matrix MvPolynomial

variable {p : ℕ} (v : valuationSubringInProof p) {D : Dt} (C : D.BaseBaseIsAlgebraicYData)
def SubmoduleSubmoduleValuationCondition (r m M : ℕ) (c : MatrixMvPolynomialCondition D.n ℝ) (U : CoeffConstantZeroCondition D.n) : Prop := ∀ i f f', Bd v C M i f → Bd v C M i f' → (U = ⊤ → f' = f) →
  (∃ y ∈ D.submoduleSubmodule U c, HasDerivAtCondition v C i y ∧ v.V.valuation (f y) = 1) → (∃ y ∈ D.submoduleSubmodule U c, HasDerivAtCondition v C i y ∧ v.V.valuation (f' y) = 1) →
  ∃ j α, DenEqvCondition D D (r ^ j) α ∧ Eqv r m α 1 ∧ (∀ x ∈ U, α *ᵥ x ∈ U) ∧ (∀ a, (∀ x ∈ U, ad D.L ℚ a *ᵥ x = 0) → α *ᵥ a = a) ∧
    HasDerivAtCondition v C i (algebraicIndependentEqZero α c) ∧ v.V.valuation (f (algebraicIndependentEqZero α c) * f' (algebraicIndependentEqZero α c)) = 1
structure SubMembershipCoprimeRedUData (r m : ℕ) (c : MatrixMvPolynomialCondition D.n ℝ) (𝔱 : CoeffConstantZeroCondition D.n) (δ : FlipCondition D.n ℚ) : Prop extends ArithmeticCondition v C r m c 𝔱 δ where
  subMembership : ∀ M : ℕ, M.Coprime p → ∀ U, U = ⊤ ∨ ValuationPrimesFinrankCondition c 𝔱 U → SubmoduleSubmoduleValuationCondition v C r m (3 * M) c U
  red : ∀ y y', submoduleAddSubmonoid v C 3 0 y y' ↔ ∃ i, HasDerivAtCondition v C i y ∧ HasDerivAtCondition v C i y' ∧
    ∀ j, v.V.valuation (C.θ 3 y j / C.θ 3 y i - C.θ 3 y' j / C.θ 3 y' i) < 1
def AlgebraicNumbersSurjSurjectiveClass : Prop := ∃ (l : Matrix (Fin (complexDimension D.L D.y₀ - 2)) (Fin (C.r 3)) ℂ) (ε : ℝ), 0 < ε ∧
  ∀ y ∈ D.X, ε ≤ H.castSubsemiringDep D (C.θ 3) (C.𝒯 3) y ∨ ε * ‖C.θ 3 y‖ ≤ ‖l *ᵥ C.θ 3 y‖
def TopStabCondition (S : EvenAevalIdentityValuationData) : Prop := ∀ D, Top.CastAddCondition D → AlgebraicNumbersSurjSurjectiveClass (S.C D)
def Stab (j : ℕ) (𝓗 : Set (FlipCondition D.n ℚ)) : Prop := ∀ β ∈ 𝓗, DenEqvCondition D D (p ^ j) β ∧ Eqv p 3 β 1 ∧ ∀ (σ : ℂ ≃+* ℂ) β' y y' y'' u u'',
  (∀ x, IsAlgebraic ℚ x → (σ x ∈ v.V ↔ x ∈ v.V)) → C.SrcTgtCoreConditionToRData σ y y' u → C.SrcTgtCoreConditionToRData σ (algebraicIndependentEqZero β y) y'' u'' → SrcSubMembershipConstSrcData u u'' β β' → β' ∈ 𝓗
variable [Fact p.Prime] (s : DepTauCardDepData) {l : ℕ} (H : SubgroupZModCondition.SingleSubmoduleSpanCoprimeData s.N l)
structure EtaleCoordinatesStabSubringUData (δ : FlipCondition D.n ℚ) (𝒜 : ∀ M, Set (EtaleCoordinates v C s M))
    (Φ : ∀ {M} (a : EtaleCoordinates v C s M), (a.R →+* a.R) → FlipCondition s.N a.R) : Prop extends EtaleCoordinatesAllSubringLiftData v C s δ 𝒜 Φ where
  arithmeticActionIdentity_3 : ∃ k : ℕ, ∀ M j 𝓗, Stab v C j 𝓗 → ∀ a ∈ 𝒜 M, ∀ i f, OverSpecOpensData a i f → ∃ (B : Type) (_ : CommRing B) (ι : a.R →+* B)
    (subringInProof_3 : (B →+* v.V) → MatrixMvPolynomialCondition D.n ℝ → FlipCondition D.n ℚ → Prop) (e : ℕ) (g : Fin (C.r 3) → B),
      ι.Finite ∧ IsRegular (p : B) ∧ (Localization.awayMap ι p).Etale ∧ IsIntegrallyClosedIn B (Localization.Away (p : B)) ∧
      (∀ x y E, a.subringInProof_3 x y E → ∀ β ∈ 𝓗, ∃! x', RingHom.comp x' ι = x ∧ subringInProof_3 x' y β) ∧
      (∀ x' y E, a.subringInProof_3 (RingHom.comp x' ι) y E → ∃ β ∈ 𝓗, ∀ β', subringInProof_3 x' y β' ↔ ∃ γ ∈ D.subMembership 3, β' = isAlgebraicIff γ.1 * β) ∧
      (∀ x' y β, subringInProof_3 x' y β → ∀ l, (x' (g l) : ℂ) * (D.castGt (idealEqFinrank β) y ^ k * C.θ 3 y i) = p ^ e * C.θ 3 (algebraicIndependentEqZero β y) l) ∧
      ∀ (K : Type) [Field K] [CharZero K] (O : ValuationSubring K) (x' : B →+* O),
        ∃ T ∈ C.𝒯 3, ∀ l ∈ T, x' (g l) ≠ 0 ∧ ∀ l', x' (g l) ∣ x' (g l')
  fin : ∀ M : ℕ, M.Coprime p → ∃ 𝓕 ⊆ 𝒜 (3 * M), 𝓕.Finite ∧ ∀ y, MvPolynomialIsHomogeneousCondition_4 v C y → ∃ a ∈ 𝓕, ∃ x E, a.subringInProof_3 x y E
  hValuationStrictBound : ∀ (e : ℕ) i y, 0 < e → HasDerivAtCondition v C i y → (∀ j, v.V.valuation ((C.θ 3 y j / C.θ 3 y i) ^ p ^ e - C.θ 3 y j / C.θ 3 y i) < 1) →
    ∃ a ∈ 𝒜 3, ∃ x E, a.subringInProof_3 x y E ∧ ∀ f, v.V.valuation ((x f : ℂ) ^ p ^ e - x f) < 1
  eta : ∀ M, ∀ a ∈ 𝒜 M, ∀ i f, OverSpecOpensData a i f → ∃ h : (a.R ⧸ Ideal.span {(p : a.R)})ˣ,
    h.1 ∈ Subring.closure (Set.range fun j => Ideal.Quotient.mk _ (f j)) ∧
      (Subring.closure (insert h⁻¹.1 (Set.range fun j => Ideal.Quotient.mk _ (f j)))).subtype.Etale
  withLpEqStar : ∀ M M', ∀ a ∈ 𝒜 M, ∀ b ∈ 𝒜 M', ∀ x y E x' y' E', a.subringInProof_3 x y E → b.subringInProof_3 x' y' E' →
    ∃ g ∈ ChevalleyGroups.G H ⊤ (⊤ : Subring ℂ), E' = g * E
  continuousLinearMapProj : AlgebraicNumbersSurjSurjectiveClass C → ∃ π : Matrix (Fin (s.m + 1)) (Fin (C.r 3)) ℤ, (∀ y ∈ D.X, ∃ k, (¬ MvPolynomialIsHomogeneousCondition_4 v C y → k.1 + 3 ≤ s.m) ∧
          ∀ j, v.V.valuation (C.θ 3 y j) ≤ v.V.valuation ((π.map (Int.cast : ℤ → ℂ) *ᵥ C.θ 3 y) k)) ∧
    ∃ a ∈ 𝒜 3, ∃ i f, OverSpecOpensData a i f ∧ IsUnit ((π.map (Int.cast : ℤ → a.R) *ᵥ f) 0) ∧
      ∀ k, a.t k * (π.map (Int.cast : ℤ → a.R) *ᵥ f) 0 = (π.map (Int.cast : ℤ → a.R) *ᵥ f) k.succ
def SubmoduleLamCondition_4 (S : EvenAevalIdentityValuationData) : Prop := ∀ D c 𝔱, ContainsSpecialLinearImpl D c 𝔱 → ∀ m : ℕ, 0 < m → ∃ (s : DepTauCardDepData) (l : ℕ) (H : SubgroupZModCondition.SingleSubmoduleSpanCoprimeData s.N l) (μ : Fin l → ℤ)
  (r N₀ : ℕ) (f : Polynomial ℤ), s.L = H.L ∧ ChevalleyGroups.Std H ∧ (∀ i, ((s.w i : ℕ) : ℤ) = 1 - H.wt i ⬝ᵥ μ) ∧ r.Prime ∧ ¬ r ∣ 3 * m ∧
  0 < N₀ ∧ 3 * m * r ∣ N₀ ∧ f.Monic ∧ ∀ (p : ℕ) [Fact p.Prime], ¬ p ∣ N₀ → ∀ v : valuationSubringInProof p, (∀ M ∈ ActValidCondition D.n p, ValuationSubringIdealCondition v (S.C D) M 0) ∧
    ((f.map (Int.castRingHom (ZMod p))).Splits → ∃ δ, SubMembershipCoprimeRedUData v (S.C D) r (3 * m) c 𝔱 δ ∧
      (IsAdicComplete (Ideal.span {(p : v.V)}) v.V → ∃ 𝒜 Φ, EtaleCoordinatesStabSubringUData v (S.C D) s H δ 𝒜 Φ))

end PureShimura.matrixInProof_3
