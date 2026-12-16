import P.IntegralShimuraModels.AutomorphicGradedModel.MvPolynomialAevalCondition
import P.PadicFrobeniusMethod.FrobeniusLiftConnections.LiftIsRegular
import P.PadicFrobeniusMethod.FrobeniusEigenvalues.SubgroupZModModelCondition

set_option autoImplicit false
noncomputable section
namespace PureShimura.FrobeniusDivisibility
open Matrix PureShimura.matrixInProof_3

def FinrankConditionDimCondition (Q : ∀ (_ : ℕ) {m : ℕ} {R : Type} [CommRing R], (Fin m → Derivation ℤ R R) → Prop) : Prop :=
  ∀ (p m : ℕ) (R : Type) [CommRing R] (t : Fin m → R) (d : Fin m → Derivation ℤ R R), p.Prime → FrobeniusLifts.subringPadicAlgCl p t →
    (∀ i j, d i (t j) = if i = j then 1 else 0) → Q p d
def IsUnitDetCondition : Prop := FinrankConditionDimCondition fun p m R _ d => ∀ t : Fin m → R, IsUnit (of fun i j => d i (t j)).det → FrobeniusLifts.Et p t ∧
  ∀ (V : Type) [CommRing V] [IsLocalRing V] (x x' : R →+* V), IsHausdorff (Ideal.span {(p : V)}) V →
    (∀ f, ¬ IsUnit (x' f - x f)) → (∀ j, x' (t j) = x (t j)) → x' = x
def IdealSpanCondition_7 : Prop := FinrankConditionDimCondition fun p m R _ d => ∀ (r : ℕ) (f : Fin r → R) (h : (R ⧸ Ideal.span {(p : R)})ˣ),
  h.1 ∈ Subring.closure (Set.range fun j => Ideal.Quotient.mk _ (f j)) →
  (Subring.closure (insert h⁻¹.1 (Set.range fun j => Ideal.Quotient.mk _ (f j)))).subtype.Etale →
    ∃ J : Fin m → Fin r, ¬ (p : R) ∣ (of fun i j => d i (f (J j))).det
def SubalgebraForAllDataCondition_2 : Prop := ChevalleyGroups.ForAllDataInProof fun H c _ => ∀ (R k k' : Type) [CommRing R] [IsDomain R] [Field k] [Field k'] (x : R →+* k) (x' : R →+* k')
  (g : FlipCondition _ R), IsUnit (c.factorial : R) → Lie.IsUnitCondition H.L g → g.map x ∈ ChevalleyGroups.G H ⊤ ⊤ → g.map x' ∈ ChevalleyGroups.G H ⊤ ⊤

def artinLSeriesFilter (D : Dt) (α : FlipCondition D.n ℚ) : Prop := ∀ a, (∀ y ∈ D.X, AdelicGaloisAction.HdImpl D y a) → α *ᵥ a = a
def SubMembershipFrameCondition : Prop := ∀ (D : Dt) (_ : D.BaseBaseIsAlgebraicYData), (∀ γ ∈ D.subMembership 3, artinLSeriesFilter D (isAlgebraicIff γ.1)) ∧ ∀ s y E d d' α β, Frame s y E → DenEqvCondition D D d α → DenEqvCondition D D d' β →
  artinLSeriesFilter D α → artinLSeriesFilter D β → E * idealEqFinrank α = E * idealEqFinrank β → α = β
def ValuationSubringSubMembership : Prop := ∀ (D : Dt) (C : D.BaseBaseIsAlgebraicYData) p (v : valuationSubringInProof p) α, ∀ y ∈ D.X, ∀ γ ∈ D.subMembership 3, matrixInProof_3.frameInProof v C α (arithmeticAction γ y) → matrixInProof_3.frameInProof v C (α * isAlgebraicIff γ.1) y
def NumberFieldSubmoduleCondition : Prop := ∀ (D : Dt) (C : D.BaseBaseIsAlgebraicYData) p (v : valuationSubringInProof p) r m c 𝔱 δ σ u, p.Prime → 3 < p → ArithmeticCondition v C r m c 𝔱 δ → DenEqvCondition D D p δ → v.ValuationValuationSubringCondition σ →
  algebraicIndependentEqZero δ c = c → C.SrcTgtCoreConditionToRData σ c c u → artinLSeriesFilter D δ ∧ ∀ d α, Nat.Coprime d p → DenEqvCondition D D d α → ∃ α' β u', DenEqvCondition D D d α' ∧ C.SrcTgtCoreConditionToRData σ (algebraicIndependentEqZero α c) (algebraicIndependentEqZero α' c) u' ∧
    SrcSubMembershipConstSrcData u u' α α' ∧ β * α = α' * δ ∧ β ∈ LieSubmoduleSubmoduleCondition_2.submoduleInProof_44 D p 3 δ ∧ artinLSeriesFilter D β
def SubmoduleCondition_11 : Prop := ∀ D c 𝔱, ContainsSpecialLinearImpl D c 𝔱 → ∃ (d : ℕ) (δ₀ : FlipCondition D.n ℚ), DenEqvCondition D D d δ₀ ∧ algebraicIndependentEqZero δ₀ c = c ∧ ∀ p (v : valuationSubringInProof p) m δ, p.Prime → ¬ p ∣ d →
  DimFinrankCondition v 𝔱 m (Complex.I • comapIdentity c) δ → algebraicIndependentEqZero δ c = c ∧ ∀ (s : DepTauCardDepData) E (k : FlipCondition s.N v.V), Frame s c E → E * idealEqFinrank δ₀ = k.map (↑) * E →
    ∃ g : FlipCondition s.N v.V, (p : ℂ) • (E * idealEqFinrank δ) = (diagonal (fun a => (p : v.V) ^ (2 - s.w a : ℕ)) * g).map (↑) * E
def ValuationSubringIsHomogeneous_2 : Prop := ∀ (D : Dt) (C : D.BaseBaseIsAlgebraicYData) p (v : valuationSubringInProof p) r m c σ, ContainsSpecialLinearIntermediate_2 v → v.ValuationValuationSubringCondition σ → σ (C.ζ 3) = C.ζ 3 → OverValuationCondition_2 v C r m c ⊤ →
  ∀ k h, h.IsHomogeneous k → (∃ y, subfieldInProof_2 v C h y) → ∃ (k' : ℕ) (h' : MvPolynomial _ ℤ), h'.IsHomogeneous k' ∧
    (∃ y, subfieldInProof_2 v C (h'.map (Int.castRingHom _)) y) ∧ ∀ y, subfieldInProof_2 v C (h'.map (Int.castRingHom _)) y → subfieldInProof_2 v C h y
def BallAlgebraicIndependentCondition : Prop := ∀ (D : Dt) (s : DepTauCardDepData) l (H : SubgroupZModCondition.SingleSubmoduleSpanCoprimeData s.N l) (p j : ℕ) β y E, s.L = H.L → ChevalleyGroups.Std H → p.Prime → 3 < p →
  DenEqvCondition D D (p ^ j) β → Eqv p 3 β 1 → Frame s y E → ∃ g ∈ ChevalleyGroups.G H ⊤ (⊤ : Subring ℂ), E * idealEqFinrank β = g * E
def SubmoduleConditionCondition_45 : Prop := FrobeniusLifts.PrimeIsDomainCondition → FrobeniusLifts.PtsMatrixCondition → FrobeniusLifts.SubringIsUnitCondition_2 → FrobeniusLifts.HeightCanonCondition → FrobeniusLifts.ValuationConditionSubCondition → IntegralExpansions.ValuationSubringAevalCondition → HeckeFrobenius.ElimMvPolynomialCondition → IsUnitDetCondition → IdealSpanCondition_7 → SubalgebraForAllDataCondition_2 → SubMembershipFrameCondition → ValuationSubringSubMembership → NumberFieldSubmoduleCondition →
  SubmoduleCondition_11 → ValuationSubringIsHomogeneous_2 → BallAlgebraicIndependentCondition → ∀ S, MulSemiringActionCarrier.MvPolynomialAevalCondition_5 S

end PureShimura.FrobeniusDivisibility
