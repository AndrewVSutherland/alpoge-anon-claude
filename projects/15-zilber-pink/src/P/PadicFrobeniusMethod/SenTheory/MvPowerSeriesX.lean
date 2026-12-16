import P.PadicFrobeniusMethod.LocalFrobeniusData.RelativeInequalityAt

set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicFrobenius
open Matrix MvPowerSeries
open SubgroupZModCondition (SingleSubmoduleSpanCoprimeData)

abbrev KillKillData (A : Type) [CommRing A] := Derivation ℤ A A
def DerivationCondition_11 (Q : ∀ (_ : ℕ) {n l m : ℕ} (_ : SingleSubmoduleSpanCoprimeData n l) (_ : Fin l → ℤ) (_ : ChevalleyGroups.LtImpl l) {R : Type} [CommRing R] (_ : HasDerivAtCondition n m R)
    (A : Type) [CommRing A], Prop) : Prop :=
  CharZeroLieRingCondition fun p _ _ H μ Λ _ => ∀ m (R : Type) [CommRing R] (a : HasDerivAtCondition _ m R), a.SubringLamCondition p H μ Λ → ∀ (A : Type) [CommRing A], Q p H μ Λ a A
variable {n l m m' : ℕ} (H : SingleSubmoduleSpanCoprimeData n l) {R R' A : Type} [CommRing R] [CommRing R'] [CommRing A]
def MvPowerSeriesLiftCondition (a : HasDerivAtCondition n m R) (a' : HasDerivAtCondition n m' R') (d : Derivation ℤ A A) (x : R →+* A) (x' : R' →+* A) (Γ : FlipCondition n A) : Prop :=
  Γ.map d + Γ * ad H.L A (∑ j, d (x (a.t j)) • fun c => x (a.A j c)) =
    ad H.L A (∑ j, d (x' (a'.t j)) • fun c => x' (a'.A j c)) * Γ
def LiftDerivationConditionCondition (p : ℕ) (φ₀ : A →+* A) (φ : MvPowerSeries (Fin m) A →+* MvPowerSeries (Fin m) A) : Prop :=
  IsRegularIsAdicCompleteCondition p A ∧ Lift p φ₀ ∧ (∀ i, φ (X i) = X i ^ p) ∧ ∀ x, φ (C x) = C (φ₀ x)
def PointsUniformCondition : Prop := DerivationCondition_11 fun p _ _ _ H μ Λ _ _ a A _ => ∀ I (π : A) x x', RangeIsAlgClosedCondition p I π → distLeAdd (Ideal.span {π}) x x' →
  (∃! Y, PrimrecPrimrecRelCondition H a I x x' Y) ∧ ∀ Y, PrimrecPrimrecRelCondition H a I x x' Y → DerivationSubmoduleDiagonalCondition H Λ Y ∧ ChevalleyGroups.ForAllDataStdCondition (Ideal.span {π}) Y 1 ∧
    (π = p → ∃ Y', DerivationSubmoduleDiagonalCondition H Λ Y' ∧ Y * derivationSubmodule p H μ A = derivationSubmodule p H μ A * Y') ∧
    ∀ x'' Y', distLeAdd (Ideal.span {π}) x' x'' → PrimrecPrimrecRelCondition H a I x' x'' Y' → PrimrecPrimrecRelCondition H a I x x'' (Y' * Y)
def MatrixConditionMatrixCondition : Prop := DerivationCondition_11 fun p _ _ _ H μ _ R _ a A _ => ∀ m' (R' : Type) [CommRing R'] (a' : HasDerivAtCondition _ m' R') Λ' (η : R' →+* R) Γ,
  a'.SubringLamCondition p H μ Λ' → (∀ i, MvPowerSeriesLiftCondition H a a' (a.d i) (RingHom.id R) η Γ) → ∀ I (π : A) x x' Y Y', RangeIsAlgClosedCondition p I π →
    distLeAdd (Ideal.span {π}) x x' → PrimrecPrimrecRelCondition H a I x x' Y → PrimrecPrimrecRelCondition H a' I (x.comp η) (x'.comp η) Y' → Y' * Γ.map x = Γ.map x' * Y
def MvPolynomialSubringCondition_2 : Prop := DerivationCondition_11 fun p _ _ _ H μ Λ _ _ a A _ => ∀ (φ : A →+* A) x, IsRegularIsAdicCompleteCondition p A → Lift p φ → (∃! G, repEqZero p H a φ x G) ∧
  ∀ G, repEqZero p H a φ x G → submoduleInProof_38 p H μ Λ G ∧ (∀ d : Derivation ℤ A A, MvPowerSeriesLiftCondition H a a d x (φ.comp x) G) ∧
    ∀ x' G' Y, repEqZero p H a φ x' G' → PrimrecPrimrecRelCondition H a (Ideal.span {(p : A)}) x x' Y → CommuteIsHomogeneousCondition φ G G' Y
def ValuationConditionInlCondition : Prop := DerivationCondition_11 fun p _ _ _ H μ Λ _ _ a A _ => ∀ I (π : A) x, RangeIsAlgClosedCondition p I π →
  (∀ Z, SubmoduleCondition H μ Λ Z → ∃! x', distLeAdd (Ideal.span {π}) x x' ∧ ∃ Y, PrimrecPrimrecRelCondition H a I x x' Y ∧ AddSubgroupMonoEqZeroOfNegEqZeroOf H μ (Y * ex H (π • Z))) ∧
  ∀ g : FlipCondition _ A, DerivationSubmoduleDiagonalCondition H Λ g → (∀ i j, H.wt i ⬝ᵥ μ < H.wt j ⬝ᵥ μ → π ∣ g i j) →
    ∃! Z, SubmoduleCondition H μ Λ Z ∧ AddSubgroupMonoEqZeroOfNegEqZeroOf H μ (g * ex H (π • Z))
def DerivationConditionMvPowerSeries : Prop := DerivationCondition_11 fun p _ _ _ H μ Λ R _ a A _ => ∀ m' φ₀ (φ : MvPowerSeries (Fin m') A →+* _) x₀ G₀ G k₀, LiftDerivationConditionCondition p φ₀ φ →
  IsReduced (A ⧸ Ideal.span {(p : A)}) → repEqZero p H a φ₀ x₀ G₀ → submoduleInProof_38 p H μ Λ G → DerivationSubmoduleDiagonalCondition H Λ k₀ →
  CommuteIsHomogeneousCondition φ₀ G₀ (G.map constantCoeff) k₀ → ∃! z : (R →+* MvPowerSeries (Fin m') A) × FlipCondition _ _, DerivationSubmoduleDiagonalCondition H Λ z.2 ∧ AddSubgroupMonoEqZeroOfNegEqZeroOf H μ z.2 ∧
    (∃ G₁, repEqZero p H a φ z.1 G₁ ∧ CommuteIsHomogeneousCondition φ G₁ G z.2) ∧
    ∃ Y, PrimrecPrimrecRelCondition H a (Ideal.span {(p : A)}) x₀ (constantCoeff.comp z.1) Y ∧ z.2.map constantCoeff * Y = k₀
def DerivationConditionMCondition : Prop := DerivationCondition_11 fun p _ _ _ H μ _ _ _ a A _ => ∀ m' (R' : Type) [CommRing R'] (a' : HasDerivAtCondition _ m' R') Λ' m'' φ₀
  (φ : MvPowerSeries (Fin m'') A →+* _) x x' G G' Γ, a'.SubringLamCondition p H μ Λ' → LiftDerivationConditionCondition p φ₀ φ → repEqZero p H a φ x G → repEqZero p H a' φ x' G' →
    CommuteIsHomogeneousCondition φ G G' Γ → ∀ d : KillKillData (MvPowerSeries (Fin m'') A), (∀ c, d (C c) = 0) → MvPowerSeriesLiftCondition H a a' d x x' Γ
def LiftBijectiveCondition : Prop := CharZeroLieRingCondition fun p _ _ H μ Λ _ => ∀ (A : Type) [CommRing A] (φ₀ : A →+* A) (G₀ : FlipCondition _ A), IsRegularIsAdicCompleteCondition p A → Lift p φ₀ →
  Function.Bijective φ₀ → submoduleInProof_38 p H μ Λ G₀ → ∃ (m : ℕ) (a : HasDerivAtCondition _ m (MvPowerSeries (Fin m) A)), a.SubringLamCondition p H μ Λ ∧ LiftDerivationConditionCondition p φ₀ a.φ ∧
    (∀ i, a.t i = X i ∧ ∀ c, a.d i (C c) = 0) ∧ a.G.map constantCoeff = G₀

def CharZeroCondition_3 (Q : ∀ {p : ℕ}, Loc p → ℕ → Prop) : Prop := ∀ s : submoduleInProof_7, ∃ c, 0 < c ∧ ∀ p (e : Loc p), e.tosubmoduleInProof_7 = s → c < p → Q e c
variable {p : ℕ} (e : Loc p)
def Loc.C (g : FlipCondition e.s.N e.K) : FlipCondition e.s.N ℂ := g.map e.K.subtype
def Loc.DimFinrankCondition (Λ : ChevalleyGroups.LtImpl e.l) (ϱ : FlipCondition e.s.N ℂ) : Prop := ϱ ∈ ChevalleyGroups.G e.H Λ ⊤ ∧ (∀ i j, IsAlgebraic ↥(e.K ⊓ RingHom.eqLocusField
  e.v.σ.toRingHom (RingHom.id ℂ)) (ϱ i j)) ∧ ∀ τ : ℂ ≃+* ℂ, (∀ a, e.v.ν (τ a) = e.v.ν a) → ϱ⁻¹ * ϱ.map τ ∈ ChevalleyGroups.N e.H Λ ⊤
def Loc.DetTopCondition (ϱ : FlipCondition e.s.N ℂ) (g : FlipCondition e.s.N e.K) : Prop := g.map e.σ = g ∧ ϱ⁻¹ * e.C g * ϱ ∈ ChevalleyGroups.T e.H ⊤
def SubringCountableCondition : Prop := (∀ p (v : SubgroupZModCondition.MatrixSubmoduleArithmeticAction p) (s : submoduleInProof_7), ToMonoidHomUnderTheory.affineHeightIdeal v → ∃ e : Loc p, e.v = v ∧ e.tosubmoduleInProof_7 = s) ∧ ∀ p (e : Loc p),
  ChevalleyGroups.IsNoetherianRingMaximalIdeal e.W e.ϖ ∧ IsRegularIsAdicCompleteCondition p e.W ∧ IsRegularIsAdicCompleteCondition p e.w.V ∧ Lift p e.toRingHomSubtype ∧ Function.Bijective e.toRingHomSubtype ∧
    IsAlgClosed (IsLocalRing.ResidueField e.W) ∧ (∀ x : e.w.V, ∃ a, e.v.ν (x - e.ι a).1 < 1) ∧
    ∀ a : e.K, e.σ a = a ↔ ∀ ε : ℝ, 0 < ε → ∃ q : ℚ, e.v.ν (a - q) < ε
def SubMembershipValuationCondition : Prop := CharZeroCondition_3 fun {p} e c => ∀ Λ b ϱ (B : ℕ), e.Xb Λ e.μ b 1 → e.DimFinrankCondition Λ ϱ → e.DetTopCondition ϱ b →
  (∀ i j, e.v.ν (ϱ i j) ≤ p ^ B) → ∃ h₁, e.Xb Λ e.μ b h₁ ∧ e.TotalDegreeCondition (c * (B + 1)) h₁ ∧
    (∀ j, e.DetTopCondition ϱ j → (∀ i, e.v.ν ((ϱ⁻¹ * e.C j * ϱ) i i - 1) < 1) → e.SubalgebraToSubringCondition h₁ (j * h₁)) ∧
    (∃ f, 0 < f ∧ f ≤ p ^ c ∧ f ∣ SubgroupZModCondition.natDegreeBound c p ∧ e.SubalgebraToSubringCondition h₁ (h₁.map (e.σ ^ f : e.K ≃+* e.K))) ∧
    ϱ⁻¹ * ϱ.map (e.v.σ ^ c : ℂ ≃+* ℂ) ∈ ChevalleyGroups.T e.H ⊤ ∧ ∀ N, ∃ w ∈ ChevalleyGroups.N e.H Λ (⊤ : Subring ℂ), ∀ h ∈ ChevalleyGroups.G e.H Λ ⊤,
      e.SubalgebraToSubringCondition (e.matrixMvPolynomial_3 b N h₁) h → (∃ k ∈ ChevalleyGroups.G e.H ⊤ e.W.toSubring, h⁻¹ * b * h.map e.σ = k * e.H.finrankEqSubmodule e.μ e.ϖ) →
      ∃ Z, SubmoduleCondition e.H e.μ Λ Z ∧ (∀ i, e.v.ν (Z i) ^ c ≤ (p : ℝ)⁻¹) ∧ AddSubgroupMonoEqZeroOfNegEqZeroOf e.H e.μ ((ϱ * w)⁻¹ * e.C h * ex e.H Z)

end PureShimura.PadicFrobenius
