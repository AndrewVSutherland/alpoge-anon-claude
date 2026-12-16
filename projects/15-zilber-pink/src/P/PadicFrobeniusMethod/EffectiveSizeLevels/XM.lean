import P.PadicFrobeniusMethod.SenTheory.MvPowerSeriesX
import P.PadicFrobeniusMethod.EffectiveSizeLevels.AnalyticAtFderivCondition
import P.PadicFrobeniusMethod.EffectiveSizeLevels.ExponentiationThreshold
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.EffectiveWitnesses.MvPolynomialCarrier_2]
set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicFrobenius
open Matrix MvPowerSeries
open SubgroupZModCondition (SingleSubmoduleSpanCoprimeData)
def XCondition (naturalInProof_36 : ℕ) (Sₜ : PureShimuraBounds.Y.EncArrTopEncData) (Q : ∀ (_ : ℕ) {n l m : ℕ} (_ : SingleSubmoduleSpanCoprimeData n l) (_ : Fin l → ℤ) (_ : ChevalleyGroups.LtImpl l) {R : Type} [CommRing R] (_ : HasDerivAtCondition n m R)
    (A : Type) [CommRing A], Prop) : Prop :=
  SubalgebraPrimeCondition (naturalInProof_36 := naturalInProof_36) (Sₜ := Sₜ) fun p _ _ H μ Λ _ => ∀ m (R : Type) [CommRing R] (a : HasDerivAtCondition _ m R), a.SubringLamCondition p H μ Λ → ∀ (A : Type) [CommRing A], Q p H μ Λ a A
theorem XCondition.up {exponentiationInProof_2 naturalInProof_36 localPriority : ℕ} {Sₜ exponentiationInProof_3 : PureShimuraBounds.Y.EncArrTopEncData} {Q} (hEqInProof_47 : XCondition (naturalInProof_36 := exponentiationInProof_2) (Sₜ := exponentiationInProof_3) Q) [hRelativeInequalityAtIdentity : PureShimuraBounds.Y.Bd Sₜ exponentiationInProof_3 localPriority]
    [PureShimuraBounds.Y.Le (Nat.add exponentiationInProof_2 localPriority) naturalInProof_36] : XCondition (naturalInProof_36 := naturalInProof_36) (Sₜ := Sₜ) Q := PureShimura.PadicFrobenius.SubalgebraPrimeCondition.up hEqInProof_47
variable {n l m m' : ℕ} (H : SingleSubmoduleSpanCoprimeData n l) {R R' A : Type} [CommRing R] [CommRing R'] [CommRing A]
def MvPolynomialTopCondition_4 : Prop := XCondition (naturalInProof_36 := (PureShimuraBounds.Y.mvPolynomialInProof_3 2)) (Sₜ := PureShimuraBounds.Y.EncArrTopEncData.top) fun p _ _ _ H μ Λ _ _ a A _ => ∀ I (π : A) x x', RangeIsAlgClosedCondition p I π → distLeAdd (Ideal.span {π}) x x' →
  (∃! Y, PrimrecPrimrecRelCondition H a I x x' Y) ∧ ∀ Y, PrimrecPrimrecRelCondition H a I x x' Y → DerivationSubmoduleDiagonalCondition H Λ Y ∧ ChevalleyGroups.ForAllDataStdCondition (Ideal.span {π}) Y 1 ∧
    (π = p → ∃ Y', DerivationSubmoduleDiagonalCondition H Λ Y' ∧ Y * derivationSubmodule p H μ A = derivationSubmodule p H μ A * Y') ∧
    ∀ x'' Y', distLeAdd (Ideal.span {π}) x' x'' → PrimrecPrimrecRelCondition H a I x' x'' Y' → PrimrecPrimrecRelCondition H a I x x'' (Y' * Y)
def MvPolynomialTopCondition_9 : Prop := XCondition (naturalInProof_36 := (PureShimuraBounds.Y.mvPolynomialInProof_3 1)) (Sₜ := PureShimuraBounds.Y.EncArrTopEncData.top) fun p _ _ _ H μ _ R _ a A _ => ∀ m' (R' : Type) [CommRing R'] (a' : HasDerivAtCondition _ m' R') Λ' (η : R' →+* R) Γ,
  a'.SubringLamCondition p H μ Λ' → (∀ i, MvPowerSeriesLiftCondition H a a' (a.d i) (RingHom.id R) η Γ) → ∀ I (π : A) x x' Y Y', RangeIsAlgClosedCondition p I π →
    distLeAdd (Ideal.span {π}) x x' → PrimrecPrimrecRelCondition H a I x x' Y → PrimrecPrimrecRelCondition H a' I (x.comp η) (x'.comp η) Y' → Y' * Γ.map x = Γ.map x' * Y
def MvPolynomialTopCondition_2 : Prop := XCondition (naturalInProof_36 := (PureShimuraBounds.Y.mvPolynomialInProof_3 2)) (Sₜ := PureShimuraBounds.Y.EncArrTopEncData.top) fun p _ _ _ H μ Λ _ _ a A _ => ∀ (φ : A →+* A) x, IsRegularIsAdicCompleteCondition p A → Lift p φ → (∃! G, repEqZero p H a φ x G) ∧
  ∀ G, repEqZero p H a φ x G → submoduleInProof_38 p H μ Λ G ∧ (∀ d : Derivation ℤ A A, MvPowerSeriesLiftCondition H a a d x (φ.comp x) G) ∧
    ∀ x' G' Y, repEqZero p H a φ x' G' → PrimrecPrimrecRelCondition H a (Ideal.span {(p : A)}) x x' Y → CommuteIsHomogeneousCondition φ G G' Y
def MvPolynomialTopCondition_6 : Prop := XCondition (naturalInProof_36 := (PureShimuraBounds.Y.mvPolynomialInProof_3 2)) (Sₜ := PureShimuraBounds.Y.EncArrTopEncData.top) fun p _ _ _ H μ Λ _ _ a A _ => ∀ I (π : A) x, RangeIsAlgClosedCondition p I π →
  (∀ Z, SubmoduleCondition H μ Λ Z → ∃! x', distLeAdd (Ideal.span {π}) x x' ∧ ∃ Y, PrimrecPrimrecRelCondition H a I x x' Y ∧ AddSubgroupMonoEqZeroOfNegEqZeroOf H μ (Y * ex H (π • Z))) ∧
  ∀ g : FlipCondition _ A, DerivationSubmoduleDiagonalCondition H Λ g → (∀ i j, H.wt i ⬝ᵥ μ < H.wt j ⬝ᵥ μ → π ∣ g i j) →
    ∃! Z, SubmoduleCondition H μ Λ Z ∧ AddSubgroupMonoEqZeroOfNegEqZeroOf H μ (g * ex H (π • Z))
def MvPolynomialTopCondition_14 : Prop := XCondition (naturalInProof_36 := (PureShimuraBounds.Y.mvPolynomialInProof_3 4)) (Sₜ := PureShimuraBounds.Y.EncArrTopEncData.top) fun p _ _ _ H μ Λ R _ a A _ => ∀ m' φ₀ (φ : MvPowerSeries (Fin m') A →+* _) x₀ G₀ G k₀, LiftDerivationConditionCondition p φ₀ φ →
  IsReduced (A ⧸ Ideal.span {(p : A)}) → repEqZero p H a φ₀ x₀ G₀ → submoduleInProof_38 p H μ Λ G → DerivationSubmoduleDiagonalCondition H Λ k₀ →
  CommuteIsHomogeneousCondition φ₀ G₀ (G.map constantCoeff) k₀ → ∃! z : (R →+* MvPowerSeries (Fin m') A) × FlipCondition _ _, DerivationSubmoduleDiagonalCondition H Λ z.2 ∧ AddSubgroupMonoEqZeroOfNegEqZeroOf H μ z.2 ∧
    (∃ G₁, repEqZero p H a φ z.1 G₁ ∧ CommuteIsHomogeneousCondition φ G₁ G z.2) ∧
    ∃ Y, PrimrecPrimrecRelCondition H a (Ideal.span {(p : A)}) x₀ (constantCoeff.comp z.1) Y ∧ z.2.map constantCoeff * Y = k₀
def MvPolynomialTopCondition_26 : Prop := XCondition (naturalInProof_36 := (PureShimuraBounds.Y.mvPolynomialInProof_3 3)) (Sₜ := PureShimuraBounds.Y.EncArrTopEncData.top) fun p _ _ _ H μ _ _ _ a A _ => ∀ m' (R' : Type) [CommRing R'] (a' : HasDerivAtCondition _ m' R') Λ' m'' φ₀
  (φ : MvPowerSeries (Fin m'') A →+* _) x x' G G' Γ, a'.SubringLamCondition p H μ Λ' → LiftDerivationConditionCondition p φ₀ φ → repEqZero p H a φ x G → repEqZero p H a' φ x' G' →
    CommuteIsHomogeneousCondition φ G G' Γ → ∀ d : KillKillData (MvPowerSeries (Fin m'') A), (∀ c, d (C c) = 0) → MvPowerSeriesLiftCondition H a a' d x x' Γ
def MvPolynomialTopCondition_118 : Prop := SubalgebraPrimeCondition (naturalInProof_36 := (PureShimuraBounds.Y.mvPolynomialInProof_3 2)) (Sₜ := PureShimuraBounds.Y.EncArrTopEncData.top) fun p _ _ H μ Λ _ => ∀ (A : Type) [CommRing A] (φ₀ : A →+* A) (G₀ : FlipCondition _ A), IsRegularIsAdicCompleteCondition p A → Lift p φ₀ →
  Function.Bijective φ₀ → submoduleInProof_38 p H μ Λ G₀ → ∃ (m : ℕ) (a : HasDerivAtCondition _ m (MvPowerSeries (Fin m) A)), a.SubringLamCondition p H μ Λ ∧ LiftDerivationConditionCondition p φ₀ a.φ ∧
    (∀ i, a.t i = X i ∧ ∀ c, a.d i (C c) = 0) ∧ a.G.map constantCoeff = G₀
def SubmoduleMatrixCondition_5 (naturalInProof_36 : ℕ) (Sₜ : PureShimuraBounds.Y.EncArrTopEncData) (Q : ∀ {p : ℕ}, Loc p → ℕ → Prop) : Prop := ∀ s : submoduleInProof_7, PureShimuraBounds.Y.matrixInProof_7 ((PureShimuraBounds.Y.subringInProof_5 s).depGt (Sₜ)) naturalInProof_36 PureShimuraBounds.Y.subringInProof_5 fun c => 0 < c ∧ ∀ p (e : Loc p), e.tosubmoduleInProof_7 = s → c < p → Q e c
theorem SubmoduleMatrixCondition_5.up {exponentiationInProof_2 naturalInProof_36 localPriority : ℕ} {Sₜ exponentiationInProof_3 : PureShimuraBounds.Y.EncArrTopEncData} {Q} (hEqInProof_47 : SubmoduleMatrixCondition_5 (naturalInProof_36 := exponentiationInProof_2) (Sₜ := exponentiationInProof_3) Q) [hRelativeInequalityAtIdentity : PureShimuraBounds.Y.Bd Sₜ exponentiationInProof_3 localPriority]
    [PureShimuraBounds.Y.Le (Nat.add exponentiationInProof_2 localPriority) naturalInProof_36] : SubmoduleMatrixCondition_5 (naturalInProof_36 := naturalInProof_36) (Sₜ := Sₜ) Q := @fun x0 => (@hEqInProof_47 x0).lift hRelativeInequalityAtIdentity
variable {p : ℕ} (e : Loc p)
def MvPolynomialTopCondition_114 : Prop := SubmoduleMatrixCondition_5 (naturalInProof_36 := (PureShimuraBounds.Y.mvPolynomialInProof_3 3)) (Sₜ := PureShimuraBounds.Y.EncArrTopEncData.top) fun {p} e c => ∀ Λ b ϱ (B : ℕ), e.Xb Λ e.μ b 1 → e.DimFinrankCondition Λ ϱ → e.DetTopCondition ϱ b →
  (∀ i j, e.v.ν (ϱ i j) ≤ p ^ B) → ∃ h₁, e.Xb Λ e.μ b h₁ ∧ e.TotalDegreeCondition (c * (B + 1)) h₁ ∧
    (∀ j, e.DetTopCondition ϱ j → (∀ i, e.v.ν ((ϱ⁻¹ * e.C j * ϱ) i i - 1) < 1) → e.SubalgebraToSubringCondition h₁ (j * h₁)) ∧
    (∃ f, 0 < f ∧ f ≤ p ^ c ∧ f ∣ SubgroupZModCondition.natDegreeBound c p ∧ e.SubalgebraToSubringCondition h₁ (h₁.map (e.σ ^ f : e.K ≃+* e.K))) ∧
    ϱ⁻¹ * ϱ.map (e.v.σ ^ c : ℂ ≃+* ℂ) ∈ ChevalleyGroups.T e.H ⊤ ∧ ∀ N, ∃ w ∈ ChevalleyGroups.N e.H Λ (⊤ : Subring ℂ), ∀ h ∈ ChevalleyGroups.G e.H Λ ⊤,
      e.SubalgebraToSubringCondition (e.matrixMvPolynomial_3 b N h₁) h → (∃ k ∈ ChevalleyGroups.G e.H ⊤ e.W.toSubring, h⁻¹ * b * h.map e.σ = k * e.H.finrankEqSubmodule e.μ e.ϖ) →
      ∃ Z, SubmoduleCondition e.H e.μ Λ Z ∧ (∀ i, e.v.ν (Z i) ^ c ≤ (p : ℝ)⁻¹) ∧ AddSubgroupMonoEqZeroOfNegEqZeroOf e.H e.μ ((ϱ * w)⁻¹ * e.C h * ex e.H Z)
end PureShimura.PadicFrobenius
