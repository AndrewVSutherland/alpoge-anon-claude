import P.PadicFrobeniusMethod.WeightSupportedMatrices.IsSaturated
import P.PadicFrobeniusMethod.EffectiveSizeLevels.AnalyticAtFderivCondition
import P.PadicFrobeniusMethod.EffectiveSizeLevels.XM
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.EffectiveWitnesses.MvPolynomialCarrier_2]
set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicFrobenius
open Matrix MvPowerSeries
open SubgroupZModCondition (SingleSubmoduleSpanCoprimeData)
section
variable (p : ℕ) {n l m : ℕ} (H : SingleSubmoduleSpanCoprimeData n l) (μ : Fin l → ℤ) (Λ : ChevalleyGroups.LtImpl l) {A R : Type} [CommRing A] [CommRing R]
end
def ConstantCoeffCondition_2 (naturalInProof_36 : ℕ) (Sₜ : PureShimuraBounds.Y.EncArrTopEncData) (Q : ∀ {p : ℕ} (e : Loc p), subringPadicAlgCl e → ℕ → Prop) : Prop := SubmoduleMatrixCondition_5 (naturalInProof_36 := naturalInProof_36) (Sₜ := Sₜ) fun e c => ∀ r, Q e r c
theorem ConstantCoeffCondition_2.up {exponentiationInProof_2 naturalInProof_36 localPriority : ℕ} {Sₜ exponentiationInProof_3 : PureShimuraBounds.Y.EncArrTopEncData} {Q} (hEqInProof_47 : ConstantCoeffCondition_2 (naturalInProof_36 := exponentiationInProof_2) (Sₜ := exponentiationInProof_3) Q) [hRelativeInequalityAtIdentity : PureShimuraBounds.Y.Bd Sₜ exponentiationInProof_3 localPriority]
    [PureShimuraBounds.Y.Le (Nat.add exponentiationInProof_2 localPriority) naturalInProof_36] : ConstantCoeffCondition_2 (naturalInProof_36 := naturalInProof_36) (Sₜ := Sₜ) Q := PureShimura.PadicFrobenius.SubmoduleMatrixCondition_5.up hEqInProof_47
def MvPolynomialTopCondition_39 : Prop := SubmoduleMatrixCondition_5 (naturalInProof_36 := (PureShimuraBounds.Y.mvPolynomialInProof_3 1)) (Sₜ := PureShimuraBounds.Y.EncArrTopEncData.top) fun e _ => Nonempty (subringPadicAlgCl e)
def MvPolynomialTopCondition_27 : Prop := ConstantCoeffCondition_2 (naturalInProof_36 := (PureShimuraBounds.Y.mvPolynomialInProof_3 1)) (Sₜ := PureShimuraBounds.Y.EncArrTopEncData.top) fun {p} e r _ => Monotone r.A ∧ (∀ d s, r.ι s ∈ r.A d) ∧ (∀ y ∈ r.A 0, ∃ s, y = r.ι s) ∧ ∀ d j, 2 * j ≤ d →
  ∃ u π : r.A d, u.1 = p * r.τ⁻¹.1 ^ d ∧ π.1 = p * r.τ⁻¹.1 ^ j ∧ RangeIsAlgClosedCondition p (Ideal.span {u}) π ∧
    (∀ t : e.w.V, e.v.ν t.1 < 1 → (p : ℝ)⁻¹ < e.v.ν t.1 ^ d → ∃ ev, r.subringInProof_10 d t ev) ∧
    ∀ y : r.A d, (∀ t ev, r.subringInProof_10 d t ev → ev y = 0) → y = 0
def MvPolynomialTopCondition_76 : Prop := ConstantCoeffCondition_2 (naturalInProof_36 := (PureShimuraBounds.Y.mvPolynomialInProof_3 1)) (Sₜ := PureShimuraBounds.Y.EncArrTopEncData.top) fun {p} e r _ => (∀ y, IsAlgebraic r.ι.range y → ∃ d j, r.τ.1 ^ j * y ∈ r.A d) ∧
  ∀ (s : SubmoduleSystemMatrixCondition 1 e.W) (j : ℕ) y, ¬ (p : e.W) ∣ coeff (Finsupp.single 0 j) s → r.ι s * y ∈ r.ι.range → ∀ d, j ≤ d → r.τ.1 ^ j * y ∈ r.A d
def MvPolynomialTopCondition_102 : Prop := ConstantCoeffCondition_2 (naturalInProof_36 := (PureShimuraBounds.Y.mvPolynomialInProof_3 1)) (Sₜ := PureShimuraBounds.Y.EncArrTopEncData.top) fun {p} _ r _ => ∀ n (c : FlipCondition n r.O) (B B' : FlipCondition n (SubmoduleSystemMatrixCondition 1 _)) d j, (∀ a b, r.τ.1 ^ j * c a b ∈ r.A d) →
  (p : r.O) ^ 2 • c.map r.φ = B.map r.ι * c * B'.map r.ι → ∃ c₀ : FlipCondition n (SubmoduleSystemMatrixCondition 1 _), c = c₀.map r.ι
def MvPolynomialTopCondition_62 : Prop := ConstantCoeffCondition_2 (naturalInProof_36 := (PureShimuraBounds.Y.mvPolynomialInProof_3 1)) (Sₜ := PureShimuraBounds.Y.EncArrTopEncData.top) fun {p} e r _ => ∃ (φ₂ : SubmoduleSystemMatrixCondition 2 e.W →+* _) (axImpl : Fin 2 → SubmoduleSystemMatrixCondition 2 e.W →+* SubmoduleSystemMatrixCondition 1 e.W) (pr : Fin 2 → SubmoduleSystemMatrixCondition 1 e.W →+* SubmoduleSystemMatrixCondition 2 e.W)
  (β : SubmoduleSystemMatrixCondition 2 e.W →+* PowerSeries r.O), LiftDerivationConditionCondition p e.toRingHomSubtype φ₂ ∧ IsSaturatedImpl p β ∧ PowerSeries.constantCoeff.comp β = r.ι.comp (axImpl 0) ∧
  (∀ c, β (C c) = .C (r.ι (C c))) ∧ (∀ φ' : PowerSeries r.O →+* PowerSeries r.O, φ' .X = .X ^ p → (∀ c, φ' (.C c) = .C (r.φ c)) →
    φ'.comp β = β.comp φ₂) ∧ ∀ i, r.φ₁.comp (axImpl i) = (axImpl i).comp φ₂ ∧ constantCoeff.comp (axImpl i) = constantCoeff ∧
    (pr i).comp C = C ∧ ∀ j, (axImpl i).comp (pr j) = if i = j then RingHom.id _ else C.comp constantCoeff
def MvPolynomialTopCondition_42 : Prop := SubalgebraPrimeCondition (naturalInProof_36 := (PureShimuraBounds.Y.mvPolynomialInProof_3 3)) (Sₜ := PureShimuraBounds.Y.EncArrTopEncData.top) fun p n _ H μ Λ _ => ∀ (A : Type) [CommRing A] (φ : A →+* A) N (G G' γ : FlipCondition n A), IsRegularIsAdicCompleteCondition p A →
  Pair p H μ Λ φ N G G' γ → Pair p H μ Λ φ (2 * N) G (G'.map (φ ^ N : A →+* A)) (constInProof φ G γ N) ∧
    (∀ k, DerivationSubmoduleDiagonalCondition H Λ k → AddSubgroupMonoEqZeroOfNegEqZeroOf H μ γ → (AddSubgroupMonoEqZeroOfNegEqZeroOf H μ (k * γ) ↔ AddSubgroupMonoEqZeroOfNegEqZeroOf H μ k)) ∧
    ∀ m (ψ : SubmoduleSystemMatrixCondition m A →+* SubmoduleSystemMatrixCondition m A) G₁ hScIdentity Γ, LiftDerivationConditionCondition p φ ψ → MetricBallCondition p H μ Λ ψ G G' γ G₁ hScIdentity Γ → Pair p H μ Λ ψ N G₁ hScIdentity Γ ∧
      G₁.map constantCoeff = G ∧ hScIdentity.map constantCoeff = G' ∧ Γ.map constantCoeff = γ
def SubalgebraMvPolynomialCondition : Prop := ChevalleyGroups.StdMatrixCondition (naturalInProof_36 := (PureShimuraBounds.Y.mvPolynomialInProof_3 2)) (Sₜ := PureShimuraBounds.Y.EncArrTopEncData.top) fun H c Λ => ∀ (A : Type) [CommRing A] [IsLocalRing A], ChevalleyGroups.SubringLamCondition c (⊤ : Subring A) → ∀ g : FlipCondition _ A,
  DerivationSubmoduleDiagonalCondition H Λ g → ChevalleyGroups.ForAllDataStdCondition (IsLocalRing.maximalIdeal A) g 1 → g ∈ ChevalleyGroups.G H Λ ⊤
def MvPolynomialTopCondition_82 : Prop := SubalgebraPrimeCondition (naturalInProof_36 := (PureShimuraBounds.Y.mvPolynomialInProof_3 3)) (Sₜ := PureShimuraBounds.Y.EncArrTopEncData.top) fun p n _ H μ Λ _ => ∀ (B : Type) [CommRing B] (φ : B →+* B) N (G G' Γ : FlipCondition n B), IsRegularIsAdicCompleteCondition p B → Lift p φ →
  IsSaturatedSubalgebraCondition p B → Pair p H μ Λ φ N G G' Γ → IsUnit (coeffEqSum H μ G) → IsUnit (coeffEqSum H μ G') →
  ∃ Z, SubmoduleCondition H μ Λ Z ∧ AddSubgroupMonoEqZeroOfNegEqZeroOf H μ (ex H ((p : B) • Z) * constInProof φ G Γ N)
variable {p : ℕ} (e : Loc p)
def MvPolynomialTopCondition_61 : Prop := ConstantCoeffCondition_2 (naturalInProof_36 := (PureShimuraBounds.Y.mvPolynomialInProof_3 2)) (Sₜ := PureShimuraBounds.Y.EncArrTopEncData.top) fun {p} e r c => ∀ Λ b, (∀ h, e.Xb Λ e.μ b h → ∃ k ∈ ChevalleyGroups.G e.H Λ e.W.toSubring, ∃ G, e.Wf Λ b (h * k) G) ∧
  (∀ h G, e.Wf Λ b h G → b ∈ ChevalleyGroups.G e.H Λ ⊤ → e.Xb Λ e.μ b h) ∧
  ∀ N h h' G₀ G₀', e.Xb Λ e.μ b h → e.Wf Λ b h G₀ → e.Wf Λ b h' G₀' → e.TotalDegreeCondition N (h⁻¹ * h') →
    ∃ G G' Γ, SubtypePairCondition e r Λ N b h h' G G' Γ ∧ TotalDegreeTopCondition (c * p) G ∧ TotalDegreeTopCondition c Γ
def MvPolynomialSubringCondition_6 : Prop := ∀ c₀ : ℕ, ConstantCoeffCondition_2 (naturalInProof_36 := (PureShimuraBounds.Y.mvPolynomialInProof_3 4)) (Sₜ := PureShimuraBounds.Y.subringInProof_5 c₀) fun {p} e r c => ∀ Λ N b h h' G G' Γ, SubtypePairCondition e r Λ N b h h' G G' Γ →
  ∃ j, r.ArithmeticCardConditionCarrier Λ j (constInProof r.φ₁ G Γ N) ∧ (TotalDegreeTopCondition (c₀ * p) G → TotalDegreeTopCondition c₀ Γ → j ≤ c * p ^ N)
def MvPolynomialTopCondition_41 : Prop := ConstantCoeffCondition_2 (naturalInProof_36 := (PureShimuraBounds.Y.mvPolynomialInProof_3 4)) (Sₜ := PureShimuraBounds.Y.EncArrTopEncData.top) fun {p} e r _ => ∀ m (R : Type) [CommRing R] (a : HasDerivAtCondition _ m R) x G₂ (G : FlipCondition _ (SubmoduleSystemMatrixCondition 1 e.W)) g, a.SubringLamCondition p e.H e.μ ⊤ →
  a.subringInProof_5 p → baseVarInProof r.ρ x → (∀ i, IsAlgebraic r.ι.range (x (a.t i))) → (∀ i j, IsAlgebraic r.ι.range (g i j)) → Lie.IsUnitCondition e.H.L g →
  submoduleInProof_38 p e.H e.μ ⊤ G → repEqZero p e.H a r.φ x G₂ → CommuteIsHomogeneousCondition r.φ (G.map r.ι) G₂ g → ∃ f k, FamImpl p e.H e.μ ⊤ a r.φ₁ G f k ∧
    PrimrecPrimrecRelCondition e.H a (Ideal.span {(p : r.O)}) (r.ι.comp f) x (g * k.map r.ι)
end PureShimura.PadicFrobenius
