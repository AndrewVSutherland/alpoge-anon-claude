import P.PadicFrobeniusMethod.FrobeniusDeformations.RelativeInequalityAt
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
variable {D : Dt} {𝒞 : D.BaseBaseIsAlgebraicYData} {p : ℕ} [Fact p.Prime] {e : padicAlgCl D 𝒞 p}
section
variable {L : ℕ} (a a' : matrixInProof_3.EtaleCoordinates e.w 𝒞 e.s L) {A : Type} [CommRing A]
variable (r : subringPadicAlgCl e.toLoc)
end
variable {r : subringPadicAlgCl e.toLoc} {N : ℕ} (𝔞 : AdImpl r N)
def ToLocCondition_2 (naturalInProof_36 : ℕ) (Sₜ : PureShimuraBounds.Y.EncArrTopEncData) (Q : ∀ {D : Dt} {𝒞 : D.BaseBaseIsAlgebraicYData} {p : ℕ} [Fact p.Prime] (e : padicAlgCl D 𝒞 p), subringPadicAlgCl e.toLoc → ℕ → Prop) : Prop :=
  SubgroupTopCondition (naturalInProof_36 := naturalInProof_36) (Sₜ := Sₜ) fun e c => ∀ r, Q e r c
theorem ToLocCondition_2.up {exponentiationInProof_2 naturalInProof_36 localPriority : ℕ} {Sₜ exponentiationInProof_3 : PureShimuraBounds.Y.EncArrTopEncData} {Q} (hEqInProof_47 : ToLocCondition_2 (naturalInProof_36 := exponentiationInProof_2) (Sₜ := exponentiationInProof_3) Q) [hRelativeInequalityAtIdentity : PureShimuraBounds.Y.Bd Sₜ exponentiationInProof_3 localPriority]
    [PureShimuraBounds.Y.Le (Nat.add exponentiationInProof_2 localPriority) naturalInProof_36] : ToLocCondition_2 (naturalInProof_36 := naturalInProof_36) (Sₜ := Sₜ) Q := PureShimura.PadicFrobenius.SubgroupTopCondition.up hEqInProof_47
def MvPolynomialTopCondition_33 : Prop := SubgroupTopCondition (naturalInProof_36 := (PureShimuraBounds.Y.mvPolynomialInProof_3 9)) (Sₜ := PureShimuraBounds.Y.EncArrTopEncData.top) fun e _ => SubmonoidEndCondition e fun {M} a O _ j φ => ∀ N, ∀ a' ∈ e.𝒜 M, ∀ c ∈ e.𝒜 M, ∀ η g κ x G (x' : c.R →+* O) Γ,
  matrixInProof_3.Over c a' η g 1 → MatrixLiftCondition e a φ x G → IsUnit (coeffEqSum e.H e.μ G) → PrImpl e c j x' →
  matrixPowerSeries e N a a' κ j x (x'.comp η) (g.1.map x' * Γ) → matrixPowerSeries e N a c κ j x x' Γ
def MvPolynomialTopCondition_15 : Prop := SubgroupTopCondition (naturalInProof_36 := (PureShimuraBounds.Y.mvPolynomialInProof_3 2)) (Sₜ := PureShimuraBounds.Y.EncArrTopEncData.top) fun {D _ p _} e _ => ∀ L N, ∀ a ∈ e.𝒜 L, ∀ a' ∈ e.𝒜 L, ∀ κ (A : Type) [CommRing A] (j : e.W →+* A) x x' Γ,
  (∀ (B : Type) [CommRing B] (β : A →+* B), (HsInProof e N a a' κ j x x' Γ → HsInProof e N a a' κ (β.comp j) (β.comp x) (β.comp x') (Γ.map β)) ∧
    (Function.Injective β → HsInProof e N a a' κ (β.comp j) (β.comp x) (β.comp x') (Γ.map β) → HsInProof e N a a' κ j x x' Γ) ∧
    (IsSaturatedImpl p β → IsRegular (p : B) → matrixPowerSeries e N a a' κ (β.comp j) (β.comp x) (β.comp x') (Γ.map β) → matrixPowerSeries e N a a' κ j x x' Γ)) ∧
  (matrixPowerSeries e N a a' κ j x x' Γ → (∀ (B : Type) [CommRing B] (β : A →+* B), matrixPowerSeries e N a a' κ (β.comp j) (β.comp x) (β.comp x') (Γ.map β)) ∧
    (IsRegularIsAdicCompleteCondition p A → HsInProof e N a a' κ j x x' Γ ∧ AddSubgroupMonoEqZeroOfNegEqZeroOf e.H e.μ Γ) ∧ (∀ κ', SubfieldCoprimeCondition L κ κ' → matrixPowerSeries e N a a' κ' j x x' Γ) ∧
    ∀ L' d, ∀ b ∈ e.𝒜 L', ∀ b' ∈ e.𝒜 L', ∀ η g α η' g' α', ∀ κ' ∈ existsSingle D p 3, Nat.Coprime d p → L' * d ^ 2 ∣ L → 3 ∣ L' → κ ∈ existsSingle D p 3 →
      matrixInProof_3.DenEqvCondition D D d α → matrixInProof_3.DenEqvCondition D D d α' → matrixInProof_3.Over a b η g α → matrixInProof_3.Over a' b' η' g' α' → κ' * matrixInProof_10 p α = matrixInProof_10 p α' * κ →
      matrixPowerSeries e N b b' κ' j (x.comp η) (x'.comp η') (g'.1.map x' * Γ * g⁻¹.1.map x))
def MvPolynomialTopCondition_45 : Prop := SubgroupTopCondition (naturalInProof_36 := (PureShimuraBounds.Y.mvPolynomialInProof_3 5)) (Sₜ := PureShimuraBounds.Y.EncArrTopEncData.top) fun {D _ p _} e _ => ∀ L L', ∀ a ∈ e.𝒜 L, ∀ b ∈ e.𝒜 L', ∀ η g α d, Nat.Coprime d p → matrixInProof_3.DenEqvCondition D D d α →
  matrixInProof_3.Over a b η g α → ∀ (A : Type) [CommRing A] (x : a.R →+* A), (∀ φ G k, IsRegularIsAdicCompleteCondition p A → Lift p φ →
    (MatrixLiftCondition_3 a φ G x (k * g.1.map x) ↔ MatrixLiftCondition_3 b φ G (x.comp η) k)) ∧ ∀ I (π : A) x' Y, RangeIsAlgClosedCondition p I π → distLeAdd (Ideal.span {π}) x x' →
    SubringSubtypeCondition_2 a I x x' Y → SubringSubtypeCondition_2 b I (x.comp η) (x'.comp η) (g.1.map x' * Y * g⁻¹.1.map x)
def MvPolynomialTopCondition_32 : Prop := ToLocCondition_2 (naturalInProof_36 := (PureShimuraBounds.Y.mvPolynomialInProof_3 5)) (Sₜ := PureShimuraBounds.Y.EncArrTopEncData.top) fun {_ _ p _} e r _ => InjectiveInlCondition e → ∀ M : ℕ, M.Coprime p → ∀ a ∈ e.𝒜 (3 * M), ∀ a' ∈ e.𝒜 (3 * M),
  ∀ N κ f f' Γ k k' j d, ToLocCondition a a' r N κ f f' (k'⁻¹ * Γ * k) → mvPolynomialInProof_6 p e.H ⊤ (2 * N) Γ → (∀ l ∈ ({k, k'} : Set _), DerivationSubmoduleDiagonalCondition e.H ⊤ l ∧ AddSubgroupMonoEqZeroOfNegEqZeroOf e.H e.μ l) →
  r.ArithmeticCardConditionCarrier ⊤ j Γ → 2 * j ≤ d → ∀ (i : SubmoduleSystemMatrixCondition 1 e.W →+* r.A d) (u π : r.A d), (r.A d).subtype.comp i = r.ι → u.1 = p * r.τ⁻¹.1 ^ d →
  π.1 = p * r.τ⁻¹.1 ^ j → ∃ x' Y, distLeAdd (Ideal.span {π}) (i.comp f') x' ∧ SubringSubtypeCondition_2 a' (Ideal.span {u}) (i.comp f') x' Y ∧
    matrixPowerSeries e N a a' κ (r.ι.comp C) (r.ι.comp f) ((r.A d).subtype.comp x') ((Y * (k'⁻¹ * Γ * k).map i).map (r.A d).subtype) ∧
    ∀ t ev, r.subringInProof_10 d t ev → ∃ α y, ConstVarSaturationData e N a a' κ α y (ev.comp (i.comp f)) (ev.comp x') ((Y * (k'⁻¹ * Γ * k).map i).map ev)
def MvPolynomialTopCondition_34 : Prop := ToLocCondition_2 (naturalInProof_36 := (PureShimuraBounds.Y.mvPolynomialInProof_3 15)) (Sₜ := PureShimuraBounds.Y.EncArrTopEncData.top) fun {D _ p _} e r _ => InjectiveInlCondition e → ∀ N (𝔞 : AdImpl r N) (P : Pt e), frameInProof P 𝔞.h 𝔞.b → P.a ∈ existsSingle D p 3 →
  ∀ M : ℕ, M.Coprime p → ∀ a ∈ e.𝒜 (3 * M ^ 2), ∀ x E, a.subringInProof_3 (e.ι.comp x) P.y E → ∃ a' x' Q, 𝔞.MatrixTranslateIsSymmPhaseCases a a' x x' P Q
def MvPolynomialTopCondition_52 : Prop := ToLocCondition_2 (naturalInProof_36 := (PureShimuraBounds.Y.mvPolynomialInProof_3 17)) (Sₜ := PureShimuraBounds.Y.EncArrTopEncData.top) fun {D _ p _} e r _ => InjectiveInlCondition e → ∀ N (𝔞 : AdImpl r N) (M : ℕ) (P Q : Pt e), M.Coprime p → frameInProof P 𝔞.h 𝔞.b → 𝔞.FrobeniusLinkedAtLevel M P Q →
  P.a ∈ existsSingle D p 3 → Q.a ∈ existsSingle D p 3 → ∀ a ∈ e.𝒜 (3 * M ^ 2), ∀ a' ∈ e.𝒜 (3 * M ^ 2), ∀ x E x' E', a.subringInProof_3 x P.y E → a'.subringInProof_3 x' Q.y E' →
    ∃ x₀ x₀', x = e.ι.comp x₀ ∧ x' = e.ι.comp x₀' ∧ 𝔞.MatrixTranslateIsSymmPhaseCases a a' x₀ x₀' P Q
def MvPolynomialTopCondition_50 : Prop := ToLocCondition_2 (naturalInProof_36 := (PureShimuraBounds.Y.mvPolynomialInProof_3 21)) (Sₜ := PureShimuraBounds.Y.EncArrTopEncData.top) fun e r _ => InjectiveInlCondition e → ∀ N (𝔞 : AdImpl r N) (P : Pt e), frameInProof P 𝔞.h 𝔞.b → (∃ Q, 𝔞.mvPolynomialInProof_2 P Q) ∧
  ∀ Q Q', 𝔞.mvPolynomialInProof_2 P Q → 𝔞.mvPolynomialInProof_2 P Q' → Eq Q Q'
def MvPolynomialTopCondition_141 : Prop := SubgroupTopCondition (naturalInProof_36 := (PureShimuraBounds.Y.mvPolynomialInProof_3 5)) (Sₜ := PureShimuraBounds.Y.EncArrTopEncData.top) fun {D _ p _} e _ => InjectiveInlCondition e → SubmonoidEndCondition e fun {M} a O _ j φ => ∀ N, ∀ a' ∈ e.𝒜 M, ∀ κ ∈ existsSingle D p 3, ∀ (B : Type) [CommRing B]
  (i : e.W →+* B) (ψ : B →+* B) (β : B →+* PowerSeries O) (φ' : PowerSeries O →+* PowerSeries O) x x' G G' Γ Z, IsRegularIsAdicCompleteCondition p B → Lift p ψ →
  IsSaturatedImpl p β → β.comp i = PowerSeries.C.comp j → φ' .X = .X ^ p → (∀ c, φ' (.C c) = .C (φ c)) → φ'.comp β = β.comp ψ →
  MatrixLiftCondition e a ψ x G → MatrixLiftCondition e a' ψ x' G' → IsUnit (coeffEqSum e.H e.μ G) → Pair p e.H e.μ ⊤ ψ (2 * N) G G' Γ → SubmoduleCondition e.H e.μ ⊤ Z →
  AddSubgroupMonoEqZeroOfNegEqZeroOf e.H e.μ (ex e.H ((p : B) • Z) * Γ) → let β₀ := PowerSeries.constantCoeff.comp β
  FrameCastCondition a a' N κ j (β₀.comp x) (β₀.comp x') (Γ.map β₀) → FrameCastCondition a a' N κ i x x' Γ
def MvPolynomialTopCondition_53 : Prop := ToLocCondition_2 (naturalInProof_36 := (PureShimuraBounds.Y.mvPolynomialInProof_3 12)) (Sₜ := PureShimuraBounds.Y.EncArrTopEncData.top) fun e r _ => InjectiveInlCondition e → ∀ N (𝔞 𝔟 : AdImpl r N) P Q, 𝔞.b = 𝔟.b → 𝔞.h = 𝔟.h → 𝔞.h' = 𝔟.h' → 𝔞.mvPolynomialInProof_2 P Q → 𝔟.mvPolynomialInProof_2 P Q
def MvPolynomialTopCondition_57 : Prop := ToLocCondition_2 (naturalInProof_36 := (PureShimuraBounds.Y.mvPolynomialInProof_3 15)) (Sₜ := PureShimuraBounds.Y.EncArrTopEncData.top) fun e r _ => InjectiveInlCondition e → ∀ N (𝔞 : AdImpl r N) P Q P' Q' h h' G₀', 𝔞.mvPolynomialInProof_2 P Q → subringInProof_13 P P' → subringInProof_13 Q Q' → frameInProof P' h 𝔞.b →
  e.Wf ⊤ 𝔞.b h' G₀' → e.SubalgebraToSubringCondition 𝔞.h' h' → frameInProof Q' (e.matrixMvPolynomial_3 𝔞.b N h') 𝔞.b → ∃ 𝔟 : AdImpl r N, 𝔟.b = 𝔞.b ∧ 𝔟.h = h ∧ 𝔟.h' = h' ∧ 𝔟.mvPolynomialInProof_2 P' Q'
def MvPolynomialTopCondition_48 : Prop := SubgroupTopCondition (naturalInProof_36 := (PureShimuraBounds.Y.mvPolynomialInProof_3 15)) (Sₜ := PureShimuraBounds.Y.EncArrTopEncData.top) fun e _ => ∀ (P : Pt e) h b, (frameInProof P h b → (∃ G, e.Wf ⊤ b h G) ∧ (∀ Q, Eq P Q → frameInProof Q h b) ∧
    (∀ η ∈ e.subfieldOneMem, frameInProof (P.existsDetNatAbs η) h b) ∧ ∀ N h' G, e.Wf ⊤ b h' G → e.Wf ⊤ b (e.matrixMvPolynomial_3 b N h') (G.map (e.toRingHomSubtype ^ N : _ →+* _))) ∧
  ∀ h' G, intermediateFieldMatrix P h b → e.SubalgebraToSubringCondition h h' → e.Wf ⊤ b h' G → ∃ Q, subringInProof_13 P Q ∧ frameInProof Q h' b
def MvPolynomialTopCondition_51 : Prop := ToLocCondition_2 (naturalInProof_36 := (PureShimuraBounds.Y.mvPolynomialInProof_3 19)) (Sₜ := PureShimuraBounds.Y.EncArrTopEncData.top) fun e r _ => InjectiveInlCondition e → ∀ N (𝔞 : AdImpl r N) P Q, 𝔞.mvPolynomialInProof_2 P Q → (∀ η ∈ e.subfieldOneMem, 𝔞.mvPolynomialInProof_2 (P.existsDetNatAbs η) (Q.existsDetNatAbs η)) ∧
  ∀ g ∈ ChevalleyGroups.G e.H ⊤ ⊤, ∃ 𝔟 : AdImpl r N, 𝔟.b = g * 𝔞.b * (g.map e.σ)⁻¹ ∧ 𝔟.h' = g * 𝔞.h' ∧ 𝔟.mvPolynomialInProof_2 (P.finrankIdentity g) (Q.finrankIdentity g)
def MvPolynomialTopCondition_75 : Prop := ToLocCondition_2 (naturalInProof_36 := (PureShimuraBounds.Y.mvPolynomialInProof_3 12)) (Sₜ := PureShimuraBounds.Y.EncArrTopEncData.top) fun e r _ => ∀ N (𝔞 : AdImpl r N) P Q P' Q', 𝔞.mvPolynomialInProof_2 P Q → numberFieldHeight e.v.σ P P' → numberFieldHeight e.v.σ Q Q' →
  ∃ 𝔟 : AdImpl r N, 𝔟.b = 𝔞.b.map e.σ ∧ 𝔟.h' = 𝔞.h'.map e.σ ∧ 𝔟.mvPolynomialInProof_2 P' Q'
def MvPolynomialTopCondition_79 : Prop := ToLocCondition_2 (naturalInProof_36 := (PureShimuraBounds.Y.mvPolynomialInProof_3 20)) (Sₜ := PureShimuraBounds.Y.EncArrTopEncData.top) fun {_ _ p _} e r c => InjectiveInlCondition e → ∀ N P h b h' Q Λ (Δ : ValuationAlgebraMapNatTraceDualData Λ P) (Δ' : ValuationAlgebraMapNatTraceDualData Λ Q), intermediateFieldMatrix P h b → spanRangeIndicatorBase r N P h' Q →
  e.Xb Λ e.μ b Δ.h → e.Xb Λ e.μ b h' → ∃ U U' ev evalEqZero_5 g, Δ.subringInProof_3 (p ^ (-1 / (c * p ^ (N + 1)) : ℝ)) U ev 1 ∧
    Δ'.subringInProof_3 (p ^ (-1 / (c * p ^ (N + 1)) : ℝ)) U' evalEqZero_5 g ∧ SubgroupEquivSubmoduleCondition (p ^ (2 * N)) U U' ∧
      ∀ i j, e.v.ν (g i j) ≤ p ^ (2 * N) ∧ e.v.ν (g⁻¹ i j) ≤ p ^ (2 * N)
end PureShimura.PadicFrobenius
