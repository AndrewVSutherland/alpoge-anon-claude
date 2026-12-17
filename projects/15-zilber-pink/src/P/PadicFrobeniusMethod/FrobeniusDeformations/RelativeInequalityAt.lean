import P.PadicFrobeniusMethod.WeightSupportedMatrices.IsSaturated
import P.PadicFrobeniusMethod.WeightSupportedMatrices.SubalgebraDerivationCondition

set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicFrobenius
open Matrix MvPowerSeries

variable {D : Dt} {𝒞 : D.BaseBaseIsAlgebraicYData} {p : ℕ} [Fact p.Prime] {e : padicAlgCl D 𝒞 p}
section
variable {L : ℕ} (a a' : matrixInProof_3.EtaleCoordinates e.w 𝒞 e.s L) {A : Type} [CommRing A]
def MatrixLiftCondition_3 (φ : A →+* A) (G : FlipCondition e.s.N A) (x : a.R →+* A) (k : FlipCondition e.s.N A) : Prop :=
  ∃ φ₀, matrixInProof_3.Lift a φ₀ ∧ FamImpl p e.H e.μ ⊤ (e.subMemSubmodule a φ₀) φ G x k
def SubringSubtypeCondition_2 (I : Ideal A) (x x' : a.R →+* A) (Y : FlipCondition e.s.N A) : Prop := ∀ φ₀, PrimrecPrimrecRelCondition e.H (e.subMemSubmodule a φ₀) I x x' Y
def SubringSubmoduleCondition_2 (P : Pt e) (x : a.R →+* e.W) (h : FlipCondition e.s.N e.K) (k : FlipCondition e.s.N e.W) : Prop :=
  ∃ E₀, a.subringInProof_3 (e.ι.comp x) P.y E₀ ∧ P.E = e.C (h * k.map e.W.subtype) * E₀
def FrameCastCondition (N : ℕ) (κ : FlipCondition D.n (expAevalIdentity p)) (j : e.W →+* A) (x : a.R →+* A) (x'' : a'.R →+* A) (Γ : FlipCondition e.s.N A) : Prop :=
  ∃ x' Y, SubringSubtypeCondition_2 a' (Ideal.span {(p : A)}) x'' x' Y ∧ matrixPowerSeries e N a a' κ j x x' (Y * Γ)
variable (r : subringPadicAlgCl e.toLoc)
def PrimeOverCondition (P : Pt e) (h : FlipCondition e.s.N e.K) (G : FlipCondition e.s.N (SubmoduleSystemMatrixCondition 1 e.W)) (f : a.R →+* SubmoduleSystemMatrixCondition 1 e.W) (k : FlipCondition e.s.N (SubmoduleSystemMatrixCondition 1 e.W)) : Prop :=
  MatrixLiftCondition_3 a r.φ₁ G f k ∧ SubringSubmoduleCondition_2 a P (constantCoeff.comp f) h (k.map constantCoeff)
def ToLocCondition (N : ℕ) (κ : FlipCondition D.n (expAevalIdentity p)) (f : a.R →+* SubmoduleSystemMatrixCondition 1 e.W) (f' : a'.R →+* SubmoduleSystemMatrixCondition 1 e.W) (Γ : FlipCondition e.s.N (SubmoduleSystemMatrixCondition 1 e.W)) : Prop :=
  FrameCastCondition a a' N κ (r.ι.comp C) (r.ι.comp f) (r.ι.comp f') (Γ.map r.ι)
end
structure AdImpl (r : subringPadicAlgCl e.toLoc) (N : ℕ) where
  b : FlipCondition e.s.N e.K
  h : FlipCondition e.s.N e.K
  h' : FlipCondition e.s.N e.K
  G : FlipCondition e.s.N (SubmoduleSystemMatrixCondition 1 e.W)
  G' : FlipCondition e.s.N (SubmoduleSystemMatrixCondition 1 e.W)
  Γ : FlipCondition e.s.N (SubmoduleSystemMatrixCondition 1 e.W)
  ok : SubtypePairCondition e.toLoc r ⊤ N b h h' G G' Γ
def frameInProof (P : Pt e) (h b : FlipCondition e.s.N e.K) : Prop := ∃ k ∈ ChevalleyGroups.G e.H ⊤ e.W.toSubring, AddSubgroupMonoEqZeroOfNegEqZeroOf e.H e.μ k ∧ intermediateFieldMatrix P (h * k) b
variable {r : subringPadicAlgCl e.toLoc} {N : ℕ} (𝔞 : AdImpl r N)
def AdImpl.MatrixTranslateIsSymmPhaseCases {L : ℕ} (a a' : matrixInProof_3.EtaleCoordinates e.w 𝒞 e.s L) (x : a.R →+* e.W) (x' : a'.R →+* e.W) (P Q : Pt e) : Prop :=
  a ∈ e.𝒜 L ∧ a' ∈ e.𝒜 L ∧ P.a ∈ existsSingle D p 3 ∧ Q.a ∈ existsSingle D p 3 ∧ ∃ f k f' k', constantCoeff.comp f = x ∧ constantCoeff.comp f' = x' ∧
    PrimeOverCondition a r P 𝔞.h 𝔞.G f k ∧ PrimeOverCondition a' r Q (e.matrixMvPolynomial_3 𝔞.b N 𝔞.h') (𝔞.G'.map (r.φ₁ ^ N : _ →+* _)) f' k' ∧
    ToLocCondition a a' r N (Q.a * P.a⁻¹) f f' (k'⁻¹ * constInProof r.φ₁ 𝔞.G 𝔞.Γ N * k)
def AdImpl.FrobeniusLinkedAtLevel (M : ℕ) (P Q : Pt e) : Prop := ∃ P' Q' a a' x x', Eq P P' ∧ Eq Q Q' ∧ 𝔞.MatrixTranslateIsSymmPhaseCases (L := 3 * M ^ 2) a a' x x' P' Q'
def AdImpl.mvPolynomialInProof_2 (P Q : Pt e) : Prop := frameInProof P 𝔞.h 𝔞.b ∧ frameInProof Q (e.matrixMvPolynomial_3 𝔞.b N 𝔞.h') 𝔞.b ∧ ∀ M : ℕ, M.Coprime p → 𝔞.FrobeniusLinkedAtLevel M P Q
variable (r) in
def spanRangeIndicatorBase (N : ℕ) (P : Pt e) (h' : FlipCondition e.s.N e.K) (Q : Pt e) : Prop := ∃ (𝔞 : AdImpl r N) (P₁ Q₁ : Pt e), subringInProof_13 P P₁ ∧ subringInProof_13 Q₁ Q ∧
  (∃ h, intermediateFieldMatrix Q h 𝔞.b) ∧ e.SubalgebraToSubringCondition h' 𝔞.h' ∧ 𝔞.mvPolynomialInProof_2 P₁ Q₁
def XCondition_2 (Q : ∀ {D : Dt} {𝒞 : D.BaseBaseIsAlgebraicYData} {p : ℕ} [Fact p.Prime] (e : padicAlgCl D 𝒞 p), subringPadicAlgCl e.toLoc → ℕ → Prop) : Prop :=
  SubgroupTopCondition_2 fun e c => ∀ r, Q e r c

def MatrixOverCondition_2 : Prop := SubgroupTopCondition_2 fun e _ => SubmonoidEndCondition e fun {M} a O _ j φ => ∀ N, ∀ a' ∈ e.𝒜 M, ∀ c ∈ e.𝒜 M, ∀ η g κ x G (x' : c.R →+* O) Γ,
  matrixInProof_3.Over c a' η g 1 → MatrixLiftCondition e a φ x G → IsUnit (coeffEqSum e.H e.μ G) → PrImpl e c j x' →
  matrixPowerSeries e N a a' κ j x (x'.comp η) (g.1.map x' * Γ) → matrixPowerSeries e N a c κ j x x' Γ
def InjectiveCondition : Prop := SubgroupTopCondition_2 fun {D _ p _} e _ => ∀ L N, ∀ a ∈ e.𝒜 L, ∀ a' ∈ e.𝒜 L, ∀ κ (A : Type) [CommRing A] (j : e.W →+* A) x x' Γ,
  (∀ (B : Type) [CommRing B] (β : A →+* B), (HsInProof e N a a' κ j x x' Γ → HsInProof e N a a' κ (β.comp j) (β.comp x) (β.comp x') (Γ.map β)) ∧
    (Function.Injective β → HsInProof e N a a' κ (β.comp j) (β.comp x) (β.comp x') (Γ.map β) → HsInProof e N a a' κ j x x' Γ) ∧
    (IsSaturatedImpl p β → IsRegular (p : B) → matrixPowerSeries e N a a' κ (β.comp j) (β.comp x) (β.comp x') (Γ.map β) → matrixPowerSeries e N a a' κ j x x' Γ)) ∧
  (matrixPowerSeries e N a a' κ j x x' Γ → (∀ (B : Type) [CommRing B] (β : A →+* B), matrixPowerSeries e N a a' κ (β.comp j) (β.comp x) (β.comp x') (Γ.map β)) ∧
    (IsRegularIsAdicCompleteCondition p A → HsInProof e N a a' κ j x x' Γ ∧ AddSubgroupMonoEqZeroOfNegEqZeroOf e.H e.μ Γ) ∧ (∀ κ', SubfieldCoprimeCondition L κ κ' → matrixPowerSeries e N a a' κ' j x x' Γ) ∧
    ∀ L' d, ∀ b ∈ e.𝒜 L', ∀ b' ∈ e.𝒜 L', ∀ η g α η' g' α', ∀ κ' ∈ existsSingle D p 3, Nat.Coprime d p → L' * d ^ 2 ∣ L → 3 ∣ L' → κ ∈ existsSingle D p 3 →
      matrixInProof_3.DenEqvCondition D D d α → matrixInProof_3.DenEqvCondition D D d α' → matrixInProof_3.Over a b η g α → matrixInProof_3.Over a' b' η' g' α' → κ' * matrixInProof_10 p α = matrixInProof_10 p α' * κ →
      matrixPowerSeries e N b b' κ' j (x.comp η) (x'.comp η') (g'.1.map x' * Γ * g⁻¹.1.map x))
def CoprimeMatrixCondition_2 : Prop := SubgroupTopCondition_2 fun {D _ p _} e _ => ∀ L L', ∀ a ∈ e.𝒜 L, ∀ b ∈ e.𝒜 L', ∀ η g α d, Nat.Coprime d p → matrixInProof_3.DenEqvCondition D D d α →
  matrixInProof_3.Over a b η g α → ∀ (A : Type) [CommRing A] (x : a.R →+* A), (∀ φ G k, IsRegularIsAdicCompleteCondition p A → Lift p φ →
    (MatrixLiftCondition_3 a φ G x (k * g.1.map x) ↔ MatrixLiftCondition_3 b φ G (x.comp η) k)) ∧ ∀ I (π : A) x' Y, RangeIsAlgClosedCondition p I π → distLeAdd (Ideal.span {π}) x x' →
    SubringSubtypeCondition_2 a I x x' Y → SubringSubtypeCondition_2 b I (x.comp η) (x'.comp η) (g.1.map x' * Y * g⁻¹.1.map x)
def NumberFieldMulVecCondition : Prop := SubgroupTopCondition_2 fun {D _ p _} e _ => (∀ L L', ∀ a ∈ e.𝒜 L, ∀ b ∈ e.𝒜 L', ∀ η g α x x₀, matrixInProof_3.Over a b η g α →
    RingHom.comp x η = e.ι.comp x₀ → ∃ x₁, x = e.ι.comp x₁) ∧
  ∀ (P : Pt e) h b G₀, frameInProof P h b → e.Wf ⊤ b h G₀ → P.a ∈ existsSingle D p 3 → ∀ M : ℕ, M.Coprime p → ∀ a ∈ e.𝒜 (3 * M ^ 2), ∀ x E,
    a.subringInProof_3 x P.y E → ∃ x₀ k, x = e.ι.comp x₀ ∧ SubringSubmoduleCondition_2 a P x₀ h k ∧ MatrixLiftCondition_3 a e.toRingHomSubtype G₀ x₀ k
def CoprimeMvPolynomialCondition : Prop := XCondition_2 fun {_ _ p _} e r _ => InjectiveInlCondition e → ∀ M : ℕ, M.Coprime p → ∀ a ∈ e.𝒜 (3 * M), ∀ a' ∈ e.𝒜 (3 * M),
  ∀ N κ f f' Γ k k' j d, ToLocCondition a a' r N κ f f' (k'⁻¹ * Γ * k) → mvPolynomialInProof_6 p e.H ⊤ (2 * N) Γ → (∀ l ∈ ({k, k'} : Set _), DerivationSubmoduleDiagonalCondition e.H ⊤ l ∧ AddSubgroupMonoEqZeroOfNegEqZeroOf e.H e.μ l) →
  r.ArithmeticCardConditionCarrier ⊤ j Γ → 2 * j ≤ d → ∀ (i : SubmoduleSystemMatrixCondition 1 e.W →+* r.A d) (u π : r.A d), (r.A d).subtype.comp i = r.ι → u.1 = p * r.τ⁻¹.1 ^ d →
  π.1 = p * r.τ⁻¹.1 ^ j → ∃ x' Y, distLeAdd (Ideal.span {π}) (i.comp f') x' ∧ SubringSubtypeCondition_2 a' (Ideal.span {u}) (i.comp f') x' Y ∧
    matrixPowerSeries e N a a' κ (r.ι.comp C) (r.ι.comp f) ((r.A d).subtype.comp x') ((Y * (k'⁻¹ * Γ * k).map i).map (r.A d).subtype) ∧
    ∀ t ev, r.subringInProof_10 d t ev → ∃ α y, ConstVarSaturationData e N a a' κ α y (ev.comp (i.comp f)) (ev.comp x') ((Y * (k'⁻¹ * Γ * k).map i).map ev)
def SubalgebraEndCondition_3 : Prop := XCondition_2 fun {D _ p _} e r _ => InjectiveInlCondition e → ∀ N (𝔞 : AdImpl r N) (P : Pt e), frameInProof P 𝔞.h 𝔞.b → P.a ∈ existsSingle D p 3 →
  ∀ M : ℕ, M.Coprime p → ∀ a ∈ e.𝒜 (3 * M ^ 2), ∀ x E, a.subringInProof_3 (e.ι.comp x) P.y E → ∃ a' x' Q, 𝔞.MatrixTranslateIsSymmPhaseCases a a' x x' P Q
def CoprimeMatrixCondition_3 : Prop := XCondition_2 fun {D _ p _} e r _ => ∀ N (𝔞 : AdImpl r N) L, ∀ a a' x x' P Q, 𝔞.MatrixTranslateIsSymmPhaseCases (L := 3 * L) a a' x x' P Q → L.Coprime p →
  (∀ L' d, ∀ b ∈ e.𝒜 (3 * L'), ∀ b' ∈ e.𝒜 (3 * L'), ∀ η g α η' g' α' θ (P' Q' : Pt e), Nat.Coprime d p → L' * d ^ 2 ∣ L →
    matrixInProof_3.DenEqvCondition D D d α → matrixInProof_3.DenEqvCondition D D d α' → matrixInProof_3.Over a b η g α → matrixInProof_3.Over a' b' η' g' α' → P'.a ∈ existsSingle D p 3 → Q'.a ∈ existsSingle D p 3 →
    P'.y = matrixInProof_3.algebraicIndependentEqZero α P.y ∧ P'.a = matrixInProof_10 p α * P.a * θ ∧ P'.E * matrixInProof_3.idealEqFinrank α = P.E → Q'.y = matrixInProof_3.algebraicIndependentEqZero α' Q.y ∧ Q'.a = matrixInProof_10 p α' * Q.a * θ ∧
    Q'.E * matrixInProof_3.idealEqFinrank α' = Q.E → 𝔞.MatrixTranslateIsSymmPhaseCases b b' (x.comp η) (x'.comp η') P' Q') ∧
  (∀ c ∈ e.𝒜 (3 * L), ∀ η g x'' E, matrixInProof_3.Over c a' η g 1 → RingHom.comp x'' η = x' → c.subringInProof_3 (e.ι.comp x'') Q.y E → 𝔞.MatrixTranslateIsSymmPhaseCases a c x x'' P Q) ∧
  ∀ k ∈ existsSingle D p (3 * L), 𝔞.MatrixTranslateIsSymmPhaseCases a a' x x' P (Q.existsDetNatAbs k)
def CoprimeExistsSingleCondition_2 : Prop := XCondition_2 fun {D _ p _} e r _ => InjectiveInlCondition e → ∀ N (𝔞 : AdImpl r N) L a a₁ a₂ x x₁ x₂ P Q₁ Q₂, L.Coprime p →
  𝔞.MatrixTranslateIsSymmPhaseCases (L := 3 * L) a a₁ x x₁ P Q₁ → 𝔞.MatrixTranslateIsSymmPhaseCases a a₂ x x₂ P Q₂ → ∃ k ∈ existsSingle D p (3 * L), Eq Q₁ (Q₂.existsDetNatAbs k)
def CoprimeFrameCondition : Prop := XCondition_2 fun {D _ p _} e r _ => InjectiveInlCondition e → ∀ N (𝔞 : AdImpl r N) (M : ℕ) (P Q : Pt e), M.Coprime p → frameInProof P 𝔞.h 𝔞.b → 𝔞.FrobeniusLinkedAtLevel M P Q →
  P.a ∈ existsSingle D p 3 → Q.a ∈ existsSingle D p 3 → ∀ a ∈ e.𝒜 (3 * M ^ 2), ∀ a' ∈ e.𝒜 (3 * M ^ 2), ∀ x E x' E', a.subringInProof_3 x P.y E → a'.subringInProof_3 x' Q.y E' →
    ∃ x₀ x₀', x = e.ι.comp x₀ ∧ x' = e.ι.comp x₀' ∧ 𝔞.MatrixTranslateIsSymmPhaseCases a a' x₀ x₀' P Q
def BoxConditionLamCondition : Prop := XCondition_2 fun e r _ => InjectiveInlCondition e → ∀ N (𝔞 : AdImpl r N) (P : Pt e), frameInProof P 𝔞.h 𝔞.b → (∃ Q, 𝔞.mvPolynomialInProof_2 P Q) ∧
  ∀ Q Q', 𝔞.mvPolynomialInProof_2 P Q → 𝔞.mvPolynomialInProof_2 P Q' → Eq Q Q'
def BijOnClosedCondition : Prop := SubgroupTopCondition_2 fun {D _ p _} e _ => InjectiveInlCondition e → SubmonoidEndCondition e fun {M} a O _ j φ => ∀ N, ∀ a' ∈ e.𝒜 M, ∀ κ ∈ existsSingle D p 3, ∀ (B : Type) [CommRing B]
  (i : e.W →+* B) (ψ : B →+* B) (β : B →+* PowerSeries O) (φ' : PowerSeries O →+* PowerSeries O) x x' G G' Γ Z, IsRegularIsAdicCompleteCondition p B → Lift p ψ →
  IsSaturatedImpl p β → β.comp i = PowerSeries.C.comp j → φ' .X = .X ^ p → (∀ c, φ' (.C c) = .C (φ c)) → φ'.comp β = β.comp ψ →
  MatrixLiftCondition e a ψ x G → MatrixLiftCondition e a' ψ x' G' → IsUnit (coeffEqSum e.H e.μ G) → Pair p e.H e.μ ⊤ ψ (2 * N) G G' Γ → SubmoduleCondition e.H e.μ ⊤ Z →
  AddSubgroupMonoEqZeroOfNegEqZeroOf e.H e.μ (ex e.H ((p : B) • Z) * Γ) → let β₀ := PowerSeries.constantCoeff.comp β
  FrameCastCondition a a' N κ j (β₀.comp x) (β₀.comp x') (Γ.map β₀) → FrameCastCondition a a' N κ i x x' Γ
def MvPolynomialSubringCondition_8 : Prop := XCondition_2 fun e r _ => InjectiveInlCondition e → ∀ N (𝔞 𝔟 : AdImpl r N) P Q, 𝔞.b = 𝔟.b → 𝔞.h = 𝔟.h → 𝔞.h' = 𝔟.h' → 𝔞.mvPolynomialInProof_2 P Q → 𝔟.mvPolynomialInProof_2 P Q
def PtsCardCarrierCondition : Prop := XCondition_2 fun e r _ => InjectiveInlCondition e → ∀ N (𝔞 : AdImpl r N) P Q P' Q' h h' G₀', 𝔞.mvPolynomialInProof_2 P Q → subringInProof_13 P P' → subringInProof_13 Q Q' → frameInProof P' h 𝔞.b →
  e.Wf ⊤ 𝔞.b h' G₀' → e.SubalgebraToSubringCondition 𝔞.h' h' → frameInProof Q' (e.matrixMvPolynomial_3 𝔞.b N h') 𝔞.b → ∃ 𝔟 : AdImpl r N, 𝔟.b = 𝔞.b ∧ 𝔟.h = h ∧ 𝔟.h' = h' ∧ 𝔟.mvPolynomialInProof_2 P' Q'
def MatMatrixCondition : Prop := SubgroupTopCondition_2 fun e _ => ∀ (P : Pt e) h b, (frameInProof P h b → (∃ G, e.Wf ⊤ b h G) ∧ (∀ Q, Eq P Q → frameInProof Q h b) ∧
    (∀ η ∈ e.subfieldOneMem, frameInProof (P.existsDetNatAbs η) h b) ∧ ∀ N h' G, e.Wf ⊤ b h' G → e.Wf ⊤ b (e.matrixMvPolynomial_3 b N h') (G.map (e.toRingHomSubtype ^ N : _ →+* _))) ∧
  ∀ h' G, intermediateFieldMatrix P h b → e.SubalgebraToSubringCondition h h' → e.Wf ⊤ b h' G → ∃ Q, subringInProof_13 P Q ∧ frameInProof Q h' b
def MvPolynomialSubalgebraCondition : Prop := XCondition_2 fun e r _ => InjectiveInlCondition e → ∀ N (𝔞 : AdImpl r N) P Q, 𝔞.mvPolynomialInProof_2 P Q → (∀ η ∈ e.subfieldOneMem, 𝔞.mvPolynomialInProof_2 (P.existsDetNatAbs η) (Q.existsDetNatAbs η)) ∧
  ∀ g ∈ ChevalleyGroups.G e.H ⊤ ⊤, ∃ 𝔟 : AdImpl r N, 𝔟.b = g * 𝔞.b * (g.map e.σ)⁻¹ ∧ 𝔟.h' = g * 𝔞.h' ∧ 𝔟.mvPolynomialInProof_2 (P.finrankIdentity g) (Q.finrankIdentity g)
def MvPolynomialCondition_13 : Prop := XCondition_2 fun e r _ => ∀ N (𝔞 : AdImpl r N) P Q P' Q', 𝔞.mvPolynomialInProof_2 P Q → numberFieldHeight e.v.σ P P' → numberFieldHeight e.v.σ Q Q' →
  ∃ 𝔟 : AdImpl r N, 𝔟.b = 𝔞.b.map e.σ ∧ 𝔟.h' = 𝔞.h'.map e.σ ∧ 𝔟.mvPolynomialInProof_2 P' Q'
def SubringCondition_10 : Prop := XCondition_2 fun {_ _ p _} e r c => InjectiveInlCondition e → ∀ N P h b h' Q Λ (Δ : ValuationAlgebraMapNatTraceDualData Λ P) (Δ' : ValuationAlgebraMapNatTraceDualData Λ Q), intermediateFieldMatrix P h b → spanRangeIndicatorBase r N P h' Q →
  e.Xb Λ e.μ b Δ.h → e.Xb Λ e.μ b h' → ∃ U U' ev evalEqZero_5 g, Δ.subringInProof_3 (p ^ (-1 / (c * p ^ (N + 1)) : ℝ)) U ev 1 ∧
    Δ'.subringInProof_3 (p ^ (-1 / (c * p ^ (N + 1)) : ℝ)) U' evalEqZero_5 g ∧ SubgroupEquivSubmoduleCondition (p ^ (2 * N)) U U' ∧
      ∀ i j, e.v.ν (g i j) ≤ p ^ (2 * N) ∧ e.v.ν (g⁻¹ i j) ≤ p ^ (2 * N)
def SubalgebraSubringConditionCondition : Prop := ChevalleyGroups.MvPolynomialCardCondition → SubringCountableCondition → RangeAlgebraMapCondition → MatrixConditionMonotoneCondition_2 → UltrafilterDerivationCondition_2 → SubringFinrankIdentityCondition → RelativeInequalityAtSubringCondition → MatMatrixCondition → BoxConditionLamCondition → MvPolynomialSubringCondition_8 → PtsCardCarrierCondition → MvPolynomialSubalgebraCondition → MvPolynomialCondition_13 → SubringCondition_10 → SubmoduleCondition_22

end PureShimura.PadicFrobenius
