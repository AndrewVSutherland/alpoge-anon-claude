import P.IntegralShimuraModels.IntegralAffineCharts.RelativeInequalityAt
import P.IntegralShimuraModels.AutomorphicGradedModel.MvPolynomialAevalCondition

set_option autoImplicit false
noncomputable section
namespace PureShimura.IntegralAffineCharts
open Matrix MvPolynomial NumberField PureShimura.matrixInProof_3 DetIdentityAlgAlgebraicNumbersToData
open IntegralLieConnections (subsemiringDep)
open Subring (inclusion)

def SubMembershipExpSymCondition : Prop := ∀ D : Dt, (∀ M, ∀ γ ∈ D.subMembership M, DenEqvCondition D D 1 (isAlgebraicIff γ.1) ∧ expSym M γ.1 1 ∧ (∀ y, algebraicIndependentEqZero (D := D) (D' := D) (isAlgebraicIff γ.1) y = arithmeticAction γ y) ∧
    ∀ M', expSym M' γ.1 1 → γ ∈ D.subMembership M') ∧ (∀ d α, DenEqvCondition D D d α → IsUnit α ∧ DenEqvCondition D D d α⁻¹ ∧ (∀ d' β, DenEqvCondition D D d' β → DenEqvCondition D D (d * d') (α * β)) ∧
    ∀ M, ∀ γ ∈ D.subMembership (M * d ^ 2), ∃ γ' ∈ D.subMembership M, α * isAlgebraicIff γ.1 = isAlgebraicIff γ'.1 * α) ∧
  (∀ d M, PrimesPminLogPminData M → ∃ A : Finset (FlipCondition D.n ℚ), ∀ α, DenEqvCondition D D d α → ∃ β ∈ A, ∃ γ ∈ D.subMembership M, α = isAlgebraicIff γ.1 * β) ∧
  ∀ d α, DenEqvCondition D D d α → (∀ x, ∀ y ∈ D.X, AdelicGaloisAction.HdImpl D y ((α - 1) *ᵥ x)) → (∀ a, (∀ y ∈ D.X, AdelicGaloisAction.HdImpl D y a) → α *ᵥ a = a) → α = 1
def PtsCardCarrierCondition : Prop := ∀ (D : Dt) (C : D.BaseBaseIsAlgebraicYData) σ d α y y' u, DenEqvCondition D D d α → C.SrcTgtCoreConditionToRData σ y y' u →
  (∀ y'' u'', C.SrcTgtCoreConditionToRData σ (algebraicIndependentEqZero α y) y'' u'' → ∃ β, DenEqvCondition D D d β ∧ SrcSubMembershipConstSrcData u u'' α β ∧ y'' = algebraicIndependentEqZero β y') ∧
  (∀ y'' y₁ u'' β, C.SrcTgtCoreConditionToRData σ y₁ y'' u'' → SrcSubMembershipConstSrcData u u'' α β → (∀ β', SrcSubMembershipConstSrcData u u'' α β' → β' = β) ∧
    (∀ a, (∀ x ∈ D.X, AdelicGaloisAction.HdImpl D x a) → β *ᵥ a = α *ᵥ a) ∧ (∀ p j M : ℕ, d = p ^ j → M.Coprime p → 0 < M → expSym M (u M) 1 → expSym M (u'' M) 1 →
      Eqv p M β α) ∧ ∀ A B, isAlgebraicIff A = (d : ℚ) • α → isAlgebraicIff B = (d : ℚ) • β → ∀ M, 0 < M → expSym M (u'' M * A) (B * u M)) ∧
  ∀ β A B w M, DenEqvCondition D D d β → isAlgebraicIff A = (d : ℚ) • α → isAlgebraicIff B = (d : ℚ) • β → PrimesPminLogPminData M → expSym 3 w 1 → expSym (M * d ^ 2) (w * A) (B * u (M * d ^ 2)) →
    ∃ u'', C.SrcTgtCoreConditionToRData σ (algebraicIndependentEqZero α y) (algebraicIndependentEqZero β y') u'' ∧ SrcSubMembershipConstSrcData u u'' α β ∧ expSym M (u'' M) w
def BinaryPolynomialTotalDegreeCondition : Prop := ∀ (D : Dt) (C : D.BaseBaseIsAlgebraicYData) (p : ℕ) [Fact p.Prime] (v : valuationSubringInProof p) σ d α β y y' x x' u u', subgroupEquiv_3 p v.V → DenEqvCondition D D d α →
  C.SrcTgtCoreConditionToRData σ y y' u → C.SrcTgtCoreConditionToRData σ x x' u' → SrcSubMembershipConstSrcData u u' α β → DisjointRenamingCondition v D α → DisjointRenamingCondition v D β

def IsAlgClosedCharZeroCondition_5 (Q : ∀ {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {s : DepTauCardDepData} {K : dualNumber} (_ : DetIdentityAlgAlgebraicNumbersToData D C s K) {l : ℕ}, SubgroupZModCondition.SingleSubmoduleSpanCoprimeData s.N l → ℕ → Prop) : Prop :=
  ∀ D C s K W l H N, FinFiniteDimensionalAlgebraicData W H N → @Q D C s K W l H N
def UniformBoundsCondition (Q : ∀ {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {s : DepTauCardDepData} {K : dualNumber} (_ : DetIdentityAlgAlgebraicNumbersToData D C s K) {l : ℕ} (_ : SubgroupZModCondition.SingleSubmoduleSpanCoprimeData s.N l) (_ : ℕ) {p : ℕ} [Fact p.Prime],
    valuationSubringInProof p → Prop) : Prop := IsAlgClosedCharZeroCondition_5 fun W _ H N => ∀ (p : ℕ) [Fact p.Prime] (v : valuationSubringInProof p), W.PrimeSubgroupEquivEtaleLamToData N v → Q W H N v
def SubmoduleCondition_6 : Prop := IsAlgClosedCharZeroCondition_5 fun {D _ _ K} W _ _ _ => ∀ j, (∀ O M (S : Subring W.F) (ε : S →+* ℂ), W.S j ≤ S → W.submoduleInProof_28 O M (W.i j) S → ∃ (σ : ℂ ≃+* ℂ) (y : _),
    W.Pt y (σ.symm.toRingHom.comp ε)) ∧ (∀ ε : W.S j →+* ℂ, ((∃ y, W.Pt y ε) ↔ ∀ (b : W.S j) (a : 𝓞 K), b.1 = W.κ a → ε b = (a : K)) ∧
      ∀ y y', W.Pt y ε → (W.Pt y' ε ↔ ∃ γ ∈ D.subMembership 3, y' = arithmeticAction γ y)) ∧ ∀ V M (S : Subring W.F) (ε : S →+* ℂ), W.subringInProof_54 V M j S →
    ((∀ (b : S) (c : AlgebraicNumbersImpl), b.1 = algebraMap _ _ c → ε b = c) → ∃ y, W.Pt y ε) ∧ ∀ y y', W.Pt y ε → (W.Pt y' ε ↔ ∃ γ ∈ D.subMembership M, y' = arithmeticAction γ y)
def IsOfFinAddOrderLinearIndependent : Prop := IsAlgClosedCharZeroCondition_5 fun {D _ _ _} W _ _ _ => ∀ j j', (∀ b, ∀ a ∈ W.toSubringIff (W.S j ⊔ coeffEqSupport W.F ⊤), W.d j b a ∈ W.toSubringIff (W.S j ⊔ coeffEqSupport W.F ⊤)) ∧
  (∀ γ ∈ D.subMembership 3, ∀ a b, (W.c j j' (isAlgebraicIff γ.1))⁻¹ a b ∈ W.S j ⊔ W.S j' ∧ W.c j j' (isAlgebraicIff γ.1) a b ∈ W.S j ⊔ W.S j') ∧
  ∀ d α, DenEqvCondition D D d α → W.SubmoduleIndepCondition ⊤ d ∧ ∀ O, W.SubmoduleIndepCondition O d → let Q := W.subringInProof (3 * d ^ 2) ⊓ W.toSubringIff (W.S j ⊔ W.pS α (W.S j') ⊔ coeffEqSupport W.F O)
    (∀ a b, (W.c j j' α)⁻¹ a b ∈ Q ∧ W.c j j' α a b ∈ Q) ∧ W.h (W.i j) j' α ≠ 0 ∧ (W.h (W.i j) j' α)⁻¹ ∈ Q ∧ W.pS α (W.S j') ≤ Q ∧
      ∀ a ∈ Q, ∃ n, W.h (W.i j) j' α ^ (n + 1) * a ∈ W.S j ⊔ W.B O (3 * d ^ 2) (W.i j)
def SubmoduleMatrixSubringCondition : Prop := IsAlgClosedCharZeroCondition_5 fun {D C s K} W _ _ _ => ∀ j j' σ d α β y y' u u', submoduleMatrix_2 K σ → DenEqvCondition D D d α → C.SrcTgtCoreConditionToRData σ y y' u →
  C.SrcTgtCoreConditionToRData σ (algebraicIndependentEqZero α y) (algebraicIndependentEqZero β y') u' → SrcSubMembershipConstSrcData u u' α β → DenEqvCondition D D d β ∧ (∀ a b z, W.subringInProof_10 y (W.c j j' α a b) z → W.subringInProof_10 y' (W.c j j' β a b) (σ z)) ∧
    (∀ i l z, W.subringInProof_10 y (W.ζ α l / W.ζ 1 i) z → W.subringInProof_10 y' (W.ζ β l / W.ζ 1 i) (σ z)) ∧ ∀ (g g' k : FlipCondition s.N ℂ), W.S j ≤ W.L y →
      W.S j' ≤ W.L (algebraicIndependentEqZero α y) → g' * W.E j' (algebraicIndependentEqZero α y) * idealEqFinrank α = k * (g * W.E j y) →
        g'.map σ * W.E j' (algebraicIndependentEqZero β y') * idealEqFinrank β = k.map σ * (g.map σ * W.E j y')
def SubringValuationSubringCondition : Prop := UniformBoundsCondition fun {D C _ K} W _ _ _ _ _ v => ∀ j d α (Q : Subring W.F) (G : Fin (C.r 3) → Q) w, DenEqvCondition D D d α → W.S j ≤ Q →
  (∀ l, (G l).1 = w * W.ζ α l) → ∀ (k : Type) [Field k] (O : ValuationSubring k) (z : Q →+* k), (∀ a : Q, a.1 ∈ W.S j → z a ∈ O) →
    (∀ (a : Q) (b : 𝓞 K), a.1 = W.κ b → v.V.valuation (b : K) = 1 → O.valuation (z a) = 1) → (∃ l, z (G l) ≠ 0) →
      ∃ T ∈ C.𝒯 3, ∀ l ∈ T, z (G l) ≠ 0 ∧ ∀ l', z (G l') / z (G l) ∈ O
def SubringSubCondition : Prop := UniformBoundsCondition fun W _ _ _ p _ v => ∀ M j (E : Finset W.F), PrimesPminLogPminData M → M.Coprime p → (∀ a ∈ E, a ∈ W.S j ⊔ W.B v.V.toSubring M (W.i j) ∧
  ∀ σ, commuteInProof v.V σ → W.numberFieldHeight σ M 1 a a) → ∃ S, W.subringInProof_54 v.V M j S ∧ S ≤ W.S j ⊔ W.B v.V.toSubring M (W.i j) ∧ ∀ a ∈ E, a ∈ S
def CsImpl {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {s : DepTauCardDepData} {K : dualNumber} (W : DetIdentityAlgAlgebraicNumbersToData D C s K) (j j' : Fin W.n) (α : FlipCondition D.n ℚ) (S : Subring W.F) : Prop :=
  W.pS α (W.S j') ≤ S ∧ ∀ a b, (W.c j j' α)⁻¹ a b ∈ S ∧ W.c j j' α a b ∈ S
def SubringSubMembershipCondition : Prop := UniformBoundsCondition fun {D C _ _} W _ _ _ p _ v => ∀ j, W.subringInProof_54 v.V 3 j (W.S j) ∧ (∀ M S, W.subringInProof_54 v.V M j S →
    (∀ j', W.subringInProof_54 v.V M j (S ⊔ W.S j')) ∧ (∀ γ ∈ D.subMembership 3, W.subringInProof_54 v.V M j (W.pS (isAlgebraicIff γ.1) S)) ∧
    ∀ σ y y' u Ψ, commuteInProof v.V σ → C.SrcTgtCoreConditionToRData σ y y' u → W.ClosedAppSubAppData σ u Ψ → W.subringInProof_54 v.V M j (S.map Ψ.toRingHom)) ∧
  ∀ j' d α M, DenEqvCondition D D d α → M.Coprime p → (3 * d ^ 2 ∣ M → ∃ S, W.subringInProof_54 v.V M j S ∧ CsImpl W j j' α S ∧
      S ≤ W.toSubringIff (W.S j ⊔ W.pS α (W.S j') ⊔ coeffEqSupport W.F v.V.toSubring)) ∧ ∀ S (h : CsImpl W j j' α S), W.subringInProof_54 v.V M j S → (inclusion h.1).Etale ∧
    ∀ M' S', M' * d ^ 2 ∣ M → W.subringInProof_54 v.V M' j' S' → W.subringInProof_54 v.V M j (S ⊔ W.pS α S')

def ValuationSubringIsTranscendenc (Q : ∀ {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {s : DepTauCardDepData} {K : dualNumber} (W : DetIdentityAlgAlgebraicNumbersToData D C s K) {p : ℕ} [Fact p.Prime] (v : valuationSubringInProof p) {M : ℕ} {R : Type}
    [CommRing R], W.CardSubMembershipCondition v M R → Prop) : Prop := UniformBoundsCondition fun W _ _ _ _ _ v => ∀ M (R : Type) [CommRing R] (δ : W.CardSubMembershipCondition v M R), Q W v δ
def StdHomogeneousCondition : Prop := ValuationSubringIsTranscendenc fun {_ C _ _} W p _ v M R _ δ => (∃ δ' : W.CardSubMembershipCondition v 3 R, δ.subringInProof_5 δ' (.id R) ∧ δ'.S = W.S δ.j ∧
    ∀ x y, δ'.PointOfChartSpecialization x y ↔ W.Pt y ((comapIffValuation_3 v x).comp δ.φ)) ∧ (∀ x, (M = 3 → ∃ y, δ.PointOfChartSpecialization x y) ∧ ∀ y, W.Pt y ((comapIffValuation_3 v x).comp δ.φ) →
      HasDerivAtCondition v C (W.i δ.j) y ∧ ∃ δ' : W.CardSubMembershipCondition v M R, δ.subringInProof_5 δ' (.id R) ∧ δ'.PointOfChartSpecialization x y) ∧
  (∀ σ y₀ subtypeInProof_4 u₀, commuteInProof v.V σ → C.SrcTgtCoreConditionToRData σ y₀ subtypeInProof_4 u₀ → ∃ δ' : W.CardSubMembershipCondition v M R, δ.subringInProof_5 δ' (.id R) ∧ ∀ (x x' : R →+* v.V) y y' u, δ.PointOfChartSpecialization x y →
    (∀ r, (x' r : ℂ) = σ (x r)) → C.SrcTgtCoreConditionToRData σ y y' u → expSym M (u M) (u₀ M) → δ'.PointOfChartSpecialization x' y') ∧
  ∀ (Q : Type) [CommRing Q] (η : R →+* Q), submoduleCompletion p (η.comp δ.φ ∘ (W.P δ.j).t) → ∀ r, ¬ (p : Q) ∣ r → ∃ (x : Q →+* v.V) (y : _), δ.PointOfChartSpecialization (x.comp η) y ∧ IsUnit (x r)
def IdealMvPolynomialCondition_3 : Prop := ValuationSubringIsTranscendenc fun {D _ _ _} W p _ v M R _ δ => ∀ M' (R' : Type) [CommRing R'] (δ' : W.CardSubMembershipCondition v M' R'),
  (∀ (A : Type) [CommRing A] (I : Ideal A) (ξ : R →+* A) (finiteIndexInProof : R' →+* A), I.IsPrime → (p : A) ∈ I → (∀ a ∈ I, IsUnit (1 + a)) →
    IsHausdorff (Ideal.span {(p : A)}) A → (∀ l l' (a b : W.S δ.j) (a' b' : W.S δ'.j), a.1 = W.f (W.i δ.j) l → b.1 = W.f (W.i δ.j) l' → a'.1 = W.f (W.i δ'.j) l →
      b'.1 = W.f (W.i δ'.j) l' → ξ (δ.φ a) * finiteIndexInProof (δ'.φ b') = ξ (δ.φ b) * finiteIndexInProof (δ'.φ a')) →
    ∃ (Q : Type) (_ : CommRing Q) (δ₁ : W.CardSubMembershipCondition v M Q) (η : R →+* Q) (η' : R' →+* Q) (ζ : Q →+* A), δ₁.EncPrimrecCondition δ 1 η ∧ δ₁.j = δ.j ∧
      δ₁.S = δ.S ⊔ W.S δ'.j ∧ (∀ (a : W.S δ'.j) (b : δ₁.S), a.1 = b.1 → η' (δ'.φ a) = δ₁.lam b) ∧ ζ.comp η = ξ ∧ ζ.comp η' = finiteIndexInProof) ∧
  ∀ d α (η' : R' →+* R) (x : R →+* v.V) y, DenEqvCondition D D d α → M' * d ^ 2 ∣ M → CsImpl W δ.j δ'.j α δ.S → (∀ (a : W.S δ'.j) (b : δ.S), W.π α a.1 = b.1 → η' (δ'.φ a) = δ.lam b) →
    δ.PointOfChartSpecialization x y → δ'.PointOfChartSpecialization (x.comp η') (algebraicIndependentEqZero α y) → ∃ δ₁ : W.CardSubMembershipCondition v M R, δ₁.EncPrimrecCondition δ' α η' ∧ δ₁.PointOfChartSpecialization x y ∧
      ∀ M₀ (R₀ : Type) [CommRing R₀] (δ₀ : W.CardSubMembershipCondition v M₀ R₀) β η, δ.EncPrimrecCondition δ₀ β η → δ₁.EncPrimrecCondition δ₀ β η
def SubringCoprimeCondition : Prop := UniformBoundsCondition fun {_ C _ K} W _ _ N p _ v => (∀ y, MvPolynomialIsHomogeneousCondition_4 v C y → ∃ j, ∃ ε : W.S j →+* v.V, W.Pt y (comapIffValuation_3 v ε)) ∧
  (∀ M j S (h : W.subringInProof_54 v.V M j S) (ε : S →+* v.V) y (R : Type) [CommRing R] (φ : W.S j →+* R) g (x : R →+* v.V), M.Coprime p → W.Pt y (comapIffValuation_3 v ε) →
    φ.Etale → subsemiringDep (W.P j) W.𝒬 φ g → x.comp φ = ε.comp (inclusion h.le) → ∃ (Q : Type) (_ : CommRing Q) (δ : W.CardSubMembershipCondition v M Q) (η : R →+* Q)
      (x' : Q →+* v.V) (e : j = δ.j), δ.S = S ∧ δ.g = g.map η ∧ (∀ a, η (φ a) = δ.φ ⟨a.1, e ▸ a.2⟩) ∧ x'.comp η = x ∧ δ.PointOfChartSpecialization x' y ∧
        ∀ q, ∃ a ∈ η.range ⊔ δ.lam.range, (p : Q) ∣ q - a) ∧
  ∀ 𝒢, W.IsAlgClosedSubringCondition_2 N 𝒢 → ∀ M, PrimesPminLogPminData M → M.Coprime p → ∃ (n : ℕ) (R : Fin n → Type) (_ : ∀ a, CommRing (R a)) (δ : ∀ a, W.CardSubMembershipCondition v M (R a)),
    (∀ y, MvPolynomialIsHomogeneousCondition_4 v C y → ∃ a x, (δ a).PointOfChartSpecialization x y) ∧ ∀ j (k : Type) [Field k] [IsAlgClosed k] (ξ : W.S j →+* k),
      (∀ (b : W.S j) (a : 𝓞 K), b.1 = W.κ a → v.V.valuation (a : K) < 1 → ξ b = 0) →
        ∃ a, ∃ (e : j = (δ a).j) (x : R a →+* k), ∀ b, ξ b = x ((δ a).φ ⟨b.1, e ▸ b.2⟩)
def EtaleCoordinatesToRingHomCondition : Prop := ValuationSubringIsTranscendenc fun {_ C s _} _ p _ v M R _ δ => ∀ (R' : Type) [CommRing R'] (ι : R →+* R'), affineHeightIdeal p ι →
  ∃ (a : EtaleCoordinates v C s M) (e : R' ≃+* a.R), SrcCompatAevalIffTgtData a δ (e.toRingHom.comp ι)
def FinrankConditionDimCondition (Q : ∀ {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {s : DepTauCardDepData} {K : dualNumber} (W : DetIdentityAlgAlgebraicNumbersToData D C s K) {p : ℕ} [Fact p.Prime] (v : valuationSubringInProof p) {M : ℕ} {R : Type}
    [CommRing R] (_ : W.CardSubMembershipCondition v M R) (a : EtaleCoordinates v C s M), (R →+* a.R) → Prop) : Prop :=
  ValuationSubringIsTranscendenc fun W _ _ v _ _ _ δ => ∀ a ι, SrcCompatAevalIffTgtData a δ ι → Q W v δ a ι
def EtaleCoordinatesOverCondition : Prop := FinrankConditionDimCondition fun W _ _ v _ R _ δ a ι => ∀ M' (R' : Type) [CommRing R'] (δ' : W.CardSubMembershipCondition v M' R') (b : EtaleCoordinates v _ _ M') ι' (specCommRingCat_9 : R' →+* R), SrcCompatAevalIffTgtData b δ' ι' →
  (∃! η : b.R →+* a.R, η.comp ι' = ι.comp specCommRingCat_9) ∧ ∀ η : b.R →+* a.R, η.comp ι' = ι.comp specCommRingCat_9 → (∀ α, δ.EncPrimrecCondition δ' α specCommRingCat_9 → ∃ c, Over a b η c α) ∧
    (δ.subringInProof_5 δ' specCommRingCat_9 → (∀ x y, δ.PointOfChartSpecialization x y → δ'.PointOfChartSpecialization (x.comp specCommRingCat_9) y) → ReadCondition a b η)
def IsAlgClosedIntermediateField : Prop := FinrankConditionDimCondition fun W p _ v _ _ _ δ a ι => (∀ r, ¬ (p : a.R) ∣ r → ∃ x y E, a.subringInProof_3 x y E ∧ IsUnit (x r)) ∧
  (∀ r, (∀ x y E, a.subringInProof_3 x y E → x r = 0) → r = 0) ∧ (∀ f₀ : _ → W.S δ.j, (∀ l, (f₀ l).1 = W.f (W.i δ.j) l) →
    OverSpecOpensData a (W.i δ.j) (fun l => ι (δ.φ (f₀ l))) ∧ ∀ i f, OverSpecOpensData a i f → ∀ l, f l * ι (δ.φ (f₀ i)) = ι (δ.φ (f₀ l))) ∧
  ∃ κ : ↥(W.S δ.j ⊔ coeffEqSupport W.F (subringInProof_98 v)) →+* Localization.Away (p : a.R), κ.comp (inclusion le_sup_left) = (algebraMap _ _).comp (ι.comp δ.φ) ∧
    ∀ x y E (z : Localization.Away (p : a.R) →+* ℂ), a.subringInProof_3 x y E → z.comp (algebraMap _ _) = comapIffValuation_3 v x → W.Pt y (z.comp κ)
def EvalMeasurableSetCondition : Prop := UniformBoundsCondition fun {D C _ _} W _ _ _ _ _ v => ∀ j e 𝓗, Stab v C e 𝓗 → ∃ (Q : Subring (𝓗 → W.F))
  (μ : ↥(W.S j ⊔ coeffEqSupport W.F (subringInProof_98 v)) →+* Q) (G : Fin (C.r 3) → Q), (∀ a β, (μ a).1 β = a) ∧ μ.Etale ∧ μ.Finite ∧
    (∀ l β, (G l).1 β = W.ζ β l / W.ζ 1 (W.i j)) ∧ Ideal.span (Set.range G) = ⊤ ∧
    (∀ j', ∃ (n : ℕ) (c c' : FlipCondition _ Q), ∀ β a b, (c a b).1 β = W.h (W.i j) j' β ^ n * W.c j j' β a b ∧
      (c' a b).1 β = W.h (W.i j) j' β ^ n * (W.c j j' β)⁻¹ a b) ∧
    (∀ I : Ideal Q, I.IsPrime → ∃ β, ∀ q : Q, q.1 β = 0 → q ∈ I) ∧ ∀ y ∈ D.X, W.S j ≤ W.L y → (∀ (q : Q) β, q.1 β ∈ W.L y) ∧
      ∀ z : Q →+* ℂ, W.Pt y (z.comp μ) → ∃ β : 𝓗, ∀ β' : 𝓗, (∀ q : Q, W.subringInProof_10 y (q.1 β') (z q)) ↔ ∃ γ ∈ D.subMembership 3, β'.1 = isAlgebraicIff γ.1 * β

def PlaceMaxPrimeCondition : Prop := IsAlgClosedCharZeroCondition_5 fun {_ C s _} W _ _ N => W.PrimeValuationSubringCondition_4 N → ∃ 𝒢, W.IsAlgClosedSubringCondition_2 N 𝒢 ∧ placeMax C s 𝒢
abbrev PrimrecPrimrecRelCondition {A P : Prop} (_ : A → P) : Prop := P
def FrameElimCondition_2 (Q : ∀ {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {s : DepTauCardDepData} {K : dualNumber} {N l p : ℕ} [Fact p.Prime] {v : valuationSubringInProof p} (H : SubgroupZModCondition.SingleSubmoduleSpanCoprimeData s.N l)
    (𝒜 : ∀ M, Set (EtaleCoordinates v C s M)) (𝒢 : Set (DomIsDomainIsUnitSubringData C s K N)), (IntermediateFieldAllSubringXData v C s H 𝒜 𝒢 0 0 0 ⊥ → IntermediateFieldAllSubringXData v C s H 𝒜 𝒢 0 0 0 ⊥) → Prop) : Prop :=
  UniformBoundsCondition fun W _ H N _ _ v => ∀ 𝒢, W.IsAlgClosedSubringCondition_2 N 𝒢 → Q H (W.etaleCoordinates_2 v) 𝒢 id
def MvPolynomialAlgebraicNumbers : Prop := FrameElimCondition_2 fun _ _ _ F => PrimrecPrimrecRelCondition (F · |>.all) ∧ PrimrecPrimrecRelCondition (F · |>.dom) ∧ PrimrecPrimrecRelCondition (F · |>.subMembership) ∧ PrimrecPrimrecRelCondition (F · |>.evalGtToSubring) ∧ PrimrecPrimrecRelCondition (F · |>.withLpEqStar) ∧ PrimrecPrimrecRelCondition (F · |>.sg) ∧
  PrimrecPrimrecRelCondition (F · |>.xInProof_4)
def C2Impl : Prop := FrameElimCondition_2 fun _ _ _ F => PrimrecPrimrecRelCondition (F · |>.loc) ∧ PrimrecPrimrecRelCondition (F · |>.ballContinuousAt) ∧ PrimrecPrimrecRelCondition (F · |>.hValuationStrictBound) ∧ PrimrecPrimrecRelCondition (F · |>.eta)
def fEqFinrank : Prop := FrameElimCondition_2 fun _ _ _ F => PrimrecPrimrecRelCondition (F · |>.cover) ∧ PrimrecPrimrecRelCondition (F · |>.fin) ∧ PrimrecPrimrecRelCondition (F · |>.subringEqOver) ∧ PrimrecPrimrecRelCondition (F · |>.up) ∧ PrimrecPrimrecRelCondition (F · |>.meet)
def logHeightDistinct : Prop := FrameElimCondition_2 fun _ _ _ F => PrimrecPrimrecRelCondition (F · |>.idealMembership_2) ∧ PrimrecPrimrecRelCondition (F · |>.idealEqP) ∧ PrimrecPrimrecRelCondition (F · |>.constantCoeffEqAlgebraMap)
def matrixLeSubmodule : Prop := FrameElimCondition_2 fun _ _ _ F => PrimrecPrimrecRelCondition (F · |>.fn)
def evalNeEvalEval : Prop := FrameElimCondition_2 fun _ _ _ F => PrimrecPrimrecRelCondition (F · |>.tg)
def xMemCard : Prop := UniformBoundsCondition fun {_ C _ _} W _ _ _ p _ v => ∀ r m c 𝔱, (∀ M : ℕ, M.Coprime p → ∀ U, U = ⊤ ∨ ValuationPrimesFinrankCondition c 𝔱 U →
  SubmoduleSubmoduleValuationCondition v C r m (3 * M) c U) → CoprimeSubmoduleSubmoduleCondition (W.etaleCoordinates_2 v) r m c 𝔱
def derivativeEqSubmodule : Prop := UniformBoundsCondition fun W _ H N _ _ v => ∀ T o m e, W.SubmoduleParSubalgebraMatrixBindData (T := T) o m e →
  PrimrecPrimrecRelCondition (FamImpl.stabInProof_12 (H := H) (𝒜 := W.etaleCoordinates_2 v) (K := ⊥) (N := N) (𝒢 := ∅) (r := 0) (m₀ := 0) (c := 0) (𝔱 := ⊥) (o := o) (m := m) (e₀ := e))
def CardMvPolynomialCondition : Prop := UniformBoundsCondition fun {_ C _ _} W _ H N _ _ v => ∀ T o m e r m₀ c, W.SubmoduleParSubalgebraMatrixBindData (T := T) o m e → Function.Surjective e → OverValuationCondition_2 v C r m₀ c ⊤ →
  (∀ y I τ, IntegralExpansions.OverValuationCondition m v.V y I τ → ∀ i, IntegralExpansions.subringInProof_21 v.V (τ (m.z i))) →
  PrimrecPrimrecRelCondition (FamImpl.evalDistinct (H := H) (𝒜 := W.etaleCoordinates_2 v) (K := ⊥) (N := N) (𝒢 := ∅) (r := 0) (m₀ := 0) (c := 0) (𝔱 := ⊥) (o := o) (m := m) (e₀ := e)) ∧
  PrimrecPrimrecRelCondition (FamImpl.exp (H := H) (𝒜 := W.etaleCoordinates_2 v) (K := ⊥) (N := N) (𝒢 := ∅) (r := 0) (m₀ := 0) (c := 0) (𝔱 := ⊥) (o := o) (m := m) (e₀ := e))
def hcoordEachInl (S : EvenAevalIdentityValuationData) : Prop := MulSemiringActionCarrier.SubalgebraEndCondition S fun D 𝔱 _ o m x => ∀ ε, MulSemiringActionCarrier.ProjectiveVarietiesCondition_3 (S.C D) o m ε → ∀ (N : ℕ) (K₁ : dualNumber), 0 < N → FiniteDimensional ℚ K₁ →
  ∃ (s : DepTauCardDepData) (l : ℕ) (H : SubgroupZModCondition.SingleSubmoduleSpanCoprimeData s.N l) (μ : Fin l → ℤ) (N₀ : ℕ) (K : dualNumber) (W : DetIdentityAlgAlgebraicNumbersToData D (S.C D) s K), MulSemiringActionCarrier.SubalgebraStdCondition_2 s H μ ∧ N ∣ N₀ ∧ K₁ ≤ K ∧
    W.FinFiniteDimensionalAlgebraicData H N₀ ∧ W.PrimeValuationSubringCondition_4 N₀ ∧ W.SubmoduleParSubalgebraMatrixBindData o m ε.symm ∧ ∀ p : ℕ, p.Prime → ¬ p ∣ N₀ → ∀ (v : valuationSubringInProof p) r m₀ δ,
      MulSemiringActionCarrier.SubgroupValuationSubringCoprimePhi (S.C D) 𝔱 o m x v K r m₀ δ → W.PrimeSubgroupEquivEtaleLamToData N₀ v

theorem evalEqZero_3 (S : EvenAevalIdentityValuationData) (rangeIdentity_3 : hcoordEachInl S) (existsCastSubmatrix : PlaceMaxPrimeCondition) (c1 : MvPolynomialAlgebraicNumbers) (c2 : C2Impl) (c3Impl : fEqFinrank) (ofNatCond : logHeightDistinct) (ofNatCond_2 : matrixLeSubmodule) (dvdRflAlg : evalNeEvalEval) (dvdRflMk : xMemCard) (htFinrankBound : derivativeEqSubmodule)
    (mkHu : CardMvPolynomialCondition) (inj : IntegralExpansions.ValuationSubringAevalCondition) : MulSemiringActionCarrier.MvPolynomialSubgroupCondition_3 S := fun D 𝔱 T o m x b hm hx ε li N K₁ n0 fd => by
  obtain ⟨s, l, H, μ, N₀, K, W, sh, h1, h2, A, g, prodEqZero, h⟩ := rangeIdentity_3 D 𝔱 T o m x b hm hx ε li N K₁ n0 fd
  obtain ⟨𝒢, ok, G⟩ := existsCastSubmatrix _ _ _ _ W _ H _ A g
  refine ⟨s, l, H, μ, N₀, K, 𝒢, sh, A.fin.2.2.1, h1, h2, G, fun p hp n v r m₀ δ inrLeValuation => ⟨W.etaleCoordinates_2 v, ?_⟩⟩
  have h := h p hp.out n v r m₀ δ inrLeValuation
  obtain ⟨a1, a2, a3, a4Impl, ackBound_2, ackBound_3, a7⟩ := c1 _ _ _ _ W _ H _ A p v h 𝒢 ok
  obtain ⟨b1Impl, b2Impl, b3Impl, b4Impl⟩ := c2 _ _ _ _ W _ H _ A p v h 𝒢 ok
  obtain ⟨d1, d2, d3, mulLePow, valuationIdentity_8⟩ := c3Impl _ _ _ _ W _ H _ A p v h 𝒢 ok
  obtain ⟨e1, e2, e3Impl⟩ := ofNatCond _ _ _ _ W _ H _ A p v h 𝒢 ok
  obtain ⟨f1, f2⟩ := mkHu _ _ _ _ W _ H _ A p v h T o m _ _ _ _ prodEqZero ε.symm.surjective inrLeValuation.oneLtLog.dense.1 fun y I τ c i =>
    ((inj T m _ p inrLeValuation.finiteDimensionalEqFinrank.valuationLtOne y).2 I τ c ⟨_, Subring.subset_closure (.inr ⟨i, rfl⟩)⟩).1
  exact { evalDistinct := f1, exp := f2, all := a1, dom := a2, subMembership := a3, evalGtToSubring := a4Impl, withLpEqStar := ackBound_2, sg := ackBound_3, xInProof_4 := a7, loc := b1Impl, ballContinuousAt := b2Impl, hValuationStrictBound := b3Impl, eta := b4Impl
          cover := d1, fin := d2, subringEqOver := d3, up := mulLePow, meet := valuationIdentity_8, idealMembership_2 := e1, idealEqP := e2, constantCoeffEqAlgebraMap := e3Impl
          fn := ofNatCond_2 _ _ _ _ W _ H _ A p v h 𝒢 ok, tg := dvdRflAlg _ _ _ _ W _ H _ A p v h 𝒢 ok
          xInProof_2 := dvdRflMk _ _ _ _ W _ H _ A p v h _ _ _ _ inrLeValuation.oneLtLog.subMembership, stabInProof_12 := htFinrankBound _ _ _ _ W _ H _ A p v h T o m _ prodEqZero }

end PureShimura.IntegralAffineCharts
