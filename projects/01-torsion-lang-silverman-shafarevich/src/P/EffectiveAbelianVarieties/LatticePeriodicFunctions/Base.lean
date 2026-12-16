import P.EffectiveAbelianVarieties.CanonicalHeightBasics.CutOutInWeight
import P.EffectiveAbelianVarieties.ComplexUniformization.VanishingIdealEqIdeal
import P.EffectiveAbelianVarieties.AlgebraicNumberEmbeddings.CastGtNeSec
set_option autoImplicit false

noncomputable section
namespace CanonicalHeights
open AlgebraicNumberSetting ComplexTori.T ThetaCharacteristics.K ChartsAndUniformization subgroupInProof_3 ThetaConstants ThetaConstants.repEqZero Matrix Module
open scoped ComplexOrder
section
variable {g : ℕ} {I G : Type} [Fintype I] [AddCommGroup G]
structure EvenAevalIdentityValuationData (e : Q →+* ℂ) (Λ : AddSubgroup (Fin g → ℂ)) (u : AddSubgroup ((Fin g → ℂ) × G)) (H : Matrix (Fin g) (Fin g) ℂ)
    (y : G → I → Q) : Prop where
  ex : ∃ ϑ, AddSubgroupMatrixWIdentityData Λ H ϑ ∧ (∀ z, ϑ z ≠ 0) ∧ ∀ z a, (z, a) ∈ u → ∃ c : ℂ, ϑ z = c • (e ∘ y a)
structure Base (Λ : AddSubgroup (Fin g → ℂ)) (u : AddSubgroup ((Fin g → ℂ) × G)) : Prop where
  weierstrassPIdentity : PeriodPairMatrixPrimData Λ
  continuousLinearMapProj : ∃ (n : ℕ) (Λ' : _) (f : _ → Fin n → ℂ), Λ ≤ Λ' ∧ NormedAddCommGroupNormedSpaceAddData (RingHom.id ℂ) Λ' f
  gEqInl : ∀ a, ∃ z, (z, a) ∈ u
  ker : (∀ z, (z, 0) ∈ u ↔ z ∈ Λ) ∧ ∀ a, (0, a) ∈ u → a = 0
  tor : ∀ z (n : ℕ), n ≠ 0 → n • z ∈ Λ → ∃ a, (z, a) ∈ u
def CoeffEvalCondition {I' : Type} (y : G → I → Q) (y' : G → I' → Q) : Prop := ∀ η ≠ 0, ∀ η' ≠ 0,
  (∀ P : MvPolynomial (I ⊕ I') Q, (∀ a (n : ℕ) (c c' : Q), n ≠ 0 → n • a = 0 → P.eval (Sum.elim (c • y a) (c' • y' a)) = 0) →
    P.eval (Sum.elim η η') = 0) ↔ ∃ a, IdealIndRenameBindData η (y a) ∧ IdealIndRenameBindData η' (y' a)
end
def IsAlgClosedIsTranscendenceBasis (P : ∀ {g : ℕ} {G : Type} [AddCommGroup G], (Q →+* ℂ) → AddSubgroup (Fin g → ℂ) → AddSubgroup ((Fin g → ℂ) × G) → Prop) :
    Prop := ∀ (g : ℕ) (G : Type) [AddCommGroup G] e Λ (u : AddSubgroup ((Fin g → ℂ) × G)), Base Λ u → P e Λ u

def AckNormedAddCommGroupCondition : Prop := ∀ g, 0 < g → 9 * (1 + mapDomainEqDegree 1 g) * (mapDomainEqDegree 5 (ack 5 g) + ack 7 (8 * g)) ≤ ack 8 g ∧ 9 * ack 6 (g + 9) ^ 2 ≤ ack 7 g ∧
  ∀ d, 17 * ack 8 (ack 5 g + mapDomainEqDegree 1 g * d) ≤ ack 11 (g + d)
def IntermediateFieldGeneralType : Prop := ∀ (E I I' J : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] [Fintype I] [Fintype I']
  [Fintype J] (e : Q →+* ℂ) (α : E → I → ℂ) (β : E → I' → ℂ) (f : E → J → ℂ) (C : Set E), Differentiable ℂ α → Differentiable ℂ β →
  (∀ z, α z ≠ 0 ∧ β z ≠ 0) → Cone Set.univ f → IsCompact C →
  (∀ z, ∃ w ∈ C, ∃ c c' : ℂ, α z = c • α w ∧ β z = c • β w ∧ f z = c' • f w) →
    ∃ B : ℝ, ∀ z a b (s t : ℂ), α z = s • (e ∘ a) → β z = t • (e ∘ b) → |ht a - ht b| ≤ B
def SubringMonomialCondition : Prop := IsAlgClosedIsTranscendenceBasis fun {_ G} _ e Λ u => ∀ (I : Type) [Fintype I] H (y : G → I → Q), EvenAevalIdentityValuationData e Λ u H y →
  arithmeticAbelianHeights_3 (ht ∘ y) ∧ ∃ C, ∀ a, |ht (y a) + ht (y (-a)) - 2 * subringMonomial (ht ∘ y) a| ≤ C
def SubringMonomialTypConditionCondition : Prop := IsAlgClosedIsTranscendenceBasis fun {_ G} _ e Λ u => ∀ (I₁ I₂ I : Type) [Fintype I₁] [Fintype I₂] [Fintype I] H₁ H₂ H (y₁ : G → I₁ → Q)
  (y₂ : G → I₂ → Q) (y : G → I → Q) (j k : ℕ), EvenAevalIdentityValuationData e Λ u H₁ y₁ → EvenAevalIdentityValuationData e Λ u H₂ y₂ → EvenAevalIdentityValuationData e Λ u H y → j • H₁ + H₂ = k • H →
    ∀ a, j * subringMonomial (ht ∘ y₁) a ≤ k * subringMonomial (ht ∘ y) a
def TypCondition : Prop := IsAlgClosedIsTranscendenceBasis fun {_ G} _ e Λ u => ∀ (I I' : Type) [Fintype I] [Fintype I'] H H' ϑ (y : G → I → Q) (y' : G → I' → Q),
  AddSubgroupMatrixWIdentityData Λ H ϑ → (∀ z, ϑ z ≠ 0) → (∀ z a, (z, a) ∈ u → ∃ c : ℂ, ϑ z = c • (e ∘ y a)) →
  (∀ z (c : ℂ) η, ϑ z = c • (e ∘ η) → ∃ a, (z, a) ∈ u) → EvenAevalIdentityValuationData e Λ u H' y' → CoeffEvalCondition y y'
def CanonicalHeightsCondition_3 : Prop := ∀ (G I I' : Type) [AddCommGroup G] [Fintype I] [Fintype I'] (y : G → I → Q) (z : G → I' → Q) (s : Q ≃+* Q)
  (ρ : G ≃+ G), (∀ a, y a ≠ 0 ∧ z a ≠ 0) → (∀ a b, IdealIndRenameBindData (y a) (y b) → a = b) → CoeffEvalCondition y z → (∀ a, IdealIndRenameBindData (y (ρ a)) (s ∘ y a)) →
    (∀ S, isAlgClosedIsLocalRing y S ⊆ isAlgClosedIsLocalRing z S ∧ isAlgClosedIsLocalRing y S ⊆ isAlgClosedIsLocalRing (fun a => evalEqSum (z (ρ a)) (s ∘ z a)) S) ∧
      ((∀ a, IsOfFinAddOrder a → IdealIndRenameBindData (z (ρ a)) (s ∘ z a)) → ∀ a, IdealIndRenameBindData (z (ρ a)) (s ∘ z a))
structure MvPolynomialAevalCondition {h : ℕ} {T : Type} [AddCommGroup T] (e : Q →+* ℂ) (W : Matrix (Fin h) (Fin h) ℂ) (x : T → toLexInProof (Fin h) 4 → Q)
    (τ : ZmultiplesCarrier (Fin h) →+ T) (ρ : T →+ V (Fin h) ⧸ addSubgroupInProof h) : Prop where
  inj : Function.Injective ρ
  tor : ∀ a, ρ (τ a) = existsEncArr a
  val : ∀ t (v : V (Fin h)), ρ t = v → ∃ c : ℂ, inlIdentity 4 W v = c • (e ∘ x t)
  all : ∀ (v : V (Fin h)) (c : ℂ) η, inlIdentity 4 W v = c • (e ∘ η) → ∃ t, ρ t = v
def SubringSubmoduleCondition_2 (P : ∀ {h : ℕ}, (Q →+* ℂ) → Matrix (Fin h) (Fin h) ℂ → (ℚ → Q) → (ZmultiplesCarrier (Fin h) → Q) → Prop) : Prop :=
  ∀ h e (W : Matrix (Fin h) (Fin h) ℂ) c ε θ, AlgebraicNumbersMatrixIntermediate e W c ε θ → P e W ε θ
def UniformBoundsCondition (P : ∀ {h : ℕ} {T : Type} [AddCommGroup T], (T → toLexInProof (Fin h) 4 → Q) → (ZmultiplesCarrier (Fin h) → toLexInProof (Fin h) 4 → Q) →
    (ZmultiplesCarrier (Fin h) →+ T) → Prop) : Prop := SubringSubmoduleCondition_2 fun e W ε θ => ∀ (T : Type) [AddCommGroup T] x τ ρ, MvPolynomialAevalCondition (T := T) e W x τ ρ → P x (subIffIdeal 4 ε θ) τ
def FamIsAlgClosedCondition : Prop := SubringSubmoduleCondition_2 fun e W ε θ => (∃ L, ValuationSubringMvPolynomial (subIffIdeal 4 ε θ) L) ∧ ∃ (T : Type) (_ : AddCommGroup T) (x τ ρ : _), MvPolynomialAevalCondition (T := T) e W x τ ρ
def RangeAddSubmonoidCondition : Prop := UniformBoundsCondition fun x ξ τ => (∀ a b, IdealIndRenameBindData (x a) (x b) → a = b) ∧ (∀ a, IdealIndRenameBindData (ξ a) (x (τ a))) ∧ (∀ b, b ∈ isAlgClosedIsLocalRing x (Set.range τ)) ∧
  ∀ L, ValuationSubringMvPolynomial ξ L → MatrixAckData x L
def AddSubmonoidSubringCondition : Prop := UniformBoundsCondition fun x _ _ => addSubmonoidInProof x
def subringInProof {h : ℕ} (k : intermediateFieldAlgebraicNumbers_2) (ε : ℚ → Q) (θ : ZmultiplesCarrier (Fin h) → Q) (R : (Q ≃ₐ[k] Q) → ℕ → (ZmultiplesCarrier (Fin h) →ₗ[ℚ] ZmultiplesCarrier (Fin h)) → Prop) : Prop :=
  ∀ (s : Q ≃ₐ[k] Q) (N : ℕ), N ≠ 0 → ∃ U, ComplexTori.SubmoduleCondition_5 ε θ s (32 * N) U ∧ (∀ a, 32 • a ∈ submoduleInProof_19 _ → U a - a ∈ submoduleInProof_19 _) ∧ R s N U
def SubringSubmoduleCondition_4 : Prop := SubringSubmoduleCondition_2 fun {h} _ _ ε θ => ∀ k, (subringInProof k ε θ fun _ _ _ => True) → DimFinrankCondition k (16 ^ h) (subIffIdeal 4 ε θ) ∧
  ∀ (s : Q ≃ₐ[k] Q) N U a, N ≠ 0 → ComplexTori.SubmoduleCondition_5 ε θ s (32 * N) U → (∀ a, 32 • a ∈ submoduleInProof_19 _ → U a - a ∈ submoduleInProof_19 _) → N • a ∈ submoduleInProof_19 _ →
    s ∘ subIffIdeal 4 ε θ a = subIffIdeal 4 ε θ (U a)
def MatrixSymCondition {g h : ℕ} (Ω : Matrix (Fin g) (Fin g) ℂ) (W : Matrix (Fin h) (Fin h) ℂ) (C : ℕ) (y : ZmultiplesCarrier (Fin g) →ₗ[ℚ] ZmultiplesCarrier (Fin h)) : Prop :=
  ∃ N : Matrix _ _ ℂ, (∀ a, mapsToIdentity W (existsEncArr (y a)) = N *ᵥ mapsToIdentity Ω (existsEncArr a)) ∧ ∀ a a' b b', mapsToIdentity Ω a' = Complex.I • mapsToIdentity Ω a →
    mapsToIdentity W b = N *ᵥ mapsToIdentity Ω a → mapsToIdentity W b' = N *ᵥ mapsToIdentity Ω a' → sym b' b ≤ C * sym a' a
def FiniteDimensionalSubringCondition : Prop := SubringSubmoduleCondition_2 fun {h} _ W ε θ => ∀ k : intermediateFieldAlgebraicNumbers_2, FiniteDimensional ℚ k → (subringInProof k ε θ fun _ _ _ => True) →
  ∀ y : ZmultiplesCarrier (Fin h) →ₗ[ℚ] ZmultiplesCarrier (Fin h), MatrixCondition_7 W W y → (∀ l ∈ submoduleInProof_19 _, y l ∈ submoduleInProof_19 _) →
    y ∈ AddSubgroup.closure {y' | MatrixSymCondition W W ((2 * finrank ℚ k) ^ ack 7 h) y' ∧ ∀ l ∈ submoduleInProof_19 _, y' l ∈ submoduleInProof_19 _}

def AddSubgroupMatrixCondition_4 : Prop := ∀ g (Λ : AddSubgroup (Fin g → ℂ)) (H : Matrix (Fin g) (Fin g) ℂ), PeriodPairMatrixPrimData Λ → H.PosDef →
  (∀ l ∈ Λ, ∀ l' ∈ Λ, ∃ n : ℤ, (relIndexIdentity H l l').im = n) → ∃ (Ω N : Matrix (Fin g) (Fin g) ℂ) (n : ℕ), subringMvPolynomial Ω ∧ N.det ≠ 0 ∧ n ≠ 0 ∧
    (∀ a, N *ᵥ mapsToIdentity Ω a ∈ Λ → a ∈ addSubgroupInProof g) ∧ (∀ a ∈ addSubgroupInProof g, N *ᵥ mapsToIdentity Ω (n • a) ∈ Λ) ∧
    ∀ a b, sym a b = (relIndexIdentity H (N *ᵥ mapsToIdentity Ω a) (N *ᵥ mapsToIdentity Ω b)).im
def NumberFieldSubringCondition_4 : Prop := ∀ (K : intermediateFieldAlgebraicNumbers_2) [NumberField K] (A : OverSpecGrpGaloisData K) (e : Q →+* ℂ) (ε : ℚ → Q) g Ω (j : V (Fin g) →+ EncArrTopEncData A e), (∀ t : ℚ, e (ε t) = ex t) → subringInProof_7 A Ω j →
  ∃ (M : snocLast) (_ : NumberField M) (X : Ab M e ε (Fin g)) (π : _), X.Ω = Ω ∧ KerIsOfFinAddOrderRangeKerData A X π ∧ ∀ a, AllData.Pt.map A e rfl (π a) = j (existsEncArr a)
def AddSubgroupMatrixCondition_3 : Prop := ∀ g h (Λ : AddSubgroup (Fin g → ℂ)) (W : Matrix (Fin h) (Fin h) ℂ) (N : Matrix (Fin h) (Fin g) ℂ), subringMvPolynomial W →
  (∀ l ∈ Λ, ∃ b ∈ addSubgroupInProof h, mapsToIdentity W b = N *ᵥ l) → ∃ H ϑ, AddSubgroupMatrixWIdentityData Λ H ϑ ∧ (∀ z w b b', mapsToIdentity W b = N *ᵥ z → mapsToIdentity W b' = N *ᵥ w →
    (relIndexIdentity H z w).im = 16 * sym b b') ∧ ∀ z b, mapsToIdentity W b = N *ᵥ z → ∃ κ : ℂ, κ ≠ 0 ∧ ϑ z = κ • inlIdentity 4 W b
def CharZeroFamCondition : Prop := IsAlgClosedIsTranscendenceBasis fun {_ G} _ e Λ u => ∀ (I I' : Type) [Fintype I] [Fintype I'] H H' (ϑ : _ → I → ℂ) (sumSubtypeAddSumSubtype : _ → I' → ℂ) (y : G → I → Q),
  AddSubgroupMatrixWIdentityData Λ H ϑ → AddSubgroupMatrixWIdentityData Λ H' sumSubtypeAddSumSubtype → (∀ z, ϑ z ≠ 0 ∧ sumSubtypeAddSumSubtype z ≠ 0) → (∀ z a, (z, a) ∈ u → ∃ c : ℂ, ϑ z = c • (e ∘ y a)) →
  (∀ z w (c : ℂ), ϑ z = c • ϑ w → z - w ∈ Λ) → (∀ z (n : ℕ), n ≠ 0 → n • z ∈ Λ → ∃ (c : ℂ) (η : _), sumSubtypeAddSumSubtype z = c • (e ∘ η)) →
    ∀ z a, (z, a) ∈ u → ∃ (c : ℂ) (η : _), sumSubtypeAddSumSubtype z = c • (e ∘ η)
def AddSubgroupSubmoduleCondition_2 : Prop := IsAlgClosedIsTranscendenceBasis fun {g G} _ e Λ u => ∀ (I : Type) [Fintype I] H (y : G → I → Q) (Γ : AddSubgroup G), EvenAevalIdentityValuationData e Λ u H y →
  ∃ (U : Submodule ℂ (Fin g → ℂ)) (N : ℕ), N ≠ 0 ∧ (∀ z ∈ U, z ∈ Submodule.span ℝ (U ∩ Λ : Set _)) ∧
    ∀ z a, (z, a) ∈ u → (z ∈ U → a ∈ isAlgClosedIsLocalRing y Γ) ∧ (a ∈ Γ → ∃ l ∈ Λ, N • z - l ∈ U)
def GeneralTypeIsAlgebraicCondition : Prop := IsAlgClosedIsTranscendenceBasis fun {g G} _ e Λ u => ∀ (I : Type) [Fintype I] H ϑ (y : G → I → Q) (U : Submodule ℂ (Fin g → ℂ)) (n : ℕ),
  AddSubgroupMatrixWIdentityData Λ H ϑ → (∀ z, ϑ z ≠ 0) → (∀ z a, (z, a) ∈ u → ∃ c : ℂ, ϑ z = c • (e ∘ y a)) → (∀ z w (c : ℂ), ϑ z = c • ϑ w → z - w ∈ Λ) →
  n ≠ 0 → (∀ z ∈ U, z ∈ Submodule.span ℝ (U ∩ Λ : Set _)) → (∀ b, b ∈ isAlgClosedIsLocalRing y {a | ∃ z, ∃ l ∈ Λ, (z, a) ∈ u ∧ n • z - l ∈ U}) → U = ⊤

end CanonicalHeights
