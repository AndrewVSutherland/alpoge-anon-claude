import P.PadicFrobeniusMethod.WeightSupportedMatrices.LeJacobsonBotPad

set_option autoImplicit false
noncomputable section
namespace PureShimura.FrobeniusLifts
open Matrix PureShimura.PadicFrobenius
open SubgroupZModCondition (SingleSubmoduleSpanCoprimeData)

section
variable (p : ℕ) {n l m : ℕ} (H : SingleSubmoduleSpanCoprimeData n l) (μ : Fin l → ℤ) (Λ : ChevalleyGroups.LtImpl l) {R S B : Type} [CommRing R] [CommRing S] [CommRing B]
def subringPadicAlgCl (t : Fin m → R) : Prop := IsRegularIsAdicCompleteCondition p R ∧ IsDomain (R ⧸ Ideal.span {(p : R)}) ∧
  ∃ f : MvPolynomial (Fin m) (ZMod p) →+* R ⧸ Ideal.span {(p : R)}, f.Etale ∧ ∀ i, f (.X i) = Ideal.Quotient.mk _ (t i)
def IsOpenIsConnectedCondition (η : R →+* S) (h : R) : Prop := IsRegularIsAdicCompleteCondition p S ∧ IsUnit (η h) ∧ (∀ r, (p : S) ∣ η r → (p : R) ∣ r) ∧
  ∀ s, ∃ (k : ℕ) (r : R), (p : S) ∣ η h ^ k * s - η r
def AlgImpl (η : R →+* S) (s : S) : Prop := ∃ P : Polynomial R, P ≠ 0 ∧ P.eval₂ η s = 0
def subringInProof_43 (a : HasDerivAtCondition n m R) : Prop := ∃ e : Fin m ≃ {c // H.wt c ⬝ᵥ μ = -1 ∧ H.wt c ∈ Λ}, IsUnit (of fun i j => a.A i (e j).1).det
def subgroupInProof_4 {V : ValuationSubring ℂ} {r : ℕ} (ι : R →+* B) (g : Fin r → B) (i : Fin r) (F₀ : Fin r → R) (x' : B →+* V) : Prop :=
  x' (g i) ≠ 0 ∧ ∀ j, ∃ F, x' (g j) = x' (g i) * F ∧ ¬ IsUnit (F - x' (ι (F₀ j)))
end
def PrimeIsDomainCondition : Prop := ∀ (p m : ℕ) (R : Type) [CommRing R] (t : Fin m → R), p.Prime → subringPadicAlgCl p t → Prime (p : R) ∧ IsDomain R ∧
  IsIntegrallyClosed R ∧ Et p t ∧ (∃ φ : R →+* R, Lift p φ) ∧ ∀ (S : Type) [CommRing S] (η : R →+* S) h, IsOpenIsConnectedCondition p η h →
    subringPadicAlgCl p (η ∘ t) ∧ Function.Injective η ∧ ∀ (A : Type) [CommRing A] (I : Ideal A) (x : R →+* A), IsAdicComplete I A → (p : A) ∈ I →
      IsUnit (x h) → ∃! x' : S →+* A, x'.comp η = x
def MvPolynomialTotalDegreeCondition_13 (Q : ∀ (_ : ℕ) {n l m : ℕ} (_ : SingleSubmoduleSpanCoprimeData n l) (_ : Fin l → ℤ) (_ : ChevalleyGroups.LtImpl l) {R S : Type} [CommRing R] [CommRing S],
    HasDerivAtCondition n m R → HasDerivAtCondition n m S → (R →+* S) → Prop) : Prop := CharZeroLieRingCondition fun p _ _ H μ Λ _ => ∀ m (R S : Type) [CommRing R] [CommRing S]
  (a : HasDerivAtCondition _ m R) (b : HasDerivAtCondition _ m S) η, PadEtaleLamValuationBoundLeData p H Λ a → subringInProof_43 H μ Λ a → subringPadicAlgCl p a.t → Q p H μ Λ a b η
def PtsMatrixCondition : Prop := MvPolynomialTotalDegreeCondition_13 fun p _ _ _ H μ Λ R S _ _ a b η => ∀ h, b.SubringLamCondition p H μ Λ → IsOpenIsConnectedCondition p η h →
  (∀ i, η (a.t i) = b.t i ∧ ∀ c, η (a.A i c) = b.A i c) → (∀ e : ℕ, 0 < e → ∃ c : ℕ, ∀ I, ∃ Q : FlipCondition _ R,
    p ^ (c + (∑ i, I i) / e) • supportMemIdeal H a (matrixNeNatAbs I) = (∏ i, (I i).factorial) • Q) ∧
  ((∀ i, AlgImpl η (b.φ (b.t i))) → (∀ i j, AlgImpl η (b.G i j)) → ∀ φ, Lift p φ → ∃ G φ', HasDerivAtCondition.SubringLamCondition p H μ Λ { a with φ := φ, G := G } ∧
    Lift p φ' ∧ φ'.comp η = η.comp φ ∧ repEqZero p H b φ' (.id S) (G.map η))
def SubringIsUnitCondition_2 : Prop := MvPolynomialTotalDegreeCondition_13 fun p _ _ _ H μ Λ R S _ _ a b η => ∀ g, PadEtaleLamValuationBoundLeData p H Λ b → subringInProof_43 H μ Λ b → subringPadicAlgCl p b.t → DerivationSubmoduleDiagonalCondition H Λ g → AddSubgroupMonoEqZeroOfNegEqZeroOf H μ g →
  (∀ i, MvPowerSeriesLiftCondition H b a (b.d i) (.id S) η g) → IsUnit (of fun i j => b.d i (η (a.t j))).det ∧ (∀ r, (p : S) ∣ η r → (p : R) ∣ r) ∧
    (∀ φ, Lift p φ → ∃ φ', Lift p φ' ∧ φ'.comp η = η.comp φ) ∧ ∀ (V : Type) [CommRing V] [IsLocalRing V] (x x' : S →+* V),
      IsHausdorff (Ideal.span {(p : V)}) V → (∀ f, ¬ IsUnit (x' f - x f)) → x'.comp η = x.comp η → x' = x
def HeightCanonCondition : Prop := DerivationCondition_11 fun p _ _ _ H μ Λ R _ a A _ => (∀ m' (b : HasDerivAtCondition _ m' A) (η : R →+* A) g G, b.SubringLamCondition p H μ Λ →
    (∀ i, MvPowerSeriesLiftCondition H b a (b.d i) (.id A) η g) → repEqZero p H a b.φ η G → CommuteIsHomogeneousCondition b.φ b.G G g → ∀ (B : Type) [CommRing B] (ψ : B →+* B) x G₁ G₂,
      IsRegularIsAdicCompleteCondition p B → Lift p ψ → repEqZero p H b ψ x G₁ → repEqZero p H a ψ (x.comp η) G₂ → CommuteIsHomogeneousCondition ψ G₁ G₂ (g.map x)) ∧
  (∀ (φ : A →+* A) x, x.comp a.φ = φ.comp x → repEqZero p H a φ x (a.G.map x)) ∧
  (∀ (φ : A →+* A) x G G' g, IsRegularIsAdicCompleteCondition p A → Lift p φ → repEqZero p H a φ x G → submoduleInProof_38 p H μ Λ G' → DerivationSubmoduleDiagonalCondition H Λ g → AddSubgroupMonoEqZeroOfNegEqZeroOf H μ g → CommuteIsHomogeneousCondition φ G' G g →
    (AddSubgroupMonoEqZeroOfNegEqZeroOf H μ G ↔ AddSubgroupMonoEqZeroOfNegEqZeroOf H μ G') ∧ ∃ w : Aˣ, (p : A) ∣ coeffEqSum H μ G' - w * x (coeffEqSum H μ a.G)) ∧
  (AddSubgroupMonoEqZeroOfNegEqZeroOf H μ a.G → IsUnit (coeffEqSum H μ a.G)) ∧
  (IsUnit (coeffEqSum H μ a.G) → ∃! φ, Lift p φ ∧ ∃ G, repEqZero p H a φ (.id R) G ∧ AddSubgroupMonoEqZeroOfNegEqZeroOf H μ G)
def ValuationConditionSubCondition : Prop := ∀ (p r : ℕ) (R B : Type) [CommRing R] [CommRing B] (ι : R →+* B) (g : Fin r → B) (i : Fin r) (F₀ : Fin r → R)
  (V : ValuationSubring ℂ) (𝒳 : Set (R →+* V)), p.Prime → IsRegularIsAdicCompleteCondition p R → Prime (p : R) → V.valuation p < 1 → ι.Finite → IsRegular (p : B) →
  (Localization.awayMap ι p).Etale → (∀ x' : B →+* V, ∃ j, x' (g j) ≠ 0) → (∀ f, ¬ (p : R) ∣ f → ∃ x ∈ 𝒳, IsUnit (x f)) →
  (∀ x ∈ 𝒳, ∃! x' : B →+* V, x'.comp ι = x ∧ subgroupInProof_4 ι g i F₀ x') → ∃ h, ¬ (p : R) ∣ h ∧ ∀ (S : Type) [CommRing S] (η : R →+* S),
    IsRegularIsAdicCompleteCondition p S → IsUnit (η h) → (∀ f, ¬ (p : S) ∣ f → ∃ y : S →+* V, y.comp η ∈ 𝒳 ∧ IsUnit (y f)) →
    ∃ (s : B →+* S) (F : Fin r → S), s.comp ι = η ∧ (∀ j, s (g j) = s (g i) * F j ∧ (p : S) ∣ F j - η (F₀ j)) ∧
      (∀ y : S →+* V, y.comp η ∈ 𝒳 → subgroupInProof_4 ι g i F₀ (y.comp s)) ∧ ∃ v ∈ η.range ⊔ Subring.closure (Set.range F), IsRegular v ∧
        ∀ β, v * s β ∈ η.range ⊔ Subring.closure (Set.range F)

end PureShimura.FrobeniusLifts
