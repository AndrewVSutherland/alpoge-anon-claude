import P.ShafarevichVarieties.FlatIntegralModels.PerfectFieldVal
import P.ShafarevichVarieties.AlternantForms.ArithmeticUnivCondition

noncomputable section

open MvPolynomial Topology SmoothHypersurfaces MeasureTheory
open Filter hiding map

namespace ProjectiveVarieties

abbrev AlgebraicNumbersImpl : Type := AlgebraicClosure ℚ

section Defs
variable {k E : Type} [Field k] [Field E] [Algebra k E] {p : ℕ}

structure ElimInrCondition (τ : Fin p → E) (δ : Fin p → Derivation k E E) : Prop where
  fg : (⊤ : IntermediateField k E).FG
  basis : IsTranscendenceBasis k τ
  dual : ∀ a b, δ a (τ b) = if a = b then 1 else 0

structure SignTypeCondition_2 (τ : Fin p → E) (δ : Fin p → Derivation k E E) {m : ℕ} (y : Fin m → E) (A : Subalgebra k E) : Prop where
  gen : A = Algebra.adjoin k (Set.range y)
  mvPolynomialEqEval : IsFractionRing A E
  mem : Set.range τ ⊆ Set.range y
  keep : ∀ a, ∀ x ∈ A, δ a x ∈ A

def gam {N n a : ℕ} {A : Type} [CommRing A] (γ : singleIdentityLeD N n a A) (l : Fin N) (S : Fin n → Fin N) : AddSubmonoidSubmoduleCarrier N A :=
  γ l fun _ => Fin.cons l S

def RegularImpl {ι : Type} [Fintype ι] [DecidableEq ι] (D : ι → Derivation k E E) (g : E) : Prop :=
  ∀ O : ValuationSubring E, Over k O →
    ∃ u : ι → E, (∀ i, u i ∈ O) ∧ O.valuation g ≤ O.valuation (Matrix.of fun a b => D a (u b)).det

structure DerivationIntermediateFieldPropsData {N n a r m : ℕ} {J L : Type} [Field L] [Algebra k L] [Algebra E L] (b κ : ℕ) (τ : Fin p → E)
    (y : Fin m → E) (G : J → AddSubmonoidSubmoduleCarrier N E) (γ : singleIdentityLeD N n a E) (l : Fin N) (S : Fin n → Fin N) (x : Fin r → Fin N → L)
    (D : Fin p ⊕ Fin r × Fin n → Derivation k L L) (ω : L) : Prop where
  fg : (⊤ : IntermediateField E L).FG
  on : ∀ i, subringInProof_3 (gen G) (algebraMap E L) (x i) ∧ x i l = 1
  basis : IsTranscendenceBasis E fun q : Fin r × Fin n => x q.1 (S q.2)
  dual : ∀ u v, D u (Sum.elim (fun i => algebraMap E L (τ i)) (fun q => x q.1 (S q.2)) v) = if u = v then 1 else 0
  ne : ω ≠ 0
  reg : ∀ i, RegularImpl D (ω * algebraMap E L (ackMembership y i) ^ κ)
  int : ∀ (O : ValuationSubring L) (l' : Fin r → Fin N), Over k O → (∀ i, algebraMap E L (y i) ∈ O) →
    (∀ i, x i (l' i) ≠ 0 ∧ ∀ j, x i j / x i (l' i) ∈ O) → ω ^ a * ∏ i, aeval (x i) (gam γ l S) / x i (l' i) ^ b ∈ O

end Defs

def AlgebraicNumbersDerivationCondition_2 (Q : ∀ (s N _n _d _a _b p : ℕ) (E : Type) [Field E] [Algebra AlgebraicNumbersImpl E] (_ : Fin p → E)
    (_ : Fin p → Derivation AlgebraicNumbersImpl E E) (_ : LieSubmoduleSubmoduleCondition_2 s N E), Prop) : Prop :=
  ∀ (s N n d a b p : ℕ) (E : Type) [Field E] [Algebra AlgebraicNumbersImpl E] (τ : Fin p → E) (δ : Fin p → Derivation AlgebraicNumbersImpl E E)
    (F : LieSubmoduleSubmoduleCondition_2 s N E), 0 < a → 0 < b → ElimInrCondition τ δ → ArithmeticActionMvPolynomial n d a b F →
    (∀ (D : Derivation AlgebraicNumbersImpl E E) Y, supportMonomial_4 D F = instMulActionInProof Y F → D = 0) → Q s N n d a b p E τ δ F

def ComputableFactorialCondition : Prop := AlgebraicNumbersDerivationCondition_2 fun s N n d a b p E _ _ τ δ F => ∀ (m e κ : ℕ) (y : Fin m → E) (A : Subalgebra AlgebraicNumbersImpl E)
  (G₀ : CardZModCondition s N d → AddSubmonoidSubmoduleCarrier N A) (γ₀ : singleIdentityLeD N n a A), SignTypeCondition_2 τ δ y A → toAffinePoint (A.val : A →+* E) G₀ = valueEqZero_11 d F →
  IsHomogeneousEvalCondition n a b e (gen G₀) γ₀ →
    ∃ (r : ℕ) (L : Type) (_ : Field L) (_ : Algebra AlgebraicNumbersImpl L) (_ : Algebra E L) (_ : IsScalarTower AlgebraicNumbersImpl E L) (l : Fin N)
      (S : Fin n → Fin N) (x : Fin r → Fin N → L) (D : Fin p ⊕ Fin r × Fin n → Derivation AlgebraicNumbersImpl L L) (ω : L),
      DerivationIntermediateFieldPropsData b κ τ y (valueEqZero_11 d F) (fun l S => map (A.val : A →+* E) (γ₀ l S)) l S x D ω

def CharZeroDerivationCondition : Prop := ∀ (k E : Type) [Field k] [CharZero k] [Field E] [Algebra k E] (p : ℕ) (τ : Fin p → E)
  (δ : Fin p → Derivation k E E) (T : Set E), ElimInrCondition τ δ → T.Finite →
  (∃ (m : ℕ) (y : Fin m → E) (A : Subalgebra k E), SignTypeCondition_2 τ δ y A ∧ T ⊆ Set.range y) ∧
    ∀ (m : ℕ) (y : Fin m → E) (A : Subalgebra k E), SignTypeCondition_2 τ δ y A → ∃ (Δ : MvPolynomial (Fin p) k) (A' : Subalgebra k E),
      Δ ≠ 0 ∧ SignTypeCondition_2 τ δ (Fin.cons (aeval τ Δ)⁻¹ y : Fin (m + 1) → E) A' ∧ T ⊆ A'

def DerivationIsHomogeneousCondition : Prop := ∀ (N n a b e d : ℕ) (k A L J : Type) [CommRing k] [CommRing A] [Field L] [Algebra k L]
  [Fintype J] (φ : A →+* L) (G : J → AddSubmonoidSubmoduleCarrier N A) (γ : singleIdentityLeD N n a A) (l : Fin N) (S : Fin n → Fin N) (x : Fin N → L)
  (D : Fin n → Derivation k L L), (∀ j, (G j).IsHomogeneous d) → IsHomogeneousEvalCondition n a b e (gen G) γ → subringInProof_3 (gen G) φ x →
  x l = 1 → (∀ i c, D i (φ c) = 0) → (∀ i j, D i (x (S j)) = if i = j then 1 else 0) → eval₂ φ x (gam γ l S) ≠ 0 ∧
    (∀ D' : Derivation k L L, (∀ c, D' (φ c) = 0) → (∀ j, D' (x (S j)) = 0) → ∀ i, D' (x i) = 0) ∧
    ∀ l' S', x l' ≠ 0 → eval₂ φ ((x l')⁻¹ • x) (gam γ l' S') * x l' ^ b =
      eval₂ φ x (gam γ l S) * (Matrix.of fun i j => D i (x (S' j) / x l')).det ^ a

def IsLocalRingIsHomogeneousCondition : Prop := ∀ (N n a b e d : ℕ) (A O J : Type) [CommRing A] [CommRing O] [IsLocalRing O] [Fintype J]
  (φ : A →+* O) (G : J → AddSubmonoidSubmoduleCarrier N A) (γ : singleIdentityLeD N n a A) (l : Fin N) (x : Fin N → O), (∀ j, (G j).IsHomogeneous d) →
  IsHomogeneousEvalCondition n a b e (gen G) γ → x l = 1 → (∀ j, eval₂ φ x (G j) = 0) →
    ∃ (S : Fin n → Fin N) (ι : Fin (N - (n + 1)) → J) (κ : Fin (N - (n + 1)) → Fin N), IsUnit (eval₂ φ x (gam γ l S)) ∧
      IsUnit (eval₂ φ x (adjugateEqPerm G ι κ)) ∧ ∀ i, i ∈ Set.range κ ↔ i ≠ l ∧ i ∉ Set.range S

def CharZeroIsDomainCondition : Prop := ∀ (k B : Type) [Field k] [CharZero k] [CommRing B] [IsDomain B] [Algebra k B]
  [Algebra.Smooth k B],
  IsIntegrallyClosed B

def IsDomainIsNoetherianRingCondition : Prop := ∀ (B K : Type) [CommRing B] [IsDomain B] [IsNoetherianRing B] [IsIntegrallyClosed B] [Field K]
  [Algebra B K] [IsFractionRing B K] (q : K), (∀ O : ValuationSubring K, IsDiscreteValuationRing O →
    (∀ z, z ∈ O ↔ ∃ u v : B, O.valuation (algebraMap B K v) = 1 ∧ z * algebraMap B K v = algebraMap B K u) → q ∈ O) →
      q ∈ (algebraMap B K).range

def subalgebraInProof_72 (E : Type) {L : Type} [Field E] [Field L] [Algebra E L] {N : ℕ} (z : Fin N → L) (b : Fin N) :
    Subalgebra E L := Algebra.adjoin E (Set.range fun i => z i / z b)

def FilterCondition {E L J : Type} [Field E] [Field L] [Algebra E L] {N : ℕ} (G : J → AddSubmonoidSubmoduleCarrier N E) (z : Fin N → L) : Prop :=
  z ≠ 0 ∧ ∀ (f : AddSubmonoidSubmoduleCarrier N E) (k : ℕ), f.IsHomogeneous k → (IsSaturated (gen G) f ↔ aeval z f = 0)

def IsHomogeneousFilterCondition : Prop := ∀ (N c d : ℕ) (E L J : Type) [Field E] [Field L] [Algebra E L] [Fintype J] (G : J → AddSubmonoidSubmoduleCarrier N E)
  (z : Fin N → L) (b : Fin N), (∀ j, (G j).IsHomogeneous d) → SubringGenCondition_2 c G → FilterCondition G z → z b ≠ 0 →
    Algebra.Smooth E (subalgebraInProof_72 E z b)

def CharZeroTrdegCondition_3 : Prop := ∀ (N n : ℕ) (E L : Type) [Field E] [CharZero E] [Field L] [Algebra E L] (z : Fin (N + 1) → L),
  Algebra.trdeg E L = n → (∀ b, z b ≠ 0 ∧ IsFractionRing (subalgebraInProof_72 E z b) L ∧ Algebra.Smooth E (subalgebraInProof_72 E z b)) →
    ∃ (d q : ℕ) (G : Fin q → AddSubmonoidSubmoduleCarrier (N + 1) E), IsHomogeneousGenCondition n d 0 0 G ∧ FilterCondition G z

def CharZeroIntermediateFieldCondition_19 : Prop := ∀ (N r : ℕ) (E L : Type) [Field E] [CharZero E] [Field L] [Algebra E L] (x : Fin r → Fin N → L),
  (⊤ : IntermediateField E L).FG → (∀ i, x i ≠ 0) → ∃ (N' : ℕ) (z : Fin (N' + 1) → L), ∀ b, z b ≠ 0 ∧
    IsFractionRing (subalgebraInProof_72 E z b) L ∧ Algebra.Smooth E (subalgebraInProof_72 E z b) ∧
      ∀ i, ∃ l, x i l ≠ 0 ∧ ∀ j, x i j / x i l ∈ subalgebraInProof_72 E z b

def CardFilterCardCondition : Prop := ∀ (N c : ℕ) (A E J : Type) [CommRing A] [IsDomain A] [Field E] [Fintype J] (ι : A →+* E)
  (G : J → AddSubmonoidSubmoduleCarrier N A) (f : AddSubmonoidSubmoduleCarrier N A), Function.Injective ι → SubringGenCondition_2 c G → IsSaturated (gen (toAffinePoint ι G)) (map ι f) →
    ∀ (k : Type) [Field k] (φ : A →+* k) x, subringInProof_3 (gen G) φ x → eval₂ φ x f = 0

structure DerivationPropsData {σ : DepTauCardDepData} {k E L J' : Type} [Field k] [Field E] [Field L] [Algebra k L] [Algebra E L] {a p : ℕ}
    (b : ℕ) (G' : J' → AddSubmonoidSubmoduleCarrier σ.N' E) (P : GenData σ E) (γ : singleIdentityLeD σ.N σ.n a E) (l : Fin σ.N) (S : Fin σ.n → Fin σ.N)
    (x : Fin σ.r → Fin σ.N → L) (D : Fin p ⊕ Fin σ.r × Fin σ.n → Derivation k L L) (ω : L) (z : Fin σ.N' → L) :
    Prop where
  evalEqZero_3 : IsHomogeneousGenCondition (σ.r * σ.n) σ.d' 0 0 G'
  specIdentity : FilterCondition G' z
  top : IntermediateField.adjoin E {w | ∃ i j, w = z i / z j} = ⊤
  pos : 0 < σ.e
  hom : ∀ β, (P.h β).IsHomogeneous σ.e ∧ (P.u β).IsHomogeneous σ.e ∧
    ∀ i, P.ψ β i (σ.l β i) = P.h β ∧ ∀ j, (P.ψ β i j).IsHomogeneous σ.e
  cover : ∀ (K : Type) [Field K] (φ : E →+* K) w, subringInProof_3 (gen G') φ w → ∃ β, eval₂ φ w (P.h β) ≠ 0
  val : ∀ β, aeval z (P.h β) ≠ 0 ∧ (∀ i, P.mvPolynomialEqAeval (algebraMap E L) β z i = (x i (σ.l β i))⁻¹ • x i) ∧
    aeval z (P.u β) / aeval z (P.h β) * (Matrix.of fun u v : Fin σ.r × Fin σ.n =>
      D (.inr u) (P.mvPolynomialEqAeval (algebraMap E L) β z v.1 (σ.S β v.1 v.2))).det = ω ∧
    (aeval z (P.u β) / aeval z (P.h β)) ^ a * ∏ i, aeval (P.mvPolynomialEqAeval (algebraMap E L) β z i) (gam γ (σ.l β i) (σ.S β i)) =
      ω ^ a * ∏ i, aeval (x i) (gam γ l S) / x i (σ.l β i) ^ b

def DerivationSubalgebraCondition_2 (Q : ∀ (k E L J : Type) [Field k] [Algebra k ℂ] [Field E] [Field L] [Algebra k E] [Algebra k L] [Algebra E L]
    (N n _d a _b r m p _κ : ℕ) (_ : Fin p → E) (_ : Fin m → E) (_ : J → AddSubmonoidSubmoduleCarrier N E) (_ : singleIdentityLeD N n a E) (_ : Fin N)
    (_ : Fin n → Fin N) (_ : Fin r → Fin N → L) (_ : Fin p ⊕ Fin r × Fin n → Derivation k L L) (_ : L), Prop) : Prop :=
  ∀ (k E L J : Type) [Field k] [Algebra k ℂ] [Field E] [Field L] [Algebra k E] [Algebra k L] [Algebra E L]
    [IsScalarTower k E L] [Fintype J] (N n d a b e r m p κ : ℕ) (τ : Fin p → E) (δ : Fin p → Derivation k E E)
    (y : Fin m → E) (A : Subalgebra k E) (G : J → AddSubmonoidSubmoduleCarrier N E) (G₀ : J → AddSubmonoidSubmoduleCarrier N A) (γ : singleIdentityLeD N n a E) (γ₀ : singleIdentityLeD N n a A) l S
    (x : Fin r → Fin N → L) D ω, 0 < a → ElimInrCondition τ δ → SignTypeCondition_2 τ δ y A → toAffinePoint (A.val : A →+* E) G₀ = G →
    (∀ l S, map (A.val : A →+* E) (γ₀ l S) = γ l S) → (∀ j, (G j).IsHomogeneous d) → IsHomogeneousEvalCondition n a b e (gen G₀) γ₀ →
    DerivationIntermediateFieldPropsData b κ τ y G γ l S x D ω → Q k E L J N n d a b r m p κ τ y G γ l S x D ω

def ProjectiveVarietiesCondition_31 : Prop := DerivationSubalgebraCondition_2 fun _ E L _ _ _ _ _ _ _ _ N n d _ b r _ _ _ _ _ _ γ l₀ S₀ x D ω =>
  ∃ (N' d' q e q' : ℕ) (l : _) (S : _) (G' : Fin q' → AddSubmonoidSubmoduleCarrier N' E) (P : GenData ⟨N, n, d, N', d', r, q, e, l, S⟩ E)
    (z : Fin N' → L), DerivationPropsData b G' P γ l₀ S₀ x D ω z

def AddSubmonoidCondition_5 (Q : ∀ (k A J J' : Type) [Field k] [Algebra k ℂ] [CommRing A] [Algebra k A] (σ : DepTauCardDepData) (m p _κ : ℕ)
    (_ : Fin p → A) (_ : Fin m → A) (_ : J → AddSubmonoidSubmoduleCarrier σ.N A) (_ : J' → AddSubmonoidSubmoduleCarrier σ.N' A) (_ : GenData σ A), Prop) : Prop :=
  DerivationSubalgebraCondition_2 fun k E L J _ _ _ _ _ _ _ N n d _ b r m p κ τ y G γ l₀ S₀ x D ω =>
    ∀ (N' d' q e q' : ℕ) (l : _) (S : _) (G' : Fin q' → AddSubmonoidSubmoduleCarrier N' E) (P : GenData ⟨N, n, d, N', d', r, q, e, l, S⟩ E)
      (z : Fin N' → L), DerivationPropsData b G' P γ l₀ S₀ x D ω z → ∃ T : Set E, T.Finite ∧ ∀ (A : Subalgebra k E)
      (τ₁ : Fin p → A) (y₁ : Fin m → A) (G₁ : J → AddSubmonoidSubmoduleCarrier N A) (hScIdentity : Fin q' → AddSubmonoidSubmoduleCarrier N' A)
      (P₁ : GenData ⟨N, n, d, N', d', r, q, e, l, S⟩ A), A.FG → T ⊆ A → (∀ i, (τ₁ i : E) = τ i) → (∀ i, (y₁ i : E) = y i) →
      toAffinePoint (A.val : A →+* E) G₁ = G → toAffinePoint (A.val : A →+* E) hScIdentity = G' → P₁.toAffinePoint (A.val : A →+* E) = P →
        Q k A J (Fin q') _ m p κ τ₁ y₁ G₁ hScIdentity P₁

section Props
variable (k : Type) {A J J' : Type} [Field k] [Algebra k ℂ] [CommRing A] [Algebra k A] {σ : DepTauCardDepData} {m p : ℕ}

def SubringGenCondition_5 (G' : J' → AddSubmonoidSubmoduleCarrier σ.N' A) (P : GenData σ A) : Prop := ∀ φ : A →ₐ[k] ℂ, ∃ x β w, subringInProof_3 (gen G') (φ : A →+* ℂ) x ∧
  (∀ a, w a ∈ tangent (gen G') (φ : A →+* ℂ) x) ∧ P.natDegreeIdentity (φ : A →+* ℂ) β x w ≠ 0

def SubringGenCondition_4 (y : Fin m → A) (G : J → AddSubmonoidSubmoduleCarrier σ.N A) (G' : J' → AddSubmonoidSubmoduleCarrier σ.N' A) (P : GenData σ A) : Prop := ∃ (B : ℝ) (c : ℕ),
  ∀ (φ : A →ₐ[k] ℂ) (R : ℝ), 1 ≤ R → (∀ i, ‖φ (y i)‖ ≤ R) → ∀ x, subringInProof_3 (gen G') (φ : A →+* ℂ) x → ∀ β,
    eval₂ (φ : A →+* ℂ) x (P.h β) ≠ 0 → ∀ w : Fin σ.r → Fin (σ.n + 1) → Fin σ.N → ℂ,
      (∀ i, (∀ a, w i a ∈ tangent (gen G) (φ : A →+* ℂ) (P.mvPolynomialEqAeval (φ : A →+* ℂ) β x i)) ∧ ∀ S : Fin (σ.n + 1) → Fin σ.N,
        ‖(Matrix.of fun a b => w i a (S b)).det‖ ≤ ‖P.mvPolynomialEqAeval (φ : A →+* ℂ) β x i‖ ^ (σ.n + 1)) →
      ‖eval₂ (φ : A →+* ℂ) x (P.u β) / eval₂ (φ : A →+* ℂ) x (P.h β) *
        ∏ i, (Matrix.of fun a b => w i a ((Fin.cons (σ.l β i) (σ.S β i) : Fin (σ.n + 1) → _) b)).det‖ ≤ B * R ^ c

variable {k} in
def IsOpenDifferentiableOnCondition (τ : Fin p → A) (U : Set (Fin p → ℂ)) (Φ : (Fin p → ℂ) → A →ₐ[k] ℂ) : Prop :=
  IsOpen U ∧ (∀ a, AnalyticOnNhd ℂ (fun w => Φ w a) U) ∧ ∀ w ∈ U, ∀ i, Φ w (τ i) = w i

def NNRealMeasurableSetCondition (κ : ℕ) (τ : Fin p → A) (y : Fin m → A) (G' : J' → AddSubmonoidSubmoduleCarrier σ.N' A) (P : GenData σ A) : Prop := ∃ B : NNReal,
  ∀ (U : Set (Fin p → ℂ)) (Φ : (Fin p → ℂ) → A →ₐ[k] ℂ) (D : ℕ → Set ((Fin p → ℂ) × (Fin σ.r × Fin σ.n → ℂ)))
    (x : ℕ → (Fin p → ℂ) × (Fin σ.r × Fin σ.n → ℂ) → Fin σ.N' → ℂ) (β : ℕ → Fin σ.q), IsOpenDifferentiableOnCondition τ U Φ →
    (∀ i, MeasurableSet (D i) ∧ ∀ z ∈ D i, z.1 ∈ U ∧ AnalyticAt ℂ (x i) z ∧
      eval₂ (Φ z.1 : A →+* ℂ) (x i z) (P.h (β i)) ≠ 0 ∧ (∀ᶠ z' in 𝓝 z, subringInProof_3 (gen G') (Φ z'.1 : A →+* ℂ) (x i z')) ∧
      ∀ i', ∀ z' ∈ D i', ∀ t : ℂ, z'.1 = z.1 → x i' z' = t • x i z → i' = i ∧ z' = z) →
    ∑' i, ∫⁻ z in D i, ‖P.natDegreeIdentity (Φ z.1 : A →+* ℂ) (β i) (x i z) fun a => fderiv ℂ (x i) z (0, Pi.single a 1)‖ₑ ^ 2 *
      ENNReal.ofReal ((1 + ∑ j, ‖Φ z.1 (y j)‖ ^ 2) ^ κ) ≤ B

end Props

def ProjectiveVarietiesCondition_37 : Prop := AddSubmonoidCondition_5 fun _ _ _ _ _ _ _ _ σ _ _ _ _ _ G G' P => IsHomogeneousGenCondition (σ.r * σ.n) σ.d' 0 0 G' ∧ IsHomogeneousPtsSubringGenData G G' P

def ProjectiveVarietiesCondition_29 : Prop := AddSubmonoidCondition_5 fun k _ _ _ _ _ _ _ _ _ _ _ _ _ _ G' P => SubringGenCondition_5 k G' P

def ProjectiveVarietiesCondition_26 : Prop := AddSubmonoidCondition_5 fun k _ _ _ _ _ _ _ _ _ _ _ _ y G G' P => SubringGenCondition_4 k y G G' P

def ProjectiveVarietiesCondition_38 : Prop := AddSubmonoidCondition_5 fun k _ _ _ _ _ _ _ _ _ _ κ τ y _ G' P => NNRealMeasurableSetCondition k κ τ y G' P

def primeAlgebraicNumbers : Prop := ∀ (k L ι : Type) [Field k] [Field L] [Algebra k L] [Fintype ι] (S : Finset L) (T : ι → Finset L),
  (∀ O : ValuationSubring L, Over k O → (S : Set L) ⊆ O → ∃ i, (T i : Set L) ⊆ O) →
  ∃ (c : Finset k) (e : ℕ) (h : Finset L), ∀ (B : Subalgebra k L) (K : Type) [Field K] (φ : B →+* K)
    (v : AbsoluteValue K ℝ) (R : ℝ), (h : Set L) ⊆ B → 1 ≤ R → (∀ x ∈ c, v (φ (algebraMap k B x)) ≤ R) →
    (∀ x : B, (x : L) ∈ S → v (φ x) ≤ R) → (∃ i, ∀ x : B, (x : L) ∈ T i → v (φ x) ≤ e * R ^ e) ∧
      (IsNonarchimedean v → ∃ i, ∀ x : B, (x : L) ∈ T i → v (φ x) ≤ R ^ e)

def MeasurableSetAnalyticAtCondition : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (D : ℕ → Set (ι → ℂ)) (u : ℕ → (ι → ℂ) → ι → ℂ)
  (V : Set (ι → ℂ)) (m : ℕ), (∀ i, MeasurableSet (D i) ∧ ∀ z ∈ D i, AnalyticAt ℂ (u i) z ∧ u i z ∈ V) →
  (∀ w, {q : ℕ × (ι → ℂ) | q.2 ∈ D q.1 ∧ u q.1 q.2 = w}.encard ≤ m) →
    ∑' i, ∫⁻ z in D i, ‖(Matrix.of fun a b => fderiv ℂ (u i) z (Pi.single a 1) b).det‖ₑ ^ 2 ≤ m * volume V

def CompletionCondition : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (u : (ι → ℂ) → ι → ℂ) (Δ : MvPolynomial ι ℂ), Δ ≠ 0 →
  volume {z | AnalyticAt ℂ u z ∧ (Matrix.of fun a b => fderiv ℂ u z (Pi.single a 1) b).det ≠ 0 ∧ eval (u z) Δ = 0} = 0

def SubalgebraIsFractionRingCondition_6 : Prop := ∀ (k L ι : Type) [Field k] [Algebra k ℂ] [Field L] [Algebra k L] [Fintype ι] [DecidableEq ι]
  (B : Subalgebra k L) [IsFractionRing B L] (z : ι → B) (D : ι → Derivation k L L) (g : B), B.FG →
  IsTranscendenceBasis k (fun i => (z i : L)) → (∀ a b, D a (z b) = if a = b then 1 else 0) → RegularImpl D (g : L) →
  g ≠ 0 → ∃ (Δ : MvPolynomial ι k) (q m : ℕ) (u : Fin q → ι → B) (a : Fin q → B) (R : ℝ), Δ ≠ 0 ∧
    (∀ h (w : ι → ℂ), {φ : B →ₐ[k] ℂ | φ (aeval z Δ) ≠ 0 ∧ ∀ i, φ (u h i) / φ (aeval z Δ) = w i}.encard ≤ m) ∧
    ∀ φ : B →ₐ[k] ℂ, φ (aeval z Δ) ≠ 0 →
      (∃ h, ‖φ (a h) / φ (aeval z Δ)‖ ≤ R ∧ ∀ i, ‖φ (u h i) / φ (aeval z Δ)‖ ≤ R) ∧
      ∀ (h) (v : ι → B →ₗ[k] ℂ), (∀ i x x', v i (x * x') = φ x * v i x' + φ x' * v i x) →
        φ g * (Matrix.of fun i j => v i (z j)).det = φ (a h) / φ (aeval z Δ) * (Matrix.of fun i j =>
          (v i (u h j) * φ (aeval z Δ) - φ (u h j) * v i (aeval z Δ)) / φ (aeval z Δ) ^ 2).det

def SubalgebraIsFractionRingCondition_4 : Prop := ∀ (k L ι : Type) [Field k] [Algebra k ℂ] [Field L] [Algebra k L] [Fintype ι] [DecidableEq ι]
  (B : Subalgebra k L) [IsFractionRing B L] (z : ι → B) (D : ι → Derivation k L L) (g : B), B.FG →
  IsTranscendenceBasis k (fun i => (z i : L)) → (∀ a b, D a (z b) = if a = b then 1 else 0) → RegularImpl D (g : L) →
  ∃ C : NNReal, ∀ (V : ℕ → Set (ι → ℂ)) (Θ : ℕ → (ι → ℂ) → B →ₐ[k] ℂ),
    (∀ i, MeasurableSet (V i) ∧ ∀ w ∈ V i, (∀ᶠ w' in 𝓝 w, ∀ x, AnalyticAt ℂ (fun w'' => Θ i w'' x) w') ∧
      ∀ i', ∀ w' ∈ V i', Θ i' w' = Θ i w → i' = i ∧ w' = w) →
    ∑' i, ∫⁻ w in V i, ‖Θ i w g *
      (Matrix.of fun a b => fderiv ℂ (fun w' => Θ i w' (z b)) w (Pi.single a 1)).det‖ₑ ^ 2 ≤ C

end ProjectiveVarieties
