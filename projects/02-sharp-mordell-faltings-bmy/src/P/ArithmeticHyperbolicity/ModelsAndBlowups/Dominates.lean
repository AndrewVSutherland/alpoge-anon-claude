import P.ArithmeticHyperbolicity.HyperbolicCones.Chain
import P.BombieriLangHeights.GeneralTypeModels.IdealCondition
import R.BlowupsOfSchemes.BlowupSequences.SequenceOfBlowups

noncomputable section

open MvPolynomial Arithmetic.V.SchemeSetting Filter CategoryTheory AlgebraicGeometry

namespace Arithmetic.Hyperbolic

def HyperbolicFinite : Prop := ∀ (k : Type) [Field k] [NumberField k] [Algebra k ℂ] (N : ℕ)
  (G : Set (MvPolynomial (Fin N) k)), (∀ g ∈ G, ∃ e, g.IsHomogeneous e) →
  (∀ f : ℂ → Fin N → ℂ, Differentiable ℂ f → (∀ z, f z ≠ 0 ∧ ∀ g ∈ G, aeval (f z) g = 0) →
    ∀ z w i j, f z i * f w j = f z j * f w i) →
  ∀ (F : Type) [Field F] [NumberField F] [Algebra k F],
    {x : Projectivization F (Fin N → F) | ∀ g ∈ G, aeval x.rep g = 0}.Finite

def HasTrdegFunctionFieldCondition : Prop := ∀ (k : Type) [Field k] [Algebra k ℂ] (V : ProjVariety k) (n : ℕ), 0 < n →
  HasTrdeg k V.functionFieldInProof n → NoEntireCurve {y : Space (V.M + 1) | V.IsPointInProof y} →
    HasTrdegPluriFormCondition k V.functionFieldInProof n

def ModelMvPolynomialCondition : Prop := ∀ (k : Type) [Field k] [Algebra k ℂ] (V : ProjVariety k) (n e : ℕ)
  (G : MvPolynomial (Fin (V.M + 1)) k), 0 < n → HasTrdeg k V.functionFieldInProof n → G.IsHomogeneous e → G ∉ V.ideal →
    HyperbolicModulo {y : Space (V.M + 1) | V.IsPointInProof y} {y | aeval y G = 0} →
      HasTrdegPluriFormCondition k V.functionFieldInProof n

def ProjectivizationInfiniteCondition : Prop := ∀ (F : Type) [Field F] (M : ℕ) (P : Set (Projectivization F (Fin (M + 1) → F))), P.Infinite →
  ∃ (V : ProjVariety F) (h : V.M = M) (n : ℕ) (Q : Set (Projectivization F (Fin (M + 1) → F))), 0 < n ∧
    HasTrdeg F V.functionFieldInProof n ∧ Q ⊆ P ∧ ∀ (g : MvPolynomial (Fin (M + 1)) F) (e : ℕ), g.IsHomogeneous e →
      ((∀ x ∈ Q, aeval x.rep g = 0) ↔ rename (Fin.cast (congrArg (· + 1) h.symm)) g ∈ V.ideal) ∧
        ({x ∈ Q | aeval x.rep g = 0}.Infinite → ∀ x ∈ Q, aeval x.rep g = 0) ∧ Q.Infinite

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ}

def SpecCommRingCatCondition (Y : Model k K) {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of k)) : Prop :=
  ∃ (ι : ∀ b, Spec (CommRingCat.of (Y.chartImpl b)) ⟶ X) (η : Spec (CommRingCat.of K) ⟶ X),
    (∀ b, IsOpenImmersion (ι b) ∧ ι b ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k (Y.chartImpl b))) ∧
      Spec.map (CommRingCat.ofHom (Y.chartImpl b).val.toRingHom) ≫ ι b = η) ∧
    (∀ x : X, ∃ b q, (ι b).base q = x) ∧
    ∀ b c (q : PrimeSpectrum (Y.chartImpl b)), (∃ q', (ι c).base q' = (ι b).base q) ↔
      (⟨Y.x c / Y.x b, Algebra.subset_adjoin ⟨c, rfl⟩⟩ : Y.chartImpl b) ∉ q.asIdeal

def ModelSchemeCondition : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (Y : Model k K),
  ∃ (X : Scheme.{0}) (f : X ⟶ Spec (CommRingCat.of k)), SpecCommRingCatCondition Y f

def ModelIdealCondition_4 : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (Y : Model k K)
  (J : ∀ b, Ideal (Y.chartImpl b)), (∀ b c (a : Y.chartImpl b), a ∈ J b → ∃ (e : ℕ) (a' : Y.chartImpl c), a' ∈ J c ∧
    (a' : K) = a * (Y.x b / Y.x c) ^ e) → ∃ (R e : ℕ) (g : Fin R → K) (a : ∀ b, Fin R → Y.chartImpl b),
      ∀ b, (∀ l, (a b l : K) = g l / Y.x b ^ e) ∧ J b = Ideal.span (Set.range (a b))

def ModelSchemeCondition_2 : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (Y : Model k K) (X X' : Scheme.{0})
  (f : X ⟶ Spec (CommRingCat.of k)) (π : X' ⟶ X) (J : X.IdealSheafData), SpecCommRingCatCondition Y f → FunctorialResolution.IsBlowupAlongIdealSheaf π J →
    Nonempty X' → ∃ Y' : Model k K, SpecCommRingCatCondition Y' (π ≫ f)

def SmoothModelInProof : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K], Nonempty (Model k K) →
  ∃ Y : Model k K, ∀ b, Algebra.Smooth k (Y.chartImpl b)

def MvPolynomialIsHomogeneousCondition_18 [Algebra k ℂ] {N : ℕ} (x : Fin N → K) (S : Set (Space N)) : Prop := ∀ y, y ∈ S ↔ y ≠ 0 ∧
  ∀ (G : MvPolynomial (Fin N) k) (e : ℕ), G.IsHomogeneous e → aeval x G = 0 → aeval y G = 0

def ModelHasTrdegCondition : Prop := ∀ (k K : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] (n : ℕ) (Y : Model k K),
  HasTrdeg k K n → (∀ b, Algebra.Smooth k (Y.chartImpl b)) → ∃ C : Cone (Y.M + 1) n, MvPolynomialIsHomogeneousCondition_18 (k := k) Y.x C.pts

def BirationalImpl : Prop := ∀ (k : Type) [Field k] [Algebra k ℂ] (V : ProjVariety k) (Y : Model k V.functionFieldInProof)
  (S : Set (Space (Y.M + 1))) (G : MvPolynomial (Fin (V.M + 1)) k) (g : ℕ), MvPolynomialIsHomogeneousCondition_18 (k := k) Y.x S →
  G.IsHomogeneous g → G ∉ V.ideal → IsClosedInsertCondition {y : Space (V.M + 1) | V.IsPointInProof y} ∧
  ∃ (e e' : ℕ) (a : Fin (V.M + 1) → MvPolynomial (Fin (Y.M + 1)) k) (b : Fin (Y.M + 1) → MvPolynomial (Fin (V.M + 1)) k)
    (h : MvPolynomial (Fin (Y.M + 1)) k), 0 < e ∧ (∀ i, (b i).IsHomogeneous e) ∧ (∀ i, (a i).IsHomogeneous e') ∧
      aeval Y.x (h * aeval a G) ≠ 0 ∧ ∀ y ∈ S,
      (fun i => aeval y (a i)) ∈ insert 0 {y : Space (V.M + 1) | V.IsPointInProof y} ∧
        ∀ l, aeval (fun i => aeval y (a i)) (b l) = aeval y h * y l

variable (k) in
def DominatesImpl {κ : Type} (g : κ → K) (f : K) : Prop :=
  ∀ O : ValuationSubring K, (∀ a : k, algebraMap k K a ∈ O) → ∃ j, O.valuation f ≤ O.valuation (g j)

variable (k) in
def WittVectorMvPolynomialCondition {N : ℕ} (x : Fin N → K) (ξ : Fin n → K) (E j : ℕ) (s : K) : Prop :=
  ∀ b, DominatesImpl k (fun i => (Fin.cons 1 ξ : Fin (n + 1) → K) i ^ j) (s * x b ^ E)

def consInProof {N : ℕ} (x : Fin N → K) (D : Fin n → Derivation k K K) : Fin (n + 1) → Fin N → K :=
  Fin.cons x fun j i => D j (x i)

def IsTranscendenceBasisConjIdentity {N : ℕ} (x : Fin N → K) (ξ : Fin n → K) (D : Fin n → Derivation k K K)
    (l : Fin (n + 1) → Fin N → (Fin (n + 1) → Fin N) → k) (ζ : K) : Prop :=
  IsTranscendenceBasis k ξ ∧ (∀ i j, D j (ξ i) = if i = j then 1 else 0) ∧ ζ ≠ 0 ∧
    (∀ i, conjIdentity (fun a α => algebraMap k K (l i a α)) x (consInProof x D) = (Fin.cons 1 ξ : Fin (n + 1) → K) i * ζ) ∧
      ∀ a α, DominatesImpl k (fun i => (Fin.cons 1 ξ : Fin (n + 1) → K) i * ζ) (x a * adjugateEqPerm (consInProof x D) α)

def CharZeroHasTrdegCondition : Prop := ∀ (k K ι : Type) [Field k] [CharZero k] [Field K] [Algebra k K] [Fintype ι] (n : ℕ)
  (z : ι → K) (a : ι), HasTrdeg k K n → z a ≠ 0 → IntermediateField.adjoin k (Set.range fun i => z i / z a) = ⊤ →
  ∃ ζ : Fin (n + 1) → K, (∀ i, ζ i ∈ Submodule.span k (Set.range z)) ∧ ζ 0 ≠ 0 ∧
    IsTranscendenceBasis k (fun i : Fin n => ζ i.succ / ζ 0) ∧ ∀ i, DominatesImpl k ζ (z i)

def CharZeroModelCondition_22 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (n : ℕ) (Y : Model k K),
  HasTrdeg k K n → ∃ (ξ : Fin n → K) (D : Fin n → Derivation k K K) (l : _) (ζ : K), IsTranscendenceBasisConjIdentity Y.x ξ D l ζ

def CharZeroModelCondition_9 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (n : ℕ)
  (Y : Model k K) (ξ : Fin n → K) (D : Fin n → Derivation k K K) (l : _) (ζ : K), IsTranscendenceBasisConjIdentity Y.x ξ D l ζ →
    ∀ (m j : ℕ) (s : K), j < m → s ≠ 0 → WittVectorMvPolynomialCondition k Y.x ξ ((n + 2) * m) j s → HasTrdegPluriFormCondition k K n

def CharZeroModelCondition_4 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (n : ℕ) (Y : Model k K)
  (ξ : Fin n → K), 0 < n → IsTranscendenceBasis k ξ → (∀ E, ∃ j s, s ≠ 0 ∧ WittVectorMvPolynomialCondition k Y.x ξ E j s) ∧
    ∃ C : ℕ, ∀ (E j i r : ℕ) (s : Fin r → K), (∀ t, WittVectorMvPolynomialCondition k Y.x ξ E j t → t = 0) → LinearIndependent k s →
      (∀ a, WittVectorMvPolynomialCondition k Y.x ξ E (j + i) (s a)) → r ≤ C * i * (j + i + 1) ^ (n - 1)

def subalgebraMetric (ξ : Fin n → K) (t : K) (S : Polynomial (MvPolynomial (Fin n) k)) : K :=
  S.eval₂ (aeval ξ : MvPolynomial (Fin n) k →ₐ[k] K).toRingHom t

def AlgebraicIndependentDominates : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (n j : ℕ) (ξ : Fin n → K) (w : K),
  AlgebraicIndependent k ξ → (DominatesImpl k (fun i => (Fin.cons 1 ξ : Fin (n + 1) → K) i ^ j) w ↔
    ∃ Q : Polynomial (MvPolynomial (Fin n) k), Q.Monic ∧ Irreducible Q ∧ subalgebraMetric ξ w Q = 0 ∧
      ∀ r, (Q.coeff r).totalDegree ≤ j * (Q.natDegree - r))

def polynomialMvPolynomial_8 [Algebra k ℂ] (S : Polynomial (MvPolynomial (Fin n) k)) : Polynomial (MvPolynomial (Fin n) ℂ) :=
  S.map (MvPolynomial.map (algebraMap k ℂ))

def AlgebraMapPolynomialCondition [Algebra k ℂ] (ξ : Fin n → K) (t : K) (Δ : MvPolynomial (Fin n) k) (Z : UniformlyEncardCondition n) : Prop :=
  Z.metricStrictBound = map (algebraMap k ℂ) Δ ∧ (∃ P : Polynomial (MvPolynomial (Fin n) k), Z.eqn = polynomialMvPolynomial_8 P ∧
    (∃ a b, a * P + b * P.derivative = Polynomial.C Δ) ∧ ∀ S, subalgebraMetric ξ t S = 0 ↔ P ∣ S) ∧
      ∀ s : K, ∃ (S : Polynomial (MvPolynomial (Fin n) k)) (h : MvPolynomial (Fin n) k), h ≠ 0 ∧
        s * aeval ξ h = subalgebraMetric ξ t S

def SubmonoidCondition_3 : Prop := ∀ (k K ι : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] [Finite ι] (n : ℕ)
  (ξ : Fin n → K) (u : ι → K), Nonempty (Model k K) → IsTranscendenceBasis k ξ →
    ∃ (t : K) (Δ : MvPolynomial (Fin n) k) (Z : UniformlyEncardCondition n), AlgebraMapPolynomialCondition ξ t Δ Z ∧
      ∀ i, ∃ S : Polynomial (MvPolynomial (Fin n) k), subalgebraMetric ξ t S = aeval ξ Δ * u i

def MvPolynomialDerivationCondition : Prop := ∀ (k K : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] (n : ℕ) (ξ : Fin n → K)
  (t : K) (Δ : MvPolynomial (Fin n) k) (Z : UniformlyEncardCondition n) (D : Derivation k K K) (j : Fin n) (s : K)
  (S S' : Polynomial (MvPolynomial (Fin n) k)), AlgebraMapPolynomialCondition ξ t Δ Z → (∀ i, D (ξ i) = if i = j then 1 else 0) →
    subalgebraMetric ξ t S = aeval ξ Δ * s → subalgebraMetric ξ t S' = aeval ξ Δ * D s → ∀ U τ, Z.IsOpenDifferentiableOnCondition U τ → ∀ y ∈ U,
      fderiv ℂ (fun z => derivationInProof_2 (polynomialMvPolynomial_8 S) (z, τ z) / eval z Z.metricStrictBound) y (tendstoGtAtTop_3 j) =
        derivationInProof_2 (polynomialMvPolynomial_8 S') (y, τ y) / eval y Z.metricStrictBound

def MvPolynomialPolynomialCondition_2 : Prop := ∀ (k K κ : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] [Fintype κ] (n : ℕ)
  (ξ : Fin n → K) (t : K) (Δ : MvPolynomial (Fin n) k) (Z : UniformlyEncardCondition n) (F : Polynomial (MvPolynomial (Fin n) k))
  (G : κ → Polynomial (MvPolynomial (Fin n) k)), AlgebraMapPolynomialCondition ξ t Δ Z →
    DominatesImpl k (fun j => subalgebraMetric ξ t (G j)) (subalgebraMetric ξ t F) →
      ∃ B : ℝ, ∀ p ∈ Z.pts, ‖derivationInProof_2 (polynomialMvPolynomial_8 F) p‖ ^ 2 ≤ B * detIdentity fun j => derivationInProof_2 (polynomialMvPolynomial_8 (G j)) p

def IsDomainFiniteTypeCondition_3 : Prop := ∀ (k A ι : Type) [Field k] [Algebra k ℂ] [CommRing A] [IsDomain A] [Algebra k A]
  [Algebra.FiniteType k A] [Finite ι] (h : A) (a : ι → A) (z : A →ₐ[k] ℂ), h ≠ 0 → ∀ ε > (0 : ℝ),
    ∃ z' : A →ₐ[k] ℂ, z' h ≠ 0 ∧ ∀ i, ‖z' (a i) - z (a i)‖ < ε

def MvPolynomialPolynomialCondition_3 : Prop := ∀ (k K κ ι : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] [Fintype κ]
  [Nonempty κ] [Fintype ι] (n : ℕ) (ξ : Fin n → K) (t : K) (Δ : MvPolynomial (Fin n) k) (Z : UniformlyEncardCondition n) (c : ι → ℂ)
  (F : ι → Polynomial (MvPolynomial (Fin n) k)) (G : κ → Polynomial (MvPolynomial (Fin n) k)) (B : ℝ),
  AlgebraMapPolynomialCondition ξ t Δ Z → LinearIndependent k c → (∀ p ∈ Z.pts, ‖∑ a, c a * derivationInProof_2 (polynomialMvPolynomial_8 (F a)) p‖ ^ 2 ≤
    B * detIdentity fun j => derivationInProof_2 (polynomialMvPolynomial_8 (G j)) p) → ∀ a, DominatesImpl k (fun j => subalgebraMetric ξ t (G j)) (subalgebraMetric ξ t (F a))

def PolynomialMvPolynomialCondition_18 [Algebra k ℂ] {M : ℕ} (x : Fin (M + 1) → K) (ξ : Fin n → K) (t : K) (Δ : MvPolynomial (Fin n) k)
    {C : Cone (M + 1) n} {Z : UniformlyEncardCondition n} (u : ConeNumPolynomialNumData C Z) : Prop := AlgebraMapPolynomialCondition ξ t Δ Z ∧ u.e = 1 ∧
  ∀ i, ∃ S : Polynomial (MvPolynomial (Fin n) k), u.num 0 i = polynomialMvPolynomial_8 S ∧ subalgebraMetric ξ t S = aeval ξ Δ * x i

def ModelPairCondition : Prop := ∀ (k K : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] (n : ℕ) (Y : Model k K)
  (C : Cone (Y.M + 1) n) (ξ : Fin n → K) (D : Fin n → Derivation k K K) (l : _) (ζ : K)
  (h : MvPolynomial (Fin (Y.M + 1)) k), MvPolynomialIsHomogeneousCondition_18 (k := k) Y.x C.pts → IsTranscendenceBasisConjIdentity Y.x ξ D l ζ → aeval Y.x h ≠ 0 →
    ∃ (t : K) (Δ : MvPolynomial (Fin n) k) (Z : UniformlyEncardCondition n) (u : ConeNumPolynomialNumData C Z), PolynomialMvPolynomialCondition_18 Y.x ξ t Δ u ∧
      ∀ p ∈ Z.pts, aeval (u.valuationIdentity_4 p) h ≠ 0

def ModelPairCondition_2 : Prop := ∀ (k K : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] (n : ℕ) (Y : Model k K)
  (C : Cone (Y.M + 1) n) (ξ : Fin n → K) (t : K) (Δ : MvPolynomial (Fin n) k) (Z : UniformlyEncardCondition n) (u : ConeNumPolynomialNumData C Z)
  (m j : ℕ) (s : K) (δ : ℝ), MvPolynomialIsHomogeneousCondition_18 (k := k) Y.x C.pts → PolynomialMvPolynomialCondition_18 Y.x ξ t Δ u → 0 < m → (j : ℝ) ≤ (1 + δ) * m →
    s ≠ 0 → WittVectorMvPolynomialCondition k Y.x ξ ((n + 2) * m) j s →
      ∃ h : MvPolynomial (Fin n) ℂ, h ≠ 0 ∧ ∀ p ∈ Z.pts, eval p.1 h ≠ 0 → C.SpaceAnalyticOnNhdCondition δ (u.valuationIdentity_4 p)

def PrimeCharPCondition : Prop := ∀ (k K : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] (n M : ℕ) (x : Fin (M + 1) → K)
  (C : Cone (M + 1) n) (ξ : Fin n → K) (t : K) (Δ : MvPolynomial (Fin n) k) (Z : UniformlyEncardCondition n) (u : ConeNumPolynomialNumData C Z)
  (E j r : ℕ) (S : Fin r → Polynomial (MvPolynomial (Fin n) ℂ)), PolynomialMvPolynomialCondition_18 x ξ t Δ u → LinearIndependent ℂ S →
  (∀ i, (S i).natDegree < Z.eqn.natDegree ∧ ∃ B : ℝ, ∀ p ∈ Z.pts,
    ‖derivationInProof_2 (S i) p‖ ^ 2 * detIdentity (u.valuationIdentity_4 p) ^ E ≤ B * (1 + detIdentity p.1) ^ j) →
  ∃ s : Fin r → K, LinearIndependent k s ∧ ∀ a, WittVectorMvPolynomialCondition k x ξ E j (s a)

def ModelConeCondition : Prop := ∀ (k K : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] (n : ℕ) (Y : Model k K)
  (C : Cone (Y.M + 1) n) (h : MvPolynomial (Fin (Y.M + 1)) k), 0 < n → HasTrdeg k K n → MvPolynomialIsHomogeneousCondition_18 (k := k) Y.x C.pts →
    aeval Y.x h ≠ 0 → (∀ y ∈ C.pts, aeval y h ≠ 0 → ∃ D, ∀ᶠ x in nhds y, C.DerivCondition x D) →
      HasTrdegPluriFormCondition k K n

end Arithmetic.Hyperbolic
