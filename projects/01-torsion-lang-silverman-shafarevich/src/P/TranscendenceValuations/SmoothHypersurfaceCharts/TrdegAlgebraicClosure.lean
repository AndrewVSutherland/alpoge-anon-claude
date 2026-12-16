import P.ShafarevichVarieties.RegularPluriforms.IsForm

noncomputable section

open MvPolynomial SmoothHypersurfaces Matrix IntermediateField

namespace ProjectiveVarieties.B

section Defs
variable {N p : ℕ} {A L J : Type} [CommRing A] [Field L]

def mvPolynomialInProof_133 (G : J → AddSubmonoidSubmoduleCarrier N A) : MvPolynomial (J × (Fin N →₀ ℕ)) ℤ →+* A :=
  eval₂Hom (Int.castRingHom A) fun u => (G u.1).coeff u.2

def SubtypeCondition (c : ℕ) (O : ValuationSubring L) (G : J → AddSubmonoidSubmoduleCarrier N L) : Prop := ∃ G₀ : J → AddSubmonoidSubmoduleCarrier N O, toAffinePoint O.subtype G₀ = G ∧ ComplexCarrier c G₀

def AdjoinRangeCondition_4 (n : ℕ) {Ω : Type} (R : Type) [Field Ω] [Field R] [Algebra Ω R] (τ : Fin p → Ω) : Prop :=
  ∃ (m : ℕ) (w : Fin m → R) (η : Fin n → R), adjoin Ω (Set.range w) = ⊤ ∧
    ∀ i, IsAlgebraic (Subring.closure (Set.range (algebraMap Ω R ∘ τ) ∪ Set.range η)) (w i)

def ProjectiveVarietiesCondition_8 (n p : ℕ) (Ω R : Type) [Field Ω] [Field R] [Algebra Ω R] : Prop := ∀ (q : ℕ) (τ : Fin q → Ω), AdjoinRangeCondition_4 n R τ → p ≤ q

end Defs

structure MvPolynomialGoodValuationSubringData (N c d : ℕ) (J : Type) where
  t : ℕ
  φ : Fin t → MvPolynomial (J × (Fin N →₀ ℕ)) ℤ
  good : ∀ (L : Type) [Field L] (O : ValuationSubring L) (G : J → AddSubmonoidSubmoduleCarrier N L), (∀ j, (G j).IsHomogeneous d) →
    (SubtypeCondition c O G ↔ (∀ j α, (G j).coeff α ∈ O) ∧ ∃ l, O.valuation (mvPolynomialInProof_133 G (φ l)) = 1)
  arch : ∃ (B : ℝ) (e : ℕ), 0 < B ∧ ∀ (l) (G : J → addSubmonoidInProof N) (R : ℝ), (∀ j, (G j).IsHomogeneous d) → 1 ≤ R →
    (∀ j α, ‖(G j).coeff α‖ ≤ R) → ∀ x ∈ coneImpl G, ‖x‖ = 1 → ∃ (ι : Fin c → J) (κ : Fin c → Fin N),
      ‖mvPolynomialInProof_133 G (φ l)‖ ≤ B * R ^ e * ‖eval x (adjugateEqPerm G ι κ)‖

def ProjectiveVarietiesCondition_10 : Prop := ∀ (N c d : ℕ) (J : Type) [Fintype J], Nonempty (MvPolynomialGoodValuationSubringData N c d J)

def ProjectiveVarietiesCondition_22 : Prop := ∀ (N n d u u' : ℕ) (J : Type) [Fintype J] (e : MvPolynomialGoodValuationSubringData N (N - (n + 1)) d J), ∃ u₁ : ℕ,
  SubalgebraDerivationCondition_5 fun k _ _ _ _ _ p _ A _ _ δ _ => ∀ (N' d' r q e' : ℕ) (l S) (J' : Type) [Fintype J'] θ ϑ ν (G : J → AddSubmonoidSubmoduleCarrier N A) G'
    (P : GenData ⟨N, n, d, N', d', r, q, e', l, S⟩ A), AddSubmonoidIterBaseInclusionData (J' := J') k u u' θ ϑ ν G G' P → ∃ B : ℝ,
    ∀ (φ : A →ₐ[k] ℂ) (t : Fin e.t) (j : ℕ) (v : Fin j → Fin p → ℂ) (R ρ : ℝ), 1 ≤ R → 0 < ρ →
      (∀ m α, ‖φ ((G m).coeff α)‖ ≤ R ∧ ∀ i, ‖∑ a, v i a * φ (δ a ((G m).coeff α))‖ ≤ ρ) →
      ‖powGt_2 ϑ δ G' P φ v‖ * ‖φ (mvPolynomialInProof_133 G (e.φ t))‖ ^ (u' * j) ≤ (B * R ^ u₁ * ρ) ^ j * ‖powGt_2 ϑ δ G' P φ ![]‖

def MatrixCondition_41 : Prop := SubalgebraDerivationCondition_5 fun k _ _ _ _ _ p _ A _ _ δ _ => ∀ (σ : DepTauCardDepData) (J J' : Type) [Fintype J] [Fintype J']
  u u' θ ϑ ν (e : MvPolynomialGoodValuationSubringData σ.N (σ.N - (σ.n + 1)) σ.d J) (G G₂ : J → AddSubmonoidSubmoduleCarrier σ.N A) (G' : J' → AddSubmonoidSubmoduleCarrier σ.N' A) (P P₂ : GenData σ A)
  (t : Fin e.t) (M : Matrix (Fin p) (Fin p) A), AddSubmonoidIterBaseInclusionData k u u' θ ϑ ν G G' P → AddSubmonoidIterBaseInclusionData k u u' θ ϑ ν G₂ G' P₂ →
  AddSubmonoidValuationBoundCondition J ϑ → SubringGenCondition_3 G' P P₂ → ∃ (m : ℕ) (a : Fin m → A),
    (∀ C : Subring A, (∀ j α, (G₂ j).coeff α ∈ C ∧ ∀ i, ∑ c, M i c * δ c ((G₂ j).coeff α) ∈ C) → ∀ β, a β ∈ C) ∧
      InfinitePlaceFinitePlaceCondition_2 ϑ ν δ G' P M a (mvPolynomialInProof_133 G₂ (e.φ t) ^ u')

def AlgebraicNumbersCondition_6 : Prop := AlgebraicNumbersDerivationCondition fun N n d p E J H _ _ _ τ δ G => ∀ [Algebra AlgebraicNumbersImpl ℂ], ∃ (N' d' r q e q' u u' : ℕ) (l : _) (S : _)
  (c : ℝ) (θ : AddSubmonoidIsFormCondition N' (Fin q')) (ϑ : AddSubmonoidMultilinearMapCarrier ⟨N, n, d, N', d', r, q, e, l, S⟩ (Fin q')) (ν : _) (G' : Fin q' → AddSubmonoidSubmoduleCarrier N' E),
  PosContContinuousOnAnalyticOnNhdData (r * n) d' 0 0 c θ ∧ IsHomogeneousGenCondition (r * n) d' 0 0 G' ∧ AddSubmonoidValuationBoundCondition J ϑ ∧ ∀ T : Set E, T.Finite → ∃ (m : ℕ)
    (A : Subalgebra AlgebraicNumbersImpl E) (τ₁ : Fin p → A) (y : Fin m → A) (δ₁ : Fin p → Derivation AlgebraicNumbersImpl A A)
    (G₀ : Option H → J → AddSubmonoidSubmoduleCarrier N A) (G₁ : Fin q' → AddSubmonoidSubmoduleCarrier N' A) (P : Option H → GenData ⟨N, n, d, N', d', r, q, e, l, S⟩ A) (B : ℝ),
    (fun i => (τ₁ i : E)) = τ ∧ SignTypeCondition_2 τ δ (fun i => (y i : E)) A ∧ T ⊆ A ∧ (∀ i (x : A), (δ₁ i x : E) = δ i x) ∧
    toAffinePoint (A.val : A →+* E) G₁ = G' ∧ (∀ h, toAffinePoint (A.val : A →+* E) (G₀ h) = G h ∧ AddSubmonoidIterBaseInclusionData AlgebraicNumbersImpl u u' θ ϑ ν (G₀ h) G₁ (P h) ∧
      SubringGenCondition_3 G₁ (P none) (P h)) ∧ ∀ φ : A →ₐ[AlgebraicNumbersImpl] ℂ, ‖powGt_2 ϑ δ₁ G₁ (P none) φ ![]‖ ^ 2 * (1 + ∑ i, ‖φ (τ₁ i)‖ ^ 2) ≤ B

def DerivationAlgebraicNumbersCondition : Prop := AlgebraicNumbersDerivationCondition fun N n _ p E J _ _ _ _ τ δ G => 0 < p →
  (∀ h (D : Derivation AlgebraicNumbersImpl E E), (∀ j α, D ((G h j).coeff α) = 0) → D = 0) →
  ∃ (m : ℕ) (π : (Fin m → Fin p) → E), π ≠ 0 ∧ ∀ O : ValuationSubring E, Over AlgebraicNumbersImpl O →
    (∃ (z : Fin p → E) (M' : Matrix (Fin p) (Fin p) E), M' * (Matrix.of fun a b => δ a (z b) / z b) = 1 ∧
      ∀ i (I : Fin m → Fin p), ackMembership τ i * singleIdentity_2 π (fun t => M' (I t)) ∈ O) ∧
    ∀ h, SubtypeCondition (N - (n + 1)) O (G h) → ∃ (α : Fin p → J × (Fin N →₀ ℕ)) (M' : Matrix (Fin p) (Fin p) E),
      M' * (Matrix.of fun a b => δ a ((G h (α b).1).coeff (α b).2)) = 1 ∧
        ∀ i (I : Fin m → Fin p), ackMembership τ i * singleIdentity_2 π (fun t => M' (I t)) ∈ O

def CharZeroIsAlgClosedCondition_96 (Q : ∀ (E Ω R R' : Type) [Field E] [Field Ω] [Field R] [Field R'] [Algebra E Ω] [Algebra E R] [Algebra Ω R'],
    Prop) : Prop := ∀ (E Ω R R' : Type) [Field E] [CharZero E] [IsAlgClosed E] [Field Ω] [Field R] [Field R']
  [Algebra E Ω] [Algebra E R] [Algebra Ω R'] (j : R →+* R'), UniformBounds.IntermediateFieldCharZeroCondition E R → AlgebraMapIntermediateFieldCondition (algebraMap E Ω) j → Q E Ω R R'

def Spec : Prop := CharZeroIsAlgClosedCondition_96 fun E Ω R R' _ _ _ _ _ _ _ => ∀ (ι κ : Type) [Finite ι] [Finite κ] (x : ι → R')
  (U : κ → Set ι), (∀ u, adjoin Ω (x '' U u) = ⊤) → ∃ T : Set Ω, T.Finite ∧ ∀ (B : Subalgebra E Ω) (σ : B →ₐ[E] E),
    T ⊆ B → ∃ x' : ι → R, (∀ u, adjoin E (x' '' U u) = ⊤) ∧ ∀ P : MvPolynomial ι B,
      eval₂ ((algebraMap Ω R').comp (B.val : B →+* Ω)) x P = 0 → eval₂ ((algebraMap E R).comp (σ : B →+* E)) x' P = 0

def IsAlgebraicCondition : Prop := CharZeroIsAlgClosedCondition_96 fun E Ω R R' _ _ _ _ _ _ _ => ∀ (n p : ℕ), (ProjectiveVarietiesCondition_8 n p E R ↔ ProjectiveVarietiesCondition_8 n p Ω R') ∧
  ∀ τ : Fin p → Ω, ProjectiveVarietiesCondition_8 n p E R → AdjoinRangeCondition_4 n R' τ → ∀ a, IsAlgebraic E (τ a)

def CharZeroTrdegCondition_2 : Prop := ∀ (n p : ℕ) (E Ω R' : Type) [Field E] [CharZero E] [Field Ω] [Field R'] [Algebra E Ω] [Algebra Ω R']
  (τ : Fin p → E), Algebra.trdeg Ω R' = n → AdjoinRangeCondition_4 n R' (algebraMap E Ω ∘ τ) → ∃ (R : Type) (_ : Field R) (_ : Algebra E R)
    (j : R →+* R'), UniformBounds.IntermediateFieldCharZeroCondition E R ∧ AlgebraMapIntermediateFieldCondition (algebraMap E Ω) j ∧ AdjoinRangeCondition_4 n R τ ∧ (GT.GeneralType Ω R' → GT.GeneralType E R)

def MvPolynomialEvalCondition_18 : Prop := ∀ (n : ℕ) (K R R' : Type) [Field K] [CharZero K] [Field R] [Field R'] [Algebra K R]
  [Algebra (AlgebraicClosure K) R'] (j : R →+* R'), UniformBounds.IntermediateFieldCharZeroCondition K R → UniformBounds.NumberFieldHeightOneSpectrum K R → Algebra.trdeg K R = n →
  AlgebraMapIntermediateFieldCondition (algebraMap K (AlgebraicClosure K)) j → ∃ (p : ℕ) (τ : Fin p → K), AlgebraicIndependent ℚ τ ∧
    AdjoinRangeCondition_4 n R' (algebraMap K (AlgebraicClosure K) ∘ τ) ∧ ProjectiveVarietiesCondition_8 n p (AlgebraicClosure K) R'

def AlgebraicNumbersIsAlgClosedCondition : Prop := ∀ (n p : ℕ) (E Ω R R' : Type) [Field E] [Algebra AlgebraicNumbersImpl E] [Field Ω] [IsAlgClosed Ω] [Field R] [Field R']
  [Algebra E Ω] [Algebra.IsAlgebraic E Ω] [Algebra E R] [Algebra Ω R'] (j : R →+* R') (τ : Fin p → E), UniformBounds.IntermediateFieldCharZeroCondition AlgebraicNumbersImpl E →
  IsTranscendenceBasis AlgebraicNumbersImpl τ → UniformBounds.NumberFieldHeightOneSpectrum E R → Algebra.trdeg E R = n → AlgebraMapIntermediateFieldCondition (algebraMap E Ω) j → ProjectiveVarietiesCondition_8 n p Ω R' →
    UniformBoundsAlgebraicNumbers_2 E R

def CharZeroIsAlgClosedCondition_49 : Prop := ∀ (N n d p : ℕ) (E L R J H : Type) [Field E] [CharZero E] [IsAlgClosed E] [Field L] [CharZero L]
  [Algebra E L] [Field R] [Algebra E R] [Fintype J] [Fintype H] [Nonempty H] (τ : Fin p → E) (G : H → J → AddSubmonoidSubmoduleCarrier N E)
  (x : H → Fin N → R), 0 < p → IsTranscendenceBasis ℚ τ → Algebra.trdeg E R = n → GT.GeneralType E R → ProjectiveVarietiesCondition_8 n p E R →
  (∀ h, IsHomogeneousGenCondition n d 0 0 (G h) ∧ DistCondition_3 (G h) (x h)) → ∃ (m : ℕ) (π : (Fin m → Fin p) → L), π ≠ 0 ∧
    ∀ O : ValuationSubring L, Over ℚ O → (∃ (z : Fin p → L) (M M' : Matrix (Fin p) (Fin p) L), M' * Mᵀ = 1 ∧
      (∀ (D : Derivation ℚ L L) b, ∑ a, M b a * D (algebraMap E L (τ a)) = D (z b) / z b) ∧
        ∀ i (I : Fin m → Fin p), algebraMap E L (ackMembership τ i) * singleIdentity_2 π (fun t => M' (I t)) ∈ O) ∧
      ∀ h (D : Fin m → Derivation ℚ L L), SubtypeCondition (N - (n + 1)) O (toAffinePoint (algebraMap E L) (G h)) →
        (∀ t j α, D t (algebraMap E L ((G h j).coeff α)) ∈ O) →
          ∀ i, algebraMap E L (ackMembership τ i) * singleIdentity_2 π (fun t a => D t (algebraMap E L (τ a))) ∈ O

def CharZeroIsAlgClosureCondition_8 (Q : ∀ (K Ω : Type) [Field K] [CharZero K] [Field Ω] [CharZero Ω] [Algebra K Ω] (_ : IntermediateField ℚ Ω),
    Prop) : Prop := ∀ (K Ω : Type) [Field K] [CharZero K] [Field Ω] [CharZero Ω] [Algebra K Ω] [IsAlgClosure K Ω] (p : ℕ)
  (τ : Fin p → K) (E : IntermediateField ℚ Ω), UniformBounds.IntermediateFieldCharZeroCondition ℚ K → AlgebraicIndependent ℚ τ →
  (∀ z, z ∈ E ↔ IsAlgebraic (adjoin ℚ (Set.range (algebraMap K Ω ∘ τ))) z) → Q K Ω E

def ValuationSubringUniformBounds : Prop := CharZeroIsAlgClosureCondition_8 fun K Ω _ _ _ _ _ E => ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (O : ValuationSubring Ω)
  (u : σ → K) (i : σ), UniformBounds.IsTranscendenceBasisValuation ℚ (O.comap (algebraMap K Ω)) u i → (E : Set Ω) ⊆ O ∨ ∃ (q : ℕ) (w : Fin q → Ω) (θ : Ω)
    (V : Subring E) (χ : Polynomial (MvPolynomial (Fin q) V)) (ev : MvPolynomial (Fin q) V →+* Ω),
    ev = eval₂Hom ((E.val : E →+* Ω).comp V.subtype) w ∧ IsTranscendenceBasis E w ∧ (∀ a : V, ((a : E) : Ω) ∈ O) ∧
    (∀ P, O.valuation (ev P) < 1 ↔ ∀ α, O.valuation ((P.coeff α : E) : Ω) < 1) ∧ (∀ j, w j ∈ O) ∧ χ.Monic ∧
    Irreducible (χ.map (map V.subtype)) ∧ χ.eval₂ ev θ = 0 ∧ O.valuation (χ.derivative.eval₂ ev θ) = 1 ∧
    (∀ s : K, algebraMap K Ω s ∈ O → ∃ a b : Polynomial (MvPolynomial (Fin q) V), O.valuation (b.eval₂ ev θ) = 1 ∧
      algebraMap K Ω s * b.eval₂ ev θ = a.eval₂ ev θ) ∧ ∀ D : Derivation ℚ Ω Ω,
      UniformBounds.DifferentiableOnIccCondition D O (Set.range (algebraMap K Ω)) → ∀ a : V, D ((a : E) : Ω) ∈ O

def ValuationSubringSubalgebraCondition : Prop := CharZeroIsAlgClosureCondition_8 fun K Ω _ _ _ _ _ E => ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (O : ValuationSubring Ω)
  (u : σ → K) (i : σ) (B : Subalgebra E Ω) (ι : Type) [Finite ι] (s : ι → B), B.FG →
  UniformBounds.IsTranscendenceBasisValuation ℚ (O.comap (algebraMap K Ω)) u i → (∀ a, (s a : Ω) ∈ O ∧ (s a : Ω) ∈ Set.range (algebraMap K Ω)) →
    ∃ φ : B →ₐ[E] E, ∀ a, (φ (s a) : Ω) ∈ O ∧
      ∀ D : Derivation ℚ Ω Ω, UniformBounds.DifferentiableOnIccCondition D O (Set.range (algebraMap K Ω)) → D (φ (s a) : Ω) ∈ O

def SubalgebraIsFractionRingCondition : Prop := CharZeroIsAlgClosureCondition_8 fun K Ω _ _ _ _ _ E => ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (A : Subalgebra ℚ K)
  [IsFractionRing A K] (z : σ → K) (D : σ → Derivation ℚ K K) (D' : σ → Derivation ℚ Ω Ω) (B : Subalgebra E Ω) (ι : Type)
  [Finite ι] (s : ι → B), A.FG → B.FG → UniformBounds.subringInProof_4 z D → (∀ b, ∀ a ∈ A, D b a ∈ A) →
  (∀ b a, D' b (algebraMap K Ω a) = algebraMap K Ω (D b a)) → (∀ a, (s a : Ω) ∈ algebraMap K Ω '' A) →
    ∃ (q : ℕ) (φ : Fin q → B →ₐ[E] E), ∀ c : Ω, (∀ (O : ValuationSubring Ω) h, algebraMap K Ω '' A ⊆ O →
      (∀ a, (φ h (s a) : Ω) ∈ O ∧ ∀ b, D' b (φ h (s a) : Ω) ∈ O) → c ∈ O) →
        ∀ O : ValuationSubring Ω, algebraMap K Ω '' A ⊆ O → c ∈ O

def CharZeroAdjoinCondition_4 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (T : Set K), T.Finite →
  adjoin k T = ⊤ → ∃ (q P : ℕ) (A : Fin q → Subalgebra k K) (z : Fin q → Fin P → K)
    (D : Fin q → Fin P → Derivation k K K), (∀ ν, (A ν).FG ∧ T ⊆ A ν ∧ UniformBounds.subringInProof_4 (z ν) (D ν) ∧
      ∀ i, z ν i ∈ A ν ∧ (z ν i)⁻¹ ∈ A ν ∧ ∀ a ∈ A ν, D ν i a ∈ A ν) ∧
    ∀ O : ValuationSubring K, Over k O → T ⊆ O → ∃ ν, (A ν : Set K) ⊆ O

def CharZeroValuationSubringCondition_6 : Prop := ∀ (K L : Type) [Field K] [CharZero K] [Field L] [CharZero L] [Algebra K L] (p m P : ℕ)
  (O : ValuationSubring L) (Z : Set K) (τ : Fin p → K) (π : (Fin m → Fin p) → L) (z : Fin P → K)
  (D : Fin P → Derivation ℚ K K), AlgebraicIndependent ℚ τ → UniformBounds.subringInProof_4 z D → (∀ i, z i ∈ Z ∧ algebraMap K L (z i) ∈ O) →
  (∀ i (I : Fin m → Fin P), algebraMap K L (ackMembership τ i) * singleIdentity_2 π (fun t a => algebraMap K L (D (I t) (τ a))) ∈ O) →
    MatrixDerivationCondition_3 ℚ O Z τ π

def CharZeroAlgebraicClosureCondition_2 : Prop := ∀ (N n d : ℕ) (K R R' J ι : Type) [Field K] [CharZero K] [Field R] [Field R'] [Algebra K R]
  [Algebra (AlgebraicClosure K) R'] [Fintype J] [Finite ι] (y : ι → K) (G : J → AddSubmonoidSubmoduleCarrier N K) (x : Fin N → R) (j : R →+* R'),
  adjoin ℚ (Set.range y) = ⊤ → IsHomogeneousGenCondition n d 0 0 G → DistCondition_3 G x → Algebra.trdeg K R = n → UniformBounds.NumberFieldHeightOneSpectrum K R →
  GT.GeneralType K R → AlgebraMapIntermediateFieldCondition (algebraMap K (AlgebraicClosure K)) j → ∃ (p m : ℕ) (τ : Fin p → K) (π : (Fin m → Fin p) → K),
    AlgebraicIndependent ℚ τ ∧ π ≠ 0 ∧ AdjoinRangeCondition_4 n R' (algebraMap K (AlgebraicClosure K) ∘ τ) ∧ ∀ O : ValuationSubring K,
      Over ℚ O → DerivationAckMembershipCondition ℚ O {z | (∀ i, y i ∈ O) ∧ SubtypeCondition (N - (n + 1)) O G → O.valuation z = 1} τ π

end ProjectiveVarieties.B
