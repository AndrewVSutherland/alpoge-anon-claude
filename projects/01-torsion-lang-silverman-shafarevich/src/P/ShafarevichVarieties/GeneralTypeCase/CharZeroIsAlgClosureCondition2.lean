import P.ShafarevichVarieties.GeneralTypeCase.CharZeroAdjoinCondition
import P.ShafarevichVarieties.GeneralTypeCase.Torsion

noncomputable section

open MvPolynomial IsLocalRing SmoothHypersurfaces IntermediateField ProjectiveVarieties.B ProjectiveVarieties.SmoothCase

namespace ProjectiveVarieties.D

def formallySmoothIsLocalRing {N : ℕ} {A : Type} [CommRing A] [IsLocalRing A] (J : Ideal (AddSubmonoidSubmoduleCarrier N A)) : Ideal (AddSubmonoidSubmoduleCarrier N A) :=
  (inrBound (J.map (map (residue A)))).comap (map (residue A))

def CharZeroValuationSubringCondition_34 (Q : ∀ (N _n _d _a _b : ℕ) (K : Type) [Field K] (O : ValuationSubring K) (_ : Ideal (AddSubmonoidSubmoduleCarrier N K))
    (_ : Ideal (AddSubmonoidSubmoduleCarrier N O)), Prop) : Prop := ∀ (N n d a b : ℕ) (K : Type) [Field K] [CharZero K] (O : ValuationSubring K)
  (I : Ideal (AddSubmonoidSubmoduleCarrier N K)), IdealMvPolynomialCutMoveData n d a b I → IsSmooth n (I.comap (map O.subtype)) → Q N n d a b K O I (I.comap (map O.subtype))

def ValuationSubringIdealCondition_3 : Prop := ∀ (N m : ℕ) (K : Type) [Field K] (O : ValuationSubring K) (I : Ideal (AddSubmonoidSubmoduleCarrier N K)),
  (∃ G : Fin (finsuppAntidiagUniv N m).card → AddSubmonoidSubmoduleCarrier N O, ∀ f, f ∈ Submodule.span O (Set.range G) ↔ map O.subtype f ∈ I ∧ f.IsHomogeneous m) ∧
    ∀ f : AddSubmonoidSubmoduleCarrier N K, f.IsHomogeneous m → f ∉ I → ∃ (c : K) (f₀ : AddSubmonoidSubmoduleCarrier N O), f₀.IsHomogeneous m ∧ f - C c * map O.subtype f₀ ∈ I ∧
      ∀ g : AddSubmonoidSubmoduleCarrier N O, map O.subtype g ∈ I → g.IsHomogeneous m → map (residue O) g ≠ map (residue O) f₀

def IsPrimeIsHomogeneousCondition : Prop := CharZeroValuationSubringCondition_34 fun N _ _ _ _ K _ O I J => I.IsPrime ∧ (formallySmoothIsLocalRing J).IsPrime ∧ (∀ l, X l ∉ formallySmoothIsLocalRing J) ∧ ∃ e,
  ∀ (f : AddSubmonoidSubmoduleCarrier N K) (m : ℕ), e ≤ m → f.IsHomogeneous m → f ∉ I → ∃ (c : K) (f₀ : AddSubmonoidSubmoduleCarrier N O), f₀.IsHomogeneous m ∧
    f₀ ∉ formallySmoothIsLocalRing J ∧ f - C c * map O.subtype f₀ ∈ I

def IsCompactDomainCondition : Prop := ∀ (N : ℕ) (A k : Type) [CommRing A] [IsLocalRing A] [Field k] (φ : A →+* k) (x : Fin N → k), x ≠ 0 →
  ∃ (k' : Type) (_ : Field k') (φ' : ResidueField A →+* k') (x' : Fin N → k'), x' ≠ 0 ∧ ∀ (f : AddSubmonoidSubmoduleCarrier N A) (m : ℕ),
    f.IsHomogeneous m → eval₂ φ x f = 0 → eval₂ (φ'.comp (residue A)) x' f = 0

def SubmoduleSpanCondition_23 : Prop := W.CharZeroValuationSubringCondition_31 fun D N n _ _ O J => ∀ (q : ℕ) (G : Fin q → AddSubmonoidSubmoduleCarrier N O),
  (∀ f, f ∈ Submodule.span O (Set.range G) ↔ f ∈ J ∧ f.IsHomogeneous D) → ComplexCarrier (N - (n + 1)) G ∧
    ∀ (k : Type) [Field k] (φ : ResidueField O →+* k) x, subringInProof_3 (gen G) (φ.comp (residue O)) x → subringInProof_3 J (φ.comp (residue O)) x

def IdealIsSmoothCondition : Prop := ∀ (N n : ℕ) (k J : Type) [Field k] [Fintype J] (I : Ideal (AddSubmonoidSubmoduleCarrier N k)) (G : J → AddSubmonoidSubmoduleCarrier N k), IsSmooth n I →
  (∀ j, G j ∈ I) → ComplexCarrier (N - (n + 1)) G → (∀ (k' : Type) [Field k'] (φ : k →+* k') x, subringInProof_3 (gen G) φ x → subringInProof_3 I φ x) →
    SubringGenCondition_2 (N - (n + 1)) G ∧ inrBound (gen G) = inrBound I

def IsHomogeneousInrBoundCondition_2 : Prop := CharZeroValuationSubringCondition_34 fun N _ _ _ _ _ _ O _ J => ∀ (q D : ℕ) (G : Fin q → AddSubmonoidSubmoduleCarrier N O),
  (∀ j, G j ∈ J ∧ (G j).IsHomogeneous D) → inrBound (gen (toAffinePoint (residue O) G)) = inrBound (J.map (map (residue O))) → inrBound (gen G) = J

def IsHomogeneousInrBoundCondition : Prop := CharZeroValuationSubringCondition_34 fun N n d a b _ _ O _ J => ∀ (q : ℕ) (G : Fin q → AddSubmonoidSubmoduleCarrier N O),
  (∀ j, (G j).IsHomogeneous d) → ComplexCarrier (N - (n + 1)) G → inrBound (gen G) = J → ∃ e γ, IsHomogeneousEvalCondition n a b e J γ

def CharZeroIdealCondition_6 : Prop := ∀ N d : ℕ, ∃ D, ∀ (n a b : ℕ) (K : Type) [Field K] [CharZero K] (I : Ideal (AddSubmonoidSubmoduleCarrier N K)),
  IdealMvPolynomialCutMoveData n d a b I → IdealMvPolynomialCutMoveData n D a b I ∧ ∀ O : ValuationSubring K, IsSmoothMoveCondition n O I → GoodReductionImpl n D a b O I

def MvPolynomialCharZeroCondition_3 : Prop := ∀ s N c d : ℕ, ∃ (t : ℕ) (ψ : Fin t → MvPolynomial (elimInr_3 s N d) ℚ)
  (a : elimInr_3 s N d → MvPolynomial ((Fin N × Fin N ⊕ Fin 1 × Fin 1) ⊕ elimInr_3 s N d) ℚ), MvPolynomialCharZeroCastDefsData a ψ (matrixInl N 1) ∧
    ∀ (K : Type) [Field K] [CharZero K] (y : elimInr_3 s N d → K), (∀ O, ValuationCondition ψ O y ↔ MvPolynomialSubtypeCondition c d O (elimInrMonomial y)) ∧ ∀ γ,
      elimInrMonomial (matrixEqExp a γ y) = C (γ (.inr (0, 0))) * aevalInProof (Matrix.of fun i j => γ (.inl (i, j))) (elimInrMonomial y)

def CharZeroAlgebraicClosureCondition_6 : Prop := ∀ (s N d p : ℕ) (E : Type) [Field E] [CharZero E] (x : elimInr_3 s N d → E) (τ : Fin p → E)
  (g : GL (Fin N) (AlgebraicClosure E)) (u₀ : MvPolynomial (elimInr_3 s N d) ℚ) (w : Fin p → MvPolynomial (elimInr_3 s N d) ℚ),
  adjoin ℚ (Set.range x) = ⊤ → (∀ a, aeval x (w a) = aeval x u₀ * τ a) →
  (∀ α, SubmoduleCondition (algebraMap E (AlgebraicClosure E) ∘ τ) ((aevalInProof g.val (map (algebraMap E _) (elimInrMonomial x))).coeff α)) →
    ∃ u : MvPolynomial (elimInr_3 s N d) ℚ, aeval x u ≠ 0 ∧ ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] (v : Fin p → Ω),
      ∃ c : Finset (LieSubmoduleSubmoduleCondition_2 s N Ω), ∀ y, InjInjectivePadicValNatData x y → aeval y (u * u₀) ≠ 0 → (∀ a, v a = aeval y (w a) / aeval y u₀) →
        ∃ h : GL (Fin N) Ω, aevalInProof h.val (elimInrMonomial y) ∈ c

def CharZeroMvPolynomialCondition_13 (a b : ℕ) : Prop := ∀ (s N n d t : ℕ) (E : Type) [Field E] [CharZero E] (x : elimInr_3 s N d → E)
  (ψ : Fin t → MvPolynomial (elimInr_3 s N d) ℚ), adjoin ℚ (Set.range x) = ⊤ → ArithmeticActionMvPolynomial n d a b (elimInrMonomial x) →
  (∀ O, ValuationCondition ψ O x → MvPolynomialSubtypeCondition (N - (n + 1)) d O (elimInrMonomial x)) → ∃ (p : ℕ) (τ : Fin p → E) (g : GL (Fin N) (AlgebraicClosure E)),
    NumberFieldSubalgebraCondition_13 x ψ τ ∧
      ∀ α, SubmoduleCondition (algebraMap E (AlgebraicClosure E) ∘ τ) ((aevalInProof g.val (map (algebraMap E _) (elimInrMonomial x))).coeff α)

def ValuationSubringAevalCondition_4 {s N : ℕ} {K : Type} [Field K] (n d a b : ℕ) (T : Finset K) (F : LieSubmoduleSubmoduleCondition_2 s N K) : Prop := ArithmeticActionMvPolynomial n d a b F ∧
  ∀ O : ValuationSubring K, (∀ t ∈ T, t ∈ O) → ∃ (u : Kˣ) (g : GL (Fin N) K), SubgroupConditionComapCondition n d a b O (C (u : K) * aevalInProof g.val F)

def CharZeroIntermediateFieldCondition_27 : Prop := ∀ a b, 0 < a → CharZeroMvPolynomialCondition_13 a b → ∀ (s N n d : ℕ) (K : Type) [Field K] [CharZero K] (T : Finset K),
  (⊤ : IntermediateField ℚ K).FG → ∃ c : Finset (LieSubmoduleSubmoduleCondition_2 s N (AlgebraicClosure K)), ∀ F : LieSubmoduleSubmoduleCondition_2 s N K, ValuationSubringAevalCondition_4 n d a b T F →
    ∃ h : GL (Fin N) (AlgebraicClosure K), aevalInProof h.val (map (algebraMap K _) F) ∈ c

def CharZeroAevalCondition_2 : Prop := ∀ (s N n d a b : ℕ) (L : Type) [Field L] [CharZero L] (F : LieSubmoduleSubmoduleCondition_2 s N L), ArithmeticActionMvPolynomial n d a b F →
  {g : GL (Fin N) L | aevalInProof g.val F = F}.Finite

def ValuationSubringMatrixCondition_4 : Prop := ∀ (N e : ℕ) (L : Type) [Field L] (O : ValuationSubring L) (A : Matrix (Fin N) (Fin N) L) (c : L),
  O.valuation (e : L) = 1 → O.valuation c = 1 → A ^ e = c • (1 : Matrix _ _ L) →
  (∀ i j, O.valuation ((A - 1) i j) < 1) → ∃ ζ : L, A = ζ • (1 : Matrix _ _ L)

def CharZeroIsAlgClosureCondition_6 : Prop := ∀ (s N n d a b : ℕ) (K Ω : Type) [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]
  (T : Finset K) (F F' : LieSubmoduleSubmoduleCondition_2 s N K) (g : GL (Fin N) Ω) (O : ValuationSubring Ω) (σ : Ω ≃ₐ[K] Ω) (e : ℕ), 0 < a →
  ValuationSubringAevalCondition_4 n d a b T F → ValuationSubringAevalCondition_4 n d a b T F' → map (algebraMap K Ω) F' = aevalInProof g.val (map (algebraMap K Ω) F) →
  (∀ t ∈ T, algebraMap K Ω t ∈ O) → ValuationCondition_2 O σ → O.valuation (e : Ω) = 1 → (g.val.map σ * (g⁻¹).val) ^ e = 1 →
    ∃ ζ : Ω, g.val.map σ = ζ • g.val

def CharZeroIsAlgClosureCondition_5 : Prop := ∀ (s N n d a b : ℕ) (K Ω : Type) [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]
  (T : Finset K) (F₀ : LieSubmoduleSubmoduleCondition_2 s N K), 0 < a → ValuationFilterCondition_3 K → ValuationSubringAevalCondition_4 n d a b T F₀ → ∃ c : Finset (LieSubmoduleSubmoduleCondition_2 s N K), ∀ F,
    ValuationSubringAevalCondition_4 n d a b T F → (∃ g : GL (Fin N) Ω, map (algebraMap K Ω) F = aevalInProof g.val (map (algebraMap K Ω) F₀)) →
      ∃ (u : Kˣ) (γ : GL (Fin N) K), C (u : K) * aevalInProof γ.val F ∈ c

def mvPolynomialInProof_385 (N d q : ℕ) (j : Fin q) : AddSubmonoidSubmoduleCarrier N (MvPolynomial (Fin q × finsuppAntidiagUniv N d) ℚ) := submoduleSubfieldZMod_3 fun α => X (j, α)

def MvPolynomialMvPolynomialCondition_5 : Prop := ∀ N c d q : ℕ, ∃ (t : ℕ) (ψ : Fin t → MvPolynomial (Fin q × finsuppAntidiagUniv N d) ℚ)
  (a : Fin q × finsuppAntidiagUniv N d → MvPolynomial ((Fin N × Fin N ⊕ Fin q × Fin q) ⊕ Fin q × finsuppAntidiagUniv N d) ℚ),
  MvPolynomialCharZeroCastDefsData a ψ (matrixInl N q) ∧ (∀ j, (mvPolynomialInProof_385 N d q j).IsHomogeneous d) ∧ ∀ (K : Type) [Field K] [CharZero K],
    (∀ G : Fin q → AddSubmonoidSubmoduleCarrier N K, (∀ j, (G j).IsHomogeneous d) → ∃ y, ringHomBound (mvPolynomialInProof_385 N d q) y = G) ∧ ∀ y : _ → K,
      (∀ O, ValuationCondition ψ O y ↔ SubtypeCondition c O (ringHomBound (mvPolynomialInProof_385 N d q) y)) ∧ ∀ γ j, ringHomBound (mvPolynomialInProof_385 N d q) (matrixEqExp a γ y) j =
        ∑ j', C (γ (.inr (j, j'))) * subst (Matrix.of fun i i' => γ (.inl (i, i'))) (ringHomBound (mvPolynomialInProof_385 N d q) y j')

def SubmoduleSpanCondition_36 {N : ℕ} {K J : Type} [Field K] (D : ℕ) (I : Ideal (AddSubmonoidSubmoduleCarrier N K)) (G : J → AddSubmonoidSubmoduleCarrier N K) : Prop :=
  ∀ f, f ∈ Submodule.span K (Set.range G) ↔ f ∈ I ∧ f.IsHomogeneous D

def CharZeroIdealCondition_7 : Prop := ∀ N n d : ℕ, ∃ D q : ℕ, ∀ (K : Type) [Field K] [CharZero K] (T : Finset K) (I : Ideal (AddSubmonoidSubmoduleCarrier N K)),
  SummandCompactnessTheory.IsSmoothIsSaturatedCondition n d T I → (∀ (g : GL (Fin N) K) (G : Fin q → AddSubmonoidSubmoduleCarrier N K), SubmoduleSpanCondition_36 D (move g I) G →
    inrBound (gen G) = move g I ∧ BaseConditionTrdegCondition n D G) ∧ ∀ O : ValuationSubring K, (∀ t ∈ T, t ∈ O) →
      ∃ (g : GL (Fin N) K) (G : Fin q → AddSubmonoidSubmoduleCarrier N K), SubmoduleSpanCondition_36 D (move g I) G ∧ SubtypeCondition (N - (n + 1)) O G

def AlgebraicClosureBirationalCase {N n : ℕ} {K : Type} [Field K] (I : Ideal (AddSubmonoidSubmoduleCarrier N K)) (χ : AddSubmonoidSubmoduleCarrier (n + 1) K) : Prop := χ ≠ 0 ∧ ∃ (R : Type)
  (_ : Field R) (_ : Algebra (AlgebraicClosure K) R) (x : Fin N → R) (t : Fin (n + 1) → R),
    BirationalCase.IsFunctionField (I.map (map (algebraMap K (AlgebraicClosure K)))) x ∧ Algebra.trdeg (AlgebraicClosure K) R = n ∧
      adjoin (AlgebraicClosure K) (Set.range t) = ⊤ ∧ aeval t (map (algebraMap K (AlgebraicClosure K)) χ) = 0

def MvPolynomialAlgebraicClosure_2 : Prop := CharZeroMvPolynomialCondition_53 fun N n d E _ ι _ _ y G => ∀ (p : ℕ) (τ : Fin p → E) (u₀ : MvPolynomial ι ℚ)
  (w : Fin p → MvPolynomial ι ℚ) (R' : Type) [Field R'] [Algebra (AlgebraicClosure E) R'] (x : Fin N → R'),
  (∀ a, aeval y (w a) = aeval y u₀ * τ a) → BaseCondition_2 (toAffinePoint (algebraMap E (AlgebraicClosure E)) (ringHomBound G y)) x →
  Algebra.trdeg (AlgebraicClosure E) R' = n → AdjoinRangeCondition_4 n R' (algebraMap E (AlgebraicClosure E) ∘ τ) →
  ∃ (u : MvPolynomial ι ℚ) (χ : AddSubmonoidSubmoduleCarrier (n + 1) (MvPolynomial (Fin p) ℚ)), aeval y u ≠ 0 ∧ ∀ (K : Type) [Field K] [CharZero K]
    (y' : ι → K), InjInjectivePadicValNatData y y' → aeval y' (u * u₀) ≠ 0 → BaseConditionTrdegCondition n d (ringHomBound G y') → AlgebraicClosureBirationalCase (inrBound (gen (ringHomBound G y')))
      (map (aeval fun a => aeval y' (w a) / aeval y' u₀ : _ →ₐ[ℚ] K).toRingHom χ)

def CharZeroIntermediateFieldCondition_28 : Prop := ∀ (N n d : ℕ) (K : Type) [Field K] [CharZero K] (T : Finset K), (⊤ : IntermediateField ℚ K).FG →
  ∃ c : Finset (AddSubmonoidSubmoduleCarrier (n + 1) K), ∀ I : Ideal (AddSubmonoidSubmoduleCarrier N K), SummandCompactnessTheory.IsSmoothIsSaturatedCondition n d T I → ∃ χ ∈ c, AlgebraicClosureBirationalCase I χ

def ModelIsAdmissibleCondition : Prop := ∀ (N n : ℕ) (K : Type) [Field K] (χ : AddSubmonoidSubmoduleCarrier (n + 1) K) (𝓘 : Set (Ideal (AddSubmonoidSubmoduleCarrier N K))),
  (∀ I ∈ 𝓘, AlgebraicClosureBirationalCase I χ) → ∃ s : Finset (Ideal (AddSubmonoidSubmoduleCarrier N K)), ∀ I ∈ 𝓘, ∃ J ∈ s, J ∈ 𝓘 ∧ BirationalCase.Birational (AlgebraicClosure K) I J

def ComapAlgebraMapCondition_4 {N : ℕ} {K R : Type} [Field K] [Field R] [Algebra K R] {O : ValuationSubring K} (J : Ideal (AddSubmonoidSubmoduleCarrier N O))
    (x : Fin N → R) (V : ValuationSubring R) : Prop := V.comap (algebraMap K R) = O ∧
  (∀ (f : AddSubmonoidSubmoduleCarrier N O) (m : ℕ) l, f.IsHomogeneous m → aeval x (map O.subtype f) / x l ^ m ∈ V ∧
    (V.valuation (aeval x (map O.subtype f) / x l ^ m) < 1 ↔ f ∈ formallySmoothIsLocalRing J)) ∧
  ∀ w : R, ∃ (c : K) (f g : AddSubmonoidSubmoduleCarrier N O) (m : ℕ), f.IsHomogeneous m ∧ g.IsHomogeneous m ∧ f ∉ formallySmoothIsLocalRing J ∧ g ∉ formallySmoothIsLocalRing J ∧
    w = algebraMap K R c * (aeval x (map O.subtype f) / aeval x (map O.subtype g))

def BirationalCaseIsFunctionField : Prop := CharZeroValuationSubringCondition_34 fun N _ _ _ _ K _ O I J => ∀ (R : Type) [Field R] [Algebra K R] (x : Fin N → R),
  BirationalCase.IsFunctionField I x → ∃ V, ComapAlgebraMapCondition_4 J x V

def DerivationBirationalCaseCondition : Prop := CharZeroValuationSubringCondition_34 fun N n _ _ _ K _ O I J => ∀ (R : Type) [Field R] [Algebra K R] (x : Fin N → R) V
  (y : Fin n → R) (D : Fin n → Derivation K R R), BirationalCase.IsFunctionField I x → ComapAlgebraMapCondition_4 J x V → UniformBounds.subringInProof_4 y D → ValuationFrameCondition O V D

def CharZeroValuationSubringCondition_22 : Prop := ∀ (n : ℕ) (K R : Type) [Field K] [CharZero K] [Field R] [Algebra K R] (O : ValuationSubring K)
  (V : Bool → ValuationSubring R) (y : Fin n → R) (D : Fin n → Derivation K R R), UniformBounds.subringInProof_4 y D → GT.GeneralType K R →
  (∀ i, (V i).comap (algebraMap K R) = O ∧ ValuationFrameCondition O (V i) D ∧
    ∀ w, ∃ c, (V i).valuation w = (V i).valuation (algebraMap K R c)) → V true = V false

def ValuationSubringValuationCondition_5 : Prop := ∀ (K R : Type) [Field K] [Field R] [Algebra K R] (V : ValuationSubring R) (γ : R ≃ₐ[K] R) (e : ℕ),
  (∀ w, ∃ c, V.valuation w = V.valuation (algebraMap K R c)) → ValuationCondition_2 V γ → γ ^ e = 1 → V.valuation (e : R) = 1 → γ = 1

def CharZeroIsAlgClosureCondition_3 : Prop := ∀ (N n d : ℕ) (K Ω R : Type) [Field K] [CharZero K] [Field Ω] [Field R] [Algebra K Ω]
  [IsAlgClosure K Ω] [Algebra Ω R] [Finite (R ≃ₐ[Ω] R)] (T : Finset K) (I I' : Ideal (AddSubmonoidSubmoduleCarrier N K)) (x x' : Fin N → R)
  (O : ValuationSubring Ω) (σ : Ω ≃ₐ[K] Ω) (α β : R ≃+* R), SummandCompactnessTheory.IsSmoothIsSaturatedCondition n d T I → SummandCompactnessTheory.IsSmoothIsSaturatedCondition n d T I' →
  BirationalCase.IsFunctionField (I.map (map (algebraMap K Ω))) x → BirationalCase.IsFunctionField (I'.map (map (algebraMap K Ω))) x' →
  (∀ t ∈ T, algebraMap K Ω t ∈ O) → O.valuation (Nat.card (R ≃ₐ[Ω] R) : Ω) = 1 → ValuationCondition_2 O σ →
  (∀ c, α (algebraMap Ω R c) = algebraMap Ω R (σ c) ∧ β (algebraMap Ω R c) = algebraMap Ω R (σ c)) →
  (∀ i j, α (x i / x j) = x i / x j ∧ β (x' i / x' j) = x' i / x' j) → α = β

end ProjectiveVarieties.D
