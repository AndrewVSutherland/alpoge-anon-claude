import P.ShafarevichVarieties.JacobianCriterion.EtaleCoordinates3
import P.ShafarevichVarieties.NonIsotrivialFamilies.EuclideanSpaceDerivation
import P.ShafarevichVarieties.SmallHeightTwists.Szpiro
import P.ShafarevichVarieties.ModuliHyperbolicity.EuclideanSpaceLiouville

noncomputable section

open MvPolynomial NumberField Topology SmoothHypersurfaces
open Filter hiding map

namespace ProjectiveVarieties

abbrev elimInr (s N : ℕ) : Type := Fin (s + 1) × Fin N

abbrev LieSubmoduleSubmoduleCondition_2 (s N : ℕ) (A : Type) [CommRing A] : Type := MvPolynomial (elimInr s N) A

abbrev CardZModCondition (s N d : ℕ) : Type := ↥(Finset.finsuppAntidiag (Finset.univ : Finset (Fin s × Fin N)) (s * d))

def elimInr_3 (s N d : ℕ) : Finset (elimInr s N →₀ ℕ) :=
  (Finset.finsuppAntidiag Finset.univ ((s + 1) * d)).filter fun α => ∀ l, ∑ i, α (l, i) = d

section Defs
variable {s N p : ℕ} {A : Type} [CommRing A]

def aevalInProof (g : Matrix (Fin N) (Fin N) A) (F : LieSubmoduleSubmoduleCondition_2 s N A) : LieSubmoduleSubmoduleCondition_2 s N A := aeval (fun q => ∑ j, C (g q.2 j) * X (q.1, j)) F

def instMulActionInProof (Y : Matrix (Fin N) (Fin N) A) (F : LieSubmoduleSubmoduleCondition_2 s N A) : LieSubmoduleSubmoduleCondition_2 s N A :=
  ∑ l, ∑ i, ∑ j, C (Y i j) * (X (l, j) * pderiv (l, i) F)

def supportMonomial_4 {k : Type} [CommRing k] [Algebra k A] (D : Derivation k A A) (F : LieSubmoduleSubmoduleCondition_2 s N A) : LieSubmoduleSubmoduleCondition_2 s N A :=
  ∑ α ∈ F.support, monomial α (D (F.coeff α))

def mvPolynomialElimInr_2 (F : LieSubmoduleSubmoduleCondition_2 s N A) : MvPolynomial (elimInr s N →₀ ℕ) ℤ →+* A := eval₂Hom (Int.castRingHom A) fun α => F.coeff α

def matrixInProof_85 (I : Fin N × Fin N → elimInr s N →₀ ℕ) (F : LieSubmoduleSubmoduleCondition_2 s N A) : Matrix (Fin N × Fin N) (Fin N × Fin N) A :=
  Matrix.of fun q r => (∑ l, X (l, r.2) * pderiv (l, r.1) F).coeff (I q)

def SupportElimInrCondition (d : ℕ) (F : LieSubmoduleSubmoduleCondition_2 s N A) : Prop := F.support ⊆ elimInr_3 s N d

def valueEqZero_11 (d : ℕ) (F : LieSubmoduleSubmoduleCondition_2 s N A) : CardZModCondition s N d → AddSubmonoidSubmoduleCarrier N A := fun β =>
  (eval₂ (C.comp C) (fun q : elimInr s N => Fin.cases (C (X q.2)) (fun l => X (l, q.2)) q.1) F :
    MvPolynomial (Fin s × Fin N) (AddSubmonoidSubmoduleCarrier N A)).coeff β.1

def inrGt_2 (G : Fin (s + 1) → AddSubmonoidSubmoduleCarrier N A) : LieSubmoduleSubmoduleCondition_2 s N A := (Matrix.of fun j l => rename (fun i => (l, i)) (G j)).det

def colLeSpan (d : ℕ) (F : LieSubmoduleSubmoduleCondition_2 s N A) : Ideal (AddSubmonoidSubmoduleCarrier N A) := inrBound (gen (valueEqZero_11 d F))

def elimInrMonomial {d : ℕ} (x : elimInr_3 s N d → A) : LieSubmoduleSubmoduleCondition_2 s N A := ∑ α : elimInr_3 s N d, monomial α.1 (x α)

variable {K L : Type} [Field K] [Field L]

structure ArithmeticActionMvPolynomial (n d a b : ℕ) (F : LieSubmoduleSubmoduleCondition_2 s N L) : Prop where
  pos : 0 < d
  ne : F ≠ 0
  valueEqZero_17 : SupportElimInrCondition d F
  alt : ∀ π : Equiv.Perm (Fin (s + 1)), rename (Prod.map π id) F = Equiv.Perm.sign π • F
  rank : Module.finrank L (Submodule.span L (Set.range (valueEqZero_11 d F))) ≤ s + 1
  nice : GenInrBoundCondition n d a b (valueEqZero_11 d F)
  trans : ∃ I, (matrixInProof_85 I F).det ≠ 0

def MvPolynomialSubtypeCondition (c d : ℕ) (O : ValuationSubring L) (F : LieSubmoduleSubmoduleCondition_2 s N L) : Prop :=
  ∃ F₀ : LieSubmoduleSubmoduleCondition_2 s N O, map O.subtype F₀ = F ∧ ComplexCarrier c (valueEqZero_11 d F₀) ∧ ∃ I, IsUnit (matrixInProof_85 I F₀).det

def MvPolynomialAlgebraicClosure (c d : ℕ) (O : ValuationSubring K) (F : LieSubmoduleSubmoduleCondition_2 s N K) : Prop :=
  ∃ (F' : LieSubmoduleSubmoduleCondition_2 s N K) (g : GL (Fin N) (AlgebraicClosure K)), MvPolynomialSubtypeCondition c d O F' ∧
    map (algebraMap K (AlgebraicClosure K)) F' = aevalInProof g.val (map (algebraMap K (AlgebraicClosure K)) F)

def CoeffAlgebraMapCondition (k : Type) [Field k] [Algebra k L] (O : ValuationSubring L) (F : LieSubmoduleSubmoduleCondition_2 s N L) (g : GL (Fin N) L)
    (I : Fin N × Fin N → elimInr s N →₀ ℕ) : Prop := (∀ i j, g.val i j ∈ O ∧ (g⁻¹).val i j ∈ O) ∧
  (∀ q, (aevalInProof g.val F).coeff (I q) ∈ (algebraMap k L).range) ∧ O.valuation (matrixInProof_85 I (aevalInProof g.val F)).det = 1

def MatrixIsOpenCondition {k : Type} [Field k] [Algebra k ℂ] [Algebra k A] (δ : Fin p → Derivation k A A) (W : (A →ₐ[k] ℂ) → ℝ) :
    Prop := (∀ φ, 0 < W φ) ∧ ∀ (U : Set (Fin p → ℂ)) (Φ : (Fin p → ℂ) → A →ₐ[k] ℂ)
  (V : (Fin p → ℂ) → Matrix (Fin p) (Fin p) ℂ), IsOpen U → (∀ a, AnalyticOnNhd ℂ (fun y => Φ y a) U) →
  (∀ y ∈ U, (V y).det ≠ 0 ∧ ∀ a j, fderiv ℂ (fun y' => Φ y' a) y (Pi.single j 1) = ∑ i, V y j i * Φ y (δ i a)) →
    ContinuousOn (fun y => W (Φ y)) U ∧ ∀ y ∈ U, ∃ c > (0 : ℝ), ∀ᶠ y' in 𝓝 y, ∀ v,
      AnalyticAtExpCondition (fun t => W (Φ (y' + t • v))) 0 (c * ‖v‖ ^ 2)

def supportMonomial_17 {k : Type} [Field k] [Algebra k ℂ] [Algebra k A] (d : ℕ) (θ : AddSubmonoidIsFormCondition N (CardZModCondition s N d)) (F : LieSubmoduleSubmoduleCondition_2 s N A)
    (φ : A →ₐ[k] ℂ) (D : Derivation k A A) : ProjectiveVarietiesCarrier :=
  θ (toAffinePoint (φ : A →+* ℂ) (valueEqZero_11 d F)) (toAffinePoint (φ : A →+* ℂ) (valueEqZero_11 d (supportMonomial_4 D F)))

def maxLeRange {k : Type} [Field k] [Algebra k ℂ] [Algebra k A] (d : ℕ) (θ : AddSubmonoidIsFormCondition N (CardZModCondition s N d))
    (δ : Fin p → Derivation k A A) (F : LieSubmoduleSubmoduleCondition_2 s N A) (φ : A →ₐ[k] ℂ) : ℝ := matrixGram fun i => supportMonomial_17 d θ F φ (δ i)

def NumberFieldFinrankCondition_81 (c M : ℕ) [NumberField K] (F : LieSubmoduleSubmoduleCondition_2 s N K) : Prop :=
  ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra K L) (g : GL (Fin N) L), Module.finrank ℚ L ≤ c ∧
    ∀ α, CardNatAbsCondition (c * ((M : ℝ) * |(discr K : ℝ)|) ^ c) ((aevalInProof g.val (map (algebraMap K L) F)).coeff α)

end Defs

structure MvPolynomialCertIsHomogeneousData (s N c d : ℕ) where
  t : ℕ
  φ : Fin t → MvPolynomial (elimInr s N →₀ ℕ) ℤ
  good : ∀ (L : Type) [Field L] (O : ValuationSubring L) (F : LieSubmoduleSubmoduleCondition_2 s N L), SupportElimInrCondition d F →
    (MvPolynomialSubtypeCondition c d O F ↔ (∀ α, F.coeff α ∈ O) ∧ ∃ l, O.valuation (mvPolynomialElimInr_2 F (φ l)) = 1)
  arch : ∃ (B : ℝ) (e : ℕ), 0 < B ∧ ∀ (l) (F : LieSubmoduleSubmoduleCondition_2 s N ℂ) (R : ℝ), SupportElimInrCondition d F → 1 ≤ R → (∀ α, ‖F.coeff α‖ ≤ R) →
    ∀ x ∈ coneImpl (valueEqZero_11 d F), ‖x‖ = 1 → ∃ (ι : Fin c → CardZModCondition s N d) (κ : Fin c → Fin N),
      ‖mvPolynomialElimInr_2 F (φ l)‖ ≤ B * R ^ e * ‖eval x (adjugateEqPerm (valueEqZero_11 d F) ι κ)‖

def SmoothHypersurfacesCondition : Prop := ∀ s N c d, Nonempty (MvPolynomialCertIsHomogeneousData s N c d)

def AevalCondition_4 : Prop := ∀ (s N : ℕ) (A : Type) [CommRing A] (F : LieSubmoduleSubmoduleCondition_2 s N A), aevalInProof 1 F = F ∧
  (∀ g h, aevalInProof h (aevalInProof g F) = aevalInProof (g * h) F) ∧ (∀ (a : A) g, aevalInProof g (C a * F) = C a * aevalInProof g F) ∧
  (∀ d, SupportElimInrCondition d F → (∀ g, SupportElimInrCondition d (aevalInProof g F)) ∧ (∀ (a : A) g, aevalInProof (a • g) F = C (a ^ ((s + 1) * d)) * aevalInProof g F) ∧
    instMulActionInProof 1 F = C (((s + 1) * d : ℕ) : A) * F ∧ elimInrMonomial (fun α : elimInr_3 s N d => F.coeff α.1) = F) ∧
  (∀ d (x : elimInr_3 s N d → A), SupportElimInrCondition d (elimInrMonomial x) ∧ ∀ α, (elimInrMonomial x).coeff α.1 = x α) ∧
  (∀ (B : Type) [CommRing B] (f : A →+* B), (∀ g, map f (aevalInProof g F) = aevalInProof (g.map f) (map f F)) ∧
    (∀ Y, map f (instMulActionInProof Y F) = instMulActionInProof (Y.map f) (map f F)) ∧ (∀ I, matrixInProof_85 I (map f F) = (matrixInProof_85 I F).map f) ∧
    (∀ φ, mvPolynomialElimInr_2 (map f F) φ = f (mvPolynomialElimInr_2 F φ)) ∧ ∀ d, SupportElimInrCondition d F → SupportElimInrCondition d (map f F)) ∧
  (∀ Y I q, (instMulActionInProof Y F).coeff (I q) = ∑ r, matrixInProof_85 I F q r * Y r.1 r.2) ∧
  (∀ (g : GL (Fin N) A) Y, instMulActionInProof Y (aevalInProof g.val F) = aevalInProof g.val (instMulActionInProof (g.val * Y * (g⁻¹).val) F)) ∧
  (∀ (S : Subring A) (g : Matrix (Fin N) (Fin N) A), (∀ α, F.coeff α ∈ S) → (∀ i j, g i j ∈ S) →
    ∀ α, (aevalInProof g F).coeff α ∈ S) ∧
  ∀ (k : Type) [CommRing k] [Algebra k A] (D : Derivation k A A), (∀ α, (supportMonomial_4 D F).coeff α = D (F.coeff α)) ∧
    (∀ d, SupportElimInrCondition d F → SupportElimInrCondition d (supportMonomial_4 D F)) ∧ (∀ g : Matrix (Fin N) (Fin N) A, supportMonomial_4 D (aevalInProof g F) =
      aevalInProof g (supportMonomial_4 D F) + ∑ l, ∑ i, ∑ j, C (D (g i j)) * (X (l, j) * aevalInProof g (pderiv (l, i) F))) ∧
    ∀ g : GL (Fin N) A, supportMonomial_4 D (aevalInProof g.val F) = aevalInProof g.val (supportMonomial_4 D F) + instMulActionInProof ((g⁻¹).val * g.val.map D) (aevalInProof g.val F)

def ElimInrCoeffCondition : Prop := ∀ (s N d : ℕ), (∃ e : CardZModCondition s N d → (Fin N →₀ ℕ) → elimInr s N →₀ ℕ,
    (∀ γ ∈ elimInr_3 s N d, ∃ β α, e β α = γ) ∧
    ∀ (A : Type) [CommRing A] (F : LieSubmoduleSubmoduleCondition_2 s N A) β α, (valueEqZero_11 d F β).coeff α = F.coeff (e β α)) ∧
  ∀ (A : Type) [CommRing A] (F : LieSubmoduleSubmoduleCondition_2 s N A), SupportElimInrCondition d F → (∀ β, (valueEqZero_11 d F β).IsHomogeneous d) ∧
    (∀ g : GL (Fin N) A, Submodule.span A (Set.range (valueEqZero_11 d (aevalInProof g.val F))) =
      Submodule.span A (Set.range fun β => subst g.val (valueEqZero_11 d F β))) ∧
    ∀ Y β, valueEqZero_11 d (instMulActionInProof Y F) β - arithmeticActionImpl Y (valueEqZero_11 d F β) ∈ Submodule.span A (Set.range (valueEqZero_11 d F))

def IsHomogeneousInrGtCondition : Prop := ∀ (s N d : ℕ) (A : Type) [CommRing A] (G : Fin (s + 1) → AddSubmonoidSubmoduleCarrier N A), (∀ j, (G j).IsHomogeneous d) →
  SupportElimInrCondition d (inrGt_2 G) ∧ (∀ π : Equiv.Perm (Fin (s + 1)), rename (Prod.map π id) (inrGt_2 G) = Equiv.Perm.sign π • inrGt_2 G) ∧
  (∀ β, valueEqZero_11 d (inrGt_2 G) β ∈ Submodule.span A (Set.range G)) ∧
  (∀ α j, (inrGt_2 G).coeff α • G j ∈ Submodule.span A (Set.range (valueEqZero_11 d (inrGt_2 G)))) ∧
  (∀ α : Fin (s + 1) → Fin N →₀ ℕ, ∃ γ, (inrGt_2 G).coeff γ = (Matrix.of fun j l => (G j).coeff (α l)).det) ∧
  (∀ M : Matrix (Fin (s + 1)) (Fin (s + 1)) A, inrGt_2 (fun j => ∑ i, M j i • G i) = C M.det * inrGt_2 G) ∧
  (∀ (B : Type) [CommRing B] (f : A →+* B), map f (inrGt_2 G) = inrGt_2 (toAffinePoint f G)) ∧
  (∀ Y, instMulActionInProof Y (inrGt_2 G) = ∑ j, inrGt_2 (Function.update G j (arithmeticActionImpl Y (G j)))) ∧
  ∀ (k : Type) [CommRing k] [Algebra k A] (D : Derivation k A A),
    supportMonomial_4 D (inrGt_2 G) = ∑ j, inrGt_2 (Function.update G j (coeffIdentity_6 D (G j)))

def EtaleCoordinatesSourceCondition_2 : Prop := ∀ (s N n d a b : ℕ) (L : Type) [Field L] [CharZero L] (F : LieSubmoduleSubmoduleCondition_2 s N L), ArithmeticActionMvPolynomial n d a b F →
  ∃ G : Fin (s + 1) → AddSubmonoidSubmoduleCarrier N L, F = inrGt_2 G ∧ ∀ f, f ∈ Submodule.span L (Set.range G) ↔ f ∈ colLeSpan d F ∧ f.IsHomogeneous d

def CharZeroAevalCondition : Prop := ∀ (s N n d a b : ℕ) (K : Type) [Field K] [CharZero K] (F : LieSubmoduleSubmoduleCondition_2 s N K),
  (ArithmeticActionMvPolynomial n d a b F → (∀ g : GL (Fin N) K, ArithmeticActionMvPolynomial n d a b (aevalInProof g.val F) ∧ colLeSpan d (aevalInProof g.val F) = move g (colLeSpan d F)) ∧
    (∀ u : Kˣ, ArithmeticActionMvPolynomial n d a b (C (u : K) * F) ∧ colLeSpan d (C (u : K) * F) = colLeSpan d F) ∧ MvPolynomialSubtypeCondition (N - (n + 1)) d ⊤ F) ∧
  ∀ (L : Type) [Field L] (φ : K →+* L), ArithmeticActionMvPolynomial n d a b (map φ F) ↔ ArithmeticActionMvPolynomial n d a b F

def IsDomainCharZeroCondition : Prop := ∀ (s N n d a b : ℕ) (A E : Type) [CommRing A] [IsDomain A] [CharZero A] [Field E] [Algebra A E]
  [IsFractionRing A E] (F : LieSubmoduleSubmoduleCondition_2 s N A), SupportElimInrCondition d F →
    ProjectiveVarietiesCondition_14 A fun _ _ φ => ArithmeticActionMvPolynomial n d a b (map φ F) → ArithmeticActionMvPolynomial n d a b (map (algebraMap A E) F)

def ValuationSubringAevalCondition_3 : Prop := ∀ (s N c d : ℕ) (L : Type) [Field L] (O : ValuationSubring L) (F : LieSubmoduleSubmoduleCondition_2 s N L) (g : GL (Fin N) L),
  SupportElimInrCondition d F → (∀ i j, g.val i j ∈ O ∧ (g⁻¹).val i j ∈ O) → MvPolynomialSubtypeCondition c d O F → MvPolynomialSubtypeCondition c d O (aevalInProof g.val F)

def TangentImpl : Prop := ∀ (s N n d a b : ℕ) (k E : Type) [Field k] [Field E] [CharZero E] [Algebra k E] (F : LieSubmoduleSubmoduleCondition_2 s N E)
  (D : Derivation k E E), ArithmeticActionMvPolynomial n d a b F → AbsoluteValueCastCondition (valueEqZero_11 d F) (valueEqZero_11 d (supportMonomial_4 D F)) → ∃ Y, supportMonomial_4 D F = instMulActionInProof Y F

def CharZeroIsAlgClosedCondition_22 : Prop := ∀ (s N c d : ℕ) (k L : Type) [Field k] [CharZero k] [Field L] [IsAlgClosed L] [Algebra k L]
  (O : ValuationSubring L) (F : LieSubmoduleSubmoduleCondition_2 s N L), Over k O → MvPolynomialSubtypeCondition c d O F → ∃ g I, CoeffAlgebraMapCondition k O F g I

def ValuationSubringMvPolynomial_3 : Prop := ∀ (s N : ℕ) (k L : Type) [Field k] [Field L] [Algebra k L] (O : ValuationSubring L)
  (F : LieSubmoduleSubmoduleCondition_2 s N L) (g : GL (Fin N) L) (I : Fin N × Fin N → elimInr s N →₀ ℕ), CoeffAlgebraMapCondition k O F g I →
  (∀ α, F.coeff α ∈ O) → (∀ α, ∃ c : (elimInr s N →₀ ℕ) → L, (∀ β, c β ∈ O) ∧ ∀ D : Derivation k L L,
      D ((aevalInProof g.val F).coeff α) = ∑ β ∈ F.support, c β * D (F.coeff β)) ∧
    (∀ D : Derivation k L L, supportMonomial_4 D F = 0 → ∀ i j, D (g.val i j) = 0) ∧
    ∀ (D : Derivation k L L) Y, supportMonomial_4 D (aevalInProof g.val F) = instMulActionInProof Y (aevalInProof g.val F) → supportMonomial_4 D (aevalInProof g.val F) = 0

def Base : Prop := ∀ (s N c d : ℕ) (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (F : LieSubmoduleSubmoduleCondition_2 s N K),
  MvPolynomialSubtypeCondition c d ⊤ (map (algebraMap K (AlgebraicClosure K)) F) →
  ∃ (p : ℕ) (τ : Fin p → K) (g : GL (Fin N) (AlgebraicClosure K)) (I : Fin N × Fin N → elimInr s N →₀ ℕ),
    AlgebraicIndependent k τ ∧ CoeffAlgebraMapCondition k ⊤ (map (algebraMap K (AlgebraicClosure K)) F) g I ∧
      ∀ D : Derivation k (AlgebraicClosure K) (AlgebraicClosure K), (∀ a, D (algebraMap K _ (τ a)) = 0) ↔
        supportMonomial_4 D (aevalInProof g.val (map (algebraMap K (AlgebraicClosure K)) F)) = 0

def CharZeroValuationSubringCondition_5 : Prop := ∀ (s N c d : ℕ) (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (F : LieSubmoduleSubmoduleCondition_2 s N K)
  (𝒯 : Set (Set K)), SupportElimInrCondition d F → 𝒯.Finite →
  (∀ T ∈ 𝒯, ∀ O : ValuationSubring K, Over k O → T ⊆ O → MvPolynomialAlgebraicClosure c d O F) →
    ∃ (q : ℕ) (g : Fin q → GL (Fin N) (AlgebraicClosure K)),
      (∀ j, ∃ I, CoeffAlgebraMapCondition k ⊤ (map (algebraMap K (AlgebraicClosure K)) F) (g j) I) ∧
      ∀ O : ValuationSubring (AlgebraicClosure K), Over k O → (∃ T ∈ 𝒯, T ⊆ O.comap (algebraMap K _)) → ∃ j,
        MvPolynomialSubtypeCondition c d O (aevalInProof (g j).val (map (algebraMap K (AlgebraicClosure K)) F)) ∧
        ∃ (q' : ℕ) (z : Fin q' → K), (∀ i, (O.comap (algebraMap K _)).valuation (z i) = 1) ∧
          ∀ α, ∃ c : Fin q' → AlgebraicClosure K, (∀ i, c i ∈ O) ∧
            ∀ D : Derivation k (AlgebraicClosure K) (AlgebraicClosure K),
              D ((aevalInProof (g j).val (map (algebraMap K (AlgebraicClosure K)) F)).coeff α) =
                ∑ i, c i * (D (algebraMap K _ (z i)) / algebraMap K _ (z i))

end ProjectiveVarieties
