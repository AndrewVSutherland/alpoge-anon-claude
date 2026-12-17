import P.ShafarevichVarieties.AlternantForms.Regular
import P.TranscendenceValuations.TranscendenceBasisValuations.IsLocalHomAdjoin

noncomputable section

open MvPolynomial SmoothHypersurfaces

namespace ProjectiveVarieties

structure IsPointInProof {N n : ℕ} {E R J : Type} [Field E] [Field R] [Algebra E R] (G : J → AddSubmonoidSubmoduleCarrier N E) (l : Fin N)
    (S : Fin n → Fin N) (x : Fin N → R) (D : Fin n → Derivation E R R) : Prop where
  specIdentity : FilterCondition G x
  one : x l = 1
  top : IntermediateField.adjoin E (Set.range x) = ⊤
  frame : UniformBounds.subringInProof_4 (x ∘ S) D

def IrredImpl : Prop := ∀ (s N n d a b : ℕ) (K : Type) [Field K] [CharZero K] (F : LieSubmoduleSubmoduleCondition_2 s N K), ArithmeticActionMvPolynomial n d a b F →
  IdealMvPolynomialCutMoveData n d a b (colLeSpan d F)

def ValuationMvPolynomialCondition_2 : Prop := ∀ (N n d a b : ℕ) (E J : Type) [Field E] [CharZero E] [Fintype J] (G : J → AddSubmonoidSubmoduleCarrier N E),
  (∀ j, (G j).IsHomogeneous d) → IdealMvPolynomialCutMoveData n d a b (inrBound (gen G)) → ∃ (R : Type) (_ : Field R) (_ : Algebra E R) (l : Fin N)
    (S : Fin n → Fin N) (x : Fin N → R) (D : Fin n → Derivation E R R), IsPointInProof G l S x D

def CharZeroIsHomogeneousCondition_4 (Q : ∀ (N n _d : ℕ) (E R J : Type) [Field E] [Field R] [Algebra E R] (_ : J → AddSubmonoidSubmoduleCarrier N E) (_ : Fin N)
    (_ : Fin n → Fin N) (_ : Fin N → R) (_ : Fin n → Derivation E R R), Prop) : Prop :=
  ∀ (N n d : ℕ) (E R J : Type) [Field E] [CharZero E] [Field R] [Algebra E R] [Fintype J] (G : J → AddSubmonoidSubmoduleCarrier N E) l S
    (x : Fin N → R) D, (∀ j, (G j).IsHomogeneous d) → IsPointInProof G l S x D → Q N n d E R J G l S x D

def InrBoundGenCondition : Prop := CharZeroIsHomogeneousCondition_4 fun _ n d E R _ _ _ _ G _ _ _ _ => ∀ a b, IdealMvPolynomialCutMoveData n d a b (inrBound (gen G)) → UniformBounds.NumberFieldHeightOneSpectrum E R

def GenValuationSubringCondition : Prop := CharZeroIsHomogeneousCondition_4 fun N n _ E R _ _ _ _ G l S x D => ∀ a b e γ, IsHomogeneousEvalCondition n a b e (gen G) γ →
  (∀ (k : ℕ) (f : AddSubmonoidSubmoduleCarrier N E) (O : ValuationSubring R), f.IsHomogeneous (b * k) → Over E O →
    UniformBounds.BoundedByJacobianPower D O (a * k) (aeval x f / aeval x (gam γ l S) ^ k) 1) ∧ (0 < a → 0 < b → GT.GeneralType E R)

def CharZeroSubalgebraCondition_7 (Q : ∀ (k L : Type) [Field k] [Field L] [Algebra k L] (_ : Subalgebra k L), Prop) : Prop :=
  ∀ (k L : Type) [Field k] [CharZero k] [Field L] [Algebra k L] (B : Subalgebra k L) [IsFractionRing B L], B.FG → Q k L B

def IntegralClosureCondition : Prop := CharZeroSubalgebraCondition_7 fun _ L _ _ _ B => Module.Finite B (integralClosure B L)

def DerivationIsIntegralCondition : Prop := CharZeroSubalgebraCondition_7 fun k L _ _ _ B => ∀ D : Derivation k L L, (∀ x ∈ B, D x ∈ B) →
  ∀ x, IsIntegral B x → IsIntegral B (D x)

def OpensDifferentiableAtToMulData : Prop := CharZeroSubalgebraCondition_7 fun k L _ _ _ B => ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (D : σ → Derivation k L L) (m : ℕ)
  (g : L), (∀ i, ∀ x ∈ B, D i x ∈ B) → UniformBounds.TwoFamGenSymData D m (fun _ => 1) g → IsIntegral B g

def Integral : Prop := ∀ (N n d a b e q m : ℕ) (k A L J T I : Type) [Field k] [CharZero k] [CommRing A] [Field L]
  [Algebra k L] [Fintype J] [Fintype T] [DecidableEq T] [Fintype I] [DecidableEq I] (φ : A →+* L) (G : J → AddSubmonoidSubmoduleCarrier N A)
  (γ : singleIdentityLeD N n a A) (l : Fin N) (S : Fin n → Fin N) (t : T → L) (y : Fin q → L) (x : I → Fin N → L)
  (D : T ⊕ I × Fin n → Derivation k L L) (g : L), (∀ j, (G j).IsHomogeneous d) → IsHomogeneousEvalCondition n a b e (gen G) γ →
  (∀ i, subringInProof_3 (gen G) φ (x i) ∧ x i l = 1) → (∀ c, φ c ∈ Algebra.adjoin k (Set.range y)) →
  (∀ i, (∀ u, D (.inl u) (y i) ∈ Algebra.adjoin k (Set.range y)) ∧ ∀ u, D (.inr u) (y i) = 0) →
  IntermediateField.adjoin k (Set.range y ∪ Set.range fun u : I × Fin N => x u.1 u.2) = ⊤ →
  UniformBounds.subringInProof_4 (Sum.elim t fun u => x u.1 (S u.2)) D → UniformBounds.TwoFamGenSymData D m (fun _ => 1) g →
    ∀ (O : ValuationSubring L) (l' : I → Fin N), Over k O → (∀ i, y i ∈ O) →
      (∀ i, x i (l' i) ≠ 0 ∧ ∀ j, x i j / x i (l' i) ∈ O) →
        g ^ a * (∏ i, eval₂ φ (x i) (gam γ l S) / x i (l' i) ^ b) ^ m ∈ O

def GenUniformBoundsCondition : Prop := CharZeroIsHomogeneousCondition_4 fun N n _ E _ _ _ _ _ G l S x D => ∀ a b e γ, 0 < a → 0 < b →
  SubringGenCondition_2 (N - (n + 1)) G → IsHomogeneousEvalCondition n a b e (gen G) γ → ∃ k₀, ∀ k ≥ k₀, ∀ g, UniformBounds.TwoFamGenSymData D (a * k) (fun _ => 1) g →
    ∃ f : AddSubmonoidSubmoduleCarrier N E, f.IsHomogeneous (b * k) ∧ aeval x f = g * aeval x (gam γ l S) ^ k

def CoeffFrameCondition : Prop := ∀ (s N n d a b : ℕ) (k E R : Type) [Field k] [CharZero k] [Field E] [Field R] [Algebra k E]
  [Algebra E R] (F F' : LieSubmoduleSubmoduleCondition_2 s N E) (l l' : Fin N) (S S' : Fin n → Fin N) (x x' : Fin N → R) D D' (δ : Derivation k E E),
  0 < a → 0 < b → ArithmeticActionMvPolynomial n d a b F → ArithmeticActionMvPolynomial n d a b F' → IsPointInProof (valueEqZero_11 d F) l S x D → IsPointInProof (valueEqZero_11 d F') l' S' x' D' →
    supportMonomial_4 δ F = 0 → ∃ Y, supportMonomial_4 δ F' = instMulActionInProof Y F'

def AlgebraMapIntermediateFieldCondition {E R Ω R' : Type} [Field E] [Field R] [Field Ω] [Field R'] [Algebra E R] [Algebra Ω R'] (φ : E →+* Ω)
    (j : R →+* R') : Prop := (∀ c, j (algebraMap E R c) = algebraMap Ω R' (φ c)) ∧
  IntermediateField.adjoin Ω (Set.range j) = ⊤ ∧ Algebra.trdeg Ω R' = Algebra.trdeg E R

def ValuationFilterCondition_2 : Prop := ∀ (E R : Type) [Field E] [CharZero E] [Field R] [Algebra E R] (r : ℕ) (ψ : Fin r → R),
  UniformBounds.NumberFieldHeightOneSpectrum E R → UniformBounds.IsHomogeneousBindCondition E ψ → ∃ s₀, ∀ (L Ω I : Type) [Field L] [Algebra E L] [Field Ω] [Fintype I]
    (ι : I → R →ₐ[E] L) (i j : L →+* Ω) (g : Matrix (Fin r) (Fin r) Ω), s₀ ≤ Fintype.card I → UniformBounds.PadicAlgClCondition ι → g.det ≠ 0 →
    (∀ z, ∃ c : Ω, (fun u => j (ι z (ψ u))) = c • g.mulVec fun u => i (ι z (ψ u))) →
      ∃ (R' : Type) (_ : Field R') (_ : Algebra Ω R') (i' j' : R →+* R'),
        AlgebraMapIntermediateFieldCondition (i.comp (algebraMap E L)) i' ∧ AlgebraMapIntermediateFieldCondition (j.comp (algebraMap E L)) j'

def UniformBoundsIsPointCondition : Prop := CharZeroIsHomogeneousCondition_4 fun _ _ _ E R _ _ _ _ G l S x _ => ∀ (Ω R' : Type) [Field Ω] [Field R'] [Algebra Ω R']
  (φ : E →+* Ω) (j : R →+* R'), UniformBounds.NumberFieldHeightOneSpectrum E R → AlgebraMapIntermediateFieldCondition φ j → ∃ D', IsPointInProof (toAffinePoint φ G) l S (j ∘ x) D'

def UniformBoundsAlgebraicNumbers_2 (E R : Type) [Field E] [Field R] [Algebra AlgebraicNumbersImpl E] [Algebra E R] : Prop := ∀ (r : ℕ) (ψ : Fin r → R),
  UniformBounds.IsHomogeneousBindCondition E ψ → ∃ s₀, UniformBounds.CharZeroCondition_3 AlgebraicNumbersImpl E R (Fin s₀ × Fin r) fun L _ _ _ _ ι =>
    ∀ w : E, IsAlgebraic (UniformBounds.Φ AlgebraicNumbersImpl ψ ι) (algebraMap E L w)

def IsPointUniformBoundsCondition : Prop := AlgebraicNumbersDerivationCondition_2 fun _ N n d _ _ _ E _ _ _ _ F => ∀ (R : Type) [Field R] [Algebra E R] (l : Fin N)
  (S : Fin n → Fin N) (x : Fin N → R) D, IsPointInProof (valueEqZero_11 d F) l S x D → UniformBounds.NumberFieldHeightOneSpectrum E R → UniformBoundsAlgebraicNumbers_2 E R

def IsAlgebraicIntermediateField : Prop := ∀ (k K ι κ : Type) [Field k] [Field K] [Algebra k K] [Fintype ι] [Fintype κ] (z : ι → K) (w : κ → K),
  (∀ i, IsAlgebraic (IntermediateField.adjoin k (Set.range z)) (w i)) → ∃ (P : MvPolynomial ι k) (l : ℕ), 0 < l ∧
    aeval z P ≠ 0 ∧ ∀ O : ValuationSubring K, Over k O → O.valuation (aeval z P) * UniformBounds.ht w O ≤ UniformBounds.ht z O ^ l

def UniformBoundsAlgebraicNumbers : Prop := UniformBounds.IsAlgClosedIsTranscendenceBasis AlgebraicNumbersImpl fun E R _ _ _ _ _ _ _ _ _ _ _ _ t y _ => UniformBoundsAlgebraicNumbers_2 E R → ∀ (q κ : ℕ) (w : Fin q → E),
  ∃ (r M : ℕ) (L : Type) (_ : Field L) (_ : Algebra E L) (_ : Algebra AlgebraicNumbersImpl L) (_ : IsScalarTower AlgebraicNumbersImpl E L)
    (ι : Fin r → R →ₐ[E] L) (s : L), 0 < M ∧ UniformBounds.PadicAlgClCondition ι ∧ s ≠ 0 ∧ ∀ D, UniformBounds.subringInProof_4 (k := AlgebraicNumbersImpl) (UniformBounds.Z t y ι) D →
      ∀ i, UniformBounds.TwoFamGenSymData D M (fun _ => 1) (s * (algebraMap E L (ackMembership w i) ^ κ) ^ M)

def SubmonoidMatrixSubmoduleIdealData : Prop := UniformBounds.FrameElimCondition_2 fun k L σ _ _ _ _ _ _ D => ∀ (M : ℕ) (s : L), 0 < M → ∃ (L' : Type) (_ : Field L')
  (_ : Algebra L L') (_ : Algebra k L') (_ : IsScalarTower k L L') (D' : σ → Derivation k L' L') (ω : L'),
    FiniteDimensional L L' ∧ ω ^ M = algebraMap L L' s ∧ (∀ i x, D' i (algebraMap L L' x) = algebraMap L L' (D i x)) ∧
      ∀ h : L, UniformBounds.TwoFamGenSymData D M (fun _ => 1) (s * h ^ M) → RegularImpl D' (ω * algebraMap L L' h)

end ProjectiveVarieties
