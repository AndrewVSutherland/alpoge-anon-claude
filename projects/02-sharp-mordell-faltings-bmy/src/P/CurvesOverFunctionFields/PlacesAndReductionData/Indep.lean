import P.CurvesOverFunctionFields.PlacesAndReductionData.GeneralPosition

noncomputable section

namespace Arithmetic.ModuliHeights.HeightDuality

open FunctionFieldCurves IntermediateField Module Set
open scoped NNReal

def FormCondition : Prop := ∀ (F M : Type) [Field F] [Field M] [Algebra F M] (v : Valuation M ℝ≥0), SourceContDiffAtCondition F v →
  (∀ (ι : Type) (f : ι → M), (∀ i, f i ≠ 0) → Function.Injective (fun i => v (f i)) → LinearIndependent F f) ∧
    ∀ z, z ≠ 0 → IsAlgebraic F z → v z = 1

def PolyIsHomogeneousCondition : Prop := ∀ (M σ : Type) [Field M] (v : Valuation M ℝ≥0) (q : σ → ℝ≥0), (∀ i, q i ≠ 0) →
  ∃ w : Valuation (MvPolynomial σ M) ℝ≥0, ∀ P, w P = P.support.sup fun α => v (P.coeff α) * α.prod fun i n => q i ^ n

def AlgebraicIndependentCondition_2 : Prop := ∀ (F M σ : Type) [Field F] [Field M] [Algebra F M] (x : σ → M) (q : σ → ℝ≥0),
  AlgebraicIndependent F x → (∀ i, q i ≠ 0) → ∃ v, SourceContDiffAtCondition F v ∧ ∀ i, v (x i) = q i

def MatrixIndepConditionFilterPrimesData : Prop := ∀ (M : Type) [Field M] (A B : Finset M), ∃ S, A ⊆ S ∧ B ⊆ S ∧ isAlgClosedIsLocalRing id S = isAlgClosedIsLocalRing id A + isAlgClosedIsLocalRing id B

def SubmoduleMvPolynomialCondition : Prop := ∀ (F M : Type) [Field F] [Field M] [Algebra F M] (A B : Finset M), AtTopDimCondition F A →
  ∃ c : ℕ, c • isAlgClosedIsLocalRing id A - isAlgClosedIsLocalRing id B ∈ EffectiveFormImpl F

def EffectiveFormCondition_4 : Prop := ∀ (F M : Type) [Field F] [Field M] [Algebra F M] (η : Finset M → ℝ), AlgebraMapCondition_22 F η →
  (∀ A B S, isAlgClosedIsLocalRing id S = isAlgClosedIsLocalRing id A + isAlgClosedIsLocalRing id B → η S = η A + η B) ∧ ∀ A B, isAlgClosedIsLocalRing id B - isAlgClosedIsLocalRing id A ∈ EffectiveFormImpl F → η A ≤ η B

def RangeBoundTopCondition_2 : Prop := ArithmeticCondition_410 fun F M E _ _ _ _ _ _ _ => ∀ (ι : Type) (a : ι → M) (s : Finset ι) (w : ι → E),
  AlgebraicIndependent M w → ∀ φ (r : ℕ) (f : Fin r → M) (c : Fin r → MvPolynomial (Option ι) F),
    (∀ l, f l ∈ ValuationMvPolynomialCondition F φ) → ∑ l, MvPolynomial.aeval
      (fun o : Option ι => o.elim (∑ i ∈ s, w i * algebraMap M E (a i)) w) (c l) * algebraMap M E (f l) = 0 →
      ∃ Q : MvPolynomial (Option ι) M, (∀ α, Q.coeff α ∈ ValuationMvPolynomialCondition F (φ - isAlgClosedIsLocalRing a s)) ∧
        ∑ l, MvPolynomial.map (algebraMap F M) (c l) * .C (f l) = (.X none - ∑ i ∈ s, .X (some i) * .C (a i)) * Q

def MatrixTranslateIsSymmPhaseCases : Prop := ArithmeticCondition_410 fun F M E _ _ _ _ _ _ _ => ∀ (ι : Type) (a : ι → M) (s : Finset ι) (w : ι → E) (y : E),
  y = ∑ i ∈ s, w i * algebraMap M E (a i) → AlgebraicIndependent M w →
  AlgebraicIndependent F (fun o : Option ι => o.elim y w) → ∀ φ d e, IdealIsPrimeCondition F (ValuationMvPolynomialCondition F (φ - isAlgClosedIsLocalRing a s)) d →
    IdealIsPrimeCondition (adjoin F (insert y (range w))) (algebraMap M E '' ValuationMvPolynomialCondition F φ) e → IdealIsPrimeCondition F (ValuationMvPolynomialCondition F φ) (d + e)

def AlgebraicIndependentCondition_3 (m : ℕ) : Prop := ArithmeticCondition_410 fun F M E _ _ _ _ _ _ _ => ∀ (ι : Type) (a : ι → M) (s : Finset ι)
  (W : Fin m × ι → E), AlgebraicIndependent M W → snocLast F (mvPolynomialEqAeval W a fun _ => s) → ∀ n : ℕ,
    IdealIsPrimeCondition F (ValuationMvPolynomialCondition F (n • isAlgClosedIsLocalRing a s)) (asIdealEqP F (mvPolynomialEqAeval W a fun _ => s) * (n + m).choose m)

def AlgebraicIndependentConsCondition (m : ℕ) : Prop := ArithmeticCondition_410 fun F M E _ _ _ _ _ _ _ => ∀ (ι : Type) (a : ι → M) (s₀ s : Finset ι)
  (W : Fin (m + 1) × ι → E), AlgebraicIndependent M W → snocLast F (mvPolynomialEqAeval W a (Fin.cons s₀ fun _ => s)) →
    ∀ (n : ℕ) φ d, φ ≤ n • isAlgClosedIsLocalRing a s → IdealIsPrimeCondition F (ValuationMvPolynomialCondition F (φ - isAlgClosedIsLocalRing a s₀)) d →
      IdealIsPrimeCondition F (ValuationMvPolynomialCondition F φ) (d + asIdealEqP F (mvPolynomialEqAeval W a (Fin.cons s₀ fun _ => s)) * (n + m).choose m)

def ArithmeticCondition_315 : Prop := ∀ m, AlgebraicIndependentCondition_3 m → AlgebraicIndependentConsCondition m

def ArithmeticCondition_244 : Prop := AlgebraicIndependentCondition_3 0 ∧ ∀ m, AlgebraicIndependentConsCondition m → AlgebraicIndependentCondition_3 (m + 1)

def Lift : Prop := ∀ (M σ : Type) [Field M], (∃ (E : Type) (_ : Field E) (_ : Algebra M E) (W : σ → E), GeneralPositionImpl M W) ∧
  ∀ (E : Type) [Field E] [Algebra M E] (W W' : σ → E), GeneralPositionImpl M W → GeneralPositionImpl M W' → ∃ τ : E ≃ₐ[M] E, ∀ p, τ (W p) = W' p

def IntermediateFieldAlgebraicCondition_2 : Prop := ∀ (F M σ τ : Type) [Field F] [Field M] [Algebra F M] [Fintype σ] [Fintype τ] (z : σ → M)
  (y : τ → M), AlgebraicIndependent F z → (∀ i, IsAlgebraic (adjoin F (range y)) (z i)) →
    Fintype.card σ ≤ Fintype.card τ

def AppSubMatrixDistribSMulData : Prop := ∀ (F M : Type) [Field F] [Field M] [Algebra F M],
  ((⊤ : IntermediateField F M).FG → ∃ (m : ℕ) (x : Fin m → M), snocLast F x) ∧
    ∀ (m : ℕ) (x y : Fin m → M), snocLast F x → AlgebraicIndependent F y → snocLast F y

def RangeBoundTopCondition_4 : Prop := ArithmeticCondition_410 fun F M E _ _ _ _ _ _ _ => ∀ (σ τ : Type) (x : σ → M) (W : τ → E), snocLast F x → GeneralPositionImpl M W →
  snocLast (adjoin F (range W)) fun i => algebraMap M E (x i)

def ArithmeticCondition_19 : Prop := ArithmeticCondition_410 fun F M E _ _ _ _ _ _ _ => ∀ (ι : Type) (m : ℕ) (W : Fin m × ι → E) (a : ι → M)
  (A : Fin m → Finset ι) (j : Fin m), GeneralPositionImpl M W → IsAlgebraic (adjoin F (mvPolynomialEqAeval W a A '' {.inr j}ᶜ)) (mvPolynomialEqAeval W a A (.inr j)) →
    ∀ i ∈ A j, IsAlgebraic (adjoin F (mvPolynomialEqAeval W a A '' {.inr j}ᶜ)) (algebraMap M E (a i))

def LeadInlCarrier : Prop := ArithmeticCondition_410 fun F M E _ _ _ _ _ _ _ => ∀ (m : ℕ) (x : Fin m → M) (W : Fin m × M → E)
  (A : Fin m → Finset M), snocLast F x → GeneralPositionImpl M W → (∀ j, AtTopDimCondition F (A j)) →
    AlgebraicIndependent (adjoin F (range W)) fun j => mvPolynomialEqAeval W id A (.inr j)

def Indep : Prop := ArithmeticCondition_410 fun F M E _ _ _ _ _ _ _ => ∀ (m : ℕ) (x : Fin m → M) (W : Fin m × M → E)
  (A : Fin m → Finset M), snocLast F x → GeneralPositionImpl M W → (∀ j, AtTopDimCondition F (A j)) → snocLast F (mvPolynomialEqAeval W id A)

def EquivPermCondition_2 : Prop := ArithmeticCondition_410 fun F M E _ _ _ _ _ _ _ => ∀ (ι : Type) (m : ℕ) (W : Fin m × ι → E) (a : ι → M)
  (A : Fin m → Finset ι) (σ : Equiv.Perm (Fin m)), GeneralPositionImpl M W → asIdealEqP F (mvPolynomialEqAeval W a (A ∘ σ)) = asIdealEqP F (mvPolynomialEqAeval W a A)

def RealRangeCondition : Prop := ArithmeticCondition_410 fun F M E _ _ _ _ _ _ _ => ∀ (N : IntermediateField F E),
  (∀ S : Set E, S ⊆ N → adjoin M S = ⊤ → FiniteDimensional N E → SrcCompatAevalIffTgtData N (range (algebraMap M E)) (finrank N E)) ∧
    ∀ (S : Set M) (d : ℕ), SrcCompatAevalIffTgtData N (Submodule.span N (algebraMap M E '' S) : Set E) d → SrcCompatAevalIffTgtData F S d

def InjectiveCondition_4 : Prop := ∀ m n : ℕ, ∃ α : Fin ((n + m).choose m) → Fin m →₀ ℕ, Function.Injective α ∧ ∀ i, ∑ j, α i j ≤ n

def SubmoduleCondition : Prop := ArithmeticCondition_410 fun F M E _ _ _ _ _ _ _ => ∀ (m : ℕ) (W : Fin m × M → E) (A : Finset M), GeneralPositionImpl M W →
  AtTopDimCondition F A → snocLast F (mvPolynomialEqAeval W id fun _ => A) → ∃ c : ℕ, ∀ n : ℕ,
    SrcCompatAevalIffTgtData F (ValuationMvPolynomialCondition F ((n + c) • isAlgClosedIsLocalRing id A)) (asIdealEqP F (mvPolynomialEqAeval W id fun _ => A) * (n + m).choose m)

def CharZeroIntermediateFieldCondition : Prop := ∀ (F E ι : Type) [Field F] [Field E] [Algebra F E] (a w : ι → E) (s : Finset ι)
  (v : Valuation E ℝ≥0), AlgebraicIndependent F w → (∀ i j, Transcendental F (a i) → IsAlgebraic F⟮a i⟯ (a j)) →
    SourceContDiffAtCondition (adjoin F (range w)) v → 1 ⊔ v (∑ i ∈ s, w i * a i) = size (fun i => v (a i)) s

def AlgebraicIndependentAdjoinCondition_4 : Prop := ArithmeticCondition_410 fun F M E _ _ _ _ _ _ _ => ∀ (r : ℕ) (x : Fin (r + 1) → M) (S : Set E) (z : Fin r → E),
  snocLast F x → AlgebraicIndependent (adjoin F S) z → (∀ j, z j ∈ adjoin M S) → ∀ u u' : M,
    Transcendental (adjoin F (S ∪ range z)) (algebraMap M E u) →
      IsAlgebraic (adjoin F (S ∪ range z))⟮algebraMap M E u⟯ (algebraMap M E u')

def ValuationAlgebraicIndependent : Prop := ArithmeticCondition_410 fun F M E _ _ _ _ _ _ _ => ∀ (r : ℕ) (x : Fin (r + 1) → M) (W : Fin (r + 1) × M → E)
  (A : Fin (r + 1) → Finset M) (v : Valuation E ℝ≥0), snocLast F x → AlgebraicIndependent F (mvPolynomialEqAeval W id A) →
    SourceContDiffAtCondition (adjoin F (mvPolynomialEqAeval W id A '' {.inr 0}ᶜ)) v →
      1 ⊔ v (mvPolynomialEqAeval W id A (.inr 0)) = size (fun a => v (algebraMap M E a)) (A 0)

def TranscendentalFinrankCondition : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), ElimInrCondition L t → ∀ (N : GenElimCondition L t),
  ∀ y ∈ N.1, Transcendental L y → finrank L⟮t⟯ N.1 * eNNRealLeBall (fun b : FieldPointAbsoluteValueStrictData L t => Real.log (1 ⊔ b.1 y : ℝ≥0)) =
    L⟮y⟯.relfinrank (N.1.restrictScalars L)

def CharZeroIsAlgClosedCondition_69 : Prop := ∀ (F Ω : Type) [Field F] [Field Ω] [Algebra F Ω] [CharZero F] [IsAlgClosed Ω]
  (A B : IntermediateField F Ω), A ≤ B → Algebra.IsAlgebraic A Ω →
    A.relfinrank B = B.fixingSubgroup.relIndex A.fixingSubgroup

def SubgroupRelIndexCondition_2 : Prop := ∀ (G Γ : Type) [Group G] [Group Γ] (ρ : G →* Γ) (H S : Subgroup G), H ≤ S → S.map ρ = ⊤ →
  H.relIndex S = (H.map ρ).index * (H ⊓ ρ.ker).relIndex (S ⊓ ρ.ker)

def ValuationSubringFintyCondition : Prop := ArithmeticCondition_410 fun F L Ω _ _ _ _ _ _ _ => IsAlgClosed Ω → ∀ y : Ω, Transcendental L y →
  Algebra.IsAlgebraic L⟮y⟯ Ω → ∀ σ : L ≃ₐ[F] L, ∃ τ : Ω ≃ₐ[F] Ω, τ y = y ∧
    ∀ l, τ (algebraMap L Ω l) = algebraMap L Ω (σ l)

def CardCarrier : Prop := ArithmeticCondition_410 fun F E Ω _ _ _ _ _ _ _ => CharZero F → IsAlgClosed Ω → Algebra.IsAlgebraic E Ω →
  ∃ c : ℕ, ∀ y : E, Transcendental F y → Algebra.IsAlgebraic F⟮y⟯ E → finrank F⟮y⟯ E =
    c * (algebraicClosure F Ω)⟮algebraMap E Ω y⟯.relfinrank (adjoin (algebraicClosure F Ω) (range (algebraMap E Ω)))

def IdealInrBoundCondition_2 : Prop := ArithmeticCondition_410 fun F E Ω _ _ _ _ _ _ _ => CharZero F → IsAlgClosed Ω → Algebra.IsAlgebraic E Ω →
  ∀ t : E, Transcendental F t → FiniteDimensional F⟮t⟯ E → ElimInrCondition (algebraicClosure F Ω) (algebraMap E Ω t) ∧
    ∀ y : E, Transcendental F y → FiniteDimensional F⟮y⟯ E → (finrank F⟮y⟯ E : ℝ) = finrank F⟮t⟯ E *
      eNNRealLeBall fun b : FieldPointAbsoluteValueStrictData (algebraicClosure F Ω) (algebraMap E Ω t) => Real.log (1 ⊔ b.1 (algebraMap E Ω y) : ℝ≥0)

def NumberFieldMvPolynomialCondition_9 : Prop := ArithmeticCondition_410 fun F M E _ _ _ _ _ _ _ => CharZero F → ∀ (r : ℕ) (x : Fin (r + 1) → M)
  (W : Fin (r + 1) × M → E) (A : Fin r → Finset M), snocLast F x → GeneralPositionImpl M W → (∀ j, AtTopDimCondition F (A j)) →
    ∃ (η : Finset M → ℝ) (γ : ℝ), AlgebraMapCondition_22 F η ∧ 0 < γ ∧ ∀ B, AtTopDimCondition F B → (asIdealEqP F (mvPolynomialEqAeval W id (Fin.cons B A)) : ℝ) = γ * η B

def DegSubSummableDegData : Prop := ∀ (F M : Type) [Field F] [Field M] [Algebra F M] [CharZero F] (r : ℕ) (x : Fin (r + 1) → M),
  snocLast F x → ∃ I : (Fin (r + 1) → Finset M) → ℕ, SubmoduleBddAboveCondition F I

end Arithmetic.ModuliHeights.HeightDuality
