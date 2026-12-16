import P.PointedCurveHeights.CurvesDiscsAndForms.Small
import P.PointedCurveHeights.CurvesDiscsAndForms.IsDisc

noncomputable section

open scoped LaurentSeries
open IsLocalRing

namespace Arithmetic.MilnorWood.GenusImpl
open HahnSeries (single)

variable {R : Type} [CommRing R] {g : ℕ}

def MvPolynomialPolynomialConstBallData.instMulIdentityCard (C : MvPolynomialPolynomialConstBallData R g) {a : ℕ} (b : Fin a → R) : R⸨X⸩ := C.f a + ∑ h, b h • C.f h

def MvPolynomialPolynomialConstBallData.IsAdmissibleSubsemiringDepCondition_2 (C : MvPolynomialPolynomialConstBallData R g) (S : Finset ℕ) (b : Fin (2 * g) → R) (C' : MvPolynomialPolynomialConstBallData R g) : Prop :=
  (∀ h : Fin (2 * g), h.1 ∈ C.cardLeDistBound → b h = 0) ∧ C'.IsAdmissibleImpl ∧ C'.cardLeDistBound = S ∧
    ∃ Φ, C.subsemiringDep C' 1 Φ ∧ Φ (C.instMulIdentityCard b) = single (-(2 * g : ℕ) : ℤ) 1

def MvPolynomialPolynomialConstBallData.SmoothMatrixMembershipCondition (C : MvPolynomialPolynomialConstBallData R g) (S : Finset ℕ) (b : Fin (2 * g) → R) (C' : MvPolynomialPolynomialConstBallData R g) : Prop :=
  C.IsAdmissibleSubsemiringDepCondition_2 S b C' ∧ C'.SubMatrixLowRelEqCases ∧ IsUnit C'.arithmeticEqMvPolynomial

def MvPolynomialPolynomialConstBallData.existsMvPolynomialAeval_2 (C : MvPolynomialPolynomialConstBallData R g) (h : ℕ) : R := (C.f (C.top + 2 * g - h)).coeff (-(C.top : ℤ))

def MvPolynomialPolynomialConstBallData.CellDataCondition (C : MvPolynomialPolynomialConstBallData R g) {ι : Type} (C' : ι → MvPolynomialPolynomialConstBallData R g) : Prop := (∀ a, ∃ b, C.SmoothMatrixMembershipCondition (C' a).cardLeDistBound b (C' a)) ∧
  ∀ (L : Type) [Field L] (ρ : R →+* L) S b (D : MvPolynomialPolynomialConstBallData L g), (C.map ρ).SmoothMatrixMembershipCondition S b D → ∃ a, D = (C' a).map ρ

def MvPolynomialPolynomialConstBallData.IsAlgClosedCondition (C : MvPolynomialPolynomialConstBallData R g) {ι : Type} (δ : ι → R) : Prop := ∀ (L : Type) [Field L] [IsAlgClosed L] (ρ : R →+* L),
  (∃ l, ρ (δ l) ≠ 0) ↔ IsIntegrallyClosed (C.map ρ).ring

def IsUnitSmallCondition : Prop := ∀ (R : Type) [CommRing R] (g : ℕ) (C : MvPolynomialPolynomialConstBallData R g), 0 < g → IsUnit (small g : R) → C.IsAdmissibleImpl →
  (∀ S b C', C.IsAdmissibleSubsemiringDepCondition_2 S b C' → C'.f (2 * g) = single (-(2 * g : ℕ) : ℤ) 1 ∧
    (∀ C'', C.IsAdmissibleSubsemiringDepCondition_2 S b C'' → C'' = C') ∧ ∀ (R' : Type) [CommRing R'] (ρ : R →+* R'),
      (C.map ρ).IsAdmissibleSubsemiringDepCondition_2 S (ρ ∘ b) (C'.map ρ)) ∧
  ∀ C' Φ, C'.IsAdmissibleImpl → C.subsemiringDep C' 1 Φ → C'.f (2 * g) = single (-(2 * g : ℕ) : ℤ) 1 → ∃ b, C.IsAdmissibleSubsemiringDepCondition_2 C'.cardLeDistBound b C' ∧
    Φ (C.instMulIdentityCard b) = single (-(2 * g : ℕ) : ℤ) 1

def IsUnitSmallCondition_4 : Prop := ∀ (R : Type) [CommRing R] (g : ℕ) (C : MvPolynomialPolynomialConstBallData R g) (S : Finset ℕ), 0 < g →
  IsUnit (small g : R) → C.IsAdmissibleImpl → ∃ (P : Fin (4 * g) → MvPolynomial (Fin (2 * g)) R) (m : MvPolynomial (Fin (2 * g)) R),
    ∀ (R' : Type) [CommRing R'] [Nontrivial R'] (ρ : R →+* R') (b : Fin (2 * g) → R'),
      (∃ C', (C.map ρ).SmoothMatrixMembershipCondition S b C') ↔ IsUnit (m.eval₂ ρ b) ∧ ∀ i, (P i).eval₂ ρ b = 0

def FiniteDimensionalCharZeroCondition : Prop := ∀ (R : Type) [CommRing R] (g : ℕ) (C : MvPolynomialPolynomialConstBallData R g) (I : Ideal R) (b : Fin (2 * g) → R), 0 < g →
  IsUnit (small g : R) → C.IsAdmissibleImpl → C.f (2 * g) = single (-(2 * g : ℕ) : ℤ) 1 → I ≤ Ideal.jacobson ⊥ → (∀ h, b h ∈ I) →
  (∀ h : Fin (2 * g), h.1 ∈ C.cardLeDistBound → b h = 0) → ∃ C', C.IsAdmissibleSubsemiringDepCondition_2 C.cardLeDistBound b C' ∧ (∀ j w, C'.c j w - C.c j w ∈ I) ∧
    ∀ h < 2 * g, (2 * g : ℕ) * (C'.existsMvPolynomialAeval_2 h - C.existsMvPolynomialAeval_2 h) - ∑ h', b h' * C.conjIdentity C.top (single (2 * g + 1 : ℤ) 1 *
      C.f h'.1 * LaurentSeries.derivative R (C.f (C.top + 2 * g - h))) ∈ I ^ 2

def CoeffFrameCondition : Prop := ∀ (R : Type) [CommRing R] (g : ℕ) (C C' C'' : MvPolynomialPolynomialConstBallData R g) (S : Finset ℕ) (I : Ideal R)
  (b b' : Fin (2 * g) → R), 0 < g → IsUnit (small g : R) → C.IsAdmissibleImpl → I ^ 2 = ⊥ → (∀ h, b h - b' h ∈ I) →
    C.SmoothMatrixMembershipCondition S b C' → C.SmoothMatrixMembershipCondition S b' C'' → b = b'

def MvPolynomialHouseExpHouseData : Prop := ∀ (R : Type) [CommRing R] (g : ℕ) (C : MvPolynomialPolynomialConstBallData R g), 0 < g → IsUnit (small g : R) → C.IsAdmissibleImpl →
  C.ValuationSubringMvPolynomial → IsUnit C.arithmeticEqMvPolynomial ∧ (∃ b C', C.SmoothMatrixMembershipCondition C.cardLeDistBound b C' ∧ C'.ValuationSubringMvPolynomial) ∧
    ∀ C' Φ, C.SubMatrixLowRelEqCases → C'.IsAdmissibleImpl → C'.SubMatrixLowRelEqCases → C'.cardLeDistBound = C.cardLeDistBound → C.subsemiringDep C' 1 Φ → C' = C ∧ Φ = AlgEquiv.refl

def IsAdmissibleSmallCondition : Prop := ∀ (K : Type) [Field K] (g : ℕ) (C : MvPolynomialPolynomialConstBallData K g) (μ : Kˣ), C.IsAdmissibleImpl →
  (∀ C' Φ Ψ, 0 < g → (small g : K) ≠ 0 → C.subsemiringDep C' μ Φ → C.subsemiringDep C' μ Ψ → Φ = Ψ) ∧
  (∀ Φ, CoeffCondition_4 μ Φ → ∃ C' : MvPolynomialPolynomialConstBallData K g, C'.IsAdmissibleImpl ∧ C'.ValuationSubringMvPolynomial ∧ C.subsemiringDep C' μ Φ) ∧ ∀ ι : C.ring →ₐ[K] K⸨X⸩,
    (∀ f, (ι f).order = f.1.order ∧ (ι f).leadingCoeff = (μ : K) ^ f.1.order * f.1.leadingCoeff) →
      ∃ Φ, CoeffCondition_4 μ Φ ∧ ∀ f, ι f = Φ f.1

def IsLocalRingIsAdicCompleteCondition : Prop := ∀ (O : Type) [CommRing O] [IsLocalRing O] [IsAdicComplete (maximalIdeal O) O] (g : ℕ)
  (C : MvPolynomialPolynomialConstBallData O g), 0 < g → IsUnit (small g : O) → C.IsAdmissibleImpl → (C.map (residue O)).ValuationSubringMvPolynomial → ∃ b C', C.SmoothMatrixMembershipCondition C.cardLeDistBound b C'

def OrderOneCentersIsolated : Prop := ∀ (R K σ τ : Type) [CommRing R] [Field K] [IsAlgClosed K] [Algebra R K] [FaithfulSMul R K]
  [Finite σ] (P : τ → MvPolynomial σ R) (m : MvPolynomial σ R), (∀ b b' : σ → DualNumber K, (∀ i, (b i).fst = (b' i).fst) →
    IsUnit (MvPolynomial.aeval b m) → (∀ i, MvPolynomial.aeval b (P i) = 0 ∧ MvPolynomial.aeval b' (P i) = 0) → b = b') →
  ∃ (Z : Finset (σ → K)) (T : Finset K), (∀ b, b ∈ Z ↔ MvPolynomial.aeval b m ≠ 0 ∧ ∀ i, MvPolynomial.aeval b (P i) = 0) ∧
    ∀ R' : Subalgebra R K, (T : Set K) ⊆ R' → ∀ (L : Type) [Field L] (ρ : R' →+* L) (b : σ → L),
      m.eval₂ (ρ.comp (algebraMap R R')) b ≠ 0 → (∀ i, (P i).eval₂ (ρ.comp (algebraMap R R')) b = 0) →
        ∃ z : σ → R', (fun i => (z i : K)) ∈ Z ∧ b = ρ ∘ z

def IsAlgClosedFaithfulSMulCondition : Prop := ∀ (R K : Type) [CommRing R] [Field K] [IsAlgClosed K] [Algebra R K] [FaithfulSMul R K]
  (g : ℕ) (C : MvPolynomialPolynomialConstBallData R g), 0 < g → IsUnit (small g : R) → C.IsAdmissibleImpl → ∃ T : Finset K, ∀ R' : Subalgebra R K,
    (T : Set K) ⊆ R' → ∃ (r : ℕ) (C' : Fin r → MvPolynomialPolynomialConstBallData R' g), (C.map (algebraMap R R')).CellDataCondition C'

def IsDomainIsDiscreteValuationRing_5 : Prop := ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O],
  (∃ (O' : Type) (_ : CommRing O') (_ : IsDomain O') (_ : IsDiscreteValuationRing O')
    (_ : IsAdicComplete (maximalIdeal O') O') (ρ : O →+* O'), Function.Injective ρ ∧
      (maximalIdeal O).map ρ = maximalIdeal O' ∧ Function.Surjective ((residue O').comp ρ)) ∧
  ∀ M : ℕ, ∃ (O' : Type) (_ : CommRing O') (_ : IsDomain O') (_ : IsDiscreteValuationRing O') (ρ : O →+* O'),
    Function.Injective ρ ∧ (maximalIdeal O).map ρ ≤ maximalIdeal O' ^ (M + 1)

def ModelInProof : Prop := ∀ (O K : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K]
  [IsFractionRing O K] (g : ℕ) (C : MvPolynomialPolynomialConstBallData K g), 0 < g → C.IsAdmissibleImpl →
  (∀ j ∈ Set.Icc (2 * g) (4 * g), ∃ y ∈ C.ring, CoeffCondition_2 j y ∧ LowStepFtopData (algebraMap O K).range y) →
  (∀ h < 2 * g, ∃ a ≠ (0 : K), LowStepFtopData (algebraMap O K).range (a • C.f h)) →
    ∃ D : MvPolynomialPolynomialConstBallData O g, D.IsAdmissibleImpl ∧ (D.map (algebraMap O K)).ring = C.ring ∧ (D.map (residue O)).ValuationSubringMvPolynomial

def ContDiffOnContinuousOnCondition : Prop := ∀ (O K ι : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K]
  [IsFractionRing O K] (g : ℕ) (C : MvPolynomialPolynomialConstBallData K g) (C' : ι → MvPolynomialPolynomialConstBallData K g) (D : MvPolynomialPolynomialConstBallData O g) (μ : Kˣ) (Φ : K⸨X⸩ ≃ₐ[K] K⸨X⸩), 0 < g →
  IsUnit (small g : O) → C.IsAdmissibleImpl → C.CellDataCondition C' → D.IsAdmissibleImpl → C.subsemiringDep (D.map (algebraMap O K)) μ Φ →
    ∃ (a : ι) (D' : MvPolynomialPolynomialConstBallData O g) (Ψ : O⸨X⸩ ≃ₐ[O] O⸨X⸩), D'.IsAdmissibleImpl ∧ (C' a).OrderTacticData μ (D'.map (algebraMap O K)) ∧
      D.subsemiringDep D' 1 Ψ ∧ (D'.map (residue O)).ValuationSubringMvPolynomial

def IsCompactIndLinearIndependentYData : Prop := ∀ (O : Type) [CommRing O] [IsLocalRing O] (g : ℕ) (D : MvPolynomialPolynomialConstBallData O g), 0 < g → IsUnit (small g : O) →
  D.IsAdmissibleImpl → (D.map (residue O)).notInPrime → ∃ (Ψ : O⸨X⸩ ≃ₐ[O] O⸨X⸩) (y : ℕ → O⸨X⸩), CoeffCondition_4 1 Ψ ∧
    SubmoduleLenCondition g (D.ring.map (Ψ : O⸨X⸩ →ₐ[O] O⸨X⸩)) y ∧
    ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), LowStepFtopData (maximalIdeal O) (y j - single (-(j : ℤ)) 1)

def SubmoduleUnivCondition : Prop := ∀ (O K ι : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K]
  [IsFractionRing O K] (g : ℕ) (C : MvPolynomialPolynomialConstBallData K g) (C' : ι → MvPolynomialPolynomialConstBallData K g) (μ : Kˣ), 0 < g → IsUnit (small g : O) → C.IsAdmissibleImpl →
  C.CellDataCondition C' → (∃ a, ∀ p ∈ icc_3 g, (μ : K) ^ p.2 * (C' a).c p.1 p.2 ∈ (algebraMap O K).range) →
  (∀ a, ∃ p ∈ icc_3 g, (μ : K) ^ p.2 * (C' a).c p.1 p.2 ∉ algebraMap O K '' maximalIdeal O) →
    ∃ (a : ι) (D : MvPolynomialPolynomialConstBallData O g), D.IsAdmissibleImpl ∧ (C' a).OrderTacticData μ (D.map (algebraMap O K)) ∧ ¬ (D.map (residue O)).notInPrime

def IsAdmissibleNotInPrimeCondition : Prop := ∀ (K : Type) [Field K] (g : ℕ) (C : MvPolynomialPolynomialConstBallData K g), 0 < g → C.IsAdmissibleImpl →
  (C.notInPrime → ¬ IsIntegrallyClosed C.ring) ∧ ((small g : K) ≠ 0 → C.SubMatrixLowRelEqCases → (∀ p ∈ icc_3 g, C.c p.1 p.2 = 0) → C.notInPrime) ∧
  (∀ C' μ Φ, C.subsemiringDep C' μ Φ → C.notInPrime → C'.notInPrime) ∧ ∀ (L : Type) [Field L] (ρ : K →+* L), C.notInPrime → (C.map ρ).notInPrime

def CharZeroValuationSubringCondition_2 : Prop := ∀ (L : Type) [Field L] [IsAlgClosed L] (g a b : ℕ) (C : MvPolynomialPolynomialConstBallData L g) (y z : C.ring)
  (F : MvPolynomial (Fin 2) L), C.IsAdmissibleImpl → 0 < a → 0 < b → a.Coprime b → CoeffCondition_2 a y.1 → CoeffCondition_2 b z.1 →
  MvPolynomialAevalCondition_4 a b y.1 z.1 F → (F.coeff 0 = 0 ↔ ∃ χ : C.ring →ₐ[L] L, χ y = 0 ∧ χ z = 0) ∧ ∀ χ : C.ring →ₐ[L] L,
    (MvPolynomial.eval ![χ y, χ z] (MvPolynomial.pderiv 1 F) ≠ 0 ↔
      (∀ χ' : C.ring →ₐ[L] L, χ' y = χ y → χ' z = χ z → χ' = χ) ∧
        RingHom.ker χ ≤ Ideal.span {y - algebraMap L _ (χ y)} ⊔ RingHom.ker χ ^ 2)

def IsAlgClosedIsAdmissibleCondition : Prop := ∀ g : ℕ, (∀ (L : Type) [Field L] [IsAlgClosed L] (C : MvPolynomialPolynomialConstBallData L g), C.IsAdmissibleImpl →
    ((IsIntegrallyClosed C.ring ↔ ∀ χ : C.ring →ₐ[L] L, ∃ y ∈ RingHom.ker χ,
      RingHom.ker χ ≤ Ideal.span {y} ⊔ RingHom.ker χ ^ 2) ∧ (∀ χ : C.ring →ₐ[L] L, ¬ RingHom.ker χ ≤ RingHom.ker χ ^ 2) ∧
    ∀ (a : ℕ) (y : C.ring), y ≠ 0 → y.1.order = -a → {χ : C.ring →ₐ[L] L | χ y = 0}.encard ≤ a)) ∧
  ∀ (R : Type) [CommRing R] (C : MvPolynomialPolynomialConstBallData R g), C.IsAdmissibleImpl → Algebra.Smooth R C.ring →
    ∀ (L : Type) [Field L] [IsAlgClosed L] (ρ : R →+* L), IsIntegrallyClosed (C.map ρ).ring

def IsDomainIsUnitCondition_2 : Prop := ∀ (R : Type) [CommRing R] [IsDomain R] (g : ℕ) (C : MvPolynomialPolynomialConstBallData R g), 0 < g → IsUnit (small g : R) →
  C.IsAdmissibleImpl → ∃ (r : ℕ) (δ : Fin r → R), C.IsAlgClosedCondition δ

def NumberFieldSubalgebraCondition_25 : Prop := ∀ (F : Type) [Field F] [NumberField F] (g : ℕ) (A : Subalgebra F F⸨X⸩), 0 < g →
  IsPointedCurve g A → ∃ (C : MvPolynomialPolynomialConstBallData F g) (Φ : F⸨X⸩ ≃ₐ[F] F⸨X⸩), C.IsAdmissibleImpl ∧ C.ValuationSubringMvPolynomial ∧ C.SubMatrixLowRelEqCases ∧ C.IsAlgClosedCondition (fun _ : Unit => 1) ∧
    CoeffCondition_4 1 Φ ∧ A.map (Φ : F⸨X⸩ →ₐ[F] F⸨X⸩) = C.ring ∧ ∀ w : NumberField.FinitePlace F, GoodReduction g A w.1 →
      ∃ (O : Subring F) (D : MvPolynomialPolynomialConstBallData O g) (μ : Fˣ) (Ψ : F⸨X⸩ ≃ₐ[F] F⸨X⸩), (∀ a, a ∈ O ↔ w a ≤ 1) ∧ D.IsAdmissibleImpl ∧
        D.IsAlgClosedCondition (fun _ : Unit => 1) ∧ C.subsemiringDep (D.map O.subtype) μ Ψ

def SubalgebraAbsoluteValueCondition_3 : Prop := ∀ (F E : Type) [Field F] [Field E] [Algebra F E] (g : ℕ) (A : Subalgebra F F⸨X⸩)
  (C : MvPolynomialPolynomialConstBallData F g) (Φ : F⸨X⸩ ≃ₐ[F] F⸨X⸩) (D : MvPolynomialPolynomialConstBallData E g) (Ψ : E⸨X⸩ ≃ₐ[E] E⸨X⸩) (μ : E) (v : AbsoluteValue E ℝ), C.IsAdmissibleImpl →
  CoeffCondition_4 1 Φ → A.map (Φ : F⸨X⸩ →ₐ[F] F⸨X⸩) = C.ring → D.IsAdmissibleImpl → (C.map (algebraMap F E)).subsemiringDep D 1 Ψ → μ ≠ 0 →
  (∀ j ∈ Set.Icc (2 * g) (4 * g), ∀ w : ℕ, v (μ ^ w * D.c j w) ≤ 1) → ∃ ι : A →ₐ[F] E⸨X⸩, IsDisc g v ι μ

end Arithmetic.MilnorWood.GenusImpl
