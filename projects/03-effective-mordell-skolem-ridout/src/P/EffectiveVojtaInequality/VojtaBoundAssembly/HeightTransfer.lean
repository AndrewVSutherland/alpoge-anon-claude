module
public import P.EffectiveVojtaInequality.VojtaBoundAssembly.HasLargeHeight
public import P.EffectiveVojtaInequality.VojtaBoundAssembly.PairMvPolynomialCondition

@[expose] public section

noncomputable section
namespace Corollaries.LaplacianWNonnegTheory
open Finset NumberField IsDedekindDomain Height Module MvPolynomial Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveLogDerivatives

def InfinitePlaceFinitePlaceCondition_2 (G : ℕ → ℕ) : Prop := ∀ (g k : ℕ) (f : MvPolynomial (Fin 2) ℤ), 3 * k + 2 ≤ g → Bounded g f →
  ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K ≤ g → ∀ (s a : K) (t : Fin k → K), aeval ![s, a] f = 0 →
    aeval ![s, a] (pderiv 1 f) ≠ 0 → s ≠ 0 → a ≠ 0 → (∀ j, t j ≠ 0 ∧ t j ≠ 1 ∧ a * t j ≠ 1) →
      (Exceptional (G g) fun o : Option (Fin k) => o.elim s t) ∨
        NumberFieldInfinitePlaceCondition_2 s a t (leTransZeroLeOne_2 s a t / (g + 1) + Real.log |(discr K : ℝ)| + G g)

def TendstoFinsetSumCondition (G : ℕ → ℕ) : Prop := ∀ (e k : ℕ) (K : Type) [Field K] [CharZero K] (U : Finset K), k + 1 ≤ e → G e ≤ #U →
  (∃ s ∈ U, ∃ t : Fin k → K, (∀ j, t j ∈ U) ∧ ¬ Exceptional e fun o : Option (Fin k) => o.elim s t) ∧
  ∀ a : K, (∃ t : Fin k → K, (∀ j, t j ∈ U) ∧ ¬ Exceptional e fun o : Option (Fin k) => o.elim a t) ∨
    ∃ f : MvPolynomial (Fin 2) ℤ, Bounded (G e) f ∧ ∀ s : K, aeval ![s, a] f = 0 ∧ aeval ![s, a] (pderiv 1 f) ≠ 0

def CardMvPolynomialCondition_28 (G : ℕ → ℕ) : Prop := ∀ (e : ℕ) (σ : Type) [Fintype σ], Fintype.card σ ≤ e →
  ∃ T : Finset (MvPolynomial σ ℤ), #T ≤ G e ∧ ∀ f, Bounded e f → f ∈ T

def NumberFieldAlgebraMapCondition : Prop := ∀ (K : Type) [Field K] [NumberField K],
  (∀ x : K, x ≠ 0 → ∃ Q : Finset (HeightOneSpectrum (𝓞 K)), (∀ p, p ∈ Q ↔ p.valuation K x ≠ 1) ∧
    ∑ p ∈ Q, normFinrank p ≤ 2 * logHeight₁ x) ∧
  ∀ (grpOver : K →+* K) (Q : Finset (HeightOneSpectrum (𝓞 K))), ∀ u ∈ (valuationNormFinrank grpOver Q).Γ,
    logHeight₁ u ≤ (valuationNormFinrank grpOver Q).size u

def NumberFieldHeightOneSpectrum_27 : Prop := ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K = 2 → ∀ u : K,
  (∀ v : InfinitePlace K, v u = 1) → (∀ q : ℚ, u ≠ q) → Real.log |(discr K : ℝ)| ≤ 2 * logHeight₁ u + 2

def NumberFieldFinrankCondition_176 (G : ℕ → ℕ) : Prop := ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K = 2 → ∀ (H : ℕ) (U : Finset K),
  (∀ u ∈ U, (∀ v : InfinitePlace K, v u = 1) ∧ logHeight₁ u ≤ H) → #U ≤ G H

def NumberFieldGrpOverCondition : Prop := ∀ (K : Type) [Field K] [NumberField K] (grpOver : K →+* K) (Q : Finset (HeightOneSpectrum (𝓞 K)))
  (S : Finset (valuationNormFinrank grpOver Q).P) (σ s : K) (k : ℕ) (u : Fin k → K) (E : ℝ), σ ≠ 0 → s ≠ 0 →
  (∀ j, u j ∈ (valuationNormFinrank grpOver Q).Γ) → NumberFieldInfinitePlaceCondition_2 s (σ * grpOver σ) (fun j => u j / σ) E →
    ∑ j, (valuationNormFinrank grpOver Q).inlGt S σ (u j) ≤
      E + ∑ p ∈ S, (valuationNormFinrank grpOver Q).w p + 2 * (logHeight₁ σ + logHeight₁ (grpOver σ) + logHeight₁ s)

def NumberFieldFinrankCondition_332 : Prop := ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K = 2 → ∀ (grpOver : K →+* K) (q : ℕ) (V : ℝ)
  (ι : Type) (τ : Finset ι) (z : ι → K) (σ : K), 1 ≤ q → 1 ≤ V → #τ ≤ q → σ = ∑ i ∈ τ, z i →
  (∀ i ∈ τ, z i * grpOver (z i) = 1 ∧ logHeight₁ (z i) ≤ 2 * V) → logHeight₁ σ ≤ 4 * q * V ∧
    logHeight₁ (grpOver σ) ≤ 4 * q * V ∧ logHeight₁ (σ * grpOver σ) ≤ 8 * q * V ∧ ∀ u : K, logHeight₁ u ≤ 2 * V →
      logHeight₁ (u / σ) ≤ 8 * q * V ∧ logHeight₁ (u / σ - 1) ≤ 8 * q * V ∧ logHeight₁ (u * grpOver σ - 1) ≤ 8 * q * V

def NumberFieldFinrankCondition_326 (G : ℕ → ℕ) : Prop := ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K = 2 →
  ∀ (grpOver : K →+* K) (Q : Finset (HeightOneSpectrum (𝓞 K))) (q : ℕ), (valuationNormFinrank grpOver Q).FormsNcardCondition q (G q)

def CorollariesCondition_674 (S : Finset (ℤ × ℤ)) : Prop := ∃ A B C D E F : ℚ, B ^ 2 < 4 * A * C ∧
  ∀ ξ ∈ S, A * ξ.1 ^ 2 + B * ξ.1 * ξ.2 + C * ξ.2 ^ 2 + D * ξ.1 + E * ξ.2 + F = 0

def CorollariesCondition_573 : Prop := ∀ S, LinearIndependentCondition_6 S → CorollariesCondition_674 S

def IntermediateFieldModelCondition : Prop := ∀ S, CorollariesCondition_674 S → ∃ (K : Type) (_ : Field K) (_ : NumberField K), finrank ℚ K = 2 ∧
  ∃ (grpOver : K →+* K) (φ : ℤ × ℤ →+ K) (c : K), Function.Injective φ ∧
    ∀ ξ ∈ S, (φ ξ - c) * grpOver (φ ξ - c) = 1 ∧ ∀ v : InfinitePlace K, v (φ ξ - c) = 1

def HeightTransferImpl : Prop := ∀ (K : Type) [AddCommGroup K] (φ : ℤ × ℤ →+ K) (c : K) (S : Finset (ℤ × ℤ)) (A : Finset K)
  (l : ℕ) (L : ℝ), Function.Injective φ → (∀ ξ ∈ S, φ ξ - c ∈ A ∧ -(φ ξ - c) ∈ A) → NumberFieldFinrankCondition_5 (2 * l) A L →
  ∀ b : ℤ × ℤ → ℝ, (∀ ξ, 0 ≤ b ξ) → ballDetIdentity l S b ≤ L * (∑ ξ ∈ S, b ξ ^ 2) ^ l

def ExpCondition_32 : Prop := ∀ (S : Finset (ℤ × ℤ)) (a : ℤ × ℤ → ℂ), hermiteInProof_4 2 (expInProof_99 S a) = ∑ ξ ∈ S, ‖a ξ‖ ^ 2 ∧
  ∀ l : ℕ, hermiteInProof_4 (2 * l) (expInProof_99 S a) ≤ ballDetIdentity l S fun ξ => ‖a ξ‖

def ContinuousUncurryCondition_2 : Prop := ∀ (f : ℝ → ℝ → ℂ) (S : Finset (ℤ × ℤ)), Continuous (Function.uncurry f) →
  (∀ x y, f (x + 1) y = f x y ∧ f x (y + 1) = f x y) → (∀ ξ ∉ S, genFinsuppMembership_2 f ξ = 0) →
    f = expInProof_99 S (genFinsuppMembership_2 f)

def LinearIndependentContDiffCondition_3 : Prop := ∀ ω₁ ω₂ : ℂ, LinearIndependent ℝ ![ω₁, ω₂] → ∀ F : ℂ → ℂ, ContDiff ℝ 1 F →
  (∀ z, F (z + ω₁) = F z ∧ F (z + ω₂) = F z) → ∀ v : ℂ,
    ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, fderiv ℝ F (x * ω₁ + y * ω₂) v = 0

open Laplacian in
def LinearIndependentContDiffCondition_2 : Prop := ∀ ω₁ ω₂ : ℂ, LinearIndependent ℝ ![ω₁, ω₂] → ∀ (F : ℂ → ℂ) (e : ℂ), ContDiff ℝ 2 F →
  (∀ z, F (z + ω₁) = F z ∧ F (z + ω₂) = F z) → (∀ z, (Δ F) z = e * F z) →
    ∃ S, LinearIndependentCondition_6 S ∧ ∀ ξ ∉ S, genFinsuppMembership_2 (fun x y => F (x * ω₁ + y * ω₂)) ξ = 0

def SubmoduleConditionConeCondition : Prop := MvPolynomialBoundedDegreeCondition → ∀ G, MvPolynomialCardCondition_7 G G → InfinitePlaceFinitePlaceCondition_2 G
def ValuationConditionValCondition : Prop := ValuationConditionJumpCondition → ∀ G, ValuationCondition G → CardMvPolynomialCondition_28 G^[5]
def ValCondition_9 : Prop := ValuationConditionJumpCondition → MvPolynomialBoundedDegreeCondition → ∀ G, ValuationCondition G → CardMvPolynomialCondition_28 G^[5] → TendstoFinsetSumCondition G^[9]
def ValuationConditionHeightTransfer_3 : Prop := ValuationConditionJumpCondition → ∀ G, ValuationCondition G → NumberFieldFinrankCondition_176 G^[9]
def ValuationConditionHeightTransfer_2 : Prop := NumberFieldAlgebraMapCondition → NumberFieldGrpOverCondition
def ValuationConditionHeightTransfer : Prop := ValuationConditionJumpCondition → MvPolynomialBoundedDegreeCondition → NumberFieldAlgebraMapCondition → NumberFieldHeightOneSpectrum_27 → NumberFieldGrpOverCondition → NumberFieldFinrankCondition_332 →
  ∀ G, ValuationCondition G → InfinitePlaceFinitePlaceCondition_2 G → TendstoFinsetSumCondition G^[9] → NumberFieldFinrankCondition_176 G^[9] → NumberFieldFinrankCondition_326 G^[50]
def HeightTransferValuationCondition : Prop := ValuationConditionJumpCondition → NumberFieldAlgebraMapCondition → CorollariesCondition_573 → IntermediateFieldModelCondition → HeightTransferImpl → PrimeAlgebraicNumbersPadicAlgClMul →
  ∀ G, ValuationCondition G → NumberFieldFinrankCondition_326 G^[50] → CorollariesCondition_432 G^[90]
def ExpConditionCondition_19 : Prop := ExpCondition_32 → ∀ K K' : ℕ → ℕ, (∀ l, K l < K' l) → CorollariesCondition_432 K → ExpCondition_30 K'
def ExpConditionCondition_18 : Prop := LinearIndependentContDiffCondition_3 → LinearIndependentContDiffCondition_2
def ExpConditionCondition_20 : Prop := ExpCondition_32 → ContinuousUncurryCondition_2 → LinearIndependentContDiffCondition_2 → ∀ K, ExpCondition_30 K → LinearIndependentContDiffCondition K

structure BirationalData : Prop where
  birationalInProof_3 : SpaceContinuousOnCondition
  momentInProof_7 : CorollariesCondition_471
  square : FrameDerivationCondition_2
  momentInProof_23 : CardConditionHasLargeHeightCondition_3
  logDetIdentity : CorollariesCondition_43
  momentInProof : HasLargeHeightSubmoduleCondition_2
  cover : UniformlyEncardCondition
  finrankBound_7 : ArithmeticGeneratorsCondition
  valuationDistinct_2 : ValuationIdentityCondition
  momentInProof_11 : HasLargeHeightSubmoduleCondition
  momentInProof_22 : CardValuationIdentityCondition
  momentInProof_4 : SubmoduleConditionCardCondition_2
  shortPrimes : LiftBoundConditionCondition
  momentInProof_10 : CardConditionHasLargeHeightCondition
  momentInProof_3 : CardConditionHasLargeHeightCondition_2
  momentInProof_18 : SubmoduleConditionCardCondition
  momentInProof_9 : CardConditionLiftConditionCondition
  momentInProof_6 : LiftConditionCardConditionCondition
  addLtCard : NumberFieldLogHeightCondition
  liftCondition_194 : LiftCondition_71
  famCondition : FamCondition
  sizesFrames : SubmoduleConditionConeCondition
  momentInProof_14 : ValuationConditionValCondition
  valCondition_20 : ValCondition_9
  finrankFinrankPos_2 : NumberFieldAlgebraMapCondition
  momentInProof_24 : NumberFieldHeightOneSpectrum_27
  momentInProof_16 : ValuationConditionHeightTransfer_3
  momentInProof_12 : ValuationConditionHeightTransfer_2
  momentInProof_13 : NumberFieldFinrankCondition_332
  momentInProof_21 : ValuationConditionHeightTransfer
  momentInProof_5 : CorollariesCondition_573
  embed : IntermediateFieldModelCondition
  transfer : HeightTransferImpl
  momentInProof_17 : HeightTransferValuationCondition
  expCondition_6 : ExpCondition_32
  momentInProof_2 : ExpConditionCondition_19
  momentInProof_8 : ContinuousUncurryCondition_2
  momentInProof_15 : LinearIndependentContDiffCondition_3
  momentInProof_19 : ExpConditionCondition_18
  momentInProof_20 : ExpConditionCondition_20

theorem BirationalData.fderivEqMul (s : BirationalData) : PrimeAlgebraicNumbersPadicAlgClMul :=
  have d := s.momentInProof_23 s.square
  s.famCondition s.momentInProof_7 (s.liftCondition_194 s.birationalInProof_3 d (s.momentInProof s.logDetIdentity) s.cover s.finrankBound_7 s.addLtCard
    (s.momentInProof_6 (s.momentInProof_9 s.birationalInProof_3 d (s.momentInProof_18 (s.shortPrimes s.momentInProof_22 (s.momentInProof_4 s.valuationDistinct_2))
      (s.momentInProof_10 s.birationalInProof_3) (s.momentInProof_3 s.birationalInProof_3 d (s.momentInProof_11 s.valuationDistinct_2))))))

theorem BirationalData.circleLatticeMomentBounds (s : BirationalData) (bGt : ValuationConditionJumpCondition) (sizes : MvPolynomialBoundedDegreeCondition) {G : ℕ → ℕ} (h : ValuationCondition G)
    (frames : MvPolynomialCardCondition_7 G G) :
    CorollariesCondition_432 (jump G) ∧ ExpCondition_30 (jump G) ∧ LinearIndependentContDiffCondition (jump G) := by
  have ballDetIdentity := s.momentInProof_17 bGt s.finrankFinrankPos_2 s.momentInProof_5 s.embed s.transfer s.fderivEqMul G h
    (s.momentInProof_21 bGt sizes s.finrankFinrankPos_2 s.momentInProof_24 (s.momentInProof_12 s.finrankFinrankPos_2) s.momentInProof_13 G h
      (s.sizesFrames sizes G frames) (s.valCondition_20 bGt sizes G h (s.momentInProof_14 bGt G h))
      (s.momentInProof_16 bGt G h))
  obtain ⟨lt, -, -, mono, -, -, -, -, le, -⟩ := bGt G h
  have hlt : ∀ l, G^[90] l < jump G l := fun l =>
    calc G^[90] l < G^[91] l := by rw [Function.iterate_succ_apply' G 90]; exact lt _
      _ ≤ G^[99 ^ 1] l := mono _ _ _ _ (by norm_num) le_rfl
      _ ≤ jump G l := le 1 (by norm_num) l
  have moment := s.momentInProof_2 s.expCondition_6 _ _ hlt ballDetIdentity
  refine ⟨fun l S hS b hb => (ballDetIdentity l S hS b hb).trans ?_, moment,
    s.momentInProof_20 s.expCondition_6 s.momentInProof_8 (s.momentInProof_19 s.momentInProof_15) _ moment⟩
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (hlt l).le) (by positivity)

end Corollaries.LaplacianWNonnegTheory
