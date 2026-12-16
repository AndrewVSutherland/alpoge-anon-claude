import P.EffectiveAbelianVarieties.ThetaValueHeights.ActionCover
import P.EffectiveAbelianVarieties.AbelianVarietyFoundations.Height
import P.EffectiveAbelianVarieties.TraceHeightBounds.MonotoneFactorial

namespace ExplicitAbelianVarieties.ThetaHeights

open ThetaCharacteristics.K ChartsAndUniformization Matrix GaloisIsCommMonObjOfIsProperOfTheory NumberField Height Module CategoryTheory AlgebraicGeometry SubgroupRingAutMatrixActionData IsDedekindDomain

abbrev RealCondition_9 (p : ∀ {g k : ℕ} {Γ : Subgroup (RingAut ℂ)}, SubgroupRingAutMatrixActionData g k Γ → Prop) : Prop :=
  ∀ g k Γ (X : SubgroupRingAutMatrixActionData g k Γ), p X

def SubmoduleSpanCondition_11 : Prop := RealCondition_9 fun {g _ _} X => ∃ (m : ℕ) (ψ : Fin m → V (Fin g) → ℂ) (f : _ → Fin m → ℂ) (Λ : _),
  Submodule.span ℂ (Set.range ψ) = submoduleInProof_79 X.Ω X.lattice (16 ^ 2) ∧ AddSubgroupDifferentiableData f Λ ∧
    (∀ a, mapsToIdentity X.Ω a ∈ Λ ↔ a ∈ X.addSubgroupInProof_3) ∧ ∀ a, ∃ κ : ℂ, κ ≠ 0 ∧ (ψ · a) = κ • f (mapsToIdentity X.Ω a)

def RealConditionCondition : Prop := RealCondition_9 fun X => ∀ σ a, ∃ a', X.ArithmeticAbelianHeightsCondition_4 σ a a'

def AddSubgroupActionCondition : Prop := RealCondition_9 fun {g _ _} X => ∀ σ,
  (∀ a a' b b', X.ArithmeticAbelianHeightsCondition_4 σ a a' → b - a ∈ X.addSubgroupInProof_3 → (X.ArithmeticAbelianHeightsCondition_4 σ b b' ↔ b' - a' ∈ X.addSubgroupInProof_3)) ∧
    (∀ a a' : ZmultiplesCarrier (Fin g), X.action σ a = a' → X.ArithmeticAbelianHeightsCondition_4 σ (existsEncArr a) (existsEncArr a')) ∧ ∀ a a', X.ArithmeticAbelianHeightsCondition_4 σ a a' → X.ArithmeticAbelianHeightsCondition_4 σ⁻¹ a' a

def RealConditionCondition_5 : Prop := RealCondition_9 fun X => ∀ σ a a' b b', X.ArithmeticAbelianHeightsCondition_4 σ a a' → X.ArithmeticAbelianHeightsCondition_4 σ b b' → X.ArithmeticAbelianHeightsCondition_4 σ (a - b) (a' - b')

def EvenValuationIdentityCondition : Prop := RealCondition_9 fun {g k Γ} X => ∀ N ≠ 0, Even N → X.NeZeroEvenEvenActionData N (valuationIdentity_18 N X.Ω) ∧
  (∀ a, ∃ b, valuationIdentity_18 N X.Ω b a ≠ 0) ∧ ∀ d, Γ.index ≠ 0 → Γ.index ≤ d →
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (i : L →+* ℂ), finrank ℚ L ≤ (d * factorialInProof_15 g k N).factorial ∧
      ∀ a, X.ArithmeticAbelianHeightsCondition_2 a → ∃ y, IdealSpanCondition i y (valuationIdentity_18 N X.Ω · a)

def NumberFieldLogHeightCondition_9 : Prop := ∀ (ι L L' : Type) [Fintype ι] [Field L] [NumberField L] [Field L'] [NumberField L']
  (i : L →+* ℂ) (i' : L' →+* ℂ) (v : ι → ℂ) y y', IdealSpanCondition i y v → IdealSpanCondition i' y' v →
    logHeight y / finrank ℚ L = logHeight y' / finrank ℚ L'

def DepMatrixCondition : Prop := RealCondition_9 fun {g _ Γ} X => ∀ (r s : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ]
  (F : ι → V (Fin g) → ℂ) (G : κ → V (Fin g) → ℂ), Γ.index ≠ 0 → X.NeZeroEvenEvenActionData r F → X.NeZeroEvenEvenActionData s G →
    (∀ a, ∃ l, F l a ≠ 0) → ∃ (L : Type) (_ : Field L) (_ : NumberField L) (i : L →+* ℂ) (c : ℝ), ∀ a, X.ArithmeticAbelianHeightsCondition_2 a →
      ∃ x y, IdealSpanCondition i x (F · a) ∧ IdealSpanCondition i y (G · a) ∧ r ^ 2 * logHeight y ≤ s ^ 2 * logHeight x + c

def IndexAddSubgroupCondition : Prop := RealCondition_9 fun {g _ Γ} X => ∀ a (η : ℝ), X.ArithmeticAbelianHeightsCondition_2 a →
  (∀ (r : ℕ) (ι : Type) [Fintype ι] (F : ι → V (Fin g) → ℂ), Γ.index ≠ 0 → X.NeZeroEvenEvenActionData r F → (∀ x, ∃ l, F l x ≠ 0) →
    FilterAtTopCondition_4 F a (r ^ 2 * η) → X.FilterAtTopCondition a η) ∧ ∀ (ν : ℕ) a', ν ≠ 0 → ν • a - a' ∈ X.addSubgroupInProof_3 →
      X.ArithmeticAbelianHeightsCondition_2 a' ∧ (X.FilterAtTopCondition a η → X.FilterAtTopCondition a' (ν ^ 2 * η))

def ComputableCondition_5 : Prop := RealCondition_9 fun {_ _ Γ} X => ∀ g' k' (Y : SubgroupRingAutMatrixActionData g' k' Γ) (φ : Hom Y X) b, φ.IsometrySymRealActionData →
  (X.ArithmeticAbelianHeightsCondition_2 (φ.real b) ↔ Y.ArithmeticAbelianHeightsCondition_2 b) ∧ (Γ.index ≠ 0 → Y.ArithmeticAbelianHeightsCondition_2 b → ∀ η, X.FilterAtTopCondition (φ.real b) η ↔ Y.FilterAtTopCondition b η)

def RealCondition_5 : Prop := RealCondition_9 fun {g _ Γ} X => ∃ (W : SubgroupRingAutMatrixActionData (8 * g) 1 Γ) (ψ : Hom X W) (χ : Hom W X),
  ψ.IsometrySymRealActionData ∧ ∀ a, χ.real (ψ.real a) = a

def EvenLatticeConditionCondition : Prop := RealCondition_9 fun {g k _} X => ∀ r t a, g + k + r ≤ t → r ≠ 0 → Even r → X.ArithmeticAbelianHeightsCondition_2 a →
  ¬ X.LatticeCondition_4 r a → ∃ (p : _) (q : V (Fin g) →ₗ[ℝ] V (Fin g)), X.LinearMatrixAdjointActionData p (factorialInProof_11 t).factorial ∧
    (∀ x, existsEncArr (p x) = q (existsEncArr x)) ∧ ∃ x, (factorialInProof_11 t).factorial • a - q x ∈ X.addSubgroupInProof_3

def RealCondition_6 : Prop := RealCondition_9 fun {g k Γ} X => ∀ c p (q : V (Fin g) →ₗ[ℝ] V (Fin g)), c ≠ 0 →
  X.LinearMatrixAdjointActionData p c → (∀ x, existsEncArr (p x) = q (existsEncArr x)) →
    ∃ g' < g, ∃ (Y : SubgroupRingAutMatrixActionData g' (k * k * c) Γ) (φ : Hom Y X), φ.IsometrySymRealActionData ∧ ∀ x, ∃ b, φ.real b = q x

abbrev CosSinDistCondition (e C : ℕ → ℕ → ℕ) : Prop := ∀ t, IsWeightedHomogeneousLogHeightTheory.MvPolynomialCardCondition_16 t (e t) (C t)

def MatrixNumberFieldCondition_3 : Prop := ∀ e C (g N d : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) (a : V (Fin g)) (L : Type) [Field L]
  [NumberField L] (i : L →+* ℂ) (y : ℕ → toLexInProof (Fin g) N → L) (η : ℝ), CosSinDistCondition e C → g ≠ 0 → 2 * factorialInProof g ≤ N →
  4 ∣ N → subringMvPolynomial Ω → finrank ℚ L ≤ d → (∀ j, IdealSpanCondition i (y j) (valuationIdentity_4 N Ω (j • a))) → FilterAtTopCondition_3 y η →
  AddLeAddLeftCondition N (rangeBound_7 e C g N d) Ω (fun j : ℕ => j • a) → 1 + logHeight (y 0) ≤ sumRangeBound e C g N d * η ∧
    ∀ j : ℕ, logHeight (y j) ≤ η * j ^ 2 + logHeight (y 0) + 4 ^ g * d

def EvenFactorialCondition : Prop := RealCondition_9 fun {g k _} X => ∀ r N n a, N ≠ 0 → Even N → r ≠ 0 →
  ((n + 2) * N ^ 2).factorial ∣ r → X.LatticeCondition_4 r a → AddLeAddLeftCondition N n X.Ω (fun j : ℕ => j • (N : ℝ) • a) ∧ ∀ σ, X.ArithmeticAbelianHeightsCondition_2 a →
    (∀ j < (16 * (N * k) ^ 2) ^ g, ∃ κ : ℂ, σ.1 ∘ (valuationIdentity_18 N X.Ω · (j • a)) = κ • (valuationIdentity_18 N X.Ω · (j • a))) →
      X.DifferentiableOnIccCondition σ (valuationIdentity_18 N X.Ω)

def RealCondition_8 {L ι : Type} [Field L] {p : ℕ} [Fact p.Prime] (f : L →+* PadicAlgCl p) (y : ι → L) : Prop :=
  ∀ b b', y b ≠ 0 → y b' ≠ 0 → ‖f (y b)‖ = ‖f (y b')‖

def PrimeMatrixCondition_11 : Prop := ∀ (g p : ℕ) [Fact p.Prime] (Ω : Matrix (Fin g) (Fin g) ℂ) (e : AlgebraicNumbers →+* ℂ)
  (ι : AlgebraicNumbers →+* PadicAlgCl p) (y : toLexInProof (Fin g) 8 → AlgebraicNumbers) (σ : RingAut ℂ) (γ : RingAut AlgebraicNumbers) (a a' : ZmultiplesCarrier (Fin g)) (n : ℕ) (κ : ℂ),
  subringMvPolynomial Ω → p ≠ 2 → IdealSpanCondition e y (intermediateFieldInProof_3 8 Ω) → RealCondition_8 ι y → (∀ z, σ (e z) = e (γ z)) → SubalgebraMatrixCondition ι 1 γ → ¬ p ∣ n →
  n • (a - a') ∈ submoduleInProof_19 _ → σ ∘ (valuationIdentity_18 4 Ω · (existsEncArr a)) = κ • (valuationIdentity_18 4 Ω · (existsEncArr a')) → a - a' ∈ submoduleInProof_19 _

def NumberFieldLogCondition_7 : Prop := ∀ (L : Type) [Field L] [NumberField L],
  (∀ (ι : Type) [Fintype ι] (y : ι → L), ∃ S : Finset ℕ, ∑ p ∈ S, Real.log p ≤ 2 * Fintype.card ι * logHeight y ∧
    ∀ (p : ℕ) [Fact p.Prime] (f : L →+* PadicAlgCl p), p ∉ S → RealCondition_8 f y) ∧
  (∃ S : Finset ℕ, ∑ p ∈ S, Real.log p ≤ Real.log |(discr L : ℝ)| ∧ ∀ (p : ℕ) [Fact p.Prime] (f : L →+* AlgebraicNumbers)
    (ι : AlgebraicNumbers →+* PadicAlgCl p) (γ : RingAut AlgebraicNumbers), p ∉ S → SubalgebraMatrixCondition ι 1 γ → ∀ z, γ (f z) = f z) ∧
  ∀ S : Finset ℕ, ∃ T : Finset (HeightOneSpectrum (𝓞 L)), ∑ w ∈ T, Real.log (Ideal.absNorm w.asIdeal) ≤
    finrank ℚ L * ∑ p ∈ S, Real.log p ∧ ∀ w ∉ T, ∀ p ∈ S, p.Prime → (p : 𝓞 L) ∉ w.asIdeal

def IndexLatticeConditionCondition : Prop := ∀ e C, CosSinDistCondition e C → RealCondition_9 fun {g k Γ} X => ∀ d t a (η : ℝ), g ≠ 0 → g + k ≤ t →
  Γ.index ≠ 0 → Γ.index ≤ d → X.ArithmeticAbelianHeightsCondition_2 a → X.FilterAtTopCondition a η → X.LatticeCondition_4 (rangeRangeBound e C d t) a →
    X.NumberFieldLogHeightCondition_3 (rangeFactorial_7 e C d t) (rangeFactorial_7 e C d t * η)

def IndexHcoeffHnormCondition : Prop := ∀ e C, CosSinDistCondition e C → ∀ G Γ (X : SubgroupRingAutMatrixActionData G 1 Γ) d a (η : ℝ), Γ.index ≠ 0 → Γ.index ≤ d →
  X.ArithmeticAbelianHeightsCondition_2 a → X.FilterAtTopCondition a η → X.AddSubgroupRealCondition a (hcoeffHnorm e C G d) η

def SubmoduleSpanCondition_31 {g : ℕ} (Ω : Matrix (Fin g) (Fin g) ℂ) (U : Submodule ℚ (ZmultiplesCarrier (Fin g))) : Prop :=
  ∀ v ∈ Submodule.span ℝ (existsEncArr '' U), ∀ w, mapsToIdentity Ω w = Complex.I • mapsToIdentity Ω v → w ∈ Submodule.span ℝ (existsEncArr '' U)

def SubmoduleEvenCondition : Prop := RealCondition_9 fun {g _ _} X => ∀ (U : Submodule ℚ (ZmultiplesCarrier (Fin g))) (ν : ℕ), U ≠ ⊤ → ν ≠ 0 →
  SubmoduleSpanCondition_31 X.Ω U → ∃ r ≠ 0, Even r ∧ ∃ F ≠ 0, ActionCondition X.Ω X.lattice (r ^ 2) F ∧
    ∀ x, ∀ v ∈ Submodule.span ℝ (existsEncArr '' U), ν • x - v ∈ X.addSubgroupInProof_3 → F x = 0

def EvenLatticeCondition {g k Γ} (X : SubgroupRingAutMatrixActionData g k Γ) (S : Set (V (Fin g))) : Prop :=
  ∀ r ≠ 0, Even r → ∀ F, ActionCondition X.Ω X.lattice (r ^ 2) F → (∀ x ∈ S, F x = 0) → F = 0

def UnivFilterCondition : Prop := RealCondition_9 fun {g _ Γ} X => ∀ a (ν : ℕ), g ≠ 0 → ν ≠ 0 →
  EvenLatticeCondition X (.range fun ρ : Hom X X => ρ.real a) → ν • a ∉ X.addSubgroupInProof_3 ∧ ∀ g' k' (Y : SubgroupRingAutMatrixActionData g' k' Γ)
    (φ : Hom Y X) b, ν • a - φ.real b ∈ X.addSubgroupInProof_3 → ∀ S, Y.AlgebraicNumbersPrimeCondition S → X.AlgebraicNumbersPrimeCondition S

def RealRangeCondition : Prop := RealCondition_9 fun {g _ Γ} X => ∀ G (W : SubgroupRingAutMatrixActionData G 1 Γ) (ψ : Hom X W) (χ : Hom W X) g' k'
  (Y : SubgroupRingAutMatrixActionData g' k' Γ) (φ : Hom Y W) a b (ν : ℕ), ψ.IsometrySymRealActionData → (∀ x, χ.real (ψ.real x) = x) → φ.IsometrySymRealActionData →
  ν ≠ 0 → EvenLatticeCondition X (.range fun j : ℤ => j • a) → ν • ψ.real a - φ.real b ∈ W.addSubgroupInProof_3 →
    ∃ (N : Matrix (Fin g') (Fin g) ℂ) (Q : Matrix (Fin g) (Fin g') ℂ), Q * N = k' • 1 ∧
      (∀ x ∈ X.addSubgroupInProof_3, ∃ l, N *ᵥ mapsToIdentity X.Ω x = mapsToIdentity Y.Ω (weierstrassPIdentity l)) ∧
        ∀ l, ∃ x ∈ X.addSubgroupInProof_3, Q *ᵥ mapsToIdentity Y.Ω (weierstrassPIdentity l) = mapsToIdentity X.Ω x

abbrev NumberFieldAlgebraicNumbersCondition_17 (p : ∀ {K : snocLast} [NumberField K] {A : OverSpecGrpGaloisData K} {e : AlgebraicNumbers →+* ℂ} {m : ℕ}, MatrixLinearIndependentCondition A.X (Fin m) →
    ((Fin (dim A) → ℂ) →+ Pt A (e.comp (algebraMap K AlgebraicNumbers))) → Prop) : Prop :=
  ∀ (K : snocLast) [NumberField K] (A : OverSpecGrpGaloisData K) (e : AlgebraicNumbers →+* ℂ) m (c : MatrixLinearIndependentCondition A.X (Fin m)) U (t : Fin (dim A) → _) u,
    OpensSurjSurjectiveData (U := U) t u → p (e := e) c u

def RealCondition : Prop := NumberFieldAlgebraicNumbersCondition_17 fun c u => ∃ k, Nonempty (MatrixLinearCoverActionData c u k)

def RealCondition_3 : Prop := NumberFieldAlgebraicNumbersCondition_17 fun c u => ∀ k (Z : MatrixLinearCoverActionData c u k), ∃ X, Z.MeasureMassUnivIntegrableData X

def RealCondition_4 : Prop := NumberFieldAlgebraicNumbersCondition_17 fun c u => ∀ k (Z : MatrixLinearCoverActionData c u k) X, Z.MeasureMassUnivIntegrableData X →
  X.NeZeroEvenEvenActionData 2 Z.infinitePlaceEqZero ∧ (∀ a, ∃ i, Z.infinitePlaceEqZero i a ≠ 0) ∧ ∀ σ a a', X.ArithmeticAbelianHeightsCondition_4 σ a a' ↔ Z.MatrixAlgCondition σ.1 a a'

def IsAlgClosedValuationCondition : Prop := NumberFieldAlgebraicNumbersCondition_17 fun {K _ A e m} c u => ∀ k (Z : MatrixLinearCoverActionData c u k) X (P : Pt A (RingHom.id K)),
  Z.MeasureMassUnivIntegrableData X → ∃ a, X.ArithmeticAbelianHeightsCondition_2 a ∧ ∀ j : ℤ, Z.CoverXIdentityCondition (j • P) (j • a) ∧ (j • a ∈ X.addSubgroupInProof_3 ↔ j • P = 0) ∧
    ∀ y y' : Fin m → K, c.AevalIdentityCondition (j • P).xIdentity_2 y → c.AevalIdentityCondition (-(j • P)).xIdentity_2 y' → ∃ w,
      IdealSpanCondition (e.comp (algebraMap K AlgebraicNumbers)) w (Z.infinitePlaceEqZero · (j • a)) ∧ logHeight w = 2 * (logHeight y + logHeight y')

def RingHomOpensCondition : Prop := NumberFieldAlgebraicNumbersCondition_17 fun {K _ A _ _} c u => ∀ k (Z : MatrixLinearCoverActionData c u k) X (α : Type)
  (P : α → Pt A (RingHom.id K)) (a : α → _), Z.MeasureMassUnivIntegrableData X → (∀ j, Z.CoverXIdentityCondition (P j) (a j)) →
    (∀ O : A.X.left.Opens, (O : Set A.X.left).Nonempty → ∃ j, ⊤ ≤ (P j).xIdentity_2 ⁻¹ᵁ O) → EvenLatticeCondition X (.range a)

def GrpCoverCondition : Prop := NumberFieldAlgebraicNumbersCondition_17 fun {_ _ A _ _} c u => ∀ k (Z : MatrixLinearCoverActionData c u k) X
  (f : Grp.mk A.X ⟶ Grp.mk A.X), Z.MeasureMassUnivIntegrableData X →
    ∃ ρ : Hom X X, ∀ a, (Z.cover (ρ.real a)).hom = (Z.cover a).hom ≫ f.hom.hom

def PrimeAsIdealCondition : Prop := NumberFieldAlgebraicNumbersCondition_17 fun {K _ A _ _} c u => ∀ k (Z : MatrixLinearCoverActionData c u k) X S (w : MatrixSubmoduleArithmeticAction K), Z.MeasureMassUnivIntegrableData X →
  X.AlgebraicNumbersPrimeCondition S → (∀ p ∈ S, p.Prime → (p : 𝓞 K) ∉ w.asIdeal) → MvPolynomialSubtypeCondition A w

def AbelianSettingSiegelCondition : Prop := ∀ g (Ω : AbelianSetting.SiegelImpl g) (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) y,
  IdealSpanCondition i y (intermediateFieldInProof_3 8 Ω.1) → AbelianSetting.GroundNumberFieldCondition_3 Ω (128 * finrank ℚ L) (128 * logHeight y)

def MatrixNumberFieldCondition : Prop := ∀ (g N : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) (a : V (Fin g)) (L : Type) [Field L] [NumberField L]
  (i : L →+* ℂ) (y : ℕ → toLexInProof (Fin g) N → L), subringMvPolynomial Ω → N ≠ 0 → 4 ∣ N → (∀ j, IdealSpanCondition i (y j) (valuationIdentity_4 N Ω (j • a))) →
    ∃ η : ℝ, Filter.Tendsto (fun j : ℕ => logHeight (y j) / j ^ 2) Filter.atTop (nhds η)

open AbelianSetting in
def ExplicitInequalitiesImpl : Prop := ∀ e C, CosSinDistCondition e C → AbelianVarietyCondition_2 (hcoeffHnorm_3 e C) ∧ IsDenseSubmoduleCondition (hcoeffHnorm_3 e C) ∧
  IsDenseSubmoduleCondition_2 (hcoeffHnorm_3 e C) ∧
    ∀ c, AbelianSetting.CharZeroIntermediateFieldCondition_2 c → IsDenseSubmoduleCondition_3 fun g d => hcoeffHnorm_3 e C g d * (c (g, d, 1) + 1)

def PairFilterLogUpdateCommData : Prop := ∀ e C : ℕ → ℕ → ℕ, (Computable₂ e → Computable₂ C → Computable₂ (hcoeffHnorm_3 e C)) ∧
  ∀ G, ClosedImpl.ValuationCondition G → (∀ t n, e t n ≤ G (t + n)) → (∀ t n, C t n ≤ G (t + n)) →
    ∀ g d, hcoeffHnorm_3 e C g d ≤ ClosedImpl.jump^[3] G (g + d)

open AbelianSetting in
def RealCondition_7 : Prop := ∀ c c' : ℕ → ℕ → ℕ, (∀ g d, c g d ≤ c' g d) → (AbelianVarietyCondition_2 c → AbelianVarietyCondition_2 c') ∧
  (IsDenseSubmoduleCondition c → IsDenseSubmoduleCondition c') ∧ (IsDenseSubmoduleCondition_2 c → IsDenseSubmoduleCondition_2 c') ∧
    (IsDenseSubmoduleCondition_3 c → IsDenseSubmoduleCondition_3 c')

def CMFieldPropertiesRangeSumCondition : Prop := AbelianSetting.GroundNumberFieldCondition_9 ∧ ExplicitInequalitiesImpl ∧ PairFilterLogUpdateCommData ∧ RealCondition_7

end ExplicitAbelianVarieties.ThetaHeights
