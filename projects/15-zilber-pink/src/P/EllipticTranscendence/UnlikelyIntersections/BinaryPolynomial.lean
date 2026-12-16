import Mathlib
import P.EllipticTranscendence.UnlikelyIntersections.IdealMvPolynomialCondition
import P.EllipticTranscendence.IsogenyEstimates.AddValuationWithTop
import P.EllipticTranscendence.PeriodLattices.Hyp
import P.EllipticTranscendence.NonstandardPointCounting.ZetaEmb

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace DimFinrankCondition_2

open Filter NumberField IsDedekindDomain UnlikelyIntersections.Z JInvariantUnlikelyIntersections IsogenyEstimates

noncomputable section

def aevalEqZero {F ι : Type} [Field F] [Fintype ι] (a : ι → ℤ) (x : ι → F) : F := ∏ i, x i ^ a i

theorem projEqInProof_2 {F : Type} [Field F] {n : ℕ} (a : Fin n → ℤ) (x : Fin n → F) : optionEquivLeftEqZero a x = aevalEqZero a x := rfl

def finrankEqSubmodule {F ι κ : Type} [Field F] [Fintype ι] (b : κ → ι → ℤ) (x : ι → F) : κ → F := fun l => aevalEqZero (b l) x

def subgroupInProof_19 {F ι : Type} [Field F] (x : ι → F) : Prop := ∀ i, x i ≠ 0

def submoduleRatFunc {F ι : Type} [Field F] [Fintype ι] (x : ι → F) : Submodule ℤ (ι → ℤ) :=
  Submodule.span ℤ {a | aevalEqZero a x = 1}

def submoduleInProof_411 (C : Type) {F ι : Type} [Field C] [Field F] [Algebra C F] [Fintype ι] (x : ι → F) :
    Submodule ℤ (ι → ℤ) :=
  Submodule.span ℤ {a | ∃ c : C, algebraMap C F c = aevalEqZero a x}

def submoduleInProof_308 {F ι : Type} [Field F] [Fintype ι] (x : ℕ → ι → F) : Submodule ℤ (ι → ℤ) :=
  Submodule.span ℤ {a | ∀ᶠ m in hyp, aevalEqZero a (x m) = 1}

def submoduleInProof_232 (C : Type) {F ι : Type} [Field C] [Field F] [Algebra C F] [Fintype ι] (x : ℕ → ι → F) :
    Submodule ℤ (ι → ℤ) :=
  Submodule.span ℤ {a | ∀ᶠ m in hyp, ∃ c : C, algebraMap C F c = aevalEqZero a (x m)}

abbrev finrankInProof_8 {ι : Type} (L : Submodule ℤ (ι → ℤ)) : ℕ := Module.finrank ℤ L

def mvPolynomialEqAlgebraMap_10 (C : Type) [Field C] {ι : Type} (L : Submodule ℤ (ι → ℤ)) : Submodule C (ι → C) :=
  Submodule.span C ((fun (a : ι → ℤ) (i : ι) => ((a i : ℤ) : C)) '' (L : Set (ι → ℤ)))

def aevalLeMul (C : Type) {F ι : Type} [Field C] [Field F] [Algebra C F] (x : ι → F) : ℕ :=
  (UnlikelyIntersections.setTrdeg C (Set.range x)).toNat

def mulEqDiagonal {F ι : Type} (x : ℕ → ι → F) : ι → UnlikelyIntersections.Z.DualNumberInProof F := fun i => Germ.ofFun fun m => x m i

instance instCharZeroDualNumber (F : Type) [Field F] [CharZero F] : CharZero (UnlikelyIntersections.Z.DualNumberInProof F) :=
  charZero_of_injective_ringHom
    (RingHom.injective ((Germ.coeRingHom hyp).comp (Pi.constRingHom ℕ F) : F →+* UnlikelyIntersections.Z.DualNumberInProof F))

abbrev algS (C F : Type) [Field C] [Field F] [Algebra C F] : Algebra (UnlikelyIntersections.Z.DualNumberInProof C) (UnlikelyIntersections.Z.DualNumberInProof F) :=
  (dualNumber_9 (algebraMap C F)).toAlgebra

def letIAlgS (C : Type) {F ι : Type} [Field C] [Field F] [Algebra C F] (x : ℕ → ι → F) : ℕ :=
  letI := algS C F
  aevalLeMul (UnlikelyIntersections.Z.DualNumberInProof C) (mulEqDiagonal x)

def SubmoduleSubringIdentityCondition {F ι : Type} [Field F] [Fintype ι] (x : ι → F) (L : ℕ) : Prop :=
  ∀ e : ι → ℤ, (∀ i, |e i| ≤ (L : ℤ)) → (∀ a ∈ submoduleRatFunc x, a ⬝ᵥ e = 0) → e = 0

def evalIdentity_7 {F ι : Type} [Field F] [CharZero F] [Fintype ι] (x : ι → F) : ℝ := ∑ i, affineHeightImpl (x i)

abbrev singleIdentityLeD : Type := AlgebraicNumbersImpl ≃ₐ[ℚ] AlgebraicNumbersImpl

def cjImpl {F ι : Type} [Field F] [Algebra ℚ F] (σ : F ≃ₐ[ℚ] F) (x : ι → F) : ι → F := fun i => σ (x i)

def ringHomEqSupport {F ι : Type} [Field F] [Algebra ℚ F] (x : ι → F) : ℕ :=
  Module.finrank ℚ (IntermediateField.adjoin ℚ (Set.range x))

def elimInProof_4 {n : ℕ} (x : ℕ → Fin n → AlgebraicNumbersImpl) (m : ℕ) : ℕ := ringHomEqSupport (x m) + 2

def DepConstantFamilyCondition (n : ℕ) : Prop :=
  ∀ x : ℕ → Fin n → AlgebraicNumbersImpl, (∀ m, subgroupInProof_19 (x m)) → submoduleInProof_308 x = ⊥ → ∀ᶠ m in hyp, finrankInProof_8 (submoduleRatFunc (x m)) ≤ aevalLeMul ℚ (mulEqDiagonal x)

def LinearIndependentFinrankCondition {n : ℕ} (x : ℕ → Fin n → AlgebraicNumbersImpl) : Prop :=
  ∀ (k : ℕ) (b : Fin k → Fin n → ℤ), k < n → LinearIndependent ℤ b →
    ∀ᶠ m in hyp, aevalLeMul ℚ (mulEqDiagonal x) + k <
      aevalLeMul ℚ (mulEqDiagonal fun m => finrankEqSubmodule b (x m)) + finrankInProof_8 (Submodule.span ℤ (Set.range b) ⊔ submoduleRatFunc (x m))

def B1Impl : Prop :=
  ∀ (C F ι : Type) [Field C] [Field F] [Algebra C F] [Fintype ι],
    (∀ x : ι → F, subgroupInProof_19 x → ∀ a b : ι → ℤ, aevalEqZero (a + b) x = aevalEqZero a x * aevalEqZero b x ∧ aevalEqZero a x ≠ 0 ∧
      (∀ r : ℤ, aevalEqZero (r • a) x = aevalEqZero a x ^ r) ∧ (a ∈ submoduleRatFunc x ↔ aevalEqZero a x = 1) ∧
      (a ∈ submoduleInProof_411 C x ↔ ∃ c : C, algebraMap C F c = aevalEqZero a x)) ∧
    ∀ x : ℕ → ι → F, (∀ m, subgroupInProof_19 (x m)) →
      (∀ a, a ∈ submoduleInProof_308 x ↔ ∀ᶠ m in hyp, aevalEqZero a (x m) = 1) ∧
      (∀ a, a ∈ submoduleInProof_232 C x ↔ ∀ᶠ m in hyp, ∃ c : C, algebraMap C F c = aevalEqZero a (x m)) ∧
      (∀ᶠ m in hyp, submoduleInProof_308 x ≤ submoduleRatFunc (x m)) ∧ (∀ᶠ m in hyp, submoduleInProof_232 C x ≤ submoduleInProof_411 C (x m)) ∧
      subgroupInProof_19 (mulEqDiagonal x) ∧ ∀ a, aevalEqZero a (mulEqDiagonal x) = Germ.ofFun fun m => aevalEqZero a (x m)

def B2Impl : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (B L : Submodule ℤ (ι → ℤ)),
    finrankInProof_8 (B ⊔ L) + finrankInProof_8 (B ⊓ L) = finrankInProof_8 B + finrankInProof_8 L ∧
    (∃ b : Fin (finrankInProof_8 B) → ι → ℤ, LinearIndependent ℤ b ∧ Submodule.span ℤ (Set.range b) = B) ∧
    (∃ J : Finset ι, J.card + finrankInProof_8 B = Fintype.card ι ∧ ∀ a ∈ B, (∀ i, i ∉ J → a i = 0) → a = 0) ∧
    (Fintype.card ι ≤ finrankInProof_8 B → ∃ r : ℕ, 0 < r ∧ ∀ a : ι → ℤ, (r : ℤ) • a ∈ B) ∧
    (∀ q : ℤ, q ≠ 0 → (∀ a ∈ L, q • a ∈ B) → finrankInProof_8 L ≤ finrankInProof_8 B) ∧
    ∀ (κ : Type) [Fintype κ] (a : κ → ι → ℤ),
      (∀ v ∈ L, ∃ q : ℤ, q ≠ 0 ∧ q • v ∈ Submodule.span ℤ (Set.range a)) →
      ∃ T : Finset κ, finrankInProof_8 (B ⊔ L) ≤ T.card + finrankInProof_8 B ∧ ∀ (C : Type) [Field C] [CharZero C] (lam : κ → C),
        (∑ l ∈ T, lam l • fun i => ((a l i : ℤ) : C)) ∈ mvPolynomialEqAlgebraMap_10 C B → ∀ l ∈ T, lam l = 0

def MatrixDetCondition : Prop :=
  ∀ (α : Type) (O : ℕ → Set α) (P : ℕ → ℕ → α → Prop), (∀ m, (O m).Nonempty) →
    (∀ s : ℕ → α, (∀ m, s m ∈ O m) → ∃ t, ∀ᶠ m in hyp, P t m (s m)) →
      ∃ t0, ∀ᶠ m in hyp, ∀ s ∈ O m, ∃ t ≤ t0, P t m s

def MvPowerSeriesMonomialCondition : Prop :=
  (∀ (C E E' ι : Type) [Field C] [Field E] [Field E'] [Algebra C E] [Algebra C E'] [Fintype ι]
    (x : ι → E) (y : ι → E'),
    (∀ G : MvPolynomial ι C, MvPolynomial.aeval x G = 0 → MvPolynomial.aeval y G = 0) → aevalLeMul C y ≤ aevalLeMul C x) ∧
  (∀ (E E' ι κ : Type) [Field E] [Field E'] [CharZero E] [CharZero E'] [Fintype ι] [Fintype κ]
    (x : ι → E) (y : ι → E') (b : κ → ι → ℤ), subgroupInProof_19 x → subgroupInProof_19 y →
    (∀ G : MvPolynomial ι ℤ, MvPolynomial.aeval x G = 0 ↔ MvPolynomial.aeval y G = 0) →
      aevalLeMul ℚ (finrankEqSubmodule b x) = aevalLeMul ℚ (finrankEqSubmodule b y) ∧ aevalLeMul ℚ x = aevalLeMul ℚ y) ∧
  (∀ (C E ι κ π : Type) [Field C] [Field E] [CharZero C] [CharZero E] [Algebra C E] [Fintype ι]
    [Fintype κ] [Fintype π] (p : π → E) (y : ι → E) (b : κ → ι → ℤ),
    (∀ l, finrankEqSubmodule b y l ∈ IntermediateField.adjoin C (Set.range p)) →
      aevalLeMul C (Sum.elim p y) + aevalLeMul ℚ (finrankEqSubmodule b y) ≤ aevalLeMul C p + aevalLeMul ℚ y) ∧
  ∀ (C E ι : Type) [Field C] [Field E] [Algebra C E] [Fintype ι] (x : ι → E),
    ∃ I : Finset ι, I.card = aevalLeMul C x ∧ AlgebraicIndependent C (fun i : I => x i) ∧
      ∀ i, IsAlgebraic (IntermediateField.adjoin C (Set.range fun i : I => x i)) (x i)

def IntermediateFieldFiniteDimensional_3 : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] [Algebra.IsAlgebraic ℚ F],
    (∀ u v : F, 0 ≤ affineHeightImpl u ∧ affineHeightImpl (u * v) ≤ affineHeightImpl u + affineHeightImpl v ∧ affineHeightImpl (u / v) ≤ affineHeightImpl u + affineHeightImpl v ∧
      affineHeightImpl (u - 1) ≤ affineHeightImpl u + 1 ∧ ∀ r : ℤ, affineHeightImpl (u ^ r) = |(r : ℝ)| * affineHeightImpl u) ∧
    (∀ (ι : Type) [Fintype ι] (y : ι → F) (G : MvPolynomial ι ℤ),
      affineHeightImpl (MvPolynomial.aeval y G) ≤ G.totalDegree * evalIdentity_7 y + IsogenyEstimates.G.l1InProof_2 G) ∧
    (∀ (ι : Type) [Fintype ι] (y : ι → F) (a : ι → ℤ) (T : ℝ), (∀ i, |(a i : ℝ)| ≤ T) →
      affineHeightImpl (aevalEqZero a y) ≤ T * evalIdentity_7 y) ∧
    ∀ (n : ℕ) (y : Fin n → F) (a : Fin n → ℤ) (H : ℝ) (Q : ℕ), subgroupInProof_19 y → (∀ i, affineHeightImpl (y i) ≤ H) → a ≠ 0 →
      aevalEqZero a y = 1 → 1 ≤ Q →
      (∃ b : Fin n → ℤ, b ≠ 0 ∧ (∀ j, |b j| ≤ (Q : ℤ) ^ n) ∧ (∀ j, a j = 0 → b j = 0) ∧
        affineHeightImpl (aevalEqZero b y) ≤ n * H / Q) ∧
      (50 * (n : ℝ) * H * (ringHomEqSupport y : ℝ) ^ 3 < Q → ∃ c : Fin n → ℤ, c ≠ 0 ∧ aevalEqZero c y = 1 ∧
        (∀ j, |c j| ≤ 2 * (ringHomEqSupport y : ℤ) ^ 2 * (Q : ℤ) ^ n) ∧ ∀ j, a j = 0 → c j = 0)

def SubmoduleSpanCondition_5 : Prop :=
  ∀ (n : ℕ) (L : Submodule ℤ (Fin n → ℤ)) (T : ℕ), 1 ≤ T →
    (∀ a ∈ L, a ≠ 0 → ∃ b ∈ L, b ≠ 0 ∧ (∀ j, a j = 0 → b j = 0) ∧ ∀ j, |b j| ≤ (T : ℤ)) →
    (∃ b : Fin n → Fin n → ℤ, (∀ l, b l ∈ L) ∧ (∀ l j, |b l j| ≤ (T : ℤ)) ∧
      ∀ v ∈ L, ∃ q : ℤ, q ≠ 0 ∧ q • v ∈ Submodule.span ℤ (Set.range b)) ∧
    (finrankInProof_8 L < n → ∃ e : Fin n → ℤ, e ≠ 0 ∧ (∀ j, |e j| ≤ (T : ℤ) ^ n) ∧ ∀ a ∈ L, a ⬝ᵥ e = 0)

def MvPowerSeriesSliceCondition : Prop :=
  ∀ (n : ℕ) (x : Fin n → AlgebraicNumbersImpl), (Set.range fun σ : singleIdentityLeD => cjImpl σ x).Finite ∧
    (Set.range fun σ : singleIdentityLeD => cjImpl σ x).ncard = ringHomEqSupport x ∧ 1 ≤ ringHomEqSupport x ∧
    ∀ σ : singleIdentityLeD, submoduleRatFunc (cjImpl σ x) = submoduleRatFunc x ∧ ringHomEqSupport (cjImpl σ x) = ringHomEqSupport x ∧ (∀ i, affineHeightImpl (cjImpl σ x i) = affineHeightImpl (x i)) ∧
      ∀ a, aevalEqZero a (cjImpl σ x) = σ (aevalEqZero a x)

def PtsMatrixCondition : Prop :=
  ∀ (C F κ : Type) [Field C] [Field F] [CharZero C] [Algebra C F] (y : κ → F),
    AlgebraicIndependent C y → ∀ v : κ → F, ∃ δ : Derivation C F F, ∀ k, δ (y k) = v k

def MvPolynomialExpCondition : Prop :=
  ∀ (C F ι : Type) [Field C] [Field F] [CharZero C] [IsAlgClosed C] [Algebra C F] [Fintype ι]
    (η : ι → F) (γ : ι → C) (w : F), subgroupInProof_19 η →
    (∀ δ : Derivation C F F, δ w = ∑ i, γ i • (δ (η i) / η i)) → γ ∈ mvPolynomialEqAlgebraMap_10 C (submoduleInProof_411 C η)

def CharZeroIsAlgClosedCondition_10 : Prop :=
  ∀ (C F ι L Z : Type) [Field C] [Field F] [CharZero C] [IsAlgClosed C] [Algebra C F] [Fintype ι]
    [Fintype L] [Fintype Z] (Δ : Set (Derivation C F F)) (η : ι → F) (c : L → ι → C) (w : L → F)
    (D : Z → Derivation C F F) (ixImpl : Z → ι), subgroupInProof_19 η →
    (∀ f : F, (∀ δ ∈ Δ, δ f = 0) → ∃ a : C, algebraMap C F a = f) →
    (∀ lam : L → C, (∑ l, lam l • c l) ∈ mvPolynomialEqAlgebraMap_10 C (submoduleInProof_411 C η) → lam = 0) →
    (∀ δ ∈ Δ, ∀ l, δ (w l) = ∑ i, c l i • (δ (η i) / η i)) →
    (∀ k, D k ∈ Δ) → (∀ k k', D k (η (ixImpl k')) = 0 ↔ k ≠ k') →
      Fintype.card L + Fintype.card Z ≤ aevalLeMul C (Sum.elim η w)

def IntermediateFieldDisjointCondition : Prop :=
  ∀ (C F ι : Type) [Field C] [Field F] [CharZero C] [IsAlgClosed C] [Algebra C F] [Fintype ι]
    (η : ℕ → ι → F), (∀ m, subgroupInProof_19 (η m)) →
      ∀ᶠ m in hyp, finrankInProof_8 (submoduleInProof_411 C (η m)) + aevalLeMul C (η m) ≤ finrankInProof_8 (submoduleInProof_232 C η) + letIAlgS C η

def ProjCondition_3 : Prop := B1Impl → MvPowerSeriesMonomialCondition → PtsMatrixCondition → MvPolynomialExpCondition
def ProjCondition_4 : Prop := MvPowerSeriesMonomialCondition → MvPolynomialExpCondition → CharZeroIsAlgClosedCondition_10
def ProjCondition_2 : Prop := B1Impl → B2Impl → MvPowerSeriesMonomialCondition → PtsMatrixCondition → CharZeroIsAlgClosedCondition_10 → IntermediateFieldDisjointCondition

def notInPrime {n : ℕ} (x : ℕ → Fin n → AlgebraicNumbersImpl) : Prop := 0 < n ∧ (∀ m, subgroupInProof_19 (x m)) ∧ submoduleInProof_308 x = ⊥ ∧ LinearIndependentFinrankCondition x

def M1Impl : Prop :=
  ∀ (n : ℕ) (x : ℕ → Fin n → AlgebraicNumbersImpl), (∀ k < n, DepConstantFamilyCondition k) → (∀ m, subgroupInProof_19 (x m)) → submoduleInProof_308 x = ⊥ →
    (∀ᶠ m in hyp, aevalLeMul ℚ (mulEqDiagonal x) < finrankInProof_8 (submoduleRatFunc (x m))) → notInPrime x

def AlgebraicNumbersIsCMCondition : Prop :=
  ∀ (n : ℕ) (x : ℕ → Fin n → AlgebraicNumbersImpl), notInPrime x → (∀ σ : ℕ → singleIdentityLeD, notInPrime fun m => cjImpl (σ m) (x m)) ∧
    ∀ L : ℕ, ∀ᶠ m in hyp, SubmoduleSubringIdentityCondition (x m) L

def M3Impl : Prop :=
  ∀ (n : ℕ) (x : ℕ → Fin n → AlgebraicNumbersImpl), notInPrime x → ∀ B : Submodule ℤ (Fin n → ℤ), finrankInProof_8 B < n →
    ∃ (k N : ℕ) (b : Fin k → Fin n → ℤ) (α : Fin (N + 1) → Fin n → ℤ)
      (g : Fin (N + 1) → MvPolynomial (Fin k) ℤ), (∀ l, b l ∈ B) ∧ (∀ i j, i ≠ j → α i - α j ∉ B) ∧
      ∀ᶠ m in hyp, (∀ i, MvPolynomial.aeval (finrankEqSubmodule b (x m)) (g i) ≠ 0) ∧
        ∑ i, MvPolynomial.aeval (finrankEqSubmodule b (x m)) (g i) * aevalEqZero (α i) (x m) = 0

def BaseSubmoduleMatrixCondition : Prop := B1Impl → B2Impl → M1Impl
def BaseSubmoduleMatrixCondition_11 : Prop := B1Impl → B2Impl → MvPowerSeriesMonomialCondition → MvPowerSeriesSliceCondition → AlgebraicNumbersIsCMCondition
def BaseSubmoduleMatrixCondition_9 : Prop := B1Impl → B2Impl → MvPowerSeriesMonomialCondition → M3Impl

abbrev hcoordEachInl : Type := FractionRing (PowerSeries ℂ)

def algebraMapPowerSeries_3 {ι : Type} (f : ι → PowerSeries ℂ) : ι → hcoordEachInl := fun i => algebraMap (PowerSeries ℂ) hcoordEachInl (f i)

def PowerSeriesDerivativeCondition_5 {k c : ℕ} (a : Fin c → Fin k → ℤ) (η W : Fin k → PowerSeries ℂ) : Prop :=
  (∀ j, PowerSeries.derivative (R := ℂ) (η j) = PowerSeries.derivative (R := ℂ) (W j) * η j) ∧
    (∃ j, PowerSeries.derivative (R := ℂ) (W j) ≠ 0) ∧
    ∀ l l', ∃ H : MvPolynomial (Fin 2) ℂ, H ≠ 0 ∧
      MvPolynomial.aeval ![∑ j, a l j • W j, ∑ j, a l' j • W j] H = 0

def MvPolynomialAlgebraicNumbers : Prop :=
  ∀ (k c : ℕ) (pr : Fin 0 → Fin 0 × Fin 0) (subgroupInProof_8 : Finset (MvPolynomial (UnlikelyIntersections.ModelPointCounting.ZetaCarrier 0 k) ℂ))
    (a : Fin c → Fin k → ℤ) (p : UnlikelyIntersections.ModelPointCounting.ZetaCarrier 0 k → ℂ), UnlikelyIntersections.ModelPointCounting.AnalyticAtSubgroupCondition pr subgroupInProof_8 a p →
      ∃ η W : Fin k → PowerSeries ℂ, PowerSeriesDerivativeCondition_5 a η W ∧
        (∀ j, PowerSeries.constantCoeff (η j) = UnlikelyIntersections.F.eeImpl (p (Sum.inr j))) ∧
        ∀ G ∈ subgroupInProof_8, MvPolynomial.aeval (Sum.elim Fin.elim0 η) G = 0

def FinrankSubmoduleCondition_4 {k : ℕ} (L : Submodule ℤ (Fin k → ℤ)) (y : Fin k → ℂ) (η : Fin k → hcoordEachInl) : Prop :=
  finrankInProof_8 (submoduleInProof_411 ℂ η) < k ∧ finrankInProof_8 (submoduleInProof_411 ℂ η ⊔ L) ≤ finrankInProof_8 (submoduleInProof_411 ℂ η) + aevalLeMul ℂ η ∧
    ∀ b ∈ submoduleInProof_411 ℂ η, aevalEqZero b η = algebraMap ℂ hcoordEachInl (aevalEqZero b y)

def C2Impl : Prop :=
  ∀ (k c : ℕ) (a : Fin c → Fin k → ℤ) (η W : Fin k → PowerSeries ℂ) (L : Submodule ℤ (Fin k → ℤ)),
    PowerSeriesDerivativeCondition_5 a η W → (∀ j, PowerSeries.constantCoeff (η j) ≠ 0) →
    (∀ v ∈ L, ∃ q : ℤ, q ≠ 0 ∧ q • v ∈ Submodule.span ℤ (Set.range a)) →
      FinrankSubmoduleCondition_4 L (fun j => PowerSeries.constantCoeff (η j)) (algebraMapPowerSeries_3 η)

def SubmoduleMvPolynomialCondition_3 {n : ℕ} (x : ℕ → Fin n → AlgebraicNumbersImpl) : Prop :=
  ∃ (σ : ℕ → singleIdentityLeD) (η : ℕ → Fin n → hcoordEachInl), (∀ m, subgroupInProof_19 (η m)) ∧
    (∀ G : MvPolynomial (Fin n) ℚ, (∀ᶠ m in hyp, MvPolynomial.aeval (x m) G = 0) →
      ∀ᶠ m in hyp, MvPolynomial.aeval (η m) G = 0) ∧
    ∀ᶠ m in hyp, FinrankSubmoduleCondition_4 (submoduleRatFunc (x m)) (fun j => ((cjImpl (σ m) (x m) j : AlgebraicNumbersImpl) : ℂ)) (η m)

def fEqFinrank : Prop :=
  ∀ (n : ℕ) (x : ℕ → Fin n → AlgebraicNumbersImpl), notInPrime x → (∃ j : ℕ, ∀ᶠ m in hyp, evalIdentity_7 (x m) ≤ (elimInProof_4 x m : ℝ) ^ j) → SubmoduleMvPolynomialCondition_3 x

def logHeightDistinct : Prop := ∀ (n : ℕ) (x : ℕ → Fin n → AlgebraicNumbersImpl), notInPrime x → SubmoduleMvPolynomialCondition_3 x → False

def BaseSubmoduleMatrixCondition_6 : Prop := B1Impl → B2Impl → MvPowerSeriesMonomialCondition → CharZeroIsAlgClosedCondition_10 → C2Impl
def BaseSubmoduleMatrixCondition_7 : Prop := B1Impl → IntermediateFieldFiniteDimensional_3 → SubmoduleSpanCondition_5 → MvPowerSeriesSliceCondition → MvPolynomialAlgebraicNumbers → C2Impl → UnlikelyIntersections.ModelPointCounting.SubgroupMvPolynomialCondition_6 → fEqFinrank
def BaseSubmoduleMatrixCondition_2 : Prop := B1Impl → B2Impl → MvPowerSeriesMonomialCondition → MvPowerSeriesSliceCondition → IntermediateFieldDisjointCondition → logHeightDistinct

def HeightOneSpectrumValuationCondition (F : Type) [Field F] [NumberField F] {ι : Type} (y : ι → F) (θ : ℝ) : Prop :=
  ∀ T : Finset (HeightOneSpectrum (𝓞 F)), (∀ v ∈ T, ∃ i, v.valuation F (y i) ≠ 1) →
    ∑ v ∈ T, Real.log (Ideal.absNorm v.asIdeal : ℝ) ≤ (Module.finrank ℚ F : ℝ) * θ

def AffineHeightCondition_3 {F : Type} [Field F] [CharZero F] {n : ℕ} (u : Fin n → F) (θ : ℝ) : Prop :=
  ∀ σ : F ≃ₐ[ℚ] F, cjImpl σ u ≠ u → ∃ b : Fin n → ℤ, aevalEqZero b (cjImpl σ u / u) ≠ 1 ∧ affineHeightImpl (aevalEqZero b (cjImpl σ u / u)) ≤ θ

def colIdentityMemValuationSubring : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] [Algebra.IsAlgebraic ℚ F] (n Q : ℕ) (u : Fin n → F), subgroupInProof_19 u → 1 ≤ Q →
    SubmoduleSubringIdentityCondition u (Q ^ (n * n)) → AffineHeightCondition_3 u (2 * n * evalIdentity_7 u / Q)

def BinaryPolynomialImpl : Prop :=
  ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι] (y : ι → F), subgroupInProof_19 y →
    HeightOneSpectrumValuationCondition F y (2 * evalIdentity_7 y) ∧ (∀ L : ℕ, 1 ≤ L → SubmoduleSubringIdentityCondition y L → HeightOneSpectrumValuationCondition F y (2 * evalIdentity_7 y / L)) ∧
    0 ≤ logFinrank_12 F y ∧ 0 ≤ logNumberField_2 F ∧
    (∀ (κ : Type) [Fintype κ] (f : κ → ι), logFinrank_12 F (y ∘ f) ≤ logFinrank_12 F y) ∧
    ∀ (κ κ' : Type) (z : κ → F) (z' : κ' → F) (θ θ' : ℝ), HeightOneSpectrumValuationCondition F z θ → HeightOneSpectrumValuationCondition F z' θ' →
      (∀ v : HeightOneSpectrum (𝓞 F), (∀ i, v.valuation F (z i) = 1) → (∀ i, v.valuation F (z' i) = 1) →
        ∀ i, v.valuation F (y i) = 1) → logFinrank_12 F y ≤ θ + θ'

def up {submoduleInProof : Type} [Field submoduleInProof] [Algebra ℚ submoduleInProof] {F : IntermediateField ℚ submoduleInProof} {n : ℕ} (u : Fin n → F) :
    Fin n → submoduleInProof := fun i => (u i : submoduleInProof)

def subIff : Prop :=
  ∀ (submoduleInProof : Type) [Field submoduleInProof] [NumberField submoduleInProof] [IsGalois ℚ submoduleInProof] (F : IntermediateField ℚ submoduleInProof) (n μ : ℕ)
    (u : Fin n → F) (θ : ℝ) (H : Subgroup (submoduleInProof ≃ₐ[ℚ] submoduleInProof)), subgroupInProof_19 u → 0 ≤ θ → HeightOneSpectrumValuationCondition F u θ → AffineHeightCondition_3 (up u) θ →
    F.fixingSubgroup ≤ H → ((fun σ => cjImpl σ (up u)) '' (H : Set (submoduleInProof ≃ₐ[ℚ] submoduleInProof))).ncard ≤ μ →
    ∀ T : Finset (HeightOneSpectrum (𝓞 F)),
      (∀ v ∈ T, ∃ w : HeightOneSpectrum (𝓞 submoduleInProof), w.asIdeal.LiesOver v.asIdeal ∧
        ∃ σ ∈ H, σ ∈ Ideal.inertia (submoduleInProof ≃ₐ[ℚ] submoduleInProof) w.asIdeal ∧ cjImpl σ (up u) ≠ up u) →
      ∑ v ∈ T, Real.log (Ideal.absNorm v.asIdeal : ℝ) ≤
        (Module.finrank ℚ F : ℝ) * (θ + 2 * (μ : ℝ) ^ 2 * (θ + 1))

def ModelSpecCondition : Prop :=
  ∀ (submoduleInProof : Type) [Field submoduleInProof] [NumberField submoduleInProof] [IsGalois ℚ submoduleInProof] (F : IntermediateField ℚ submoduleInProof) (n D : ℕ)
    (u : Fin n → F) (θ : ℝ), subgroupInProof_19 u → 0 ≤ θ → HeightOneSpectrumValuationCondition F u θ → AffineHeightCondition_3 (up u) θ → Module.finrank ℚ F ≤ D →
    ∀ Ps : Finset ℕ, (∀ p ∈ Ps, p.Prime ∧ ∃ w : HeightOneSpectrum (𝓞 submoduleInProof), (p : 𝓞 submoduleInProof) ∈ w.asIdeal ∧
        ∃ σ ∈ Ideal.inertia (submoduleInProof ≃ₐ[ℚ] submoduleInProof) w.asIdeal, cjImpl σ (up u) ≠ up u) →
      ∑ p ∈ Ps, Real.log p ≤ 3 * (D : ℝ) ^ 3 * (θ + 1)

def ModelSpecCondition_2 : Prop :=
  ∀ (submoduleInProof : Type) [Field submoduleInProof] [NumberField submoduleInProof] [IsGalois ℚ submoduleInProof] (K : IntermediateField ℚ submoduleInProof) (n μ : ℕ)
    (s : Fin n → K) (θ : ℝ) (H : Subgroup (submoduleInProof ≃ₐ[ℚ] submoduleInProof)) (Ps : Finset ℕ), subgroupInProof_19 s → 0 ≤ θ → HeightOneSpectrumValuationCondition K s θ →
    AffineHeightCondition_3 (up s) θ → IntermediateField.adjoin ℚ (Set.range (up s)) = K → K.fixingSubgroup ≤ H →
    ((fun σ => cjImpl σ (up s)) '' (H : Set (submoduleInProof ≃ₐ[ℚ] submoduleInProof))).ncard ≤ μ →
    (∀ p : ℕ, p.Prime → p ∉ Ps → Module.finrank ℚ K < p ∧ ∀ w : HeightOneSpectrum (𝓞 submoduleInProof),
      (p : 𝓞 submoduleInProof) ∈ w.asIdeal → Ideal.inertia (submoduleInProof ≃ₐ[ℚ] submoduleInProof) w.asIdeal ≤ H) →
    ∃ K1 : IntermediateField ℚ K, Module.finrank K1 K ≤ μ ∧
      logNumberField_2 K1 ≤ (Module.finrank ℚ K : ℝ) * ∑ p ∈ Ps, Real.log p ∧
      logNumberField_2 K ≤ (Module.finrank ℚ K : ℝ) * ∑ p ∈ Ps, Real.log p + μ * (θ + 2 * (μ : ℝ) ^ 2 * (θ + 1))

def submoduleMatrix_2 {n : ℕ} (s u : Fin n → AlgebraicNumbersImpl) (Y : ℝ) : Set singleIdentityLeD :=
  {σ | (∀ (τ : singleIdentityLeD) (i : Fin n), σ (τ (u i)) = τ (u i)) ∧ ∀ τ τ' : singleIdentityLeD,
    (∀ k, affineHeightImpl (τ (s k) / τ' (s k)) ≤ Y) → ∀ l, σ (τ (s l) / τ' (s l)) = τ (s l) / τ' (s l)}

def SingleLieSubalgebraCases {n : ℕ} (s u : Fin n → AlgebraicNumbersImpl) (Y : ℝ) : Set (Fin n → AlgebraicNumbersImpl) := (fun σ => cjImpl σ s) '' submoduleMatrix_2 s u Y

def snocLast {n : ℕ} (s : Fin n → AlgebraicNumbersImpl) (μ : ℕ) (E1Impl E θ : ℝ) : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : NumberField K) (φ : K →+* AlgebraicNumbersImpl) (s' : Fin n → K)
    (K1 : IntermediateField ℚ K), (∀ i, φ (s' i) = s i) ∧ Module.finrank ℚ K = ringHomEqSupport s ∧
      Module.finrank K1 K ≤ μ ∧ logNumberField_2 K1 ≤ E1Impl ∧ logNumberField_2 K ≤ E ∧ HeightOneSpectrumValuationCondition K s' θ

def AlgebraicNumbersSubgroupCondition : Prop :=
  ∀ (n μ IsNoetherianRingIsAlgebraicCondition valuationSubringInProof_4 : ℕ) (s : Fin n → AlgebraicNumbersImpl) (A : Fin n → Fin n → ℤ) (Y : ℝ), 0 < n → subgroupInProof_19 s → 1 ≤ IsNoetherianRingIsAlgebraicCondition → 1 ≤ valuationSubringInProof_4 →
    0 ≤ Y → SubmoduleSubringIdentityCondition s (IsNoetherianRingIsAlgebraicCondition ^ (n * n)) → SubmoduleSubringIdentityCondition (finrankEqSubmodule A s) (valuationSubringInProof_4 ^ (n * n)) → (SingleLieSubalgebraCases s (finrankEqSubmodule A s) Y).ncard ≤ μ →
      snocLast s μ (10 * n * (ringHomEqSupport s : ℝ) ^ 9 * (Y + 2 * n * evalIdentity_7 (finrankEqSubmodule A s) / valuationSubringInProof_4 + 1))
        (10 * n * (ringHomEqSupport s : ℝ) ^ 9 * (Y + 2 * n * evalIdentity_7 (finrankEqSubmodule A s) / valuationSubringInProof_4 + 1) +
          μ * (2 * n * evalIdentity_7 s / IsNoetherianRingIsAlgebraicCondition + 2 * (μ : ℝ) ^ 2 * (2 * n * evalIdentity_7 s / IsNoetherianRingIsAlgebraicCondition + 1))) (2 * n * evalIdentity_7 s / IsNoetherianRingIsAlgebraicCondition)

def Proj {n : ℕ} (x : ℕ → Fin n → AlgebraicNumbersImpl) (X : ℕ → ℕ) (A : ℕ → Fin n → Fin n → ℤ) : Prop :=
  ∃ j0Impl : ℕ, ∀ᶠ m in hyp, (∀ l i, |A m l i| ≤ (X m : ℤ) ^ j0Impl) ∧
    ∃ q : ℤ, q ≠ 0 ∧ ∀ a ∈ submoduleRatFunc (x m), ∑ l, a l • A m l = q • a

def logLeFinrank_2 : Prop :=
  ∀ (n : ℕ) (x : ℕ → Fin n → AlgebraicNumbersImpl) (X : ℕ → ℕ), (∀ m, subgroupInProof_19 (x m)) → (∀ m, 2 ≤ X m) →
    ∃ A : ℕ → Fin n → Fin n → ℤ, Proj x X A ∧ ∀ j : ℕ, ∀ᶠ m in hyp, SubmoduleSubringIdentityCondition (finrankEqSubmodule (A m) (x m)) (X m ^ j)

def BinaryPolynomialSubIffCondition_2 : Prop := B1Impl → B2Impl → IntermediateFieldFiniteDimensional_3 → SubmoduleSpanCondition_5 → colIdentityMemValuationSubring
def BinaryPolynomialSubIffCondition_3 : Prop := B1Impl → BinaryPolynomialImpl
def BinaryPolynomialSubIffCondition : Prop := B1Impl → IntermediateFieldFiniteDimensional_3 → BinaryPolynomialImpl → subIff
def SubIffBinaryPolynomialCondition : Prop := subIff → ModelSpecCondition
def SubIffBinaryPolynomialCondition_2 : Prop := subIff → ModelSpecCondition_2
def BaseSubmoduleMatrixCondition_4 : Prop := B1Impl → IntermediateFieldFiniteDimensional_3 → MvPowerSeriesSliceCondition → colIdentityMemValuationSubring → BinaryPolynomialImpl → ModelSpecCondition → ModelSpecCondition_2 → AlgebraicNumbersSubgroupCondition
def ProjCondition : Prop := B1Impl → logLeFinrank_2

def NatDegreeCoeffCondition_22 {I : Type} (m : Polynomial (MvPolynomial I ℤ)) (δ : ℕ) : Prop :=
  m.natDegree ≤ δ ∧ ∀ i, IsogenyEstimates.G.EncArrTopEncData (m.coeff i) δ

def subInProof_4 {I F : Type} [Field F] (t : I → F) (u : F) (m : Polynomial (MvPolynomial I ℤ)) : F :=
  Polynomial.eval₂ (MvPolynomial.aeval t : MvPolynomial I ℤ →ₐ[ℤ] F).toRingHom u m

def R1Impl : Prop :=
  ∀ (ι : Type) [Fintype ι], ∃ c : ℕ, ∀ (I F : Type) [Field F] (t : I → F) (η : ι → F)
    (m : ι → Polynomial (MvPolynomial I ℤ)) (G : MvPolynomial ι ℤ) (δ : ℕ), 2 ≤ δ →
    (∀ j, 1 ≤ (m j).natDegree ∧ NatDegreeCoeffCondition_22 (m j) δ ∧ subInProof_4 t (η j) (m j) = 0) → IsogenyEstimates.G.EncArrTopEncData G δ →
      ∃ R : Polynomial (MvPolynomial I ℤ), R ≠ 0 ∧ NatDegreeCoeffCondition_22 R (δ ^ c) ∧ subInProof_4 t (MvPolynomial.aeval η G) R = 0

def R2Impl : Prop :=
  ∀ (A B L : Type) [CommRing A] [CommRing B] [IsDomain B] [Field L] [IsAlgClosed L] [Algebra A B]
    [Algebra.IsIntegral A B], Function.Injective (algebraMap A B) →
      ∀ φ : A →+* L, ∃ ψ : B →+* L, ∀ a, ψ (algebraMap A B a) = φ a

def SubmoduleEvalCondition : Prop :=
  ∀ (I ι : Type) [Fintype ι] (t z : I → ℂ) (y : ι → ℂ) (m : ι → Polynomial (MvPolynomial I ℤ)),
    AlgebraicIndependent ℚ t → (∀ j, MvPolynomial.aeval z (m j).leadingCoeff ≠ 0 ∧ subInProof_4 z (y j) (m j) = 0) →
      ∃ η : ι → ℂ, (∀ j, subInProof_4 t (η j) (m j) = 0) ∧ ∀ G : MvPolynomial (I ⊕ ι) ℤ,
        MvPolynomial.aeval (Sum.elim t η) G = 0 → MvPolynomial.aeval (Sum.elim z y) G = 0

def MatrixMvPolynomialCondition_3 : Prop :=
  ∀ (ι : Type) [Fintype ι] (y : ℕ → ι → ℂ) (X : ℕ → ℕ), (∀ m, 2 ≤ X m) →
    ∃ η : ℕ → ι → ℂ, ∀ j : ℕ, ∃ j' : ℕ, ∀ᶠ m in hyp, ∀ G : MvPolynomial ι ℤ, IsogenyEstimates.G.EncArrTopEncData G (X m ^ j) →
      (MvPolynomial.aeval (η m) G = 0 ↔ MvPolynomial.aeval (y m) G = 0) ∧
      (IsAlgebraic ℚ (MvPolynomial.aeval (η m) G) → affineHeightImpl (MvPolynomial.aeval (y m) G) ≤ (X m : ℝ) ^ j')

def AlgebraicNumbersSubgroupCondition_2 : Prop :=
  ∀ (ι : Type) [Fintype ι] (y : ℕ → ι → AlgebraicNumbersImpl) (X : ℕ → ℕ), (∀ m, 2 ≤ X m) → (∀ m, subgroupInProof_19 (y m)) →
    ∃ η : ℕ → ι → ℂ, (∀ m, subgroupInProof_19 (η m)) ∧
      (∀ G : MvPolynomial ι ℤ, MvPolynomial.aeval (mulEqDiagonal η) G = 0 ↔ MvPolynomial.aeval (mulEqDiagonal y) G = 0) ∧
      ∀ j : ℕ, ∃ j' : ℕ, ∀ᶠ m in hyp, ∀ a : ι → ℤ, (∀ i, |a i| ≤ (X m : ℤ) ^ j) →
        (aevalEqZero a (y m) = 1 → aevalEqZero a (η m) = 1) ∧ (a ∈ submoduleInProof_411 AlgebraicNumbersImpl (η m) → affineHeightImpl (aevalEqZero a (y m)) ≤ (X m : ℝ) ^ j')

def detEqFromCols {k n : ℕ} (i : Fin k) (L : Submodule ℤ (Fin k × Fin n → ℤ)) : Submodule ℤ (Fin n → ℤ) :=
  Submodule.span ℤ {a | ∃ v ∈ L, (∀ p : Fin k × Fin n, i < p.1 → v p = 0) ∧ a = fun l => v (i, l)}

def MvPolynomialTotalDegreeCondition_10 : Prop :=
  ∀ k n : ℕ, (∀ L : Submodule ℤ (Fin k × Fin n → ℤ), finrankInProof_8 L = ∑ i, finrankInProof_8 (detEqFromCols i L) ∧ ∀ i a, a ∈ detEqFromCols i L ↔
      ∃ v ∈ L, (∀ p : Fin k × Fin n, i < p.1 → v p = 0) ∧ a = fun l => v (i, l)) ∧
    ∀ (C E : Type) [Field C] [Field E] [Algebra C E] (y : Fin k × Fin n → E) (e : Fin k → ℕ),
      (∀ i, aevalLeMul C (Sum.elim (fun p : {p : Fin k × Fin n // p.1 < i} => y p) fun l => y (i, l)) ≤
        aevalLeMul C (fun p : {p : Fin k × Fin n // p.1 < i} => y p) + e i) → aevalLeMul C y ≤ ∑ i, e i

def AffineHeightCondition_2 {n : ℕ} (X : ℕ → ℕ) (s : ℕ → ℕ → Fin n → AlgebraicNumbersImpl) (i : ℕ) (r : ℕ) (φ : Fin n → Fin i → Fin n → ℤ)
    (j m : ℕ) (s' : Fin n → AlgebraicNumbersImpl) : Prop :=
  0 < r ∧ ∀ l, affineHeightImpl (s' l ^ r / ∏ k : Fin i, aevalEqZero (φ l k) (s k m)) ≤ (X m : ℝ) ^ j

def AlgebraicNumbersProjCondition : Prop :=
  ∀ (n : ℕ) (x : ℕ → Fin n → AlgebraicNumbersImpl) (X : ℕ → ℕ) (A : ℕ → Fin n → Fin n → ℤ) (σ : ℕ → ℕ → singleIdentityLeD), notInPrime x →
    (∀ m, 2 ≤ X m) → Proj x X A → (∀ k m, finrankEqSubmodule (A m) (cjImpl (σ k m) (x m)) = finrankEqSubmodule (A m) (x m)) →
      ∃ i, 1 ≤ i ∧ i ≤ n + 1 ∧ ∃ r φ j, ∀ᶠ m in hyp,
        AffineHeightCondition_2 X (fun k m => cjImpl (σ k m) (x m)) i r φ j m (cjImpl (σ i m) (x m))

def AlgebraicNumbersProjCondition_3 : Prop :=
  ∀ (n : ℕ) (x : ℕ → Fin n → AlgebraicNumbersImpl) (X : ℕ → ℕ) (A : ℕ → Fin n → Fin n → ℤ), notInPrime x → (∀ m, 2 ≤ X m) →
    Proj x X A → ∃ t0 j : ℕ, ∀ᶠ m in hyp, ∃ cl : singleIdentityLeD → Fin (t0 + 1), ∀ σ τ : singleIdentityLeD,
      finrankEqSubmodule (A m) (cjImpl σ (x m)) = finrankEqSubmodule (A m) (x m) → finrankEqSubmodule (A m) (cjImpl τ (x m)) = finrankEqSubmodule (A m) (x m) → cl σ = cl τ →
        ∀ l, affineHeightImpl (σ (x m l) / τ (x m l)) ≤ (X m : ℝ) ^ j

def AlgebraicNumbersProjCondition_2 : Prop :=
  ∀ (n : ℕ) (x : ℕ → Fin n → AlgebraicNumbersImpl) (X : ℕ → ℕ) (A : ℕ → Fin n → Fin n → ℤ), notInPrime x → (∀ m, 2 ≤ X m) →
    Proj x X A → ∃ μ j : ℕ, ∀ᶠ m in hyp, (SingleLieSubalgebraCases (x m) (finrankEqSubmodule (A m) (x m)) ((X m : ℝ) ^ j)).ncard ≤ μ

def BaseConditionCondition_2 : Prop := R2Impl → SubmoduleEvalCondition
def BaseConditionCondition_3 : Prop := R1Impl → SubmoduleEvalCondition → MatrixMvPolynomialCondition_3
def BaseSubmoduleMatrixCondition_5 : Prop := B1Impl → MatrixMvPolynomialCondition_3 → AlgebraicNumbersSubgroupCondition_2
def BaseSubmoduleMatrixCondition_10 : Prop := B1Impl → B2Impl → MvPowerSeriesMonomialCondition → MvPowerSeriesSliceCondition → IntermediateFieldDisjointCondition → AlgebraicNumbersIsCMCondition → AlgebraicNumbersSubgroupCondition_2 → MvPolynomialTotalDegreeCondition_10 → AlgebraicNumbersProjCondition
def BaseSubmoduleMatrixCondition_12 : Prop := B1Impl → MatrixDetCondition → IntermediateFieldFiniteDimensional_3 → AlgebraicNumbersProjCondition → AlgebraicNumbersProjCondition_3
def BaseCondition_5 : Prop := B1Impl → B2Impl → MvPowerSeriesSliceCondition → M3Impl → AlgebraicNumbersProjCondition_3 → AlgebraicNumbersProjCondition_2

def toAffinePoint_2 {n : ℕ} (x : ℕ → Fin n → AlgebraicNumbersImpl) : Prop := ∀ j : ℕ, ∀ᶠ m in hyp, (elimInProof_4 x m : ℝ) ^ j < evalIdentity_7 (x m)

def ValFrameCondition {n : ℕ} (x : ℕ → Fin n → AlgebraicNumbersImpl) : Prop :=
  ∃ μ : ℕ, ∀ ε : ℝ, 0 < ε → ∀ j : ℕ, ∀ᶠ m in hyp,
    snocLast (x m) μ (evalIdentity_7 (x m) / (elimInProof_4 x m : ℝ) ^ j) (ε * evalIdentity_7 (x m)) (ε * evalIdentity_7 (x m))

def E1Impl : Prop := ∀ (n : ℕ) (x : ℕ → Fin n → AlgebraicNumbersImpl), notInPrime x → toAffinePoint_2 x → ValFrameCondition x
def AlgebraicNumbersCondition : Prop := NumberFieldFinrankCondition_114 → ∀ (n : ℕ) (x : ℕ → Fin n → AlgebraicNumbersImpl), notInPrime x → toAffinePoint_2 x → ValFrameCondition x → False
def BaseCondition_7 : Prop := IntermediateFieldFiniteDimensional_3 → MvPowerSeriesSliceCondition → AlgebraicNumbersIsCMCondition → AlgebraicNumbersSubgroupCondition → logLeFinrank_2 → AlgebraicNumbersProjCondition_2 → E1Impl
def BaseCondition_9 : Prop := B1Impl → B2Impl → IntermediateFieldFiniteDimensional_3 → MvPowerSeriesSliceCondition → M3Impl → BinaryPolynomialImpl → AlgebraicNumbersCondition

theorem coreSize (m1 : M1Impl) (c3Impl : fEqFinrank) (ofNatCond : logHeightDistinct) (e1 : E1Impl) (e2 : AlgebraicNumbersCondition) (h : NumberFieldFinrankCondition_114) (n : ℕ) : DepConstantFamilyCondition n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x hx h0
    by_contra hc
    have hb : notInPrime x := m1 n x ih hx h0
      ((Ultrafilter.eventually_not.2 hc).mono fun m hm => Nat.lt_of_not_le hm)
    by_cases hs : ∃ j : ℕ, ∀ᶠ m in hyp, evalIdentity_7 (x m) ≤ (elimInProof_4 x m : ℝ) ^ j
    · exact ofNatCond n x hb (c3Impl n x hb hs)
    · have hl : toAffinePoint_2 x := fun j =>
        (Ultrafilter.eventually_not.2 fun hj => hs ⟨j, hj⟩).mono fun m hm => lt_of_not_ge hm
      exact e2 h n x hb hl (e1 n x hb hl)

def SubmoduleAlgCondition_2 : Prop :=
  ∀ (ι : Type) [Fintype ι] (x : ℕ → ι → AlgebraicNumbersImpl), (∀ m, subgroupInProof_19 (x m)) →
    ∀ᶠ m in hyp, finrankInProof_8 (submoduleRatFunc (x m)) ≤ finrankInProof_8 (submoduleInProof_308 x) + aevalLeMul ℚ (mulEqDiagonal x)

def T2Impl : Prop :=
  ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (x : ι → ℂ) (t : κ → ℂ) (f : MvPolynomial (ι ⊕ κ) ℤ),
    AlgebraicIndependent ℚ t → MvPolynomial.aeval (Sum.elim x t) f ≠ 0 →
      ∃ (z : ι ⊕ κ → AlgebraicNumbersImpl) (r : ℕ), 0 < r ∧ (∀ k, z (Sum.inr k) ^ r = 1) ∧ MvPolynomial.aeval z f ≠ 0 ∧
        ∀ G : MvPolynomial (ι ⊕ κ) ℤ, MvPolynomial.aeval (Sum.elim x t) G = 0 → MvPolynomial.aeval z G = 0

def SpanBoundArithmeticActionCondition : Prop :=
  ∀ (E ι κ : Type) [Field E] [CharZero E] [Fintype ι] [Fintype κ] (x : ι → E) (T : κ → E), subgroupInProof_19 x →
    AlgebraicIndependent ℚ T → ∃ k : ℕ, ∀ (a : ι → ℤ) (c : κ → ℤ),
      aevalEqZero a x * aevalEqZero c (fun i => T i + (k : E)) = 1 → c = 0

def SubmoduleAlgebraicIndependent : Prop :=
  ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (x : ℕ → ι → ℂ) (T : ℕ → κ → ℂ), (∀ m, subgroupInProof_19 (x m)) →
    (∀ᶠ m in hyp, AlgebraicIndependent ℚ (T m)) → ∀ᶠ m in hyp,
      finrankInProof_8 (submoduleRatFunc (x m)) + Fintype.card κ ≤ finrankInProof_8 (submoduleInProof_308 x) + aevalLeMul ℚ (Sum.elim (mulEqDiagonal x) (mulEqDiagonal T))

def IdealMvPolynomialCondition_5 : Prop :=
  ∀ (n : ℕ) (p : Ideal (MvPolynomial (Fin n) ℂ)), DimFinrankCondition p → ∃ S : Finset (Fin n → ℤ),
    (∀ a ∈ S, ∃ x ∈ submoduleInProof_86 p, optionEquivLeftEqZero a x ≠ 1) ∧ ∀ q, DimFinrankCondition q → p ≤ q → polynomialMvPolynomial_2 q < polynomialMvPolynomial_2 p →
      ∃ a ∈ S, ∀ x ∈ submoduleInProof_86 q, optionEquivLeftEqZero a x = 1

def ProConditionPhiConditionCondition_3 : Prop := B1Impl → B2Impl → MvPowerSeriesMonomialCondition → (∀ n, DepConstantFamilyCondition n) → SubmoduleAlgCondition_2
def ProConditionPhiConditionCondition : Prop := MvPowerSeriesMonomialCondition → R2Impl → T2Impl
def ProConditionPhiConditionCondition_2 : Prop := B1Impl → SpanBoundArithmeticActionCondition
def ProCondition_7 : Prop := B1Impl → B2Impl → MvPowerSeriesMonomialCondition → T2Impl → SpanBoundArithmeticActionCondition → SubmoduleAlgCondition_2 → SubmoduleAlgebraicIndependent
def BaseSubmoduleMatrixCondition_3 : Prop := B1Impl → B2Impl → MvPowerSeriesMonomialCondition → SubmoduleAlgebraicIndependent → IdealMvPolynomialCondition_5
def PhiCondition_2 : Prop := B1Impl → (NumberFieldFinrankCondition_114 → IdealMvPolynomialCondition_5) → IdealMvPolynomialCondition_25
def PhiCondition : Prop := IdealMvPolynomialCondition_25 → IdealMvPolynomialCondition_18
def BinaryPolynomialCondition_4 : Prop := B1Impl → B2Impl → (NumberFieldFinrankCondition_114 → IdealMvPolynomialCondition_5) → IdealMvPolynomialCondition_81
def ProjectiveVarietiesCondition_46 : Prop := BinaryPolynomialImpl → IdealCondition_6 ∧ IdealCondition_5

theorem hyperbolicGtAck (b1Impl : B1Impl) (b2Impl : B2Impl) (b3Impl : MatrixDetCondition) (b4Impl : MvPowerSeriesMonomialCondition) (pointSubmoduleLePow : IntermediateFieldFiniteDimensional_3) (phiInProof : SubmoduleSpanCondition_5) (phiInProof_2 : MvPowerSeriesSliceCondition) (ext : PtsMatrixCondition)
    (res : ProjCondition_3) (axImpl : ProjCondition_4) (wz : ProjCondition_2) (m1 : BaseSubmoduleMatrixCondition) (prodEqMul : BaseSubmoduleMatrixCondition_11) (maxLeMaxRightMap : BaseSubmoduleMatrixCondition_9) (c1 : MvPolynomialAlgebraicNumbers) (c2 : BaseSubmoduleMatrixCondition_6)
    (c3Impl : BaseSubmoduleMatrixCondition_7) (ofNatCond : BaseSubmoduleMatrixCondition_2) (phiInProof_5 : UnlikelyIntersections.ModelPointCounting.SubgroupMvPolynomialCondition_6) (p1 : BinaryPolynomialSubIffCondition_2) (p2 : BinaryPolynomialSubIffCondition_3) (p3Impl : BinaryPolynomialSubIffCondition) (primrecGtPair : SubIffBinaryPolynomialCondition)
    (primrecGt : SubIffBinaryPolynomialCondition_2) (mulVecAddMulVecSmul : BaseSubmoduleMatrixCondition_4) (baseInProof : ProjCondition) (r1 : R1Impl) (r2 : R2Impl) (addBound : BaseConditionCondition_2) (zMod_4 : BaseConditionCondition_3) (baseInProof_11 : BaseSubmoduleMatrixCondition_5)
    (hboundaryEq : MvPolynomialTotalDegreeCondition_10) (hideal : BaseSubmoduleMatrixCondition_10) (baseInProof_2 : BaseSubmoduleMatrixCondition_12) (baseInProof_4 : BaseCondition_5) (e1 : BaseCondition_7) (e2 : BaseCondition_9) (mvPolynomialInProof : ProConditionPhiConditionCondition_3) (t2 : ProConditionPhiConditionCondition)
    (t3Impl : ProConditionPhiConditionCondition_2) (toSubringInProof : ProCondition_7) (oneMemPow : BaseSubmoduleMatrixCondition_3) (hMap_156 : PhiCondition_2) (opt : PhiCondition) (projInProof_5 : BinaryPolynomialCondition_4) (rel : ProjectiveVarietiesCondition_46) :
    IdealMvPolynomialCondition_81 ∧ IdealMvPolynomialCondition_25 ∧ IdealMvPolynomialCondition_18 ∧ IdealCondition_6 ∧ IdealCondition_5 := by
  have modInProof := axImpl b4Impl (res b1Impl b4Impl ext)
  have conjInProof_6 := wz b1Impl b2Impl b4Impl ext modInProof
  have hM2 := prodEqMul b1Impl b2Impl b4Impl phiInProof_2
  have hM3 := maxLeMaxRightMap b1Impl b2Impl b4Impl
  have hP2 := p2 b1Impl
  have hdimLe := p3Impl b1Impl pointSubmoduleLePow hP2
  have xleInProof_2 := mulVecAddMulVecSmul b1Impl pointSubmoduleLePow phiInProof_2 (p1 b1Impl b2Impl pointSubmoduleLePow phiInProof) hP2 (primrecGtPair hdimLe) (primrecGt hdimLe)
  have hHidealIdentity := baseInProof_4 b1Impl b2Impl phiInProof_2 hM3 (baseInProof_2 b1Impl b3Impl pointSubmoduleLePow (hideal b1Impl b2Impl b4Impl phiInProof_2 conjInProof_6 hM2 (baseInProof_11 b1Impl (zMod_4 r1 (addBound r2))) hboundaryEq))
  have hO : NumberFieldFinrankCondition_114 → IdealMvPolynomialCondition_5 := fun h => oneMemPow b1Impl b2Impl b4Impl (toSubringInProof b1Impl b2Impl b4Impl (t2 b4Impl r2) (t3Impl b1Impl) (mvPolynomialInProof b1Impl b2Impl b4Impl
    (coreSize (m1 b1Impl b2Impl) (c3Impl b1Impl pointSubmoduleLePow phiInProof phiInProof_2 c1 (c2 b1Impl b2Impl b4Impl modInProof) phiInProof_5) (ofNatCond b1Impl b2Impl b4Impl phiInProof_2 conjInProof_6)
      (e1 pointSubmoduleLePow phiInProof_2 hM2 xleInProof_2 (baseInProof b1Impl) hHidealIdentity) (e2 b1Impl b2Impl pointSubmoduleLePow phiInProof_2 hM3 hP2) h)))
  exact ⟨projInProof_5 b1Impl b2Impl hO, hMap_156 b1Impl hO, opt (hMap_156 b1Impl hO), rel hP2⟩

end

end DimFinrankCondition_2
