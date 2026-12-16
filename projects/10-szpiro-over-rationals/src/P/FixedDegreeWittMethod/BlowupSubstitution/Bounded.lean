module
public import P.FixedDegreeWittMethod.CharacteristicPElimination.AbcStatementCondition
public import P.AbcPolynomialMethod.BinaryFormValueBounds.ComputableHT

@[expose] public section

open scoped BigOperators
noncomputable section
namespace Arithmetic.WittVectorMethod.ArithmeticCondition_3
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial NumberField IsDedekindDomain Filter
open Arithmetic.WittVectorMethod.Core Arithmetic.WittVectorMethod.RationalPointInProof

def Bounded (g : ℕ) {σ : Type} (P : MvPolynomial σ ℤ) : Prop :=
  P.totalDegree ≤ g ∧ ∑ a ∈ P.support, (P.coeff a).natAbs ≤ 2 ^ g
def NatDegreeBoundedDegreeCondition (g : ℕ) {σ : Type} (q : Polynomial (MvPolynomial σ ℤ)) : Prop :=
  q.natDegree ≤ g ∧ ∀ k, Bounded g (q.coeff k)
def BoundedDegreeModelCondition (g : ℕ) {γ ι η ζ φ : Type} (𝒜 : AlgImpl γ ι η ζ φ) : Prop :=
  Bounded g 𝒜.D ∧ NatDegreeBoundedDegreeCondition g 𝒜.W ∧ (∀ f, NatDegreeBoundedDegreeCondition g (𝒜.be f)) ∧ (∀ f i, NatDegreeBoundedDegreeCondition g (𝒜.y f i)) ∧
    (∀ f i, NatDegreeBoundedDegreeCondition g (𝒜.polynomialMvPolynomial f i)) ∧ (∀ f i, NatDegreeBoundedDegreeCondition g (𝒜.idealMvPolynomial f i)) ∧ ∀ f i, NatDegreeBoundedDegreeCondition g (𝒜.zzImpl f i)
def CardBoundedDegreeCondition (g : ℕ) {γ Φ B : Type} {s : ℕ} (𝓜 : ModelInProof γ s Φ B) : Prop :=
  Bounded g 𝓜.dl ∧ NatDegreeBoundedDegreeCondition g 𝓜.W ∧ (∀ f, NatDegreeBoundedDegreeCondition g (𝓜.el f)) ∧ (∀ f, NatDegreeBoundedDegreeCondition g (𝓜.mp f)) ∧
    ∀ β, Bounded g (𝓜.P β)

theorem atTopBoundedDegree {σ : Type} (P : MvPolynomial σ ℤ) : ∀ᶠ g in atTop, Bounded g P := by
  filter_upwards [eventually_ge_atTop P.totalDegree, eventually_ge_atTop (∑ a ∈ P.support, (P.coeff a).natAbs)]
    with g h₁ h₂
  exact ⟨h₁, h₂.trans Nat.lt_two_pow_self.le⟩

theorem atTopInProof_25 {σ : Type} (q : Polynomial (MvPolynomial σ ℤ)) : ∀ᶠ g in atTop, NatDegreeBoundedDegreeCondition g q := by
  filter_upwards [eventually_ge_atTop q.natDegree,
    (Filter.eventually_all_finset q.support).2 fun k _ => atTopBoundedDegree (q.coeff k)] with g h₁ h₂
  refine ⟨h₁, fun k => ?_⟩
  by_cases hk : q.coeff k = 0
  · rw [hk]
    exact ⟨by simp, by simp⟩
  · exact h₂ k (Polynomial.mem_support_iff.2 hk)

theorem atTopInProof_31 {γ ι η ζ φ : Type} [Finite η] [Finite ζ] [Finite φ] (𝒜 : AlgImpl γ ι η ζ φ) :
    ∀ᶠ g in atTop, BoundedDegreeModelCondition g 𝒜 :=
  (atTopBoundedDegree _).and <| (atTopInProof_25 _).and <|
    (eventually_all.2 fun _ => atTopInProof_25 _).and <|
    (eventually_all.2 fun _ => eventually_all.2 fun _ => atTopInProof_25 _).and <|
    (eventually_all.2 fun _ => eventually_all.2 fun _ => atTopInProof_25 _).and <|
    (eventually_all.2 fun _ => eventually_all.2 fun _ => atTopInProof_25 _).and
    (eventually_all.2 fun _ => eventually_all.2 fun _ => atTopInProof_25 _)

theorem atTopInProof_35 {γ Φ B : Type} [Finite Φ] [Finite B] {s : ℕ} (𝓜 : ModelInProof γ s Φ B) :
    ∀ᶠ g in atTop, CardBoundedDegreeCondition g 𝓜 :=
  (atTopBoundedDegree _).and <| (atTopInProof_25 _).and <|
    (eventually_all.2 fun _ => atTopInProof_25 _).and <|
    (eventually_all.2 fun _ => atTopInProof_25 _).and (eventually_all.2 fun _ => atTopBoundedDegree _)

def PrimeCharPCondition_163 (s n k t a κ E k' : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], κ < p →
  ∀ (K : Type) [Field K] [CharP K p] [Infinite K] (α β σ φ : Type) [Fintype α] [Fintype β] [Fintype σ] [Nonempty σ]
    (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (e : σ → α) (u : φ → α)
    (P : MatrixCoeffCarrier K n (α ⊕ β)), Fintype.card σ ≤ s → Function.Injective e → den.totalDegree ≤ k → (∀ l, (num l).totalDegree ≤ k) →
    aevalIdentityInl p K n (β := β) den ≠ 0 → DegSubmoduleDepLocDenData p K n den num e u k P → ∃ 𝒳, SubmoduleDegSubmoduleDepDenData p K n den num e u a t κ E k' P 𝒳
def DenMvPolynomialCondition_8 (α β σ φ : Type) [Fintype α] [Fintype β] [Fintype σ] [Fintype φ] [Nonempty σ] (n k κ m J₀ Q : ℕ) : Prop :=
  ∀ (J : ℝ) (z : α ⊕ β → ℤ) (den : MvPolynomial α ℤ) (num : β → MvPolynomial α ℤ) (e : σ → α)
      (u : φ → α) (τ : α ⊕ β → ℝ) (γ : ℝ) (M : ℤ), J₀ ≤ J → Function.Injective e →
      (∀ l, intLogHeight (z l) ≤ τ l * J ∧ 0 ≤ τ l ∧ τ l ≤ k) → CharZeroCondition k Q J den → (∀ l, CharZeroCondition k Q J (num l)) →
      eval (z ∘ .inl) den ≠ 0 → (∀ l, eval (z ∘ .inl) den * z (.inr l) = eval (z ∘ .inl) (num l)) →
      (∀ f, 0 < z (.inl (u f))) → Pairwise (fun f f' => IsCoprime (z (.inl (u f))) (z (.inl (u f')))) →
      0 ≤ γ → γ + 1 / k ≤ ∑ f, intLogHeight (z (.inl (u f))) / J → M ≠ 0 → intLogHeight M ≤ k * J →
      (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M → ∃ P ∈ submoduleDep p _ (ResidueGeometry.PrimeFieldClosure p) τ γ,
        DegSubmoduleDepLocDenData p (ResidueGeometry.PrimeFieldClosure p) n (up p den) (fun l => up p (num l)) e u k P) →
      ∃ H : MvPolynomial σ ℤ, H ≠ 0 ∧ H.IsHomogeneous κ ∧ CharZeroCondition κ m J H ∧ eval (fun s => z (.inl (e s))) H = 0
def HeightLogHeightCondition_5 {γ σ ν η ζ φ : Type} (𝒜 : AlgImpl γ (σ ⊕ ν) η ζ φ) (δ n C infinitePlaceInProof k κ m J₀ Q : ℕ) : Prop :=
  ∀ (J : ℝ) (c : γ → ℤ) (t : σ ⊕ ν → ℚ) (M : ℤ), J₀ ≤ J → (∀ g, Q * intLogHeight (c g) ≤ J) → 𝒜.ValuationConditionConjCondition c →
      (∀ l, Height.logHeight₁ (t l) ≤ k * J) → polynomialAlgebraicNumbers c t 𝒜.D ≠ 0 → (∀ f i, ((𝒜.idealMvPolynomial f i).map (polynomialAlgebraicNumbers c t)).Separable) →
      M ≠ 0 → intLogHeight M ≤ k * J →
      ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (ϑ : L) (Ps : Finset Nat.Primes) (cls : Nat.Primes → φ)
        (w : Nat.Primes → PrImpl L) (τ : L →+* ℂ), Nat.card (L ≃ₐ[ℚ] L) ≤ δ → (𝒜.W.map (polynomialAlgebraicNumbers c (AlgImpl.mvPolynomialEqAeval t L))).Splits →
        (∀ f i, ((𝒜.idealMvPolynomial f i).map (polynomialAlgebraicNumbers c (AlgImpl.mvPolynomialEqAeval t L))).Splits) → subInProof_4 c (AlgImpl.mvPolynomialEqAeval t L) ϑ 𝒜.W = 0 → (∀ f, 𝒜.toSubmoduleAlg c t ϑ f ≠ 0) →
        (∀ q ∉ Ps, ∀ l, 0 ≤ padicValRat (q : ℕ) (t (.inl l))) → ∑ q ∈ Ps, Real.log (q : ℕ) ≤ k * J →
        (∀ q ∈ Ps, Over (w q) q ∧ (∀ i, (w q).valuation L (𝒜.eisensteinSeriesUpperHalfPlane c t ϑ (cls q) i) ≤ 1) ∧
          (∀ i, (w q).valuation L (𝒜.toSubmoduleInProof c t ϑ (cls q) i) ≤ 1) ∧
          (𝒜.multiplicityLeMul (cls q) = false → δ < (q : ℕ) ∧ ∀ i, ValuationSubringIdealCondition (w q) (𝒜.nodeInProof c t ϑ (cls q) i))) →
        (∀ i, Q * Real.log (max 1 ‖τ (𝒜.eisensteinSeriesUpperHalfPlane c t ϑ 𝒜.inf i)‖) ≤ J) → (∀ i, Q * Real.log (max 1 ‖τ (𝒜.toSubmoduleInProof c t ϑ 𝒜.inf i)‖) ≤ J) →
        J / k ≤ (∑ q ∈ Ps, (pMemIdeal (w q) q (𝒜.toSubmoduleAlg c t ϑ (cls q)) - 1 - if 𝒜.multiplicityLeMul (cls q) then (C * (infinitePlaceInProof + 1) : ℝ) else 0) *
          Real.log (q : ℕ)) - Real.log ‖τ (𝒜.toSubmoduleAlg c t ϑ 𝒜.inf)‖ →
        (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M →
          ∃ (Q₀ : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : σ => n) (R : φ → idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : η ⊕ ζ => n), Q₀ ≠ 0 ∧
            Q₀ ∈ submoduleDep p _ _ 1 k ∧ ∀ f, R f ∈ submoduleDep p _ _ 1 k ∧
              R f ∈ submoduleDep p _ _ (Sum.elim 0 1) infinitePlaceInProof ∧ 𝒜.SubfieldWittVectorCondition c p n f Q₀ (R f)) →
        ValuationSubmonoidCondition κ m J fun l => t (.inl l)
def HeightLogHeightCondition_3 {γ Φ B : Type} {s : ℕ} (𝓜 : ModelInProof γ s Φ B) (k κ m J₀ Q : ℕ) : Prop :=
  ∀ (J : ℝ) (c : γ → ℤ) (t : Fin s → ℚ) (E : ℤ), J₀ ≤ J → (∀ g, Q * intLogHeight (c g) ≤ J) → 𝓜.ValuationConditionConjCondition c →
      (∀ i, Height.logHeight₁ (t i) ≤ k * J) → polynomialAlgebraicNumbers c t 𝓜.dl ≠ 0 → (∀ f, ((𝓜.mp f).map (polynomialAlgebraicNumbers c t)).Separable) →
      E ≠ 0 → Q * intLogHeight E ≤ J →
      ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (ϑ : L) (w : Nat.Primes → PrImpl L) (β : Nat.Primes → B)
        (τ : L →+* ℂ) (βi : B), Nat.card (L ≃ₐ[ℚ] L) ≤ k → (𝓜.W.map (polynomialAlgebraicNumbers c fun i => (t i : L))).Splits →
        (∀ f, ((𝓜.mp f).map (polynomialAlgebraicNumbers c fun i => (t i : L))).Splits) → subInProof_4 c (fun i => (t i : L)) ϑ 𝓜.W = 0 →
        (∀ q : Nat.Primes, Over (w q) q ∧ (¬ ((q : ℕ) : ℤ) ∣ E → ∀ i, ValuationSubringIdealCondition (w q) (𝓜.val c t ϑ (𝓜.fr (β q) i)))) →
        J / k ≤ (∑ᶠ q : Nat.Primes, (pMemIdeal (w q) q (𝓜.val c t ϑ (𝓜.primrecGtUnpair_2 (β q))) - 𝓜.inlEqOne c t ϑ (w q) (β q)) * Real.log (q : ℕ)) -
          Real.log ‖τ (𝓜.val c t ϑ (𝓜.primrecGtUnpair_2 βi))‖ →
        ValuationSubmonoidCondition κ m J t

def DenMvPolynomialCondition_6 (zilberPinkHeightsIdentity : ℕ → ℕ) (finrankBound_3 : ℕ → ℕ → ℕ) : Prop :=
  ∀ (α β σ φ : Type) [Fintype α] [Fintype β] [Fintype σ] [Fintype φ] [Nonempty σ] (n k g m : ℕ), 0 < n → 0 < k →
    n + k + Fintype.card α + Fintype.card β + Fintype.card σ + Fintype.card φ ≤ g →
    DenMvPolynomialCondition_8 α β σ φ n k (zilberPinkHeightsIdentity g) m (finrankBound_3 g m) (finrankBound_3 g m)
def CardFinrankBoundCondition (zilberPinkHeightsIdentity : ℕ → ℕ) (finrankBound_3 : ℕ → ℕ → ℕ) : Prop :=
  ∀ (σ ν ζ φ : Type) [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ] (n k g m : ℕ), 0 < n → 0 < k →
    n + k + Fintype.card σ + Fintype.card ν + Fintype.card ζ + Fintype.card φ ≤ g →
    MvPolynomialClsCondition σ ν ζ φ n k (zilberPinkHeightsIdentity g) m (finrankBound_3 g m) (finrankBound_3 g m)
def AlgInfinitePlaceCondition_4 (logInProof : ℕ → ℕ → ℕ) (zilberPinkHeightsIdentity : ℕ → ℕ) (finrankBound_3 : ℕ → ℕ → ℕ) : Prop :=
  ∀ (δ n : ℕ) (γ σ ν η ζ φ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype η] [Fintype ζ] [Fintype φ]
    (𝒜 : AlgImpl γ (σ ⊕ ν) η ζ φ) (infinitePlaceInProof k g m : ℕ), 0 < n → 0 < k → 𝒜.W.natDegree ≤ δ → (∀ f i, (𝒜.idealMvPolynomial f i).natDegree ≤ δ) →
    δ + n + infinitePlaceInProof + k + Fintype.card γ + Fintype.card σ + Fintype.card ν + Fintype.card η + Fintype.card ζ +
      Fintype.card φ ≤ g → BoundedDegreeModelCondition g 𝒜 → HeightLogHeightCondition_5 𝒜 δ n (logInProof δ n) infinitePlaceInProof k (zilberPinkHeightsIdentity g) m (finrankBound_3 g m) (finrankBound_3 g m)
def ModelCardCondition (zilberPinkHeightsIdentity : ℕ → ℕ) (finrankBound_3 : ℕ → ℕ → ℕ) : Prop :=
  ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : ModelInProof γ s Φ B) (k g m : ℕ), 0 < s → 0 < k →
    s + k + Fintype.card γ + Fintype.card Φ + Fintype.card B ≤ g → CardBoundedDegreeCondition g 𝓜 →
    HeightLogHeightCondition_3 𝓜 k (zilberPinkHeightsIdentity g) m (finrankBound_3 g m) (finrankBound_3 g m)

theorem iffIff_26 : PrimeCharPCondition_148 ↔ ∀ s n k : ℕ, 0 < n → ∃ t : ℕ, ∀ a : ℕ, ∃ κ E k' : ℕ, PrimeCharPCondition_163 s n k t a κ E k' :=
  Iff.rfl

variable {logInProof : ℕ → ℕ → ℕ} {zilberPinkHeightsIdentity : ℕ → ℕ} {finrankBound_3 : ℕ → ℕ → ℕ}

theorem DenMvPolynomialCondition_6.trueGt (h : DenMvPolynomialCondition_6 zilberPinkHeightsIdentity finrankBound_3) : NumberFieldFinrankCondition_6 :=
  fun α β σ φ _ _ _ _ _ n k hn hk => ⟨_, fun m => ⟨_, _, h α β σ φ n k _ m hn hk le_rfl⟩⟩

theorem CardFinrankBoundCondition.valuationBound_13 (h : CardFinrankBoundCondition zilberPinkHeightsIdentity finrankBound_3) : submoduleSubmodule_2 :=
  fun σ ν ζ φ _ _ _ _ n k hn hk => ⟨_, fun m => ⟨_, _, h σ ν ζ φ n k _ m hn hk le_rfl⟩⟩

theorem AlgInfinitePlaceCondition_4.logInfinitePlace (h : AlgInfinitePlaceCondition_4 logInProof zilberPinkHeightsIdentity finrankBound_3) : AlgInfinitePlaceCondition := by
  intro δ n hn
  refine ⟨logInProof δ n, fun γ σ ν η ζ φ _ _ _ _ _ _ 𝒜 infinitePlaceInProof k hk hW hm => ?_⟩
  obtain ⟨g, hg, hb⟩ := ((eventually_ge_atTop (δ + n + infinitePlaceInProof + k + Fintype.card γ + Fintype.card σ + Fintype.card ν +
    Fintype.card η + Fintype.card ζ + Fintype.card φ)).and (atTopInProof_31 𝒜)).exists
  exact ⟨_, fun m => ⟨_, _, h δ n γ σ ν η ζ φ 𝒜 infinitePlaceInProof k g m hn hk hW hm hg hb⟩⟩

theorem ModelCardCondition.mvPolynomialEqEval_2 (h : ModelCardCondition zilberPinkHeightsIdentity finrankBound_3) : ModelHeightCondition := by
  intro γ Φ B _ _ _ s 𝓜 k hs hk
  obtain ⟨g, hg, hb⟩ := ((eventually_ge_atTop (s + k + Fintype.card γ + Fintype.card Φ + Fintype.card B)).and
    (atTopInProof_35 𝓜)).exists
  exact ⟨_, fun m => ⟨_, _, h γ Φ B s 𝓜 k g m hs hk hg hb⟩⟩

def finrankBoundSize (size : ℕ → ℕ) (finrankBound_3 : ℕ → ℕ → ℕ) (g m : ℕ) : ℕ := (finrankBound_3 (size g) m + 1) * size g
def EffectiveFormLiftCondition_3 (zilberPinkHeightsIdentity : ℕ → ℕ) (size : ℕ → ℕ → ℕ) : Prop :=
  ∀ B : ℕ → ℕ, CardCondition_5 B → DenMvPolynomialCondition_6 zilberPinkHeightsIdentity fun g m => (B (size g m) + 1) * size g m
def FinrankBoundSizeCondition (size : ℕ → ℕ) : Prop :=
  ∀ (zilberPinkHeightsIdentity : ℕ → ℕ) (finrankBound_3 : ℕ → ℕ → ℕ), DenMvPolynomialCondition_6 zilberPinkHeightsIdentity finrankBound_3 → CardFinrankBoundCondition (zilberPinkHeightsIdentity ∘ size) (finrankBoundSize size finrankBound_3)
def FinrankBoundLogCondition (logInProof : ℕ → ℕ → ℕ) (size : ℕ → ℕ) : Prop :=
  ∀ (zilberPinkHeightsIdentity : ℕ → ℕ) (finrankBound_3 : ℕ → ℕ → ℕ), CardFinrankBoundCondition zilberPinkHeightsIdentity finrankBound_3 → AlgInfinitePlaceCondition_4 logInProof (zilberPinkHeightsIdentity ∘ size) (finrankBoundSize size finrankBound_3)
def FinrankBoundLogCondition_2 (logInProof : ℕ → ℕ → ℕ) (size : ℕ → ℕ) : Prop :=
  ∀ (zilberPinkHeightsIdentity : ℕ → ℕ) (finrankBound_3 : ℕ → ℕ → ℕ), AlgInfinitePlaceCondition_4 logInProof zilberPinkHeightsIdentity finrankBound_3 → ModelCardCondition (zilberPinkHeightsIdentity ∘ size) (finrankBoundSize size finrankBound_3)

theorem sizeGtAdd {B : ℕ → ℕ} {naturalInProof_92 : ℕ → ℕ → ℕ} {size₁ size₂ sizeCardCondition : ℕ → ℕ} (hB : CardCondition_5 B)
    (h₀ : EffectiveFormLiftCondition_3 zilberPinkHeightsIdentity naturalInProof_92) (h₁ : FinrankBoundSizeCondition size₁) (h₂ : FinrankBoundLogCondition logInProof size₂) (h₃ : FinrankBoundLogCondition_2 logInProof sizeCardCondition) :
    ModelCardCondition (((zilberPinkHeightsIdentity ∘ size₁) ∘ size₂) ∘ sizeCardCondition) (finrankBoundSize sizeCardCondition (finrankBoundSize size₂ (finrankBoundSize size₁
      fun g m => (B (naturalInProof_92 g m) + 1) * naturalInProof_92 g m))) :=
  h₃ _ _ (h₂ _ _ (h₁ _ _ (h₀ B hB)))

end Arithmetic.WittVectorMethod.ArithmeticCondition_3
