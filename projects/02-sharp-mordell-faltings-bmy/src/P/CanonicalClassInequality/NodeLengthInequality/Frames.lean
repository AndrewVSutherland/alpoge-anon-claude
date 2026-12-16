import P.CanonicalClassInequality.NodalReduction.UnderRingsCentreRedData
import P.CurvesOverFunctionFields.ChernInequality.MvPolynomialIsHomogeneousCondition

noncomputable section

namespace Arithmetic.Parshin.CanonicalClassInequality

open Module FunctionFieldCurves
open scoped NNReal Classical Matrix

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {ρ r : ℕ}

abbrev submoduleAddSubmonoid (F : Type) (ρ : ℕ) : Type := (Fin ρ → F) × F

variable (F) in
def up (e : Fin ρ → Ω) : submoduleAddSubmonoid F ρ := (fun j => algebraMap Ω F (e j), 0)

def matrixZMod (κ : Fin ρ → Ω) (g : submoduleAddSubmonoid F ρ) : F × F := (∑ j, κ j • g.1 j, g.2)

def matrixIdentity_10 (a a' : F → F) (f : F) : F × F := (a f / f, a' f / f)

def DepTauCardDepData (E P : Set (Fin ρ → Ω)) (G : Set (submoduleAddSubmonoid F ρ)) (V : ValuationSubring F) (u x σ : F) : Prop :=
  ∃ p ∈ E, (∃ c : Ω, ∃ p₀ ∈ P, p = c • p₀) ∧ ∃ w,
    Submodule.span V G = .span V ((fun e => u • up F e) '' E ∪ {(u / x) • up F p, (w, σ)})

section Base

variable {t : Ω} {V : Type} [AddCommGroup V] [Module Ω V]

def polynomialIdentity_2 (ν : FieldPointAbsoluteValueStrictData L t → V → ℝ≥0) (ε : Fin r → V) (i : Fin r) : ℝ :=
  integralIdentity_2 ν (.span Ω (ε '' {j | j ≤ i})) - integralIdentity_2 ν (.span Ω (ε '' {j | j < i}))

variable (ν : FieldPointAbsoluteValueStrictData L t → (Fin r → Ω) → ℝ≥0)

def AlgebraMapCondition_13 (κ : Fin r → Ω) : Prop :=
  ∃ Z : Finset L, ∀ b, ∃ c ∈ Z, ∀ v, ν b v ≤ 1 → b.1 (κ ⬝ᵥ v * (t - algebraMap L Ω c)) ≤ 1

def ConstVarSaturationData (ε : Matrix (Fin r) (Fin r) Ω) (m : FieldPointAbsoluteValueStrictData L t → Matrix (Fin r) (Fin r) Ω) : Prop :=
  ∀ b, (∀ i j, i < j → m b i j = 0) ∧ UnivSupCondition b.1 (ν b) (m b * ε)

def logInProof (Ξ : Matrix (Fin ρ) (Fin r) Ω) (b : FieldPointAbsoluteValueStrictData L t) : ℝ :=
  drop (ν b) (ν b ⊔ fun v => Finset.univ.sup fun a => b.1 ((Ξ *ᵥ v) a)) (⊤ : Submodule Ω (Fin r → Ω))

end Base

def CharZeroIntermediateFieldCondition {t : Ω} (ν : FieldPointAbsoluteValueStrictData L t → (Fin (r + 1) → Ω) → ℝ≥0) (P : Finset (Fin (r + 1) → Ω)) (a : Ω)
    (ε : Matrix (Fin (r + 1)) (Fin (r + 1)) Ω) : Prop := ∀ b, b.1 a ≠ 1 → ∀ p ∈ P,
  ∀ v ∈ Submodule.span Ω (Set.range fun i : Fin r => ε i.castSucc), ν b p ≤ ν b (p + v)

section TopologicalSpaceIsAdmissible

variable {K : Type} [Field K] [Algebra Ω K]

variable (L) in
structure DerivationConstFilterParData (t : Ω) (x : K) (A A' : Derivation ℤ K K) : Prop where
  const : ∀ c : L, A (coeffEqSupport Ω c) = 0
  filterInProof_3 : A (algebraMap Ω K t) = 1
  vert : ∀ c, A' (algebraMap Ω K c) = 0
  one : A' x = 1

structure submoduleInProof_7 {t : Ω} (A A' : Derivation ℤ K K) (κ : Fin r → Ω) (ν : FieldPointAbsoluteValueStrictData L t → (Fin r → Ω) → ℝ≥0)
    (P : Finset (Fin r → Ω)) (G : Finset (submoduleAddSubmonoid K r)) (D IsOpenIsConnectedCondition MatrixPderivGtNotAndCases : IsPrimeTrdegCondition K) : Prop where
  spanRange_3 : SubmoduleSpanCondition_2 ν (⊤ : Submodule Ω (Fin r → Ω))
  shape : ∀ b V, ValuationConditionConjCondition b.1 V → ∃ u θ x, GeneralPositionImpl D V u ∧ GeneralPositionImpl IsOpenIsConnectedCondition V θ ∧ GeneralPositionImpl (-MatrixPderivGtNotAndCases) V x ∧ x ∈ V ∧
    DepTauCardDepData {v | ν b v ≤ 1} P G V u x (u * θ * x)
  flat : CharZeroIsHomogeneousCondition fun b : FieldPointAbsoluteValueStrictData L t => ∀ V, ValuationConditionConjCondition b.1 V → GeneralPositionImpl MatrixPderivGtNotAndCases V 1
  log : ∃ Ψ : Finset K, ∀ V, Over L Ω V → ∀ u, GeneralPositionImpl D V u → ∀ g ∈ G,
    matrixZMod κ g ∈ Submodule.span V ((fun f => u • matrixIdentity_10 A A' f) '' Ψ)

def CastSuccLastCondition (ε : Matrix (Fin r) (Fin r) Ω) (e : Basis (Fin (r + 1)) K (submoduleAddSubmonoid K r)) : Prop :=
  (∀ i, e i.castSucc = up K (ε i)) ∧ e (Fin.last r) = (0, 1)

variable (L Ω) in
def EffectiveFormCondition (B : IsPrimeTrdegCondition K →ₗ[ℚ] IsPrimeTrdegCondition K →ₗ[ℚ] ℝ) (H : IsPrimeTrdegCondition K) : Prop := ∀ E, EffectiveFormImpl L Ω E → 0 ≤ B H E

variable (L) in
structure LamLowDepData (t : Ω) (B : IsPrimeTrdegCondition K →ₗ[ℚ] IsPrimeTrdegCondition K →ₗ[ℚ] ℝ) (D IsOpenIsConnectedCondition MatrixPderivGtNotAndCases : IsPrimeTrdegCondition K) (z : ℝ) : Prop where
  parInProof_19 : EffectiveFormCondition L Ω B D
  parInProof_7 : EffectiveFormCondition L Ω B IsOpenIsConnectedCondition
  rangeIdentity_3 : B (ringHomBound K t) (ringHomBound K t) = 0
  fL : 0 < B (ringHomBound K t) IsOpenIsConnectedCondition
  pImpl : 0 ≤ B IsOpenIsConnectedCondition IsOpenIsConnectedCondition
  submoduleZMod_2 : B (ringHomBound K t) MatrixPderivGtNotAndCases = 0
  MatrixDetCondition_4 : B D MatrixPderivGtNotAndCases = 0
  SubSubalgebraCondition : B IsOpenIsConnectedCondition MatrixPderivGtNotAndCases = 0
  hcoordEachInl : -z ≤ B MatrixPderivGtNotAndCases MatrixPderivGtNotAndCases

end TopologicalSpaceIsAdmissible

variable (Ω F ρ r) in
structure Ext where
  X : Frame Ω F
  a : Derivation ℤ F F
  h : Fin ρ → F
  κ : Fin ρ → Ω
  Ξ : Matrix (Fin r) (Fin ρ) Ω
  l : Finset F
  k : ℕ

variable (Ω F ρ) in
structure ExplicitConstantsFormCarrier where
  g : submoduleAddSubmonoid F ρ
  s : F
  e : Fin ρ → Ω
  c : Ω
  φ : F

def ExplicitConstantsFormCarrier.smImpl (c : Ω) (i : ExplicitConstantsFormCarrier Ω F ρ) : ExplicitConstantsFormCarrier Ω F ρ := ⟨c • i.g, c • i.s, c • i.e, c * i.c, i.φ⟩

def ExplicitConstantsFormCarrier.valuationStrictBound (j : CommAlgebraMapNeTopData Ω F F) (i : ExplicitConstantsFormCarrier Ω F ρ) : ExplicitConstantsFormCarrier Ω F ρ :=
  ⟨(j.σ ∘ i.g.1, j.σ i.g.2), j.σ i.s, j.τ ∘ i.e, j.τ i.c, j.σ i.φ⟩

def ExplicitConstantsFormCarrier.subMemSubmodule (m : Matrix (Fin ρ) (Fin ρ) Ω) (i : ExplicitConstantsFormCarrier Ω F ρ) : ExplicitConstantsFormCarrier Ω F ρ :=
  ⟨(i.g.1 ᵥ* m.map (algebraMap Ω F), i.g.2), i.s, i.e ᵥ* m, i.c, i.φ⟩

variable (L) in
def ValuationSubringValuationIdentity (t : Ω) (X : Frame Ω F) (l : Finset F) (k : ℕ) : Prop := ∀ b : FieldPointAbsoluteValueStrictData L t,
  (∀ q ∈ l, q ∈ X.R 3 0 ∧ sSupInProof X 3 b.1 q ≤ max 1 (b.1 t) ^ k) ∧ ∀ v ∈ X.R 3 0, sSupInProof X 3 b.1 v ≤ max 1 (b.1 t) ^ k →
    ∃ c : F → Ω, (∀ q, b.1 (c q) ≤ 1) ∧ v = ∑ q ∈ l, c q • q

def sumInProof_4 (X : Frame Ω F) (μ : PlaceImpl Ω F → ℝ) (n : ℤ) (q : F) : ℝ := (evalLePow Ω q + n • X.K).sum fun y k => k * μ y

namespace Ext

variable (E : Ext Ω F ρ r)

def prodMemF (V : ValuationSubring F) (j : Fin ρ) : F := if E.X.x ∈ V then 0 else E.h j

def subMemSubmodule (m : Matrix (Fin ρ) (Fin ρ) Ω) : Ext Ω F ρ r :=
  { E with h := E.h ᵥ* m⁻¹.map (algebraMap Ω F), κ := m *ᵥ E.κ, Ξ := E.Ξ * mᵀ }

variable (L) in
structure Is (t : Ω) (η : Fin ρ → F) (ξ : Fin r → F →ₗ[Ω] Ω) : Prop where
  span : Submodule.span Ω (Set.range η) = E.X.R 2 0
  ind : LinearIndependent Ω η
  dual : ∀ i j, ∑ᶠ y : PlaceImpl Ω F, E.X.finrankBound y (E.prodMemF y.R i * η j) = if i = j then 1 else 0
  lift : ∃ d : Derivation ℤ Ω Ω, d t = 1 ∧ (∀ c, d (algebraMap L Ω c) = 0) ∧ RedAlgebraMapMapAlgebraMapOnFunData d E.a
  pair : ∀ j, E.κ j = flipCondition E.X E.a (η j)
  reg : ∀ y : PlaceImpl Ω F, y.oneLeFinrank (E.X.K y) (E.a y.aevalIff_4 / E.X.D y.aevalIff_4 - ∑ j, E.κ j • E.prodMemF y.R j)
  formsImpl : ∀ a j, E.Ξ a j = ξ a (η j)
  can : ValuationSubringValuationIdentity L t E.X E.l E.k

variable (L) in
structure DistCondition (t : Ω) (j : CommAlgebraMapNeTopData Ω F F) : Prop where
  const : ∀ c, j.τ (algebraMap L Ω c) = algebraMap L Ω c
  base : j.τ t = t
  x : j.σ E.X.x = E.X.x
  a : ∀ f, E.a (j.σ f) = j.σ (E.a f)
  h : ∀ i, j.σ (E.h i) = E.h i
  κ : ∀ i, j.τ (E.κ i) = E.κ i
  Ξ : ∀ a i, j.τ (E.Ξ a i) = E.Ξ a i
  l : ∀ q ∈ E.l, j.σ q = q

end Ext

section IsGoodRule

variable (t : Ω) (E : Ext Ω F ρ r) (n : ℕ) (b : Valuation Ω ℝ≥0) (d : Finset (ExplicitConstantsFormCarrier Ω F ρ))

def valuationLtIsAlgebraic : Finset (submoduleAddSubmonoid F ρ) := d.image ExplicitConstantsFormCarrier.g

def mvPolynomialSubring : Finset (Fin ρ → Ω) := d.image ExplicitConstantsFormCarrier.e

def injectiveIdentity (V : ValuationSubring F) : V.ValueGroup := d.sup fun i => V.valuation i.s

def mvPolynomialPolynomial_3 (V : ValuationSubring F) : V.ValueGroup := d.sup fun i => V.valuation i.g.2

def mapDomainEqDegree (V : ValuationSubring F) : V.ValueGroup := max 1 (V.valuation (algebraMap Ω F t)) ^ E.k

def tailGt : Set (Fin ρ → Ω) := {v | ∀ i ∈ d, i.c • v ∈ Submodule.span b.integer (mvPolynomialSubring d : Set (Fin ρ → Ω))}

structure IntegralIdentityLogCondition : Prop where
  base : (∃ i ∈ d, i.c ≠ 0) ∧ Submodule.span Ω (mvPolynomialSubring d : Set (Fin ρ → Ω)) = ⊤
  sec : ∀ V : ValuationSubring F, (∀ a, algebraMap Ω F a ∈ V) → injectiveIdentity d V ^ 3 = E.l.sup V.valuation ^ n ∧
    mvPolynomialPolynomial_3 d V ^ 3 = E.l.sup V.valuation ^ (n + 1) ∧ ∀ i ∈ d, ∀ j, V.valuation (i.g.1 j - i.g.2 * E.prodMemF V j) ≤ injectiveIdentity d V

def AtTopMeasureCondition (V : ValuationSubring F) : Prop := ∃ u x σ : F, u ≠ 0 ∧ x ≠ 0 ∧ σ ≠ 0 ∧ V.valuation u = injectiveIdentity d V ∧ x ∈ V ∧
  DepTauCardDepData (tailGt b d) (mvPolynomialSubring d) (valuationLtIsAlgebraic d) V u x σ ∧
    V.valuation σ ^ 3 * mapDomainEqDegree t E V = V.valuation (x * u) ^ 3 * E.l.sup V.valuation

def MatrixZModSubmoduleCondition (V : ValuationSubring F) : Prop :=
  ∀ i ∈ d, matrixZMod E.κ i.g ∈ Submodule.span V {ω | ∃ i' ∈ d, ∃ i'' ∈ d, ω = i'.s • matrixIdentity_10 E.a E.X.D i''.φ}

variable (L) in
structure SubfieldWittVectorCondition : Prop where
  adm : IntegralIdentityLogCondition E n d
  valuationBound_2 : ∀ V, ValuationConditionConjCondition b V → AtTopMeasureCondition t E b d V
  log : ∀ V, ValuationConditionConjCondition b V → MatrixZModSubmoduleCondition E d V
  hTailGtLeOne : ∃ c : L, ∀ v ∈ tailGt b d, b (E.κ ⬝ᵥ v * (t - algebraMap L Ω c)) ≤ 1

def MatrixTailGtCondition (z y : ℝ) : Prop := ∃ m m' : Matrix (Fin ρ) (Fin ρ) Ω,
  (∀ v ∈ tailGt b d, v ∈ Submodule.span b.integer (Set.range m)) ∧
  (∀ j, m' j ∈ tailGt b d ∧ ∀ a, b ((E.Ξ *ᵥ m' j) a) ≤ 1) ∧ m'.det ≠ 0 ∧
    (2 * genusImpl Ω F - 2) * (logLeNatAbs (b m'.det) - logLeNatAbs (b m.det)) + 3 * z ≤ y

def PlaceValuationSubringCondition_2 (μ : PlaceImpl Ω F → ℝ) : Prop := ∀ (y : PlaceImpl Ω F) (V : ValuationSubring F),
  (∀ f, f ∈ V ↔ y.oneLeFinrank 0 f ∧ b (y.val f) ≤ 1) → ∃ c : Ω, c ≠ 0 ∧ logLeNatAbs (b c) ≤ μ y ∧
    (V.valuation (algebraMap Ω F c) * injectiveIdentity d V) ^ 3 * E.l.sup V.valuation ≤ mvPolynomialPolynomial_3 d V ^ 3 * mapDomainEqDegree t E V

structure CountImpl (μ : PlaceImpl Ω F → ℝ) (𝒱 : Finset (ValuationSubring F)) (z : ℝ) : Prop where
  theoremProved : ∀ V ∈ 𝒱, ValuationConditionConjCondition b V
  depth : PlaceValuationSubringCondition_2 t E b d μ
  top : ∀ q ∈ E.X.R (n + 1) 0, q ≠ 0 → (∀ V ∈ 𝒱, V.valuation q = mvPolynomialPolynomial_3 d V) → sumInProof_4 E.X μ (n + 1) q ≤ z
  twist : ∀ q ∈ E.X.R n 0, q ≠ 0 → (∀ V ∈ 𝒱, V.valuation q = injectiveIdentity d V) → sumInProof_4 E.X μ n q ≤ 0
  can : ∀ q ∈ E.X.R 3 0, q ≠ 0 → (∀ V ∈ 𝒱, V.valuation q = E.l.sup V.valuation) → sumInProof_4 E.X μ 3 q ≤ 0

variable (L) in
def ValuationCondition (y : ℝ) : Prop := SubfieldWittVectorCondition L t E n b d ∧ ∃ z μ 𝒱, MatrixTailGtCondition E b d z y ∧ CountImpl t E n b d μ 𝒱 z

def SubmoduleMvPolynomialCondition (i : ExplicitConstantsFormCarrier Ω F ρ) : Prop :=
  (∀ V, ValuationConditionConjCondition b V → i.g ∈ weierstrassPIdentity (valuationLtIsAlgebraic d) V ∧ V.valuation i.s ≤ injectiveIdentity d V) ∧
    i.e ∈ Submodule.span b.integer (mvPolynomialSubring d : Set (Fin ρ → Ω)) ∧ b i.c ≤ d.sup fun i' => b i'.c

end IsGoodRule

section Model

variable {S : FintFieldAlgRedData L} (E : Ext Ω F ρ r) (X : Frame Ω F) (b : Valuation Ω ℝ≥0) (M : EtaleCoordinates Ω F S) (P : Finset S.endInProof)

def dimInProof (ξ : Fin r → F →ₗ[Ω] Ω) : ℝ := (2 * genusImpl Ω F - 2) * drop (expLen b (sSupGen X b M P))
  (expLen b (sSupGen X b M P) ⊔ fun η => Finset.univ.sup fun a => b (ξ a η)) (X.R 2 0) + 3 * ∑ β ∈ P, M.lengthInProof β

def matrixLog (β : S.endInProof) : F := if β ∈ P ∨ S.topInProof β ∈ P then M.par β else 1

structure ContainsSpecialLinearImpl (n : ℕ) (G : S.endInProof → F) : Prop where
  rangeEqTop : TopSizeFinModelData M G
  aMemB : hdivImpl M G = n • X.K
  deg : ∀ i, S.d i + S.val i + 2 < arithmeticInProof_19 M G i

structure SubgroupSubalgebraCondition (η : Fin ρ → F) (w : Fin ρ → Ω) (io : S.endInProof → Fin ρ) : Prop where
  on : UnivSupCondition b (sSupInProof X 2 b) fun j => (w j)⁻¹ • η j
  ball : UnivSupCondition b (expLen b (sSupGen X b M P)) η
  edge : ∀ β ∈ P, S.topInProof β ∉ P
  topInProof : ∀ β, io (S.topInProof β) = io β
  inj : Set.InjOn io P
  width : ∀ β ∈ P, M.par β * M.par (S.topInProof β) = algebraMap Ω F (w (io β))
  one : ∀ j, (∀ β ∈ P, io β ≠ j) → w j = 1
  value : ∀ β ∈ P, ∀ j, ∃ a ∈ M.idealMvPowerSeries β, ∃ a' ∈ M.idealMvPowerSeries β,
    (w j)⁻¹ • η j * M.gen X β ^ 2 - (if j = io β then 1 else 0) = M.par β * a + M.par (S.topInProof β) * a'

structure FramesImpl (io : S.endInProof → Fin ρ) (f : Fin ρ → F) (lam : S.endInProof → Fin ρ → F) : Prop where
  reg : ∀ β y, M.Over y β → ∀ j, y.oneLeFinrank 0 ((E.prodMemF y.R j - lam β j) / M.gen E.X β)
  isOpenMemTarget : ∀ β j, M.v β.1 ((lam β j - f j) / M.gen E.X β) ≤ 1
  jumpImpl : ∀ β j, lam (S.topInProof β) j = lam β j +
    if (β ∈ P ∨ S.topInProof β ∈ P) ∧ j = io β then M.gen E.X β / (M.par β * M.par (S.topInProof β)) else 0

def inrLeValuation (lam : S.endInProof → Fin ρ → F) (β : S.endInProof) : submoduleAddSubmonoid F ρ := (matrixLog M P β / M.gen X β) • (lam β, 1)

def CardSubmoduleCondition_3 (lam : S.endInProof → Fin ρ → F) (G : S.endInProof → F) (β : S.endInProof) (g : submoduleAddSubmonoid F ρ) (a a' : F) : Prop :=
  ∃ o : Fin ρ → F, (∀ j, o j ∈ M.idealMvPowerSeries β) ∧ g = G β • ((o, 0) + a • inrLeValuation X M P lam β + a' • inrLeValuation X M P lam (S.topInProof β))

structure MatrixCondition_18 (τ : Ω) (lam : S.endInProof → Fin ρ → F) : Prop where
  base : ∀ j, b (τ * E.κ j) ≤ 1
  lift : ∀ β, τ • (∑ j, E.κ j • lam β j - E.a (M.par β) / E.X.D (M.par β)) / M.gen E.X β ∈ M.idealMvPowerSeries β
  keep : ∀ β, ∀ o ∈ M.idealMvPowerSeries β, τ • (E.a o - E.a (M.par β) / E.X.D (M.par β) * E.X.D o) ∈ M.idealMvPowerSeries β

structure LamInsertRangeParData (τ : Ω) (lam : S.endInProof → Fin ρ → F) (G : S.endInProof → F) (d : Finset (ExplicitConstantsFormCarrier Ω F ρ)) : Prop where
  hasFDerivAtIdentity : (∀ i ∈ d, i.c = 1) ∧ (mvPolynomialSubring d : Set (Fin ρ → Ω)) = insert 0 (Set.range fun j => Pi.single j 1)
  size : ∀ β (V : ValuationSubring F), (∀ a ∈ M.idealMvPowerSeries β, a ∈ V) → injectiveIdentity d V = V.valuation (G β)
  span : ∀ β (V : ValuationSubring F), (∀ a ∈ M.idealMvPowerSeries β, a ∈ V) → weierstrassPIdentity (valuationLtIsAlgebraic d) V = .span V ((G β • ·) ''
    (Set.range (fun j => (Pi.single j 1, 0)) ∪ {inrLeValuation X M P lam β, inrLeValuation X M P lam (S.topInProof β)}))
  base : ∃ i ∈ d, i.φ = algebraMap Ω F τ
  node : ∀ β ∈ S.rangeBound, ∃ i ∈ d, i.φ = M.par β
  smooth : ∀ β ∉ S.rangeBound, ∃ i ∈ d, i.φ ∈ M.idealMvPowerSeries β ∧ X.D i.φ ≠ 0 ∧ M.gen X β * X.D i.φ ∈ M.idealMvPowerSeries β ∧
    (M.gen X β * X.D i.φ)⁻¹ ∈ M.idealMvPowerSeries β

end Model

end Arithmetic.Parshin.CanonicalClassInequality
