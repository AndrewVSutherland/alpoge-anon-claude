import P.NumberFieldHouses.GaussianGeometryEstimates.PminBot

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction NumberField modularFormCard
open Arithmetic.E (submoduleInProof_16 LocMeasureCondition subalgebraMvPolynomial submoduleInProof_21 ZModCondition)
open Arithmetic.E.RuleSystemTransfer (eNNRealIdentity topBot SubmoduleLiftCondition)

structure MonoAndAllPData {A : SubmoduleMaskElimMaskData} {n : ℕ} (S : SubReadSurjReadData A n) : Prop where
  mono : ∀ {m m' q q'}, S.EvalGtNcardCondition m q → m ≤ m' → (∀ P ∈ S.W, q P → q' P) → S.EvalGtNcardCondition m' q'
  and : ∀ {m m' q q'}, S.EvalGtNcardCondition m q → S.EvalGtNcardCondition m' q' → S.EvalGtNcardCondition (m + m') fun P => q P ∧ q' P
  all : ∀ {ι : Type} (s : Finset ι) (m : ℝ) (r : ι → A.PrImpl → Prop), (∀ i ∈ s, S.EvalGtNcardCondition m (r i)) →
    S.EvalGtNcardCondition (s.card * m) fun P => ∀ i ∈ s, r i P
  cardInProof_4 : ∀ {m q}, S.EvalGtNcardCondition m q → m < S.card → ∃ P ∈ S.W, q P
  of_forall : ∀ {q}, (∀ P ∈ S.W, q P) → S.EvalGtNcardCondition 0 q
  hMulGt : ∀ {f g} {X ε : ℝ}, A.BelowInProof f g → PrimePadicValNatCondition g X → 0 < ε →
      S.EvalGtNcardCondition (2 * X / ε) fun P => f P ≤ ε
  of_prime : ∀ {g} {X ε : ℝ}, PrimePadicValNatCondition g X → 0 < ε → S.EvalGtNcardCondition (2 * X / ε) fun P => g P.1 ≤ ε
  unit : ∀ (u : A.idealMvPowerSeries) (X : ℝ), u ≠ 0 → normFinrank u ≤ X → S.EvalGtNcardCondition (2 * X) fun P => IsUnit (P.2 u)
  ne : ∀ q : Nat.Primes, S.EvalGtNcardCondition 1 fun P => P.1 ≠ q
  depth : ∀ (M : A.idealMvPowerSeries) (X : ℝ), M ≠ 0 → normFinrank M ≤ X → S.EvalGtNcardCondition (2 * X) fun P =>
    ∀ (u : A.idealMvPowerSeries) (G : ℕ), u ∣ M → normFinrank (u ^ G) = G * normFinrank u ∧ G * (normFinrank u - S.memOfValuationLeOne) ≤
        normFinrankPadicValInt P.1 (u ^ G)
def NumberFieldCondition_3 : Prop := ∀ {A : SubmoduleMaskElimMaskData} {n : ℕ} (S : SubReadSurjReadData A n), MonoAndAllPData S
def NumberFieldExpCondition_2 : Prop := ∀ {F : Type} [Field F] [NumberField F] (x y : 𝓞 F), 0 ≤ normFinrank x ∧
    normFinrank x ≤ varLocalHeight x ∧
  varLocalHeight (x * y) ≤ varLocalHeight x + varLocalHeight y ∧ varLocalHeight (x + y) ≤ varLocalHeight x + varLocalHeight y + 1 ∧ varLocalHeight (-x) = varLocalHeight x ∧
           (y ≠ 0 → x ∣ y → normFinrank x ≤ normFinrank y) ∧
  (∀ (N : ℤ) (X : ℝ), 0 ≤ X → |(N : ℝ)| ≤ Real.exp X → varLocalHeight (N : 𝓞 F) ≤ X) ∧ 0 ≤ logFinrank_2 F ∧
  ∀ {ι : Type} [Fintype ι] (f : ι → 𝓞 F) (X : ℝ), 0 ≤ X → (∀ i, varLocalHeight (f i) ≤ X) →
    varLocalHeight (∑ i, f i) ≤ X + Real.log (Fintype.card ι + 1) ∧ varLocalHeight (∏ i, f i) ≤ Fintype.card ι * X
def HeightTransferImpl : Prop := ∀ {A : SubmoduleMaskElimMaskData} {n : ℕ} (S : SubReadSurjReadData A n) (y y' : A.M.F), S.SubmoduleCondition y → S.SubmoduleCondition y' →
  A.D (y ⊞₂ y') ≤ A.D y + A.D y' + S.lamBinEntropy ∧ 0 ≤ S.lamBinEntropy_2 ∧ S.EvalGtNcardCondition S.lamBinEntropy_2 fun P =>
      A.B.scalarColumnImage P.1 y y' ≤ S.η ∧
    dist (A.resInProof P (y ⊞₂ y')) (A.resInProof P y ⊞₂ A.resInProof P y') ≤ S.algebraicIndependentEqZero ∧
    dist y y' ≤ dist (A.resInProof P y) (A.resInProof P y') + S.algebraicIndependentEqZero ∧ conePairing (A.resInProof P y) (A.resInProof P y') ≤
        conePairing y y' + S.algebraicIndependentEqZero ^ 2 / 2
def ArithmeticAllDegreesFormCondition_12 : Prop := ∀ {A : SubmoduleMaskElimMaskData} {n : ℕ} (S : SubReadSurjReadData A n) {σ : Type} [Fintype σ]
    [DecidableEq σ] (a b : σ × Fin n → ℝ≥0),
  valuationLtOne S a b ^ 2 ≤ n * S.κ * ∑ α, (∑ j, |(a (α, j) : ℝ) - b (α, j)|) ^ 2 ∧ valuationLtOne S a 0 ≤
      √(n * S.κ) * ∑ x, (a x : ℝ) ∧ valuationLtOne S a a = 0
structure MetricDistPData {A : SubmoduleMaskElimMaskData} {n : ℕ} (S : SubReadSurjReadData A n) (P : A.PrImpl) {𝒜 σ : Type} [Fintype 𝒜]
    [DecidableEq 𝒜] [Fintype σ]
    [DecidableEq σ] (w : σ → 𝒜 → A.idealMvPowerSeries) (E : FilterPrimesPrimesCondition A n P 𝒜) : Prop where
  metric : ∀ a b, dist (S.mvPolynomialEqAeval w a P E) (S.mvPolynomialEqAeval w b P E) = valuationLtOne S a b ∧ radius (S.mvPolynomialEqAeval w a P E) = valuationLtOne S a 0 ∧
      (S.mvPolynomialEqAeval w a P E).firstMoment = 0 ∧
    conePairing (S.mvPolynomialEqAeval w a P E) (S.mvPolynomialEqAeval w b P E) = singleIdentityLeD S (fun x => (a x : ℝ)) fun x => (b x : ℝ)
  fix : ∀ a (h : subgroupEquiv), (∀ α, moveVar h (E α) = E α) → h • S.mvPolynomialEqAeval w a P E = S.mvPolynomialEqAeval w a P E
  sub : ∀ {τ : Type} [Fintype τ] (f : τ → σ) (a : σ × Fin n → ℝ≥0) b, Function.Injective f →
      (∀ β j, a (f β, j) = b (β, j)) →
    (∀ x, x.1 ∉ Set.range f → a x = 0) → MatrixCondition_2 P (w ∘ f) ∧ S.mvPolynomialEqAeval w a P E = S.mvPolynomialEqAeval (w ∘ f) b P E
  mvPolynomialDvdAeval : ∀ {B : Type} [Fintype B] (top bot : B → σ) (c : B → A.idealMvPowerSeries), SubmoduleLiftCondition top bot →
      MatrixCondition_2 P (matrixInProof_31 top bot c w) ∧
    ∀ a : σ × Fin n → ℝ≥0, (∀ β, c β = 0 ∨ ∀ l, subMembership (fun j => a (top β, j)) l ≤
        subMembership (fun j => a (bot β, j)) l) →
      S.mvPolynomialEqAeval (matrixInProof_31 top bot c w) a P E = S.mvPolynomialEqAeval w a P E
  clip : ∀ a (x : ℝ≥0), 0 < x → dist ((S.mvPolynomialEqAeval w a P E).truncate x) (S.mvPolynomialEqAeval w a P E) ≤ 2 * valuationLtOne S a 0 ^ 2 / x
def TypCondition_2 : Prop := ∀ {A : SubmoduleMaskElimMaskData} {n : ℕ} (S : SubReadSurjReadData A n) (P : A.PrImpl) {𝒜 σ : Type} [Fintype 𝒜]
    [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ]
  (w : σ → 𝒜 → A.idealMvPowerSeries) (E : FilterPrimesPrimesCondition A n P 𝒜), P ∈ S.W → MatrixCondition_2 P w → IsUniformLocal (fun ω α => E α ω) →
      MetricDistPData S P w E
structure SubmoduleDistSmulPData {A : SubmoduleMaskElimMaskData} {n : ℕ} (S : SubReadSurjReadData A n) (P : A.PrImpl) {𝒜 σ : Type} [Fintype 𝒜]
    [DecidableEq 𝒜] [Fintype σ]
    [DecidableEq σ] (Z : 𝒜 → submoduleInProof_16) (w : σ → 𝒜 → A.idealMvPowerSeries) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p : ℝ) :
        Prop where
  isOpenMemTarget : ∀ y' e' p', dist y' y + e ≤ e' → p' ≤ p → S.MatrixConditionZModCondition P Z w a y' e' p'
  smul : ∀ x : ℝ≥0, S.MatrixConditionZModCondition P Z w (x • a) (x • y) (x * e) p
  box : ∀ b y' e' t, S.MatrixConditionZModCondition P Z w b y' e' p →
      dist (A.resInProof P (y ⊞₂ y')) (A.resInProof P y ⊞₂ A.resInProof P y') ≤ t →
    S.MatrixConditionZModCondition P Z w (a + b) (y ⊞₂ y') (e + e' + t) p
  carry : ∀ {𝒜' : Type} [Fintype 𝒜'] [DecidableEq 𝒜'] (Z' : 𝒜' → submoduleInProof_16) (φ : (𝒜' → ℤ) → 𝒜 → ℤ)
      (w' : σ → 𝒜' → A.idealMvPowerSeries) (g : subgroupEquiv)
    (p' : ℝ), (∀ α, Loc (Z α)) → subalgebraMvPolynomial (submoduleInProof_21 g Z) (eNNRealIdentity φ Z') p' → TopBotCondition φ w w' →
        S.MatrixConditionZModCondition P Z' w' a (g • y) e (p - p')
  reset : ∀ {𝒜' : Type} [Fintype 𝒜'] [DecidableEq 𝒜'] (Z' : 𝒜' → submoduleInProof_16) (φ : (𝒜 → ℤ) → 𝒜' → ℤ)
      (w' : σ → 𝒜' → A.idealMvPowerSeries) (g : subgroupEquiv)
    (p' p'' : ℝ), (∀ α, Loc (Z α)) → (∃ E : FilterPrimesPrimesCondition A n P 𝒜, ZModCondition ((P.1 : ℕ) ^ n) Z E p) →
        subalgebraMvPolynomial (submoduleInProof_21 g (eNNRealIdentity φ Z)) Z' p' →
    TopBotCondition φ w' w → p + p' + p'' ≤ 1 / 2 →
    S.MatrixConditionZModCondition P Z' w' a (g • y) (e + (∑ x, (a x : ℝ)) * Fintype.card 𝒜' * S.binEntropyBound (p + p' + p'')) p''
def SubmoduleDecCondition : Prop := ∀ {A : SubmoduleMaskElimMaskData} {n : ℕ} (S : SubReadSurjReadData A n) (P : A.PrImpl) {𝒜 σ : Type} [Fintype 𝒜]
    [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ]
  (Z : 𝒜 → submoduleInProof_16) (w : σ → 𝒜 → A.idealMvPowerSeries) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p : ℝ), P ∈ S.W →
      S.MatrixConditionZModCondition P Z w a y e p →
  SubmoduleDistSmulPData S P Z w a y e p
def SubmoduleFamCondition : Prop := ∀ {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] (Z : 𝒜 → submoduleInProof_16) (z : 𝒜 → ℝ) (x : ℝ),
    LocMeasureCondition Z z 0 →
  (∀ {A : SubmoduleMaskElimMaskData} {n : ℕ} (S : SubReadSurjReadData A n), (∀ α, x ≤ z α) →
      S.FamImpl Z (2 * Fintype.card 𝒜 * Real.exp (n * S.memOfValuationLeOne - x))) ∧
  ∀ (s : Set 𝒜) (f : (𝒜 → ℤ) → 𝒜 → ℤ), (∀ α, DependsOn (fun v => f v α) sᶜ) →
      (∀ v, ∀ α ∉ s, f v α = 0) →
    (∀ v : 𝒜 → ℤ, (∀ β, |(v β : ℝ)| ≤ Real.exp (z β)) → ∀ α, |(f v α : ℝ)| ≤ Real.exp (z α - x)) →
    ∃ g : subgroupEquiv, subalgebraMvPolynomial (submoduleInProof_21 g Z) (eNNRealIdentity (fun v => v + f v) Z) (2 * Fintype.card 𝒜 * Real.exp (-x))
def SubmoduleElimCondition : Prop := ∀ {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] (Z : 𝒜 ⊕ 𝒜 → submoduleInProof_16) (z z₁ : 𝒜 → ℝ)
    (u : ℕ) (x : ℝ), 0 < u →
  0 ≤ x → LocMeasureCondition Z (Sum.elim z₁ fun α => z α - Real.log u) 0 →
      (∀ α, Real.log u + x ≤ z₁ α ∧ z₁ α + x ≤ z α) →
  LocMeasureCondition (eNNRealIdentity (fun v α => v (.inl α) + u * v (.inr α)) Z) z (20 * Fintype.card 𝒜 * Real.exp (-x))
def SubmoduleFamCondition_2 : Prop := ∀ {A : SubmoduleMaskElimMaskData} {n : ℕ} (S : SubReadSurjReadData A n) {𝒜 σ : Type} [Fintype 𝒜]
    [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ]
  (Z : 𝒜 → submoduleInProof_16) (w : σ → 𝒜 → A.idealMvPowerSeries) (a b : σ × Fin n → ℝ≥0) (y y' : A.M.F) (e e' p m m' : ℝ),
      S.FamImpl Z p → S.SubmoduleCondition y → S.SubmoduleCondition y' →
  S.SubmoduleFinrankBoundCondition Z w a y e p m → S.SubmoduleFinrankBoundCondition Z w b y' e' p m' → m + m' + S.lamBinEntropy_2 < S.card →
  |dist y y' - valuationLtOne S a b| ≤ e + e' + S.algebraicIndependentEqZero ∧ |conePairing y.shiftByNegFirstMoment y'.shiftByNegFirstMoment - singleIdentityLeD S (fun x => (a x : ℝ)) fun x =>
      (b x : ℝ)| ≤
    e * valuationLtOne S b 0 + e' * (valuationLtOne S a 0 + 2 * e) + S.algebraicIndependentEqZero ^ 2 / 2 ∧ |radius y.shiftByNegFirstMoment - valuationLtOne S a 0| ≤
        e ∧ |radius y - valuationLtOne S a 0| ≤ e ∧ |y.firstMoment| ≤ e
def SubmoduleCardCondition_7 : Prop := ∀ {A : SubmoduleMaskElimMaskData} {n : ℕ} (S : SubReadSurjReadData A n) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜]
    [Fintype σ] [DecidableEq σ] {ι : Type} [Fintype ι]
  (Z : 𝒜 → submoduleInProof_16) (w : σ → 𝒜 → A.idealMvPowerSeries) (a : ι → σ × Fin n → ℝ≥0) (y : ι → A.M.F) (R : ℕ) (D e : ι → ℝ)
  (p m : ℝ),
  (∀ i, A.FamIsClosedIInterData R (D i) (y i)) → Fintype.card ι * R ≤ S.ratFuncSubmodule → ∑ i, (D i + S.lamBinEntropy) ≤ S.TrdegOverCondition →
  S.EvalGtNcardCondition m (fun P => MatrixCondition_2 P w ∧ ∀ i, S.MatrixConditionZModCondition P Z w (a i) (y i) (e i) p) →
  ∃ x, A.FamIsClosedIInterData (Fintype.card ι * R) (∑ i, (D i + S.lamBinEntropy)) x ∧
    S.SubmoduleFinrankBoundCondition Z w (∑ i, a i) x (∑ i, (e i + S.algebraicIndependentEqZero)) p (m + Fintype.card ι * S.lamBinEntropy_2)
def PminInjectiveCondition : Prop := ∀ {A : SubmoduleMaskElimMaskData} {n : ℕ} (S : SubReadSurjReadData A n) {k R H : ℕ} {N : Fin k → ℤ}
    {z : Fin k → A.M.F} (C : A.MvPolynomialPolynomialConstBallData k R H N z)
  (s : A.idealMvPowerSeries) (X T : ℝ), (∀ v, s ≠ N v) → 2 * H < S.pmin → ∑ v, A.D (z v) + logInProof_6 S.c₀ k R H ≤
      X → varLocalHeight s + H + 1 ≤ T →
  S.EvalGtNcardCondition (4 * (k * R) * X / S.η + 2 * k * T) fun P =>
      Function.Injective (fun v => (N v : ZMod P.1)) ∧
    (∀ v, IsUnit (P.2 s - (N v : WittVectorSubfieldCarrier P.1))) ∧ dist (A.resInProof P (C.ringHomBound s))
      (evalIdentity_7 P.1 (fun v => onePointAlgebraicClosure (N v : ZMod P.1)) (fun v => A.resInProof P (z v)) (onePointSubfield_2 (P.2 s))) ≤
               √(4 * (k * R) * S.η)
def SubmoduleTopCondition : Prop := ∀ {A : SubmoduleMaskElimMaskData} {n : ℕ} (S : SubReadSurjReadData A n) {𝒜 σ : Type} [Fintype 𝒜]
    [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] {B : Type} [Fintype B]
  (Z : 𝒜 → submoduleInProof_16) (w : σ → 𝒜 → A.idealMvPowerSeries) (a : σ × Fin n → ℝ≥0) (top bot : B → σ) {k R H : ℕ}
  {N : Fin k → ℤ} {z : Fin k → A.M.F}
  (C : A.MvPolynomialPolynomialConstBallData k R H N z) (s : A.idealMvPowerSeries) (e p m X T μ : ℝ), Function.Injective (Sum.elim top bot) →
  (∀ β, SubMembershipCondition (fun j => a (top β, j)) fun j => a (bot β, j)) →
  ∑ β, (eNNRealLeMetric n S.κ (fun j => a (top β, j)) - eNNRealLeMetric n S.κ fun j => a (bot β, j)) ≤ μ →
      (∀ v, s ≠ N v) → 2 * H < S.pmin →
  ∑ v, A.D (z v) + logInProof_6 S.c₀ k R H ≤ X → varLocalHeight s + H + 1 ≤ T →
  S.EvalGtNcardCondition m (fun P => MatrixCondition_2 P w ∧ ∀ v, S.MatrixConditionZModCondition P Z (matrixInProof_31 top bot (fun _ => N v) w) a (z v) e p) →
  S.SubmoduleFinrankBoundCondition Z (matrixInProof_31 top bot (fun _ => s) w) ((k : ℝ≥0) • a) (C.ringHomBound s)
      (k * e + √(4 * (k * R) * S.η) + √(2 * k * μ)) p
    (m + (4 * (k * R) * X / S.η + 2 * k * T))

structure SubmoduleRepMonoPData {A : SubmoduleMaskElimMaskData} {n : ℕ} (S : SubReadSurjReadData A n) {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜]
    (F : 𝒜 → submoduleInProof_16) : Prop where
  rep : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (w : σ → 𝒜 → A.idealMvPowerSeries) a y e p m,
      S.SubmoduleFinrankBoundCondition F w a y e p m → S.NatDegreeBoundedDegreeCondition_2 F y e p m
  mono : ∀ y e p m e' p' m', S.NatDegreeBoundedDegreeCondition_2 F y e p m → e ≤ e' → p' ≤ p → m ≤ m' → S.NatDegreeBoundedDegreeCondition_2 F y e' p' m'
  box : ∀ y y' e e' p m m', S.NatDegreeBoundedDegreeCondition_2 F y e p m → S.NatDegreeBoundedDegreeCondition_2 F y' e' p m' → S.SubmoduleCondition y → S.SubmoduleCondition y' →
    S.NatDegreeBoundedDegreeCondition_2 F (y ⊞₂ y') (e + e' + S.algebraicIndependentEqZero) p (m + m' + S.lamBinEntropy_2)
  comp : ∀ y e p m (φ : ℝ → ℝ) (hφ : L2Filtration.PrimesPminLogPminData φ), LipschitzWith 1 φ → S.NatDegreeBoundedDegreeCondition_2 F y e p m →
      S.NatDegreeBoundedDegreeCondition_2 F (L2Filtration.comp φ hφ y) e p m
  move : ∀ (φ ψ : (𝒜 → ℤ) → 𝒜 → ℤ) (g : subgroupEquiv) y e p p' m, (∀ α, Loc (F α)) →
      subalgebraMvPolynomial (submoduleInProof_21 g F) (eNNRealIdentity φ F) p' → ValuationSubringFintyCondition ψ →
    (∀ v, ψ (φ v) = v) → S.NatDegreeBoundedDegreeCondition_2 F y e (p + p') m → S.NatDegreeBoundedDegreeCondition_2 F (g⁻¹ • y) e p m
  sym : ∀ I (g : subgroupEquiv) y e p m m', S.NatDegreeBoundedDegreeCondition_2 F y e p m → S.LeadInlCarrier I F g p m' →
      S.SubmoduleFinrankBoundCondition_2 I (g • y) (2 * (radius y.shiftByNegFirstMoment + e)) e (m + m')
def SubmoduleLocCondition_2 : Prop := ∀ {A : SubmoduleMaskElimMaskData} {n : ℕ} (S : SubReadSurjReadData A n) {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜]
    (F : 𝒜 → submoduleInProof_16), SubmoduleRepMonoPData S F
def SubmoduleLocCondition_4 : Prop := ∀ {K : Type} [Field K] (W : GaussianGeometry K) {Γ : Type} (E : MixedSampleSpace → Γ)
    (x : W.M.F) (δ : ℝ), Loc E →
  (∀ h : subgroupEquiv, moveVar h E = E → h • x = x) → (∀ g : subgroupEquiv, Indep (moveVar g E) E → dist x (g • x) ≤ δ) →
  (∀ h : subgroupEquiv, dist x (h • x) ≤ 2 * δ) ∧ ∀ g g' : subgroupEquiv, Indep (moveVar g E) E →
    Indep (moveVar g' (ResidueGeometry.pairVariables (moveVar g E) E)) (ResidueGeometry.pairVariables (moveVar g E) E) →
        dist (x ⊞₂ g • x) (g' • (x ⊞₂ g • x)) ≤ √2 * δ
def SubgroupEquivCardCondition : Prop := ∀ {A : SubmoduleMaskElimMaskData} {n : ℕ} (S : SubReadSurjReadData A n) (I : Finset MixedAlphabetIndex) (y : A.M.F)
    (δ e m : ℝ), S.SubmoduleCondition y → S.SubmoduleFinrankBoundCondition_2 I y δ e m →
  (∃ g : subgroupEquiv, E.UnivFilterCondition.DisjointRenamingCondition I g ∧ S.SubmoduleFinrankBoundCondition_2 I (y ⊞₂ g • y) (√2 * δ) (2 * e + S.algebraicIndependentEqZero) (m + S.lamBinEntropy_2)) ∧
  (m + S.lamBinEntropy_2 < S.card → ∀ h : subgroupEquiv, dist y (h • y) ≤ 2 * δ + 2 * e + S.algebraicIndependentEqZero)
def SubgroupEquivCondition : Prop := ∀ {A : SubmoduleMaskElimMaskData} {n : ℕ} (S : SubReadSurjReadData A n) (I : Finset MixedAlphabetIndex) (Φ : A.M.F → ℝ)
    {j₀ : ℕ} (h : Fin j₀ → subgroupEquiv) (a₀ a₁ a' μ : ℝ),
  S.SubgroupEquivBoxPminData I Φ h a₀ a₁ a' μ → 0 ≤ a₀ → 0 ≤ a₁ → 0 ≤ a' → 0 ≤ μ →
      ∀ (j : ℕ) (y : A.M.F) (ρ : ℕ) (D δ e m : ℝ), A.FamIsClosedIInterData ρ D y →
  2 ^ j * ρ ≤ S.ratFuncSubmodule → 2 ^ j * (D + S.lamBinEntropy) ≤ S.TrdegOverCondition → S.SubmoduleFinrankBoundCondition_2 I y δ e m → 0 ≤ δ → 0 ≤ e →
      m + (j + 1) * S.lamBinEntropy_2 < S.card →
  Φ y ≤ (a₀ + j * a') * radius y.shiftByNegFirstMoment + a₁ * (2 * δ / √2 ^ j + 2 * (e + S.algebraicIndependentEqZero)) + μ
def PlaceMatrixCondition : Prop := ∀ {𝔏 : Type} [CompleteRankLattice 𝔏] (v : GeometryPlace 𝔏) (x x' T : L2Filtration 𝔏) (c : ℝ),
  v.b x' (v.isUnitIffEval x) - conePairing x.shiftByNegFirstMoment x'.shiftByNegFirstMoment ≤ c → v.b x (v.isUnitIffEval x') - conePairing x'.shiftByNegFirstMoment x.shiftByNegFirstMoment ≤ c →
  (v.b T (v.isUnitIffEval x) + v.b T (v.isUnitIffEval x')) / 2 - radius T.shiftByNegFirstMoment * √(2 * c + radius x.shiftByNegFirstMoment * √c) ≤
      v.b T (v.isUnitIffEval ((2 : ℝ≥0)⁻¹ • (x ⊞₂ x')))

end Arithmetic.AllDegreesForm.GaussianGeometryMethod
