module

public import P.GaussianGeometryEstimates.Ultralimits.FinLeSum
public import P.GaussianGeometryEstimates.Ultralimits.FinrankEqSpan
public import P.LocalDegreesAtPrimes.LipschitzStepBounds.ValueNonpos
public import P.LocalDegreesAtPrimes.LipschitzStepBounds.ContinuousGtSupIdentity
public import P.AbcPolynomialMethod.PrimitiveElementConstants.SubmatrixIdentity
public import P.AbcPolynomialMethod.PrimitiveElementConstants.MatrixIndepConditionFilterPrimesData
public import P.ResidueGeometry.PrimeErrorTerms.LeAddRightGood

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArithmeticProofFramework.PrimePowerModules
open Ultralimits Ultralimits.IndepCondition RealValuedLattice

variable {R : UltrafilterFilterAtTopUniformOnData}

def onePosLeRfl_2 (S : IndepCondition R) (hn : 0 < R.n) : DistGtValuationSubringFilterDepth R (fun _ => 1) (fun _ => 1) fun _ => 2 :=
  S.leAddRightGood hn (fun _ => ⟨one_pos, le_rfl, rfl, Nat.coprime_one_left 1⟩) (UltrafilterFilterAtTopUniformOnData.cGt _)

structure DataImpl (X : matrixInProof_7) (R : UltrafilterFilterAtTopUniformOnData) (τ : Fin 7 → ℝ≥0) where
  S : MatrixIndepConditionFilterPrimesData X R
  hn : 0 < R.n
  hτ : ∀ l, 0 < τ l ∧ τ l < 2
  Z : matrixInProof_2 R.n → submoduleProjectiveVarieties
  hElimGt : R.LocMeasureCondition_2 Z (zMembership_2 R τ)
  E : ∀ p : ℕ × Nat.Primes, matrixInProof_2 R.n → MixedSampleSpace → ZMod ((p.2 : ℕ) ^ R.n)
  hat : R.FilterPrimesPrimesCondition Z E

namespace DataImpl
variable {X : matrixInProof_7} {τ : Fin 7 → ℝ≥0} (d : DataImpl X R τ)

abbrev T : IndepCondition R := d.S.toIndepCondition
def s : ℝ := √d.T.κ
def mvPolynomialEqAeval (y : Pt uniformOnInProof) (s t : FamElimInrDepNilData R.n → ℝ≥0) : d.T.X := existsFiniteDimensionalFinrank (onePosLeRfl_2 d.T d.hn) d.Z y s t
def valuationInProof_2 (y : Pt uniformOnInProof) : d.T.X := d.mvPolynomialEqAeval y (fun β => τ β.submatrixIdentity) 0
def val (x : DepTightData (Pt uniformOnInProof) R.n) : d.T.SubGtCarrier := (d.T.supIdentity (d.mvPolynomialEqAeval x.y x.s x.t)).step (x.β * d.s)
def valuationPrimes (z : Pt uniformOnInProof) : Set d.T.SubGtCarrier := {U | ∃ V, d.T.idealInclusion V = U ∧ d.T.valuationPrimes (d.valuationInProof_2 z) V}
def ixImpl (u : ℕ → ℕ) (g : ℝ) (U U' : d.T.SubGtCarrier) : ℝ := d.T.lengthInProof u (g * d.s) (d.T.matrixAckMembership U) (d.T.matrixAckMembership U') / d.s
def σ (p : ℕ × Nat.Primes) : ℝ := √(d.T.mvPolynomialIff p.1)

theorem valuePos_57 : 0 < d.s := Real.sqrt_pos.2 d.T.hValuePos_7
include d in
theorem depthInProof_15 : IntegralIdentityLogCondition R τ 0 := depthInProof_9 fun l => (d.hτ l).1

variable {y z : Pt uniformOnInProof} {u : ℕ → ℕ} {g : ℝ}

theorem top (hy : IntegralIdentityLogCondition R τ y) : d.T.valuationLePow_3.Top (P₀ R) (d.valuationInProof_2 y) :=
  topDep (W := onePosLeRfl_2 d.T d.hn) d.hn d.hτ d.hElimGt hy valuationSubringEqOne.1 valuationSubringEqOne.2

theorem depIdentityEq_2 (hy : IntegralIdentityLogCondition R τ y) {s t : FamElimInrDepNilData R.n → ℝ≥0} (h : ∀ β, s β ≤ t β ∨ y β.submatrixIdentity = 0) : d.mvPolynomialEqAeval y s t = d.mvPolynomialEqAeval 0 s t :=
  depIdentity_20 (W := onePosLeRfl_2 d.T d.hn) d.hn d.hτ d.hElimGt hy h

theorem addIdentity_49 (hy : IntegralIdentityLogCondition R τ y) (s s' t t' : FamElimInrDepNilData R.n → ℝ≥0) :
    d.mvPolynomialEqAeval y (s + s') (t + t') = d.mvPolynomialEqAeval y s t ⊞ d.mvPolynomialEqAeval y s' t' :=
  depIdentity_26 (W := onePosLeRfl_2 d.T d.hn) d.hn d.hτ d.hElimGt hy s s' t t'

theorem depIdentityEq (hy : IntegralIdentityLogCondition R τ y) (ξ : ℝ≥0) (s t : FamElimInrDepNilData R.n → ℝ≥0) : d.mvPolynomialEqAeval y (ξ • s) (ξ • t) = ξ • d.mvPolynomialEqAeval y s t :=
  depIdentity_24 (W := onePosLeRfl_2 d.T d.hn) d.hn d.hτ d.hElimGt hy ξ s t

theorem valuationIdentity_59 (hy : IntegralIdentityLogCondition R τ y) (s t : FamElimInrDepNilData R.n → ℝ≥0) : d.T.D (d.mvPolynomialEqAeval y s t) = matrixInProof (d.mvPolynomialEqAeval y s t) (d.valuationInProof_2 y) :=
  depIdentity_21 (W := onePosLeRfl_2 d.T d.hn) d.hn d.hτ d.hElimGt hy s t

theorem logIdentity_10 (hy : IntegralIdentityLogCondition R τ y) (s t : FamElimInrDepNilData R.n → ℝ≥0) : matrixInProof (d.mvPolynomialEqAeval y s 0) (d.mvPolynomialEqAeval y 0 t) = 0 :=
  depEqZero_5 (W := onePosLeRfl_2 d.T d.hn) d.hn d.hτ d.hElimGt hy s t

theorem mvPolynomialEqLam (hy : IntegralIdentityLogCondition R τ y) (t : FamElimInrDepNilData R.n → ℝ≥0) : d.T.valuationLePow_3.SubmoduleMatrixCondition_3 (P₀ R) (d.valuationInProof_2 y) (d.mvPolynomialEqAeval y 0 t) :=
  depInProof_44 (W := onePosLeRfl_2 d.T d.hn) d.hn d.hElimGt hy valuationSubringEqOne.1 (valuationSubringEqOne.2.symm ▸ one_pos) _ _ _ _

theorem finrankIdentityGt (hy : IntegralIdentityLogCondition R τ y) (s t : FamElimInrDepNilData R.n → ℝ≥0) :
    d.T.KillingFormToSubmoduleCondition (d.mvPolynomialEqAeval y s t) fun p => d.T.ζ p (finrankIdentity (finrankBound p.1 ((p.2 : ℕ) ^ R.n) y) (d.E p)) (wt s t) :=
  d.T.overIdentityUnfoldGt (fun α => ⟨_, (finrankIdentityDep_2 d.hElimGt hy).addGtLog α⟩) (finrankIdentityGt_2 d.hat) _

theorem mvPolynomialEqSubtype {x : DepTightData (Pt uniformOnInProof) R.n} (hy : IntegralIdentityLogCondition R τ x.y) (hx : x.ElimInrCondition_2) :
    Continuous fun c => ArithmeticProofFramework.val ((d.T.supIdentity (d.mvPolynomialEqAeval x.y x.s x.t)).step c) := by
  refine (d.finrankIdentityGt hy _ _).continuousGtSupIdentity (fun e => ?_) ?_
  · have := (depIff_2 (W := onePosLeRfl_2 d.T d.hn) d.hn d.hτ d.hElimGt hy).1 e
    exact hx.elim (· this.1) (· this.2)
  · filter_upwards [d.S.normal, (finrankIdentityGt_2 (y := x.y) d.hat).1] with p hp hu using hp _ _ hu

theorem valuationPrimesMembership (x : DepTightData (Pt uniformOnInProof) R.n) (hy : IntegralIdentityLogCondition R τ x.y) (hx : x.ElimInrCondition_2) : d.val x ∈ d.valuationPrimes x.y := by
  have e : d.T.indepCondition (d.mvPolynomialEqAeval x.y x.s x.t) (d.valuationInProof_2 x.y) = d.T.D (d.mvPolynomialEqAeval x.y x.s x.t) :=
    le_antisymm (d.top hy _) ((d.valuationIdentity_59 hy _ _).trans_le (d.T.valuationLePow_3.matrixBound_9 _ _ _ valuationSubringEqOne.1))
  obtain ⟨V, hV, h⟩ := finrankEqSpan _ (d.mvPolynomialEqSubtype hy hx).continuousAt (d.top hy) e
  exact ⟨V, hV, h _ (d.top hy) e⟩

theorem valuationPrimesIdentity (y : Pt ℤ) : d.valuationPrimes (fun l => (y l : uniformOnInProof)) = d.valuationPrimes 0 := by
  have e : d.T.valuationLePow_3.ν (P₀ R) (d.valuationInProof_2 fun l => (y l : uniformOnInProof)) = d.T.valuationLePow_3.ν (P₀ R) (d.valuationInProof_2 0) :=
    infIdentity_5 (W := onePosLeRfl_2 d.T d.hn) d.hn d.hτ d.hElimGt d.T.evalIff valuationSubringEqOne.1 valuationSubringEqOne.2 y
  simp only [valuationPrimes, valuationPrimesIff e]

theorem distBound_6 (t : FamElimInrDepNilData R.n → ℝ≥0) (U : d.T.SubGtCarrier) (h : ∀ β, U ≤ d.val ⟨0, 0, Pi.single β 1, 0⟩) :
    U ≤ d.val ⟨0, 0, t, 0⟩ := by
  simp only [val, zero_mul] at h ⊢
  have zero : d.mvPolynomialEqAeval 0 0 0 = 0 := (depIff_2 (W := onePosLeRfl_2 d.T d.hn) d.hn d.hτ d.hElimGt d.depthInProof_15).2 ⟨rfl, rfl⟩
  induction t using Pi.single_induction with
  | zero => rw [zero, supIdentity_8.aevalIff, L2Filtration.stepEqBot, ite_eq_left le_rfl]; exact le_top
  | add f g hf hg =>
    have := d.addIdentity_49 d.depthInProof_15 0 0 f g
    rw [add_zero] at this
    rw [this, supIdentity_8.box]
    simpa using (le_inf hf hg).trans (L2Filtration.stepBoundInProof_6 _ _ 0 0)
  | single β ξ =>
    have := d.depIdentityEq d.depthInProof_15 ξ 0 (Pi.single β 1)
    rw [smul_zero, ← Pi.single_smul, smul_eq_mul, mul_one] at this
    rw [this, supIdentity_8.smul]
    rcases eq_or_ne ξ 0 with rfl | hξ
    · rw [RadialMetricAction.zero_smul', L2Filtration.stepEqBot, ite_eq_left le_rfl]
      exact le_top
    · rw [L2Filtration.stepBoundInProof hξ, zero_div]
      exact h β

theorem mulIdentity_481 (hu : (valuationSubringInProof.fin u).SubringLamCondition R) (hg : 0 ≤ g) (V V' : d.T.subalgebraInProof_3) :
    d.ixImpl u g (d.T.idealInclusion V) (d.T.idealInclusion V') = d.T.lengthInProof u (g * d.s) V V' / d.s := by
  rw [ixImpl, keyFinBoundEq hu (mul_nonneg hg d.valuePos_57.le) (d.T.idealInclusionEqT _) (d.T.idealInclusionEqT _)]

theorem finBound_2 (U U' : d.T.SubGtCarrier) (hu : (valuationSubringInProof.fin u).SubringLamCondition R) (hg : 0 ≤ g) :
    d.ixImpl u g U U' ≤ (valuationSubringInProof.fin u).depth R * g * rel U U' := by
  have := finBound hu (mul_nonneg hg d.valuePos_57.le) (d.T.matrixAckMembership U) (d.T.matrixAckMembership U')
  rw [idealInclusionEqT, idealInclusionEqT] at this
  rw [ixImpl, div_le_iff₀ d.valuePos_57]
  linarith

theorem addBound_25 (U U' hGt_10 : d.T.SubGtCarrier) (hu : (valuationSubringInProof.fin u).SubringLamCondition R) (hg : 0 ≤ g) :
    d.ixImpl u g U hGt_10 ≤ d.ixImpl u g U U' + d.ixImpl u g U' hGt_10 := by
  rw [ixImpl, ixImpl, ixImpl, ← add_div]
  exact div_le_div_of_nonneg_right (tBound_2 hu (mul_nonneg hg d.valuePos_57.le) _ _ _) d.valuePos_57.le

theorem valuationPrimesLeAdd_2 (U' : d.T.SubGtCarrier) (hu : (valuationSubringInProof.fin u).SubringLamCondition R) (hg : 0 ≤ g) (hz : IntegralIdentityLogCondition R τ z) :
    ∀ U₁ ∈ d.valuationPrimes z, ∀ U₂ ∈ d.valuationPrimes z, d.ixImpl u g (U₁ ⊔ U₂) U' ≤ d.ixImpl u g U₁ U' + d.ixImpl u g U₂ U' := by
  rintro _ ⟨V₁, rfl, h₁⟩ _ ⟨V₂, rfl, h₂⟩
  obtain ⟨V', rfl⟩ := d.T.hyperfilterNeMul.surj U'
  have := h₁.1.addBound_115 h₂.1 hu (mul_nonneg hg d.valuePos_57.le) V'
  rw [(h₁.valuationPrimesEqZero (d.top hz) h₂).2.2, add_zero] at this
  rw [← idealInclusionIdentity, d.mulIdentity_481 hu hg, d.mulIdentity_481 hu hg, d.mulIdentity_481 hu hg, ← add_div]
  exact div_le_div_of_nonneg_right this d.valuePos_57.le

theorem valuationPrimesLeAdd (U' : d.T.SubGtCarrier) (hu : (valuationSubringInProof.fin u).SubringLamCondition R) (hg : 0 ≤ g) (hz : IntegralIdentityLogCondition R τ z) :
    ∀ U₁ ∈ d.valuationPrimes z, ∀ U₂ ∈ d.valuationPrimes z, d.ixImpl u g U' (U₁ ⊓ U₂) ≤ d.ixImpl u g U' U₁ + d.ixImpl u g U' U₂ := by
  rintro _ ⟨V₁, rfl, h₁⟩ _ ⟨V₂, rfl, h₂⟩
  obtain ⟨V', rfl⟩ := d.T.hyperfilterNeMul.surj U'
  have := h₁.1.addBound_124 h₂.1 hu (mul_nonneg hg d.valuePos_57.le) V'
  rw [(h₁.valuationPrimesEqZero (d.top hz) h₂).2.2, add_zero] at this
  rw [← idealInclusionIdentity_2, d.mulIdentity_481 hu hg, d.mulIdentity_481 hu hg, d.mulIdentity_481 hu hg, ← add_div]
  exact div_le_div_of_nonneg_right this d.valuePos_57.le

theorem isIntegralToSubring (s : FamElimInrDepNilData R.n → ℝ≥0) (β : ℝ) (hu : (valuationSubringInProof.fin u).SubringLamCondition R) (hd : 0 < (valuationSubringInProof.fin u).depth R)
    (h2 : 2 * (valuationSubringInProof.fin u).depth R < τ 6) (hg : 0 ≤ g) (hz : IntegralIdentityLogCondition R τ z) (e : z 6 = coeffEqSupport u)
    (hs : ∀ b, s b = if FamElimInrDepNilData.submatrixIdentity b = 6 then 1 else 0) : d.ixImpl u g (d.val ⟨z, s, 0, β⟩) (d.val ⟨0, s, 0, β - g⟩) ≤ 0 := by
  refine div_nonpos_of_nonpos_of_nonneg (valueNonpos_5 (x := d.mvPolynomialEqAeval z s 0) (x' := d.mvPolynomialEqAeval 0 s 0) (β := β * d.s) hu
    (mul_nonneg hg d.valuePos_57.le) (finIdentity_2 (W := onePosLeRfl_2 d.T d.hn) d.hn d.hτ d.hElimGt hz hu hd h2 e hs)
    (d.T.idealInclusionEqT _).le ?_) d.valuePos_57.le
  rw [idealInclusionEqT, ← sub_mul]
  rfl

theorem finLeSum {ι : Type} [Fintype ι] (u : ι → ℕ → ℕ) (g : ι → ℝ) (ω : Fin 7 → ℝ≥0) (γ : ℝ) (U K : d.T.SubGtCarrier)
    (hu : ∀ f, (valuationSubringInProof.fin (u f)).SubringLamCondition R ∧ 0 ≤ g f) (hd : Pairwise fun f f' => (valuationSubringInProof.fin (u f)).LinearIndependentCondition_2 R (.fin (u f')))
    (hz : IntegralIdentityLogCondition R τ z) (hω : ∀ l, ω l = τ l ∨ ω l = 0 ∧ z l = 0) (hU : U ∈ d.valuationPrimes z) (hK : K ∈ d.valuationPrimes 0)
    (lo : U ≤ d.val ⟨0, 0, fun β => ω β.submatrixIdentity, 0⟩) (hi : (U ⊔ K) ⊓ d.val ⟨0, 0, fun β => ω β.submatrixIdentity, γ⟩ ≤ K) :
    (∑ f, (valuationSubringInProof.fin (u f)).depth R * g f - γ) * rel U K ≤ ∑ f, d.ixImpl (u f) (g f) U K := by
  obtain ⟨V, rfl, hV⟩ := hU
  obtain ⟨V', rfl, hV'⟩ := hK
  have inv : d.mvPolynomialEqAeval z 0 (fun β => ω β.submatrixIdentity) = d.mvPolynomialEqAeval 0 0 fun β => ω β.submatrixIdentity := d.depIdentityEq_2 hz fun _ => .inl zero_le
  have e : (d.valuationInProof_2 z ⊞ d.mvPolynomialEqAeval 0 0 (fun β => ω β.submatrixIdentity) : d.T.X) = d.valuationInProof_2 0 ⊞ d.mvPolynomialEqAeval 0 0 fun β => ω β.submatrixIdentity := by
    rw [valuationInProof_2, valuationInProof_2, ← d.addIdentity_49 d.depthInProof_15, ← inv, ← d.addIdentity_49 hz]
    exact d.depIdentityEq_2 hz fun β => (hω β.submatrixIdentity).imp (fun h => by simp [h]) And.right
  have hi₀ := d.logIdentity_10 d.depthInProof_15 (fun β => τ β.submatrixIdentity) fun β => ω β.submatrixIdentity
  have h := IndepCondition.finLeSum (d.top d.depthInProof_15) ((d.valuationIdentity_59 d.depthInProof_15 _ _).trans ((MetricSpaceZeroMulActionCombClass.matrixIdentity _ _).trans hi₀)) hi₀.ge
    (d.mvPolynomialEqLam d.depthInProof_15 _) (inv ▸ d.mvPolynomialEqLam hz _) e hV hV' lo hi (u := u) (g := fun f => g f * d.s)
    (fun f => ⟨(hu f).1, mul_nonneg (hu f).2 d.valuePos_57.le⟩) hd
  simp only [fun f => d.mulIdentity_481 (hu f).1 (hu f).2 V V']
  rw [← Finset.sum_div, le_div_iff₀ d.valuePos_57]
  simp only [← mul_assoc, ← Finset.sum_mul] at h
  linarith

theorem tendstoGtLam_24 : Tendsto (fun p : ℕ × Nat.Primes => d.σ p / d.T.lam p.1) R.filterPrimes (𝓝 d.s) := by
  refine (d.T.hTendstoGtLam.sqrt.comp R.tendstoFilterPrimes).congr fun p => ?_
  simp [σ, Real.sqrt_div']

theorem evalIdentity_145 {x : submoduleInProof_6 (DepTightData (Pt uniformOnInProof) R.n)} (hx : x.ForAllDataInProof fun a => IntegralIdentityLogCondition R τ a.y ∧ a.ElimInrCondition_2) :
    ∃ V, d.T.idealInclusion V = x.eval d.val ∧
      d.T.SubalgebraMatrixTendstoLamData V fun p => (x.map (DepTightData.map (finrankBound p.1 _))).eval (prodGt_2 (d.T.ζ p) (d.E p) (d.σ p)) := by
  induction x with
  | atom a =>
    obtain ⟨V, hV, h⟩ := d.valuationPrimesMembership a hx.1 hx.2
    refine ⟨V, hV, (d.finrankIdentityGt hx.1 a.s a.t).stepGt_5 (d.mvPolynomialEqSubtype hx.1 hx.2).continuousAt h.1 hV
      (b := fun p => a.β * d.σ p) ?_⟩
    simpa only [mul_div_assoc] using d.tendstoGtLam_24.const_mul a.β
  | sup x y ih ih' =>
    obtain ⟨V, hV, h⟩ := ih hx.1
    obtain ⟨V', hV', h'⟩ := ih' hx.2
    exact ⟨V ⊔ V', by rw [idealInclusionIdentity, hV, hV']; rfl, h.submoduleEqTop h'⟩
  | inf x y ih ih' =>
    obtain ⟨V, hV, h⟩ := ih hx.1
    obtain ⟨V', hV', h'⟩ := ih' hx.2
    exact ⟨V ⊓ V', by rw [idealInclusionIdentity_2, hV, hV']; rfl, h.degreeOfLeN h'⟩

theorem tendstoGtLam_3 : Tendsto (fun p : ℕ × Nat.Primes => (d.T.lam p.1 : ℝ)) R.filterPrimes atTop :=
  d.T.tendstoGtLam_3.comp R.tendstoFilterPrimes

theorem factorialBound : Tendsto d.σ R.filterPrimes atTop := by
  refine (d.tendstoGtLam_24.pos_mul_atTop d.valuePos_57 d.tendstoGtLam_3).congr' ?_
  filter_upwards [d.tendstoGtLam_3.eventually_gt_atTop 0] with p hp using div_mul_cancel₀ _ hp.ne'

theorem small (C : ℝ) : ∀ᶠ p in R.filterPrimes, (C * d.σ p) ^ 3 ≤ ((p.2 : ℕ) : ℝ) := by
  have subInProof : ∀ᶠ p in R.filterPrimes, (p.2 : ℕ) ∈ R.subInProof p.1 := R.filterPrimesIffPrime.2 (R.aMembershipEventuallyMem.mono fun _ h _ => h)
  filter_upwards [d.tendstoGtLam_24.eventually_le_const (lt_add_one _), subInProof, d.tendstoGtLam_3.eventually_ge_atTop 1,
    d.tendstoGtLam_3.eventually_ge_atTop (|C| * (d.s + 1)), R.tendstoFilterPrimes.eventually d.T.lamLePow_3,
    R.tendstoFilterPrimes.eventually (UltrafilterFilterAtTopUniformOnData.tendstoFilter.eventually_ge_atTop 1)] with p h₁ h₂ h₃ h₄ h₅ h₆
  have h0 : 0 ≤ d.σ p := Real.sqrt_nonneg _
  rw [div_le_iff₀ (by linarith)] at h₁
  have h₇ : |C * d.σ p| ≤ R.J p.1 := by
    rw [abs_mul, abs_of_nonneg h0]
    calc |C| * d.σ p ≤ |C| * (d.s + 1) * d.T.lam p.1 := by rw [mul_assoc]; gcongr
      _ ≤ d.T.lam p.1 * d.T.lam p.1 := by gcongr
      _ ≤ R.J p.1 := by rw [← sq]; exact h₅.1.trans h₅.2
  calc (C * d.σ p) ^ 3 ≤ R.J p.1 ^ 3 := (pow_le_pow_left₀ (abs_nonneg _) h₇ 3).trans' (by
        rw [← abs_pow]; exact le_abs_self _)
    _ ≤ R.J p.1 ^ 10 := pow_le_pow_right₀ h₆ (by norm_num)
    _ ≤ _ := (R.primeLePow h₂ h₆).2.1

theorem ex : ∀ᶠ p in R.filterPrimes, X p.2 (d.T.A.res p.2) R.n (d.T.ζ p) (d.σ p ^ 2) ∧ IsUniformLocal fun ω α => d.E p α ω := by
  filter_upwards [d.S.exact, d.hat.1, d.factorialBound.eventually_gt_atTop 0] with p h₁ h₂ h₃
  rw [σ, Real.sq_sqrt (Real.sqrt_pos.1 h₃).le]
  exact ⟨h₁, h₂⟩

def prodIdentity_5 : TightValInvCornerData X R τ where
  𝔏 := d.T.SubGtCarrier
  val := d.val
  Tight := d.valuationPrimes
  ixImpl := d.ixImpl
  val_inv _ _ _ _ hy h := by simp only [val, d.depIdentityEq_2 hy fun β => .inl (h β)]
  corner := d.distBound_6
  valuationPrimesMembership := d.valuationPrimesMembership
  hTightMembership_2 _ hz := by
    rintro _ ⟨V, rfl, h⟩ _ ⟨V', rfl, h'⟩
    exact ⟨_, d.T.idealInclusionIdentity _ _, (h.valuationPrimesEqZero (d.top hz) h').1⟩
  hTightMembership _ hz := by
    rintro _ ⟨V, rfl, h⟩ _ ⟨V', rfl, h'⟩
    exact ⟨_, d.T.idealInclusionIdentity_2 _ _, (h.valuationPrimesEqZero (d.top hz) h').2.1⟩
  valuationPrimesIdentity := d.valuationPrimesIdentity
  finBound_2 _ _ := d.finBound_2
  addBound_25 _ _ := d.addBound_25
  valuationPrimesLeAdd_2 _ _ _ := d.valuationPrimesLeAdd_2
  valuationPrimesLeAdd _ _ _ := d.valuationPrimesLeAdd
  con _ _ _ := d.isIntegralToSubring
  finLeSum u g _ ω γ U K hu hd hz hω _ _ := d.finLeSum u g ω γ U K hu hd hz hω
  W := d.T.A.res
  ζ := d.T.ζ
  σ := d.σ
  E := d.E
  ex := d.ex
  factorialBound := d.factorialBound
  small := d.small
  red _ _ hx hx' := by
    obtain ⟨V, hV, h⟩ := d.evalIdentity_145 hx
    obtain ⟨V', hV', h'⟩ := d.evalIdentity_145 hx'
    exact hV ▸ hV' ▸ h.tendstoGtRel h'

end DataImpl

theorem dataProdIdentity {X : matrixInProof_7} (h : ∀ R : UltrafilterFilterAtTopUniformOnData, 0 < R.n → Nonempty (MatrixIndepConditionFilterPrimesData X R)) : TightCondition X := by
  intro R τ hn hτ
  obtain ⟨S⟩ := h R hn
  have hτ' : ∀ l, 0 < τ l ∧ τ l < 2 := fun l => ⟨(hτ l).1, (hτ l).2.1⟩
  obtain ⟨Z, hZImpl⟩ := existsMatrixDep R hτ'
  obtain ⟨E, hE⟩ := UltrafilterFilterAtTopUniformOnData.zModLePow hZImpl.1 hZImpl.cardCompTendsto
  exact ⟨DataImpl.prodIdentity_5 ⟨S, hn, hτ', Z, hZImpl, E, hE⟩⟩

end ArithmeticProofFramework.PrimePowerModules
