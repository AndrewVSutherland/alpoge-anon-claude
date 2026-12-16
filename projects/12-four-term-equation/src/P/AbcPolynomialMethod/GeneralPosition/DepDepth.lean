import P.AbcPolynomialMethod.GeneralPosition.ValConditionCondition
import P.RationalPointApproximation.Ultralimits.DepSubmatrixIdentity
import P.AbcPolynomialMethod.PrimitiveElementConstants.HVIh

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.G
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits
open ArithmeticProofFramework.PrimePowerModules (submoduleInProof_6 matrixInProof_7 UltrafilterTendstoAtTopRepData MatrixIndepConditionFilterPrimesData onePosLeRfl_2)

namespace PosMulAtTopSingleInductionTheory
open ArithmeticProofFramework.PrimePowerModules hiding IntegralIdentityLogCondition DepTightData FamElimInrDepNilData matrixInProof_2 finrankIdentity wt finrankBound TightValInvCornerData DataImpl existsFiniteDimensionalFinrank submatrixIdentity_2 zMembership_2 prodGt_2 eighthPowerGapRatio submoduleInProof_3 Pt TightCondition SubmoduleForAllDataCondition_2
open Ultralimits.IndepCondition RealValuedLattice

section Frames
variable {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)

variable {R : UltrafilterFilterAtTopUniformOnData} {a b c : ℕ → ℕ}

structure MatrixDepFinrankIdentityDepData (R : UltrafilterFilterAtTopUniformOnData) (τ : ι → ℝ≥0) (W : DistGtValuationSubringFilterDepth R a b c) (Z : matrixInProof_2 dep → submoduleProjectiveVarieties) : Prop where
  hElimGt : R.LocMeasureCondition_2 Z (matrixDep_10 dep R τ)
  finrankIdentityDep_2 : ∀ y, NatAbsMinCondition R τ y → R.LocMeasureCondition_2 (finrankIdentity dep y Z) (matrixDep_10 dep R τ)
  finrankIdentityGt_2 : ∀ y E, R.FilterPrimesPrimesCondition Z E → R.FilterPrimesPrimesCondition (finrankIdentity dep y Z) fun p => finrankIdentity dep (residueFieldValuationSubring p.1 ((p.2 : ℕ) ^ R.n) y) (E p)
  depIdentity_26 : ∀ y, NatAbsMinCondition R τ y → ∀ s s' t t',
    finrankIdentityDep dep W Z y (s + s') (t + t') = finrankIdentityDep dep W Z y s t ⊞ finrankIdentityDep dep W Z y s' t'
  depIdentity_24 : ∀ y, NatAbsMinCondition R τ y → ∀ (ξ : ℝ≥0) s t, finrankIdentityDep dep W Z y (ξ • s) (ξ • t) = ξ • finrankIdentityDep dep W Z y s t
  depIff_2 : ∀ y, NatAbsMinCondition R τ y → ∀ s t, finrankIdentityDep dep W Z y s t = 0 ↔ s = 0 ∧ t = 0
  depIdentity_20 : ∀ y, NatAbsMinCondition R τ y → ∀ s t, (∀ β, s β ≤ t β ∨ y (FamElimInrDepNilData.submatrixIdentity β) = 0) → finrankIdentityDep dep W Z y s t = finrankIdentityDep dep W Z 0 s t
  depIdentity_21 : ∀ y, NatAbsMinCondition R τ y → ∀ s t, W.D (finrankIdentityDep dep W Z y s t) = matrixInProof (finrankIdentityDep dep W Z y s t) (depSubmatrixIdentity dep W τ Z y)
  depEqZero_5 : ∀ y, NatAbsMinCondition R τ y → ∀ s t, matrixInProof (finrankIdentityDep dep W Z y s 0) (finrankIdentityDep dep W Z y 0 t) = 0
  topDep : ∀ y, NatAbsMinCondition R τ y → ∀ 𝔭 : valuationSubringInProof, 𝔭.SubringLamCondition R → 𝔭.depth R = 1 → W.toConeActMulActionDepthData.Top 𝔭 (depSubmatrixIdentity dep W τ Z y)
  depInProof_44 : ∀ y, NatAbsMinCondition R τ y → ∀ 𝔭 : valuationSubringInProof, 𝔭.SubringLamCondition R → 0 < 𝔭.depth R → ∀ s s' t t',
    W.toConeActMulActionDepthData.SubmoduleMatrixCondition_3 𝔭 (finrankIdentityDep dep W Z y s t) (finrankIdentityDep dep W Z y s' t')
  finIdentity_2 : ∀ y, NatAbsMinCondition R τ y → ∀ (u : ℕ → ℕ) (l : ι), dep l = 1 → (valuationSubringInProof.fin u).SubringLamCondition R → 0 < (valuationSubringInProof.fin u).depth R →
    2 * (valuationSubringInProof.fin u).depth R < τ l → y l = coeffEqSupport u → ∀ s : FamElimInrDepNilData dep → ℝ≥0, (∀ β, s β = if FamElimInrDepNilData.submatrixIdentity β = l then 1 else 0) →
    W.ν (.fin u) (finrankIdentityDep dep W Z y s 0) = W.ν (.fin u) (finrankIdentityDep dep W Z 0 s 0)
  infIdentity_2 : W.toConeActMulActionDepthData.UltrafilterTendstoAtTopRepData → ∀ u : ℕ → ℕ, (valuationSubringInProof.inf u).SubringLamCondition R → (valuationSubringInProof.inf u).depth R = 1 → ∀ y, LogMaxCondition R y →
    W.ν (.inf u) (depSubmatrixIdentity dep W τ Z y) = W.ν (.inf u) (depSubmatrixIdentity dep W τ Z 0)
end Frames

def DepMatrixCondition_2 : Prop :=
  ∀ (R : UltrafilterFilterAtTopUniformOnData) {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (τ : ι → ℝ≥0), 0 < R.n →
    (∀ l, 0 < dep l ∧ dep l ≤ R.n) → (∀ l, 0 < τ l ∧ τ l < 2) →
    ∃ Z : matrixInProof_2 dep → submoduleProjectiveVarieties, ∀ {a b c : ℕ → ℕ} (W : DistGtValuationSubringFilterDepth R a b c), MatrixDepFinrankIdentityDepData dep R τ W Z

section PairMemDomUpperData
variable {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) {R : UltrafilterFilterAtTopUniformOnData}

structure DataImpl (X : matrixInProof_7) (R : UltrafilterFilterAtTopUniformOnData) (τ : ι → ℝ≥0) where
  S : MatrixIndepConditionFilterPrimesData X R
  hn : 0 < R.n
  hτ : ∀ l, 0 < τ l ∧ τ l < 2
  Z : matrixInProof_2 dep → submoduleProjectiveVarieties
  vEqZero : MatrixDepFinrankIdentityDepData dep R τ (onePosLeRfl_2 S.toIndepCondition hn) Z
  E : ∀ p : ℕ × Nat.Primes, matrixInProof_2 dep → ResidueGeometry.MixedSampleSpace → ZMod ((p.2 : ℕ) ^ R.n)
  hat : R.FilterPrimesPrimesCondition Z E

namespace DataImpl
variable {dep} {X : matrixInProof_7} {τ : ι → ℝ≥0} (d : DataImpl dep X R τ)

abbrev T : IndepCondition R := d.S.toIndepCondition
def s : ℝ := √d.T.κ
def mvPolynomialEqAeval (y : ι → uniformOnInProof) (s t : FamElimInrDepNilData dep → ℝ≥0) : d.T.X := finrankIdentityDep dep (onePosLeRfl_2 d.T d.hn) d.Z y s t
def valuationInProof_2 (y : ι → uniformOnInProof) : d.T.X := d.mvPolynomialEqAeval y (fun β => τ (FamElimInrDepNilData.submatrixIdentity β)) 0
def val (x : DepTightData dep (ι → uniformOnInProof)) : d.T.SubGtCarrier := (d.T.supIdentity (d.mvPolynomialEqAeval x.y x.s x.t)).step (x.β * d.s)
def valuationPrimes (z : ι → uniformOnInProof) : Set d.T.SubGtCarrier := {U | ∃ V, d.T.idealInclusion V = U ∧ d.T.valuationPrimes (d.valuationInProof_2 z) V}
def ixImpl (u : ℕ → ℕ) (g : ℝ) (U U' : d.T.SubGtCarrier) : ℝ := d.T.lengthInProof u (g * d.s) (d.T.matrixAckMembership U) (d.T.matrixAckMembership U') / d.s
def σ (p : ℕ × Nat.Primes) : ℝ := √(d.T.mvPolynomialIff p.1)

theorem valuePos_57 : 0 < d.s := Real.sqrt_pos.2 d.T.hValuePos_7

include d in
theorem transLt_3 {y : ι → uniformOnInProof} (hy : LogMaxCondition R y) : NatAbsMinCondition R τ y :=
  fun l => ⟨(hy l).1, (hy l).2.trans_lt (by exact_mod_cast (d.hτ l).1)⟩

include d in
theorem depthInProof_15 : NatAbsMinCondition R τ 0 := by
  refine fun l => ⟨UltrafilterFilterAtTopUniformOnData.cGt _, ?_⟩
  have := (UltrafilterFilterAtTopUniformOnData.limsupENNRealIdentity (R := R) (ArithmeticProofFramework.PrimePowerModules.FramesWeightsTheory.tendstoGtLog_5 (R := R) (0 : ℤ))).trans_lt (d.hτ l).1
  exact this

variable {y z : ι → uniformOnInProof} {u : ℕ → ℕ} {g : ℝ}

theorem top (hy : NatAbsMinCondition R τ y) : d.T.valuationLePow_3.Top (P₀ R) (d.valuationInProof_2 y) :=
  d.vEqZero.topDep y hy _ valuationSubringEqOne.1 valuationSubringEqOne.2

theorem depIdentityEq_2 (hy : NatAbsMinCondition R τ y) {s t : FamElimInrDepNilData dep → ℝ≥0} (h : ∀ β, s β ≤ t β ∨ y (FamElimInrDepNilData.submatrixIdentity β) = 0) :
    d.mvPolynomialEqAeval y s t = d.mvPolynomialEqAeval 0 s t :=
  d.vEqZero.depIdentity_20 y hy s t h

theorem addIdentity_49 (hy : NatAbsMinCondition R τ y) (s s' t t' : FamElimInrDepNilData dep → ℝ≥0) :
    d.mvPolynomialEqAeval y (s + s') (t + t') = d.mvPolynomialEqAeval y s t ⊞ d.mvPolynomialEqAeval y s' t' :=
  d.vEqZero.depIdentity_26 y hy s s' t t'

theorem depIdentityEq (hy : NatAbsMinCondition R τ y) (ξ : ℝ≥0) (s t : FamElimInrDepNilData dep → ℝ≥0) : d.mvPolynomialEqAeval y (ξ • s) (ξ • t) = ξ • d.mvPolynomialEqAeval y s t :=
  d.vEqZero.depIdentity_24 y hy ξ s t

theorem valuationIdentity_59 (hy : NatAbsMinCondition R τ y) (s t : FamElimInrDepNilData dep → ℝ≥0) : d.T.D (d.mvPolynomialEqAeval y s t) = matrixInProof (d.mvPolynomialEqAeval y s t) (d.valuationInProof_2 y) :=
  d.vEqZero.depIdentity_21 y hy s t

theorem logIdentity_10 (hy : NatAbsMinCondition R τ y) (s t : FamElimInrDepNilData dep → ℝ≥0) : matrixInProof (d.mvPolynomialEqAeval y s 0) (d.mvPolynomialEqAeval y 0 t) = 0 :=
  d.vEqZero.depEqZero_5 y hy s t

theorem mvPolynomialEqLam (hy : NatAbsMinCondition R τ y) (t : FamElimInrDepNilData dep → ℝ≥0) : d.T.valuationLePow_3.SubmoduleMatrixCondition_3 (P₀ R) (d.valuationInProof_2 y) (d.mvPolynomialEqAeval y 0 t) :=
  d.vEqZero.depInProof_44 y hy _ valuationSubringEqOne.1 (valuationSubringEqOne.2.symm ▸ one_pos) _ _ _ _

theorem finrankIdentityGt (hy : NatAbsMinCondition R τ y) (s t : FamElimInrDepNilData dep → ℝ≥0) :
    d.T.KillingFormToSubmoduleCondition (d.mvPolynomialEqAeval y s t) fun p => d.T.ζ p (finrankIdentity dep (residueFieldValuationSubring p.1 ((p.2 : ℕ) ^ R.n) y) (d.E p)) (wt dep s t) :=
  d.T.overIdentityUnfoldGt (fun α => ⟨_, (d.vEqZero.finrankIdentityDep_2 y hy).addGtLog α⟩) (d.vEqZero.finrankIdentityGt_2 y _ d.hat) _

theorem mvPolynomialEqSubtype {x : DepTightData dep (ι → uniformOnInProof)} (hy : NatAbsMinCondition R τ x.y) (hx : x.ElimInrCondition_2) :
    Continuous fun c => ArithmeticProofFramework.val ((d.T.supIdentity (d.mvPolynomialEqAeval x.y x.s x.t)).step c) := by
  refine (d.finrankIdentityGt hy _ _).continuousGtSupIdentity (fun e => ?_) ?_
  · have := (d.vEqZero.depIff_2 x.y hy x.s x.t).1 e
    exact hx.elim (· this.1) (· this.2)
  · filter_upwards [d.S.normal, (d.vEqZero.finrankIdentityGt_2 x.y _ d.hat).1] with p hp hu using hp _ _ hu

theorem valuationPrimesMembership (x : DepTightData dep (ι → uniformOnInProof)) (hy : NatAbsMinCondition R τ x.y) (hx : x.ElimInrCondition_2) : d.val x ∈ d.valuationPrimes x.y := by
  have e : d.T.indepCondition (d.mvPolynomialEqAeval x.y x.s x.t) (d.valuationInProof_2 x.y) = d.T.D (d.mvPolynomialEqAeval x.y x.s x.t) :=
    le_antisymm (d.top hy _) ((d.valuationIdentity_59 hy _ _).trans_le (d.T.valuationLePow_3.matrixBound_9 _ _ _ valuationSubringEqOne.1))
  obtain ⟨V, hV, h⟩ := finrankEqSpan _ (d.mvPolynomialEqSubtype hy hx).continuousAt (d.top hy) e
  exact ⟨V, hV, h _ (d.top hy) e⟩

theorem valuationPrimesMembership_2 (x : DepTightData dep (ι → uniformOnInProof)) (hy : LogMaxCondition R x.y) (hx : x.ElimInrCondition_2) : d.val x ∈ d.valuationPrimes 0 := by
  have e : d.T.valuationLePow_3.ν (P₀ R) (d.valuationInProof_2 x.y) = d.T.valuationLePow_3.ν (P₀ R) (d.valuationInProof_2 0) :=
    d.vEqZero.infIdentity_2 d.T.evalIff _ valuationSubringEqOne.1 valuationSubringEqOne.2 x.y hy
  have h := d.valuationPrimesMembership x (d.transLt_3 hy) hx
  simpa only [valuationPrimes, valuationPrimesIff e] using h

theorem distBound_6 (t : FamElimInrDepNilData dep → ℝ≥0) (U : d.T.SubGtCarrier) (h : ∀ β, U ≤ d.val ⟨0, 0, Pi.single β 1, 0⟩) :
    U ≤ d.val ⟨0, 0, t, 0⟩ := by
  simp only [val, zero_mul] at h ⊢
  have zero : d.mvPolynomialEqAeval 0 0 0 = 0 := (d.vEqZero.depIff_2 0 d.depthInProof_15 0 0).2 ⟨rfl, rfl⟩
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

theorem valuationPrimesLeAdd_2 (U' : d.T.SubGtCarrier) (hu : (valuationSubringInProof.fin u).SubringLamCondition R) (hg : 0 ≤ g) (hz : NatAbsMinCondition R τ z) :
    ∀ U₁ ∈ d.valuationPrimes z, ∀ U₂ ∈ d.valuationPrimes z, d.ixImpl u g (U₁ ⊔ U₂) U' ≤ d.ixImpl u g U₁ U' + d.ixImpl u g U₂ U' := by
  rintro _ ⟨V₁, rfl, h₁⟩ _ ⟨V₂, rfl, h₂⟩
  obtain ⟨V', rfl⟩ := d.T.hyperfilterNeMul.surj U'
  have := h₁.1.addBound_115 h₂.1 hu (mul_nonneg hg d.valuePos_57.le) V'
  rw [(h₁.valuationPrimesEqZero (d.top hz) h₂).2.2, add_zero] at this
  rw [← idealInclusionIdentity, d.mulIdentity_481 hu hg, d.mulIdentity_481 hu hg, d.mulIdentity_481 hu hg, ← add_div]
  exact div_le_div_of_nonneg_right this d.valuePos_57.le

theorem valuationPrimesLeAdd (U' : d.T.SubGtCarrier) (hu : (valuationSubringInProof.fin u).SubringLamCondition R) (hg : 0 ≤ g) (hz : NatAbsMinCondition R τ z) :
    ∀ U₁ ∈ d.valuationPrimes z, ∀ U₂ ∈ d.valuationPrimes z, d.ixImpl u g U' (U₁ ⊓ U₂) ≤ d.ixImpl u g U' U₁ + d.ixImpl u g U' U₂ := by
  rintro _ ⟨V₁, rfl, h₁⟩ _ ⟨V₂, rfl, h₂⟩
  obtain ⟨V', rfl⟩ := d.T.hyperfilterNeMul.surj U'
  have := h₁.1.addBound_124 h₂.1 hu (mul_nonneg hg d.valuePos_57.le) V'
  rw [(h₁.valuationPrimesEqZero (d.top hz) h₂).2.2, add_zero] at this
  rw [← idealInclusionIdentity_2, d.mulIdentity_481 hu hg, d.mulIdentity_481 hu hg, d.mulIdentity_481 hu hg, ← add_div]
  exact div_le_div_of_nonneg_right this d.valuePos_57.le

theorem isIntegralToSubring (s : FamElimInrDepNilData dep → ℝ≥0) (β : ℝ) (l : ι) (hl : dep l = 1) (hu : (valuationSubringInProof.fin u).SubringLamCondition R)
    (hd : 0 < (valuationSubringInProof.fin u).depth R) (h2 : 2 * (valuationSubringInProof.fin u).depth R < τ l) (hg : 0 ≤ g) (hz : NatAbsMinCondition R τ z)
    (e : z l = coeffEqSupport u) (hs : ∀ b, s b = if FamElimInrDepNilData.submatrixIdentity b = l then 1 else 0) :
    d.ixImpl u g (d.val ⟨z, s, 0, β⟩) (d.val ⟨0, s, 0, β - g⟩) ≤ 0 := by
  refine div_nonpos_of_nonpos_of_nonneg (valueNonpos_5 (x := d.mvPolynomialEqAeval z s 0) (x' := d.mvPolynomialEqAeval 0 s 0) (β := β * d.s) hu
    (mul_nonneg hg d.valuePos_57.le) (d.vEqZero.finIdentity_2 z hz u l hl hu hd h2 e s hs)
    (d.T.idealInclusionEqT _).le ?_) d.valuePos_57.le
  rw [idealInclusionEqT, ← sub_mul]
  rfl

theorem finLeSum {κ : Type} [Fintype κ] (u : κ → ℕ → ℕ) (g : κ → ℝ) (ω : ι → ℝ≥0) (γ : ℝ) (U K : d.T.SubGtCarrier)
    (hu : ∀ f, (valuationSubringInProof.fin (u f)).SubringLamCondition R ∧ 0 ≤ g f) (hd : Pairwise fun f f' => (valuationSubringInProof.fin (u f)).LinearIndependentCondition_2 R (.fin (u f')))
    (hz : NatAbsMinCondition R τ z) (hω : ∀ l, ω l = τ l ∨ ω l = 0 ∧ z l = 0) (hU : U ∈ d.valuationPrimes z) (hK : K ∈ d.valuationPrimes 0)
    (lo : U ≤ d.val ⟨0, 0, fun β => ω (FamElimInrDepNilData.submatrixIdentity β), 0⟩) (hi : (U ⊔ K) ⊓ d.val ⟨0, 0, fun β => ω (FamElimInrDepNilData.submatrixIdentity β), γ⟩ ≤ K) :
    (∑ f, (valuationSubringInProof.fin (u f)).depth R * g f - γ) * rel U K ≤ ∑ f, d.ixImpl (u f) (g f) U K := by
  obtain ⟨V, rfl, hV⟩ := hU
  obtain ⟨V', rfl, hV'⟩ := hK
  have inv : d.mvPolynomialEqAeval z 0 (fun β => ω (FamElimInrDepNilData.submatrixIdentity β)) = d.mvPolynomialEqAeval 0 0 fun β => ω (FamElimInrDepNilData.submatrixIdentity β) := d.depIdentityEq_2 hz fun _ => .inl zero_le
  have e : (d.valuationInProof_2 z ⊞ d.mvPolynomialEqAeval 0 0 (fun β => ω (FamElimInrDepNilData.submatrixIdentity β)) : d.T.X) = d.valuationInProof_2 0 ⊞ d.mvPolynomialEqAeval 0 0 fun β => ω (FamElimInrDepNilData.submatrixIdentity β) := by
    rw [valuationInProof_2, valuationInProof_2, ← d.addIdentity_49 d.depthInProof_15, ← inv, ← d.addIdentity_49 hz]
    exact d.depIdentityEq_2 hz fun β => (hω (FamElimInrDepNilData.submatrixIdentity β)).imp (fun h => by simp [h]) And.right
  have hi₀ := d.logIdentity_10 d.depthInProof_15 (fun β => τ (FamElimInrDepNilData.submatrixIdentity β)) fun β => ω (FamElimInrDepNilData.submatrixIdentity β)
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

theorem evalIdentity_145 {x : submoduleInProof_6 (DepTightData dep (ι → uniformOnInProof))} (hx : x.ForAllDataInProof fun a => NatAbsMinCondition R τ a.y ∧ a.ElimInrCondition_2) :
    ∃ V, d.T.idealInclusion V = x.eval d.val ∧
      d.T.SubalgebraMatrixTendstoLamData V fun p => (x.map (DepTightData.map (residueFieldValuationSubring p.1 _))).eval (prodGt_2 (d.T.ζ p) (d.E p) (d.σ p)) := by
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

theorem ex : ∀ᶠ p in R.filterPrimes, X p.2 (d.T.A.res p.2) R.n (d.T.ζ p) (d.σ p ^ 2) ∧
    ResidueGeometry.IsUniformLocal fun ω α => d.E p α ω := by
  filter_upwards [d.S.exact, d.hat.1, d.factorialBound.eventually_gt_atTop 0] with p h₁ h₂ h₃
  rw [σ, Real.sq_sqrt (Real.sqrt_pos.1 h₃).le]
  exact ⟨h₁, h₂⟩

def depInProof_99 : MatrixDepTightData dep X R τ where
  𝔏 := d.T.SubGtCarrier
  val := d.val
  Tight := d.valuationPrimes
  ixImpl := d.ixImpl
  val_inv _ _ _ _ hy h := by simp only [val, d.depIdentityEq_2 hy fun β => .inl (h β)]
  corner := d.distBound_6
  valuationPrimesMembership := d.valuationPrimesMembership
  valuationPrimesMembership_2 := d.valuationPrimesMembership_2
  hTightMembership_2 _ hz := by
    rintro _ ⟨V, rfl, h⟩ _ ⟨V', rfl, h'⟩
    exact ⟨_, d.T.idealInclusionIdentity _ _, (h.valuationPrimesEqZero (d.top hz) h').1⟩
  hTightMembership _ hz := by
    rintro _ ⟨V, rfl, h⟩ _ ⟨V', rfl, h'⟩
    exact ⟨_, d.T.idealInclusionIdentity_2 _ _, (h.valuationPrimesEqZero (d.top hz) h').2.1⟩
  finBound_2 _ _ := d.finBound_2
  addBound_25 _ _ := d.addBound_25
  valuationPrimesLeAdd_2 _ _ _ := d.valuationPrimesLeAdd_2
  valuationPrimesLeAdd _ _ _ := d.valuationPrimesLeAdd
  con _ _ _ s β l hl hu hd h2 hg hz e hs := d.isIntegralToSubring s β l hl hu hd h2 hg hz e hs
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
end PairMemDomUpperData

theorem depTransLe (hF : DepMatrixCondition_2) (X : matrixInProof_7) : ArithmeticCondition_154 X := by
  intro h R ι _ _ dep τ hι hDepPos_3 hτ
  obtain ⟨l⟩ := hι
  have hn : 0 < R.n := (hDepPos_3 l).1.trans_le (hDepPos_3 l).2
  obtain ⟨S⟩ := h R hn
  obtain ⟨Z, hZImpl⟩ := hF R dep τ hn hDepPos_3 hτ
  have F := hZImpl (onePosLeRfl_2 S.toIndepCondition hn)
  obtain ⟨E, hE⟩ := UltrafilterFilterAtTopUniformOnData.zModLePow F.hElimGt.1 F.hElimGt.cardCompTendsto
  exact ⟨DataImpl.depInProof_99 ⟨S, hn, hτ, Z, F, E, hE⟩⟩

end PosMulAtTopSingleInductionTheory

theorem depDepIdentity_5 : PosMulAtTopSingleInductionTheory.DepMatrixCondition_2 := by
  intro R ι _ _ dep τ hn hDepPos_3 hτ
  have hd : ∀ l, dep l ≤ R.n := fun l => (hDepPos_3 l).2
  obtain ⟨Z, hZImpl⟩ := existsMatrixDep dep R hτ
  refine ⟨Z, fun {a b c} W => ?_⟩
  exact
    { hElimGt := hZImpl
      finrankIdentityDep_2 := fun y hy => finrankIdentityDep_2 hZImpl hy
      finrankIdentityGt_2 := fun y E hE => finrankIdentityGt_2 hE
      depIdentity_26 := fun y hy s s' t t' => depIdentity_26 hn hd hτ hZImpl hy s s' t t'
      depIdentity_24 := fun y hy ξ s t => depIdentity_24 hn hd hτ hZImpl hy ξ s t
      depIff_2 := fun y hy s t => depIff_2 hn hd hτ hZImpl hy
      depIdentity_20 := fun y hy s t h => depIdentity_20 hn hd hτ hZImpl hy h
      depIdentity_21 := fun y hy s t => depIdentity_21 hn hd hτ hZImpl hy s t
      depEqZero_5 := fun y hy s t => depEqZero_5 hn hd hτ hZImpl hy s t
      topDep := fun y hy 𝔭 hWeightedHomogeneousComponent hdpImpl => topDep hn hd hτ hZImpl hy hWeightedHomogeneousComponent hdpImpl
      depInProof_44 := fun y hy 𝔭 hWeightedHomogeneousComponent hdpImpl s s' t t' => depInProof_44 hn hd hZImpl hy hWeightedHomogeneousComponent hdpImpl s s' t t'
      finIdentity_2 := fun y hy u l hl hu hdu h2 e s hs => finIdentity_2 hn hd hτ hZImpl hy hl hu hdu h2 e hs
      infIdentity_2 := fun hs u hu hdu y hy => infIdentity_2 hn hd hτ hZImpl hs hu hdu hy }

theorem dataInProof_8 (X : matrixInProof_7) : ArithmeticCondition_154 X := PosMulAtTopSingleInductionTheory.depTransLe depDepIdentity_5 X

end Arithmetic.G
