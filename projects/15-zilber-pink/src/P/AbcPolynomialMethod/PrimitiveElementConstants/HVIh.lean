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
def ixImpl (u : ℕ → ℕ) (g : ℝ) (U U' : d.T.SubGtCarrier) : ℝ :=
    d.T.lengthInProof u (g * d.s) (d.T.matrixAckMembership U) (d.T.matrixAckMembership U') / d.s
def σ (p : ℕ × Nat.Primes) : ℝ := √(d.T.mvPolynomialIff p.1)

theorem valuePos_57 : 0 < d.s :=
  Real.sqrt_pos.2 d.T.hValuePos_7

include d in
theorem depthInProof_15 : IntegralIdentityLogCondition R τ 0 :=
  depthInProof_9 fun l => (d.hτ l).1

variable {y z : Pt uniformOnInProof} {u : ℕ → ℕ} {g : ℝ}

theorem top (hy : IntegralIdentityLogCondition R τ y) : d.T.valuationLePow_3.Top (P₀ R) (d.valuationInProof_2 y) :=
  topDep (W := onePosLeRfl_2 d.T d.hn) d.hn d.hτ d.hElimGt hy valuationSubringEqOne.1 valuationSubringEqOne.2

theorem depIdentityEq_2 (hy : IntegralIdentityLogCondition R τ y) {s t : FamElimInrDepNilData R.n → ℝ≥0} (h : ∀ β, s β ≤ t β ∨ y β.submatrixIdentity = 0) :
    d.mvPolynomialEqAeval y s t = d.mvPolynomialEqAeval 0 s t :=
  depIdentity_20 d.hn d.hτ d.hElimGt hy h

theorem addIdentity_49 (hy : IntegralIdentityLogCondition R τ y) (s s' t t' : FamElimInrDepNilData R.n → ℝ≥0) :
    d.mvPolynomialEqAeval y (s + s') (t + t') = d.mvPolynomialEqAeval y s t ⊞ d.mvPolynomialEqAeval y s' t' :=
  depIdentity_26 d.hn d.hτ d.hElimGt hy s s' t t'

theorem depIdentityEq (hy : IntegralIdentityLogCondition R τ y) (ξ : ℝ≥0) (s t : FamElimInrDepNilData R.n → ℝ≥0) :
    d.mvPolynomialEqAeval y (ξ • s) (ξ • t) = ξ • d.mvPolynomialEqAeval y s t :=
  depIdentity_24 d.hn d.hτ d.hElimGt hy ξ s t

theorem valuationIdentity_59 (hy : IntegralIdentityLogCondition R τ y) (s t : FamElimInrDepNilData R.n → ℝ≥0) :
    d.T.D (d.mvPolynomialEqAeval y s t) = matrixInProof (d.mvPolynomialEqAeval y s t) (d.valuationInProof_2 y) :=
  depIdentity_21 (W := onePosLeRfl_2 d.T d.hn) d.hn d.hτ d.hElimGt hy s t

theorem logIdentity_10 (hy : IntegralIdentityLogCondition R τ y) (s t : FamElimInrDepNilData R.n → ℝ≥0) : matrixInProof (d.mvPolynomialEqAeval y s 0) (d.mvPolynomialEqAeval y 0 t) = 0 :=
  depEqZero_5 d.hn d.hτ d.hElimGt hy s t

theorem mvPolynomialEqLam (hy : IntegralIdentityLogCondition R τ y) (t : FamElimInrDepNilData R.n → ℝ≥0) :
    d.T.valuationLePow_3.SubmoduleMatrixCondition_3 (P₀ R) (d.valuationInProof_2 y) (d.mvPolynomialEqAeval y 0 t) :=
  depInProof_44 (W := onePosLeRfl_2 d.T d.hn) d.hn d.hElimGt hy valuationSubringEqOne.1 (valuationSubringEqOne.2 ▸ one_pos) _ _ _ _

theorem finrankIdentityGt (hy : IntegralIdentityLogCondition R τ y) (s t : FamElimInrDepNilData R.n → ℝ≥0) :
    d.T.KillingFormToSubmoduleCondition (d.mvPolynomialEqAeval y s t) fun p => d.T.ζ p (finrankIdentity (finrankBound p.1 ((p.2 : ℕ) ^ R.n) y) (d.E p)) (wt s t) :=
  d.T.overIdentityUnfoldGt (fun α => ⟨_, (finrankIdentityDep_2 d.hElimGt hy).addGtLog α⟩) (finrankIdentityGt_2 d.hat) _

theorem mvPolynomialEqSubtype {x : DepTightData (Pt uniformOnInProof) R.n} (hy : IntegralIdentityLogCondition R τ x.y) (hx : x.ElimInrCondition_2) :
    Continuous fun c => ArithmeticProofFramework.val ((d.T.supIdentity (d.mvPolynomialEqAeval x.y x.s x.t)).step c) :=
  (d.finrankIdentityGt hy _ _).continuousGtSupIdentity ((depIff_2 d.hn d.hτ d.hElimGt hy).not.2 (not_and_or.2 hx)) <|
    (d.S.normal.and (finrankIdentityGt_2 d.hat).1).mono fun _ h => h.1 _ _ h.2

theorem valuationPrimesMembership (x : DepTightData (Pt uniformOnInProof) R.n) (hy : IntegralIdentityLogCondition R τ x.y) (hx : x.ElimInrCondition_2) :
    d.val x ∈ d.valuationPrimes x.y := by
  have e : d.T.indepCondition (d.mvPolynomialEqAeval x.y x.s x.t) (d.valuationInProof_2 x.y) = d.T.D _ := (d.top hy _).antisymm <|
    (d.valuationIdentity_59 hy _ _).trans_le (d.T.valuationLePow_3.matrixBound_9 _ _ _ IndepCondition.valuationSubringEqOne.1)
  obtain ⟨V, hV, h⟩ := d.T.finrankEqSpan _ (d.mvPolynomialEqSubtype hy hx).continuousAt (d.top hy) e
  exact ⟨V, hV, h _ (d.top hy) e⟩

theorem valuationPrimesIdentity (y : Pt ℤ) : d.valuationPrimes (fun l => (y l : uniformOnInProof)) = d.valuationPrimes 0 :=
  Set.ext fun _ => exists_congr fun _ => and_congr_right fun _ => d.T.valuationPrimesIff <|
    infIdentity_5 (W := onePosLeRfl_2 d.T d.hn) d.hn d.hτ d.hElimGt (IndepCondition.evalIff _)
      IndepCondition.valuationSubringEqOne.1 IndepCondition.valuationSubringEqOne.2 y

theorem distBound_6 (t : FamElimInrDepNilData R.n → ℝ≥0) (U : d.T.SubGtCarrier) 
    (h : ∀ β, U ≤ d.val ⟨0, 0, Pi.single β 1, 0⟩) :
    U ≤ d.val ⟨0, 0, t, 0⟩ := by
  let P := fun t => U ≤ (d.T.supIdentity (d.mvPolynomialEqAeval 0 0 t)).step 0
  have hz : P 0 := by
    have h0 : d.mvPolynomialEqAeval 0 0 0 = 0 := (depIff_2 d.hn d.hτ d.hElimGt d.depthInProof_15).2 ⟨rfl, rfl⟩
    show U ≤ _
    rw [h0, d.T.supIdentity_8.aevalIff, L2Filtration.stepEqBot]; simp
  have e : t = ∑ β, t β • Pi.single β 1 := by ext; simp [Pi.single_apply]
  show U ≤ (d.T.supIdentity (d.mvPolynomialEqAeval 0 0 t)).step (0 * d.s)
  rw [zero_mul, e]
  refine Finset.sum_induction _ P (fun a b ha hb => ?_) hz fun β _ => ?_
  · have := d.addIdentity_49 d.depthInProof_15 0 0 a b
    rw [add_zero] at this
    show U ≤ _
    rw [this, d.T.supIdentity_8.box, ← add_zero (0 : ℝ)]
    exact (le_inf ha hb).trans (L2Filtration.stepBoundInProof_6 _ _ _ _)
  rcases eq_or_ne (t β) 0 with h0 | h0
  · rwa [h0, zero_smul]
  have := d.depIdentityEq d.depthInProof_15 (t β) 0 (Pi.single β 1)
  rw [smul_zero] at this
  show U ≤ _
  rw [this, d.T.supIdentity_8.smul, L2Filtration.stepBoundInProof h0, zero_div]
  simpa [val] using h β

theorem mulIdentity_481 (hu : (valuationSubringInProof.fin u).SubringLamCondition R) (hg : 0 ≤ g) (V V' : d.T.subalgebraInProof_3) :
    d.ixImpl u g (d.T.idealInclusion V) (d.T.idealInclusion V') = d.T.lengthInProof u (g * d.s) V V' / d.s := by
  rw [ixImpl, d.T.keyFinBoundEq hu (mul_nonneg hg d.valuePos_57.le) (d.T.idealInclusionEqT _) (d.T.idealInclusionEqT _)]

theorem finBound_2 (U U' : d.T.SubGtCarrier) (hu : (valuationSubringInProof.fin u).SubringLamCondition R) (hg : 0 ≤ g) :
    d.ixImpl u g U U' ≤ (valuationSubringInProof.fin u).depth R * g * rel U U' := by
  have h := d.T.finBound hu (mul_nonneg hg d.valuePos_57.le) (d.T.matrixAckMembership U) (d.T.matrixAckMembership U')
  rw [d.T.idealInclusionEqT, d.T.idealInclusionEqT] at h
  rw [ixImpl, div_le_iff₀ d.valuePos_57]
  exact h.trans_eq (by ring)

theorem addBound_25 (U U' hGt_10 : d.T.SubGtCarrier) (hu : (valuationSubringInProof.fin u).SubringLamCondition R) (hg : 0 ≤ g) :
    d.ixImpl u g U hGt_10 ≤ d.ixImpl u g U U' + d.ixImpl u g U' hGt_10 := by
  rw [ixImpl, ixImpl, ixImpl, ← add_div]
  exact div_le_div_of_nonneg_right (d.T.tBound_2 hu (mul_nonneg hg d.valuePos_57.le) ..) d.valuePos_57.le

theorem valuationPrimesLeAdd_2 (U' : d.T.SubGtCarrier) (hu : (valuationSubringInProof.fin u).SubringLamCondition R) (hg : 0 ≤ g) (hz : IntegralIdentityLogCondition R τ z) :
    ∀ U₁ ∈ d.valuationPrimes z, ∀ U₂ ∈ d.valuationPrimes z,
      d.ixImpl u g (U₁ ⊔ U₂) U' ≤ d.ixImpl u g U₁ U' + d.ixImpl u g U₂ U' := by
  rintro _ ⟨V, rfl, h⟩ _ ⟨V', rfl, h'⟩
  rw [← d.T.idealInclusionEqT U', ← d.T.idealInclusionIdentity, d.mulIdentity_481 hu hg, d.mulIdentity_481 hu hg, d.mulIdentity_481 hu hg, ← add_div]
  refine div_le_div_of_nonneg_right ?_ d.valuePos_57.le
  simpa [(h.valuationPrimesEqZero (d.top hz) h').2.2] using h.1.addBound_115 h'.1 hu (mul_nonneg hg d.valuePos_57.le) _

theorem valuationPrimesLeAdd (U' : d.T.SubGtCarrier) (hu : (valuationSubringInProof.fin u).SubringLamCondition R) (hg : 0 ≤ g) (hz : IntegralIdentityLogCondition R τ z) :
    ∀ U₁ ∈ d.valuationPrimes z, ∀ U₂ ∈ d.valuationPrimes z,
      d.ixImpl u g U' (U₁ ⊓ U₂) ≤ d.ixImpl u g U' U₁ + d.ixImpl u g U' U₂ := by
  rintro _ ⟨V, rfl, h⟩ _ ⟨V', rfl, h'⟩
  rw [← d.T.idealInclusionEqT U', ← d.T.idealInclusionIdentity_2, d.mulIdentity_481 hu hg, d.mulIdentity_481 hu hg, d.mulIdentity_481 hu hg, ← add_div]
  refine div_le_div_of_nonneg_right ?_ d.valuePos_57.le
  simpa [(h.valuationPrimesEqZero (d.top hz) h').2.2] using h.1.addBound_124 h'.1 hu (mul_nonneg hg d.valuePos_57.le) _

theorem isIntegralToSubring (s : FamElimInrDepNilData R.n → ℝ≥0) (β : ℝ) (hu : (valuationSubringInProof.fin u).SubringLamCondition R) (hd : 0 < (valuationSubringInProof.fin u).depth R)
    (h2 : 2 * (valuationSubringInProof.fin u).depth R < τ 6) (hg : 0 ≤ g) (hz : IntegralIdentityLogCondition R τ z) (e : z 6 = coeffEqSupport u)
    (hs : ∀ b, s b = if FamElimInrDepNilData.submatrixIdentity b = 6 then 1 else 0) :
    d.ixImpl u g (d.val ⟨z, s, 0, β⟩) (d.val ⟨0, s, 0, β - g⟩) ≤ 0 :=
  div_nonpos_of_nonpos_of_nonneg (d.T.valueNonpos_5 hu (mul_nonneg hg d.valuePos_57.le)
    (finIdentity_2 (W := onePosLeRfl_2 d.T d.hn) d.hn d.hτ d.hElimGt hz hu hd h2 e hs) (d.T.idealInclusionEqT _).le
    (by rw [d.T.idealInclusionEqT, val, sub_mul]; rfl)) d.valuePos_57.le

theorem finLeSum {ι : Type} [Fintype ι] (u : ι → ℕ → ℕ) (g : ι → ℝ)
    (ω : Fin 7 → ℝ≥0) (γ : ℝ) (U K : d.T.SubGtCarrier)
    (hu : ∀ f, (valuationSubringInProof.fin (u f)).SubringLamCondition R ∧ 0 ≤ g f)
    (hd : Pairwise fun f f' => (valuationSubringInProof.fin (u f)).LinearIndependentCondition_2 R (.fin (u f')))
    (hz : IntegralIdentityLogCondition R τ z) (hω : ∀ l, ω l = τ l ∨ ω l = 0 ∧ z l = 0)
    (hU : U ∈ d.valuationPrimes z) (hK : K ∈ d.valuationPrimes 0)
    (lo : U ≤ d.val ⟨0, 0, fun β => ω β.submatrixIdentity, 0⟩)
    (hi : (U ⊔ K) ⊓ d.val ⟨0, 0, fun β => ω β.submatrixIdentity, γ⟩ ≤ K) :
    (∑ f, (valuationSubringInProof.fin (u f)).depth R * g f - γ) * rel U K ≤ ∑ f, d.ixImpl (u f) (g f) U K := by
  obtain ⟨⟨V, rfl, hV⟩, ⟨V', rfl, hV'⟩⟩ := And.intro hU hK
  have i : ∀ s t, (∀ β, s β ≤ t β ∨ z β.submatrixIdentity = 0) → d.mvPolynomialEqAeval z s t = d.mvPolynomialEqAeval 0 s t :=
    fun _ _ => d.depIdentityEq_2 hz
  have i0 := i 0 (fun β => ω β.submatrixIdentity) fun _ => .inl bot_le
  have := d.T.finLeSum (c₀ := 0 * d.s) (c₁ := γ * d.s) (g := fun f => g f * d.s)
    (d.top d.depthInProof_15) ((d.valuationIdentity_59 d.depthInProof_15 _ _).trans ((matrixIdentity_484 _ _).trans (d.logIdentity_10 d.depthInProof_15 _ _)))
    (d.logIdentity_10 d.depthInProof_15 _ _).ge (d.mvPolynomialEqLam d.depthInProof_15 _) (i0 ▸ d.mvPolynomialEqLam hz _)
    ((congrArg (d.valuationInProof_2 z ⊞ ·) i0).symm.trans ((d.addIdentity_49 hz _ 0 0 _).symm.trans ((i _ _ fun β => by
      simpa using (hω β.submatrixIdentity).imp (·.ge) (·.2)).trans (d.addIdentity_49 d.depthInProof_15 _ _ _ _))))
    hV hV' lo hi (fun f => ⟨(hu f).1, mul_nonneg (hu f).2 d.valuePos_57.le⟩) hd
  rw [Finset.sum_congr rfl fun f _ => d.mulIdentity_481 (hu f).1 (hu f).2 V V', ← Finset.sum_div,
    le_div_iff₀ d.valuePos_57]
  convert this using 1
  simp only [← mul_assoc, ← Finset.sum_mul]; ring

theorem tendstoGtLam_24 :
    Tendsto (fun p : ℕ × Nat.Primes => d.σ p / d.T.lam p.1) R.filterPrimes (𝓝 d.s) := by
  have := ((d.T.hTendstoGtLam.comp R.tendstoFilterPrimes).sqrt)
  refine this.congr fun p => ?_
  simp [σ, Real.sqrt_div', Real.sqrt_sq (Nat.cast_nonneg _)]

theorem evalIdentity_145 {x : submoduleInProof_6 (DepTightData (Pt uniformOnInProof) R.n)} (hx : x.ForAllDataInProof fun a => IntegralIdentityLogCondition R τ a.y ∧ a.ElimInrCondition_2) :
    ∃ V, d.T.idealInclusion V = x.eval d.val ∧
      d.T.SubalgebraMatrixTendstoLamData V fun p =>
        (x.map (DepTightData.map (finrankBound p.1 _))).eval (prodGt_2 (d.T.ζ p) (d.E p) (d.σ p)) := by
  induction x with
  | atom a =>
    obtain ⟨T, e, hT⟩ := d.valuationPrimesMembership a hx.1 hx.2
    exact ⟨T, e, (d.finrankIdentityGt hx.1 a.s a.t).stepGt_5 (d.mvPolynomialEqSubtype hx.1 hx.2).continuousAt hT.1 e
      ((d.tendstoGtLam_24.const_mul a.β).congr fun _ => (mul_div_assoc ..).symm)⟩
  | sup _ _ h₁ h₂ =>
    obtain ⟨⟨V, e, h⟩, V', e', h'⟩ := And.intro (h₁ hx.1) (h₂ hx.2)
    exact ⟨V ⊔ V', by rw [d.T.idealInclusionIdentity, e, e']; rfl, h.submoduleEqTop h'⟩
  | inf _ _ h₁ h₂ =>
    obtain ⟨⟨V, e, h⟩, V', e', h'⟩ := And.intro (h₁ hx.1) (h₂ hx.2)
    exact ⟨V ⊓ V', by rw [d.T.idealInclusionIdentity_2, e, e']; rfl, h.degreeOfLeN h'⟩

theorem tendstoGtLam_3 : Tendsto (fun p : ℕ × Nat.Primes => (d.T.lam p.1 : ℝ)) R.filterPrimes atTop :=
  tendsto_natCast_atTop_atTop.comp (d.T.tendstoGtLam_2.comp (R.tendstoFilterPrimes.mono_right R.hU))

theorem factorialBound : Tendsto d.σ R.filterPrimes atTop :=
  (d.tendstoGtLam_24.pos_mul_atTop (Real.sqrt_pos.2 d.T.hValuePos_7) d.tendstoGtLam_3).congr' <|
    (d.tendstoGtLam_3.eventually_gt_atTop 0).mono fun _ h => div_mul_cancel₀ _ h.ne'

theorem small (C : ℝ) : ∀ᶠ p in R.filterPrimes, (C * d.σ p) ^ 3 ≤ ((p.2 : ℕ) : ℝ) := by
  have hJImpl : ∀ᶠ p in R.filterPrimes, 1 ≤ R.J p.1 :=
    (R.hJImpl.comp (R.tendstoFilterPrimes.mono_right R.hU)).eventually_ge_atTop 1
  filter_upwards [d.tendstoGtLam_3.eventually_ge_atTop (max (|C| * (d.s + 1)) 1), hJImpl,
    R.aMembershipEventuallyMem.comap _,
    R.tendstoFilterPrimes.eventually (d.T.lamLeExp.filter_mono R.hU),
    d.tendstoGtLam_24.eventually (gt_mem_nhds (lt_add_one d.s))] with p h0 hJImpl hp hl hσ
  have l1 : 1 ≤ (d.T.lam p.1 : ℝ) := le_of_max_le_right h0
  have hSqrtNonnegIdentity_4 : 0 ≤ d.σ p := Real.sqrt_nonneg _
  have hs : d.σ p ≤ (d.s + 1) * d.T.lam p.1 := (div_le_iff₀ (by linarith)).1 hσ.le
  calc (C * d.σ p) ^ 3 ≤ (|C| * d.σ p) ^ 3 :=
        (le_abs_self _).trans_eq (by rw [abs_pow, abs_mul, abs_of_nonneg hSqrtNonnegIdentity_4])
    _ ≤ ((d.T.lam p.1 : ℝ) * d.T.lam p.1) ^ 3 :=
        pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) hSqrtNonnegIdentity_4)
        ((mul_le_mul_of_nonneg_left hs (abs_nonneg _)).trans (by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (le_of_max_le_left h0) (by positivity))) 3
    _ ≤ (d.T.lam p.1 : ℝ) ^ 20 := by
      rw [← pow_two, ← pow_mul]; exact pow_le_pow_right₀ l1 (by norm_num)
    _ ≤ (R.J p.1 ^ (20⁻¹ : ℝ)) ^ 20 := by rw [← one_div]; gcongr
    _ = R.J p.1 := Real.rpow_inv_natCast_pow (by linarith) (by norm_num)
    _ ≤ R.J p.1 ^ 10 := le_self_pow₀ hJImpl (by norm_num)
    _ ≤ _ := (R.primeLePow hp hJImpl).2.1

theorem ex :
    ∀ᶠ p in R.filterPrimes, X p.2 (d.T.A.res p.2) R.n (d.T.ζ p) (d.σ p ^ 2) ∧
      IsUniformLocal fun ω α => d.E p α ω := by
  filter_upwards [d.S.exact, d.hat.1,
    R.tendstoFilterPrimes.eventually (d.T.hTendstoGtLam.eventually (lt_mem_nhds d.T.hValuePos_7)),
    d.tendstoGtLam_3.eventually_gt_atTop 0] with p h e k l
  rw [σ, Real.sq_sqrt ((div_pos_iff_of_pos_right (by positivity)).1 k).le]
  exact ⟨h, e⟩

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

theorem dataProdIdentity {X : matrixInProof_7} (h : ∀ R : UltrafilterFilterAtTopUniformOnData, 0 < R.n → Nonempty (MatrixIndepConditionFilterPrimesData X R)) :
    TightCondition X := by
  intro R τ hn hτ
  have hτ' l : 0 < τ l ∧ τ l < 2 := ⟨(hτ l).1, (hτ l).2.1⟩
  obtain ⟨Z, hZImpl⟩ := existsMatrixDep R hτ'
  obtain ⟨E, hE⟩ := R.zModLePow hZImpl.1 hZImpl.cardCompTendsto
  exact ⟨(DataImpl.mk (h R hn).some hn hτ' Z hZImpl E hE).prodIdentity_5⟩

end ArithmeticProofFramework.PrimePowerModules
