module
public import P.BoxTileEstimates.RationalApproximation.FilterIndicator
public import P.GaloisPrimeEstimates.DigitExpansions.IsRatLeSqrt
public import P.GaloisPrimeEstimates.ScaleParameters.DistHS
public import P.ResidueGeometry.UnipotentAveraging.DistBound
public import P.Framework.PrimePowerFiltrations.EquivariantRules.BinEntropyLogCondition
public import P.Framework.PrimePowerFiltrations.GoodRuleTowers.RenamingSubgroup
public import P.GaussianGeometryEstimates.BoundedFiltrationIntegrals.IsRat
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.LowStepFtopDataMono
public import P.Framework.PointHyperplaneModels.ModelAxioms.DistLeMeasure
public import P.BoxTileEstimates.RationalApproximation.HcposSqrt

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.FullImpl.ExistsLeOfExpectLeExpectSumCommTheory
open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData}

private theorem distBound_15 {X : Type} [MetricSpace X] [RadialMetricAction X] (a b : X) : radius a ≤ radius b + dist a b := by
  unfold radius
  linarith [dist_triangle a b 0]

private theorem stepEqIcc (w : ZeroFreeHalfPlane.PairMemDomUpperData) (ω : TotalDegreeRegularCondition) {p u : w.A.M.F} {R R' B B' δ S : ℝ}
    (hp : IsRat w.d p R B) (hu : IsRat w.d u R' B') (hδ : 0 < δ) (hS : R + 2 * δ ≤ S) (hS' : R' + 2 * δ ≤ S) :
    ∃ v, IsRat w.d v (R + R' + 8 * δ) (B + B' + 2000 * S * (2 * S / δ)) ∧ dist v (p ⊞₂ u) ≤ 8 * δ ∧
      ω.EvalGtNcardCondition ((B + B' + 2000 * S * (2 * S / δ)) / (δ ^ 2 / (8 * S) * ω.Λ)) fun P =>
        dist (w.A.reduceFiltration P v) (w.A.reduceFiltration P p ⊞₂ w.A.reduceFiltration P u) ≤ 9 * δ := by
  have hm := subEqOne w.A
  have hR0Impl : 0 ≤ R := hp.range.sizeLePow hm
  have hS0 : 0 < S := by linarith
  obtain ⟨y', z', hy', hz', hfin, hrange, hD, hDepGtIdentity⟩ :=
    w.cardPos_3 (x := p) (x' := u) ⟨p, hp, (dist_self p).le⟩ ⟨u, hu, (dist_self u).le⟩ hδ hS hS'
  have subringIdentity_57 := L2Filtration.subLeDist_2 hm y' p
  have mulRightInProof := L2Filtration.subLeDist_2 hm z' u
  rw [hp.mean, sub_zero] at subringIdentity_57
  rw [hu.mean, sub_zero] at mulRightInProof
  have spanUniv_33 : |(y' ⊞₂ z').firstMoment| ≤ 4 * δ := by
    rw [L2Filtration.addIdentity]
    have := abs_add_le y'.firstMoment z'.firstMoment
    linarith
  have hc := MatrixTranslateIsSymmPhaseCases.distIdentity_7 (y' ⊞₂ z')
  have hbbImpl := RadialMetricAction.distBound y' z' p u
  refine ⟨(y' ⊞₂ z').shiftByNegFirstMoment, ?_, ?_, ?_⟩
  · refine (IsRat.isMaximalIffAlgebraMap w.bGt hfin hrange).mono ?_ hD
    linarith
  · linarith [dist_triangle (y' ⊞₂ z').shiftByNegFirstMoment (y' ⊞₂ z') (p ⊞₂ u)]
  · have hK : 0 < δ ^ 2 / (8 * S) := by positivity
    refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono ω (hDepGtIdentity ω _ hK) le_rfl ?_
    rintro P - ⟨h1, -⟩
    have hsq : 8 * S * (δ ^ 2 / (8 * S)) = δ ^ 2 := by field_simp
    rw [hsq] at h1
    have h1Impl : dist (w.A.reduceFiltration P (y' ⊞₂ z')) (w.A.reduceFiltration P y' ⊞₂ w.A.reduceFiltration P z') ≤ δ := by
      nlinarith [dist_nonneg (x := w.A.reduceFiltration P (y' ⊞₂ z')) (y := w.A.reduceFiltration P y' ⊞₂ w.A.reduceFiltration P z')]
    have r1 := distBound_3 P (y' ⊞₂ z').shiftByNegFirstMoment (y' ⊞₂ z')
    have r2 := distBound_3 P y' p
    have addBound := distBound_3 P z' u
    have zMod_4 := RadialMetricAction.distBound (w.A.reduceFiltration P y') (w.A.reduceFiltration P z') (w.A.reduceFiltration P p) (w.A.reduceFiltration P u)
    linarith [dist_triangle4 (w.A.reduceFiltration P (y' ⊞₂ z').shiftByNegFirstMoment) (w.A.reduceFiltration P (y' ⊞₂ z'))
      (w.A.reduceFiltration P y' ⊞₂ w.A.reduceFiltration P z') (w.A.reduceFiltration P p ⊞₂ w.A.reduceFiltration P u)]

private theorem isRatLeDist_9 (w : ZeroFreeHalfPlane.PairMemDomUpperData) (ω : TotalDegreeRegularCondition) {N : ℕ} {u : ℕ → w.A.M.F} {R δ S : ℝ}
    (hu : ∀ i < N, IsRat w.d (u i) R R) (hδ : 0 < δ) (hS : N * (R + 8 * δ) + R + 2 * δ ≤ S) :
    ∀ j ≤ N, ∃ p, IsRat w.d p (j * (R + 8 * δ)) (j * (R + 2000 * S * (2 * S / δ))) ∧
      dist p (ResidueGeometry.succBoxMem u j) ≤ j * (8 * δ) ∧
      ω.EvalGtNcardCondition (j * (N * (R + 2000 * S * (2 * S / δ)) / (δ ^ 2 / (8 * S) * ω.Λ))) fun P =>
        dist (w.A.reduceFiltration P p) (ResidueGeometry.succBoxMem (fun i => w.A.reduceFiltration P (u i)) j) ≤ j * (9 * δ) := by
  have hm := subEqOne w.A
  have hValueNonneg : 0 ≤ δ := hδ.le
  intro j
  induction j with
  | zero =>
    intro _
    refine ⟨0, ?_, ?_, ?_⟩
    · simpa using IsRat.aevalIff w.bGt
    · simp [ResidueGeometry.succBoxMem]
    · simpa [ResidueGeometry.succBoxMem] using
        TotalDegreeRegularCondition.arithmeticInProof_4 ω (Q := fun P => dist (w.A.reduceFiltration P 0) 0 ≤ 0) fun P _ => distNonpos P
  | succ j ih =>
    intro hj
    obtain ⟨p, hp, hd, hmo⟩ := ih (by omega)
    have hAddLeN : j < N := by omega
    have hR0Impl : 0 ≤ R := (hu j hAddLeN).range.sizeLePow hm
    have hAddIdentity_419 : ((j : ℕ) : ℝ) + 1 ≤ N := by exact_mod_cast hAddLeN
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have hS1 : j * (R + 8 * δ) + 2 * δ ≤ S := by nlinarith
    have hS2 : R + 2 * δ ≤ S := by nlinarith
    have hS0 : 0 < S := by linarith
    obtain ⟨v, hvImpl, hValuationPolynomial, hvm⟩ := stepEqIcc w ω hp (hu j hAddLeN) hδ hS1 hS2
    set H := R + 2000 * S * (2 * S / δ) with hH
    have hH0 : 0 ≤ H := by positivity
    have hMulEqLtOfLtOfLe : 0 < δ ^ 2 / (8 * S) * ω.Λ := mul_pos (by positivity) ω.hValuePos_5
    refine ⟨v, hvImpl.mono (by push_cast; nlinarith) (by push_cast; nlinarith), ?_, ?_⟩
    · have e : ResidueGeometry.succBoxMem u (j + 1) = ResidueGeometry.succBoxMem u j ⊞₂ u j := rfl
      rw [e]
      have := RadialMetricAction.distBound p (u j) (ResidueGeometry.succBoxMem u j) (u j)
      rw [dist_self] at this
      push_cast
      linarith [dist_triangle v (p ⊞₂ u j) (ResidueGeometry.succBoxMem u j ⊞₂ u j)]
    · have hsh : j * H + R + 2000 * S * (2 * S / δ) ≤ N * H := by nlinarith
      have hEDistinct : (j * H + R + 2000 * S * (2 * S / δ)) / (δ ^ 2 / (8 * S) * ω.Λ) ≤
          N * H / (δ ^ 2 / (8 * S) * ω.Λ) := div_le_div_of_nonneg_right hsh hMulEqLtOfLtOfLe.le
      refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono ω (TotalDegreeRegularCondition.EvalGtNcardCondition.depGt ω hmo hvm) (by push_cast; nlinarith) ?_
      rintro P - ⟨h1, h2⟩
      have e : ResidueGeometry.succBoxMem (fun i => w.A.reduceFiltration P (u i)) (j + 1)  =
          ResidueGeometry.succBoxMem (fun i => w.A.reduceFiltration P (u i)) j ⊞₂ w.A.reduceFiltration P (u j) := rfl
      rw [e]
      have := RadialMetricAction.distBound (w.A.reduceFiltration P p) (w.A.reduceFiltration P (u j)) (ResidueGeometry.succBoxMem (fun i => w.A.reduceFiltration P (u i)) j)
        (w.A.reduceFiltration P (u j))
      rw [dist_self] at this
      push_cast
      linarith [dist_triangle (w.A.reduceFiltration P v) (w.A.reduceFiltration P p ⊞₂ w.A.reduceFiltration P (u j))
        (ResidueGeometry.succBoxMem (fun i => w.A.reduceFiltration P (u i)) j ⊞₂ w.A.reduceFiltration P (u j))]

private theorem powGtRes (w : ZeroFreeHalfPlane.PairMemDomUpperData) (ω : TotalDegreeRegularCondition) {N : ℕ} (hN : 0 < N) {u : ℕ → w.A.M.F} {R δ S : ℝ}
    (hu : ∀ i < N, IsRat w.d (u i) R R) (hδ : 0 < δ) (hS : N * (R + 8 * δ) + R + 2 * δ ≤ S) :
    ω.EvalGtNcardCondition (N * (N * (R + 2000 * S * (2 * S / δ)) / (δ ^ 2 / (8 * S) * ω.Λ))) fun P =>
      radius (spanToList (fun i => w.A.reduceFiltration P (u i)) N) ≤ radius (spanToList u N) + 17 * δ := by
  obtain ⟨p, -, hpd, hpmImpl⟩ := isRatLeDist_9 w ω hu hδ hS N le_rfl
  refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono ω hpmImpl le_rfl ?_
  rintro P - h
  have hLogBound : (0 : ℝ) < N := by exact_mod_cast hN
  have e1 : radius (spanToList (fun i => w.A.reduceFiltration P (u i)) N) =
      (N : ℝ)⁻¹ * radius (ResidueGeometry.succBoxMem (fun i => w.A.reduceFiltration P (u i)) N) := by
    unfold spanToList; rw [valuationIdentity_3]; simp
  have e2 : radius (spanToList u N) = (N : ℝ)⁻¹ * radius (ResidueGeometry.succBoxMem u N) := by
    unfold spanToList; rw [valuationIdentity_3]; simp
  have a1 := distBound_15 (ResidueGeometry.succBoxMem (fun i => w.A.reduceFiltration P (u i)) N) (w.A.reduceFiltration P p)
  have a2 := distBound_15 p (ResidueGeometry.succBoxMem u N)
  rw [(resIdentity_2 P p).2] at a1
  rw [dist_comm] at a1
  have hb : radius (ResidueGeometry.succBoxMem (fun i => w.A.reduceFiltration P (u i)) N) ≤ radius (ResidueGeometry.succBoxMem u N) + N * (17 * δ) := by
    linarith
  rw [e1, e2]
  have := mul_le_mul_of_nonneg_left hb (inv_nonneg.2 hLogBound.le)
  rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hLogBound.ne', one_mul] at this
  exact this

private theorem integralEqSum (w : ZeroFreeHalfPlane.PairMemDomUpperData) (ω : TotalDegreeRegularCondition) {v : w.A.M.F} {R B : ℝ} (hvImpl : IsRat w.d v R B)
    {N : ℕ} (hN : 0 < N) {σ ε : ℝ} (hσ : 0 < σ) (hε : 0 < ε) :
    ∃ u : ℕ → w.A.M.F, (∀ i < N, IsRat w.d (u i) R B) ∧ dist (spanToList u N) (polynomialIff v) ≤ ε + 2 * R / Real.sqrt N ∧
      ω.EvalGtNcardCondition σ fun P => dist (spanToList (fun i => w.A.reduceFiltration P (u i)) N) (polynomialIff (w.A.reduceFiltration P v)) ≤
        ε + 2 * R / Real.sqrt (N * σ) := by
  classical
  have key : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a ^ 2 ≤ b ^ 2 → a ≤ b := fun a b ha hb h => by nlinarith
  set Z : MixedSampleSpace → ℕ := fun _ => 0 with hZIdentity
  have hZImpl : Loc Z := ⟨∅, by intro x y _; rfl⟩
  have hValuationLeOne : radius v ≤ R := (hvImpl.range.filterLeB (subEqOne _)).1
  have hR0Impl : 0 ≤ R := hvImpl.range.sizeLePow (subEqOne _)
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hε2 : 0 < ε / 2 := by positivity
  obtain ⟨I, hI₀, hIP⟩ := ((Lift.distBound_27 hZImpl v hε2).and
    ((Filter.eventually_all_finset ω.S).2 fun P _ => Lift.distBound_27 hZImpl (w.A.reduceFiltration P v) hε2)).exists
  have : Finite (Lift.subgroupInProof_23 Z I) := Lift.subgroupInProof_26 Z I
  let : Fintype (Lift.subgroupInProof_23 Z I) := Fintype.ofFinite _
  let f₀ : (Fin N → Lift.subgroupInProof_23 Z I) → ℝ := fun θ =>
    dist (ResidueGeometry.spanToList (Lift.liftInProof_7 θ v) N) (Lift.projInProof (Lift.subgroupInProof_23 Z I) v) ^ 2
  let f : Nat.Primes → (Fin N → Lift.subgroupInProof_23 Z I) → ℝ := fun P θ =>
    dist (ResidueGeometry.spanToList (Lift.liftInProof_7 θ (w.A.reduceFiltration P v)) N) (Lift.projInProof (Lift.subgroupInProof_23 Z I) (w.A.reduceFiltration P v)) ^ 2
  have e₀ : (𝔼 θ, f₀ θ) ≤ R ^ 2 / N := Lift.distLePow _ hValuationLeOne hN
  have ePImpl : ∀ P, (𝔼 θ, f P θ) ≤ R ^ 2 / N := fun P =>
    Lift.distLePow _ (by rw [(resIdentity_2 P v).2]; exact hValuationLeOne) hN
  have hE : (𝔼 θ, (f₀ θ + ∑ P ∈ ω.S, ω.w P * f P θ)) ≤ 2 * (R ^ 2 / N) := by
    rw [Finset.expect_add_distrib, Finset.expect_sum_comm]
    have h : ∑ P ∈ ω.S, (𝔼 θ, ω.w P * f P θ) ≤ ∑ P ∈ ω.S, ω.w P * (R ^ 2 / N) := by
      refine Finset.sum_le_sum fun P _ => ?_
      rw [← Finset.mul_expect]
      exact mul_le_mul_of_nonneg_left (ePImpl P) (ω.nonneg P)
    rw [← Finset.sum_mul, ω.expLeAdd, one_mul] at h
    linarith
  obtain ⟨θ, -, hθ⟩ := Finset.exists_le_of_expect_le Finset.univ_nonempty hE
  have hf₀ : f₀ θ ≤ 2 * (R ^ 2 / N) :=
    le_trans (le_add_of_nonneg_right (Finset.sum_nonneg fun P _ => mul_nonneg (ω.nonneg P) (sq_nonneg _))) hθ
  have hfP : ∑ P ∈ ω.S, ω.w P * f P θ ≤ 2 * (R ^ 2 / N) := le_trans (le_add_of_nonneg_left (sq_nonneg _)) hθ
  have commuteInProof_56 : 0 ≤ R ^ 2 / N := by positivity
  have hu : ∀ i < N, IsRat w.d (Lift.liftInProof_7 θ v i) R B := fun i hi => by
    unfold Lift.liftInProof_7
    simp only [hi, ↓reduceDIte]
    exact hvImpl.g w.bGt _
  have hpr : ∀ u : w.A.M.F, projFixedByStabilizer Z u = polynomialIff u := fun u => polynomialIffIdentity_2 0 u
  have hpr' : ∀ P : Nat.Primes, ∀ u : (w.A.res P).M.F, projFixedByStabilizer Z u = polynomialIff u := fun P u => polynomialIffIdentity_2 0 u
  refine ⟨Lift.liftInProof_7 θ v, hu, ?_, ?_⟩
  · have hsq : (2 * R / Real.sqrt N) ^ 2 = 4 * (R ^ 2 / N) := by rw [div_pow, Real.sq_sqrt hNpos.le]; ring
    have h₁ : dist (ResidueGeometry.spanToList (Lift.liftInProof_7 θ v) N) (Lift.projInProof (Lift.subgroupInProof_23 Z I) v) ≤ 2 * R / Real.sqrt N :=
      key _ _ dist_nonneg (div_nonneg (by linarith) (Real.sqrt_nonneg _)) (by rw [hsq]; show f₀ θ ≤ _; linarith)
    have h₂ := hI₀
    rw [hpr] at h₂
    linarith [dist_triangle (ResidueGeometry.spanToList (Lift.liftInProof_7 θ v) N) (Lift.projInProof (Lift.subgroupInProof_23 Z I) v) (polynomialIff v)]
  · set t : ℝ := 2 * (R ^ 2 / N) / σ + (ε / 2) ^ 2 with adicAbvAddLeMax_2
    have hPowEqDivNonneg_2 : 0 ≤ 2 * (R ^ 2 / N) / σ := div_nonneg (by positivity) hσ.le
    have ht : 0 < t := add_pos_of_nonneg_of_pos hPowEqDivNonneg_2 (by positivity)
    have hMk := unfoldLeDivIffLe ω (f := fun P => f P θ) (fun P => sq_nonneg _) ht hfP
    have onePoint_32 : 2 * (R ^ 2 / N) / t ≤ σ := by
      rw [div_le_iff₀ ht, adicAbvAddLeMax_2, mul_add, mul_comm σ (2 * (R ^ 2 / N) / σ), div_mul_cancel₀ _ hσ.ne']
      have : 0 ≤ (ε / 2) ^ 2 * σ := by positivity
      linarith
    refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono ω hMk onePoint_32 fun P hP hQ => ?_
    have e : (fun i => w.A.reduceFiltration P (Lift.liftInProof_7 θ v i)) = Lift.liftInProof_7 θ (w.A.reduceFiltration P v) :=
      funext fun i => Lift.unfoldExactsEq P θ v i
    rw [e]
    have hMulEqMulNonneg_5 : 0 ≤ (N : ℝ) * σ := mul_nonneg hNpos.le hσ.le
    have hx : (2 * R / Real.sqrt (N * σ)) ^ 2 = 4 * (R ^ 2 / N) / σ := by
      rw [div_pow, Real.sq_sqrt hMulEqMulNonneg_5]; ring
    have hx0 : 0 ≤ 2 * R / Real.sqrt (N * σ) := div_nonneg (by linarith) (Real.sqrt_nonneg _)
    have h₄ : dist (ResidueGeometry.spanToList (Lift.liftInProof_7 θ (w.A.reduceFiltration P v)) N)
        (Lift.projInProof (Lift.subgroupInProof_23 Z I) (w.A.reduceFiltration P v)) ≤ 2 * R / Real.sqrt (N * σ) + ε / 2 := by
      refine key _ _ dist_nonneg (by positivity) ?_
      have h₅ : f P θ ≤ t := hQ
      have : 4 * (R ^ 2 / N) / σ = 2 * (2 * (R ^ 2 / N) / σ) := by ring
      nlinarith [mul_nonneg hx0 hε2.le]
    have h₆ := hIP P hP
    rw [hpr' P] at h₆
    linarith [dist_triangle (ResidueGeometry.spanToList (Lift.liftInProof_7 θ (w.A.reduceFiltration P v)) N)
      (Lift.projInProof (Lift.subgroupInProof_23 Z I) (w.A.reduceFiltration P v)) (polynomialIff (w.A.reduceFiltration P v))]

theorem polynomialIffGt (hT : ResidueFamilyEstimates.TendstoNhdsCondition sc) (hΛ : (sc.G * sc.T) ^ 280 ≤ sc.ω.Λ) {Γ : Type} [Fintype Γ] {X : MixedSampleSpace → Γ} (hX : IsUniformLocal X) {x : w.A.M.F}
    (hx0 : x.firstMoment = 0) (hAddLeX : IsFixedByStabilizer X x) {o : ℝ} (ho : o ≤ sc.T ^ (-(1 / 2 : ℝ))) (hxR : w.IsHomogeneousSubalgebraCondition x sc.G sc.G o) :
    sc.ω.EvalGtNcardCondition (ResidueFamilyEstimates.oneInProof sc 1) fun P => radius (polynomialIff (w.A.reduceFiltration P x)) ≤ 4 * o + ResidueFamilyEstimates.oneInProof sc 1 := by
  obtain ⟨y, hy, hyx⟩ := hxR
  obtain ⟨hδ, hN, hsh, hsmImpl⟩ := ArtinLSeries.DivLeDivIffDistTriangleTheory.sqrtInProof_15 hT
  set ε := ResidueFamilyEstimates.oneInProof sc 1 with hDerivativeIdentity_5
  set δ := ε / 100 with hMulEqLeMulOfOneLeRight
  set N := ⌈sc.G ^ 2 * sc.T ^ 2⌉₊ with hNdImpl
  set S := N * (sc.G + 8 * δ) + sc.G + 2 * δ with hSd
  have hε0 : 0 < ε / 2 := by linarith
  have hONonneg_2 : 0 ≤ o := dist_nonneg.trans hyx
  have hPowerSeriesDistinct_3 : radius (polynomialIff x) ≤ 0 := by
    have := MatrixTranslateIsSymmPhaseCases.distBound_16 x
    rw [hx0, abs_zero] at this
    exact this
  have hy0 : radius (polynomialIff y) ≤ o := by
    have := ShareDistSmulTheory.distBound_16 y x
    linarith
  obtain ⟨u, hu, hud, hum⟩ := integralEqSum w sc.ω hy hN hε0 hδ
  have hred := powGtRes w sc.ω hN hu hδ le_rfl
  refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono sc.ω (TotalDegreeRegularCondition.EvalGtNcardCondition.depGt sc.ω hum hred) hsh ?_
  rintro P - ⟨h1, h2⟩
  have a1 := ShareDistSmulTheory.distBound_16 (w.A.reduceFiltration P x) (w.A.reduceFiltration P y)
  have a2 := distBound_3 P x y
  have a3 := distBound_15 (polynomialIff (w.A.reduceFiltration P y)) (spanToList (fun i => w.A.reduceFiltration P (u i)) N)
  have a4Impl := distBound_15 (spanToList u N) (polynomialIff y)
  rw [dist_comm] at a3
  rw [dist_comm y x] at hyx
  linarith

end ArtinLSeries.FullImpl.ExistsLeOfExpectLeExpectSumCommTheory
