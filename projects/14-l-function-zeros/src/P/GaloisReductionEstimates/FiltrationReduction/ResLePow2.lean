module
public import P.GaloisReductionEstimates.FiltrationReduction.TopEqPolynomialIdentity
public import P.GaloisReductionEstimates.FiltrationReduction.ErrToF
public import P.GaloisReductionEstimates.FiltrationReduction.OnePointLeMax
public import P.GaloisReductionEstimates.FiltrationReduction.MonotoneGt
public import P.GaloisReductionEstimates.FiltrationReduction.RangeIoiLeDivisorsImage
public import P.Framework.PrimePowerFiltrations.EquivariantRules.DisjointBound
public import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace ArtinLSeries.ResidueInvariance
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction BinaryForms ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {w : PairMemDomUpperData L} {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} {c : ℕ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀]
  [Fintype σ₁] [DecidableEq σ₁] {carrierInProof_13 carrierInProof_14 : Type} [Fintype carrierInProof_13] [DecidableEq carrierInProof_13] [Fintype carrierInProof_14] [DecidableEq carrierInProof_14]
  {N : ℕ} [NeZero N] {AlgebraicNumbersImpl : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (AlgebraicNumbersImpl γ)]
  {divisorsImage : NeZeroAlgebraicNumbersNoneData w sc g c σ₀ σ₁ carrierInProof_13 carrierInProof_14 N AlgebraicNumbersImpl} {F : Finset (𝓞 L)} {cp : ExtSpecSubgroupEquivToExtData w.toExt} {p : valuationSubringInProof L}

private theorem logLePow_93 {T x : ℝ} (hT : 100 ≤ T) (hx0 : 0 ≤ x) (hx : x ≤ T ^ 62) :
    Real.log (1 + x) ≤ T ^ 2 := by
  have coefficientNormInProof : (1 : ℝ) ≤ T := by linarith
  have hT0Impl : (0 : ℝ) < T := by linarith
  have h1 : 1 + x ≤ T ^ 63 := by
    have : (1 : ℝ) ≤ T ^ 62 := one_le_pow₀ coefficientNormInProof
    have h2 : T ^ 63 = T * T ^ 62 := by ring
    nlinarith
  have h3 : Real.log (1 + x) ≤ Real.log (T ^ 63) := Real.log_le_log (by linarith) h1
  rw [Real.log_pow] at h3
  have h4 : Real.log T ≤ T - 1 := Real.log_le_sub_one_of_pos hT0Impl
  push_cast at h3
  nlinarith

private theorem addLePow_132 {T β e : ℝ} (hT : 100 ≤ T) (he0 : 0 ≤ e) (he : e ≤ β ^ 2 * T ^ 30) :
    (1 + T) * ((5 + 3 * T) * e) ≤ β ^ 2 * T ^ 40 := by
  have hT0Impl : (0 : ℝ) ≤ T := by linarith
  have h1 : (1 + T) * (5 + 3 * T) ≤ T ^ 10 := by
    have h8Impl : (100 : ℝ) ^ 8 ≤ T ^ 8 := pow_le_pow_left₀ (by norm_num) hT 8
    have : T ^ 10 = T ^ 8 * T ^ 2 := by ring
    nlinarith
  have hβ : 0 ≤ β ^ 2 * T ^ 30 := by positivity
  calc (1 + T) * ((5 + 3 * T) * e) = ((1 + T) * (5 + 3 * T)) * e := by ring
    _ ≤ T ^ 10 * (β ^ 2 * T ^ 30) := mul_le_mul h1 he he0 (by positivity)
    _ = β ^ 2 * T ^ 40 := by ring

private theorem resIdentity_46 (MonotoneCharZeroCondition : NeZeroAlgebraicNumbersDivisorsData divisorsImage F) (hc : 1000 ≤ c) (hAddLeFoldl : w.RpowNonnegCondition c sc g) (S : LamDenseIsDenseLamData w.toSubmoduleMaskElimMaskData cp p)
    {C : Type} [Fintype C] [Nonempty C] (hC : (Fintype.card C : ℝ) ≤ sc.T) (ul : C → 𝓞 L)
    (hul : Function.Injective fun v => p.1.ι (divisorsImage.τ • ul v)) (hDivisorsImageDistinct : ∀ v v', divisorsImage.τ • ul v ≠ ((MonotoneCharZeroCondition.cN v' : ℤ) : 𝓞 L))
    (numberFieldHouse_4 : ∀ v, NumberField.house (ul v : L) ≤ sc.T ^ 62)
    (hInrGt_2 : ∀ v, eventProbability (fun o => w.submoduleInProof_5 1 (w.submoduleSubfieldZMod 1 divisorsImage.X (fun o => ul v * w.submoduleInProof_5 1 (divisorsImage.U (.inr divisorsImage.j)) o)) o ≠
      w.submoduleInProof_5 1 divisorsImage.X o + ul v * w.submoduleInProof_5 1 (divisorsImage.U (.inr divisorsImage.j)) o) ≤ (sc.T ^ 901)⁻¹)
    {lo hi : ℝ} (hLoBound_3 : g.β ≤ lo) (hlh : lo ≤ hi) (hhi : hi ≤ g.β * sc.T ^ 2) (hIcoInclusion : divisorsImage.AddMonoidAlgebraCondition lo hi)
    (infinitePlaceInProof_41 : hi / lo ≤ (Fintype.card C : ℝ) * (1 - 1 / sc.T)) :
    ∃ (T₀ imageInProof_22 F₁ : w.W.M.F) (F₂ : C → w.W.M.F) (y : w.W.M.F) (x : C → w.W.M.F) (α₁ α₂ b : ℝ),
      S.res.resInProof T₀ ⊞₂ S.res.resInProof imageInProof_22 = 0 ∧
      (∀ v, S.res.resInProof F₁ ⊞₂ S.res.resInProof (F₂ v) = S.res.resInProof T₀) ∧
      IsIntegerStepWithin y (matrixInProof_92 sc g) ∧ (∀ v, IsIntegerStepWithin (x v) (matrixInProof_92 sc g)) ∧
      dist y (hi.toNNReal • F₁) ≤ 3 ∧ (∀ v, dist (x v) (lo.toNNReal • F₂ v) ≤ 3) ∧
      α₁ ≤ MonotoneCharZeroCondition.D.saturatedFiltration.matrixLimUnder (toZeroMatrix OnePoint.infty) y (matrixInProof_92 sc g) - MonotoneCharZeroCondition.D.saturatedFiltration.ringHomEqSupport ∧
      (∀ v, α₂ ≤ MonotoneCharZeroCondition.D.saturatedFiltration.matrixLimUnder (toF !![(1 : 𝓞 L), -(divisorsImage.τ • ul v); 0, 1]) (x v) (matrixInProof_92 sc g)) ∧
      -b ≤ ∑ w', conePairing (MonotoneCharZeroCondition.D.z w') imageInProof_22 ∧
      hi * b - α₁ - hi / lo * α₂ + (1 + hi / lo) * 3 * (MonotoneCharZeroCondition.err / 3) ≤ (5 + 3 * sc.T) * MonotoneCharZeroCondition.err := by
  classical
  have hT : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith only [hT]
  have hT0Impl : (0 : ℝ) < sc.T := by linarith only [hT]
  obtain ⟨-, -, hPowBound_72, -⟩ := hAddLeFoldl.1.2
  have hAddBound_15 : 1 ≤ g.β := le_trans (one_le_pow₀ coefficientNormInProof) hPowBound_72
  have filterInProof_54 : (0 : ℝ) < g.β := by linarith
  have hOneLeLo : 1 ≤ lo := le_trans hAddBound_15 hLoBound_3
  have hLoNonneg_2 : 0 < lo := by linarith
  have hLeTransIdentity_25 : 1 ≤ hi := le_trans hOneLeLo hlh
  have hLogEqBy_2 : lo ≤ g.β * sc.T ^ 2 := le_trans hlh hhi
  have hErrBound := MonotoneCharZeroCondition.valueNonneg_13
  obtain ⟨hX, hIndepIffDivisorsImage, -⟩ := indepIff.1 divisorsImage.valuationIdentity_2
  obtain ⟨-, hOfComplex_6, -⟩ := indepIff.1 hIndepIffDivisorsImage
  have hPullEqCover : IsDeterminedBy (w.submoduleInProof_5 1 (divisorsImage.U (.inr divisorsImage.j))) divisorsImage.T₁ := fun o o' h => by
    simp only [PairMemDomUpperData.submoduleInProof_5]; rw [divisorsImage.inrInProof_3 divisorsImage.j o o' h]
  obtain ⟨evalFinrankIdentity, hNatDegreeLeN_3, hMulLeT_2, uniformPoints_4⟩ := topEqPolynomialIdentity w S divisorsImage.X divisorsImage.T₀ divisorsImage.T₁ divisorsImage.valuationIdentity_2 divisorsImage.hAlgebraicNumbersLeCard.2 divisorsImage.hCardLeExp divisorsImage.hCardLeExp_2
    (w.submoduleInProof_5 1 (divisorsImage.U (.inr divisorsImage.j))) hPullEqCover
  have hexpImpl : Real.exp sc.T ≤ Real.exp (2 * sc.T) := Real.exp_le_exp.2 (by linarith)
  let f : carrierInProof_14 → 𝓞 L := fun t => if h : ∃ o, divisorsImage.T₁ o = t then w.submoduleInProof_5 1 (divisorsImage.U (.inr divisorsImage.j)) h.choose else 0
  have hf : ∀ o, f (divisorsImage.T₁ o) = w.submoduleInProof_5 1 (divisorsImage.U (.inr divisorsImage.j)) o := by
    intro o
    have h : ∃ o', divisorsImage.T₁ o' = divisorsImage.T₁ o := ⟨o, rfl⟩
    simp only [f, h, dite_true]
    exact hPullEqCover _ _ h.choose_spec
  have hκ₁ : eventProbability (fun o => f (divisorsImage.T₁ o) ≠ divisorsImage.V (some (.inr divisorsImage.j)) o) ≤ (sc.T ^ 901)⁻¹ := by
    rw [AbsSubLeExpectEqSumDivCardTheory.valueEqZero_28 (fun o h => h (hf o))]
    positivity
  set A₁ : Finset (σ₀ ⊕ σ₁) := (Finset.univ.erase divisorsImage.j).map Function.Embedding.inr with hA₁
  set A₂ : Finset (σ₀ ⊕ σ₁) := Finset.univ.map Function.Embedding.inl with hA₂
  have hInrIdentity_25 : Sum.inr divisorsImage.j ∉ A₁ := by simp [hA₁]
  have hInrIdentity_24 : Sum.inr divisorsImage.j ∉ A₂ := by simp [hA₂]
  have hDivisorsImageEqBy : ∀ γ ∈ A₁, IsDeterminedBy (divisorsImage.U γ) divisorsImage.T₁ := by
    intro γ hγ
    simp only [hA₁, Finset.mem_map, Function.Embedding.inr_apply] at hγ
    obtain ⟨b', -, rfl⟩ := hγ
    exact divisorsImage.inrInProof_3 b'
  obtain ⟨y, hyI, distInProof_13, hyc⟩ := MonotoneCharZeroCondition.hTLePow hi hLeTransIdentity_25 hhi carrierInProof_14 (divisorsImage.hCardLeExp_2.trans hexpImpl) divisorsImage.T₁ hOfComplex_6 f hκ₁ A₁ hInrIdentity_25 hDivisorsImageEqBy
  let submoduleZMod_13 : C → MixedSampleSpace → expIdentity w.D N × carrierInProof_13 := fun v o =>
    (w.submoduleSubfieldZMod 1 divisorsImage.X (fun o => ul v * w.submoduleInProof_5 1 (divisorsImage.U (.inr divisorsImage.j)) o) o, divisorsImage.T₀ o)
  have hcard : (Fintype.card (expIdentity w.D N × carrierInProof_13) : ℝ) ≤ Real.exp (2 * sc.T) := by
    rw [Fintype.card_prod, Fintype.card_fun, ZMod.card]
    push_cast
    have inlInr : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
    have hNdImpl : (N : ℝ) ^ Fintype.card w.D ≤ Real.exp sc.T := by
      rw [← Real.exp_log (pow_pos inlInr _), Real.log_pow]
      exact Real.exp_le_exp.2 divisorsImage.hAlgebraicNumbersLeCard.2
    rw [show 2 * sc.T = sc.T + sc.T by ring, Real.exp_add]
    exact mul_le_mul hNdImpl divisorsImage.hCardLeExp (by positivity) (Real.exp_pos _).le
  have hSphereMembership : ∀ v, ∃ nodeInProof : w.W.M.F, IsIntegerStepWithin nodeInProof (matrixInProof_92 sc g) ∧
      dist nodeInProof (lo.toNNReal • entropyFiltration w.W (submoduleZMod_13 v)) ≤ 3 ∧
      MonotoneCharZeroCondition.k * divisorsImage.singleIdentityLeD lo A₂ - 2 * MonotoneCharZeroCondition.err ≤
        MonotoneCharZeroCondition.D.saturatedFiltration.matrixLimUnder (toF (matrixInProof_31 (divisorsImage.τ • ul v))) nodeInProof (matrixInProof_92 sc g) := by
    intro v
    have hZu : IsUniformLocal (submoduleZMod_13 v) := ((uniformPoints_4 (ul v)).1)
    have differentiableOnEqExp : Real.log (1 + NumberField.house (ul v : L)) ≤ sc.T ^ 2 :=
      logLePow_93 hT (NumberField.house_nonneg _) (numberFieldHouse_4 v)
    have hκ₂ : eventProbability (fun o => (fun z : expIdentity w.D N × carrierInProof_13 => lieLeNorm (w.linearIndependentMemSubmodule 1) z.1) (submoduleZMod_13 v o) ≠
        divisorsImage.V none o + ul v * divisorsImage.V (some (.inr divisorsImage.j)) o) ≤ (sc.T ^ 901)⁻¹ := hInrGt_2 v
    have hDivisorsImageEqBy_2 : ∀ γ ∈ A₂, IsDeterminedBy (divisorsImage.U γ) (submoduleZMod_13 v) := by
      intro γ hγ
      simp only [hA₂, Finset.mem_map, Function.Embedding.inl_apply] at hγ
      obtain ⟨a', -, rfl⟩ := hγ
      intro o o' h
      exact divisorsImage.inlInProof_10 a' o o' (congrArg Prod.snd h)
    exact MonotoneCharZeroCondition.hLogLePow_2 (ul v) (fun v' => hDivisorsImageDistinct v v') differentiableOnEqExp lo hOneLeLo hLogEqBy_2 (expIdentity w.D N × carrierInProof_13) hcard (submoduleZMod_13 v) hZu
      (fun z : expIdentity w.D N × carrierInProof_13 => lieLeNorm (w.linearIndependentMemSubmodule 1) z.1) hκ₂ A₂
      hInrIdentity_24 hDivisorsImageEqBy_2
  choose x hxI hxd hxc using hSphereMembership
  have hneg := MonotoneCharZeroCondition.neg evalFinrankIdentity hNatDegreeLeN_3
  have hENNRealGt := InrApplyIntegrableOnIocTheory.rangeIoiLeDivisorsImage divisorsImage (lt_of_lt_of_le filterInProof_54 divisorsImage.hMatrixBound_3) hLoNonneg_2 hlh hIcoInclusion
  have torsionPoints := MonotoneCharZeroCondition.curBound
  have kInProof : 0 ≤ hi / lo := div_nonneg (by linarith) hLoNonneg_2.le
  have realInProof_71 : hi / lo ≤ sc.T := by
    have h1 : (1 : ℝ) - 1 / sc.T ≤ 1 := by
      have : 0 ≤ 1 / sc.T := by positivity
      linarith
    have h2 : (0 : ℝ) ≤ Fintype.card C := by positivity
    calc hi / lo ≤ (Fintype.card C : ℝ) * (1 - 1 / sc.T) := infinitePlaceInProof_41
      _ ≤ (Fintype.card C : ℝ) * 1 := mul_le_mul_of_nonneg_left h1 h2
      _ ≤ sc.T := by rw [mul_one]; exact hC
  have hk0Impl : (0 : ℝ) ≤ MonotoneCharZeroCondition.k := by positivity
  have hbT : hi * (MonotoneCharZeroCondition.err / (g.β * sc.T ^ 2)) ≤ MonotoneCharZeroCondition.err := by
    have hpos : 0 < g.β * sc.T ^ 2 := by positivity
    rw [mul_div_assoc', div_le_iff₀ hpos]
    exact mul_le_mul_of_nonneg_right hhi hErrBound |>.trans_eq (by ring)
  refine ⟨evalFinrankIdentity.top w.W, evalFinrankIdentity.existsCharZeroIsAlgClosed w.W, entropyFiltration w.W divisorsImage.T₁, fun v => entropyFiltration w.W (submoduleZMod_13 v), y, x,
    MonotoneCharZeroCondition.k * divisorsImage.singleIdentityLeD hi A₁ - 2 * MonotoneCharZeroCondition.err - (MonotoneCharZeroCondition.k * divisorsImage.D₁ + MonotoneCharZeroCondition.err), MonotoneCharZeroCondition.k * divisorsImage.singleIdentityLeD lo A₂ - 2 * MonotoneCharZeroCondition.err,
    MonotoneCharZeroCondition.k * rangeIoi_3 sc.n divisorsImage.b + MonotoneCharZeroCondition.err / (g.β * sc.T ^ 2), hMulLeT_2, fun v => (uniformPoints_4 (ul v)).2, hyI, hxI, ?_, hxd,
    ?_, ?_, ?_, ?_⟩
  · simpa using distInProof_13
  · linarith
  · intro v
    have := hxc v
    simpa [matrixInProof_31] using this
  · linarith
  · have hk : MonotoneCharZeroCondition.k * (hi * rangeIoi_3 sc.n divisorsImage.b) ≤
        MonotoneCharZeroCondition.k * (divisorsImage.singleIdentityLeD hi A₁ - divisorsImage.D₁ + hi / lo * divisorsImage.singleIdentityLeD lo A₂) := mul_le_mul_of_nonneg_left hENNRealGt hk0Impl
    have e3Impl : (1 + hi / lo) * 3 * (MonotoneCharZeroCondition.err / 3) = (1 + hi / lo) * MonotoneCharZeroCondition.err := by ring
    rw [e3Impl]
    have hErrEqMulLeMulOfNonnegRight : hi / lo * MonotoneCharZeroCondition.err ≤ sc.T * MonotoneCharZeroCondition.err := mul_le_mul_of_nonneg_right realInProof_71 hErrBound
    nlinarith [hk, hbT, hErrEqMulLeMulOfNonnegRight]

theorem resLePow_5 (MonotoneCharZeroCondition : NeZeroAlgebraicNumbersDivisorsData divisorsImage F) (hc : 1000 ≤ c) (hAddLeFoldl : w.RpowNonnegCondition c sc g) (S : LamDenseIsDenseLamData w.toSubmoduleMaskElimMaskData cp p)
    {C : Type} [Fintype C] [Nonempty C] (hC : (Fintype.card C : ℝ) ≤ sc.T) (ul : C → 𝓞 L)
    (hul : Function.Injective fun v => p.1.ι (divisorsImage.τ • ul v)) (hDivisorsImageDistinct : ∀ v v', divisorsImage.τ • ul v ≠ ((MonotoneCharZeroCondition.cN v' : ℤ) : 𝓞 L))
    (numberFieldHouse_4 : ∀ v, NumberField.house (ul v : L) ≤ sc.T ^ 62)
    (hInrGt_2 : ∀ v, eventProbability (fun o => w.submoduleInProof_5 1 (w.submoduleSubfieldZMod 1 divisorsImage.X (fun o => ul v * w.submoduleInProof_5 1 (divisorsImage.U (.inr divisorsImage.j)) o)) o ≠
      w.submoduleInProof_5 1 divisorsImage.X o + ul v * w.submoduleInProof_5 1 (divisorsImage.U (.inr divisorsImage.j)) o) ≤ (sc.T ^ 901)⁻¹)
    {lo hi : ℝ} (hLoBound_3 : g.β ≤ lo) (hlh : lo ≤ hi) (hhi : hi ≤ g.β * sc.T ^ 2) (hIcoInclusion : divisorsImage.AddMonoidAlgebraCondition lo hi)
    (infinitePlaceInProof_41 : hi / lo ≤ (Fintype.card C : ℝ) * (1 - 1 / sc.T)) (v : C) (q : ℕ) :
    S.res.ValuationLamCondition MonotoneCharZeroCondition.D.saturatedFiltration (p.1.ι (divisorsImage.τ • ul v) : OnePoint (AlgebraicClosureZMod p.1.P)) q ≤ g.β ^ 2 * sc.T ^ 40 := by
  have hT : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have hT0Impl : (0 : ℝ) < sc.T := by linarith only [hT]
  obtain ⟨-, -, hPowBound_72, -⟩ := hAddLeFoldl.1.2
  have filterInProof_54 : (0 : ℝ) < g.β := lt_of_lt_of_le (pow_pos hT0Impl _) hPowBound_72
  have hLoNonneg_2 : 0 < lo := lt_of_lt_of_le filterInProof_54 hLoBound_3
  obtain ⟨T₀, imageInProof_22, F₁, F₂, y, x, α₁, α₂, b, hTT, hF, hy, hx, distInProof_13, hxd, h₁, h₂, hb, hE⟩ :=
    resIdentity_46 MonotoneCharZeroCondition hc hAddLeFoldl S hC ul hul hDivisorsImageDistinct numberFieldHouse_4 hInrGt_2 hLoBound_3 hlh hhi hIcoInclusion infinitePlaceInProof_41
  have hScIdentity_5 : 0 < lo.toNNReal := Real.toNNReal_pos.2 hLoNonneg_2
  have hToNNRealEqToNNRealLeToNNReal : lo.toNNReal ≤ hi.toNNReal := Real.toNNReal_le_toNNReal hlh
  have hθ : (0 : ℝ) < 1 / sc.T := by positivity
  have hOneLeExp : 1 / sc.T ≤ 1 := by rw [div_le_one hT0Impl]; linarith
  have hToNNRealEqCoeToNNReal : ((hi.toNNReal : ℝ≥0) : ℝ) = hi := Real.coe_toNNReal _ (by linarith)
  have hToNNRealEqCoeToNNReal_2 : ((lo.toNNReal : ℝ≥0) : ℝ) = lo := Real.coe_toNNReal _ hLoNonneg_2.le
  have hToNNRealEqBy : ((hi.toNNReal : ℝ) / (lo.toNNReal : ℝ)) ≤ (Fintype.card C : ℝ) * (1 - 1 / sc.T) := by
    rw [hToNNRealEqCoeToNNReal, hToNNRealEqCoeToNNReal_2]; exact infinitePlaceInProof_41
  have hr : radius (MonotoneCharZeroCondition.D.saturatedFiltration.fiber (0, 1)) ≤ MonotoneCharZeroCondition.err / 3 := by linarith [MonotoneCharZeroCondition.cardBound_7]
  set q₁ := max q (2 * matrixInProof_92 sc g) with hq₁
  have hq : 2 * matrixInProof_92 sc g ≤ q₁ := le_max_right _ _
  have key := DepSubalgebraEndDegreeDepData.onePointLeMax S.res MonotoneCharZeroCondition.D hScIdentity_5 hToNNRealEqToNNRealLeToNNReal hθ hOneLeExp (fun v => divisorsImage.τ • ul v) hul hToNNRealEqBy F₂ hTT hF hq
    x hy hx distInProof_13 hxd h₁ h₂ hb hr v
  rw [hToNNRealEqCoeToNNReal, hToNNRealEqCoeToNNReal_2] at key
  have hmono := DepSubalgebraEndDegreeDepData.monotoneGt S.res MonotoneCharZeroCondition.D.saturatedFiltration (p.1.ι (divisorsImage.τ • ul v) : OnePoint (AlgebraicClosureZMod p.1.P))
    (le_max_left q (2 * matrixInProof_92 sc g))
  have hmax : max (hi * b - α₁ - hi / lo * α₂ + (1 + hi / lo) * 3 * (MonotoneCharZeroCondition.err / 3)) 0 ≤ (5 + 3 * sc.T) * MonotoneCharZeroCondition.err :=
    max_le hE (by have := MonotoneCharZeroCondition.valueNonneg_13; positivity)
  have hEncardEqLtOfLeOfLt : 1 + 1 / (1 / sc.T) = 1 + sc.T := by rw [one_div_one_div]
  calc _ ≤ _ := hmono
    _ ≤ _ := key
    _ ≤ (1 + sc.T) * ((5 + 3 * sc.T) * MonotoneCharZeroCondition.err) := by
      rw [hEncardEqLtOfLeOfLt]; exact mul_le_mul_of_nonneg_left hmax (by linarith)
    _ ≤ g.β ^ 2 * sc.T ^ 40 := addLePow_132 hT MonotoneCharZeroCondition.valueNonneg_13 MonotoneCharZeroCondition.logLeMax

theorem resLePow_6 (MonotoneCharZeroCondition : NeZeroAlgebraicNumbersDivisorsData divisorsImage F) (hc : 1000 ≤ c) (hAddLeFoldl : w.RpowNonnegCondition c sc g) (S : LamDenseIsDenseLamData w.toSubmoduleMaskElimMaskData cp p)
    {C : Type} [Fintype C] [Nonempty C] (hC : (Fintype.card C : ℝ) ≤ sc.T) (ul : C → 𝓞 L)
    (hul : Function.Injective fun v => p.1.ι (divisorsImage.τ • ul v)) (hDivisorsImageDistinct : ∀ v v', divisorsImage.τ • ul v ≠ ((MonotoneCharZeroCondition.cN v' : ℤ) : 𝓞 L))
    (numberFieldHouse_4 : ∀ v, NumberField.house (ul v : L) ≤ sc.T ^ 62)
    (hInrGt_2 : ∀ v, eventProbability (fun o => w.submoduleInProof_5 1 (w.submoduleSubfieldZMod 1 divisorsImage.X (fun o => ul v * w.submoduleInProof_5 1 (divisorsImage.U (.inr divisorsImage.j)) o)) o ≠
      w.submoduleInProof_5 1 divisorsImage.X o + ul v * w.submoduleInProof_5 1 (divisorsImage.U (.inr divisorsImage.j)) o) ≤ (sc.T ^ 901)⁻¹)
    {lo hi : ℝ} (hLoBound_3 : g.β ≤ lo) (hlh : lo ≤ hi) (hhi : hi ≤ g.β * sc.T ^ 2) (hIcoInclusion : divisorsImage.AddMonoidAlgebraCondition lo hi)
    (infinitePlaceInProof_41 : hi / lo ≤ (Fintype.card C : ℝ) * (1 - 1 / sc.T)) (q : ℕ) :
    ∑ v, S.res.ValuationLamCondition MonotoneCharZeroCondition.D.saturatedFiltration (p.1.ι (divisorsImage.τ • ul v) : OnePoint (AlgebraicClosureZMod p.1.P)) q ≤ g.β ^ 2 * sc.T ^ 40 := by
  have hT : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have hT0Impl : (0 : ℝ) < sc.T := by linarith only [hT]
  obtain ⟨-, -, hPowBound_72, -⟩ := hAddLeFoldl.1.2
  have filterInProof_54 : (0 : ℝ) < g.β := lt_of_lt_of_le (pow_pos hT0Impl _) hPowBound_72
  have hLoNonneg_2 : 0 < lo := lt_of_lt_of_le filterInProof_54 hLoBound_3
  obtain ⟨T₀, imageInProof_22, F₁, F₂, y, x, α₁, α₂, b, hTT, hF, hy, hx, distInProof_13, hxd, h₁, h₂, hb, hE⟩ :=
    resIdentity_46 MonotoneCharZeroCondition hc hAddLeFoldl S hC ul hul hDivisorsImageDistinct numberFieldHouse_4 hInrGt_2 hLoBound_3 hlh hhi hIcoInclusion infinitePlaceInProof_41
  have hScIdentity_5 : 0 < lo.toNNReal := Real.toNNReal_pos.2 hLoNonneg_2
  have hToNNRealEqToNNRealLeToNNReal : lo.toNNReal ≤ hi.toNNReal := Real.toNNReal_le_toNNReal hlh
  have hθ : (0 : ℝ) < 1 / sc.T := by positivity
  have hOneLeExp : 1 / sc.T ≤ 1 := by rw [div_le_one hT0Impl]; linarith
  have hToNNRealEqCoeToNNReal : ((hi.toNNReal : ℝ≥0) : ℝ) = hi := Real.coe_toNNReal _ (by linarith)
  have hToNNRealEqCoeToNNReal_2 : ((lo.toNNReal : ℝ≥0) : ℝ) = lo := Real.coe_toNNReal _ hLoNonneg_2.le
  have hToNNRealEqBy : ((hi.toNNReal : ℝ) / (lo.toNNReal : ℝ)) ≤ (Fintype.card C : ℝ) * (1 - 1 / sc.T) := by
    rw [hToNNRealEqCoeToNNReal, hToNNRealEqCoeToNNReal_2]; exact infinitePlaceInProof_41
  have hr : radius (MonotoneCharZeroCondition.D.saturatedFiltration.fiber (0, 1)) ≤ MonotoneCharZeroCondition.err / 3 := by linarith [MonotoneCharZeroCondition.cardBound_7]
  set q₁ := max q (2 * matrixInProof_92 sc g) with hq₁
  have hq : 2 * matrixInProof_92 sc g ≤ q₁ := le_max_right _ _
  have key := DepSubalgebraEndDegreeDepData.onePointLeMax_2 S.res MonotoneCharZeroCondition.D hScIdentity_5 hToNNRealEqToNNRealLeToNNReal hθ hOneLeExp (fun v => divisorsImage.τ • ul v) hul hToNNRealEqBy F₂ hTT hF
    hq x hy hx distInProof_13 hxd h₁ h₂ hb hr
  rw [hToNNRealEqCoeToNNReal, hToNNRealEqCoeToNNReal_2] at key
  have hmono : ∑ v, S.res.ValuationLamCondition MonotoneCharZeroCondition.D.saturatedFiltration (p.1.ι (divisorsImage.τ • ul v) : OnePoint (AlgebraicClosureZMod p.1.P)) q ≤
      ∑ v, S.res.ValuationLamCondition MonotoneCharZeroCondition.D.saturatedFiltration (p.1.ι (divisorsImage.τ • ul v) : OnePoint (AlgebraicClosureZMod p.1.P)) q₁ :=
    Finset.sum_le_sum fun v _ => DepSubalgebraEndDegreeDepData.monotoneGt S.res MonotoneCharZeroCondition.D.saturatedFiltration _ (le_max_left q (2 * matrixInProof_92 sc g))
  have hmax : max (hi * b - α₁ - hi / lo * α₂ + (1 + hi / lo) * 3 * (MonotoneCharZeroCondition.err / 3)) 0 ≤ (5 + 3 * sc.T) * MonotoneCharZeroCondition.err :=
    max_le hE (by have := MonotoneCharZeroCondition.valueNonneg_13; positivity)
  have hEncardEqLtOfLeOfLt : 1 / (1 / sc.T) = sc.T := one_div_one_div _
  have hnum := addLePow_132 hT MonotoneCharZeroCondition.valueNonneg_13 MonotoneCharZeroCondition.logLeMax
  have hpos : 0 ≤ (5 + 3 * sc.T) * MonotoneCharZeroCondition.err := by have := MonotoneCharZeroCondition.valueNonneg_13; positivity
  calc _ ≤ _ := hmono
    _ ≤ _ := key
    _ ≤ sc.T * ((5 + 3 * sc.T) * MonotoneCharZeroCondition.err) := by
      rw [hEncardEqLtOfLeOfLt]; exact mul_le_mul_of_nonneg_left hmax hT0Impl.le
    _ ≤ (1 + sc.T) * ((5 + 3 * sc.T) * MonotoneCharZeroCondition.err) := by nlinarith
    _ ≤ g.β ^ 2 * sc.T ^ 40 := hnum

end ArtinLSeries.ResidueInvariance
