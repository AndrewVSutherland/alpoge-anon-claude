module

public import P.GaloisResidueFamilies.DepthFamilyConstruction.Depth
public import P.GaloisReductionEstimates.RationalPointHeights.ToExtLen
public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.MatrixLePow
public import P.GaloisResidueFamilies.DepthFamilyConstruction.EncodeBound
public import P.GaloisResidueFamilies.DepthFamilyConstruction.FinrankLeNcard
public import P.Framework.PrimePowerFiltrations.EquivariantRules.BinEntropyLogCondition
public import P.Framework.PrimePowerFiltrations.EquivariantRules.DistMeasureIdentity

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : ZeroFreeHalfPlane.Field.QuantitativeImpl.PairMemDomUpperData L} {sc : UltrafilterTendstoAtTopRepData} {c : ℕ} {B : ℝ}
  (R : QuantitativeNeZeroSubmoduleDepthData w sc c B)

theorem polynomialIffEqZero_2 (w : ZeroFreeHalfPlane.Field.QuantitativeImpl.PairMemDomUpperData L) : polynomialIff (0 : w.W.M.F) = 0 := by
  refine (matrixConditionIffPolynomialIff (0 : w.W.M.F)).1 fun p _ => ?_
  simp [conePairing, radius, dist_comm]

theorem expLtPow : Real.exp 9 < 10 ^ 4 := by
  have h := Real.exp_one_lt_d9
  have h9Impl : Real.exp 9 = Real.exp 1 ^ 9 := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [h9Impl]
  calc Real.exp 1 ^ 9 < 2.7182818286 ^ 9 := by gcongr
    _ < 10 ^ 4 := by norm_num

theorem polynomialIffBound_5 (hc : 1 ≤ c) (hc2Impl : 2 ≤ c) {m q : ℕ} [NeZero q] {a : MeasurableBddAboveCarrier L} {X : MixedSampleSpace → expIdentity w.D q}
    (ta : lamInProof w sc c B m a) (hq : IntegralIdentityLogCondition w sc m q) (hX : IsUniformLocal X) (hd : 9 * (Fintype.card w.D : ℝ) ≤ sc.T)
    (y : w.W.M.F) (hy : dist y (R.fractionRingAlgebraMap a q X) ≤ sc.e / sc.T ^ 2) :
    radius y ≤ sc.T / 2 ∧ radius (polynomialIff y) ≤ 10 * (sc.e * sc.T ^ 2) := by
  have hT : 100 ≤ sc.T := sc.tEqLeSelfPowLe
  have hT0Impl : 0 < sc.T := by linarith
  have he0 := sc.valuePos
  have hT2Impl : (1 : ℝ) ≤ sc.T ^ 2 := one_le_pow₀ (by linarith)
  have hx2 := R.powLeCard hc hc2Impl ta hq hX
  have hxn : 0 ≤ radius (R.fractionRingAlgebraMap a q X) := dist_nonneg
  have hx : radius (R.fractionRingAlgebraMap a q X) ≤ 0.48 * sc.T := by
    by_contra hh
    push_neg at hh
    nlinarith
  have htriImpl : radius y ≤ dist y (R.fractionRingAlgebraMap a q X) + radius (R.fractionRingAlgebraMap a q X) := dist_triangle _ _ _
  have hp0 : polynomialIff (R.fractionRingAlgebraMap a q X) = 0 := (matrixConditionIffPolynomialIff _).1 (R.topInProof_2 X ta hq hX)
  have hp := ShareDistSmulTheory.distBound_16 y (R.fractionRingAlgebraMap a q X)
  rw [hp0] at hp
  have hz : radius (0 : w.W.M.F) = 0 := dist_self _
  have he1 : sc.e ≤ 0.01 := sc.addLeLog.trans (by rw [div_le_iff₀ hT0Impl]; linarith)
  have hScEqBy_4 : sc.e / sc.T ^ 2 ≤ sc.e := div_le_self he0.le hT2Impl
  have hPowEqLeMulOfOneLeRight_12 : sc.e ≤ sc.e * sc.T ^ 2 := le_mul_of_one_le_right he0.le hT2Impl
  constructor
  · linarith
  · linarith

theorem valueEqZero_1371 {m q : ℕ} [NeZero q] {b : MeasurableBddAboveCarrier L} {X : MixedSampleSpace → expIdentity w.D q} (tb : lamInProof w sc c B m b)
    (hq : IntegralIdentityLogCondition w sc m q) (hX : IsUniformLocal X) : (R.fractionRingAlgebraMap b q X).firstMoment = 0 := by
  have hT : (1 : ℝ) ≤ sc.T := by linarith [sc.tEqLeSelfPowLe]
  have ht := (R.submoduleZMod_16 m (fun _ : Unit => b) (fun _ => q) (fun _ => X) (fun _ => 1) (by simpa using hT)
    (fun _ => tb) (fun _ => hq) (fun _ => hX) (fun _ => le_rfl)).1
  rwa [LevelLift.spanIdentity_9 (Finset.mem_univ ()) (fun j _ hj => absurd (Subsingleton.elim j ()) hj), one_smul] at ht

theorem distLePow_62 (hc : 1 ≤ c) (hc2Impl : 2 ≤ c) {g : TendstoFinsetSumCondition} {m q : ℕ} [NeZero q] {b : MeasurableBddAboveCarrier L}
    {X : MixedSampleSpace → expIdentity w.D q} (hb : MeasurableBddAboveCarrier.subringInProof_3 g m b) (tb : lamInProof w sc c B m b)
    (isTranscendenceBasisEmpty : lamInProof w sc c B m (NatFloorMeasurableFromNatTheory.artinLSeries_54 ⟨sc.e, sc.valuePos.le⟩ b)) (hq : IntegralIdentityLogCondition w sc m q) (hX : IsUniformLocal X)
    (hA : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * m * (g.K * g.η) ≤ sc.T ^ 4) :
    dist (R.fractionRingAlgebraMap b q X) (R.fractionRingAlgebraMap (NatFloorMeasurableFromNatTheory.artinLSeries_54 ⟨sc.e, sc.valuePos.le⟩ b) q X) ≤ 2 * (sc.e * sc.T ^ 2) := by
  have h1 := R.distLePow_27 hc hc2Impl tb isTranscendenceBasisEmpty hq hX
  have h2 := NatFloorMeasurableFromNatTheory.cardBound_198 hb (ε := ⟨sc.e, sc.valuePos.le⟩) sc.valuePos
  have h3 : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * m * (((⟨sc.e, sc.valuePos.le⟩ : ℝ≥0) : ℝ)) ^ 2 * (g.K * g.η) ≤
      (sc.e * sc.T ^ 2) ^ 2 := by
    show (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * m * sc.e ^ 2 * (g.K * g.η) ≤ (sc.e * sc.T ^ 2) ^ 2
    calc (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * m * sc.e ^ 2 * (g.K * g.η)
        = sc.e ^ 2 * ((Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * m * (g.K * g.η)) := by ring
      _ ≤ sc.e ^ 2 * sc.T ^ 4 := mul_le_mul_of_nonneg_left hA (sq_nonneg _)
      _ = (sc.e * sc.T ^ 2) ^ 2 := by ring
  have he0 := sc.valuePos
  have h4 : √(rangeIoi_12 m b (NatFloorMeasurableFromNatTheory.artinLSeries_54 ⟨sc.e, sc.valuePos.le⟩ b)) ≤ sc.e * sc.T ^ 2 := by
    calc √(rangeIoi_12 m b (NatFloorMeasurableFromNatTheory.artinLSeries_54 ⟨sc.e, sc.valuePos.le⟩ b)) ≤ √((sc.e * sc.T ^ 2) ^ 2) :=
          Real.sqrt_le_sqrt (h2.trans h3)
      _ = sc.e * sc.T ^ 2 := Real.sqrt_sq (by positivity)
  linarith

theorem logBound_645 (g : TendstoFinsetSumCondition) (hc : 1 ≤ c) (hY : sc.lo ≤ sc.Y) (hg : w.RpowNonnegCondition c sc g) {m₀ q₀ : ℕ}
    (hA₀ : IntegralIdentityLogCondition w sc m₀ q₀) :
    (g.K : ℝ) ≤ sc.T ∧ (g.K : ℝ) * g.η ≤ sc.T ∧ (sc.n : ℝ) * (c * (c + 1) * Real.log sc.T) ≤ sc.T ∧
      (sc.n : ℝ) ≤ sc.T ∧ 9 * (Fintype.card w.D : ℝ) ≤ sc.T := by
  obtain ⟨⟨⟨-, -⟩, hK, expInProof_150, hPowBound_72, hLoBound_3, -, -, -, -⟩, -⟩ := hg
  have hT : 100 ≤ sc.T := sc.tEqLeSelfPowLe
  have hT0Impl : 0 < sc.T := by linarith
  have hc1 : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have hlo : sc.T ^ (c * (c + 1)) ≤ sc.lo := by
    have h1 : (sc.T ^ c * sc.T) ^ c ≤ (g.β * sc.T) ^ c :=
      pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hPowBound_72 hT0Impl.le) c
    have h2 : (sc.T ^ c * sc.T) ^ c = sc.T ^ (c * (c + 1)) := by
      rw [← pow_succ, ← pow_mul, mul_comm]
    linarith
  have hOneLeLo : 1 ≤ sc.lo := le_trans (one_le_pow₀ (by linarith)) hlo
  have hLoNonneg_2 : 0 < sc.lo := by linarith
  have hLogBound_37 : 9 ≤ 2 * Real.log sc.T := by
    have h1 : Real.exp 9 ≤ sc.T ^ 2 := by nlinarith [expLtPow]
    have h2 := Real.log_le_log (Real.exp_pos 9) h1
    rw [Real.log_exp, Real.log_pow] at h2
    push_cast at h2
    linarith
  have hcc : (2 : ℝ) ≤ c * (c + 1) := by nlinarith
  have hLogEqBy_59 : c * (c + 1) * Real.log sc.T ≤ Real.log sc.lo := by
    have h := Real.log_le_log (by positivity) hlo
    rw [Real.log_pow] at h
    push_cast at h
    linarith
  have hLogEqLogNonneg_5 : 0 ≤ Real.log sc.T := by linarith
  have hLogEqBy_34 : 9 ≤ c * (c + 1) * Real.log sc.T := by nlinarith
  have hLogBound_41 : c * (c + 1) * Real.log sc.T ≤ Real.log sc.Y := hLogEqBy_59.trans (Real.log_le_log hLoNonneg_2 hY)
  have hn : (sc.n : ℝ) * (c * (c + 1) * Real.log sc.T) ≤ sc.T :=
    (mul_le_mul_of_nonneg_left hLogBound_41 (Nat.cast_nonneg _)).trans sc.hLogLeT
  have hn0Impl : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
  have hLogBound_39 : (sc.n : ℝ) ≤ sc.T := by nlinarith
  have hMulEqBy_177 : (g.K : ℝ) * g.η ≤ sc.T := by
    have := Real.log_le_log (Real.exp_pos _) expInProof_150
    rw [Real.log_exp] at this
    linarith [Real.log_le_sub_one_of_pos hT0Impl]
  have hd : 9 * (Fintype.card w.D : ℝ) ≤ sc.T := by
    obtain ⟨hq1Impl, hq2Impl⟩ := hA₀
    have hHahnSeriesIdentity : 1 ≤ sc.Y ^ m₀ := one_le_pow₀ (by linarith)
    have hq : sc.lo ≤ (q₀ : ℝ) := by nlinarith
    have hlq : 9 ≤ Real.log q₀ := by
      have := Real.log_le_log hLoNonneg_2 hq
      linarith
    have hd0Impl : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
    nlinarith
  exact ⟨hK, hMulEqBy_177, hn, hLogBound_39, hd⟩

theorem dimEqZero (g : TendstoFinsetSumCondition) (hc : 1 ≤ c) (hc2Impl : 2 ≤ c) (he : (sc.T ^ c)⁻¹ ≤ sc.e) (hY : sc.lo ≤ sc.Y) (hg : w.RpowNonnegCondition c sc g) (hB : g.β * sc.T ≤ B) :
    ∃ (ι : Type) (_ : Fintype ι) (ℓ : ι → w.W.M.F × w.W.M.F), (Fintype.card ι : ℝ) ≤ Real.exp (sc.T ^ 4) ∧
      (∀ i, w.IsRat (ℓ i).1 sc.G sc.G ∧ w.IsRat (ℓ i).2 sc.G sc.G ∧ radius (ℓ i).1 ≤ sc.T / 2 ∧ radius (ℓ i).2 ≤ sc.T / 2 ∧
        radius (polynomialIff (ℓ i).1) ≤ 10 * (sc.e * sc.T ^ 2) ∧ radius (polynomialIff (ℓ i).2) ≤ 10 * (sc.e * sc.T ^ 2)) ∧
      ∀ (m q : ℕ) [NeZero q] (a a' : MeasurableBddAboveCarrier L) (X : MixedSampleSpace → expIdentity w.D q), 1 ≤ m → m ≤ sc.n → MeasurableBddAboveCarrier.subringInProof_3 g m a →
        MeasurableBddAboveCarrier.subringInProof_3 g m a' → IntegralIdentityLogCondition w sc m q → IsUniformLocal X →
        (R.fractionRingAlgebraMap a q X, R.fractionRingAlgebraMap a' q X) ∈ SingleLieSubalgebraCases w.toExt ℓ (10 * (sc.e * sc.T ^ 2)) := by
  classical
  by_cases hex : ∃ m q : ℕ, q ≠ 0 ∧ IntegralIdentityLogCondition w sc m q
  swap
  · refine ⟨Empty, inferInstance, Empty.elim, by simp; positivity, fun i => i.elim, ?_⟩
    intro m q _ a a' X _ _ _ _ hq _
    exact absurd ⟨m, q, NeZero.ne q, hq⟩ hex
  obtain ⟨m₀, q₀, -, hA₀⟩ := hex
  obtain ⟨hK, hMulEqBy_177, hn, hLogBound_39, hd⟩ := logBound_645 g hc hY hg hA₀
  have hT : 100 ≤ sc.T := sc.tEqLeSelfPowLe
  have hT0Impl : 0 < sc.T := by linarith
  have he0 := sc.valuePos
  have hMem_20 : Fintype.card (L ≃ₐ[ℚ] L) = Fintype.card w.D := by
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank ℚ L, ← NumberField.RingOfIntegers.rank L,
      Module.finrank_eq_card_basis (w.linearIndependentMemSubmodule 1)]
  set ε : ℝ≥0 := ⟨sc.e, sc.valuePos.le⟩ with hε
  set N : ℕ := ⌊ε⁻¹⌋₊ with hXIdentity_2
  have hN : (N : ℝ) ≤ sc.T ^ c := by
    have h1 : (N : ℝ) ≤ ((ε⁻¹ : ℝ≥0) : ℝ) := by exact_mod_cast Nat.floor_le bot_le
    have h2 : ((ε⁻¹ : ℝ≥0) : ℝ) = sc.e⁻¹ := by rw [NNReal.coe_inv]; rfl
    have h3 : sc.e⁻¹ ≤ sc.T ^ c := by
      have := inv_anti₀ (by positivity) he
      rwa [inv_inv] at this
    linarith
  set Q : ℕ := ⌊Real.exp sc.T⌋₊ with hQ
  let C := (L ≃ₐ[ℚ] L) → Fin sc.n → Fin g.K → Fin (N + 1)
  let Spec : C × C × Fin (Q + 1) → w.W.M.F × w.W.M.F → Prop := fun i p =>
    w.IsRat p.1 sc.G sc.G ∧ w.IsRat p.2 sc.G sc.G ∧ radius p.1 ≤ sc.T / 2 ∧ radius p.2 ≤ sc.T / 2 ∧
      radius (polynomialIff p.1) ≤ 10 * (sc.e * sc.T ^ 2) ∧ radius (polynomialIff p.2) ≤ 10 * (sc.e * sc.T ^ 2) ∧
      ∃ (m : ℕ) (a a' : MeasurableBddAboveCarrier L) (X : MixedSampleSpace → expIdentity w.D ((i.2.2 : ℕ) + 1)), 1 ≤ m ∧ m ≤ sc.n ∧ MeasurableBddAboveCarrier.subringInProof_3 g m a ∧
        MeasurableBddAboveCarrier.subringInProof_3 g m a' ∧ IntegralIdentityLogCondition w sc m ((i.2.2 : ℕ) + 1) ∧ IsUniformLocal X ∧ NatFloorMeasurableFromNatTheory.encodeBound_2 g sc.n N ε a = i.1 ∧
        NatFloorMeasurableFromNatTheory.encodeBound_2 g sc.n N ε a' = i.2.1 ∧
        dist p.1 (R.fractionRingAlgebraMap (NatFloorMeasurableFromNatTheory.artinLSeries_54 ε a) ((i.2.2 : ℕ) + 1) X) ≤ sc.e / sc.T ^ 2 ∧
        dist p.2 (R.fractionRingAlgebraMap (NatFloorMeasurableFromNatTheory.artinLSeries_54 ε a') ((i.2.2 : ℕ) + 1) X) ≤ sc.e / sc.T ^ 2
  let ℓ : C × C × Fin (Q + 1) → w.W.M.F × w.W.M.F := fun i =>
    if h : ∃ p, Spec i p then h.choose else (0, 0)
  have hℓ : ∀ i, (∃ p, Spec i p) → Spec i (ℓ i) := fun i h => by
    simp only [ℓ, dif_pos h]
    exact h.choose_spec
  have hT2Impl : (1 : ℝ) ≤ sc.T ^ 2 := one_le_pow₀ (by linarith)
  have finsuppSingle_53 : sc.e / sc.T ^ 2 ≤ sc.e * sc.T ^ 2 :=
    (div_le_self he0.le hT2Impl).trans (le_mul_of_one_le_right he0.le hT2Impl)
  refine ⟨C × C × Fin (Q + 1), inferInstance, ℓ, ?_, ?_, ?_⟩
  ·
    have hcard : Fintype.card (C × C × Fin (Q + 1)) =
        (((N + 1) ^ g.K) ^ sc.n) ^ Fintype.card (L ≃ₐ[ℚ] L) * (((N + 1) ^ g.K) ^ sc.n) ^ Fintype.card (L ≃ₐ[ℚ] L) *
          (Q + 1) := by
      simp only [C, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, mul_assoc]
    rw [hcard]
    exact FloorLeOneLeExpTheory.finrankLeNcard hT hc hK (by rw [hMem_20]; exact hd) hn hN
  · intro i
    by_cases h : ∃ p, Spec i p
    · obtain ⟨h1, h2, h3, h4, h5, h6Impl, -⟩ := hℓ i h
      exact ⟨h1, h2, h3, h4, h5, h6Impl⟩
    · have h0 : ℓ i = (0, 0) := by simp only [ℓ, dif_neg h]
      have hz : radius (0 : w.W.M.F) = 0 := dist_self _
      have hr : w.IsRat (0 : w.W.M.F) sc.G sc.G :=
        (Ext.IsRat.aevalIff (h := w.toExt)).mono (by linarith [sc.maxBound]) (by linarith [sc.maxBound])
      rw [h0]
      simp only [polynomialIffEqZero_2 w, hz]
      exact ⟨hr, hr, by linarith, by linarith, by positivity, by positivity⟩
  · intro m q _ a a' X hm hmn ha ha' hq hX
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (NeZero.ne q)
    have hk : k < Q + 1 := by
      have hd1Impl : (1 : ℝ) ≤ Fintype.card w.D := by
        rw [← hMem_20]
        exact_mod_cast Fintype.card_pos
      have h0 : 0 ≤ Real.log ((k + 1 : ℕ) : ℝ) :=
        Real.log_nonneg (by push_cast; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
      have hl : Real.log ((k + 1 : ℕ) : ℝ) ≤ sc.T := by
        have := hq.2
        nlinarith
      have hle : ((k + 1 : ℕ) : ℝ) ≤ Real.exp sc.T := by
        rw [← Real.exp_log (by positivity : (0 : ℝ) < ((k + 1 : ℕ) : ℝ))]
        exact Real.exp_le_exp.2 hl
      have : k + 1 ≤ Q := Nat.le_floor hle
      omega
    have ta : lamInProof w sc c B m a := ⟨hm, hmn, g, hg, hB, ha⟩
    have hLamEqHa : lamInProof w sc c B m a' := ⟨hm, hmn, g, hg, hB, ha'⟩
    have t0 : lamInProof w sc c B m (NatFloorMeasurableFromNatTheory.artinLSeries_54 ε a) := ⟨hm, hmn, g, hg, hB, NatFloorMeasurableFromNatTheory.subringInProof_307 ε ha⟩
    have hZeroLtOneDistinct : lamInProof w sc c B m (NatFloorMeasurableFromNatTheory.artinLSeries_54 ε a') := ⟨hm, hmn, g, hg, hB, NatFloorMeasurableFromNatTheory.subringInProof_307 ε ha'⟩
    let i : C × C × Fin (Q + 1) := (NatFloorMeasurableFromNatTheory.encodeBound_2 g sc.n N ε a, NatFloorMeasurableFromNatTheory.encodeBound_2 g sc.n N ε a', ⟨k, hk⟩)
    have hi : ∃ p, Spec i p := by
      obtain ⟨y, hyr, distInProof_13⟩ := R.approx X t0 hq hX
      obtain ⟨y', hArithmeticIdentity_9, hDistIdentity_11⟩ := R.approx X hZeroLtOneDistinct hq hX
      obtain ⟨n1, p1⟩ := R.polynomialIffBound_5 hc hc2Impl t0 hq hX hd y distInProof_13
      obtain ⟨n2Impl, p2⟩ := R.polynomialIffBound_5 hc hc2Impl hZeroLtOneDistinct hq hX hd y' hDistIdentity_11
      exact ⟨(y, y'), hyr, hArithmeticIdentity_9, n1, n2Impl, p1, p2, m, a, a', X, hm, hmn, ha, ha', hq, hX, rfl, rfl, distInProof_13, hDistIdentity_11⟩
    obtain ⟨-, -, -, -, -, -, m₁, a₁, a₁', X₁, -, hm₁, ha₁, hIsRat_9, -, hX₁, hc₁, hMaxEqLeTrans_3, hd₁, hDistEqMulLeMulOfNonnegLeft⟩ := hℓ i hi
    have he₁ : NatFloorMeasurableFromNatTheory.artinLSeries_54 ε a₁ = NatFloorMeasurableFromNatTheory.artinLSeries_54 ε a := NatFloorMeasurableFromNatTheory.artinLSeriesIdentity_4 le_rfl ha₁ ha hm₁ hmn hc₁
    have hTMemRange_2 : NatFloorMeasurableFromNatTheory.artinLSeries_54 ε a₁' = NatFloorMeasurableFromNatTheory.artinLSeries_54 ε a' :=
      NatFloorMeasurableFromNatTheory.artinLSeriesIdentity_4 le_rfl hIsRat_9 ha' hm₁ hmn hMaxEqLeTrans_3
    rw [he₁] at hd₁
    rw [hTMemRange_2] at hDistEqMulLeMulOfNonnegLeft
    obtain ⟨γ, hγ⟩ := conj' hX₁.1 hX.1 (fun x => (hX₁.2 x).trans (hX.2 x).symm)
    have algebraMapInProof_147 : γ • R.fractionRingAlgebraMap (NatFloorMeasurableFromNatTheory.artinLSeries_54 ε a) (k + 1) X₁ = R.fractionRingAlgebraMap (NatFloorMeasurableFromNatTheory.artinLSeries_54 ε a) (k + 1) X := by
      rw [R.eqv t0 hq γ X₁ hX₁, hγ]
    have hOfReal : γ • R.fractionRingAlgebraMap (NatFloorMeasurableFromNatTheory.artinLSeries_54 ε a') (k + 1) X₁ = R.fractionRingAlgebraMap (NatFloorMeasurableFromNatTheory.artinLSeries_54 ε a') (k + 1) X := by
      rw [R.eqv hZeroLtOneDistinct hq γ X₁ hX₁, hγ]
    have hA : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * m * (g.K * g.η) ≤ sc.T ^ 4 := by
      have hMulEqMulNonneg_18 : 0 ≤ (g.K : ℝ) * g.η := mul_nonneg (Nat.cast_nonneg _) g.hValuePos_2.le
      have hMulLeT : (m : ℝ) ≤ sc.T := le_trans (by exact_mod_cast hmn) hLogBound_39
      have hdT : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ≤ sc.T := by
        rw [hMem_20]
        linarith
      have h1 : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * m * (g.K * g.η) ≤ sc.T * sc.T * sc.T :=
        mul_le_mul (mul_le_mul hdT hMulLeT (Nat.cast_nonneg _) hT0Impl.le) hMulEqBy_177 hMulEqMulNonneg_18 (by positivity)
      have h2 : sc.T * sc.T * sc.T ≤ sc.T ^ 4 := by
        have : sc.T ^ 3 ≤ sc.T ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
        calc sc.T * sc.T * sc.T = sc.T ^ 3 := by ring
          _ ≤ sc.T ^ 4 := this
      linarith
    have hpos : 0 ≤ sc.e * sc.T ^ 2 := by positivity
    refine ⟨R.valueEqZero_1371 ta hq hX, R.valueEqZero_1371 hLamEqHa hq hX, i, γ, ?_, ?_⟩
    · calc dist (R.fractionRingAlgebraMap a (k + 1) X) (γ • (ℓ i).1)
          ≤ dist (R.fractionRingAlgebraMap a (k + 1) X) (R.fractionRingAlgebraMap (NatFloorMeasurableFromNatTheory.artinLSeries_54 ε a) (k + 1) X) +
              dist (R.fractionRingAlgebraMap (NatFloorMeasurableFromNatTheory.artinLSeries_54 ε a) (k + 1) X) (γ • (ℓ i).1) := dist_triangle _ _ _
        _ ≤ 2 * (sc.e * sc.T ^ 2) + sc.e / sc.T ^ 2 := by
          gcongr
          · exact R.distLePow_62 hc hc2Impl ha ta t0 hq hX hA
          · rw [← algebraMapInProof_147, _root_.dist_smul, dist_comm]
            exact hd₁
        _ ≤ 10 * (sc.e * sc.T ^ 2) := by linarith
    · calc dist (R.fractionRingAlgebraMap a' (k + 1) X) (γ • (ℓ i).2)
          ≤ dist (R.fractionRingAlgebraMap a' (k + 1) X) (R.fractionRingAlgebraMap (NatFloorMeasurableFromNatTheory.artinLSeries_54 ε a') (k + 1) X) +
              dist (R.fractionRingAlgebraMap (NatFloorMeasurableFromNatTheory.artinLSeries_54 ε a') (k + 1) X) (γ • (ℓ i).2) := dist_triangle _ _ _
        _ ≤ 2 * (sc.e * sc.T ^ 2) + sc.e / sc.T ^ 2 := by
          gcongr
          · exact R.distLePow_62 hc hc2Impl ha' hLamEqHa hZeroLtOneDistinct hq hX hA
          · rw [← hOfReal, _root_.dist_smul, dist_comm]
            exact hDistEqMulLeMulOfNonnegLeft
        _ ≤ 10 * (sc.e * sc.T ^ 2) := by linarith

end ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData
