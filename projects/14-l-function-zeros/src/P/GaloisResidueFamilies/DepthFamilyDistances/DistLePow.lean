module

public import P.GaloisResidueFamilies.DepthFamilyDistances.ZModLePow
public import P.ResidueBoxProfiles.RationalPointProperty.DistEqCone
public import P.GaloisPrimeEstimates.ScaleParameters.LogBound
public import P.GaloisPrimeEstimates.ScaleParameters.RangeIoiLeMul

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.HstAbsDistSubLeTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : ZeroFreeHalfPlane.Field.QuantitativeImpl.PairMemDomUpperData L} {sc : UltrafilterTendstoAtTopRepData} {c : ℕ} {B : ℝ}

theorem coneIdentity_8 {p : ℕ} [Fact p.Prime] (hW : IooCondition) {lo : ℝ} (hlo : lo ≤ p) {n : ℕ}
    {a b : ℕ → ℝ → ℝ≥0} (ha : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < lo) (hb : ∀ m μ, b m μ ≠ 0 → 1 < μ ∧ μ < lo) :
    ZeroFreeHalfPlane.Cone.cardEqT p n a b = rangeIoi n a b := by
  unfold ZeroFreeHalfPlane.Cone.cardEqT rangeIoi
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [unfoldIndicatorOfMemEq_2 hW hlo (ha m), unfoldIndicatorOfMemEq_2 hW hlo (hb m)]
  unfold ArithmeticProofFramework.PrimePowerModules.weightInner
  refine measureEqIoi fun μ hμ => ?_
  have h := (ha m μ (by rintro h; simp [h] at hμ))
  exact ⟨h.1, lt_of_lt_of_le h.2 hlo⟩

open Classical in
theorem matrixEqCone_6 (w₀ : ZeroFreeHalfPlane.PairMemDomUpperData) {P : Nat.Primes} (hP : 7 ≤ (P : ℕ)) {n : ℕ} {σ : Type} [Fintype σ]
    {A B : σ → ℕ → ℝ → ℝ≥0} (hA : ∀ α, MeasurableCondition n (A α)) (hB : ∀ α, MeasurableCondition n (B α))
    {E : σ → MixedSampleSpace → ZMod ((P : ℕ) ^ n)} (hE : IsUniformLocal fun o α => E α o) :
    conePairing (w₀.lNeCard P n A E) (w₀.lNeCard P n B E) = ∑ α, ZeroFreeHalfPlane.Cone.cardEqT (P : ℕ) n (A α) (B α) := by
  have mkRep : ∀ C : σ → ℕ → ℝ → ℝ≥0, w₀.lNeCard P n C E =
      (w₀.core P).evalEqZero_2 (ZeroFreeHalfPlane.Cone.lNeCard (w₀.sys P hP) n C fun o α => E α o) := fun C => by
    unfold ZeroFreeHalfPlane.PairMemDomUpperData.lNeCard ZeroFreeHalfPlane.Cone.lNeCard
    simp only [ZeroFreeHalfPlane.PairMemDomUpperData.coneImpl, dif_pos hP]
    exact (ArithmeticProofFramework.ResidueGeometry.DisjointLeftFactTheory.spanIdentity_16 _ _ _ _).symm
  rw [mkRep A, mkRep B, ((w₀.core P).isometryDistEqEq_2 _ _).1]
  exact ZeroFreeHalfPlane.Cone.matrixEqSum (w₀.sys P hP) hA hB hE

theorem sumNonneg_7 {ν : Type} [Fintype ν] [DecidableEq ν] (tEq : UltrafilterTendstoAtTopRepData) (hcTImpl : w.algebraMapInProof ≤ tEq.T) (hIn : w.subalgebraInProof tEq.ω)
    {A A' : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (hA : ∀ i, MeasurableCondition tEq.n (A i)) (hA' : ∀ i, MeasurableCondition tEq.n (A' i))
    (hsA : ∀ i k μ, A i k μ ≠ 0 → 1 < μ ∧ μ < tEq.lo) (hsA' : ∀ i k μ, A' i k μ ≠ 0 → 1 < μ ∧ μ < tEq.lo)
    {V : ν → MixedSampleSpace → 𝓞 L} {x x' : w.W.M.F} (hx : w.SubmoduleZModCondition tEq A V x) (hx' : w.SubmoduleZModCondition tEq A' V x')
    (expIdentityBound : ∀ P ∈ tEq.ω.S, ∃ E : ν × (L ≃ₐ[ℚ] L) → MixedSampleSpace → ZMod ((P : ℕ) ^ tEq.n), w.ScCondition P tEq.n tEq.τ E V) :
    0 ≤ ∑ i, rangeIoi tEq.n (A i) (A i) ∧ 0 ≤ ∑ i, rangeIoi tEq.n (A' i) (A' i) ∧
    |radius x - √(∑ i, rangeIoi tEq.n (A i) (A i))| ≤ tEq.e ∧
    |radius x' - √(∑ i, rangeIoi tEq.n (A' i) (A' i))| ≤ tEq.e ∧
    0 ≤ ∑ i, (rangeIoi tEq.n (A i) (A i) + rangeIoi tEq.n (A' i) (A' i) - 2 * rangeIoi tEq.n (A i) (A' i)) ∧
    |dist x x' - √(∑ i, (rangeIoi tEq.n (A i) (A i) + rangeIoi tEq.n (A' i) (A' i) -
      2 * rangeIoi tEq.n (A i) (A' i)))| ≤ 15 * tEq.e := by
  classical
  set MulIdentityElimBoundCondition := ∑ i, rangeIoi tEq.n (A i) (A i) with hNoetherian
  set mulIdentityEqMatrix := ∑ i, rangeIoi tEq.n (A' i) (A' i) with hNB
  set subringMvPowerSeries := ∑ i, (rangeIoi tEq.n (A i) (A i) + rangeIoi tEq.n (A' i) (A' i) -
      2 * rangeIoi tEq.n (A i) (A' i)) with hDS
  have he := tEq.valuePos
  have aMemIntermediateField : ∀ P ∈ tEq.ω.S, ∀ E : ν × (L ≃ₐ[ℚ] L) → MixedSampleSpace → ZMod ((P : ℕ) ^ tEq.n), w.ScCondition P tEq.n tEq.τ E V →
      radius (w.derivationInProof.lNeCard P tEq.n A E) = √MulIdentityElimBoundCondition ∧ radius (w.derivationInProof.lNeCard P tEq.n A' E) = √mulIdentityEqMatrix ∧
      dist (w.derivationInProof.lNeCard P tEq.n A E) (w.derivationInProof.lNeCard P tEq.n A' E) = √subringMvPowerSeries ∧ 0 ≤ MulIdentityElimBoundCondition ∧ 0 ≤ mulIdentityEqMatrix ∧ 0 ≤ subringMvPowerSeries := by
    intro P hP E hE
    have h7 := tEq.ω.naturalInProof P hP
    have hlo : tEq.lo ≤ (P : ℝ) := (tEq.existsComputableEffectiveCase P hP).1
    have g : ∀ (C C' : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0), (∀ i, MeasurableCondition tEq.n (C i)) → (∀ i, MeasurableCondition tEq.n (C' i)) →
        (∀ i k μ, C i k μ ≠ 0 → 1 < μ ∧ μ < tEq.lo) → (∀ i k μ, C' i k μ ≠ 0 → 1 < μ ∧ μ < tEq.lo) →
        conePairing (w.derivationInProof.lNeCard P tEq.n C E) (w.derivationInProof.lNeCard P tEq.n C' E) = ∑ i, rangeIoi tEq.n (C i) (C' i) := by
      intro C C' hC hC' hsC hCInProof_22
      rw [matrixEqCone_6 w.derivationInProof h7 hC hC' (by convert hE.1)]
      exact Finset.sum_congr rfl fun i _ => coneIdentity_8 w.fueterPolyaConjectureStatement hlo (hsC i) (hCInProof_22 i)
    have g1 := g A A hA hA hsA hsA
    have g2 := g A' A' hA' hA' hsA' hsA'
    have continuousLinearMapInProof := g A A' hA hA' hsA hsA'
    rw [matrixEqPow, ← hNoetherian] at g1
    rw [matrixEqPow, ← hNB] at g2
    have hIdealDistinct_6 : 0 ≤ MulIdentityElimBoundCondition := g1 ▸ sq_nonneg _
    have hSqNonnegIdentity : 0 ≤ mulIdentityEqMatrix := g2 ▸ sq_nonneg _
    have hd2Impl : dist (w.derivationInProof.lNeCard P tEq.n A E) (w.derivationInProof.lNeCard P tEq.n A' E) ^ 2 = subringMvPowerSeries := by
      have hip : conePairing (w.derivationInProof.lNeCard P tEq.n A E) (w.derivationInProof.lNeCard P tEq.n A' E) =
          (radius (w.derivationInProof.lNeCard P tEq.n A E) ^ 2 + radius (w.derivationInProof.lNeCard P tEq.n A' E) ^ 2 -
            dist (w.derivationInProof.lNeCard P tEq.n A E) (w.derivationInProof.lNeCard P tEq.n A' E) ^ 2) / 2 := rfl
      rw [hDS, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← hNoetherian, ← hNB, ← continuousLinearMapInProof, ← g1, ← g2,
        hip]
      ring
    have hSqNonnegIdentity_3 : 0 ≤ subringMvPowerSeries := hd2Impl ▸ sq_nonneg _
    refine ⟨?_, ?_, ?_, hIdealDistinct_6, hSqNonnegIdentity, hSqNonnegIdentity_3⟩
    · rw [← g1, Real.sqrt_sq (valueNonneg _)]
    · rw [← g2, Real.sqrt_sq (valueNonneg _)]
    · rw [← hd2Impl, Real.sqrt_sq dist_nonneg]
  obtain ⟨-, hAx, hAevalEqZero⟩ := hx
  obtain ⟨-, hAlgebraMapIdentity_74, hHx_6⟩ := hx'
  have hM2 := TotalDegreeRegularCondition.EvalGtNcardCondition.depGt tEq.ω hAevalEqZero hHx_6
  obtain ⟨P0, hP0, hAevalGtElim, hAevalAevalDistinct⟩ := TotalDegreeRegularCondition.EvalGtNcardCondition.exists tEq.ω hM2 (by norm_num)
  obtain ⟨subalgebraInProof_4, hE0⟩ := expIdentityBound P0 hP0
  obtain ⟨n1, n2Impl, toNNRealSubmodule, hIdealDistinct_6, hSqNonnegIdentity, hSqNonnegIdentity_3⟩ := aMemIntermediateField P0 hP0 subalgebraInProof_4 hE0
  have d1 : dist (w.polynomialIdentity P0 x) (w.derivationInProof.lNeCard P0 tEq.n A subalgebraInProof_4) ≤ tEq.e := hAevalGtElim subalgebraInProof_4 hE0
  have d2 : dist (w.polynomialIdentity P0 x') (w.derivationInProof.lNeCard P0 tEq.n A' subalgebraInProof_4) ≤ tEq.e := hAevalAevalDistinct subalgebraInProof_4 hE0
  have hSp : P0 ∈ w.submoduleAddSubmonoid := hIn hP0
  have r1 : radius (w.polynomialIdentity P0 x) = radius x := (w.polynomialIdentityIdentity_4 hSp x).2
  have r2 : radius (w.polynomialIdentity P0 x') = radius x' := (w.polynomialIdentityIdentity_4 hSp x').2
  refine ⟨hIdealDistinct_6, hSqNonnegIdentity, ?_, ?_, hSqNonnegIdentity_3, ?_⟩
  · rw [← r1, ← n1]
    exact (abs_dist_sub_le _ _ 0).trans d1
  · rw [← r2, ← n2Impl]
    exact (abs_dist_sub_le _ _ 0).trans d2
  · rw [abs_le]
    constructor
    ·
      have hred := w.distBound_24 P0 x x'
      have t : dist (w.derivationInProof.lNeCard P0 tEq.n A subalgebraInProof_4) (w.derivationInProof.lNeCard P0 tEq.n A' subalgebraInProof_4) ≤
          dist (w.polynomialIdentity P0 x) (w.derivationInProof.lNeCard P0 tEq.n A subalgebraInProof_4) + dist (w.polynomialIdentity P0 x) (w.polynomialIdentity P0 x') +
            dist (w.polynomialIdentity P0 x') (w.derivationInProof.lNeCard P0 tEq.n A' subalgebraInProof_4) := by
        have := dist_triangle4 (w.derivationInProof.lNeCard P0 tEq.n A subalgebraInProof_4) (w.polynomialIdentity P0 x) (w.polynomialIdentity P0 x') (w.derivationInProof.lNeCard P0 tEq.n A' subalgebraInProof_4)
        rw [dist_comm (w.derivationInProof.lNeCard P0 tEq.n A subalgebraInProof_4) (w.polynomialIdentity P0 x)] at this
        exact this
      rw [toNNRealSubmodule] at t
      linarith
    ·
      have hM : tEq.ω.EvalGtNcardCondition (1 / 10 + 1 / 10) fun P => dist (w.polynomialIdentity P x) (w.polynomialIdentity P x') ≤ √subringMvPowerSeries + 2 * tEq.e := by
        refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono tEq.ω hM2 le_rfl fun P hP hPQ => ?_
        obtain ⟨E, hE⟩ := expIdentityBound P hP
        obtain ⟨-, -, maxLeMaxRightMap, -⟩ := aMemIntermediateField P hP E hE
        have e1 : dist (w.polynomialIdentity P x) (w.derivationInProof.lNeCard P tEq.n A E) ≤ tEq.e := hPQ.1 E hE
        have e2 : dist (w.polynomialIdentity P x') (w.derivationInProof.lNeCard P tEq.n A' E) ≤ tEq.e := hPQ.2 E hE
        have e2' : dist (w.derivationInProof.lNeCard P tEq.n A' E) (w.polynomialIdentity P x') ≤ tEq.e := (dist_comm _ _).trans_le e2
        calc dist (w.polynomialIdentity P x) (w.polynomialIdentity P x')
            ≤ dist (w.polynomialIdentity P x) (w.derivationInProof.lNeCard P tEq.n A E) +
                dist (w.derivationInProof.lNeCard P tEq.n A E) (w.derivationInProof.lNeCard P tEq.n A' E) +
                dist (w.derivationInProof.lNeCard P tEq.n A' E) (w.polynomialIdentity P x') := dist_triangle4 _ _ _ _
          _ ≤ tEq.e + √subringMvPowerSeries + tEq.e := add_le_add (add_le_add e1 maxLeMaxRightMap.le) e2'
          _ = √subringMvPowerSeries + 2 * tEq.e := by ring
      have := w.distLeAdd_5 tEq hAx hAlgebraMapIdentity_74 hIn hcTImpl (by norm_num) hM
      linarith

theorem sumIdentity_294 (f : (L ≃ₐ[ℚ] L) → ℝ) : ∑ i : Unit × (L ≃ₐ[ℚ] L), f i.2 = ∑ τ, f τ := by
  rw [Fintype.sum_prod_type]
  simp

theorem cardIdentity_101 (w : ZeroFreeHalfPlane.Field.QuantitativeImpl.PairMemDomUpperData L) : Fintype.card (L ≃ₐ[ℚ] L) = Fintype.card w.D := by
  rw [w.cardEqFinrank, ← Nat.card_eq_fintype_card]
  exact IsGalois.card_aut_eq_finrank ℚ L

theorem oneLtCard {m : ℕ} {a : MeasurableBddAboveCarrier L} (hc2Impl : 2 ≤ c) (ha : lamInProof w sc c B m a) :
    (∀ τ, MeasurableCondition m (a τ)) ∧ (∀ τ k μ, a τ k μ ≠ 0 → 1 < μ ∧ μ < sc.lo) ∧
      rangeIoi_5 m a a ≤ Fintype.card w.D * sc.T := by
  obtain ⟨-, hmn, g, ⟨⟨-, hW⟩, -⟩, -, hdiscInProof_2⟩ := ha
  have hTY : sc.T ≤ sc.Y := ZeroFreeHalfPlane.InvAntiLeMulOfOneLeRightTheory.coefficientNormOneLePowLe hW (by omega)
  obtain ⟨hK1, hK, hPowBound_72, hlo, -⟩ := hW
  have hT := sc.tEqLeSelfPowLe
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith
  have hAddBound_15 : (1 : ℝ) ≤ g.β := (one_le_pow₀ coefficientNormInProof).trans hPowBound_72
  have logInProof_149 : (1 : ℝ) < g.β * sc.T := by nlinarith
  have hlt : g.β * sc.T < sc.lo := by
    have h2 : g.β * sc.T < (g.β * sc.T) ^ 2 := by nlinarith
    exact h2.trans_le ((pow_le_pow_right₀ logInProof_149.le hc2Impl).trans hlo)
  refine ⟨fun τ => (hdiscInProof_2 τ).1, fun τ => ZeroFreeHalfPlane.InvAntiLeMulOfOneLeRightTheory.oneStrictBound_5 (hdiscInProof_2 τ).2.1 hAddBound_15 hK hlt, ?_⟩
  have expInProof_150 : (g.K : ℝ) * g.η ≤ Real.log sc.T := by
    rw [← Real.log_exp ((g.K : ℝ) * g.η)]
    exact Real.log_le_log (Real.exp_pos _) hK
  have hLogBound_41 : 0 ≤ Real.log sc.Y := Real.log_nonneg (by linarith)
  have hMulLeT : (m : ℝ) * ((g.K : ℝ) * g.η) ≤ sc.T := by
    calc (m : ℝ) * ((g.K : ℝ) * g.η) ≤ (m : ℝ) * Real.log sc.Y :=
          mul_le_mul_of_nonneg_left (expInProof_150.trans (Real.log_le_log (by linarith) hTY)) (Nat.cast_nonneg _)
      _ ≤ (sc.n : ℝ) * Real.log sc.Y := mul_le_mul_of_nonneg_right (by exact_mod_cast hmn) hLogBound_41
      _ ≤ sc.T := sc.hLogLeT
  unfold rangeIoi_5
  calc ∑ τ, rangeIoi m (a τ) (a τ) ≤ ∑ sumLeSum : L ≃ₐ[ℚ] L, sc.T := Finset.sum_le_sum fun τ _ =>
        (ZeroFreeHalfPlane.rangeIoiLeMul_2 (hdiscInProof_2 τ).2.1 (hdiscInProof_2 τ).2.2 (hdiscInProof_2 τ).1.1).trans hMulLeT
    _ = Fintype.card w.D * sc.T := by rw [Finset.sum_const, Finset.card_univ, cardIdentity_101 w, nsmul_eq_mul]

theorem rangeEqIdeal (R : QuantitativeNeZeroSubmoduleDepthData w sc c B) {m q : ℕ} [NeZero q] {a a' : MeasurableBddAboveCarrier L} (hc : 1 ≤ c) (hc2Impl : 2 ≤ c)
    (ha : lamInProof w sc c B m a) (ha' : lamInProof w sc c B m a') (hq : IntegralIdentityLogCondition w sc m q) {X : MixedSampleSpace → expIdentity w.D q} (hX : IsUniformLocal X) :
    0 ≤ rangeIoi_5 m a a ∧ rangeIoi_5 m a a ≤ Fintype.card w.D * sc.T ∧ 0 ≤ rangeIoi_5 m a' a' ∧
      rangeIoi_5 m a' a' ≤ Fintype.card w.D * sc.T ∧
      |radius (R.fractionRingAlgebraMap a q X) - √(rangeIoi_5 m a a)| ≤ sc.e ∧ |radius (R.fractionRingAlgebraMap a' q X) - √(rangeIoi_5 m a' a')| ≤ sc.e ∧
      0 ≤ rangeIoi_12 m a a' ∧ |dist (R.fractionRingAlgebraMap a q X) (R.fractionRingAlgebraMap a' q X) - √(rangeIoi_12 m a a')| ≤ 15 * sc.e := by
  obtain ⟨hcTImpl, hIn, hn⟩ := ToListSingletonFoldrNilTheory.algebraMapMapRingHom ha
  obtain ⟨hst, hspImpl, hg⟩ := oneLtCard hc2Impl ha
  obtain ⟨hst', hspImpl_2, hg'⟩ := oneLtCard hc2Impl ha'
  have hx := ToListSingletonFoldrNilTheory.depthGtSubmodule R ha hq hX
  have hx' := ToListSingletonFoldrNilTheory.depthGtSubmodule R ha' hq hX
  have expIdentityBound : ∀ P ∈ (UltrafilterTendstoAtTopRepData.depth sc m).ω.S, ∃ E : Unit × (L ≃ₐ[ℚ] L) → MixedSampleSpace → ZMod ((P : ℕ) ^ (UltrafilterTendstoAtTopRepData.depth sc m).n),
      w.ScCondition P (UltrafilterTendstoAtTopRepData.depth sc m).n (UltrafilterTendstoAtTopRepData.depth sc m).τ E (fun _ => w.submoduleInProof_5 1 X) := by
    intro P hP
    have h := ToListSingletonFoldrNilTheory.zModLePow_3 hc ha hq hX P hP
    rw [← hn] at h
    obtain ⟨E, hE1, hE2Impl⟩ := h
    exact ⟨E, hE1, fun α τ' => (hE2Impl α τ').trans (show sc.τ / 4 ≤ sc.τ by linarith [sc.valuePos_2])⟩
  have hA : ∀ i : Unit × (L ≃ₐ[ℚ] L), MeasurableCondition (UltrafilterTendstoAtTopRepData.depth sc m).n (a i.2) := fun i => by rw [hn]; exact hst i.2
  have hA' : ∀ i : Unit × (L ≃ₐ[ℚ] L), MeasurableCondition (UltrafilterTendstoAtTopRepData.depth sc m).n (a' i.2) := fun i => by rw [hn]; exact hst' i.2
  obtain ⟨h1, h2, h3, h4, h5, h6Impl⟩ := sumNonneg_7 (UltrafilterTendstoAtTopRepData.depth sc m) hcTImpl hIn hA hA' (fun i => hspImpl i.2)
    (fun i => hspImpl_2 i.2) hx hx' expIdentityBound
  have eA : ∑ i : Unit × (L ≃ₐ[ℚ] L), rangeIoi (UltrafilterTendstoAtTopRepData.depth sc m).n (a i.2) (a i.2) = rangeIoi_5 m a a := by
    rw [hn, sumIdentity_294 (fun τ => rangeIoi m (a τ) (a τ))]; rfl
  have factorialBoundTransEq : ∑ i : Unit × (L ≃ₐ[ℚ] L), rangeIoi (UltrafilterTendstoAtTopRepData.depth sc m).n (a' i.2) (a' i.2) = rangeIoi_5 m a' a' := by
    rw [hn, sumIdentity_294 (fun τ => rangeIoi m (a' τ) (a' τ))]; rfl
  have eD : ∑ i : Unit × (L ≃ₐ[ℚ] L), (rangeIoi (UltrafilterTendstoAtTopRepData.depth sc m).n (a i.2) (a i.2) +
      rangeIoi (UltrafilterTendstoAtTopRepData.depth sc m).n (a' i.2) (a' i.2) - 2 * rangeIoi (UltrafilterTendstoAtTopRepData.depth sc m).n (a i.2) (a' i.2)) =
      rangeIoi_12 m a a' := by
    rw [hn, sumIdentity_294 (fun τ => rangeIoi m (a τ) (a τ) + rangeIoi m (a' τ) (a' τ) -
      2 * rangeIoi m (a τ) (a' τ))]
    unfold rangeIoi_12 rangeIoi_5
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
  rw [eA] at h1 h3
  rw [factorialBoundTransEq] at h2 h4
  rw [eD] at h5 h6Impl
  exact ⟨h1, hg, h2, hg', h3, h4, h5, h6Impl⟩

theorem powLeAdd_33 {u N e T : ℝ} (hu : 0 ≤ u) (h : |u - √N| ≤ e) (hN : 0 ≤ N) (cardInProof_125 : N ≤ T ^ 2 / 4) (he : 0 ≤ e)
    (he1 : e ≤ 1) (hT : 100 ≤ T) : |u ^ 2 - N| ≤ e * (T + 1) := by
  have hs : √N ≤ T / 2 := by
    rw [Real.sqrt_le_left (by linarith)]
    linarith
  have hs0 := Real.sqrt_nonneg N
  have hsq := Real.sq_sqrt hN
  rw [abs_le] at h ⊢
  obtain ⟨h1, h2⟩ := h
  have hfac : u ^ 2 - N = (u - √N) * (u + √N) := by linear_combination hsq
  rw [hfac]
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left h2 (add_nonneg hu hs0)]

theorem cardBound_175 {m : ℕ} {a : MeasurableBddAboveCarrier L} (ha : lamInProof w sc c B m a) : 4 * (Fintype.card w.D : ℝ) ≤ sc.T := by
  obtain ⟨-, -, g, ⟨-, -, -, hAlgebraMapLeT⟩, -, -⟩ := ha
  have hdc : (Fintype.card w.D : ℝ) ≤ w.algebraMapInProof := w.cardLeAlgebraMap
  have hT := sc.tEqLeSelfPowLe
  rcases le_or_gt w.algebraMapInProof 25 with h | h
  · linarith
  · have h2 : w.algebraMapInProof ^ 2 ≤ w.algebraMapInProof ^ 10 := pow_le_pow_right₀ (by linarith) (by norm_num)
    nlinarith

theorem lastIdentity (R : QuantitativeNeZeroSubmoduleDepthData w sc c B) {m q : ℕ} [NeZero q] {a a' : MeasurableBddAboveCarrier L} (hc : 1 ≤ c) (hc2Impl : 2 ≤ c)
    (ha : lamInProof w sc c B m a) (ha' : lamInProof w sc c B m a') (hq : IntegralIdentityLogCondition w sc m q) {X : MixedSampleSpace → expIdentity w.D q} (hX : IsUniformLocal X) :
    |radius (R.fractionRingAlgebraMap a q X) ^ 2 - rangeIoi_5 m a a| ≤ sc.e * (sc.T + 1) ∧
      |radius (R.fractionRingAlgebraMap a' q X) ^ 2 - rangeIoi_5 m a' a'| ≤ sc.e * (sc.T + 1) ∧
      |dist (R.fractionRingAlgebraMap a q X) (R.fractionRingAlgebraMap a' q X) ^ 2 - rangeIoi_12 m a a'| ≤ 15 * sc.e * (2 * sc.T + 3) ∧
      dist (R.fractionRingAlgebraMap a q X) (R.fractionRingAlgebraMap a' q X) ≤ √(rangeIoi_12 m a a') + 15 * sc.e ∧ rangeIoi_5 m a a ≤ Fintype.card w.D * sc.T := by
  obtain ⟨g0Impl, dualNumberModel, mInProof_2, hHa_4, n1, n2Impl, d0, d1⟩ := rangeEqIdeal R hc hc2Impl ha ha' hq hX
  have h4 := cardBound_175 ha
  have hT := sc.tEqLeSelfPowLe
  have he := sc.valuePos
  have he1 : sc.e ≤ 1 / 100 := sc.oneDivLeOneDivOfLeLe
  have hNoetherian : rangeIoi_5 m a a ≤ sc.T ^ 2 / 4 := by nlinarith
  have hNB : rangeIoi_5 m a' a' ≤ sc.T ^ 2 / 4 := by nlinarith
  have s1 := powLeAdd_33 (valueNonneg _) n1 g0Impl hNoetherian he.le (by linarith) hT
  have s2 := powLeAdd_33 (valueNonneg _) n2Impl mInProof_2 hNB he.le (by linarith) hT
  have hsA : √(rangeIoi_5 m a a) ≤ sc.T / 2 := by rw [Real.sqrt_le_left (by linarith)]; linarith
  have hsB : √(rangeIoi_5 m a' a') ≤ sc.T / 2 := by rw [Real.sqrt_le_left (by linarith)]; linarith
  have htriImpl : dist (R.fractionRingAlgebraMap a q X) (R.fractionRingAlgebraMap a' q X) ≤ radius (R.fractionRingAlgebraMap a q X) + radius (R.fractionRingAlgebraMap a' q X) := by
    have := dist_triangle (R.fractionRingAlgebraMap a q X) 0 (R.fractionRingAlgebraMap a' q X)
    rw [dist_comm 0 (R.fractionRingAlgebraMap a' q X)] at this
    exact this
  rw [abs_le] at n1 n2Impl d1
  have boundedDegree_140 : √(rangeIoi_12 m a a') ≤ sc.T + 1 := by linarith
  have hDS : rangeIoi_12 m a a' ≤ (2 * sc.T + 2) ^ 2 / 4 := by
    calc rangeIoi_12 m a a' = √(rangeIoi_12 m a a') ^ 2 := (Real.sq_sqrt d0).symm
      _ ≤ (sc.T + 1) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) boundedDegree_140 2
      _ = (2 * sc.T + 2) ^ 2 / 4 := by ring
  have s3Impl := powLeAdd_33 dist_nonneg (abs_le.2 d1) d0 hDS (by linarith) (by linarith) (by linarith)
  refine ⟨s1, s2, ?_, by linarith, dualNumberModel⟩
  calc |dist (R.fractionRingAlgebraMap a q X) (R.fractionRingAlgebraMap a' q X) ^ 2 - rangeIoi_12 m a a'| ≤ 15 * sc.e * (2 * sc.T + 2 + 1) := s3Impl
    _ = 15 * sc.e * (2 * sc.T + 3) := by ring

theorem matrixLePow (R : QuantitativeNeZeroSubmoduleDepthData w sc c B) {m q : ℕ} [NeZero q] {a a' : MeasurableBddAboveCarrier L} (hc : 1 ≤ c)
    (hc2Impl : 2 ≤ c) (ha : lamInProof w sc c B m a) (ha' : lamInProof w sc c B m a') (hq : IntegralIdentityLogCondition w sc m q) {X : MixedSampleSpace → expIdentity w.D q}
    (hX : IsUniformLocal X) : |conePairing (R.fractionRingAlgebraMap a q X) (R.fractionRingAlgebraMap a' q X) - rangeIoi_5 m a a'| ≤ sc.e * sc.T ^ 2 := by
  obtain ⟨s1, s2, s3Impl, -, -⟩ := lastIdentity R hc hc2Impl ha ha' hq hX
  have hT := sc.tEqLeSelfPowLe
  have he := sc.valuePos
  have hip : conePairing (R.fractionRingAlgebraMap a q X) (R.fractionRingAlgebraMap a' q X) = (radius (R.fractionRingAlgebraMap a q X) ^ 2 + radius (R.fractionRingAlgebraMap a' q X) ^ 2 -
      dist (R.fractionRingAlgebraMap a q X) (R.fractionRingAlgebraMap a' q X) ^ 2) / 2 := rfl
  have hG : rangeIoi_5 m a a' = (rangeIoi_5 m a a + rangeIoi_5 m a' a' - rangeIoi_12 m a a') / 2 := by unfold rangeIoi_12; ring
  rw [hip, hG]
  rw [abs_le] at s1 s2 s3Impl ⊢
  have hq2Impl : 16 * sc.T + 24 ≤ sc.T ^ 2 := by nlinarith
  have hk := mul_le_mul_of_nonneg_left hq2Impl he.le
  constructor <;> nlinarith

theorem powLeCard (R : QuantitativeNeZeroSubmoduleDepthData w sc c B) {m q : ℕ} [NeZero q] {a : MeasurableBddAboveCarrier L} (hc : 1 ≤ c) (hc2Impl : 2 ≤ c)
    (ha : lamInProof w sc c B m a) (hq : IntegralIdentityLogCondition w sc m q) {X : MixedSampleSpace → expIdentity w.D q} (hX : IsUniformLocal X) :
    radius (R.fractionRingAlgebraMap a q X) ^ 2 ≤ 2 * Fintype.card w.D * sc.T := by
  obtain ⟨s1, -, -, -, dualNumberModel⟩ := lastIdentity R hc hc2Impl ha ha hq hX
  have hT := sc.tEqLeSelfPowLe
  have he := sc.valuePos
  have hEBound : sc.e * sc.T ≤ 1 := by
    have := mul_le_mul_of_nonneg_right sc.addLeLog (by linarith : (0 : ℝ) ≤ sc.T)
    rwa [div_mul_cancel₀ 1 (by linarith)] at this
  have he1 : sc.e ≤ 1 / 100 := sc.oneDivLeOneDivOfLeLe
  have hd1Impl : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.oneLeCard
  rw [abs_le] at s1
  nlinarith

theorem onePointLeCard (R : QuantitativeNeZeroSubmoduleDepthData w sc c B) {m q : ℕ} [NeZero q] {a a' : MeasurableBddAboveCarrier L} (hc : 1 ≤ c) (hc2Impl : 2 ≤ c)
    (ha : lamInProof w sc c B m a) (ha' : lamInProof w sc c B m a') (hq : IntegralIdentityLogCondition w sc m q) {X : MixedSampleSpace → expIdentity w.D q}
    (hX : IsUniformLocal X) : dist (R.fractionRingAlgebraMap a q X) (R.fractionRingAlgebraMap a' q X) ^ 2 ≤ rangeIoi_12 m a a' + sc.e * sc.T ^ 2 := by
  obtain ⟨-, -, s3Impl, -, -⟩ := lastIdentity R hc hc2Impl ha ha' hq hX
  have hT := sc.tEqLeSelfPowLe
  have he := sc.valuePos
  have hq2Impl : 30 * sc.T + 45 ≤ sc.T ^ 2 := by nlinarith
  have hk := mul_le_mul_of_nonneg_left hq2Impl he.le
  rw [abs_le] at s3Impl
  nlinarith

theorem distLePow_27 (R : QuantitativeNeZeroSubmoduleDepthData w sc c B) {m q : ℕ} [NeZero q] {a a' : MeasurableBddAboveCarrier L} (hc : 1 ≤ c) (hc2Impl : 2 ≤ c)
    (ha : lamInProof w sc c B m a) (ha' : lamInProof w sc c B m a') (hq : IntegralIdentityLogCondition w sc m q) {X : MixedSampleSpace → expIdentity w.D q}
    (hX : IsUniformLocal X) : dist (R.fractionRingAlgebraMap a q X) (R.fractionRingAlgebraMap a' q X) ≤ √(rangeIoi_12 m a a') + sc.e * sc.T ^ 2 := by
  obtain ⟨-, -, -, s4Impl, -⟩ := lastIdentity R hc hc2Impl ha ha' hq hX
  have hT := sc.tEqLeSelfPowLe
  have he := sc.valuePos
  have hq2Impl : 15 ≤ sc.T ^ 2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hq2Impl he.le]

end ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.HstAbsDistSubLeTheory
