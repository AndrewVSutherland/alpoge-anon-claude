module

public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.IndicatorOfNotMemIfNeg
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.ElimLeCard
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.TopBound
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.ZModLePow
public import P.GaloisPrimeEstimates.ScaleParameters.SpanLePow

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData.DivMulCancelRightSumProductTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem leTransMulLeMulRight (E : LocalResolutionData L) {m r r' q : ℕ} (h : E.NumberFieldCloseLogHeightSetupData m r q) (hr : r' ≤ r) : E.NumberFieldCloseLogHeightSetupData m r' q :=
  ⟨h.1, le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right E.p.1.P.prop.pos hr)) h.2.1, h.2.2⟩

theorem topBound_8 (E : LocalResolutionData L) {m r q : ℕ} (h : E.NumberFieldCloseLogHeightSetupData m r q) : (q : ℝ) ≤ E.top := by
  have hOneBound_29 : 0 < E.Υ := pow_pos E.p.1.P.prop.pos _
  rcases h.2.2 with h' | h'
  · exact_mod_cast (Nat.le_mul_of_pos_right q hOneBound_29).trans h'
  · exact_mod_cast h'.le

open Classical in
theorem disjointUnionBound_2 (E : LocalResolutionData L) (f : MvPolynomialSubringCondition L) (V : (L ≃ₐ[ℚ] L) × ℕ) : E.univRange f V ≤ E.disjointUnionImpl f := by
  unfold univRange disjointUnionImpl
  rw [← Finset.sum_product' (f := fun τ j => f τ j)]
  exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

def artinLSeriesLocalResolutionData_8 (f : MvPolynomialSubringCondition L) : PrimesResLargeErrData L := fun τ j k => if k < f τ j then 1 else 0

theorem idealInclusionIdentity_21 (E : LocalResolutionData L) (f : MvPolynomialSubringCondition L) : E.coneAckMembershipNe (artinLSeriesLocalResolutionData_8 f) = E.idealInclusion f := by
  funext τ k μ
  unfold coneAckMembershipNe idealInclusion artinLSeriesLocalResolutionData_8
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp

theorem spanLeSum {Y : Type} [MetricSpace Y] [RadialMetricAction Y] [IsCompleteCAT0 Y] {κ : Type} (s : Finset κ)
    (u : κ → Y) : radius (boxSum s u) ≤ ∑ i ∈ s, radius (u i) := by
  unfold boxSum
  rw [← Finset.sum_map_toList]
  generalize s.toList = l
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (ZeroFreeHalfPlane.SqrtLeLeftSqrtNonnegTheory.addBound_19 _ _).trans (add_le_add le_rfl ih)

theorem polynomialIdentityLeCard_3 : ∃ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
    ∀ {ν : Type} [Fintype ν] [DecidableEq ν] (m : ℕ) (a : ν → MeasurableBddAboveCarrier L) (q : ν → ℕ) [∀ i, NeZero (q i)]
      (X : ∀ i, MixedSampleSpace → expIdentity E.w.D (q i)), (∀ i, E.MatrixPosCardBitsData m (a i) (q i)) → (∀ i, IsUniformLocal (X i)) →
      radius (E.S.polynomialIdentity (E.spanUniv a q X)) ≤ Fintype.card ν * (2 * E.Z ^ 2) := by
  obtain ⟨c₁, h₁⟩ := NeZeroMeasureTheoryTheory.rangeInclusionLeAdd (L := L)
  obtain ⟨c₂, h₂⟩ := NeZeroMeasureTheoryTheory.powBoundInProof_192 (L := L)
  refine ⟨c₁ + c₂, fun E hE ν _ _ m a q _ X ha hX => ?_⟩
  have hZImpl : (100 : ℝ) ≤ E.Z := E.hZBound
  have hT : (E.sc.T)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [E.sc.tEqLeSelfPowLe])
  have hi : ∀ i, radius (E.ℛ.fractionRingAlgebraMap (a i) (q i) (X i)) ≤ 2 * E.Z ^ 2 := by
    intro i
    rw [← ArtinLSeries.LamDenseIsDenseLamData.SqrtDivSelfStripTheory.tendstoGtRes E.S]
    have hsq := h₁ E (hE.mono (by omega)) m (q i) (a i) (X i) (ha i) (hX i)
    have hg := h₂ E (hE.mono (by omega)) m (a i) (ha i).2.2.2.1 (ha i).2.2.1
    have h0 := valueNonneg (E.rangeInclusion (a i) (q i) (X i))
    have hPowEqLeSelfPow : E.Z ^ 3 + 1 ≤ (2 * E.Z ^ 2) ^ 2 := by nlinarith
    nlinarith
  rw [ArtinLSeries.LamDenseIsDenseLamData.SqrtDivSelfStripTheory.tendstoGtRes E.S]
  unfold spanUniv
  refine (spanLeSum _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ _ fun i _ => hi i).trans ?_
  rw [nsmul_eq_mul, Finset.card_univ]

theorem finrankBoundIdentity_38 (E : LocalResolutionData L) {ι : Type} [Fintype ι] (G : Matrix ι ι ℤ) {r r' : ℕ} (hr : r' ≤ r) {q' : ℕ}
    (W : MixedSampleSpace → expIdentity E.w.D q') {q : ι → ℕ} (X : ∀ i, MixedSampleSpace → expIdentity E.w.D (q i)) (i : ι) (o : MixedSampleSpace)
    (h : E.finrankBound r W o = E.submoduleExpIdentity_6 G r X i o) : E.finrankBound r' W o = E.submoduleExpIdentity_6 G r' X i o := by
  funext d
  have hd := congrArg (ZMod.castHom (pow_dvd_pow E.P hr) (ZMod (E.P ^ r'))) (congrFun h d)
  simpa [finrankBound, submoduleExpIdentity_6, expIdentity_2, Finset.sum_apply, map_sum, map_zsmul, map_intCast,
    ZMod.cast_mul (pow_dvd_pow E.P hr), ZMod.cast_intCast (pow_dvd_pow E.P hr)] using hd

theorem unfoldSumCongrEq_8 (E : LocalResolutionData L) {ι : Type} [Fintype ι] (G : Matrix ι ι ℤ) (r : ℕ) {q q' : ι → ℕ}
    (X : ∀ i, MixedSampleSpace → expIdentity E.w.D (q i)) (X' : ∀ i, MixedSampleSpace → expIdentity E.w.D (q' i)) (i : ι) (o : MixedSampleSpace)
    (h : ∀ j, G i j ≠ 0 → E.finrankBound r (X j) o = E.finrankBound r (X' j) o) : E.submoduleExpIdentity_6 G r X i o = E.submoduleExpIdentity_6 G r X' i o := by
  unfold submoduleExpIdentity_6
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : G i j = 0
  · simp [hj]
  · rw [h j hj]

theorem jIdentity_5 {μ : Type} [DecidableEq μ] {G : Matrix (Option μ) (Option μ) ℤ} (hG : G = 1 ∨ G = matrixInProof_183 μ)
    (i j : Option μ) (h : G i j ≠ 0) : j = i ∨ j = none := by
  rcases hG with rfl | rfl
  · by_contra hc
    push_neg at hc
    exact h (Matrix.one_apply_ne (Ne.symm hc.1))
  · unfold matrixInProof_183 at h
    split_ifs at h with h'
    · rcases h' with h' | h'
      · exact Or.inl h'.symm
      · exact Or.inr h'.2
    · exact absurd rfl h

theorem emptyEqFinrankBound (E : LocalResolutionData L) (r : ℕ) {q : ℕ} (X : MixedSampleSpace → expIdentity E.w.D q) (i : Option Empty) (ω : MixedSampleSpace) :
    E.submoduleExpIdentity_6 1 r (fun _ : Option Empty => X) i ω = E.finrankBound r X ω := by
  cases i with
  | some e => exact e.elim
  | none =>
    have hd : (default : Option Empty) = none := rfl
    simp [submoduleExpIdentity_6, Fintype.sum_option, hd]

theorem matrixLePow_29 (E : LocalResolutionData L) {κ k : ℕ} {N : ℝ} (hN : N ≤ E.Z ^ κ) (x y x' y' : E.S.R.F)
    (hx : dist x x' ≤ (E.Z ^ (k + κ + 4))⁻¹) (hy : dist y y' ≤ (E.Z ^ (k + κ + 4))⁻¹)
    (hnx : radius x ≤ N * (2 * E.Z ^ 2)) (hny : radius y' ≤ N * (2 * E.Z ^ 2))
    (h : conePairing x' y' ≤ (E.Z ^ (k + κ + 4))⁻¹) : conePairing x y ≤ (E.Z ^ k)⁻¹ := by
  have hZImpl : (100 : ℝ) ≤ E.Z := E.hZBound
  set ε := (E.Z ^ (k + κ + 4))⁻¹
  set C := N * (2 * E.Z ^ 2)
  have e1 : conePairing x y ≤ conePairing x y' + C * ε := by
    have := abs_le.1 (matrixLeDist_2 x y y')
    nlinarith [valueNonneg x, dist_nonneg (x := y) (y := y')]
  have e2 : conePairing x y' ≤ conePairing x' y' + C * ε := by
    have h' := matrixLeDist_2 y' x x'
    rw [matrixIdentity y' x, matrixIdentity y' x'] at h'
    have := abs_le.1 h'
    nlinarith [valueNonneg y', dist_nonneg (x := x) (y := x')]
  have hC : 1 + 2 * C ≤ E.Z ^ κ * E.Z ^ 4 := by
    have hPowEqLeTrans_11 : (1 : ℝ) ≤ E.Z ^ κ := one_le_pow₀ (by linarith)
    have : C ≤ E.Z ^ κ * (2 * E.Z ^ 2) := mul_le_mul_of_nonneg_right hN (by positivity)
    have h4 : 1 + 4 * E.Z ^ 2 ≤ E.Z ^ 4 := by
      have hz2 : 10000 ≤ E.Z ^ 2 := by nlinarith
      rw [show E.Z ^ 4 = E.Z ^ 2 * E.Z ^ 2 by ring]
      nlinarith
    have h5 := mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ E.Z ^ κ)
    nlinarith
  have hε : ε = (E.Z ^ k)⁻¹ / (E.Z ^ κ * E.Z ^ 4) := by
    simp only [ε]
    rw [pow_add, pow_add]
    ring
  calc conePairing x y ≤ conePairing x' y' + 2 * C * ε := by linarith
    _ ≤ ε + 2 * C * ε := by linarith
    _ = (E.Z ^ k)⁻¹ * (1 + 2 * C) / (E.Z ^ κ          * E.Z ^ 4) := by rw [hε]; ring
    _ ≤ (E.Z ^ k)⁻¹ := by
        rw [div_le_iff₀ (by positivity)]
        exact mul_le_mul_of_nonneg_left hC (by        positivity)

theorem powBoundInProof_520 (E : LocalResolutionData L) (k : ℕ) (hcR : k + 8 ≤ E.matrixInProof_11) (hZT : E.Z ≤ E.sc.T) :
    E.sc.e * E.sc.T ^ 2 * (E.g.β * E.Z ^ 3) ≤ E.g.β * (E.Z ^ (k + 3))⁻¹ := by
  have hZImpl : (100 : ℝ) ≤ E.Z := E.hZBound
  have hT : (100 : ℝ) ≤ E.sc.T := E.sc.tEqLeSelfPowLe
  have he : E.sc.e ≤ (E.sc.T ^ E.matrixInProof_11)⁻¹ := E.logBound.1.1.1
  have hAddBound_15 : 1 ≤ E.g.β := le_trans (one_le_pow₀ (by linarith)) E.logBound.1.2.2.2.1
  have he0 := E.sc.valuePos
  have hMulEqMulNonneg_6 : E.sc.e * E.sc.T ^ 2 * E.Z ^ (k + 6) ≤ 1 := by
    have h1 : E.Z ^ (k + 6) ≤ E.sc.T ^ (k + 6) := pow_le_pow_left₀ (by linarith) hZT _
    have h2 : E.sc.T ^ (k + 8) ≤ E.sc.T ^ E.matrixInProof_11 := pow_le_pow_right₀ (by linarith) hcR
    have h3 : E.sc.e * E.sc.T ^ E.matrixInProof_11 ≤ 1 := by
      rw [← le_div_iff₀ (by positivity), one_div]; exact he
    calc E.sc.e * E.sc.T ^ 2 * E.Z ^ (k + 6) ≤ E.sc.e * E.sc.T ^ 2 * E.sc.T ^ (k + 6) := by gcongr
      _ = E.sc.e * E.sc.T ^ (k + 8) := by ring
      _ ≤ E.sc.e * E.sc.T ^ E.matrixInProof_11 := by gcongr
      _ ≤ 1 := h3
  have hPowEqPowAdd : (E.Z ^ (k + 3))⁻¹ = E.Z ^ 3 / E.Z ^ (k + 6) := by
    rw [show k + 6 = (k + 3) + 3 by omega, pow_add E.Z (k + 3) 3,
      div_mul_cancel_right₀ (by positivity : E.Z ^ 3 ≠ 0)]
  rw [hPowEqPowAdd]
  have hpos : 0 < E.Z ^ (k + 6) := by positivity
  have h1 : E.sc.e * E.sc.T ^ 2 ≤ 1 / E.Z ^ (k + 6) := by
    rw [le_div_iff₀ hpos]; linarith [hMulEqMulNonneg_6]
  calc E.sc.e * E.sc.T ^ 2 * (E.g.β * E.Z ^ 3) ≤ 1 / E.Z ^ (k + 6) * (E.g.β * E.Z ^ 3) :=
        mul_le_mul_of_nonneg_right h1 (mul_nonneg (by linarith) (by positivity))
    _ = E.g.β * (E.Z ^ 3 / E.Z ^ (k + 6)) := by ring

theorem cardLePow_46 (E : LocalResolutionData L) (k : ℕ) (hβ : 1 ≤ E.g.β) :
    (E.kernelInProof.card : ℝ) * (2 * (E.g.β * (E.Z ^ (k + 3))⁻¹)) ≤ E.g.β * (E.Z ^ k)⁻¹ := by
  have hZImpl : (100 : ℝ) ≤ E.Z := E.hZBound
  have hcard := IsGaloisNeZeroTheory_2.cardLePow_18 E
  have hPowEqPowAdd : (E.Z ^ (k + 3))⁻¹ = (E.Z ^ k)⁻¹ / E.Z ^ 3 := by rw [pow_add, mul_inv, div_eq_mul_inv]
  rw [hPowEqPowAdd]
  have h1 : (E.kernelInProof.card : ℝ) * 2 ≤ E.Z ^ 3 := by nlinarith
  have hk0Impl : 0 < (E.Z ^ k)⁻¹ := by positivity
  rw [show (E.kernelInProof.card : ℝ) * (2 * (E.g.β * ((E.Z ^ k)⁻¹ / E.Z ^ 3))) =
    E.g.β * (E.Z ^ k)⁻¹ * ((E.kernelInProof.card : ℝ) * 2 / E.Z ^ 3) by ring]
  have h2 : (E.kernelInProof.card : ℝ) * 2 / E.Z ^ 3 ≤ 1 := by rw [div_le_one (by positivity)]; exact h1
  exact le_trans (mul_le_mul_of_nonneg_left h2 (mul_nonneg (by linarith) hk0Impl.le)) (le_of_eq (mul_one _))

theorem unfoldLe_4 (E : LocalResolutionData L) (f : MvPolynomialSubringCondition L) (A : Finset ((L ≃ₐ[ℚ] L) × ℕ)) (τ : L ≃ₐ[ℚ] L) (j : ℕ) :
    IsGaloisNeZeroTheory_2.logInProof_65 E f A τ j ≤ f τ j := by
  simp only [IsGaloisNeZeroTheory_2.logInProof_65]
  split_ifs
  · exact le_rfl
  · exact Nat.zero_le _

theorem valueEqZero_699 (E : LocalResolutionData L) (f : MvPolynomialSubringCondition L) (A : Finset ((L ≃ₐ[ℚ] L) × ℕ)) (τ : L ≃ₐ[ℚ] L) {j : ℕ}
    (hj : E.intermediateFieldAlgebraicClosure ≤ j) : IsGaloisNeZeroTheory_2.logInProof_65 E f A τ j = 0 := by
  simp only [IsGaloisNeZeroTheory_2.logInProof_65]
  rw [if_neg (fun h => absurd h.1 (by omega))]

end ArtinLSeries.LocalResolutionData.DivMulCancelRightSumProductTheory

end
