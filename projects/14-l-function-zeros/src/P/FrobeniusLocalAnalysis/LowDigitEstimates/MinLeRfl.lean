module
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.LocalResolutionDataLabAlgebraMapData
public import P.GaloisPrimeEstimates.DepthProfiles.IoiLeMvPolynomial

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.IsGaloisIndicatorBiUnionApplyTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ArtinLSeries.ResidueInvariance

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def minLeRfl (E : LocalResolutionData L) (F : ℕ → LocalResolutionData.MvPolynomialSubringCondition L) (r i : ℕ) (τ : L ≃ₐ[ℚ] L) : DepTauCardDepData E.g where
  φ := fun _ => 1
  f := fun t => if t % E.N₁ < E.N₁ - 1 ∧ t / E.N₁ < E.intermediateFieldAlgebraicClosure then F (min i r) τ (t / E.N₁) else 0
  hOneBound_4 := fun _ => le_rfl
  φ_one := fun _ _ => rfl

theorem minIdentity_24 (E : LocalResolutionData L) (F : ℕ → LocalResolutionData.MvPolynomialSubringCondition L) (r i : ℕ) (τ : L ≃ₐ[ℚ] L) (t : ℕ) :
    (minLeRfl E F r i τ).f t =
      if t % E.N₁ < E.N₁ - 1 ∧ t / E.N₁ < E.intermediateFieldAlgebraicClosure then F (min i r) τ (t / E.N₁) else 0 := rfl

theorem oneIdentity_298 (E : LocalResolutionData L) (F : ℕ → LocalResolutionData.MvPolynomialSubringCondition L) (r i : ℕ) (τ : L ≃ₐ[ℚ] L) (t : ℕ) :
    (minLeRfl E F r i τ).φ t = 1 := rfl

theorem addIffSub_3 {N j t : ℕ} (hN : 0 < N) :
    (j * N ≤ t ∧ t < j * N + (N - 1)) ↔ (t / N = j ∧ t % N < N - 1) := by
  have e := Nat.div_add_mod t N
  have hm := Nat.mod_lt t hN
  have e3Impl : j * N = N * j := mul_comm _ _
  constructor
  · rintro ⟨h1, h2⟩
    have hd : t / N = j := by
      refine Nat.div_eq_of_lt_le h1 ?_
      have h3 : t < j * N + N := by omega
      simpa [Nat.succ_mul, add_mul] using h3
    refine ⟨hd, ?_⟩
    rw [hd] at e
    omega
  · rintro ⟨hd, h2⟩
    rw [hd] at e
    omega

theorem rangeIdentity_289 (E : LocalResolutionData L) (f : LocalResolutionData.MvPolynomialSubringCondition L) (τ : L ≃ₐ[ℚ] L) (k : ℕ) (μ : ℝ) :
    (∑ t ∈ Finset.range E.g.K, if k < (if t % E.N₁ < E.N₁ - 1 ∧ t / E.N₁ < E.intermediateFieldAlgebraicClosure then f τ (t / E.N₁) else 0)
      then (1 : ℝ≥0) * (E.g.tendstoGtElimDistinct t).indicator 1 μ else 0) =
    ∑ j ∈ Finset.range E.intermediateFieldAlgebraicClosure, if k < f τ j then (E.framePre_2 j).indicator 1 μ else 0 := by
  have hN : 0 < E.N₁ := by have := E.hLe_11; omega
  rw [E.valuationIdentityIdentity_5, ← Finset.sum_fiberwise_of_maps_to (t := Finset.range E.intermediateFieldAlgebraicClosure) (g := fun t => t / E.N₁)
    (fun t ht => by
      rw [Finset.mem_range] at ht ⊢
      exact Nat.div_lt_of_lt_mul ht)]
  beta_reduce
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  have hpiece : (E.framePre_2 j).indicator (1 : ℝ → ℝ≥0) μ = ∑ t ∈ E.framePre j, (E.g.tendstoGtElimDistinct t).indicator 1 μ := by
    unfold LocalResolutionData.framePre_2
    exact Finset.indicator_biUnion_apply _ _ (fun a _ b _ hab => E.g.disjointInProof_2 hab) μ
  have hmem : ∀ t, t ∈ E.framePre j ↔ (t / E.N₁ = j ∧ t % E.N₁ < E.N₁ - 1) := fun t => by
    unfold LocalResolutionData.framePre
    have e1 : (j + 1) * E.N₁ - 1 = j * E.N₁ + (E.N₁ - 1) := by
      rw [add_mul, one_mul]
      omega
    rw [Finset.mem_Ico, e1]
    exact addIffSub_3 hN
  have hsub : E.framePre j ⊆ (Finset.range (E.N₁ * E.intermediateFieldAlgebraicClosure)).filter (fun t => t / E.N₁ = j) := by
    intro t ht
    obtain ⟨hd, hm⟩ := (hmem t).1 ht
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨?_, hd⟩
    have e := Nat.div_add_mod t E.N₁
    rw [hd] at e
    have h1 : E.N₁ * (j + 1) ≤ E.N₁ * E.intermediateFieldAlgebraicClosure := Nat.mul_le_mul_left _ hj
    have e2 : E.N₁ * (j + 1) = E.N₁ * j + E.N₁ := by ring
    omega
  rw [← Finset.sum_subset hsub ?_]
  · rw [hpiece]
    split_ifs with hk
    · refine Finset.sum_congr rfl fun t ht => ?_
      obtain ⟨hd, hm⟩ := (hmem t).1 ht
      have hA : t % E.N₁ < E.N₁ - 1 ∧ t / E.N₁ < E.intermediateFieldAlgebraicClosure := ⟨hm, by rw [hd]; exact hj⟩
      rw [if_pos hA, hd, if_pos hk, one_mul]
    · refine Finset.sum_eq_zero fun t ht => ?_
      obtain ⟨hd, hm⟩ := (hmem t).1 ht
      have hA : t % E.N₁ < E.N₁ - 1 ∧ t / E.N₁ < E.intermediateFieldAlgebraicClosure := ⟨hm, by rw [hd]; exact hj⟩
      rw [if_pos hA, hd, if_neg hk]
  · intro t ht hnot
    rw [Finset.mem_filter] at ht
    have hm : ¬ t % E.N₁ < E.N₁ - 1 := fun hm => hnot ((hmem t).2 ⟨ht.2, hm⟩)
    rw [if_neg (show ¬ (t % E.N₁ < E.N₁ - 1 ∧ t / E.N₁ < E.intermediateFieldAlgebraicClosure) from fun h => hm h.1)]
    simp

theorem labEqIdealInclusion (E : LocalResolutionData L) {m r : ℕ} {F : ℕ → LocalResolutionData.MvPolynomialSubringCondition L} (hF : E.SubmoduleLenCondition m r F) :
    ∃ lab : ℕ → (L ≃ₐ[ℚ] L), ∀ (n : ℕ) (ϑ : ℝ), n = r → (E.P : ℝ) * (1 - 1 / E.sc.T) ≤ ϑ →
      ∃ C : LabLogPosExpSizeLeData E.g m n lab ϑ, ∀ i ≤ n, C.coneAckMembershipNe i = E.idealInclusion (F i) := by
  classical
  obtain ⟨hF0, hFs, hIntermediateFieldIdentity_3⟩ := hF
  choose! lab jjImpl hjj hstepImpl using hFs
  refine ⟨lab, fun n ϑ hn hValuePos_4 => ?_⟩
  have hN : 0 < E.N₁ := by have := E.hLe_11; omega
  have hIcoInclusion : Real.exp (((E.N₁ - 1 : ℕ) : ℝ) * E.g.η) ≤ ϑ := by
    have hη := E.g.hValuePos_2
    have h1 : ((E.N₁ - 1 : ℕ) : ℝ) * E.g.η ≤ 1 / 50 := by
      have h0 : ((E.N₁ - 1 : ℕ) : ℝ) ≤ E.N₁ := by exact_mod_cast Nat.sub_le _ _
      nlinarith [E.hMulBound_4]
    have h2 : Real.exp (1 / 50 : ℝ) ≤ 2 := by
      have h := Real.abs_exp_sub_one_sub_id_le (x := 1 / 50) (by rw [abs_le]; constructor <;> norm_num)
      rw [abs_le] at h
      nlinarith [h.2]
    have hT : (1 : ℝ) / E.sc.T ≤ 1 / 100 := by
      rw [div_le_div_iff₀ (by linarith [E.sc.tEqLeSelfPowLe]) (by norm_num)]
      linarith [E.sc.tEqLeSelfPowLe]
    have hP : (5 : ℝ) ≤ (E.P : ℝ) := by exact_mod_cast E.mBound
    calc Real.exp (((E.N₁ - 1 : ℕ) : ℝ) * E.g.η) ≤ Real.exp (1 / 50) := Real.exp_le_exp.2 h1
      _ ≤ 2 := h2
      _ ≤ (E.P : ℝ) * (1 - 1 / E.sc.T) := by nlinarith
      _ ≤ ϑ := hValuePos_4
  refine ⟨{
      S := fun i τ => minLeRfl E F r i τ
      l := fun i => jjImpl i * E.N₁
      Lw := fun _ => E.N₁ - 1
      commRingCatIdentity := fun _ _ _ => rfl
      valuationLeOne_2 := ?_
      yEqZero := ?_
      logPos := fun _ _ => hIcoInclusion
      lab_3 := ?_
      hAddIdentity_2 := ?_ }, ?_⟩
  · intro i τ t
    simp only [minIdentity_24]
    split_ifs
    · exact hIntermediateFieldIdentity_3 _ (min_le_right _ _) _ _
    · exact Nat.zero_le _
  · intro τ t
    simp only [minIdentity_24, Nat.zero_min, hF0]
    simp
  · intro i hi t
    have hir : i < r := by omega
    have hjk := hjj i hir
    have hw : (jjImpl i * E.N₁ ≤ t ∧ t < jjImpl i * E.N₁ + (E.N₁ - 1)) ↔ (t / E.N₁ = jjImpl i ∧ t % E.N₁ < E.N₁ - 1) :=
      addIffSub_3 hN
    simp only [minIdentity_24, min_eq_left (show i + 1 ≤ r by omega), min_eq_left hir.le, hstepImpl i hir,
      Function.update_self, Function.update_apply, hw]
    clear hstepImpl hIntermediateFieldIdentity_3 hw
    split_ifs <;> simp_all <;> omega
  · intro i hi τ' hτ'
    have hir : i < r := by omega
    funext t
    simp only [minIdentity_24, min_eq_left (show i + 1 ≤ r by omega), min_eq_left hir.le, hstepImpl i hir,
      Function.update_apply, if_neg hτ']
  · intro i hi
    funext τ k μ
    simp only [LabLogPosExpSizeLeData.coneAckMembershipNe, DepTauCardDepData.of_applyInProof, LocalResolutionData.idealInclusion, minIdentity_24, oneIdentity_298,
      min_eq_left (show i ≤ r by omega)]
    exact rangeIdentity_289 E (F i) τ k μ

end ArtinLSeries.IsGaloisIndicatorBiUnionApplyTheory

end
