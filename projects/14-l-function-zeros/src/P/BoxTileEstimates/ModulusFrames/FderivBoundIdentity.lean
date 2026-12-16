module

public import P.BoxTileEstimates.ModulusFrames.Frame
public import P.GaloisPrimeEstimates.ScaleParameters.SpanUniv
public import P.BoxTileEstimates.TiledBoxFamilies.SpanIdentity
public import P.GaloisPrimeEstimates.ScaleParameters.RangeIoi
public import P.GaloisPrimeEstimates.ScaleParameters.RangeIoiLeMul
public import P.GaloisPrimeEstimates.ModulusChanges.CardStrictBound
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.SubmoduleElimZMod

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.MeanDisjointFilterTheory.DisjointFilterToNNRealZeroTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

theorem mvPolynomialIdentity_260 {g : TendstoFinsetSumCondition} (sc : UltrafilterTendstoAtTopRepData) (s : DepTauCardDepData g) (hf : ∀ i, s.f i ≤ sc.n) {P : ℕ}
    (hP : 3 * Real.exp (g.K * g.η) ≤ P) :
    s.mvPolynomialInProof_4 (g.β * Real.exp (g.K * g.η)) (expInProof_25 sc g) P = s.rangeExp_2 := by
  have hβ := g.hValuePos
  have hη := g.hValuePos_2
  have hE := Real.exp_pos ((g.K : ℝ) * g.η)
  have hP0 : (0 : ℝ) < P := lt_of_lt_of_le (by positivity) hP
  unfold DepTauCardDepData.mvPolynomialInProof_4 DepTauCardDepData.rangeExp_2 expInProof_25
  rw [Finset.filter_true_of_mem]
  · refine Finset.sum_congr rfl fun i hi => ?_
    have hILeK : i < g.K := Finset.mem_range.mp hi
    have hexpImpl : Real.exp ((i : ℝ) * g.η) ≤ Real.exp (g.K * g.η) := by
      apply Real.exp_le_exp.2
      have : (i : ℝ) ≤ g.K := by exact_mod_cast hILeK.le
      nlinarith
    have hfi : (s.f i : ℝ) ≤ sc.n := by exact_mod_cast hf i
    have hEi : 0 ≤ g.β * Real.exp ((i : ℝ) * g.η) := mul_nonneg hβ.le (Real.exp_pos _).le
    have h1 : (s.f i : ℝ) * (g.β * Real.exp ((i : ℝ) * g.η)) ≤ sc.n * (g.β * Real.exp ((i : ℝ) * g.η)) :=
      mul_le_mul_of_nonneg_right hfi hEi
    have h2 : (sc.n : ℝ) * (g.β * Real.exp ((i : ℝ) * g.η)) ≤ sc.n * (g.β * Real.exp (g.K * g.η)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexpImpl hβ.le) (Nat.cast_nonneg _)
    have hle : (s.f i : ℝ) * (g.β * Real.exp ((i : ℝ) * g.η)) ≤ sc.n * g.β * Real.exp (g.K * g.η) := by
      have e : (sc.n : ℝ) * (g.β * Real.exp (g.K * g.η)) = sc.n * g.β * Real.exp (g.K * g.η) := by ring
      linarith
    rw [min_eq_left hle]
  · intro i _
    have h1 : 3 * (g.β * Real.exp (g.K * g.η)) / P ≤ g.β := by
      rw [div_le_iff₀ hP0]
      nlinarith
    have h2 : g.β ≤ g.β * Real.exp ((i : ℝ) * g.η) := by
      have : 1 ≤ Real.exp ((i : ℝ) * g.η) := Real.one_le_exp (by positivity)
      nlinarith
    linarith

theorem evalIffEqZero_2 {g : TendstoFinsetSumCondition} (s : DepTauCardDepData g) (hi : ℝ) (P : ℕ) : s.mvPolynomialInProof_4 hi 0 P = 0 := by
  unfold DepTauCardDepData.mvPolynomialInProof_4
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [min_eq_right (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg g.hValuePos.le (Real.exp_pos _).le)), mul_zero]

theorem finitePlaceEqFinrank {g : TendstoFinsetSumCondition} (s : DepTauCardDepData g) : s.BelowInProof (g.β * Real.exp (g.K * g.η)) := by
  intro i hi _ _
  have h1 : (i : ℝ) + 1 ≤ g.K := by exact_mod_cast Nat.succ_le_of_lt hi
  have h2 : ((i : ℝ) + 1) * g.η ≤ g.K * g.η := mul_le_mul_of_nonneg_right h1 g.hValuePos_2.le
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h2) g.hValuePos.le

theorem cardBound_17 (w : PairMemDomUpperData) {sc : UltrafilterTendstoAtTopRepData} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ}
    [∀ α, NeZero (q α)] {a : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.AtTopMeasureCondition sc (q α) (a α)) {g : TendstoFinsetSumCondition}
    (ht : ∀ α, g.LamCondition (a α)) {z : ℝ} (hz : sc.n * (g.K * g.η) ≤ z) (he : 100 * sc.e * sc.T ≤ 1)
    (X : ∀ α, MixedSampleSpace → ZMod (q α)) (hX : IsUniformLocal fun ω α => X α ω) :
    radius (w.spanUniv_2 J X) ≤ √(Fintype.card σ * (z + 1)) := by
  obtain ⟨hU, hI⟩ := (iffCardSubmoduleIndep (E := fun α ω => X α ω)).mp hX
  have hc : ∀ α, ((J α).Y (X α)).firstMoment = 0 ∧ IsFixedByStabilizer (X α) ((J α).Y (X α)) :=
    fun α => ⟨(J α).mean _ (hU α), (J α).fix _ (hU α)⟩
  obtain ⟨-, hn, -⟩ := zMod_8 hI hc hc
  have hper : ∀ α, radius ((J α).Y (X α)) ^ 2 ≤ z + 1 := by
    intro α
    have h1 := PairMemDomUpperData.AtTopMeasureCondition.rangeIoiLeMul w (J α) (hU α)
    have h2 := rangeIoiLeMul_2 (n := sc.n) (ht α) (J α).le_one (J α).of_applyInProof.1
    have h3 := le_abs_self (radius ((J α).Y (X α)) ^ 2 - rangeIoi sc.n (a α) (a α))
    linarith
  have h2 : radius (w.spanUniv_2 J X) ^ 2 ≤ Fintype.card σ * (z + 1) := by
    rw [show w.spanUniv_2 J X = boxSum Finset.univ (fun α => (J α).Y (X α)) from rfl, hn]
    calc _ ≤ ∑ _α : σ, (z + 1) := Finset.sum_le_sum fun α _ => hper α
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  calc radius (w.spanUniv_2 J X) = √(radius (w.spanUniv_2 J X) ^ 2) := (Real.sqrt_sq (valueNonneg _)).symm
    _ ≤ _ := Real.sqrt_le_sqrt h2

variable (w : PairMemDomUpperData) {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)]

theorem zModEqSubmoduleMatrix {N : ℕ} (Ω : σ → ℕ) (P : Nat.Primes) (X : ∀ k : σ × Fin N, MixedSampleSpace → ZMod (q k.1))
    (hX : IsUniformLocal fun ω k => X k ω) (r : σ × Fin N → ℝ≥0) (k : σ × Fin N) :
    (r k • entropyFiltration w.A.toGaussianGeometry (fun ω => (((X k ω).val : ZMod (P : ℕ)), (X k ω).val / Ω k.1))).firstMoment = 0 ∧
      IsFixedByStabilizer (X k) (r k • entropyFiltration w.A.toGaussianGeometry (fun ω => (((X k ω).val : ZMod (P : ℕ)), (X k ω).val / Ω k.1))) ∧
      Loc (fun ω => (((X k ω).val : ZMod (P : ℕ)), (X k ω).val / Ω k.1)) ∧
      IsDeterminedBy (fun ω => (((X k ω).val : ZMod (P : ℕ)), (X k ω).val / Ω k.1)) (X k) := by
  obtain ⟨hU, -⟩ := (iffCardSubmoduleIndep (E := fun k ω => X k ω)).mp hX
  have hfunImpl : IsDeterminedBy (fun ω => (((X k ω).val : ZMod (P : ℕ)), (X k ω).val / Ω k.1)) (X k) := by
    intro ω ω' h
    dsimp only
    rw [h]
  have hL : Loc (fun ω => (((X k ω).val : ZMod (P : ℕ)), (X k ω).val / Ω k.1)) := Loc.rootSharpMordellConjecture (hU k).1 hfunImpl
  have hm : (entropyFiltration w.A.toGaussianGeometry (fun ω => (((X k ω).val : ZMod (P : ℕ)), (X k ω).val / Ω k.1))).firstMoment = 0 :=
    (w.A.toGaussianGeometry.normIdentity (setoidKer hL)).1
  refine ⟨by rw [L2Filtration.mulIdentity_2, hm, mul_zero], (submoduleMatrixIsClosed _).1.smul _ _ ((submoduleMatrix_3 hL).mono hfunImpl), hL, hfunImpl⟩

theorem fderivBoundEqSpan (N : ℕ) (t : ℝ) (Ω : σ → ℕ) (P : Nat.Primes) (A : Finset σ)
    (X : ∀ k : σ × Fin N, MixedSampleSpace → ZMod (q k.1)) (hX : IsUniformLocal fun ω k => X k ω) :
    w.fderivBound N t Ω P A X = boxSum Finset.univ fun k : σ × Fin N =>
      (if k.1 ∈ A then t else 0).toNNReal • entropyFiltration w.A.toGaussianGeometry
        (fun ω => (((X k ω).val : ZMod (P : ℕ)), (X k ω).val / Ω k.1)) := by
  classical
  obtain ⟨-, hI⟩ := (iffCardSubmoduleIndep (E := fun k ω => X k ω)).mp hX
  have hc : ∀ k : σ × Fin N, IsPolarToInvariants ((if k.1 ∈ A then t else 0).toNNReal • entropyFiltration w.A.toGaussianGeometry
        (fun ω => (((X k ω).val : ZMod (P : ℕ)), (X k ω).val / Ω k.1))) ∧
      IsFixedByStabilizer (X k) ((if k.1 ∈ A then t else 0).toNNReal • entropyFiltration w.A.toGaussianGeometry
        (fun ω => (((X k ω).val : ZMod (P : ℕ)), (X k ω).val / Ω k.1))) := by
    intro k
    obtain ⟨h1, h2, -, -⟩ := zModEqSubmoduleMatrix w Ω P X hX (fun k => (if k.1 ∈ A then t else 0).toNNReal) k
    exact ⟨matrixCondition_4 w.A.prod h1, h2⟩
  obtain ⟨K, hK, hmem, -⟩ := matrixConditionMembership hI hc
  have hsplit : (Finset.univ : Finset (σ × Fin N)) =
      Finset.univ.filter (fun k : σ × Fin N => k.1 ∈ A) ∪ Finset.univ.filter (fun k : σ × Fin N => ¬ k.1 ∈ A) :=
by
    ext k
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
    exact em _
  rw [hsplit, spanIdentity_58 hK (Finset.disjoint_filter.2 fun _ _ h1 h2 => h2 h1) (fun k _ => hmem k)]
  have h0 : boxSum (Finset.univ.filter fun k : σ × Fin N => ¬ k.1 ∈ A) (fun k : σ × Fin N =>
      (if k.1 ∈ A then t else 0).toNNReal • entropyFiltration w.A.toGaussianGeometry
        (fun ω => (((X k ω).val : ZMod (P : ℕ)), (X k ω).val / Ω k.1))) = 0 := by
    rw [spanIdentity (v := fun _ => (0 : w.A.M.F)) fun k hk => by
      rw [if_neg (Finset.mem_filter.mp hk).2, Real.toNNReal_zero, RadialMetricAction.valueEqZero_3]]
    exact spanEqZero_6 _
  rw [h0, boxEqTop]
  unfold PairMemDomUpperData.fderivBound
  exact spanIdentity fun k hk => by rw [if_pos (Finset.mem_filter.mp hk).2]

theorem fderivBoundIdentity (N : ℕ) {t : ℝ} (ht : 0 ≤ t) (Ω : σ → ℕ) (P : Nat.Primes) (A : Finset σ)
    (X : ∀ k : σ × Fin N, MixedSampleSpace → ZMod (q k.1)) (hX : IsUniformLocal fun ω k => X k ω) {z : ℝ}
    (hz0Impl : 0 ≤ z) (hq : ∀ α, Real.log (q α) ≤ z) :
    radius (w.fderivBound N t Ω P A X) ≤ t * √(Fintype.card σ * N * z) := by
  classical
  rw [fderivBoundEqSpan w N t Ω P A X hX]
  obtain ⟨hU, hI⟩ := (iffCardSubmoduleIndep (E := fun k ω => X k ω)).mp hX
  have hc := fun k => zModEqSubmoduleMatrix w Ω P X hX (fun k => (if k.1 ∈ A then t else 0).toNNReal) k
  obtain ⟨-, hn, -⟩ := zMod_8 hI (fun k => ⟨(hc k).1, (hc k).2.1⟩) (fun k => ⟨(hc k).1, (hc k).2.1⟩)
  have hper : ∀ k : σ × Fin N, radius ((if k.1 ∈ A then t else 0).toNNReal • entropyFiltration w.A.toGaussianGeometry
      (fun ω => (((X k ω).val : ZMod (P : ℕ)), (X k ω).val / Ω k.1))) ^ 2 ≤ t ^ 2 * z := by
    intro k
    obtain ⟨-, -, hL, hfunImpl⟩ := hc k
    have expInProof_149 := logIdentityCardBoundLe (hU k).1 hfunImpl
    have hH2 : H (X k) ≤ Real.log (Fintype.card (ZMod (q k.1))) := ZeroFreeHalfPlane.logBound_3 (hU k).1
    rw [ZMod.card] at hH2
    have hMap_2 : radius (entropyFiltration w.A.toGaussianGeometry (fun ω => (((X k ω).val : ZMod (P : ℕ)), (X k ω).val / Ω k.1))) ^ 2 ≤ z := by
      rw [radius_sq_entropyFiltration_eq_entropy hL]; linarith [hq k.1]
    have hs : (((if k.1 ∈ A then t else 0).toNNReal : ℝ≥0) : ℝ) ≤ t := by
      split_ifs <;> simp [ht]
    have hs0 : (0 : ℝ) ≤ ((if k.1 ∈ A then t else 0).toNNReal : ℝ≥0) := NNReal.coe_nonneg _
    rw [valuationIdentity_3, mul_pow]
    have hs2Impl : (((if k.1 ∈ A then t else 0).toNNReal : ℝ≥0) : ℝ) ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ hs0 hs 2
    exact mul_le_mul hs2Impl hMap_2 (sq_nonneg _) (sq_nonneg _)
  have h2 : radius (boxSum Finset.univ fun k : σ × Fin N => (if k.1 ∈ A then t else 0).toNNReal • entropyFiltration w.A.toGaussianGeometry
      (fun ω => (((X k ω).val : ZMod (P : ℕ)), (X k ω).val / Ω k.1))) ^ 2 ≤
        (t * √(Fintype.card σ * N * z)) ^ 2 := by
    rw [hn]
    calc _ ≤ ∑ _k : σ × Fin N, t ^ 2 * z := Finset.sum_le_sum fun k _ => hper k
      _ = t ^ 2 * (Fintype.card σ * N * z) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
          push_cast; ring
      _ = (t * √(Fintype.card σ * N * z)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity)]
  calc _ = √(radius (boxSum Finset.univ fun k : σ × Fin N => (if k.1 ∈ A then t else 0).toNNReal •
        entropyFiltration w.A.toGaussianGeometry (fun ω => (((X k ω).val : ZMod (P : ℕ)), (X k ω).val / Ω k.1))) ^ 2) :=
        (Real.sqrt_sq (valueNonneg _)).symm
    _ ≤ √((t * √(Fintype.card σ * N * z)) ^ 2) := Real.sqrt_le_sqrt h2
    _ = t * √(Fintype.card σ * N * z) := Real.sqrt_sq (mul_nonneg ht (Real.sqrt_nonneg _))

end ArtinLSeries.MeanDisjointFilterTheory.DisjointFilterToNNRealZeroTheory
