module

public import P.RationalPointApproximation.PlaceApproximation.DisjointBiUnionLeftDisjoint
public import P.FrobeniusLocalAnalysis.IntegralBasisDigits.Sector
public import P.FrobeniusLocalAnalysis.IntegralBasisDigits.AppStep
public import P.GaloisReductionEstimates.FiltrationReduction.DistBound
public import P.GaloisReductionEstimates.FiltrationReduction.ResIdentity

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LamDenseIsDenseLamData.SqrtDivSelfStripTheory
open ArithmeticProofFramework RadialMetricAction IsCompleteCAT0 ResidueGeometry ZeroFreeHalfPlane.Field ArtinLSeries.LamDenseIsDenseLamData.PeelDisjointOfSubsetRightTheory

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : SubmoduleMaskElimMaskData L} {c : ExtSpecSubgroupEquivToExtData h.toExt} {p : valuationSubringInProof L}
  (S : LamDenseIsDenseLamData h c p)

theorem polynomialIdentityEqResidue (t : ℝ≥0) (x : h.W.M.F) : S.polynomialIdentity (t • x) = t • S.polynomialIdentity x := S.res.resIdentity t x

theorem tendstoGtRes (x : h.W.M.F) : radius (S.polynomialIdentity x) = radius x := (S.res.resIdentity_2 x).2

theorem distBound_38 (x x' : h.W.M.F) : dist (S.polynomialIdentity x) (S.polynomialIdentity x') ≤ dist x x' := S.res.distBound_9 x x'

theorem distLeMatrix (x x' : h.W.M.F) :
    dist (S.polynomialIdentity (x ⊞₂ x')) (S.polynomialIdentity x ⊞₂ S.polynomialIdentity x') ^ 2 ≤ 2 * (conePairing (S.polynomialIdentity x) (S.polynomialIdentity x') - conePairing x x') := by
  have := distLeMatrix_8 S.res x x'
  rwa [L2Filtration.matrixIdentity_23 (FiniteMassSubmoduleSystem.matrixEqRange.trans S.res.hOneIdentity_5), L2Filtration.matrixIdentity_23 (FiniteMassSubmoduleSystem.matrixEqRange.trans h.W.mass),
    (S.res.resIdentity_2 x).1, (S.res.resIdentity_2 x').1, sub_sub_sub_cancel_right] at this

theorem addBound_19 (x y : h.W.M.F) : radius (x ⊞₂ y) ≤ radius x + radius y := by
  have := distBound x y 0 0
  rwa [boxEqTop] at this

theorem matrixIdentity_1182 {v : S.R.F} {g : mixedRenamingGroup} (hvImpl : g • v = v) (x : h.W.M.F) :
    conePairing v (S.polynomialIdentity (g • x)) = conePairing v (S.polynomialIdentity x) := by
  rw [polynomialIdentityEqRes S, ← matrixIdentity_11 g v (S.polynomialIdentity x), hvImpl]

theorem zModLePow_6 {𝒢 : Set (h.W.M.F × h.W.M.F)} {A : ℝ≥0} {ρ γ : ℝ} (hS : Indep S 𝒢 A ρ γ)
    (h𝒢 : ∀ (g : renamingGroup MixedAlphabetIndex) (y u : h.W.M.F), (y, u) ∈ 𝒢 → (g • y, g • u) ∈ 𝒢) {y u z : h.W.M.F}
    (hyuImpl : (y, u) ∈ 𝒢) (minpolyInProof_4 : IsPolarToInvariants y) {I I' : Finset MixedAlphabetIndex} (hd : Disjoint I I') (toExtInProof_21 : RenamingDisjointCondition I y)
    (toExtInProof_24 : RenamingDisjointCondition I' z) (v : S.R.F) (polynomialInProof_118 : RenamingDisjointCondition I' v) (hz : z.firstMoment = 0)
    (N : ℕ) (hN : 1 ≤ N) (hγ : 0 ≤ γ) (hAddLeFoldl : 2 * N * (radius y + radius z) ≤ ρ)
    (natAddInProof_5 : subringPadicAlgCl h.toExt (ρ / (2 * N)) (γ / (4 * N * ρ)) y) (toExtInProof_20 : subringPadicAlgCl h.toExt (ρ / (2 * N)) (γ / (4 * N * ρ)) z) :
    conePairing (S.polynomialIdentity (y ⊞₂ z)) v ≤ conePairing (S.polynomialIdentity z) v + radius v * (radius y / √N + 4 * N * √(N * γ)) := by
  haveI := h.toExt.isDense
  obtain ⟨F⟩ := finsuppIdentity hd toExtInProof_21
  set o := γ / (4 * N * ρ) with heightOneSpectrumValuationIdentity
  have inlInr : (0 : ℝ) < N := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hy0 : 0 ≤ radius y := dist_nonneg
  have hz0Impl : 0 ≤ radius z := dist_nonneg
  have hv0Impl : 0 ≤ radius v := dist_nonneg
  have hρ : 0 ≤ ρ := le_trans (by positivity) hAddLeFoldl
  have ho : 0 ≤ o := by positivity
  have hSubIdentity_8 : ρ * o ≤ γ / 4 := by
    rcases eq_or_lt_of_le hρ with h0 | hpos
    · rw [← h0, zero_mul]; linarith
    · rw [heightOneSpectrumValuationIdentity, show ρ * (γ / (4 * N * ρ)) = γ / (4 * N) by field_simp [hpos.ne'] <;> ring]
      exact div_le_div_of_nonneg_left hγ (by norm_num) (by linarith)
  have hSubmoduleEqBy : N * radius y ≤ ρ / 2 := by nlinarith [mul_nonneg inlInr.le hz0Impl]
  have hzρ : N * radius z ≤ ρ / 2 := by nlinarith [mul_nonneg inlInr.le hy0]
  have hLogLeZ : MatrixDerivationCondition h.toExt ρ z := ⟨hz, by nlinarith [mul_le_mul_of_nonneg_right hN1 hz0Impl]⟩
  have hr : ρ / (2 * N) ≤ ρ := div_le_self hρ (by linarith)
  have hToExtEqBy_6 : subringPadicAlgCl h.toExt ρ o z := by
    obtain ⟨z₀, h1, h2⟩ := toExtInProof_20
    exact ⟨z₀, h1.mono hr, h2⟩
  have hSumMemRange : ∀ n : ℕ, radius (F.P n) ≤ n * radius y := by
    intro n
    induction n with
    | zero => simp [DependsOnMeasureCondition.valueEqZero_37, radius]
    | succ n ih =>
      rw [DependsOnMeasureCondition.addIdentity_623]
      calc radius (F.P n ⊞₂ F.c n) ≤ radius (F.P n) + radius (F.c n) := addBound_19 _ _
        _ ≤ n * radius y + radius y := by rw [F.disjointBiUnionLeftEq]; linarith
        _ = ((n + 1 : ℕ) : ℝ) * radius y := by push_cast; ring
  have spanUniv_33 : ∀ (n : ℕ) (t : ℝ≥0), (F.P n ⊞₂ t • z).firstMoment = 0 := by
    intro n t
    rw [L2Filtration.addIdentity, L2Filtration.mulIdentity_2, (F.coneSpanRange minpolyInProof_4 n).1.eNNRealLeBall, hz]; simp
  have finsuppSingle_53 : ∀ (n : ℕ) (t : ℝ≥0), n ≤ N → (t : ℝ) ≤ N → MatrixDerivationCondition h.toExt ρ (F.P n ⊞₂ t • z) := by
    intro n t hn ht
    refine ⟨spanUniv_33 n t, ?_⟩
    have hnN : (n : ℝ) ≤ N := by exact_mod_cast hn
    calc radius (F.P n ⊞₂ t • z) ≤ radius (F.P n) + radius (t • z) := addBound_19 _ _
      _ ≤ n * radius y + t * radius z := by rw [valuationIdentity_3]; linarith [hSumMemRange n]
      _ ≤ N * radius y + N * radius z := by
          nlinarith [mul_le_mul_of_nonneg_right hnN hy0, mul_le_mul_of_nonneg_right ht hz0Impl]
      _ ≤ ρ := by linarith
  have hToExt_4 : ∀ n : ℕ, n ≤ N → ∀ t : ℝ≥0, (t : ℝ) ≤ N →
      conePairing (S.polynomialIdentity (F.P n ⊞₂ t • z)) (S.polynomialIdentity z) ≤ t * radius z ^ 2 + n * (γ + 3 * ρ * o) := by
    intro n
    induction n with
    | zero =>
      intro _ t _
      rw [DependsOnMeasureCondition.valueEqZero_37, xIdentity_98, polynomialIdentityEqResidue, matrixIdentity_4, matrixEqPow, tendstoGtRes]
      simp
    | succ n ih =>
      intro hn t ht
      rw [F.peel minpolyInProof_4 toExtInProof_24 n t]
      have hap : OrderDualCondition h.toExt {F.c n} {F.P n ⊞₂ t • z, z} := by
        refine ⟨1, F.J n, F.K n ∪ I', Finset.disjoint_union_right.2 ⟨(F.disjointInProof_12 n).symm, F.off n⟩,
          fun x hx => ?_, fun x hx => ?_⟩
        · rw [Set.mem_singleton_iff] at hx; subst hx; rw [one_smul]; exact F.overLine n
        · rw [one_smul]
          rcases Set.mem_insert_iff.1 hx with rfl | hx
          · exact F.isClosedBox_2 minpolyInProof_4 toExtInProof_24 n t
          · rw [Set.mem_singleton_iff] at hx; subst hx; exact toExtInProof_24.mono Finset.subset_union_right
      have := hS.strip (F.c n) (F.σ n • u) (h𝒢 _ _ _ hyuImpl) (F.P n ⊞₂ t • z) z
        (finsuppSingle_53 n t (by omega) ht) hLogLeZ hap o ho hToExtEqBy_6
      have := ih (by omega) t ht
      push_cast
      linarith
  set ε := 2 * γ + 9 * (ρ * o) with hε
  have hε0 : 0 ≤ ε := by positivity
  have hmainImpl : ∀ n : ℕ, 1 ≤ n → n < N →
      conePairing (S.polynomialIdentity (F.s z n)) (S.polynomialIdentity (F.a z n)) ≤ n * (radius z ^ 2 + ε) := by
    intro n hn1 hnN
    have hn0Impl : (n : ℝ≥0) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn1
    set m := ((n : ℝ≥0)⁻¹) • F.s z n with hm
    have hValuationIdentity_2 : MatrixDerivationCondition h.toExt ρ m := by
      refine ⟨?_, ?_⟩
      · rw [hm, L2Filtration.mulIdentity_2]; unfold DependsOnMeasureCondition.s; rw [spanUniv_33]; simp
      · rw [hm, valuationIdentity_3]
        unfold DependsOnMeasureCondition.s
        calc (((n : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * radius (F.P n ⊞₂ (n : ℝ≥0) • z)
            ≤ (((n : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * (n * radius y + n * radius z) := by
              gcongr
              calc _ ≤ radius (F.P n) + radius ((n : ℝ≥0) • z) := addBound_19 _ _
                _ ≤ _ := by rw [valuationIdentity_3]; push_cast; linarith [hSumMemRange n]
          _ = radius y + radius z := by
              push_cast; rw [← mul_add, ← mul_assoc, inv_mul_cancel₀ hnR.ne', one_mul]
          _ ≤ ρ := by nlinarith
    have hToExtEqBy_5 : subringPadicAlgCl h.toExt ρ (2 * o) m := by
      obtain ⟨m₀, h1, h2⟩ := F.mulGe natAddInProof_5 toExtInProof_20 hn1
      refine ⟨m₀, h1.mono ?_, h2⟩
      rw [show 2 * (ρ / (2 * N)) = ρ / N by field_simp <;> ring]
      exact div_le_self hρ hN1
    have hap : OrderDualCondition h.toExt {F.c n} {z, m} := by
      refine ⟨1, F.J n, F.K n ∪ I', Finset.disjoint_union_right.2 ⟨(F.disjointInProof_12 n).symm, F.off n⟩,
        fun x hx => ?_, fun x hx => ?_⟩
      · rw [Set.mem_singleton_iff] at hx; subst hx; rw [one_smul]; exact F.overLine n
      · rw [one_smul]
        rcases Set.mem_insert_iff.1 hx with rfl | hx
        · exact toExtInProof_24.mono Finset.subset_union_right
        · rw [Set.mem_singleton_iff] at hx; subst hx
          exact (isClosedInProof _).1.smul _ _ (F.isClosedBox_2 minpolyInProof_4 toExtInProof_24 n n)
    have h1 := hS.strip (F.c n) (F.σ n • u) (h𝒢 _ _ _ hyuImpl) z m hLogLeZ hValuationIdentity_2 hap (2 * o) (by positivity) hToExtEqBy_5
    have h2 := hToExt_4 n hnN.le n (by exact_mod_cast hnN.le)
    rw [hm, polynomialIdentityEqResidue, matrixIdentity_2, matrixIdentity_2, matrixIdentity (S.polynomialIdentity z)] at h1
    change conePairing (S.polynomialIdentity (F.P n ⊞₂ (n : ℝ≥0) • z)) (S.polynomialIdentity z) ≤ _ at h2
    unfold DependsOnMeasureCondition.a DependsOnMeasureCondition.s
    rw [matrixIdentity]
    have e : (((n : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) = (n : ℝ)⁻¹ := by simp
    rw [e] at h1
    unfold DependsOnMeasureCondition.s at h1
    push_cast at h2
    have h3 : (n : ℝ)⁻¹ * conePairing (S.polynomialIdentity (F.c n ⊞₂ z)) (S.polynomialIdentity (F.P n ⊞₂ (n : ℝ≥0) • z)) ≤ radius z ^ 2 + ε := by
      have : (n : ℝ)⁻¹ * conePairing (S.polynomialIdentity (F.P n ⊞₂ (n : ℝ≥0) • z)) (S.polynomialIdentity z) ≤ radius z ^ 2 + (γ + 3 * ρ * o) := by
        calc _ ≤ (n : ℝ)⁻¹ * (n * radius z ^ 2 + n * (γ + 3 * ρ * o)) := by gcongr
          _ = _ := by rw [← mul_add, ← mul_assoc, inv_mul_cancel₀ hnR.ne',    one_mul]
      rw [hε]; linarith
    calc conePairing (S.polynomialIdentity (F.c n ⊞₂ z)) (S.polynomialIdentity (F.P n ⊞₂ (n : ℝ≥0) • z))
        = n * ((n : ℝ)⁻¹ * conePairing (S.polynomialIdentity (F.c n ⊞₂ z)) (S.polynomialIdentity (F.P n ⊞₂ (n : ℝ≥0) • z))) := by
          rw [← mul_assoc, mul_inv_cancel₀ hnR.ne', one_mul]
      _ ≤ n * (radius z ^ 2 + ε) := by gcongr
  set pairIdentity := conePairing v (S.polynomialIdentity (y ⊞₂ z)) with rEqZero
  have hfaImpl : ∀ n : ℕ, conePairing v (S.polynomialIdentity (F.a z n)) = pairIdentity := by
    intro n
    rw [F.closureIdentity toExtInProof_24 n, matrixIdentity_1182 S (F.aevalEqU polynomialInProof_118 n)]
  set κ := radius v * √(ε / 2) with hκ
  have hValueNonneg_22 : 0 ≤ κ := by positivity
  have hscImpl : ∀ (q : ℝ≥0) (x : h.W.M.F), conePairing v (S.polynomialIdentity (q • x)) = q * conePairing v (S.polynomialIdentity x) := by
    intro q x
    rw [polynomialIdentityEqResidue, matrixIdentity_2]
  have hstepImpl : ∀ n : ℕ, 1 ≤ n → n < N →
      conePairing v (S.polynomialIdentity (F.s z n)) + pairIdentity - (n + 1) * κ ≤ conePairing v (S.polynomialIdentity (F.s z (n + 1))) := by
    intro n hn1 hnN
    set q : ℝ≥0 := ((n + 1 : ℕ) : ℝ≥0)⁻¹ with hq
    have hqv : (q : ℝ) = 1 / ((n : ℝ) + 1) := by rw [hq]; push_cast; ring
    have hq1Impl : (q : ℝ) * (n + 1) = 1 := by rw [hqv]; field_simp
    have hq0Impl : 0 ≤ (q : ℝ) := q.2
    have hLeTransIdentity : (q : ℝ) * q * n ≤ 1 / 4 := by
      have e : (q : ℝ) * q * n = n / (((n : ℝ) + 1) ^ 2) := by rw [hqv]; field_simp
      rw [e, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [sq_nonneg ((n : ℝ) - 1)]
    have hsplit : q • F.s z (n + 1) = q • F.s z n ⊞₂ q • F.a z n := by
      rw [F.addIdentity_504 minpolyInProof_4 toExtInProof_24 n, boxIdentity]
    have hD : dist (S.polynomialIdentity (q • F.s z n ⊞₂ q • F.a z n)) (S.polynomialIdentity (q • F.s z n) ⊞₂ S.polynomialIdentity (q • F.a z n)) ≤
        √(ε / 2) := by
      have h1 := distLeMatrix S (q • F.s z n) (q • F.a z n)
      rw [polynomialIdentityEqResidue, polynomialIdentityEqResidue, matrixIdentity_9, matrixIdentity_9, F.matrixEqPow_14 minpolyInProof_4 toExtInProof_24 n] at h1
      have h2 := hmainImpl n hn1 hnN
      rw [polynomialIdentityEqResidue S q (F.s z n), polynomialIdentityEqResidue S q (F.a z n)]
      have h3 : dist (S.polynomialIdentity (q • F.s z n ⊞₂ q • F.a z n)) (q • S.polynomialIdentity (F.s z n) ⊞₂ q • S.polynomialIdentity (F.a z n)) ^ 2 ≤
          ε / 2 := by
        calc _ ≤ 2 * (q * q * conePairing (S.polynomialIdentity (F.s z n)) (S.polynomialIdentity (F.a z n)) - q * q * (n * radius z ^ 2)) := h1
          _ ≤ 2 * (q * q * (n * (radius z ^ 2 + ε)) - q * q * (n * radius z ^ 2)) := by gcongr
          _ = 2 * ((q : ℝ) * q * n) * ε := by ring
          _ ≤ 2 * (1 / 4) * ε := by gcongr
          _ = ε / 2 := by ring
      exact le_trans (le_abs_self _) (Real.abs_le_sqrt h3)
    have hA : conePairing v (S.polynomialIdentity (q • F.s z n) ⊞₂ S.polynomialIdentity (q • F.a z n)) - κ ≤ conePairing v (S.polynomialIdentity (q • F.s z (n + 1))) := by
      rw [hsplit]
      have h1 := abs_le.1 (matrixLeDist_2 v (S.polynomialIdentity (q • F.s z n ⊞₂ q • F.a z n))
        (S.polynomialIdentity (q • F.s z n) ⊞₂ S.polynomialIdentity (q • F.a z n)))
      have h2 : radius v * dist (S.polynomialIdentity (q • F.s z n ⊞₂ q • F.a z n)) (S.polynomialIdentity (q • F.s z n) ⊞₂ S.polynomialIdentity (q • F.a z n)) ≤ κ :=
        mul_le_mul_of_nonneg_left hD hv0Impl
      linarith [h1.1]
    have hB := matrixBound v (S.polynomialIdentity (q • F.s z n)) (S.polynomialIdentity (q • F.a z n))
    rw [hscImpl, hscImpl, hfaImpl] at hB
    rw [hscImpl] at hA
    have H : (q : ℝ) * conePairing v (S.polynomialIdentity (F.s z n)) + q * pairIdentity - κ ≤ q * conePairing v (S.polynomialIdentity (F.s z (n + 1))) := by linarith
    have H2 := mul_le_mul_of_nonneg_left H (show (0 : ℝ) ≤ (n : ℝ) + 1 by positivity)
    have e1 : ((n : ℝ) + 1) * (q * conePairing v (S.polynomialIdentity (F.s z (n + 1)))) = conePairing v (S.polynomialIdentity (F.s z (n + 1))) := by
      rw [← mul_assoc, mul_comm ((n : ℝ) + 1), hq1Impl, one_mul]
    have e2 : ((n : ℝ) + 1) * (q * conePairing v (S.polynomialIdentity (F.s z n)) + q * pairIdentity - κ) =
        conePairing v (S.polynomialIdentity (F.s z n)) + pairIdentity - (n + 1) * κ := by
      linear_combination (conePairing v (S.polynomialIdentity (F.s z n)) + pairIdentity) * hq1Impl
    linarith
  have hValueNonneg_35 : ∀ n : ℕ, 1 ≤ n → n ≤ N → (n : ℝ) * pairIdentity - (n : ℝ) ^ 2 * κ ≤ conePairing v (S.polynomialIdentity (F.s z n)) := by
    intro n hn1
    induction n, hn1 using Nat.le_induction with
    | base => intro _; rw [F.unfoldEqInProof z, hfaImpl]; push_cast; linarith
    | succ n hn1 ih =>
      intro hn
      have h1 := hstepImpl n hn1 (by omega)
      have h2 := ih (by omega)
      have h3 : (0 : ℝ) ≤ n * κ := mul_nonneg (Nat.cast_nonneg n) hValueNonneg_22
      push_cast
      nlinarith
  have hEvalEqNorm := hValueNonneg_35 N hN le_rfl
  have hInlInrDistinct : (N : ℝ≥0) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have realInProof_33 : (N : ℝ) ≠ 0 := inlInr.ne'
  set subsetAdjoinInlMem := ((N : ℝ≥0)⁻¹) • F.s z N with hmN
  have integerInProof_16 : ((N : ℝ≥0)⁻¹) • ((N : ℝ≥0) • z) = z := by
    rw [smul_smul, inv_mul_cancel₀ hInlInrDistinct, one_smul]
  have hdist : dist subsetAdjoinInlMem z ≤ radius y / √N := le_of_eq <| by
    have e := F.distEqPow_10 minpolyInProof_4 toExtInProof_24 N
    have e2 : dist (F.s z N) ((N : ℝ≥0) • z) = √N * radius y := by
      rw [← Real.sqrt_sq dist_nonneg, e, Real.sqrt_mul (by positivity), Real.sqrt_sq hy0]
    calc dist subsetAdjoinInlMem z = dist (((N : ℝ≥0)⁻¹) • F.s z N) (((N : ℝ≥0)⁻¹) • ((N : ℝ≥0) • z)) := by rw [integerInProof_16]
      _ = (N : ℝ)⁻¹ * (√N * radius y) := by rw [RadialMetricAction.distIdentity, e2]; simp
      _ = √N / N * radius y := by ring
      _ = radius y / √N := by rw [Real.sqrt_div_self']; ring
  have hupImpl : conePairing v (S.polynomialIdentity subsetAdjoinInlMem) ≤ conePairing v (S.polynomialIdentity z) + radius v * (radius y / √N) := by
    have h1 := matrixLeDist v (S.polynomialIdentity subsetAdjoinInlMem) (S.polynomialIdentity z)
    have h2 : radius v * dist (S.polynomialIdentity subsetAdjoinInlMem) (S.polynomialIdentity z) ≤ radius v * (radius y / √N) :=
      mul_le_mul_of_nonneg_left ((distBound_38 S subsetAdjoinInlMem z).trans hdist) hv0Impl
    linarith
  have hlowImpl : pairIdentity - N * κ ≤ conePairing v (S.polynomialIdentity subsetAdjoinInlMem) := by
    rw [hmN, hscImpl]
    have e : (((N : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) = (N : ℝ)⁻¹ := by simp
    rw [e]
    calc pairIdentity - N * κ = (N : ℝ)⁻¹ * (N * pairIdentity - N ^ 2 * κ) := by field_simp <;> ring
      _ ≤ (N : ℝ)⁻¹ * conePairing v (S.polynomialIdentity (F.s z N)) := by gcongr
  have hLogFactorial : N * κ ≤ radius v * (4 * N * √(N * γ)) := by
    have hs : √(ε / 2) ≤ 4 * √(N * γ) := by
      have h1 : ε / 2 ≤ 16 * (N * γ) := by rw [hε]; nlinarith
      calc √(ε / 2) ≤ √(16 * (N * γ)) := Real.sqrt_le_sqrt h1
        _ = 4 * √(N * γ) := by
          rw [Real.sqrt_mul (by norm_num), show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hκ]
    calc (N : ℝ) * (radius v * √(ε / 2)) ≤ N * (radius v * (4 * √(N * γ))) := by gcongr
      _ = radius v * (4 * N * √(N * γ)) := by ring
  rw [matrixIdentity, matrixIdentity (S.polynomialIdentity z)]
  linarith

end ArtinLSeries.LamDenseIsDenseLamData.SqrtDivSelfStripTheory
