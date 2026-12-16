module
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.AttachDifNeg
public import P.GaloisReductionEstimates.RationalPointHeights.BoundedDegreeMembership
public import P.GaloisGeometryBaseChange.MatrixMoveHeightBounds.IsRatExt
public import P.GaloisReductionEstimates.EquivariantFamilies.YIdentity
public import P.GaloisReductionEstimates.CoordinateRenamings.MatrixBound
public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.MvPolynomialLog2

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem foldrIdentity_12 {K : Type} [Field K] (W : GaussianGeometry K) {ι : Type} {Γ : ι → Type}
    {Z : ∀ j, MixedSampleSpace → Γ j} {I : ι → Finset MixedAlphabetIndex} (hDepPos_3 : ∀ j, DependsOn (Z j) (I j : Set MixedAlphabetIndex))
    (hd : Pairwise fun j k => Disjoint (I j) (I k)) (l : List ι) (hl : l.Nodup) :
    entropyFiltration W (fun ω (j : {j // j ∈ l}) => Z j.1 ω) = List.foldr (· ⊞₂ ·) 0 (l.map fun j => entropyFiltration W (Z j)) := by
  classical
  induction l with
  | nil =>
    rw [List.map_nil, List.foldr_nil, ← valueEqZero_20 (W := W) ()]
    exact leAntisymmSetoidBoundEq (fun _ _ _ => funext fun j => absurd j.2 (by simp)) fun _ _ _ => rfl
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    have hdl : DependsOn (fun ω (j : {j // j ∈ l}) => Z j.1 ω) (l.toFinset.biUnion I : Set MixedAlphabetIndex) := by
      intro x y hxy
      funext j
      exact hDepPos_3 j.1 fun i hi => hxy i (Finset.mem_coe.2 (Finset.mem_biUnion.2
        ⟨j.1, List.mem_toFinset.2 j.2, Finset.mem_coe.1 hi⟩))
    have hdis : Disjoint (I a) (l.toFinset.biUnion I) := by
      rw [Finset.disjoint_biUnion_right]
      intro j hj
      exact hd fun h => hl.1 (h ▸ List.mem_toFinset.1 hj)
    rw [List.map_cons, List.foldr_cons, ← ih hl.2, ← (entropyFiltration_pair_and_orthogonal_of_indep (W := W) (indepInProof (hDepPos_3 a) hdl hdis)).1]
    apply leAntisymmSetoidBoundEq
    · intro ω ω' e
      simp only [pairVariables, Prod.ext_iff] at e
      funext ⟨j, hj⟩
      rcases List.mem_cons.1 hj with rfl | hj'
      · exact e.1
      · exact congrFun e.2 ⟨j, hj'⟩
    · intro ω ω' e
      exact Prod.ext (congrFun e ⟨a, by simp⟩) (funext fun j => congrFun e ⟨j.1, List.mem_cons_of_mem a j.2⟩)

private theorem locGt_14 {ι : Type} [Fintype ι] {Γ : ι → Type} {Z : ∀ j, MixedSampleSpace → Γ j}
    (hL : ∀ j, Loc (Z j)) : Loc fun ω j => Z j ω := by
  classical
  choose I hI using hL
  refine ⟨Finset.univ.biUnion I, fun x y hxy => funext fun j => hI j fun i hi => hxy i ?_⟩
  exact Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ j, Finset.mem_coe.1 hi⟩)

private theorem distIdentity_107 (w : PairMemDomUpperData L) (p : valuationSubringInProof L) {x x' : PartitionPath MixedAlphabetIndex} (hx : x.IsFinitelySupportedFiltration) (hx' : x'.IsFinitelySupportedFiltration)
    (t : ℝ≥0) : dist ((w.surjectiveIffValuation p).isUnitIffEval (t • w.W.F x)) ((w.surjectiveIffValuation p).isUnitIffEval (t • w.W.F x')) =
      t * dist (w.W.F x) (w.W.F x') := by
  by_cases ht : t = 0
  · subst ht
    rw [((w.surjectiveIffValuation p).integralIdentityIdentity (w.W.F x) (w.W.F x)).2.2.2.1,
      ((w.surjectiveIffValuation p).integralIdentityIdentity (w.W.F x') (w.W.F x)).2.2.2.1]
    simp
  · have htposImpl : (0 : ℝ) < t := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht)
    obtain ⟨K, hK⟩ := hx
    obtain ⟨K', hK'⟩ := hx'
    have hxs : (x.dilate t).IsFinitelySupportedFiltration := ⟨K, hK.evalIff htposImpl⟩
    have hxs' : (x'.dilate t).IsFinitelySupportedFiltration := ⟨K', hK'.evalIff htposImpl⟩
    have hsx := w.W.scale t x ht ⟨K, hK⟩
    have hSupportIdentity_10 := w.W.scale t x' ht ⟨K', hK'⟩
    rw [← hsx, ← hSupportIdentity_10, w.toSubmoduleMaskElimMaskData.distIdentity_22 p hxs hxs', xIdentity_3 (w.W.normIdentity hxs).1,
      xIdentity_3 (w.W.normIdentity hxs').1, hsx, hSupportIdentity_10, RadialMetricAction.distIdentity]

private theorem sumLeFoldr (w : PairMemDomUpperData L) (p : valuationSubringInProof L) {n : (w.surjectiveIffValuation p).T.toLatticeSystem.X}
    (hn : (w.surjectiveIffValuation p).integralIdentity n = 0) {N : ℕ} {Γ : Type} {Z : Fin N → MixedSampleSpace → Γ} {I : Fin N → Finset MixedAlphabetIndex}
    (hd : Pairwise fun j k => Disjoint (I j) (I k)) (hDepPos_3 : ∀ j, DependsOn (Z j) (I j : Set MixedAlphabetIndex))
    (l : List (Fin N)) (hl : l.Nodup) :
    (l.map fun j => (w.surjectiveIffValuation p).b (entropyFiltration w.W (Z j)) n).sum ≤
      (w.surjectiveIffValuation p).b ((l.map fun j => entropyFiltration w.W (Z j)).foldr (· ⊞₂ ·) 0) n := by
  induction l with
  | nil => simp [GeometryPlace.boundedDegreeMvPolynomial_7]
  | cons a l ih =>
    have hl' := List.nodup_cons.mp hl
    have ht : entropyFiltration w.W (fun ω (j : {j // j ∈ l}) => Z j.1 ω) =
        (l.map fun j => entropyFiltration w.W (Z j)).foldr (· ⊞₂ ·) 0 := foldrIdentity_12 w.W hDepPos_3 hd l hl'.2
    have lamInProof_78 : Loc (Z a) := ⟨I a, hDepPos_3 a⟩
    have hLLeLam : Loc (fun ω (j : {j // j ∈ l}) => Z j.1 ω) := by
      refine ⟨Finset.univ.biUnion I, fun x y hxy => funext fun j => hDepPos_3 j.1 fun i hi => hxy i ?_⟩
      exact Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨j.1, Finset.mem_univ _, Finset.mem_coe.1 hi⟩)
    have hb := addBound_73 (w.surjectiveIffValuation p) (w.W.normIdentity (setoidKer lamInProof_78)).1 (w.W.normIdentity (setoidKer hLLeLam)).1
      (distIdentity_107 w p (setoidKer lamInProof_78) (setoidKer hLLeLam)) hn
    have hb' : (w.surjectiveIffValuation p).b (entropyFiltration w.W (Z a)) n + (w.surjectiveIffValuation p).b (entropyFiltration w.W (fun ω (j : {j // j ∈ l}) => Z j.1 ω)) n ≤
        (w.surjectiveIffValuation p).b (entropyFiltration w.W (Z a) ⊞₂ entropyFiltration w.W (fun ω (j : {j // j ∈ l}) => Z j.1 ω)) n := hb
    have hihImpl := ih hl'.2
    rw [← ht] at hihImpl
    rw [List.map_cons, List.sum_cons, List.map_cons, List.foldr_cons, ← ht]
    linarith

theorem mulLeDist (w : PairMemDomUpperData L) (p : valuationSubringInProof L) (n : (w.surjectiveIffValuation p).T.toLatticeSystem.X) (hn : (w.surjectiveIffValuation p).integralIdentity n = 0)
    {N : ℕ} {Γ : Type} [Fintype Γ] (Y : Fin N → MixedSampleSpace → Γ) (hY : IsUniformLocal fun ω j => Y j ω) {θ T ε : ℝ} (hT : 0 ≤ T)
    (hcard : Real.log (Fintype.card Γ) ≤ T) (hε : 0 < ε) (hSubMemPow : ε ≤ 1)
    (hθ : ∀ j, θ ≤ (w.surjectiveIffValuation p).b (entropyFiltration w.W (Y j)) n) :
    N * θ ≤ (√(N * T) + 10 * N * ε) * dist n L2Point.o +
      10 ^ 6 * w.algebraMapInProof * (N : ℝ) ^ 2 * (T + 1) / ε * Real.log (100 * N * (T + 1) / ε ^ 2) := by
  classical
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  obtain ⟨hPullEqCover, overIndep_2⟩ := iffCardSubmoduleIndep.mp hY
  have hLoc : ∀ j, Loc (Y j) := fun j => (hPullEqCover j).1
  have hBlockTriangularEqBy : Loc (fun ω j => Y j ω) := locGt_14 hLoc
  have hHt : H (fun ω j => Y j ω) = N * Real.log (Fintype.card Γ) := by
    rw [hY.H, Fintype.card_fun, Fintype.card_fin]
    push_cast
    rw [Real.log_pow]
  have prodMulDistribHprod : boxSum (Finset.univ : Finset (Fin N)) (fun j => entropyFiltration w.W (Y j)) = entropyFiltration w.W (fun ω j => Y j ω) := by
    rw [← yIdentity w.W overIndep_2 hLoc]
    unfold normLeBoundedContinuousFunction
    simp
  obtain ⟨g, I, hd, hDepPos_3⟩ := overIndep_2.pairwiseGtDisjoint
  set n' := (w.aevalEqValuationSubring p).shiftBoundSubtype g n
  have hn' : (w.surjectiveIffValuation p).integralIdentity n' = 0 := by
    rw [← hn]
    exact (w.aevalEqValuationSubring p).integralIdentity g n.pt.2
  have hlist := sumLeFoldr w p hn' hd hDepPos_3 (Finset.univ : Finset (Fin N)).toList (Finset.nodup_toList _)
  have e1 : ∀ j, (w.surjectiveIffValuation p).b (entropyFiltration w.W (moveVar g (Y j))) n' = (w.surjectiveIffValuation p).b (entropyFiltration w.W (Y j)) n := fun j => by
    rw [← locIdentity g (hLoc j), GaussianGeometry.arithmeticActionLeftMulMatrix]
    exact w.toSubmoduleMaskElimMaskData.sumCongrEq p g _ n
  have e2 : g • boxSum Finset.univ (fun j => entropyFiltration w.W (Y j)) =
      ((Finset.univ : Finset (Fin N)).toList.map fun j => entropyFiltration w.W (moveVar g (Y j))).foldr (· ⊞₂ ·) 0 := by
    rw [spanIdentity_2]
    unfold boxSum
    congr 1
    apply List.map_congr_left
    intro j _
    exact locIdentity g (hLoc j)
  simp only [e1] at hlist
  rw [Finset.sum_map_toList, ← e2, GaussianGeometry.arithmeticActionLeftMulMatrix, w.toSubmoduleMaskElimMaskData.sumCongrEq p g _ n, prodMulDistribHprod] at hlist
  have h0 : (entropyFiltration w.W (fun ω j => Y j ω)).firstMoment = 0 := (w.W.normIdentity (setoidKer hBlockTriangularEqBy)).1
  have hnb : radius (entropyFiltration w.W (fun ω j => Y j ω)) ≤ √(N * T) := by
    have h2 := radius_sq_entropyFiltration_eq_entropy (W := w.W) hY.1
    rw [hHt] at h2
    rw [← Real.sqrt_sq (valueNonneg _), h2]
    apply Real.sqrt_le_sqrt
    exact mul_le_mul_of_nonneg_left hcard (by positivity)
  have hdn : 0 ≤ dist n L2Point.o := dist_nonneg
  have hbv : (w.surjectiveIffValuation p).b (entropyFiltration w.W (fun ω j => Y j ω)) n ≤ √(N * T) * dist n L2Point.o := by
    calc (w.surjectiveIffValuation p).b (entropyFiltration w.W (fun ω j => Y j ω)) n ≤ |(w.surjectiveIffValuation p).b (entropyFiltration w.W (fun ω j => Y j ω)) n| :=
          le_abs_self _
      _ ≤ radius (entropyFiltration w.W (fun ω j => Y j ω)).shiftByNegFirstMoment * dist n L2Point.o := (w.surjectiveIffValuation p).distBound_13 _ n
      _ = radius (entropyFiltration w.W (fun ω j => Y j ω)) * dist n L2Point.o := by rw [xIdentity_3 h0]
      _ ≤ √(N * T) * dist n L2Point.o := mul_le_mul_of_nonneg_right hnb hdn
  have hθs : N * θ ≤ ∑ j : Fin N, (w.surjectiveIffValuation p).b (entropyFiltration w.W (Y j)) n := by
    have := Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin N))) => hθ j)
    simpa using this
  have hAlgebraMapLeT : 0 ≤ w.algebraMapInProof := le_trans (by positivity) w.cardLeAlgebraMap
  have hPowIdentity_131 : 0 < ε ^ 2 := by positivity
  have differentiableOnEqExp : 0 ≤ Real.log (100 * N * (T + 1) / ε ^ 2) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ hPowIdentity_131]
    nlinarith
  have hAlgebraMapIdentity_79 : 0 ≤ 10 ^ 6 * w.algebraMapInProof * (N : ℝ) ^ 2 * (T + 1) / ε * Real.log (100 * N * (T + 1) / ε ^ 2) :=
    mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hAlgebraMapLeT) (by positivity))
      (by linarith)) hε.le) differentiableOnEqExp
  have hε0 : 0 ≤ 10 * N * ε * dist n L2Point.o := by positivity
  have hexpImpl : (√(N * T) + 10 * N * ε) * dist n L2Point.o = √(N * T) * dist n L2Point.o + 10 * N * ε * dist n L2Point.o := by
    ring
  linarith

end ZeroFreeHalfPlane.Field.QuantitativeImpl
