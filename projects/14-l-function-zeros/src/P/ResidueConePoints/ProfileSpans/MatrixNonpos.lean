module

public import P.GaloisResidueFamilies.DepthFamilyConstruction.Depth
public import P.ResidueConePoints.ProfileSpans.SubmoduleZMod
public import P.ResidueConePoints.ProfileSpans.MulEqDiagonal
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.CubeModMod
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.AttachDifNeg
public import P.ResidueConePoints.TransvectionCones.AppIncGt
public import P.ResidueConePoints.ProfileSpans.SqrtBound
public import P.ResidueConePoints.ProfileSpans.SpanRangeIdentity
public import P.Framework.PointHyperplaneModels.ModelAxioms.Isomorphic
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.Matrix

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.EmptyInterDisjointIffInterEqEmptyTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.BijectiveIffHasInverseBijectiveTheory ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.SumIteMemSumUnionTheory

section EvenAevalIdentityValuationData

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D) {n : ℕ}

theorem insertIdentity_8 {κ : Type} [DecidableEq κ] {k : κ} {B : Finset κ} (hKLePow : k ∉ B) (i : κ) :
    insert i (insert k B) = insert i B ∪ (if i = k then ∅ else {k}) ∧
      Disjoint (insert i B) (if i = k then ∅ else {k}) := by
  by_cases h : i = k
  · subst h
    simp
  · rw [if_neg h]
    refine ⟨?_, Finset.disjoint_singleton_right.2 ?_⟩
    · ext l
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton]
      tauto
    · simp [hKLePow, Ne.symm h]

include S in
theorem coneIdentity_11 [NeZero (p ^ n)] {κ T : Type} [Fintype κ] [DecidableEq κ] [Fintype T] [DecidableEq T]
    (a : κ × T → ℕ → ℝ → ℝ≥0) (ha : ∀ i, MeasurableCondition n (a i))
    (hYIdentity_2 : ∀ k l τ, k ≠ l → ZeroFreeHalfPlane.Cone.cardEqT p n (a (k, τ)) (a (l, τ)) = 0)
    {E : T → MixedSampleSpace → ZMod (p ^ n)} (hE : ∀ τ, IsUniformLocal (E τ)) {X : MixedSampleSpace → κ × T → ZMod (p ^ n)} (hX : IsUniformLocal X)
    (k : κ) (B : Finset κ) (hKLePow : k ∉ B) :
    ZeroFreeHalfPlane.Cone.lNeCard S n (fun α => mulEqDiagonal a (insert α.1 (insert k B)) α.2) X =
      ZeroFreeHalfPlane.Cone.lNeCard S n (fun α => mulEqDiagonal a (insert α.1 B) α.2) X ⊞₂
        ZeroFreeHalfPlane.Cone.lNeCard S n (fun α => mulEqDiagonal a (if α.1 = k then ∅ else {k}) α.2) (fieldIdentity k X) := by
  have hs : ∀ (C : κ × T → Finset κ) α, MeasurableCondition n (mulEqDiagonal a (C α) α.2) := fun C α => measurableConditionLam_3 a ha _ _
  have hLinearIndependentGt := fieldIdentityEqCone S k hX (A := fun α => mulEqDiagonal a {k} α.2) (fun α => measurableConditionLam_3 a ha _ _) fun _ _ _ _ _ => le_rfl
  have hU : IsUniformLocal (fieldIdentity k X) := hLinearIndependentGt.1
  set U := ZeroFreeHalfPlane.Cone.lNeCard S n (fun α => mulEqDiagonal a (insert α.1 B) α.2) X with hUdImpl
  set IsAlgebraicSubringCondition := ZeroFreeHalfPlane.Cone.lNeCard S n (fun α => mulEqDiagonal a (if α.1 = k then ∅ else {k}) α.2) (fieldIdentity k X) with coneFieldIdentity
  set ArithmeticActionDenCondition := ZeroFreeHalfPlane.Cone.lNeCard S n (fun α => mulEqDiagonal a (if α.1 = k then ∅ else {k}) α.2) X with coneInProof_56
  set x := ZeroFreeHalfPlane.Cone.lNeCard S n (fun α => mulEqDiagonal a (insert α.1 (insert k B)) α.2) X with hxd
  have hx : x = U ⊞₂ ArithmeticActionDenCondition := by
    rw [hxd, hUdImpl, coneInProof_56, ← ZeroFreeHalfPlane.Cone.addIdentity_18 S (fun α => measurableConditionLam_3 a ha _ _) (fun α => measurableConditionLam_3 a ha _ _) hX]
    congr 1
    funext α
    simp only [Pi.add_apply]
    rw [(insertIdentity_8 hKLePow α.1).1, unionEqAdd_5 a (insertIdentity_8 hKLePow α.1).2]
  have hMatrixIdentity_120 : conePairing U ArithmeticActionDenCondition = 0 := by
    rw [hUdImpl, coneInProof_56, matrixEqCone_8 S a ha hYIdentity_2 hE hX]
    refine Finset.sum_eq_zero fun α _ => ?_
    rw [Finset.disjoint_iff_inter_eq_empty.1 (insertIdentity_8 hKLePow α.1).2, Finset.sum_empty]
  have hQ : conePairing ArithmeticActionDenCondition ArithmeticActionDenCondition = conePairing IsAlgebraicSubringCondition IsAlgebraicSubringCondition := by
    rw [coneInProof_56, coneFieldIdentity, matrixEqCone_8 S a ha hYIdentity_2 hE hX, matrixEqCone_8 S a ha hYIdentity_2 hE hU]
  have hMatrixEqBy_50 : conePairing U IsAlgebraicSubringCondition ≤ 0 := by
    have hVs : ∀ i, insert i B ⊆ (if i = k then Finset.univ else Finset.univ.erase k) := by
      intro i
      by_cases h : i = k
      · rw [if_pos h]
        exact Finset.subset_univ _
      · rw [if_neg h]
        intro l hl
        rw [Finset.mem_erase]
        refine ⟨?_, Finset.mem_univ _⟩
        rintro rfl
        rcases Finset.mem_insert.1 hl with h' | h'
        · exact h h'.symm
        · exact hKLePow h'
    have hVeqImpl : ZeroFreeHalfPlane.Cone.lNeCard S n (fun α => mulEqDiagonal a (if α.1 = k then Finset.univ else Finset.univ.erase k) α.2) X =
        U ⊞₂ ZeroFreeHalfPlane.Cone.lNeCard S n
          (fun α => mulEqDiagonal a ((if α.1 = k then Finset.univ else Finset.univ.erase k) \ insert α.1 B) α.2) X := by
      rw [hUdImpl, ← ZeroFreeHalfPlane.Cone.addIdentity_18 S (fun α => measurableConditionLam_3 a ha _ _) (fun α => measurableConditionLam_3 a ha _ _) hX]
      congr 1
      funext α
      simp only [Pi.add_apply]
      rw [← unionEqAdd_5 a Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (hVs α.1)]
    have hCone_11 := (fieldIdentityEqCone S k hX
      (A := fun α => mulEqDiagonal a (if α.1 = k then Finset.univ else Finset.univ.erase k) α.2) (fun α => measurableConditionLam_3 a ha _ _)
      fun i τ m μ _ => sumIdentitySumLeSumOfSubsetLe a (by rw [if_pos rfl]; exact Finset.subset_univ _) τ m μ).2
    have h0 : conePairing IsAlgebraicSubringCondition (ZeroFreeHalfPlane.Cone.lNeCard S n
        (fun α => mulEqDiagonal a (if α.1 = k then Finset.univ else Finset.univ.erase k) α.2) (fieldIdentity k X)) = 0 := by
      rw [coneFieldIdentity, matrixEqCone_8 S a ha hYIdentity_2 hE hU]
      refine Finset.sum_eq_zero fun α _ => ?_
      by_cases h : α.1 = k
      · rw [if_pos h, if_pos h, Finset.empty_inter, Finset.sum_empty]
      · rw [if_neg h, if_neg h, Finset.disjoint_iff_inter_eq_empty.1
          (Finset.disjoint_singleton_left.2 (Finset.notMem_erase k _)), Finset.sum_empty]
    have hR : 0 ≤ conePairing IsAlgebraicSubringCondition (ZeroFreeHalfPlane.Cone.lNeCard S n
        (fun α => mulEqDiagonal a ((if α.1 = k then Finset.univ else Finset.univ.erase k) \ insert α.1 B) α.2) X) :=
      matrixNonneg_29 S (fun α => measurableConditionLam_3 a ha _ _) (fun α => measurableConditionLam_3 a ha _ _) hU hX
    have prodMulDistribHprod := RadialMetricAction.matrixBound IsAlgebraicSubringCondition U (ZeroFreeHalfPlane.Cone.lNeCard S n
      (fun α => mulEqDiagonal a ((if α.1 = k then Finset.univ else Finset.univ.erase k) \ insert α.1 B) α.2) X)
    rw [← hVeqImpl, ← hCone_11, h0] at prodMulDistribHprod
    rw [matrixIdentity]
    linarith
  have hMatrixEqBy_42 : conePairing IsAlgebraicSubringCondition IsAlgebraicSubringCondition ≤ conePairing x IsAlgebraicSubringCondition := by
    have hsplit : x = ZeroFreeHalfPlane.Cone.lNeCard S n (fun α => mulEqDiagonal a {k} α.2) X ⊞₂
        ZeroFreeHalfPlane.Cone.lNeCard S n (fun α => mulEqDiagonal a ((insert α.1 (insert k B)).erase k) α.2) X := by
      rw [hxd, ← ZeroFreeHalfPlane.Cone.addIdentity_18 S (fun α => measurableConditionLam_3 a ha _ _) (fun α => measurableConditionLam_3 a ha _ _) hX]
      congr 1
      funext α
      simp only [Pi.add_apply]
      rw [← unionEqAdd_5 a (Finset.disjoint_singleton_left.2 (Finset.notMem_erase k _)), ← Finset.insert_eq,
        Finset.insert_erase (Finset.mem_insert_of_mem (Finset.mem_insert_self k B))]
    have h1 : conePairing IsAlgebraicSubringCondition (ZeroFreeHalfPlane.Cone.lNeCard S n (fun α => mulEqDiagonal a {k} α.2) (fieldIdentity k X)) = conePairing IsAlgebraicSubringCondition IsAlgebraicSubringCondition := by
      rw [coneFieldIdentity, matrixEqCone_8 S a ha hYIdentity_2 hE hU, matrixEqCone_8 S a ha hYIdentity_2 hE hU]
      refine Finset.sum_congr rfl fun α _ => ?_
      by_cases h : α.1 = k <;> simp [h]
    have hR : 0 ≤ conePairing IsAlgebraicSubringCondition (ZeroFreeHalfPlane.Cone.lNeCard S n (fun α => mulEqDiagonal a ((insert α.1 (insert k B)).erase k) α.2) X) :=
      matrixNonneg_29 S (fun α => measurableConditionLam_3 a ha _ _) (fun α => measurableConditionLam_3 a ha _ _) hU hX
    have prodMulDistribHprod := RadialMetricAction.matrixBound IsAlgebraicSubringCondition (ZeroFreeHalfPlane.Cone.lNeCard S n (fun α => mulEqDiagonal a {k} α.2) X)
      (ZeroFreeHalfPlane.Cone.lNeCard S n (fun α => mulEqDiagonal a ((insert α.1 (insert k B)).erase k) α.2) X)
    rw [← hsplit, ← hLinearIndependentGt.2, h1] at prodMulDistribHprod
    rw [matrixIdentity x IsAlgebraicSubringCondition]
    linarith
  have hnx : radius x ^ 2 = radius U ^ 2 + conePairing IsAlgebraicSubringCondition IsAlgebraicSubringCondition := by
    rw [hx, RadialMetricAction.powEqMatrix, hMatrixIdentity_120, ← matrixEqPow ArithmeticActionDenCondition, hQ]
    ring
  have hxU : conePairing x U = radius U ^ 2 := by
    rw [hx, matrixIdentity, Top.powIdentity_79, hMatrixIdentity_120, add_zero]
  have hy : radius (U ⊞₂ IsAlgebraicSubringCondition) ^ 2 = radius U ^ 2 + conePairing IsAlgebraicSubringCondition IsAlgebraicSubringCondition + 2 * conePairing U IsAlgebraicSubringCondition := by
    rw [RadialMetricAction.powEqMatrix, ← matrixEqPow IsAlgebraicSubringCondition]
  have hxy := RadialMetricAction.matrixBound x U IsAlgebraicSubringCondition
  apply Top.xEqY_35
  · linarith
  · linarith

include S in
theorem matrixNonpos_15 [NeZero (p ^ n)] {κ T : Type} [Fintype κ] [DecidableEq κ] [Fintype T] [DecidableEq T]
    (a : κ × T → ℕ → ℝ → ℝ≥0) (ha : ∀ i, MeasurableCondition n (a i))
    (hYIdentity_2 : ∀ k l τ, k ≠ l → ZeroFreeHalfPlane.Cone.cardEqT p n (a (k, τ)) (a (l, τ)) = 0) {Δ : Type} [Fintype Δ] {Z : MixedSampleSpace → Δ}
    (hZImpl : IsUniformLocal Z) (E' : Unit × T → MixedSampleSpace → ZMod (p ^ n)) (hEImpl : IsUniformLocal (fun o i => E' i o))
    (hi : Indep (fun o i => E' i o) Z) (g : κ × T → Δ → ZMod (p ^ n))
    (hJImpl : IsUniformLocal (fun o (i : κ × T) => E' ((), i.2) o + g i (Z o))) :
    conePairing (boxSum Finset.univ fun i => spanRange S n (a i) fun o => E' ((), i.2) o + g i (Z o)) (entropyFiltration W Z) ≤ 0 := by
  classical
  rcases isEmpty_or_nonempty κ with hκ | ⟨⟨k₀⟩⟩
  · rw [show (Finset.univ : Finset (κ × T)) = ∅ from Finset.univ_eq_empty]
    simp [boxSum]
  set X : MixedSampleSpace → κ × T → ZMod (p ^ n) := fun o i => E' ((), i.2) o + g i (Z o) with hDerivativeIdentity_3
  have hEcImpl : ∀ τ : T, IsUniformLocal (E' ((), τ)) := fun τ => ((iffCardSubmoduleIndep (E := E')).1 hEImpl).1 ((), τ)
  have logHeightInProof_10 : IsFixedByStabilizer Z (entropyFiltration W Z) := submoduleMatrix_3 hZImpl.1
  have hdiff : ∀ k (α : κ × T), α.1 ≠ k → ∀ ω, fieldIdentity k X ω α = g α (Z ω) - g (k, α.2) (Z ω) := by
    intro k α h ω
    simp only [fieldIdentity, if_neg h, hDerivativeIdentity_3]
    ring
  have cardinalInProof_2 : ∀ k (α : κ × T), α.1 ≠ k → IsDeterminedBy (fun ω => fieldIdentity k X ω α) Z := by
    intro k α h ω ω' e
    simp only [hdiff k α h, e]
  have hFieldIdentityIdentity : ∀ k, IsUniformLocal (fieldIdentity k X) := fun k =>
    (fieldIdentityEqCone S k hJImpl (A := fun α => mulEqDiagonal a {k} α.2) (fun α => measurableConditionLam_3 a ha _ _)
      fun _ _ _ _ _ => le_rfl).1
  have hzeroImpl : ∀ k (α : κ × T), spanRange S n (mulEqDiagonal a ∅ α.2) (fun ω => fieldIdentity k X ω α) = 0 := by
    intro k α
    rw [show mulEqDiagonal a (∅ : Finset κ) α.2 = 0 by simp [mulEqDiagonal], ZeroFreeHalfPlane.Cone.valueEqZero_37 S (coordGt (hFieldIdentityIdentity k) α)]
  have hind : ∀ B : Finset κ, conePairing (entropyFiltration W Z) (ZeroFreeHalfPlane.Cone.lNeCard S n (fun α => mulEqDiagonal a (insert α.1 ∅) α.2) X) +
      ∑ k ∈ B, conePairing (entropyFiltration W Z) (ZeroFreeHalfPlane.Cone.lNeCard S n (fun α => mulEqDiagonal a (if α.1 = k then ∅ else {k}) α.2) (fieldIdentity k X)) ≤
        conePairing (entropyFiltration W Z) (ZeroFreeHalfPlane.Cone.lNeCard S n (fun α => mulEqDiagonal a (insert α.1 B) α.2) X) := by
    intro B
    induction B using Finset.induction_on with
    | empty => simp
    | insert k B hk ih =>
      rw [Finset.sum_insert hk, coneIdentity_11 S a ha hYIdentity_2 hEcImpl hJImpl k B hk]
      have h1 := RadialMetricAction.matrixBound (entropyFiltration W Z) (ZeroFreeHalfPlane.Cone.lNeCard S n (fun α => mulEqDiagonal a (insert α.1 B) α.2) X)
        (ZeroFreeHalfPlane.Cone.lNeCard S n (fun α => mulEqDiagonal a (if α.1 = k then ∅ else {k}) α.2) (fieldIdentity k X))
      linarith
  have halImpl : ∀ k, ∑ α : κ × T, (if α.1 = k then 0 else ZeroFreeHalfPlane.Cone.eNNRealLeMetric p n (a (k, α.2))) ≤
      conePairing (entropyFiltration W Z) (ZeroFreeHalfPlane.Cone.lNeCard S n (fun α => mulEqDiagonal a (if α.1 = k then ∅ else {k}) α.2) (fieldIdentity k X)) := by
    intro k
    have hb := ArithmeticProofFramework.ResidueGeometry.matrixBound_2 (entropyFiltration W Z) (Finset.univ : Finset (κ × T))
      fun α => spanRange S n (mulEqDiagonal a (if α.1 = k then ∅ else {k}) α.2) fun ω => fieldIdentity k X ω α
    refine le_trans (le_of_eq ?_) hb
    refine Finset.sum_congr rfl fun α _ => ?_
    by_cases h : α.1 = k
    · rw [if_pos h, if_pos h, hzeroImpl, matrixEqZero]
    · rw [if_neg h, if_neg h, show mulEqDiagonal a {k} α.2 = a (k, α.2) by simp [mulEqDiagonal]]
      exact (matrixEqCone_7 S hZImpl (ha _) (coordGt (hFieldIdentityIdentity k) α) (cardinalInProof_2 k α h)).symm
  have htop : conePairing (entropyFiltration W Z) (ZeroFreeHalfPlane.Cone.lNeCard S n (fun α => mulEqDiagonal a (insert α.1 Finset.univ) α.2) X) =
      ∑ α : κ × T, (if α.1 = k₀ then 0 else ZeroFreeHalfPlane.Cone.eNNRealLeMetric p n (mulEqDiagonal a Finset.univ α.2)) := by
    have e1 : (fun α : κ × T => mulEqDiagonal a (insert α.1 Finset.univ) α.2) = fun α => mulEqDiagonal a Finset.univ α.2 := by
      funext α
      rw [Finset.insert_eq_of_mem (Finset.mem_univ _)]
    have e2 := (fieldIdentityEqCone S k₀ hJImpl (A := fun α => mulEqDiagonal a Finset.univ α.2) (fun α => measurableConditionLam_3 a ha _ _)
      fun _ _ _ _ _ => le_rfl).2
    have e3Impl : (fun α : κ × T => mulEqDiagonal a Finset.univ α.2) =
        (fun α => mulEqDiagonal a (if α.1 = k₀ then Finset.univ else ∅) α.2) +
          fun α => mulEqDiagonal a (if α.1 = k₀ then ∅ else Finset.univ) α.2 := by
      funext α
      simp only [Pi.add_apply]
      by_cases h : α.1 = k₀ <;> simp [h, mulEqDiagonal]
    rw [e1, ← e2, e3Impl, ZeroFreeHalfPlane.Cone.addIdentity_18 S (fun α => measurableConditionLam_3 a ha _ _) (fun α => measurableConditionLam_3 a ha _ _) (hFieldIdentityIdentity k₀)]
    set addSubgroupSized : MixedSampleSpace → Unit × T → ZMod (p ^ n) := fun ω q => E' q ω + g (k₀, q.2) (Z ω) with submoduleZMod_161
    have hTensorProductEqAlgebraMap : IsUniformLocal addSubgroupSized ∧ Indep addSubgroupSized Z :=
      Indep.mvPolynomialDvdAeval hEImpl hi fun d => Equiv.addRight fun q : Unit × T => g (k₀, q.2) d
    have hfx : ∀ α ∈ (Finset.univ : Finset (κ × T)).toList,
        IsFixedByStabilizer addSubgroupSized (spanRange S n (mulEqDiagonal a (if α.1 = k₀ then Finset.univ else ∅) α.2) fun ω => fieldIdentity k₀ X ω α) := by
      rintro ⟨i, τ⟩ -
      by_cases h : i = k₀
      · subst h
        rw [if_pos rfl]
        refine IsFixedByStabilizer.mono ((ZeroFreeHalfPlane.Cone.spanRange_4 S (measurableConditionLam_3 a ha _ _)).eqv.aevalEqU (coordGt (hFieldIdentityIdentity i) (i, τ))) ?_
        intro ω ω' e
        have e' := congrFun e ((), τ)
        simp only [submoduleZMod_161] at e'
        simp only [fieldIdentity, if_pos rfl, hDerivativeIdentity_3]
        exact e'
      · rw [if_neg h]
        have hz := hzeroImpl k₀ (i, τ)
        rw [hz]
        exact fun g _ => valueEqZero_4 g
    have hfy : ∀ α ∈ (Finset.univ : Finset (κ × T)).toList,
        IsFixedByStabilizer Z (spanRange S n (mulEqDiagonal a (if α.1 = k₀ then ∅ else Finset.univ) α.2) fun ω => fieldIdentity k₀ X ω α) := by
      intro α _
      by_cases h : α.1 = k₀
      · rw [if_pos h, hzeroImpl]
        exact fun g _ => valueEqZero_4 g
      · rw [if_neg h]
        exact IsFixedByStabilizer.mono ((ZeroFreeHalfPlane.Cone.spanRange_4 S (measurableConditionLam_3 a ha _ _)).eqv.aevalEqU (coordGt (hFieldIdentityIdentity k₀) α)) (cardinalInProof_2 k₀ α h)
    have hx := ZeroFreeHalfPlane.Cone.submoduleMatrixEqMatrix hTensorProductEqAlgebraMap.1 _ _ hfx
    have hy := ZeroFreeHalfPlane.Cone.submoduleMatrixEqMatrix hZImpl _ _ hfy
    have hN := (ZeroFreeHalfPlane.Cone.spanIdentityEqv S (fun α => measurableConditionLam_3 a ha (if α.1 = k₀ then Finset.univ else ∅) α.2)).isCentered _
      (hFieldIdentityIdentity k₀)
    simp only [ZeroFreeHalfPlane.Cone.lNeCard, boxSum] at hN ⊢
    rw [matrixIdentity, IndepIsDenseTheory.matrixIdentity_51 hTensorProductEqAlgebraMap.2 hN hx.1 hy.1 logHeightInProof_10, matrixIdentity]
    refine hy.2.trans ?_
    rw [Finset.sum_map_toList]
    refine Finset.sum_congr rfl fun α _ => ?_
    by_cases h : α.1 = k₀
    · rw [if_pos h, if_pos h, hzeroImpl, matrixEqZero]
    · rw [if_neg h, if_neg h]
      exact matrixEqCone_7 S hZImpl (measurableConditionLam_3 a ha _ _) (coordGt (hFieldIdentityIdentity k₀) α) (cardinalInProof_2 k₀ α h)
  set M : T → ℝ := fun τ => ∑ l, ZeroFreeHalfPlane.Cone.eNNRealLeMetric p n (a (l, τ)) with hMdImpl
  have htop' : conePairing (entropyFiltration W Z) (ZeroFreeHalfPlane.Cone.lNeCard S n (fun α => mulEqDiagonal a (insert α.1 Finset.univ) α.2) X) =
      (Fintype.card κ : ℝ) * ∑ τ, M τ - ∑ τ, M τ := by
    have hm : ∀ τ, ZeroFreeHalfPlane.Cone.eNNRealLeMetric p n (mulEqDiagonal a Finset.univ τ) = M τ := fun τ => coneIdentity_42 S a ha (hEcImpl τ) Finset.univ τ
    rw [htop]
    simp only [hm]
    exact eq_sub_of_add_eq (onePointEqSum k₀ M)
  have hsum : (Fintype.card κ : ℝ) * ∑ τ, M τ - ∑ τ, M τ ≤
      ∑ k, conePairing (entropyFiltration W Z) (ZeroFreeHalfPlane.Cone.lNeCard S n (fun α => mulEqDiagonal a (if α.1 = k then ∅ else {k}) α.2) (fieldIdentity k X)) := by
    have hk : ∀ k, ∑ α : κ × T, (if α.1 = k then 0 else ZeroFreeHalfPlane.Cone.eNNRealLeMetric p n (a (k, α.2))) =
        (Fintype.card κ : ℝ) * ∑ τ, ZeroFreeHalfPlane.Cone.eNNRealLeMetric p n (a (k, τ)) - ∑ τ, ZeroFreeHalfPlane.Cone.eNNRealLeMetric p n (a (k, τ)) :=
      fun k => eq_sub_of_add_eq (onePointEqSum k fun τ => ZeroFreeHalfPlane.Cone.eNNRealLeMetric p n (a (k, τ)))
    have hc : ∑ k, ∑ τ, ZeroFreeHalfPlane.Cone.eNNRealLeMetric p n (a (k, τ)) = ∑ τ, M τ := Finset.sum_comm
    calc (Fintype.card κ : ℝ) * ∑ τ, M τ - ∑ τ, M τ =
        ∑ k, ((Fintype.card κ : ℝ) * ∑ τ, ZeroFreeHalfPlane.Cone.eNNRealLeMetric p n (a (k, τ)) - ∑ τ, ZeroFreeHalfPlane.Cone.eNNRealLeMetric p n (a (k, τ))) := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hc]
      _ = ∑ k, ∑ α : κ × T, (if α.1 = k then 0 else ZeroFreeHalfPlane.Cone.eNNRealLeMetric p n (a (k, α.2))) :=
          Finset.sum_congr rfl fun k _ => (hk k).symm
      _ ≤ _ := Finset.sum_le_sum fun k _ => halImpl k
  have h0 := hind Finset.univ
  have hu0 : ZeroFreeHalfPlane.Cone.lNeCard S n (fun α => mulEqDiagonal a (insert α.1 ∅) α.2) X =
      boxSum Finset.univ fun i => spanRange S n (a i) fun o => X o i := by
    simp only [ZeroFreeHalfPlane.Cone.lNeCard]
    congr 1
    funext α
    simp [mulEqDiagonal]
  rw [hu0] at h0
  rw [matrixIdentity]
  linarith

end EvenAevalIdentityValuationData

theorem spanEqZero_9 {K : Type} [Field K] {W : GaussianGeometry K} {σ : Type} (s : Finset σ) :
    boxSum s (fun _ : σ => (0 : W.M.F)) = 0 := by
  unfold boxSum
  induction s.toList with
  | nil => rfl
  | cons b l ih => rw [List.map_cons, List.foldr_cons, ih, RadialMetricAction.boxEqTop]

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem matrixNonpos_6 (w : PairMemDomUpperData L) {P : Nat.Primes} (hP : P ∈ w.submoduleAddSubmonoid) {n : ℕ} [NeZero ((P : ℕ) ^ n)] {κ : Type}
    [Fintype κ] [DecidableEq κ] [DecidableEq (L ≃ₐ[ℚ] L)] (a : κ × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0)
    (ha : ∀ i, MeasurableCondition n (a i)) (ha1Impl : ∀ i j μ, a i j μ ≤ 1) (h01Impl : ∀ i j μ, a i j μ = 0 ∨ a i j μ = 1)
    (hYIdentity_2 : ∀ k l τ, k ≠ l → ZeroFreeHalfPlane.Cone.cardEqT (P : ℕ) n (a (k, τ)) (a (l, τ)) = 0) {Δ : Type} [Fintype Δ] {Z : MixedSampleSpace → Δ}
    (hZImpl : IsUniformLocal Z) (E' : Unit × (L ≃ₐ[ℚ] L) → MixedSampleSpace → ZMod ((P : ℕ) ^ n)) (hEImpl : IsUniformLocal (fun o i => E' i o))
    (hi : Indep (fun o i => E' i o) Z) (g : κ × (L ≃ₐ[ℚ] L) → Δ → ZMod ((P : ℕ) ^ n))
    (hJImpl : IsUniformLocal (fun o (i : κ × (L ≃ₐ[ℚ] L)) => E' ((), i.2) o + g i (Z o))) :
    conePairing (boxSum Finset.univ fun i : κ × (L ≃ₐ[ℚ] L) =>
             w.derivationInProof.coneImpl P n (a i) (fun o => E' ((), i.2) o + g i (Z o))) (w.polynomialIdentity P (entropyFiltration w.W Z)) ≤ 0 := by
  by_cases h7 : 7 ≤ (P : ℕ)
  · rw [w.polynomialIdentityEqRes_2 hP hZImpl.1]
    erw [← (w.derivationInProof.core P).rangeStepEq hZImpl.1]
    simp only [ZeroFreeHalfPlane.PairMemDomUpperData.coneImpl, dif_pos h7]
    rw [← ZeroFreeHalfPlane.spanIdentity_10, ((w.derivationInProof.core P).isometryDistEqEq_2 _ _).1]
    exact matrixNonpos_15 (w.derivationInProof.sys P h7) a ha hYIdentity_2 hZImpl E' hEImpl hi g hJImpl
  · simp only [ZeroFreeHalfPlane.PairMemDomUpperData.coneImpl, dif_neg h7, spanEqZero_9]
    exact le_of_eq (matrixEqZero_2 _)

end ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.EmptyInterDisjointIffInterEqEmptyTheory
