module
public import P.ResidueConePoints.ProfileSpans.ValuePos
public import P.ResidueConePoints.ProfileLinks.ExistsIndicatorIdentitySubmodule
public import P.PrimeDigitModels.DigitModelConstruction.PrimeDigitModel
public import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.OnePointForallMemMap
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.Matrix
public import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.AsymptoticDist
public import P.PrimeDigitModels.StableGLModPrimePower.BEvalAddMonoidHom
public import P.PrimeDigitModels.DigitModelConstruction.Shift
public import P.GaloisReductionEstimates.LiftingModels.Surjective
public import P.PrimeDigitModels.DigitModelConstruction.Reindex

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane.TsubEqZeroOfLeHYTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction IsCompleteCAT0 DupNamespaceIsDenseTheory

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] (D : PrimeDigitModel W) {n : ℕ}


theorem indicatorIdentityIdentity_16 {e f : MixedSampleSpace → ZMod p} (he : IsUniformLocal (pairVariables e f)) {κ : ZMod p} (hκ : κ ≠ 0) {β : ℝ → ℝ≥0}
    (hβ : IsBoundedWeight p β) :
    D.weightedFiltration β e ⊞₂ D.weightedFiltration β f = D.weightedFiltration β (fun ω => e ω + κ * f ω) ⊞₂ D.weightedFiltration β f ∧
      D.weightedFiltration β e ⊞₂ D.weightedFiltration β (fun ω => e ω + κ * f ω) = D.weightedFiltration β e ⊞₂ D.weightedFiltration β f := by
  obtain ⟨B, -, hF⟩ := ZeroFreeHalfPlane.Cone.IsDenseConeTheory.existsIndicatorIdentitySubmodule D he
  have hinImpl : ∀ s : OnePoint (ZMod p), IsSupportedBelow p 2 (pointVector s) := by
    intro s l hl
    rw [Finset.mem_range]
    by_contra hl2Impl
    have h0 : (0 : ℕ) ≠ l := by omega
    have h1 : (1 : ℕ) ≠ l := by omega
    apply Finsupp.mem_support_iff.1 hl
    induction s using OnePoint.rec with
    | infty => simp [pointVector, ArithmeticProofFramework.ResidueGeometry.e, h1]
    | coe s => simp [pointVector, ArithmeticProofFramework.ResidueGeometry.e, h0, h1]
  have hlinImpl : ∀ s, OnePointMeasurableRealToNNRealTheory.natDegreeNeEval B β s =
      D.weightedFiltration β (fun ω => ∑ α : Fin 2, (pointVector s) α * (![e, f] : Fin 2 → MixedSampleSpace → ZMod p) α ω) :=
    fun s => hF β (pointVector s) hβ (valueNeZero_5 s) (hinImpl s)
  have analyticAtInProof : OnePointMeasurableRealToNNRealTheory.natDegreeNeEval B β ((0 : ZMod p) : OnePoint (ZMod p)) = D.weightedFiltration β e := by
    rw [hlinImpl]; congr 1; funext ω; simp [pointVector, ArithmeticProofFramework.ResidueGeometry.e, Fin.sum_univ_two]
  have hOnePointEqIndicatorIdentity : OnePointMeasurableRealToNNRealTheory.natDegreeNeEval B β (κ : OnePoint (ZMod p)) = D.weightedFiltration β (fun ω => e ω + κ * f ω) := by
    rw [hlinImpl]; congr 1; funext ω; simp [pointVector, ArithmeticProofFramework.ResidueGeometry.e, Fin.sum_univ_two]
  have argumentInProof_5 : OnePointMeasurableRealToNNRealTheory.natDegreeNeEval B β OnePoint.infty = D.weightedFiltration β f := by
    rw [hlinImpl]; congr 1; funext ω; simp [pointVector, ArithmeticProofFramework.ResidueGeometry.e, Fin.sum_univ_two]
  have n0 : ((0 : ZMod p) : OnePoint (ZMod p)) ≠ OnePoint.infty := OnePoint.coe_ne_infty _
  have hOnePointDistinct_2 : (κ : OnePoint (ZMod p)) ≠ OnePoint.infty := OnePoint.coe_ne_infty _
  have hZModNeOnePoint : ((0 : ZMod p) : OnePoint (ZMod p)) ≠ (κ : OnePoint (ZMod p)) := by
    rw [Ne, OnePoint.coe_eq_coe]; exact fun h => hκ h.symm
  have v1 := (OnePointMeasurableRealToNNRealTheory.setoidMembershipSetoidEq B hβ n0).1
  have v2 := (OnePointMeasurableRealToNNRealTheory.setoidMembershipSetoidEq B hβ hOnePointDistinct_2).1
  have v3 := (OnePointMeasurableRealToNNRealTheory.setoidMembershipSetoidEq B hβ hZModNeOnePoint).1
  rw [analyticAtInProof, argumentInProof_5] at v1
  rw [hOnePointEqIndicatorIdentity, argumentInProof_5] at v2
  rw [analyticAtInProof, hOnePointEqIndicatorIdentity] at v3
  exact ⟨v1.symm.trans v2, v3.symm.trans v1⟩

section Sums

variable {K : Set W.M.F} {u v : ℕ → MixedSampleSpace → ZMod p}

omit [W.IsDense] in
theorem sumMemAeval (hK : SmulBoxMatrixInfixlData K) (hm : ∀ i < n, ∀ γ, IsBoundedWeight p γ → D.weightedFiltration γ (u i) ∈ K) {β : ℕ → ℝ → ℝ≥0}
    (hβ : ∀ i, IsBoundedWeight p (β i)) : (boxSum (Finset.range n) fun i => D.weightedFiltration (β i) (u i)) ∈ K :=
  (IndepIsDenseTheory.coneGen hK).spanInProof fun i hi => hm i (Finset.mem_range.1 hi) _ (hβ i)

theorem spanIdentity_57 (hK : SmulBoxMatrixInfixlData K) (hm : ∀ i < n, ∀ γ, IsBoundedWeight p γ → D.weightedFiltration γ (u i) ∈ K)
    (hu : ∀ i < n, IsUniformLocal (u i)) {β β' : ℕ → ℝ → ℝ≥0} (hβ : ∀ i, IsBoundedWeight p (β i)) (hβ' : ∀ i, IsBoundedWeight p (β' i)) :
    (boxSum (Finset.range n) fun i => D.weightedFiltration (β i + β' i) (u i)) =
      (boxSum (Finset.range n) fun i => D.weightedFiltration (β i) (u i)) ⊞₂ boxSum (Finset.range n) fun i => D.weightedFiltration (β' i) (u i) := by
  rw [← IndepIsDenseTheory.spanIdentity_5 hK (fun i hi => hm i (Finset.mem_range.1 hi) _ (hβ i))
    (fun i hi => hm i (Finset.mem_range.1 hi) _ (hβ' i))]
  exact IndepIsDenseTheory.spanIdentity fun i hi => D.add (hβ i) (hβ' i) (hu i (Finset.mem_range.1 hi))

omit [W.IsDense] in
theorem rangeIdentity_35 (hK : SmulBoxMatrixInfixlData K) (hm : ∀ i < n, ∀ γ, IsBoundedWeight p γ → D.weightedFiltration γ (u i) ∈ K)
    (hm' : ∀ i < n, ∀ γ, IsBoundedWeight p γ → D.weightedFiltration γ (v i) ∈ K) {β β' : ℕ → ℝ → ℝ≥0} (hβ : ∀ i, IsBoundedWeight p (β i))
    (hβ' : ∀ i, IsBoundedWeight p (β' i)) :
    (boxSum (Finset.range n) fun i => D.weightedFiltration (β i) (u i) ⊞₂ D.weightedFiltration (β' i) (v i)) =
      (boxSum (Finset.range n) fun i => D.weightedFiltration (β i) (u i)) ⊞₂ boxSum (Finset.range n) fun i => D.weightedFiltration (β' i) (v i) :=
  IndepIsDenseTheory.spanIdentity_5 hK (fun i hi => hm i (Finset.mem_range.1 hi) _ (hβ i))
    (fun i hi => hm' i (Finset.mem_range.1 hi) _ (hβ' i))

omit [W.IsDense] in
theorem matrixEqRange_6 (hK : SmulBoxMatrixInfixlData K) (hm : ∀ i < n, ∀ γ, IsBoundedWeight p γ → D.weightedFiltration γ (u i) ∈ K)
    (hm' : ∀ i < n, ∀ γ, IsBoundedWeight p γ → D.weightedFiltration γ (v i) ∈ K) {β β' : ℕ → ℝ → ℝ≥0} (hβ : ∀ i, IsBoundedWeight p (β i))
    (hβ' : ∀ i, IsBoundedWeight p (β' i)) :
    conePairing (boxSum (Finset.range n) fun i => D.weightedFiltration (β i) (u i)) (boxSum (Finset.range n) fun j => D.weightedFiltration (β' j) (v j)) =
      ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range n, conePairing (D.weightedFiltration (β' j) (v j)) (D.weightedFiltration (β i) (u i)) := by
  rw [IndepIsDenseTheory.matrixIdentity_40 hK (sumMemAeval D hK hm hβ) (fun j hj => hm' j (Finset.mem_range.1 hj) _ (hβ' j))]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [matrixIdentity, IndepIsDenseTheory.matrixIdentity_40 hK (hm' j (Finset.mem_range.1 hj) _ (hβ' j))
    (fun i hi => hm i (Finset.mem_range.1 hi) _ (hβ i))]

theorem matrixEqRange_7 (hK : SmulBoxMatrixInfixlData K) (hm : ∀ i < n, ∀ γ, IsBoundedWeight p γ → D.weightedFiltration γ (u i) ∈ K)
    (hu : ∀ i < n, IsUniformLocal (u i)) (hind : ∀ i < n, ∀ j < n, i ≠ j → Indep (u i) (u j)) {β β' : ℕ → ℝ → ℝ≥0}
    (hβ : ∀ i, IsBoundedWeight p (β i)) (hβ' : ∀ i, IsBoundedWeight p (β' i)) :
    conePairing (boxSum (Finset.range n) fun i => D.weightedFiltration (β i) (u i)) (boxSum (Finset.range n) fun j => D.weightedFiltration (β' j) (u j)) =
      ∑ i ∈ Finset.range n, ∫ μ, (β i μ * β' i μ : ℝ) ∂D.m := by
  rw [matrixEqRange_6 D hK hm hm hβ hβ']
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' := Finset.mem_range.1 hj
  rw [Finset.sum_eq_single j]
  · rw [D.lowIdentity (hβ' j) (hβ j) (hu j hj')]
    congr 1; funext μ; ring
  · intro i hi hij
    exact matrixEqZero_3 (hind j hj' i (Finset.mem_range.1 hi) (Ne.symm hij)) ((D.eqvRefl (hβ' j)).isCentered _ (hu j hj'))
      ((D.eqvRefl (hβ' j)).eqv.aevalEqU (hu j hj')) ((D.eqvRefl (hβ i)).eqv.aevalEqU (hu i (Finset.mem_range.1 hi)))
  · intro h; exact absurd hj h

theorem matrixEqZero_130 (hK : SmulBoxMatrixInfixlData K) (hm : ∀ i < n, ∀ γ, IsBoundedWeight p γ → D.weightedFiltration γ (u i) ∈ K)
    (hm' : ∀ i < n, ∀ γ, IsBoundedWeight p γ → D.weightedFiltration γ (v i) ∈ K) (hu : ∀ i < n, IsUniformLocal (u i)) (hvImpl : ∀ i < n, IsUniformLocal (v i))
    (hind : ∀ i < n, ∀ j < n, Indep (v j) (u i)) {β β' : ℕ → ℝ → ℝ≥0} (hβ : ∀ i, IsBoundedWeight p (β i))
    (hβ' : ∀ i, IsBoundedWeight p (β' i)) :
    conePairing (boxSum (Finset.range n) fun i => D.weightedFiltration (β i) (u i)) (boxSum (Finset.range n) fun j => D.weightedFiltration (β' j) (v j)) =
      0 := by
  rw [matrixEqRange_6 D hK hm hm' hβ hβ']
  refine Finset.sum_eq_zero fun j hj => Finset.sum_eq_zero fun i hi => ?_
  have hj' := Finset.mem_range.1 hj
  have hi' := Finset.mem_range.1 hi
  exact matrixEqZero_3 (hind i hi' j hj') ((D.eqvRefl (hβ' j)).isCentered _ (hvImpl j hj')) ((D.eqvRefl (hβ' j)).eqv.aevalEqU (hvImpl j hj'))
    ((D.eqvRefl (hβ i)).eqv.aevalEqU (hu i hi'))

end Sums

theorem distEqRange {E₁ V : MixedSampleSpace → ZMod (p ^ n)} (hE : IsUniformLocal (pairVariables E₁ V)) {b k : ZMod p} (hb : b ≠ 0)
    (hk : k ≠ 0) {α γ : ℕ → ℝ → ℝ≥0} (hα : ∀ i, IsBoundedWeight p (α i)) (hγ : ∀ i, IsBoundedWeight p (γ i)) :
    dist (boxSum (Finset.range n) (fun i => D.weightedFiltration (α i) (digitAt p i ∘ E₁)) ⊞₂
          boxSum (Finset.range n) fun i => D.weightedFiltration (γ i) (digitAt p i ∘ V))
        (boxSum (Finset.range n) (fun i => D.weightedFiltration (α i) fun ω => b * digitAt p i (E₁ ω) + k * digitAt p i (V ω)) ⊞₂
          boxSum (Finset.range n) fun i => D.weightedFiltration (γ i) (digitAt p i ∘ V)) ^ 2 =
      ∑ i ∈ Finset.range n, 2 * ∫ μ, ((α i μ - γ i μ : ℝ≥0) : ℝ) ^ 2 ∂D.m := by
  classical
  set κ : ZMod p := b⁻¹ * k with lamInProof_90
  have hκ : κ ≠ 0 := mul_ne_zero (inv_ne_zero hb) hk
  set Φ : Fin 2 × Fin n → MixedSampleSpace → ZMod p := fun a => digitAt p a.2 ∘ ![E₁, V] a.1 with hNatDegreeLeG
  have hΦ : IsUniformLocal fun ω a => Φ a ω := IsUniformLocal.zModGt_9 hE
  set Ψ₁ : Fin 2 × Fin n → MixedSampleSpace → ZMod p := fun a ω =>
    if a.1 = 0 then digitAt p a.2 (E₁ ω) + κ * digitAt p a.2 (V ω) else digitAt p a.2 (V ω) with zMod_287
  set Ψ₂ : Fin 2 × Fin n → MixedSampleSpace → ZMod p := fun a ω =>
    if a.1 = 0 then digitAt p a.2 (E₁ ω) else digitAt p a.2 (E₁ ω) + κ * digitAt p a.2 (V ω) with zMod_289
  have hSAInProof_6 : ∀ ω ω', (fun a => Φ a ω) = (fun a => Φ a ω') ↔
      ∀ i : Fin n, digitAt p i (E₁ ω) = digitAt p i (E₁ ω') ∧ digitAt p i (V ω) = digitAt p i (V ω') := by
    intro ω ω'
    constructor
    · intro h i
      exact ⟨by simpa [Φ] using congrFun h (0, i), by simpa [Φ] using congrFun h (1, i)⟩
    · intro h
      funext a
      obtain ⟨c, i⟩ := a
      fin_cases c
      · simpa [Φ] using (h i).1
      · simpa [Φ] using (h i).2
  have hSAInProof_11 : ∀ ω ω', (fun a => Ψ₁ a ω) = (fun a => Ψ₁ a ω') ↔
      ∀ i : Fin n, digitAt p i (E₁ ω) = digitAt p i (E₁ ω') ∧ digitAt p i (V ω) = digitAt p i (V ω') := by
    intro ω ω'
    constructor
    · intro h i
      have h0 : digitAt p i (E₁ ω) + κ * digitAt p i (V ω) = digitAt p i (E₁ ω') + κ * digitAt p i (V ω') := by
        simpa [Ψ₁] using congrFun h (0, i)
      have h1 : digitAt p i (V ω) = digitAt p i (V ω') := by simpa [Ψ₁] using congrFun h (1, i)
      refine ⟨?_, h1⟩
      rw [h1] at h0
      exact add_right_cancel h0
    · intro h
      funext a
      obtain ⟨c, i⟩ := a
      fin_cases c
      · simp [Ψ₁, (h i).1, (h i).2]
      · simpa [Ψ₁] using (h i).2
  have hSAInProof_7 : ∀ ω ω', (fun a => Ψ₂ a ω) = (fun a => Ψ₂ a ω') ↔
      ∀ i : Fin n, digitAt p i (E₁ ω) = digitAt p i (E₁ ω') ∧ digitAt p i (V ω) = digitAt p i (V ω') := by
    intro ω ω'
    constructor
    · intro h i
      have h0 : digitAt p i (E₁ ω) = digitAt p i (E₁ ω') := by simpa [Ψ₂] using congrFun h (0, i)
      have h1 : digitAt p i (E₁ ω) + κ * digitAt p i (V ω) = digitAt p i (E₁ ω') + κ * digitAt p i (V ω') := by
        simpa [Ψ₂] using congrFun h (1, i)
      refine ⟨h0, ?_⟩
      rw [h0] at h1
      exact mul_left_cancel₀ hκ (add_left_cancel h1)
    · intro h
      funext a
      obtain ⟨c, i⟩ := a
      fin_cases c
      · simpa [Ψ₂] using (h i).1
      · simp [Ψ₂, (h i).1, (h i).2]
  have toAffineInProof_6 : IsUniformLocal fun ω a => Ψ₁ a ω := IsUniformLocal.surjectiveHasRightInverse hΦ fun ω ω' => by rw [hSAInProof_6, hSAInProof_11]
  have hSAInProof_10 : IsUniformLocal fun ω a => Ψ₂ a ω := IsUniformLocal.surjectiveHasRightInverse hΦ fun ω ω' => by rw [hSAInProof_6, hSAInProof_7]
  set e : ℕ → MixedSampleSpace → ZMod p := fun i => digitAt p i ∘ E₁ with hed
  set f : ℕ → MixedSampleSpace → ZMod p := fun i => digitAt p i ∘ V with hfd
  set g : ℕ → MixedSampleSpace → ZMod p := fun i ω => e i ω + κ * f i ω with hgd
  have hSAInProof_4 : ∀ i (hi : i < n), Φ (0, ⟨i, hi⟩) = e i := fun i hi => by funext ω; simp [Φ, e]
  have hSAInProof_3 : ∀ i (hi : i < n), Φ (1, ⟨i, hi⟩) = f i := fun i hi => by funext ω; simp [Φ, f]
  have hSAInProof : ∀ i (hi : i < n), Ψ₁ (0, ⟨i, hi⟩) = g i := fun i hi => by funext ω; simp [Ψ₁, g, e, f]
  have hSAInProof_2 : ∀ i (hi : i < n), Ψ₁ (1, ⟨i, hi⟩) = f i := fun i hi => by funext ω; simp [Ψ₁, f]
  have hSAInProof_8 : ∀ i (hi : i < n), Ψ₂ (0, ⟨i, hi⟩) = e i := fun i hi => by funext ω; simp [Ψ₂, e]
  have hSAInProof_9 : ∀ i (hi : i < n), Ψ₂ (1, ⟨i, hi⟩) = g i := fun i hi => by funext ω; simp [Ψ₂, g, e, f]
  have valuationIdentity_15 : ∀ i < n, IsUniformLocal (e i) := fun i hi => by simpa [hSAInProof_4 i hi] using IsUniformLocal.ackMembership hΦ (0, ⟨i, hi⟩)
  have isUnitMemMaximalIdeal : ∀ i < n, IsUniformLocal (f i) := fun i hi => by simpa [hSAInProof_3 i hi] using IsUniformLocal.ackMembership hΦ (1, ⟨i, hi⟩)
  have inlInrSubmodule : ∀ i < n, IsUniformLocal (g i) := fun i hi => by simpa [hSAInProof i hi] using IsUniformLocal.ackMembership toAffineInProof_6 (0, ⟨i, hi⟩)
  have hSAInProof_5 : ∀ i < n, IsUniformLocal (pairVariables (e i) (f i)) := fun i hi => by
    simpa [hSAInProof_4 i hi, hSAInProof_3 i hi] using RenamingSupportSingleSubsetTheory.coordGt_2 hΦ (a := (0, ⟨i, hi⟩)) (b := (1, ⟨i, hi⟩)) (by simp)
  have hIndepIdentity_107 : ∀ i < n, ∀ j < n, i ≠ j → Indep (e i) (e j) := fun i hi j hj hij => by
    simpa [hSAInProof_4 i hi, hSAInProof_4 j hj] using
      (RenamingSupportSingleSubsetTheory.coordGt_2 hΦ (a := (0, ⟨i, hi⟩)) (b := (0, ⟨j, hj⟩)) (by simp [hij])).pEqZero
  have hIndepIdentity_82 : ∀ i < n, ∀ j < n, i ≠ j → Indep (f i) (f j) := fun i hi j hj hij => by
    simpa [hSAInProof_3 i hi, hSAInProof_3 j hj] using
      (RenamingSupportSingleSubsetTheory.coordGt_2 hΦ (a := (1, ⟨i, hi⟩)) (b := (1, ⟨j, hj⟩)) (by simp [hij])).pEqZero
  have hIndepIdentity_64 : ∀ i < n, ∀ j < n, i ≠ j → Indep (g i) (g j) := fun i hi j hj hij => by
    simpa [hSAInProof i hi, hSAInProof j hj] using
      (RenamingSupportSingleSubsetTheory.coordGt_2 toAffineInProof_6 (a := (0, ⟨i, hi⟩)) (b := (0, ⟨j, hj⟩)) (by simp [hij])).pEqZero
  have hIndepIdentity_91 : ∀ i < n, ∀ j < n, Indep (f j) (e i) := fun i hi j hj => by
    simpa [hSAInProof_4 i hi, hSAInProof_3 j hj] using
      (RenamingSupportSingleSubsetTheory.coordGt_2 hΦ (a := (1, ⟨j, hj⟩)) (b := (0, ⟨i, hi⟩)) (by simp)).pEqZero
  have hIndepIdentity_87 : ∀ i < n, ∀ j < n, Indep (e j) (f i) := fun i hi j hj => by
    simpa [hSAInProof_4 j hj, hSAInProof_3 i hi] using
      (RenamingSupportSingleSubsetTheory.coordGt_2 hΦ (a := (0, ⟨j, hj⟩)) (b := (1, ⟨i, hi⟩)) (by simp)).pEqZero
  have hIndepIdentity_65 : ∀ i < n, ∀ j < n, Indep (f j) (g i) := fun i hi j hj => by
    simpa [hSAInProof i hi, hSAInProof_2 j hj] using
      (RenamingSupportSingleSubsetTheory.coordGt_2 toAffineInProof_6 (a := (1, ⟨j, hj⟩)) (b := (0, ⟨i, hi⟩)) (by simp)).pEqZero
  have hIndepIdentity_102 : ∀ i < n, ∀ j < n, Indep (g j) (f i) := fun i hi j hj => by
    simpa [hSAInProof j hj, hSAInProof_2 i hi] using
      (RenamingSupportSingleSubsetTheory.coordGt_2 toAffineInProof_6 (a := (0, ⟨j, hj⟩)) (b := (1, ⟨i, hi⟩)) (by simp)).pEqZero
  have hIndepIdentity_92 : ∀ i < n, ∀ j < n, Indep (g j) (e i) := fun i hi j hj => by
    simpa [hSAInProof_8 i hi, hSAInProof_9 j hj] using
      (RenamingSupportSingleSubsetTheory.coordGt_2 hSAInProof_10 (a := (1, ⟨j, hj⟩)) (b := (0, ⟨i, hi⟩)) (by simp)).pEqZero
  obtain ⟨K₁, hK₁, hm₁, -, -⟩ := D.flat hΦ
  obtain ⟨K₂, hK₂, hm₂, -, -⟩ := D.flat toAffineInProof_6
  obtain ⟨K₃, hK₃, hMulIdentity_18, -, -⟩ := D.flat hSAInProof_10
  have hIndicatorIdentityIdentity_3 : ∀ i < n, ∀ β, IsBoundedWeight p β → D.weightedFiltration β (e i) ∈ K₁ := fun i hi β hβ => by
    simpa [hSAInProof_4 i hi] using hm₁ β (0, ⟨i, hi⟩) hβ
  have hIndicatorIdentityIdentity_6 : ∀ i < n, ∀ β, IsBoundedWeight p β → D.weightedFiltration β (f i) ∈ K₁ := fun i hi β hβ => by
    simpa [hSAInProof_3 i hi] using hm₁ β (1, ⟨i, hi⟩) hβ
  have hIndicatorIdentityIdentity_7 : ∀ i < n, ∀ β, IsBoundedWeight p β → D.weightedFiltration β (g i) ∈ K₂ := fun i hi β hβ => by
    simpa [hSAInProof i hi] using hm₂ β (0, ⟨i, hi⟩) hβ
  have hIndicatorIdentityIdentity_4 : ∀ i < n, ∀ β, IsBoundedWeight p β → D.weightedFiltration β (f i) ∈ K₂ := fun i hi β hβ => by
    simpa [hSAInProof_2 i hi] using hm₂ β (1, ⟨i, hi⟩) hβ
  have hIndicatorIdentityIdentity_5 : ∀ i < n, ∀ β, IsBoundedWeight p β → D.weightedFiltration β (e i) ∈ K₃ := fun i hi β hβ => by
    simpa [hSAInProof_8 i hi] using hMulIdentity_18 β (0, ⟨i, hi⟩) hβ
  have hIndicatorIdentityIdentity_2 : ∀ i < n, ∀ β, IsBoundedWeight p β → D.weightedFiltration β (g i) ∈ K₃ := fun i hi β hβ => by
    simpa [hSAInProof_9 i hi] using hMulIdentity_18 β (1, ⟨i, hi⟩) hβ
  have hμ : ∀ i, IsBoundedWeight p (α i ⊓ γ i) := fun i => (hα i).min (hγ i).1
  have hδ : ∀ i, IsBoundedWeight p (α i - γ i) := fun i => (hα i).intermediateFieldGt (hγ i).1
  have hLe_2 : ∀ i, IsBoundedWeight p (γ i - α i) := fun i => (hγ i).intermediateFieldGt (hα i).1
  have eα : ∀ i, α i = α i ⊓ γ i + (α i - γ i) := fun i => by
    funext μ; simp only [Pi.add_apply, Pi.inf_apply, Pi.sub_apply]; rw [add_comm]; exact tsub_add_min.symm
  have eγ : ∀ i, γ i = α i ⊓ γ i + (γ i - α i) := fun i => by
    funext μ; simp only [Pi.add_apply, Pi.inf_apply, Pi.sub_apply]; rw [add_comm, inf_comm]
    exact tsub_add_min.symm
  have hg' : (boxSum (Finset.range n) fun i => D.weightedFiltration (α i) fun ω => b * digitAt p i (E₁ ω) + k * digitAt p i (V ω)) =
      boxSum (Finset.range n) fun i => D.weightedFiltration (α i) (g i) := by
    refine IndepIsDenseTheory.spanIdentity fun i hi => ?_
    have hi' := Finset.mem_range.1 hi
    have h : (fun ω => b * digitAt p i (E₁ ω) + k * digitAt p i (V ω)) = fun ω => b * g i ω := by
      funext ω
      show b * digitAt p i (E₁ ω) + k * digitAt p i (V ω) = b * (digitAt p i (E₁ ω) + κ * digitAt p i (V ω))
      rw [lamInProof_90, mul_add, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hb, one_mul]
    rw [h, D.mvPolynomialIdentity (hα i) (inlInrSubmodule i hi') hb]
  rw [hg']
  change dist ((boxSum (Finset.range n) fun i => D.weightedFiltration (α i) (e i)) ⊞₂
      boxSum (Finset.range n) fun i => D.weightedFiltration (γ i) (f i))
      ((boxSum (Finset.range n) fun i => D.weightedFiltration (α i) (g i)) ⊞₂
      boxSum (Finset.range n) fun i => D.weightedFiltration (γ i) (f i)) ^ 2 = _
  have sAImpl : (boxSum (Finset.range n) fun i => D.weightedFiltration (α i) (e i)) =
      (boxSum (Finset.range n) fun i => D.weightedFiltration (α i ⊓ γ i) (e i)) ⊞₂
        boxSum (Finset.range n) fun i => D.weightedFiltration (α i - γ i) (e i) := by
    rw [← spanIdentity_57 D hK₁ hIndicatorIdentityIdentity_3 valuationIdentity_15 hμ hδ]
    exact IndepIsDenseTheory.spanIdentity fun i _ => by rw [← eα i]
  have intermediateFieldSubmatrix : (boxSum (Finset.range n) fun i => D.weightedFiltration (γ i) (f i)) =
      (boxSum (Finset.range n) fun i => D.weightedFiltration (α i ⊓ γ i) (f i)) ⊞₂
        boxSum (Finset.range n) fun i => D.weightedFiltration (γ i - α i) (f i) := by
    rw [← spanIdentity_57 D hK₁ hIndicatorIdentityIdentity_6 isUnitMemMaximalIdeal hμ hLe_2]
    exact IndepIsDenseTheory.spanIdentity fun i _ => by rw [← eγ i]
  have sA' : (boxSum (Finset.range n) fun i => D.weightedFiltration (α i) (g i)) =
      (boxSum (Finset.range n) fun i => D.weightedFiltration (α i ⊓ γ i) (g i)) ⊞₂
        boxSum (Finset.range n) fun i => D.weightedFiltration (α i - γ i) (g i) := by
    rw [← spanIdentity_57 D hK₂ hIndicatorIdentityIdentity_7 inlInrSubmodule hμ hδ]
    exact IndepIsDenseTheory.spanIdentity fun i _ => by rw [← eα i]
  rw [sAImpl, intermediateFieldSubmatrix, sA']
  set A₁ := boxSum (Finset.range n) fun i => D.weightedFiltration (α i ⊓ γ i) (e i) with hA₁
  set A₂ := boxSum (Finset.range n) fun i => D.weightedFiltration (α i - γ i) (e i) with hA₂
  set B₁ := boxSum (Finset.range n) fun i => D.weightedFiltration (α i ⊓ γ i) (f i) with hB₁
  set B₂ := boxSum (Finset.range n) fun i => D.weightedFiltration (γ i - α i) (f i) with hB₂
  set B₃ := boxSum (Finset.range n) fun i => D.weightedFiltration (α i - γ i) (f i) with hEncardLePow
  set C₁ := boxSum (Finset.range n) fun i => D.weightedFiltration (α i ⊓ γ i) (g i) with hC₁
  set C₂ := boxSum (Finset.range n) fun i => D.weightedFiltration (α i - γ i) (g i) with hC₂
  have a₁ : A₁ ∈ K₁ := sumMemAeval D hK₁ hIndicatorIdentityIdentity_3 hμ
  have a₂ : A₂ ∈ K₁ := sumMemAeval D hK₁ hIndicatorIdentityIdentity_3 hδ
  have b₁ : B₁ ∈ K₁ := sumMemAeval D hK₁ hIndicatorIdentityIdentity_6 hμ
  have b₂ : B₂ ∈ K₁ := sumMemAeval D hK₁ hIndicatorIdentityIdentity_6 hLe_2
  have b₃ : B₃ ∈ K₁ := sumMemAeval D hK₁ hIndicatorIdentityIdentity_6 hδ
  have c₁ : C₁ ∈ K₂ := sumMemAeval D hK₂ hIndicatorIdentityIdentity_7 hμ
  have c₂ : C₂ ∈ K₂ := sumMemAeval D hK₂ hIndicatorIdentityIdentity_7 hδ
  have b₁' : B₁ ∈ K₂ := sumMemAeval D hK₂ hIndicatorIdentityIdentity_4 hμ
  have b₂' : B₂ ∈ K₂ := sumMemAeval D hK₂ hIndicatorIdentityIdentity_4 hLe_2
  have hY : (A₁ ⊞₂ A₂) ⊞₂ (B₁ ⊞₂ B₂) = A₂ ⊞₂ ((A₁ ⊞₂ B₁) ⊞₂ B₂) := by
    rw [boxMidIdentityEq A₁ A₂, hK₁.elimInProof a₂ a₁ (hK₁.box _ b₁ _ b₂), hK₁.elimInProof a₁ b₁ b₂]
  have hY' : (C₁ ⊞₂ C₂) ⊞₂ (B₁ ⊞₂ B₂) = C₂ ⊞₂ ((C₁ ⊞₂ B₁) ⊞₂ B₂) := by
    rw [boxMidIdentityEq C₁ C₂, hK₂.elimInProof c₂ c₁ (hK₂.box _ b₁' _ b₂'), hK₂.elimInProof c₁ b₁' b₂']
  have hCB : C₁ ⊞₂ B₁ = A₁ ⊞₂ B₁ := by
    rw [hC₁, hB₁, hA₁, ← rangeIdentity_35 D hK₂ hIndicatorIdentityIdentity_7 hIndicatorIdentityIdentity_4 hμ hμ, ← rangeIdentity_35 D hK₁ hIndicatorIdentityIdentity_3 hIndicatorIdentityIdentity_6 hμ hμ]
    exact IndepIsDenseTheory.spanIdentity fun i hi =>
      ((indicatorIdentityIdentity_16 D (hSAInProof_5 i (Finset.mem_range.1 hi)) hκ (hμ i)).1).symm
  have hΘ : A₂ ⊞₂ C₂ = A₂ ⊞₂ B₃ := by
    rw [hC₂, hEncardLePow, hA₂, ← rangeIdentity_35 D hK₃ hIndicatorIdentityIdentity_5 hIndicatorIdentityIdentity_2 hδ hδ, ← rangeIdentity_35 D hK₁ hIndicatorIdentityIdentity_3 hIndicatorIdentityIdentity_6 hδ hδ]
    exact IndepIsDenseTheory.spanIdentity fun i hi => (indicatorIdentityIdentity_16 D (hSAInProof_5 i (Finset.mem_range.1 hi)) hκ (hδ i)).2
  set G := (A₁ ⊞₂ B₁) ⊞₂ B₂ with hG
  have g₁ : G ∈ K₁ := hK₁.box _ (hK₁.box _ a₁ _ b₁) _ b₂
  have g₂ : G ∈ K₂ := by rw [hG, ← hCB]; exact hK₂.box _ (hK₂.box _ c₁ _ b₁') _ b₂'
  have hδδ' : ∑ i ∈ Finset.range n, ∫ μ, ((α i - γ i) μ * (γ i - α i) μ : ℝ) ∂D.m = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    have h0 : (fun μ => ((α i - γ i) μ * (γ i - α i) μ : ℝ)) = fun _ => 0 := by
      funext μ
      simp only [Pi.sub_apply]
      rcases le_total (α i μ) (γ i μ) with h | h
      · simp [tsub_eq_zero_of_le h]
      · simp [tsub_eq_zero_of_le h]
    rw [h0, integral_zero]
  have hip : conePairing G (A₂ ⊞₂ C₂) = conePairing G A₂ + conePairing G C₂ := by
    rw [hΘ, hK₁.add _ a₂ _ b₃ _ g₁]
    congr 1
    have l₁ : conePairing G B₃ = ∑ i ∈ Finset.range n, ∫ μ, ((α i - γ i) μ * (α i ⊓ γ i) μ : ℝ) ∂D.m := by
      rw [matrixIdentity, hG, hK₁.add _ (hK₁.box _ a₁ _ b₁) _ b₂ _ b₃, hK₁.add _ a₁ _ b₁ _ b₃,
        matrixEqZero_130 D hK₁ hIndicatorIdentityIdentity_6 hIndicatorIdentityIdentity_3 isUnitMemMaximalIdeal valuationIdentity_15 hIndepIdentity_87 hδ hμ, matrixEqRange_7 D hK₁ hIndicatorIdentityIdentity_6 isUnitMemMaximalIdeal hIndepIdentity_82 hδ hμ,
        matrixEqRange_7 D hK₁ hIndicatorIdentityIdentity_6 isUnitMemMaximalIdeal hIndepIdentity_82 hδ hLe_2, hδδ', zero_add, add_zero]
    have l₂ : conePairing G C₂ = ∑ i ∈ Finset.range n, ∫ μ, ((α i - γ i) μ * (α i ⊓ γ i) μ : ℝ) ∂D.m := by
      rw [matrixIdentity, hG, ← hCB, hK₂.add _ (hK₂.box _ c₁ _ b₁') _ b₂' _ c₂, hK₂.add _ c₁ _ b₁' _ c₂,
        matrixEqRange_7 D hK₂ hIndicatorIdentityIdentity_7 inlInrSubmodule hIndepIdentity_64 hδ hμ, matrixEqZero_130 D hK₂ hIndicatorIdentityIdentity_7 hIndicatorIdentityIdentity_4 inlInrSubmodule isUnitMemMaximalIdeal hIndepIdentity_65 hδ hμ,
        matrixEqZero_130 D hK₂ hIndicatorIdentityIdentity_7 hIndicatorIdentityIdentity_4 inlInrSubmodule isUnitMemMaximalIdeal hIndepIdentity_65 hδ hLe_2, add_zero, add_zero]
    rw [l₁, l₂]
  have hr := distIdentity_6 G A₂ C₂ hip 1
  rw [one_smul] at hr
  rw [hY, hY', hCB, ← hG, hr]
  have a₂' : A₂ ∈ K₃ := sumMemAeval D hK₃ hIndicatorIdentityIdentity_5 hδ
  have c₂' : C₂ ∈ K₃ := sumMemAeval D hK₃ hIndicatorIdentityIdentity_2 hδ
  have hd : dist A₂ C₂ ^ 2 = radius A₂ ^ 2 + radius C₂ ^ 2 - 2 * conePairing A₂ C₂ := by simp only [conePairing]; ring
  rw [hd, ← matrixEqPow, ← matrixEqPow, matrixEqRange_7 D hK₃ hIndicatorIdentityIdentity_5 valuationIdentity_15 hIndepIdentity_107 hδ hδ,
    matrixEqRange_7 D hK₃ hIndicatorIdentityIdentity_2 inlInrSubmodule hIndepIdentity_64 hδ hδ, matrixEqZero_130 D hK₃ hIndicatorIdentityIdentity_5 hIndicatorIdentityIdentity_2 valuationIdentity_15 inlInrSubmodule hIndepIdentity_92 hδ hδ, mul_zero, sub_zero,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← two_mul]
  congr 2
  funext μ
  simp [Pi.sub_apply, sq]

end ZeroFreeHalfPlane.TsubEqZeroOfLeHYTheory
