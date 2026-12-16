module
public import P.Framework.GaussianModels.StepRankIntegrals.GaussianRealSub
import P.Framework.GaussianModels.StepRankIntegrals.FromColsIntervalIntegrableConst

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0 FromColsISupSumTheory
set_option warn.classDefReducibility false
set_option linter.unusedSectionVars false
universe u

variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{u} K} {ρ κ : Type} [Fintype ρ] [Fintype κ]

theorem diteEqLeftOfFintypeGt {N : Type} [CoordinateAlphabet N] [DecidableEq N] (F : PartitionPath N → M.F) (s : FilteredColumnSystem N ρ κ) :
    integratedColumnRank F s = jd s.v (fun i => F (s.x i)) s.β := by
  have e : Fintype.ofFinite ρ = ‹Fintype ρ› := Subsingleton.elim _ _
  unfold integratedColumnRank
  rw [dif_pos (Finite.of_fintype ρ), e]
  rfl

private theorem submoduleSystemEqU (U : M.Sub Unit) : SubmoduleSystem.Sub.columnImage (fun _ : Unit => (1 : K)) U = U :=
  Subtype.ext <| Submodule.ext fun x => by
    rw [SubmoduleSystem.Sub.scalarColumnImageIff]
    refine ⟨fun ⟨w, hw, e⟩ => ?_, fun h => ⟨x (), h, funext fun _ => (one_smul _ _).symm⟩⟩
    rw [e]; simpa using hw

section
variable [DecidableEq ρ] {v : Matrix ρ κ ℤ} (hm : M.mass = 1) (hvImpl : GaussianRealCondition v)
include hm hvImpl
theorem integrableInProof_2 (y : κ → M.F) (β : κ → ℝ) : Integrable (stepCard v y β) := by
  rw [stepIdentity_12 hm hvImpl]; exact L2Filtration.integrableGtStep_5 _
theorem natAbsIdentity_12 (y : κ → M.F) (β : κ → ℝ) : jd v y β = jd v (fun i => (y i).shift (β i)) 0 := by
  simp only [jd, stepCard, L2Filtration.natAbsEqStep, Pi.zero_apply, sub_zero]
theorem subLeDist_8 (y y' : κ → M.F) (β : κ → ℝ) : |jd v y β - jd v y' β| ≤ ∑ i, dist (y i) (y' i) := by
  have key : ∀ z z' : κ → M.F, jd v z 0 - jd v z' 0 ≤ ∑ i, dist (z i) (z' i) := fun z z' => by
    have int := fun i (_ : i ∈ Finset.univ) => L2Filtration.integrableGtRel_2 (z i) (z' i)
    rw [jd, jd, ← integral_sub (integrableInProof_2 hm hvImpl z 0) (integrableInProof_2 hm hvImpl z' 0)]
    calc _ ≤ ∫ b, ∑ i, RealValuedLattice.rel ((z i).step b) ((z' i).step b) :=
          integral_mono ((integrableInProof_2 hm hvImpl z 0).sub (integrableInProof_2 hm hvImpl z' 0))
            (integrable_finsetSum _ int) fun b => by
              simpa [stepCard] using
                subLeRel v (fun i => (z i).step b) fun i => (z' i).step b
      _ = ∑ i, ∫ b, RealValuedLattice.rel ((z i).step b) ((z' i).step b) := integral_finsetSum _ int
      _ ≤ _ := Finset.sum_le_sum fun i _ =>
          L2Filtration.relLeDist_3 (FiniteMassSubmoduleSystem.matrixEqRange.trans hm) (z i) (z' i)
  have h := fun y y' : κ → M.F => key (fun i => (y i).shift (β i)) fun i => (y' i).shift (β i)
  simp only [L2Filtration.distIdentity_17, ← natAbsIdentity_12 hm hvImpl] at h
  exact abs_sub_le_iff.2 ⟨h y y', by simpa only [dist_comm] using h y' y⟩
theorem mulIdentity_317 (ξ : ℝ≥0) (y : κ → M.F) (β : κ → ℝ) :
    jd v (fun i => ξ • y i) (fun i => ξ * β i) = ξ * jd v y β := by
  rw [stepIdentityEq_2 hm hvImpl, stepIdentityEq_2 hm hvImpl, mulIdentity_310, L2Filtration.mulIdentity_2]
theorem convexOnUniv (y : κ → M.F) : ConvexOn ℝ Set.univ (jd v y) := by
  refine ⟨convex_univ, fun β _ β' _ s t hs ht hst => ?_⟩
  rcases hs.eq_or_lt with rfl | hs
  · simp_all
  rcases ht.eq_or_lt with rfl | ht
  · simp_all
  lift s to ℝ≥0 using hs.le
  lift t to ℝ≥0 using ht.le
  have := L2Filtration.measureIdentityIntegralMonoAeLe
    (stepBoundInProof_20 hvImpl y β β' (by exact_mod_cast hs.ne') (by exact_mod_cast ht.ne') hst)
  rwa [L2Filtration.addIdentity, L2Filtration.mulIdentity_2, L2Filtration.mulIdentity_2, ← stepIdentityEq_2 hm hvImpl, ← stepIdentityEq_2 hm hvImpl,
    ← stepIdentityEq_2 hm hvImpl] at this
end

theorem maxIdentity_9 (hm : M.mass = 1) (y y' : M.F) (ϑ : ℝ) :
    jd (fun (_ : Unit) (_ : Bool) => 1) (fun b => if b then y' else y) (fun b => if b then ϑ else 0) =
      ∫ p, max p.1 (p.2 + ϑ) ∂ L2Filtration.jointRankMeasure y y' := by
  have hvImpl : GaussianRealCondition (ρ := Unit) (κ := Bool) fun _ _ => 1 := fun _ => ⟨true, fun _ => by simp⟩
  set J := subInProof_98 hvImpl (fun b => if b then y' else y) fun b => if b then ϑ else 0
  have hw : ∀ b, J.step b = y.step b ⊔ y'.step (b - ϑ) := fun b => by
    refine (stepIdentity_14 hvImpl _ _ b).trans ?_
    simp [columnSpan, iSup_bool_eq, submoduleSystemEqU, sup_comm]
  have hmax : Measurable fun p : ℝ × ℝ => max p.1 (p.2 + ϑ) := by fun_prop
  have hl : J.rankMeasure = (L2Filtration.jointRankMeasure y y').map fun p => max p.1 (p.2 + ϑ) := L2Filtration.measureExtOfIciEq J fun a => by
    have e : (fun p : ℝ × ℝ => max p.1 (p.2 + ϑ)) ⁻¹' Set.Ici a =
        Set.Ici a ×ˢ Set.univ ∪ Set.univ ×ˢ Set.Ici (a - ϑ) := by
      ext p; simp [le_max_iff]
    have u := measureReal_union_add_inter (μ := L2Filtration.jointRankMeasure y y') (s := Set.Ici a ×ˢ Set.univ)
      (t := Set.univ ×ˢ Set.Ici (a - ϑ)) (MeasurableSet.univ.prod measurableSet_Ici)
    rw [Set.prod_inter_prod, Set.inter_univ, Set.univ_inter, L2Filtration.jointRankMeasure_Ici_prod_Ici, L2Filtration.measureEqStep_2,
      L2Filtration.measureEqStep_3] at u
    rw [map_measureReal_apply hmax measurableSet_Ici, e, hw]
    linarith [RealValuedLattice.val_sup_add_val_inf (y.step a) (y'.step (a - ϑ))]
  rw [stepIdentityEq_2 hm hvImpl, L2Filtration.firstMoment, hl]
  exact integral_map hmax.aemeasurable measurable_id.aestronglyMeasurable
theorem matrixEqSum_3 [DecidableEq ρ] (hm : M.mass = 1) (y : ρ → M.F) (β : ρ → ℝ) :
    jd (1 : Matrix ρ ρ ℤ) y β = ∑ j, ((y j).firstMoment + β j) := by
  have e : ∀ j, (y j).firstMoment + β j = ∫ b, (val (((y j).shift (β j)).step b) -
      if b < 0 then totalRank (M.Sub Unit) else 0) := fun j => by
    rw [← L2Filtration.stepIdentity_7, L2Filtration.natAbsEqAdd, FiniteMassSubmoduleSystem.matrixEqRange, hm, mul_one]
  simp only [e, jd]
  rw [← integral_finsetSum _ fun j _ => L2Filtration.integrableGtStep_5 _]
  congr 1; funext b
  simp only [stepCard, matrixEqSum_8, L2Filtration.natAbsEqStep, FiniteMassSubmoduleSystem.subCardEq, FiniteMassSubmoduleSystem.matrixEqRange, hm,
    Finset.sum_sub_distrib]
  split_ifs <;> simp

theorem tendstoGtElim {I : Type*} (l : Filter I) {A : Type} (M : I → FiniteMassSubmoduleSystem.{u} K) (hM : ∀ i, (M i).mass = 1)
    (y : ∀ i, A → (M i).F) (N : FiniteMassSubmoduleSystem.{u} K) (hN : N.mass = 1) (z : A → N.F) (sumLeMul : ∀ a b, (z a).rankMeasure {b} = 0)
    (h : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (a : κ → Option A) (β : κ → ℝ),
      GaussianRealCondition v → Tendsto (fun i => jd v (fun k => (a k).elim 0 (y i)) β) l
        (𝓝 (jd v (fun k => (a k).elim 0 z) β)))
    (v : Matrix ρ κ ℤ) (a : κ → Option (A × ℝ)) :
    Tendsto (fun i => FiniteMassSubmoduleSystem.rank (columnSpan v fun k => (a k).elim ⊤ (subInProof_78 (y i)))) l
      (𝓝 (FiniteMassSubmoduleSystem.rank (columnSpan v fun k => (a k).elim ⊤ (subInProof_78 z)))) := by
  classical
  let a' : κ → Option A := fun k => (a k).map Prod.fst
  let β : κ → ℝ := fun k => (a k).elim 1 fun p => -p.2
  have e0 : ∀ {L : FiniteMassSubmoduleSystem.{u} K} (w : A → L.F),
      FiniteMassSubmoduleSystem.rank (columnSpan v fun k => (a k).elim ⊤ (subInProof_78 w)) =
      stepInProof_6 v (fun k => (a' k).elim 0 w) β 0 := fun w => by
    unfold stepInProof_6
    congr 2
    funext k
    simp only [a', β]
    cases a k <;> simp [subInProof_78, L2Filtration.stepEqBot]
  have hI : ∀ {L : FiniteMassSubmoduleSystem.{u} K} (hL : L.mass = 1) (w : A → L.F) (s t : ℝ),
      ∫ r in s..t, stepInProof_6 v (fun k => (a' k).elim 0 w) β r = (t - s) * Fintype.card ρ -
        (jd (Matrix.fromCols v 1) (fun k => (Sum.elim a' (fun _ : ρ => none) k).elim 0 w)
                 (Sum.elim β fun _ => t) -
          jd (Matrix.fromCols v 1) (fun k => (Sum.elim a' (fun _ : ρ => none) k).elim 0 w)
            (Sum.elim β fun _ => s)) :=
    fun hL w s t => stepEqCard (y := fun k => (Sum.elim a' (fun _ : ρ => none) k).elim 0 w)
      hL v (fun _ => rfl) β s t
  simp only [e0]
  refine tendstoGt_15 (g := fun i => stepInProof_6 v (fun k => (a' k).elim 0 (y i)) β)
    (G := stepInProof_6 v (fun k => (a' k).elim 0 z) β) (fun i => antitoneStep _ _ _) (antitoneStep _ _ _)
    (continuousAtStep _ _ _ fun k => ?_) fun s t => ?_
  · simp only [a', β]
    cases a k with
    | none =>
      refine ContinuousAt.congr (f := fun _ => val (⊤ : N.Sub Unit)) continuousAt_const ?_
      filter_upwards [Iio_mem_nhds (show (0 : ℝ) - 1 < 0 by norm_num)] with c hc
      simp [L2Filtration.stepEqBot, (Set.mem_Iio.1 hc).le]
    | some p => simpa using L2Filtration.continuousAtGtStep (z p.1) (sumLeMul p.1 p.2)
  · simp only [hI (hM _), hI hN]
    have hu := matrixFromCols_2 (ρ := ρ) v
    exact ((h _ _ _ hu).sub (h _ _ _ hu)).const_sub _

section Laws
variable {N : Type} [CoordinateAlphabet N] [DecidableEq N] {M : FiniteMassSubmoduleSystem.{u} ℚ} (hm : M.mass = 1) (Q : PartitionPath N → Prop)
  (F : PartitionPath N → M.F)
include hm

omit hm [Fintype κ] [DecidableEq N] in
private theorem elimIdentity_76 {ρ' κ' : Type} [Fintype ρ'] (t : Matrix (ρ ⊕ ρ') (κ ⊕ κ') ℤ) (s : FilteredColumnSystem N ρ κ)
    (s' : FilteredColumnSystem N ρ' κ') (b : ℝ) : stepCard t (fun i => F (Sum.elim s.x s'.x i)) (Sum.elim s.β s'.β) b =
      stepCard s.v (fun i => F (s.x i)) s.β b + stepCard s'.v (fun i => F (s'.x i)) s'.β b +
        (FiniteMassSubmoduleSystem.rank (columnSpan t fun i => (F (Sum.elim s.x s'.x i)).step (b - Sum.elim s.β s'.β i)) -
          (FiniteMassSubmoduleSystem.rank (columnSpan s.v fun i => (F (s.x i)).step (b - s.β i)) +
            FiniteMassSubmoduleSystem.rank (columnSpan s'.v fun i => (F (s'.x i)).step (b - s'.β i)))) := by
  simp only [stepCard, Fintype.card_sum, Nat.cast_add]
  split_ifs <;> ring

theorem addIdentity_88 {ρ' κ' : Type} [DecidableEq ρ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ'] (s : FilteredColumnSystem N ρ κ)
    (s' : FilteredColumnSystem N ρ' κ') (h : s.IsAdmissible Q) (h' : s'.IsAdmissible Q) :
    integratedColumnRank F (s.directSum s') = integratedColumnRank F s + integratedColumnRank F s' := by
  simp only [diteEqLeftOfFintypeGt, FilteredColumnSystem.directSum, FilteredColumnSystem.blockUpperTriangular, jd]
  rw [← integral_add (integrableInProof_2 hm h.2 _ _) (integrableInProof_2 hm h'.2 _ _)]
  congr 1; funext b
  rw [elimIdentity_76, matrixEqInl_3]
  simp
theorem cardMatrixLe {ρ' κ' : Type} [DecidableEq ρ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ'] (s : FilteredColumnSystem N ρ κ)
    (s' : FilteredColumnSystem N ρ' κ') (p : Matrix ρ' ρ ℤ) (p' : Matrix ρ ρ' ℤ) (q : Matrix κ κ' ℤ) (h : s.IsAdmissible Q)
    (h' : s'.IsAdmissible Q) (e : p * p' = 1) (e' : p' * p = 1) (hvImpl : s'.v = p * s.v * q)
    (hq : ∀ i i', q i i' ≠ 0 → s.x i = s'.x i' ∧ s'.β i' ≤ s.β i) : integratedColumnRank F s' ≤ integratedColumnRank F s := by
  have hc : Fintype.card ρ' = Fintype.card ρ := by
    simpa using (LinearEquiv.ofLinear (Matrix.toLin' p') (Matrix.toLin' p)
      (by rw [← Matrix.toLin'_mul, e', Matrix.toLin'_one])
      (by rw [← Matrix.toLin'_mul, e, Matrix.toLin'_one])).finrank_eq
  have hp : intMatrixCast ℚ p' * intMatrixCast ℚ p = 1 := (Matrix.map_mul (f := Int.castRingHom ℚ)).symm.trans
    (by rw [e']; exact Matrix.map_one _ (map_zero _) (map_one _))
  rw [diteEqLeftOfFintypeGt, diteEqLeftOfFintypeGt]
  refine integral_mono (integrableInProof_2 hm h'.2 _ _) (integrableInProof_2 hm h.2 _ _) fun b => ?_
  simp only [stepCard, hc]
  refine sub_le_sub_right ?_ _
  rw [hvImpl, Matrix.mul_assoc, ← mulIdentity_349, addZero hp]
  refine powLePowLeftSuccLeSuccLe (mulBoundInProof_94 _ _ fun i i' hNeInProof => ?_)
  obtain ⟨hx, hβ⟩ := hq i i' hNeInProof
  rw [hx]; exact (F _).anti (by linarith)
theorem addIdentityIntegralAddLe {ρ' κ' : Type} [DecidableEq ρ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ'] (s : FilteredColumnSystem N ρ κ)
    (w : Matrix ρ κ' ℤ) (s' : FilteredColumnSystem N ρ' κ') (h : s.IsAdmissible Q) (h' : s'.IsAdmissible Q) (h'' : (s.blockUpperTriangular w s').IsAdmissible Q) :
    integratedColumnRank F (s.directSum s') ≤ integratedColumnRank F (s.blockUpperTriangular w s') := by
  rw [addIdentity_88 hm Q F s s' h h']
  simp only [diteEqLeftOfFintypeGt, FilteredColumnSystem.blockUpperTriangular, jd]
  rw [← integral_add (integrableInProof_2 hm h.2 _ _) (integrableInProof_2 hm h'.2 _ _)]
  refine integral_mono ((integrableInProof_2 hm h.2 _ _).add (integrableInProof_2 hm h'.2 _ _))
    (integrableInProof_2 hm h''.2 _ _) fun b => ?_
  have := inlLeMatrix s.v w s'.v fun i =>
    (F (Sum.elim s.x s'.x i)).step (b - Sum.elim s.β s'.β i)
  simp only [Sum.elim_inl, Sum.elim_inr] at this
  simp only [elimIdentity_76]
  linarith
theorem addEqCard_2 [DecidableEq ρ] (s : FilteredColumnSystem N ρ κ) (c : ℝ) (h : s.IsAdmissible Q) :
    integratedColumnRank F (s.withShifts fun i => s.β i + c) = integratedColumnRank F s + Fintype.card ρ * c := by
  have hvImpl : GaussianRealCondition s.v := h.2
  rw [diteEqLeftOfFintypeGt, diteEqLeftOfFintypeGt]
  simp only [FilteredColumnSystem.withShifts]
  rw [stepIdentityEq_2 hm hvImpl, stepIdentityEq_2 hm hvImpl, addEqNatAbs, L2Filtration.natAbsEqAdd, FiniteMassSubmoduleSystem.subEqCard_3, hm]
  ring
theorem integralCongrAeOfForallEq_2 [DecidableEq κ] (s : FilteredColumnSystem N ρ κ) (i : κ) (q : ℤ) (hq : q ≠ 0) :
    integratedColumnRank F (s.scaleAndShiftColumn i q 0) = integratedColumnRank F s := by
  have e : ∀ U : κ → M.Sub Unit, columnSpan (s.scaleAndShiftColumn i q 0).v U = columnSpan s.v U := fun U => by
    unfold columnSpan
    refine iSup_congr fun k => ?_
    by_cases hk : k = i
    · subst hk
      simpa [FilteredColumnSystem.scaleAndShiftColumn] using matrixEqMul_24 (Int.cast_ne_zero.2 hq) (fun j => (s.v j k : ℚ)) (U k)
    · simp [FilteredColumnSystem.scaleAndShiftColumn, hk]
  simp only [diteEqLeftOfFintypeGt, jd, stepCard, e]
  simp [FilteredColumnSystem.scaleAndShiftColumn]
end Laws

end ArithmeticProofFramework
