module
public import P.DiophantineApplications.CurveDerivativeSizes.LiftConditionCondition

@[expose] public section

noncomputable section
namespace Corollaries.Curves
open NumberField Module Arithmetic.V Arithmetic.V.EffectiveForm Corollaries.ModelValuationSubringFieldAdjoinData

section Aux
variable {L F : Type} [Field L] [Field F]

private theorem mulIdentity_138 (z : PointImpl L F) {x y : L} (hx : x ∈ z.A) (hy : y ∈ z.A) :
    z.val (x * y) = z.val x * z.val y := by
  simp only [PointImpl.val, hx, hy, z.A.mul_mem hx hy, ↓reduceDIte]
  rw [← map_mul]
  rfl

private theorem oneIdentity_101 (z : PointImpl L F) : z.val 1 = 1 := by
  simp only [PointImpl.val, z.A.one_mem, ↓reduceDIte]
  rw [← map_one z.φ]
  rfl

private theorem pointZeroMemEq (z : PointImpl L F) {x u : L} (hx : x ∈ z.A) (hu : u ∈ z.A) (hu' : u⁻¹ ∈ z.A)
    (h0 : z.val u ≠ 0) : z.val (x / u) = z.val x / z.val u := by
  have hNeInProof : u ≠ 0 := by
    rintro rfl
    apply h0
    simp only [PointImpl.val, z.A.zero_mem, ↓reduceDIte]
    rw [← map_zero z.φ]
    rfl
  have hinv : z.val u⁻¹ = (z.val u)⁻¹ := by
    apply eq_inv_of_mul_eq_one_right
    rw [← mulIdentity_138 z hu hu', mul_inv_cancel₀ hNeInProof, oneIdentity_101]
  rw [div_eq_mul_inv, mulIdentity_138 z hx hu', hinv, div_eq_mul_inv]

end Aux

theorem hunitInProof_2 : CorollariesCurvesCondition_13 := by
  intro hT k F L Z M ν _ _ _ _ _ _ _ _ _ D z 𝒰 co S Ξ c p v E h𝒰 hS htriImpl powerSeriesCoeff_13 finsuppSingle_53 a b
    ha hb hunit
  have hvalImpl : ∀ i, ∀ u ∈ Ξ i,
      z.val (D i u / u) = z.val (D i u) / z.val u ∧ z.val (D i u / u) ≠ 0 := by
    intro i u hu
    obtain ⟨hAuxInProof_8, hAuxInProof_7⟩ := powerSeriesCoeff_13 i u hu
    obtain ⟨hMem_23, hIntegrableOnEqBy_3, hu0, -, hDA⟩ := h𝒰 u hAuxInProof_8
    have hq := pointZeroMemEq z (hDA i).1 hMem_23 hIntegrableOnEqBy_3 hu0
    refine ⟨hq, ?_⟩
    rw [hq]
    exact div_ne_zero (h𝒰 _ hAuxInProof_7).2.2.1 hu0
  have key : ∀ x : M → L, (∀ i, x i ∈ Ξ i) →
      matrixDet_3 p v (fun s => Sum.inr (co (x s))) = ∏ i, z.val (D i (x i) / x i) := by
    intro x hx
    have hA : ∀ i, x i ∈ z.A ∧ (x i)⁻¹ ∈ z.A ∧ ∀ s, D s (x i) ∈ z.A := fun i =>
      ⟨(h𝒰 _ (powerSeriesCoeff_13 i _ (hx i)).1).1, (h𝒰 _ (powerSeriesCoeff_13 i _ (hx i)).1).2.1,
        fun s => ((h𝒰 _ (powerSeriesCoeff_13 i _ (hx i)).1).2.2.2.2 s).1⟩
    rw [← hT k L F M D Ξ z x htriImpl hx hA]
    unfold matrixDet_3
    congr 1
    ext s t
    simp only [Matrix.of_apply]
    rw [((h𝒰 _ (powerSeriesCoeff_13 t _ (hx t)).1).2.2.2.2 s).2, (h𝒰 _ (powerSeriesCoeff_13 t _ (hx t)).1).2.2.2.1]
  have hNeInProof : ∀ x : M → L, (∀ i, x i ∈ Ξ i) → ∏ i, z.val (D i (x i) / x i) ≠ 0 := fun x hx =>
    Finset.prod_ne_zero_iff.2 fun i _ => (hvalImpl i _ (hx i)).2
  have h := finsuppSingle_53 (fun w s => Sum.inr (co (a s w))) (fun w s => Sum.inr (co (b s w)))
    (fun w => by rw [key _ fun i => ha i w]; exact hNeInProof _ fun i => ha i w)
    (fun w => by rw [key _ fun i => hb i w]; exact hNeInProof _ fun i => hb i w)
  have hif : ∀ w : FinitePlace F,
      ¬ ((∀ j, c j ≠ 0 → w (c j) = 1) ∧ ∃ s, w (p (Sum.inr (co (b s w)))) ≠ 1) := by
    rintro w ⟨hc, s, hs⟩
    apply hs
    have hAuxInProof_2 := h𝒰 _ (powerSeriesCoeff_13 s _ (hb s w)).1
    rw [hAuxInProof_2.2.2.2.1]
    refine hunit w (fun e he => ?_) s
    obtain ⟨he0, j, hj⟩ := hS e he
    rw [← hj]
    exact hc j (hj ▸ he0)
  simp only [hif, ite_false, sub_zero] at h
  simp only [key _ fun i => ha i _, key _ fun i => hb i _, map_prod] at h
  have hLogEqArithmetic : ∀ w : InfinitePlace F, Real.log (∏ i, w (z.val (D i (a i w) / a i w))) =
      ∑ i, Real.log (w (z.val (D i (a i w) / a i w))) := fun w =>
    Real.log_prod fun i _ => (InfinitePlace.pos_iff.2 (hvalImpl i _ (ha i w)).2).ne'
  have hLogIdentity_52 : ∀ w : FinitePlace F, Real.log (∏ i, w (z.val (D i (b i w) / b i w))) =
      ∑ i, Real.log (w (z.val (D i (b i w) / b i w))) := fun w =>
    Real.log_prod fun i _ => (FinitePlace.pos_iff.2 (hvalImpl i _ (hb i w)).2).ne'
  simp only [hLogEqArithmetic, hLogIdentity_52] at h
  have hfin : ∀ i ∈ (Finset.univ : Finset M),
      (fun w : FinitePlace F => Real.log (w (z.val (D i (b i w) / b i w)))).HasFiniteSupport := by
    intro i _
    refine ((Ξ i).finite_toSet.biUnion fun u hu =>
      FinitePlace.hasFiniteMulSupport (hvalImpl i u hu).2).subset ?_
    intro w hw
    simp only [Function.mem_support] at hw
    simp only [Set.mem_iUnion]
    refine ⟨b i w, hb i w, ?_⟩
    intro h1
    simp only at h1
    exact hw (by rw [h1, Real.log_one])
  unfold infinitePlaceMult_5
  rw [← Finset.sum_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  beta_reduce
  rw [Finset.sum_add_distrib, Finset.sum_comm, sum_finsum_comm _ _ hfin]
  simpa only [Finset.mul_sum] using h

end Corollaries.Curves
