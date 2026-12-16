module

public import P.Framework.GaussianModelRealization.FlatEvaluations.EqvEvalIff
public import P.Framework.GaussianModelRealization.FlatEvaluations.SegmentSubsetConvexHullConvexHull

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.FlatRecTheory

variable {I : Finset BinaryIndex} {x : PartitionPath BinaryIndex} {j : ℕ}

theorem logUnivLeLog (Y : SamplePartition BinaryIndex) : logUniv_2 Y I j ≤ 2 ^ j * Real.log (Fintype.card (MatrixAckData I)) := by
  have hc : (univ.image (UniformDyadicSample.lab (I := I) (j := j) Y)).card ≤ Fintype.card (MatrixAckData I) ^ 2 ^ j :=
    (card_image_le.trans_eq card_univ).trans ((Fintype.card_subtype_le _).trans_eq (by simp))
  have hl := Real.log_pow (Fintype.card (MatrixAckData I) : ℝ) (2 ^ j)
  push_cast at hl
  rw [logUniv_2, ← hl]
  obtain h | h := Nat.eq_zero_or_pos (univ.image (UniformDyadicSample.lab (I := I) (j := j) Y)).card
  · rw [h, Nat.cast_zero, Real.log_zero]; exact_mod_cast Real.log_natCast_nonneg _
  · exact Real.log_le_log (by exact_mod_cast h) (by exact_mod_cast hc)

private theorem castSuccEqSucc {n : ℕ} (e : Fin (n + 1) → ℝ) (h0 : e 0 = 0) (L : Fin (n + 2) → ℝ)
    (hL : L (Fin.last _) = 0) : ∑ i, e i * (L i.castSucc - L i.succ) =
      ∑ α : Fin n, (e α.succ - e α.castSucc) * L α.succ.castSucc := by
  simp only [mul_sub, sub_mul, sum_sub_distrib]
  rw [Fin.sum_univ_succ (f := fun i => e i * L i.castSucc),
    Fin.sum_univ_castSucc (f := fun i => e i * L i.succ)]
  simp only [h0, zero_mul, zero_add, Fin.succ_last, hL, mul_zero, add_zero, Fin.succ_castSucc]

def idealMemAdjoin {n : ℕ} (e : Fin n → ℝ) (N : Fin n → ℕ) (j : ℕ) (i : Fin n) : mvPolynomialMatrix (Fin (N i)) :=
  elimPos (Fin (N i)) (fun α => if α ≤ i then e α * derivMemW j else 0)
    (-(e i * derivMemW j / 2 * Real.log (Fintype.card (Fin (N i)))))

theorem cMFieldPropertiesLeLog (hx : TagCondition I x) : ∃ (n : ℕ) (e : Fin n → ℝ), Monotone e ∧
    (∀ i, 0 ≤ e i) ∧ ∀ j, #I ≤ j →
    ∃ (N : Fin n → ℕ) (f : UniformDyadicSample I j ≃ ∀ i, Fin (N i)),
      (∀ i, Real.log (N i) ≤ 2 ^ j * Real.log (Fintype.card (MatrixAckData I))) ∧
      (cMFieldProperties_2 I j x).ZXCondition ((mvPolynomialMatrix.productSubmodules (idealMemAdjoin e N j)).comapSubmodule f) ∧
      (mvPolynomialMatrix.subInProof_9 _).ZXCondition ((mvPolynomialMatrix.productSubmodules (idealMemAdjoin 0 N j)).comapSubmodule f) := by
  obtain ⟨n, e, he, he0, hE⟩ := strictMonoEqUniv fun _ => ePosInProof (x := x)
  have hP : x.IsFinitelySupportedFiltration := ⟨I, hx.2⟩
  let Y : Fin (n + 2) → SamplePartition BinaryIndex := Fin.snoc (x ∘ e) ⊤
  have hLocGt : ∀ m : Fin (n + 1), Y m.castSucc = x (e m) := fun m => by simp [Y]
  have hSubgroupZModEqSubmodule : Monotone Y := fun a b hab => by
    induction b using Fin.lastCases with
    | last => simp [Y]
    | cast b =>
      induction a using Fin.lastCases with
      | last => exact absurd hab (not_le.2 (Fin.castSucc_lt_last b))
      | cast a => rw [hLocGt, hLocGt]; exact hx.2.mono (he.monotone (Fin.castSucc_le_castSucc_iff.1 hab))
  have hY0Impl : Y 0 = ⊥ := by rw [← Fin.castSucc_zero, hLocGt, he0, hx.1.2 0 le_rfl]
  refine ⟨n + 1, e, he.monotone, fun i => he0 ▸ he.monotone (Fin.zero_le i), fun j hj => ?_⟩
  obtain ⟨N, f, hN, hf⟩ := derivationIdentity hj Y hSubgroupZModEqSubmodule (hY0Impl ▸ bot_le) (by simp [Y])
  have hInrIdentity_6 : ∀ Z : SamplePartition BinaryIndex, 0 ≤ logUniv_2 Z I j := fun _ => Real.log_natCast_nonneg _
  refine ⟨N, f, fun i => ?_, zXCondition_3 (recGt_2 I j x (singleIdentity_5 x))
    ((ImpCongrRightData.productSubmodules fun i => elimPosGt _ _ _).comapSubmodule f) ?_ ?_ ?_, zXCondition_3 (ImpCongrRightData.subInProof_9 _)
    ((ImpCongrRightData.productSubmodules fun i => elimPosGt _ _ _).comapSubmodule f) (fun _ => Or.inl rfl)
    (fun _ β β' h => f.injective (funext fun i => h ⟨i, none⟩ rfl)) ?_⟩
  · rw [hN]; linarith [hInrIdentity_6 (Y i.succ), logUnivLeLog (I := I) (j := j) (Y i.castSucc)]
  · rintro (_ | ⟨u, hu⟩)
    · exact Or.inl rfl
    obtain ⟨α, -, rfl⟩ := mem_image.1 (hE ▸ hu)
    exact Or.inr ⟨⟨α.succ, some α.succ⟩, by simp [mvPolynomialMatrix.comapSubmodule, mvPolynomialMatrix.productSubmodules, idealMemAdjoin, elimPos, cMFieldProperties_2, cMFieldProperties_3]⟩
  · rintro (_ | ⟨u, hu⟩) β β' h
    · exact f.injective (funext fun i => h ⟨i, none⟩ rfl)
    obtain ⟨α, -, rfl⟩ := mem_image.1 (hE ▸ hu)
    show UniformDyadicSample.lab _ β = UniformDyadicSample.lab _ β'
    rw [← hLocGt]
    refine (hf _ β β').2 fun i hi => h ⟨i, some α.succ⟩ ?_
    simp [mvPolynomialMatrix.comapSubmodule, mvPolynomialMatrix.productSubmodules, idealMemAdjoin, elimPos, cMFieldProperties_2, cMFieldProperties_3, Fin.castSucc_le_castSucc_iff.1 hi]
  · have hs := castSuccEqSucc e he0 (fun m => logUniv_2 (Y m) I j) (by simp [Y, logUnivEqZero])
    simp only [hLocGt] at hs
    show -ioiLogUniv x I j ≤ ∑ i, -(e i * derivMemW j / 2 * Real.log (Fintype.card (Fin (N i))))
    rw [succIdentity hP e he he0 (hE ▸ singleIdentity_16 hP), ← hs, mul_sum, ← sum_neg_distrib]
    exact le_of_eq (sum_congr rfl fun i _ => by rw [Fintype.card_fin, hN, hLocGt]; ring)
  · simp [mvPolynomialMatrix.comapSubmodule, mvPolynomialMatrix.productSubmodules, idealMemAdjoin, elimPos, mvPolynomialMatrix.subInProof_9]

private theorem mulMemIcc_2 {n : ℕ} {e : Fin n → ℝ} (he : Monotone e) (h0 : ∀ i, 0 ≤ e i) (j : ℕ)
    (i α : Fin n) : (if α ≤ i then e α * derivMemW j else 0) ∈ Set.Icc 0 (e i * derivMemW j) := by
  have hw := (valuePos_10 j).le
  split_ifs with h
  · exact ⟨mul_nonneg (h0 α) hw, mul_le_mul_of_nonneg_right (he h) hw⟩
  · exact ⟨le_rfl, mul_nonneg (h0 i) hw⟩

private theorem productSubmodulesLeExp (F : Flat) {s G : ℝ} (hs : 0 < s) (hG : 0 < G) {n : ℕ}
    {e e' : Fin n → ℝ} (he : Monotone e) (h0 : ∀ i, 0 ≤ e i) (heImpl : Monotone e')
    (h0Impl : ∀ i, 0 ≤ e' i) {N : Fin n → ℕ} [Nonempty (∀ i, Fin (N i))] {C : ℝ}
    (hN : ∀ i, Real.log (N i) ≤ 2 ^ j * C) :
    (evalEqZero s (mvPolynomialMatrix.productSubmodules (idealMemAdjoin e N j)) (mvPolynomialMatrix.productSubmodules (idealMemAdjoin e' N j))).ex F G ≤
      ∏ i, Real.exp ((e' i - e i) ^ 2 / (2 * s) * C / G) := by
  refine (productSubmodulesLeProd F hs.le hG (fun i => elimPosGt _ _ _) fun i => elimPosGt _ _ _).trans
    (prod_le_prod₀ (fun i _ => kroneckerMapTraceEnd.valueNonneg_16 _ _ _) fun i _ => ?_)
  have : Nonempty (Fin (N i)) := ⟨Classical.arbitrary (∀ i, Fin (N i)) i⟩
  have hw := (valuePos_10 j).le
  refine (elimPosLeExp F (mul_nonneg (h0 i) hw) (mul_nonneg (h0Impl i) hw) (mulMemIcc_2 he h0 j i)
    (mulMemIcc_2 heImpl h0Impl j i) hs hG).trans ?_
  rw [Real.exp_le_exp, Fintype.card_fin]
  refine div_le_div_of_nonneg_right ?_ hG.le
  have hsq : (e' i * derivMemW j - e i * derivMemW j) ^ 2 = (e' i - e i) ^ 2 * (2 / 2 ^ j) := by
    rw [← sub_mul, mul_pow, powIdentity_43]
  have hN' : Real.log (N i) / 2 ^ j ≤ C := by rw [div_le_iff₀ (by positivity)]; linarith [hN i]
  calc _ = (e' i - e i) ^ 2 / (2 * s) * (Real.log (N i) / 2 ^ j) := by
        rw [hsq]; field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hN' (by positivity)

private theorem existsExpLog (F : Flat) (hx : TagCondition I x) {s G : ℝ} (hs : 0 < s) (hG : 0 < G) :
    ∃ B, ∀ j, #I ≤ j → (evalEqZero s (mvPolynomialMatrix.subInProof_9 _) (cMFieldProperties_2 I j x)).ex F G ≤ B ∧
      (evalEqZero s (cMFieldProperties_2 I j x) (mvPolynomialMatrix.subInProof_9 _)).ex F G ≤ B := by
  obtain ⟨n, e, he, h0, hfr⟩ := cMFieldPropertiesLeLog hx
  refine ⟨∏ i, Real.exp (e i ^ 2 / (2 * s) * Real.log (Fintype.card (MatrixAckData I)) / G),
    fun j hj => ?_⟩
  obtain ⟨N, f, hN, hp, hq⟩ := hfr j hj
  have : Nonempty (∀ i, Fin (N i)) := have := UniformDyadicSample.nonempty_of_isPushforward hj; ⟨f (Classical.arbitrary _)⟩
  constructor
  · refine ((matrixInProof_132 hq hp).sumLeCard F hG).trans ((comapSubmoduleIdentity_34 F f _ _).trans_le ?_)
    exact (productSubmodulesLeExp F hs hG monotone_const (fun _ => le_rfl) he h0 hN).trans_eq (by simp)
  · refine ((matrixInProof_132 hp hq).sumLeCard F hG).trans ((comapSubmoduleIdentity_34 F f _ _).trans_le ?_)
    exact (productSubmodulesLeExp F hs hG he h0 monotone_const (fun _ => le_rfl) hN).trans_eq (by simp)

theorem atTopLeB (F : Flat) {x y : PartitionPath BinaryIndex} (hx : TagCondition I x) (hy : TagCondition I y) {s : ℝ}
    (hs : 0 < s) : ∃ B, ∀ᶠ j in atTop, (evalEqZero s (cMFieldProperties_2 I j y) (cMFieldProperties_2 I j x)).ex F s ≤ B := by
  obtain ⟨B, hB⟩ := existsExpLog F hx (half_pos hs) hs
  obtain ⟨B', hB'⟩ := existsExpLog F hy (half_pos hs) hs
  refine ⟨B * B', (eventually_ge_atTop #I).mono fun j hj => ?_⟩
  have h := zXConditionShift (s / 2) (s / 2) (cMFieldProperties_2 I j y) (cMFieldProperties_2 I j x)
  rw [add_halves] at h
  refine (h.sumLeCard F hs).trans ?_
  rw [kroneckerMapTraceEnd.mulIdentity_46, shiftIdentity_6]
  exact mul_le_mul (hB j hj).1 (hB' j hj).2 (kroneckerMapTraceEnd.valueNonneg_16 _ _ _)
    ((kroneckerMapTraceEnd.valueNonneg_16 _ _ _).trans (hB j hj).1)

end ArithmeticProofFramework.FlatRealization.FlatRecTheory
