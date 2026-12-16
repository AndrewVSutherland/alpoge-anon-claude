module

public import P.Framework.GaussianModelRealization.GaussianModels.GramRead
public import P.Framework.GaussianModelRealization.GaussianModels.UnivInductionOnGt
public import P.Framework.GaussianModelRealization.GaussianModels.SubBotLeMonoIntervalIntegralData

@[expose] public section

open Finset
open scoped NNReal ENNReal
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.BotSupEqIntegrableOnExpMulIicTheory
open SubmoduleSystem SubmoduleSystem.Sub

variable {r : CardMonoCondition (PartitionPath BinaryIndex) (PartitionPath BinaryIndex)} {I : Finset BinaryIndex} {A : InjectiveIdentityMatrixAgreeTagData r I}
  {ι σ : Type} [Fintype ι] [Fintype σ] [DecidableEq σ]

theorem aevalIffIdentity_3 (x : PartitionPath BinaryIndex) : aevalIffEvalIff x 0 = PartitionPath.zero := by
  simp [aevalIffEvalIff]

private theorem aevalIffIdentity_19 y (_ : Bool) : A.pc (aevalIffEvalIff y 0) = A.pc PartitionPath.zero := by
  rw [aevalIffIdentity_3]

private theorem polynomialIff y (_ : Bool) : A.pr (aevalIffEvalIff y 0) = A.pr PartitionPath.zero := by
  rw [aevalIffIdentity_3]

theorem arithmeticActionAevalIdentity (h : MatrixMoveTagData r) (A : InjectiveIdentityMatrixAgreeTagData r I) {x : PartitionPath BinaryIndex} (hx : TagCondition I x) :
    EuclideanSpaceInnerCondition A.r (fun (_ : Bool) y => A.pc (aevalIffEvalIff x y)) (fun _ y => A.pr (aevalIffEvalIff x y))
      fun _ _ => PartitionPath.entropyProfilePairing I x x :=
  let ⟨q, ξ, r', hF, hg, hN⟩ := h.chain I (fun _ => x) (fun _ => hx.1) hx.valueNonnegMatrix
  ⟨q, ξ, r', hF, hg, fun b a m => by
    rw [← hN]
    exact A.agree (fun k => ⟨aevalIffEvalIff x (b k).2.1, (b k).2.2⟩) (fun i => ⟨aevalIffEvalIff x (a i).2.1, (a i).2.2⟩)
      m (fun _ => hx.aevalIffEvalIff _) fun _ => hx.aevalIffEvalIff _⟩

abbrev submoduleMatrix_5 (ρ : PreorderSubMonotoneTagData A.r) : ρ.Sub Unit := ρ.K ⟨A.pr PartitionPath.zero, 0⟩
abbrev U0Impl (ρ : PreorderSubMonotoneTagData A.r) (c : ℝ) : ρ.Sub Unit := ρ.U ⟨A.pc PartitionPath.zero, c⟩
abbrev step1Impl (ρ : PreorderSubMonotoneTagData A.r) (x : PartitionPath BinaryIndex) (c b : ℝ) : ρ.Sub Unit :=
  ρ.aevalEqRange ⟨A.pr PartitionPath.zero, 0⟩ (fun y => A.pc (aevalIffEvalIff x y)) c b
def AevalIffInjectiveIdentityCondition (A : InjectiveIdentityMatrixAgreeTagData r I) (u : A.C) : Prop :=
  u = A.pc PartitionPath.zero ∨ ∃ x b, TagCondition I x ∧ 0 < valuationBound_22 I x ∧ u = A.injectiveIdentity x b

section cut
variable {C R : Type} {r : CardMonoCondition C R} (ρ : PreorderSubMonotoneTagData r) (k₀ : Tag R) (γ : ℝ → C) (c b : ℝ)

theorem traceEqZero_2 : ρ.K k₀ ≤ ρ.aevalEqRange k₀ γ c b :=
  (ρ.isGLBEqMul k₀ γ c b).2 fun _ ⟨_, _, e⟩ => e ▸ le_sup_right

theorem leRflZeroMulLe {y : ℝ} (hy : 0 ≤ y) : ρ.aevalEqRange k₀ γ c b ≤ ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀ :=
  (ρ.isGLBEqMul k₀ γ c b).1 ⟨y, hy, rfl⟩

theorem zeroMulSubZeroLe : ρ.aevalEqRange k₀ γ c b ≤ ρ.U ⟨γ 0, c⟩ ⊔ ρ.K k₀ := by
  simpa using leRflZeroMulLe ρ k₀ γ c b le_rfl
end cut

theorem unfoldEqInProof_3 (b : ℝ) : gaussianRealReal_2 0 b = if b ≤ 0 then 1 else 0 := by
  unfold gaussianRealReal_2; split_ifs <;> simp [*]

variable (ρ : PreorderSubMonotoneTagData A.r)

theorem submoduleMatrixBound_5 (x : PartitionPath BinaryIndex) (c b : ℝ) : step1Impl ρ x c b ≤ U0Impl ρ c ⊔ submoduleMatrix_5 ρ := by
  simpa only [aevalIffIdentity_3] using zeroMulSubZeroLe ρ ⟨A.pr PartitionPath.zero, 0⟩ (fun y => A.pc (aevalIffEvalIff x y)) c b

theorem submoduleMatrixIdentity_2 (h : MatrixMoveTagData r) {x : PartitionPath BinaryIndex} (hx : TagCondition I x) (b : ℝ) :
    (∃ u, AevalIffInjectiveIdentityCondition A u ∧ ∀ c, step1Impl ρ x c b = ρ.U ⟨u, c⟩ ⊔ submoduleMatrix_5 ρ) ∨ ∀ c, step1Impl ρ x c b = submoduleMatrix_5 ρ := by
  have hF := arithmeticActionAevalIdentity h A hx
  rcases lt_or_ge 0 (valuationBound_22 I x) with hs | hs
  · exact Or.inl ⟨A.injectiveIdentity x b, Or.inr ⟨x, b, hx, hs, rfl⟩, fun c =>
      (hF.supLeBelowEq (aevalIffIdentity_19 x) (polynomialIff x) ρ A.matrixInProof_95 true (Real.sqrt_pos.1 hs) (A.source x b hx hs)
        c).symm⟩
  have h0 : √(PartitionPath.entropyProfilePairing I x x) = 0 := le_antisymm hs (Real.sqrt_nonneg _)
  have hrel := fun c => hF.relEqENNReal_8 (aevalIffIdentity_19 x) (polynomialIff x) ρ true c b
  by_cases hb : b ≤ 0 <;> simp only [h0, unfoldEqInProof_3, hb, ↓reduceIte] at hrel
  · refine Or.inl ⟨A.pc PartitionPath.zero, Or.inl rfl, fun c =>
      le_antisymm (submoduleMatrixBound_5 ρ x c b) (ρ.M.strict ?_)⟩
    have hU : ρ.M.rel (U0Impl ρ c ⊔ submoduleMatrix_5 ρ) (submoduleMatrix_5 ρ) = ENNReal.ofReal (Real.exp c) := by
      rw [MeasuredSubmoduleSystem.relIdentity, PreorderSubMonotoneTagData.relEqENNReal_3]
      congr 1
      simpa [aevalIffIdentity_3] using hF.ackMembershipEqExp (aevalIffIdentity_19 x) (polynomialIff x) true le_rfl c 0
    have := ρ.M.rel_add (traceEqZero_2 ρ _ _ c b) (submoduleMatrixBound_5 ρ x c b)
    rw [hU, hrel c, mul_one] at this
    exact (ENNReal.add_left_inj ENNReal.ofReal_ne_top).1 (by rw [zero_add]; exact this.symm)
  · exact Or.inr fun c => le_antisymm
      (ρ.M.strict (by simp [hrel])) (traceEqZero_2 ρ _ _ c b)

omit [DecidableEq σ] in
theorem scalarColumnImageStrictBound (h : MatrixMoveTagData r) {x : PartitionPath BinaryIndex} (hx : TagCondition I x) (b : ℝ) (v : σ → ℚ) :
    ∃ u w, AevalIffInjectiveIdentityCondition A u ∧ ∀ c, columnImage v (step1Impl ρ x c b) ⊔ pow σ (submoduleMatrix_5 ρ) =
      columnImage w (ρ.U ⟨u, c⟩) ⊔ pow σ (submoduleMatrix_5 ρ) := by
  rcases submoduleMatrixIdentity_2 ρ h hx b with ⟨u, hu, he⟩ | he
  · exact ⟨u, v, hu, fun c => by rw [he, scalarColumnImageIdentity, sup_assoc, sup_eq_right.2 (scalarColumnImageBound v _)]⟩
  · exact ⟨A.pc PartitionPath.zero, fun _ => 0, Or.inl rfl, fun c => by
      rw [he, sup_eq_right.2 (scalarColumnImageBound v _), scalarColumnImageEqBot, bot_sup_eq]⟩

theorem relIdentity_27 {C R : Type} [Preorder C] [Preorder R] {r : PreorderMatrixColTagData C R} (ρ : PreorderSubMonotoneTagData r) (k : R)
    (a : ι → C) (w : Matrix σ ι ℚ) :
    ρ.M.rel (detNeZero_2 w (ρ.U ∘ a) ⊔ pow σ (ρ.K k)) (pow σ (ρ.K k)) = r.N (fun _ : σ => k) a w := by
  rw [MeasuredSubmoduleSystem.relIdentity, ← matrixIdentity_109]
  exact (ρ.rel_eq a (fun _ => k) 1 w).trans (by rw [Matrix.one_mul])

def subInProof_9 (ρ : PreorderSubMonotoneTagData A.r) (σ : Type) [Fintype σ] (c : ℝ) : ρ.Sub σ := pow σ (U0Impl ρ c ⊔ submoduleMatrix_5 ρ)

def subInProof_161 (ρ : PreorderSubMonotoneTagData A.r) (u : ι → A.C) (w : Matrix σ ι ℚ) (c : ℝ) : ρ.Sub σ :=
  detNeZero_2 w (ρ.U ∘ fun i => ⟨u i, c⟩) ⊔ pow σ (submoduleMatrix_5 ρ)

section subInProof_161
variable (u : ι → A.C) (w : Matrix σ ι ℚ)

theorem relEqENNReal_48 (c : ℝ) : ρ.M.rel (subInProof_161 ρ u w c) (pow σ (submoduleMatrix_5 ρ)) =
    ENNReal.ofReal
      (Real.exp c * A.r.N (fun _ : σ => ⟨A.pr PartitionPath.zero, 0⟩) (fun i => ⟨u i, 0⟩) w) := by
  have := A.matrixInProof_95.col (fun _ : σ => (⟨A.pr PartitionPath.zero, 0⟩ : Tag A.R)) (fun i => ⟨u i, 0⟩) w c
  simp only [Function.comp_def, Tag.up, zero_add] at this
  rw [subInProof_161, relIdentity_27, ← this, ENNReal.ofReal_coe_nnreal]

theorem relEqENNReal_37 (hu : ∀ i, AevalIffInjectiveIdentityCondition A (u i)) {c c' : ℝ} (hc : c' ≤ c) :
    ρ.M.rel (subInProof_161 ρ u w c ⊔ subInProof_9 ρ σ c') (pow σ (submoduleMatrix_5 ρ)) =
      ENNReal.ofReal ((Real.exp c - Real.exp c') *
        A.r.N (fun _ : σ => ⟨A.pr PartitionPath.zero, 0⟩) (fun i => ⟨u i, 0⟩) w +
          Real.exp c' * Fintype.card σ) := by
  have e : subInProof_161 ρ u w c ⊔ subInProof_9 ρ σ c' = detNeZero_2 (Matrix.fromCols w 1)
      (ρ.U ∘ Sum.elim (fun i => ⟨u i, c⟩) fun _ : σ => ⟨A.pc PartitionPath.zero, c'⟩) ⊔ pow σ (submoduleMatrix_5 ρ) := by
    rw [Sum.comp_elim, matrixIdentity_68, subInProof_161, subInProof_9, leAntisymmSupLeEq, sup_sup_sup_comm, sup_idem]
    congr 2
    exact (matrixIdentity_65 _).symm
  have hs := A.matrixInProof_95.col (fun _ : σ => (⟨A.pr PartitionPath.zero, 0⟩ : Tag A.R))
    (Sum.elim (fun i => (⟨u i, c - c'⟩ : Tag A.C)) fun _ : σ => ⟨A.pc PartitionPath.zero, 0⟩)
    (Matrix.fromCols w 1) c'
  rw [A.extendCondEqExp u w (c - c') (sub_nonneg.2 hc) hu, Sum.comp_elim] at hs
  simp only [Function.comp_def, Tag.up, sub_add_cancel, add_sub_cancel, zero_add, add_zero] at hs
  rw [e, relIdentity_27, ← ENNReal.ofReal_coe_nnreal, hs,
    show Real.exp c = Real.exp (c - c') * Real.exp c' by rw [← Real.exp_add, sub_add_cancel]]
  congr 1
  ring
end subInProof_161

variable (v : Matrix σ ι ℚ) (x : ι → PartitionPath BinaryIndex) (β₀ : ι → ℝ)

def cardBound_2 (β c : ℝ) : ρ.Sub σ := (detNeZero_2 v fun i => step1Impl ρ (x i) c (β - β₀ i)) ⊔ pow σ (submoduleMatrix_5 ρ)

def relCardBound (β : ℝ) : ℝ := (ρ.M.rel (cardBound_2 ρ v x β₀ β 0) (pow σ (submoduleMatrix_5 ρ))).toReal

omit [DecidableEq σ] in
theorem stepBoundInProof_14 {β β' c c' : ℝ} (hβ : β' ≤ β) (hc : c ≤ c') :
    cardBound_2 ρ v x β₀ β c ≤ cardBound_2 ρ v x β₀ β' c' :=
  sup_le_sup_right (supMonoFunLe v fun _ => ρ.univInProof_2 _ _ hc (sub_le_sub_right hβ _)) _

omit [DecidableEq σ] in
theorem stepBoundInProof_4 (β c : ℝ) : cardBound_2 ρ v x β₀ β c ≤ subInProof_9 ρ σ c :=
  sup_le (bBoundSpanBoundLe v fun _ => submoduleMatrixBound_5 ρ _ c _) (spanBound_2 le_sup_right)

variable {x}

omit [DecidableEq σ] in
theorem matrixIdentity_647 (h : MatrixMoveTagData r) (hx : ∀ i, TagCondition I (x i)) (β : ℝ) :
    ∃ (u : ι → A.C) (w : Matrix σ ι ℚ), (∀ i, AevalIffInjectiveIdentityCondition A (u i)) ∧
      ∀ c, cardBound_2 ρ v x β₀ β c = subInProof_161 ρ u w c := by
  choose u w hu he using fun i => scalarColumnImageStrictBound ρ h (hx i) (β - β₀ i) fun m => v m i
  exact ⟨u, fun m i => w i m, hu, fun c => leAntisymmSupLeEq_4 fun i => he i c⟩

theorem addEqMin (h : MatrixMoveTagData r) (hx : ∀ i, TagCondition I (x i)) :
    SubBotLeMonoIntervalIntegralData (pow σ (submoduleMatrix_5 ρ)) (cardBound_2 ρ v x β₀) (subInProof_9 ρ σ) (relCardBound ρ v x β₀) := by
  have hrel : ∀ β c, ρ.M.rel (cardBound_2 ρ v x β₀ β c) (pow σ (submoduleMatrix_5 ρ)) =
      ENNReal.ofReal (Real.exp c * relCardBound ρ v x β₀ β) := fun β c => by
    obtain ⟨u, w, -, he⟩ := matrixIdentity_647 ρ v β₀ h hx β
    simp only [relCardBound, he, relEqENNReal_48, Real.exp_zero, one_mul, ENNReal.ofReal_coe_nnreal,
      ENNReal.coe_toReal]
  refine ⟨fun _ _ => le_sup_right, stepBoundInProof_14 ρ v x β₀, fun c c' hc =>
      spanBound_2 (sup_le_sup_right (ρ.monotoneInProof_7 (a := ⟨_, c⟩) (b := ⟨_, c'⟩) ⟨rfl, hc⟩) _),
    stepBoundInProof_4 ρ v x β₀, fun a b hab => ENNReal.toReal_mono (by simp [hrel])
      (ρ.M.relBound_3 (stepBoundInProof_14 ρ v x β₀ hab le_rfl) _), fun _ => ENNReal.toReal_nonneg,
    hrel, fun β {c c'} hc => ?_⟩
  obtain ⟨u, w, hu, he⟩ := matrixIdentity_647 ρ v β₀ h hx β
  have h2 := relEqENNReal_37 ρ u w hu (le_refl c')
  rw [sub_self, zero_mul, zero_add,
    sup_eq_right.2 ((he c').symm.trans_le (stepBoundInProof_4 ρ v x β₀ β c'))] at h2
  have h3 := ρ.M.rel_add (A := subInProof_161 ρ u w c ⊔ subInProof_9 ρ σ c') (B := subInProof_9 ρ σ c')
    (spanBound_2 le_sup_right) le_sup_right
  rw [relEqENNReal_37 ρ u w hu hc, MeasuredSubmoduleSystem.relIdentity, ← he, h2,
    ENNReal.ofReal_add (mul_nonneg (sub_nonneg.2 (Real.exp_le_exp.2 hc)) (NNReal.coe_nonneg _))
      (by positivity)] at h3
  rw [relCardBound, he 0, relEqENNReal_48, Real.exp_zero, one_mul, ENNReal.ofReal_coe_nnreal,
    ENNReal.coe_toReal]
  exact (ENNReal.add_left_inj ENNReal.ofReal_ne_top).1 h3.symm

def rangeConditionImage (ρ : PreorderSubMonotoneTagData A.r) (v : Matrix σ ι ℚ) (x : ι → PartitionPath BinaryIndex) (β₀ : ι → ℝ) (a : ℝ) : ρ.Sub σ :=
  detNeZero_2 v (ρ.U ∘ fun i => ⟨A.pc (aevalIffEvalIff (x i) a), a * β₀ i⟩) ⊔ pow σ (submoduleMatrix_5 ρ)

omit [DecidableEq σ] in
theorem cardBoundBound_2 {a : ℝ} (ha : 0 < a) (β : ℝ) :
    cardBound_2 ρ v x β₀ β (a * β) ≤ rangeConditionImage ρ v x β₀ a := by
  rw [cardBound_2, rangeConditionImage]
  refine sup_le (Finset.sup_le fun i _ => ?_) le_sup_right
  have h1 := leRflZeroMulLe ρ ⟨A.pr PartitionPath.zero, 0⟩ (fun y => A.pc (aevalIffEvalIff (x i) y)) (a * β) (β - β₀ i) ha.le
  rw [mul_sub, sub_sub_cancel] at h1
  have h2 := scalarColumnImageBound_4 v (ρ.U ∘ fun i => (⟨A.pc (aevalIffEvalIff (x i) a), a * β₀ i⟩ : Tag A.C)) i
  exact (scalarColumnImageInclusion _ h1).trans ((scalarColumnImageBound_6 _ _ _).trans (sup_le_sup_right h2 _))

omit [DecidableEq σ] in
theorem relBound_73 (h : MatrixMoveTagData r) (hx : ∀ i, TagCondition I (x i)) {a : ℝ} (ha : 0 < a) {ε : ℝ≥0∞}
    (hε : 0 < ε) :
    ∃ B : Finset ℝ, ρ.M.rel (rangeConditionImage ρ v x β₀ a)
      ((B.sup fun β => cardBound_2 ρ v x β₀ β (a * β)) ⊔ pow σ (submoduleMatrix_5 ρ)) ≤ ε := by
  obtain ⟨δ, hδ, hsum⟩ := ENNReal.exists_pos_sum_of_countable' hε.ne' ι
  choose B hB using fun i =>
    (arithmeticActionAevalIdentity h A (hx i)).relBound_25 (aevalIffIdentity_19 (x i)) (polynomialIff (x i)) ρ true ha (a * β₀ i) (hδ i)
  refine ⟨univ.biUnion fun i => (B i).image (β₀ i + ·), (relBound_12 _ _ _ _).trans
    (add_le_of_le_of_nonpos ((relBound_28 _ v _ _ fun i => (scalarColumnImageBound_6 _ _ _).trans
      (sup_le ?_ le_sup_right)).trans ((sum_le_sum fun i _ => hB i).trans
        ((ENNReal.sum_le_tsum _).trans hsum.le))) (ρ.M.rel_eq_zero_of_le le_sup_right).le)⟩
  refine Finset.sup_induction (p := fun Y => columnImage (fun m => v m i) Y ≤ _)
    ((scalarColumnImageBound _ _).trans ((spanBound_2 bot_le).trans le_sup_right))
    (fun _ h₁ _ h₂ => (scalarColumnImageIdentity _ _ _).trans_le (sup_le h₁ h₂)) fun b hb => ?_
  have := scalarColumnImageBound_4 v (fun j => step1Impl ρ (x j) (a * (β₀ i + b)) (β₀ i + b - β₀ j)) i
  simp only [add_sub_cancel_left] at this
  simp only [← mul_add]
  exact this.trans (le_sup_left.trans ((Finset.le_sup (f := fun β => cardBound_2 ρ v x β₀ β (a * β))
    (mem_biUnion.2 ⟨i, mem_univ _, mem_image_of_mem _ hb⟩)).trans le_sup_left))

theorem integrableEqExp (h : MatrixMoveTagData r) (hx : ∀ i, TagCondition I (x i)) {a : ℝ} (ha : 0 < a) :
    (MeasureTheory.Integrable fun β => a * Real.exp (a * β) * relCardBound ρ v x β₀ β) ∧
    (A.r.N (fun _ : σ => ⟨A.pr PartitionPath.zero, 0⟩) (fun i => ⟨A.pc (aevalIffEvalIff (x i) a), a * β₀ i⟩) v : ℝ) =
      ∫ β, a * Real.exp (a * β) * relCardBound ρ v x β₀ β :=
  (addEqMin ρ v β₀ h hx).bogomolovMiyaokaYauEqArithmetic ha (cardBoundBound_2 ρ v β₀ ha) (NNReal.coe_nonneg _)
    (by rw [rangeConditionImage, relIdentity_27, ENNReal.ofReal_coe_nnreal]) fun _ => relBound_73 ρ v β₀ h hx ha

end ArithmeticProofFramework.FlatRealization.BotSupEqIntegrableOnExpMulIicTheory
