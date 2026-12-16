module

public import P.Framework.GaussianModelRealization.GaussianModels.CardEqLinearMap
public import P.Framework.GaussianModelRealization.TaggedFunctionalRealization.HcolsMatrix

@[expose] public section

open Finset (univ mem_univ)
open Filter Topology
open scoped NNReal ENNReal Kronecker
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.TagReadTheory
open SubmoduleSystem.Sub

theorem relBound_74 (M : MeasuredSubmoduleSystem.{0} ℚ) {μ : Type} [Fintype μ] {X Y Z K : M.toSubmoduleSystem.Sub μ}
    (hX : Z ≤ X ⊔ K) (hY : Z ≤ Y ⊔ K) :
    M.rel (X ⊔ Y) K + M.rel Z K ≤ M.rel X K + M.rel Y K := by
  have e : M.rel X K = M.rel X (Z ⊔ K) + M.rel Z K := by
    rw [← M.relIdentity X K, show X ⊔ K = X ⊔ (Z ⊔ K) from le_antisymm
      (sup_le_sup_left le_sup_right _) (sup_le le_sup_left (sup_le hX le_sup_right)),
      M.rel_add le_sup_right le_sup_right, M.relIdentity, M.relIdentity]
  rw [e, add_right_comm]
  gcongr
  calc _ ≤ _ := M.relBound_2 _ (Y ⊔ K) _
    _ = M.rel X (Y ⊔ K) + M.rel Y K := by
      rw [M.relIdentity, ← M.relIdentity (X ⊔ Y), ← M.relIdentity X, sup_assoc, ← sup_assoc Y,
        sup_idem]
    _ ≤ _ := by gcongr; exact M.relBound _ (sup_le hY le_sup_right)

theorem xLeY_9 {x y c : ℝ} (h : ∀ v ≥ (0 : ℝ), Real.exp v * x ≤ Real.exp v * y + c) :
    x ≤ y := by
  by_contra hxy
  have hd : 0 < x - y := by linarith
  obtain ⟨v, hv0Impl, hvImpl⟩ : ∃ v ≥ (0 : ℝ), v * (x - y) = |c| :=
    ⟨|c| / (x - y), by positivity, div_mul_cancel₀ _ hd.ne'⟩
  have := mul_le_mul_of_nonneg_right (Real.add_one_le_exp v) hd.le
  nlinarith [h v hv0Impl, le_abs_self c]

variable {C R C' R' : Type}

def TagMatrixCondition_5 (r₁ : CardMonoCondition C R) (r₂ : CardMonoCondition C' R') (r : CardMonoCondition (C × C') (R × R')) : Prop :=
  ∀ {ι κ ι' κ' : Type} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ'] (b : κ → Tag R)
    (a : ι → Tag C) (m : Matrix κ ι ℚ) (b' : κ' → Tag R') (a' : ι' → Tag C') (m' : Matrix κ' ι' ℚ),
    r.N (fun k : κ × κ' => (b k.1).mul (b' k.2)) (fun i : ι × ι' => (a i.1).mul (a' i.2))
      (m ⊗ₖ m') = r₁.N b a m * r₂.N b' a' m'

variable {ι κ ι' κ' μ μ' : Type} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ'] [Fintype μ]
  [Fintype μ'] [DecidableEq μ] [DecidableEq μ']

def ElimMatrixCondition_3 (r : CardMonoCondition C R) (c₀ : C) (r₀ : R) (a : ι → C) (v : Matrix μ ι ℚ) : Prop :=
  ∀ c : ℝ, 0 ≤ c →
    (r.N (subMembership 0 fun _ => r₀) (Sum.elim (subMembership c a) (subMembership 0 fun _ : μ => c₀))
        (Matrix.fromCols v 1) : ℝ) =
      (Real.exp c - 1) * r.N (subMembership 0 fun _ => r₀) (subMembership 0 a) v + Fintype.card μ

def ElimMatrixCondition_2 (r : CardMonoCondition C R) (c₀ : C) (r₀ : R) (b : κ → R) (v : Matrix κ μ ℚ) : Prop :=
  ∀ c : ℝ, 0 ≤ c →
    (r.N (Sum.elim (subMembership (-c) b) (subMembership 0 fun _ : μ => r₀)) (subMembership 0 fun _ => c₀)
        (Matrix.fromRows v 1) : ℝ) =
      (Real.exp c - 1) * r.N (subMembership 0 b) (subMembership 0 fun _ => c₀) v + Fintype.card μ

variable {r₁ : CardMonoCondition C R} {r₂ : CardMonoCondition C' R'} {r : CardMonoCondition (C × C') (R × R')}

theorem TagMatrixCondition_5.subMembership (h : TagMatrixCondition_5 r₁ r₂ r) (b : κ → R) (a : ι → C) (m : Matrix κ ι ℚ)
    (b' : κ' → R') (a' : ι' → C') (m' : Matrix κ' ι' ℚ) :
    (r.N (subMembership 0 fun k : κ × κ' => (b k.1, b' k.2)) (subMembership 0 fun i : ι × ι' => (a i.1, a' i.2))
        (m ⊗ₖ m') : ℝ) =
      r₁.N (subMembership 0 b) (subMembership 0 a) m * r₂.N (subMembership 0 b') (subMembership 0 a') m' := by
  have e := h (TagReadTheory.subMembership 0 b) (TagReadTheory.subMembership 0 a) m (TagReadTheory.subMembership 0 b')
    (TagReadTheory.subMembership 0 a') m'
  simp only [Tag.mul, TagReadTheory.subMembership, add_zero] at e
  exact_mod_cast e

theorem subMembershipEqExp {r : CardMonoCondition C R} (hs : r.LocSubmoduleCondition_2) (b : κ → Tag R) (a : ι → C) (m : Matrix κ ι ℚ)
    (c : ℝ) : (r.N b (subMembership c a) m : ℝ) = Real.exp c * r.N b (subMembership 0 a) m := by
  rw [← hs.col]
  congr 2
  funext i
  simp [subMembership, Tag.up]

section join
variable {c₀ : C} {r₀ : R} {tagInProof_10 : C'} {r₀' : R'} {a : ι → C} {a' : ι' → C'} (v : Matrix μ ι ℚ)
  (v' : Matrix μ' ι' ℚ) (ρ : PreorderSubMonotoneTagData r)

omit [DecidableEq μ] in
theorem subMembershipLeMatrix_4 (hb' : ∀ u j, r.TagMatrixCondition (u, a' j) (u, tagInProof_10)) (h : ℝ) (k₀ : Tag (R × R')) :
    detNeZero_2 (v ⊗ₖ v') (ρ.U ∘ subMembership h fun i => (a i.1, a' i.2)) ≤
      detNeZero_2 (v ⊗ₖ (1 : Matrix μ' μ' ℚ)) (ρ.U ∘ subMembership h fun i => (a i.1, tagInProof_10)) ⊔ pow _ (ρ.K k₀) := by
  classical
  refine bBoundSumSmulLe _ _ fun ⟨i₁, i₂⟩ => ⟨fun j => if j.1 = i₁ then v' j.2 i₂ else 0,
    fun m => by simp [Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Matrix.one_apply], ?_⟩
  · rintro ⟨j₁, j₂⟩ hj
    obtain rfl : j₁ = i₁ := by by_contra hNeInProof; simp [hNeInProof] at hj
    exact lowBoundSupLeSupLeftLe ρ (hb' _ _) h k₀

omit [DecidableEq μ'] in
theorem subMembershipLeMatrix_3 (hb : ∀ i u', r.TagMatrixCondition (a i, u') (c₀, u')) (h : ℝ) (k₀ : Tag (R × R')) :
    detNeZero_2 (v ⊗ₖ v') (ρ.U ∘ subMembership h fun i => (a i.1, a' i.2)) ≤
      detNeZero_2 ((1 : Matrix μ μ ℚ) ⊗ₖ v') (ρ.U ∘ subMembership h fun i => (c₀, a' i.2)) ⊔ pow _ (ρ.K k₀) := by
  classical
  refine bBoundSumSmulLe _ _ fun ⟨i₁, i₂⟩ => ⟨fun j => if j.2 = i₂ then v j.1 i₁ else 0,
    fun m => by
      simp [Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Matrix.one_apply, mul_comm], ?_⟩
  · rintro ⟨j₁, j₂⟩ hj
    obtain rfl : j₂ = i₂ := by by_contra hNeInProof; simp [hNeInProof] at hj
    exact lowBoundSupLeSupLeftLe ρ (hb _ _) h k₀

def elimInProof_63 (c₀ : C) (tagInProof_10 : C') (a : ι → C) (a' : ι' → C') (μ μ' : Type) :
    (ι × μ') ⊕ (μ × ι') → C × C' :=
  Sum.elim (fun i => (a i.1, tagInProof_10)) fun i => (c₀, a' i.2)

theorem matrixIdentity_725 (h : ℝ) :
    detNeZero_2 (Matrix.fromCols (v ⊗ₖ (1 : Matrix μ' μ' ℚ)) ((1 : Matrix μ μ ℚ) ⊗ₖ v'))
        (ρ.U ∘ subMembership h (elimInProof_63 c₀ tagInProof_10 a a' μ μ')) =
      detNeZero_2 (v ⊗ₖ (1 : Matrix μ' μ' ℚ)) (ρ.U ∘ subMembership h fun i => (a i.1, tagInProof_10)) ⊔
        detNeZero_2 ((1 : Matrix μ μ ℚ) ⊗ₖ v') (ρ.U ∘ subMembership h fun i => (c₀, a' i.2)) := by
  rw [← matrixIdentity_68]
  congr 1
  funext x
  cases x <;> rfl

theorem matrixLeSubMembership (h : ℝ) :
    detNeZero_2 (Matrix.fromCols v 1 ⊗ₖ Matrix.fromCols v' 1) (ρ.U ∘ fun i =>
        (Sum.elim (subMembership h a) (subMembership 0 fun _ : μ => c₀) i.1).mul
          (Sum.elim (subMembership h a') (subMembership 0 fun _ : μ' => tagInProof_10) i.2)) ≤
      (detNeZero_2 (v ⊗ₖ v') (ρ.U ∘ subMembership (h + h) fun i => (a i.1, a' i.2)) ⊔
        detNeZero_2 (Matrix.fromCols (v ⊗ₖ (1 : Matrix μ' μ' ℚ)) ((1 : Matrix μ μ ℚ) ⊗ₖ v'))
          (ρ.U ∘ subMembership h (elimInProof_63 c₀ tagInProof_10 a a' μ μ'))) ⊔
        detNeZero_2 ((1 : Matrix μ μ ℚ) ⊗ₖ (1 : Matrix μ' μ' ℚ)) (ρ.U ∘ subMembership 0 fun _ => (c₀, tagInProof_10)) := by
  refine bBound_7 ?_
  rintro ⟨i | u, j | u'⟩
  on_goal 4 => refine le_sup_of_le_right ?_; convert scalarColumnImageBound_4 _ _ (u, u') using 2
  on_goal 3 =>
    refine le_sup_of_le_left (le_sup_of_le_right ?_)
    convert scalarColumnImageBound_4 _ _ (Sum.inr (u, j)) using 2
  on_goal 2 =>
    refine le_sup_of_le_left (le_sup_of_le_right ?_)
    convert scalarColumnImageBound_4 _ _ (Sum.inl (i, u')) using 2
  on_goal 1 =>
    refine le_sup_of_le_left (le_sup_of_le_left ?_); convert scalarColumnImageBound_4 _ _ (i, j) using 2
  all_goals try funext m
  all_goals simp [Tag.mul, subMembership, elimInProof_63, Matrix.kroneckerMap_apply]

variable {v v'}
theorem subMembershipIdentity_15 (hs : r.LocSubmoduleCondition_2) (hm : TagMatrixCondition_5 r₁ r₂ r) (hp : ElimMatrixCondition_3 r₁ c₀ r₀ a v)
    (hp' : ElimMatrixCondition_3 r₂ tagInProof_10 r₀' a' v')
    (hu : (r₁.N (subMembership 0 fun _ => r₀) (subMembership 0 fun _ => c₀) (1 : Matrix μ μ ℚ) : ℝ) = Fintype.card μ)
    (hu' : (r₂.N (subMembership 0 fun _ => r₀') (subMembership 0 fun _ => tagInProof_10) (1 : Matrix μ' μ' ℚ) : ℝ) =
      Fintype.card μ')
    (hb : ∀ i u', r.TagMatrixCondition (a i, u') (c₀, u')) (hb' : ∀ u j, r.TagMatrixCondition (u, a' j) (u, tagInProof_10)) :
    (r.N (subMembership 0 fun _ => (r₀, r₀')) (subMembership 0 (elimInProof_63 c₀ tagInProof_10 a a' μ μ'))
      (Matrix.fromCols (v ⊗ₖ (1 : Matrix μ' μ' ℚ)) ((1 : Matrix μ μ ℚ) ⊗ₖ v')) : ℝ) =
      r₁.N (subMembership 0 fun _ => r₀) (subMembership 0 a) v * Fintype.card μ' +
        Fintype.card μ * r₂.N (subMembership 0 fun _ => r₀') (subMembership 0 a') v' -
        r₁.N (subMembership 0 fun _ => r₀) (subMembership 0 a) v * r₂.N (subMembership 0 fun _ => r₀') (subMembership 0 a') v' := by
  obtain ⟨ρ⟩ := PreorderMatrixColTagData.hcolsMatrix r
  have hk : (subMembership 0 fun _ : μ × μ' => (r₀, r₀')) = fun _ => (⟨(r₀, r₀'), 0⟩ : Tag (R × R')) := rfl
  have hP := hm.subMembership (fun _ => r₀) a v (fun _ => r₀') a' v'
  have hD : ∀ c, (r.N (subMembership 0 fun _ => (r₀, r₀')) (subMembership c fun i => (a i.1, a' i.2)) (v ⊗ₖ v') : ℝ) =
      Real.exp c *
        (r₁.N (subMembership 0 fun _ => r₀) (subMembership 0 a) v * r₂.N (subMembership 0 fun _ => r₀') (subMembership 0 a') v') :=
    fun c => by rw [subMembershipEqExp hs, hP]
  have hA := hm.subMembership (fun _ => r₀) a v (fun _ => r₀') (fun _ => tagInProof_10) (1 : Matrix μ' μ' ℚ)
  have hB := hm.subMembership (fun _ => r₀) (fun _ => c₀) (1 : Matrix μ μ ℚ) (fun _ => r₀') a' v'
  have hM := hm.subMembership (fun _ => r₀) (fun _ => c₀) (1 : Matrix μ μ ℚ) (fun _ => r₀') (fun _ => tagInProof_10)
    (1 : Matrix μ' μ' ℚ)
  have hJImpl := subMembershipEqExp hs (subMembership 0 fun _ => (r₀, r₀')) (elimInProof_63 c₀ tagInProof_10 a a' μ μ')
    (Matrix.fromCols (v ⊗ₖ (1 : Matrix μ' μ' ℚ)) ((1 : Matrix μ μ ℚ) ⊗ₖ v'))
  have h1 := relBound_74 ρ.M.toMeasuredSubmoduleSystem (subMembershipLeMatrix_4 v v' ρ hb' 0 ⟨(r₀, r₀'), 0⟩)
    (subMembershipLeMatrix_3 v v' ρ hb 0 ⟨(r₀, r₀'), 0⟩)
  rw [← matrixIdentity_725] at h1
  simp only [relIdentity_27, ← hk] at h1
  norm_cast at h1
  have h1Impl := NNReal.coe_le_coe.mpr h1
  push_cast at h1Impl
  rw [hu] at hB hM
  rw [hu'] at hA hM
  refine le_antisymm (by rw [hP, hA, hB] at h1Impl; linarith)
    ((fun x y (h : ∀ c ≥ (0 : ℝ), _ ≤ _ + x) => xLeY_9 (x := x) (y := y) h) _ _
      fun c hc => ?_)
  have hle : ∀ i : ι × ι',
      subMembership c (fun i => (a i.1, a' i.2)) i ≤ subMembership (c + c) (fun i => (a i.1, a' i.2)) i :=
    fun i => ⟨rfl, show c ≤ c + c by linarith⟩
  have setoidInProof_19 : detNeZero_2 (v ⊗ₖ v') (ρ.U ∘ subMembership c fun i => (a i.1, a' i.2)) ≤
      detNeZero_2 (v ⊗ₖ v') (ρ.U ∘ subMembership (c + c) fun i => (a i.1, a' i.2)) ⊔
        pow _ (ρ.K ⟨(r₀, r₀'), 0⟩) :=
    le_sup_of_le_left (bBound_7 fun i =>
      (scalarColumnImageInclusion _ (ρ.monotoneInProof_7 (hle i))).trans
        (scalarColumnImageBound_4 (v ⊗ₖ v') (ρ.U ∘ subMembership (c + c) fun i => (a i.1, a' i.2)) i))
  have hZY := (subMembershipLeMatrix_4 v v' ρ hb' c ⟨(r₀, r₀'), 0⟩).trans (sup_le_sup_right
    (le_sup_left.trans (matrixIdentity_725 (c₀ := c₀) (tagInProof_10 := tagInProof_10) (a := a) (a' := a') v v' ρ c).ge) _)
  have h3 := (ρ.M.relBound_3 (matrixLeSubMembership (c₀ := c₀) (tagInProof_10 := tagInProof_10) (a := a) (a' := a') v v' ρ c)
    (pow _ (ρ.K ⟨(r₀, r₀'), 0⟩))).trans
    ((self_le_add_right _ _).trans (relBound_74 ρ.M.toMeasuredSubmoduleSystem (Z := ⊥) bot_le bot_le))
  have comb : ∀ {E S M D X J : ℝ≥0∞}, E ≤ S + M → S + D ≤ X + J → E + D ≤ X + J + M :=
    fun h3 h2 => (add_le_add h3 le_rfl).trans (by rw [add_right_comm]; exact add_le_add h2 le_rfl)
  have h4 := comb h3 (relBound_74 ρ.M.toMeasuredSubmoduleSystem setoidInProof_19 hZY)
  simp only [relIdentity_27, ← hk] at h4
  norm_cast at h4
  have h4Impl := NNReal.coe_le_coe.mpr h4
  push_cast at h4Impl
  have e := hm (subMembership 0 fun _ : μ => r₀) (Sum.elim (subMembership c a) (subMembership 0 fun _ : μ => c₀))
    (Matrix.fromCols v 1) (subMembership 0 fun _ : μ' => r₀') (Sum.elim (subMembership c a') (subMembership 0 fun _ : μ' => tagInProof_10))
    (Matrix.fromCols v' 1)
  rw [show (fun k : μ × μ' => (subMembership 0 (fun _ => r₀) k.1).mul (subMembership 0 (fun _ => r₀') k.2)) =
    subMembership 0 fun _ => (r₀, r₀') by funext; simp [Tag.mul, subMembership]] at e
  rw [e, NNReal.coe_mul, hp c hc, hp' c hc, hD, hD, hJImpl, hM, Real.exp_add] at h4Impl
  nlinarith [h4Impl]
end join

omit [Fintype ι] in
theorem tagEqSubMembership (h : ℝ) (a : ι → C) : Tag.existsCharZeroIsAlgClosed ∘ subMembership h a = subMembership (-h) a := rfl

theorem subMembershipIdentity_28 (r : CardMonoCondition C R) (b : κ → C) (a : ι → R) (m : Matrix κ ι ℚ) :
    r.matrixGeneralLinearGroup.N (subMembership 0 b) (subMembership 0 a) m = r.N (subMembership 0 a) (subMembership 0 b) m.transpose := by
  rw [PreorderMatrixColTagData.tagIdentity, tagEqSubMembership, tagEqSubMembership, neg_zero]

theorem TagMatrixCondition_5.matrixGeneralLinearGroup (h : TagMatrixCondition_5 r₁ r₂ r) : TagMatrixCondition_5 r₁.matrixGeneralLinearGroup r₂.matrixGeneralLinearGroup r.matrixGeneralLinearGroup := by
  unfold TagMatrixCondition_5
  intros
  simp only [PreorderMatrixColTagData.tagIdentity, ← Matrix.kroneckerMap_transpose]
  rw [← h]
  congr 1 <;> funext x <;> simp [Tag.existsCharZeroIsAlgClosed, Tag.mul, add_comm]

theorem ElimMatrixCondition_2.matrixGeneralLinearGroup {r : CardMonoCondition C R} {c₀ : C} {r₀ : R} {b : κ → R} {v : Matrix κ μ ℚ}
    (h : ElimMatrixCondition_2 r c₀ r₀ b v) : ElimMatrixCondition_3 r.matrixGeneralLinearGroup r₀ c₀ b v.transpose := by
  intro c hc
  simpa [PreorderMatrixColTagData.tagIdentity, Matrix.transpose_fromCols, Sum.comp_elim, tagEqSubMembership] using h c hc

theorem tagElim {r : CardMonoCondition C R} {τ t₀ : R} (h : r.TagMatrixCondition_2 τ t₀) : r.matrixGeneralLinearGroup.TagMatrixCondition τ t₀ := by
  intro ι κ _ _ b a m t
  simp only [PreorderMatrixColTagData.tagIdentity]
  convert h (Tag.existsCharZeroIsAlgClosed ∘ a) (Tag.existsCharZeroIsAlgClosed ∘ b) m.transpose (-t) using 2 <;> funext o <;> cases o <;> rfl

theorem subMembershipIdentity_11 {c₀ : C} {r₀ : R} {tagInProof_10 : C'} {r₀' : R'} {b : κ → R} {b' : κ' → R'}
    {p : Matrix κ μ ℚ} {p' : Matrix κ' μ' ℚ} (hs : r.LocSubmoduleCondition_2) (hm : TagMatrixCondition_5 r₁ r₂ r)
    (hp : ElimMatrixCondition_2 r₁ c₀ r₀ b p) (hp' : ElimMatrixCondition_2 r₂ tagInProof_10 r₀' b' p')
    (hu : (r₁.N (subMembership 0 fun _ => r₀) (subMembership 0 fun _ => c₀) (1 : Matrix μ μ ℚ) : ℝ) = Fintype.card μ)
    (hu' : (r₂.N (subMembership 0 fun _ => r₀') (subMembership 0 fun _ => tagInProof_10) (1 : Matrix μ' μ' ℚ) : ℝ) =
      Fintype.card μ')
    (hb : ∀ k τ', r.TagMatrixCondition_2 (b k, τ') (r₀, τ')) (hb' : ∀ τ k, r.TagMatrixCondition_2 (τ, b' k) (τ, r₀')) :
    (r.N (subMembership 0 (elimInProof_63 r₀ r₀' b b' μ μ')) (subMembership 0 fun _ => (c₀, tagInProof_10))
      (Matrix.fromRows (p ⊗ₖ (1 : Matrix μ' μ' ℚ)) ((1 : Matrix μ μ ℚ) ⊗ₖ p')) : ℝ) =
      r₁.N (subMembership 0 b) (subMembership 0 fun _ => c₀) p * Fintype.card μ' +
        Fintype.card μ * r₂.N (subMembership 0 b') (subMembership 0 fun _ => tagInProof_10) p' -
        r₁.N (subMembership 0 b) (subMembership 0 fun _ => c₀) p * r₂.N (subMembership 0 b') (subMembership 0 fun _ => tagInProof_10) p' := by
  have e := subMembershipIdentity_15 (v := p.transpose) (v' := p'.transpose) hs.matrixGeneralLinearGroup hm.matrixGeneralLinearGroup hp.matrixGeneralLinearGroup hp'.matrixGeneralLinearGroup
    (by rw [subMembershipIdentity_28, Matrix.transpose_one, hu]) (by rw [subMembershipIdentity_28, Matrix.transpose_one, hu'])
    (tagElim <| hb · ·) (tagElim <| hb' · ·)
  simpa [subMembershipIdentity_28, Matrix.transpose_fromCols, ← Matrix.kroneckerMap_transpose] using e

end ArithmeticProofFramework.FlatRealization.TagReadTheory
