module

public import P.Framework.GaussianModelRealization.TaggedFunctionalRealization.ComapSubmodule
public import P.Framework.GaussianModelRealization.TaggedFunctionalRealization.IsGLBGtSub

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.InfMonoPreorderTheory
open SubmoduleSystem SubmoduleSystem.Sub PreorderSubMonotoneTagData
variable {C R : Type} {r r' : CardMonoCondition C R} (ρ : PreorderSubMonotoneTagData r) {ι κ : Type} [Fintype ι] [Fintype κ]

theorem leSupMemUnivLe_4 (a : ι → Tag C) (i : ι) : ρ.U (a i) ≤ ρ.high a :=
  Finset.le_sup (f := ρ.U ∘ a) (mem_univ i)
theorem lowBound (b : κ → Tag R) (k : κ) : ρ.low b ≤ ρ.K (b k) :=
  Finset.inf_le (f := ρ.K ∘ b) (mem_univ k)

theorem elimIdentity_51 (x : Tag C) (a : ι → Tag C) :
    ρ.high (fun o : Option ι => o.elim x a) = ρ.U x ⊔ ρ.high a :=
  eq_of_forall_ge_iff fun z => by simp [PreorderSubMonotoneTagData.high, Option.forall]

theorem lowIdentity_16 (x : Tag R) (b : κ → Tag R) :
    ρ.low (fun o : Option κ => o.elim x b) = ρ.K x ⊓ ρ.low b :=
  eq_of_forall_le_iff fun z => by simp [PreorderSubMonotoneTagData.low, Option.forall]

theorem lowIdentityTagGt (x : Tag C) : ρ.high (fun _ : Unit => x) = ρ.U x := by simp [PreorderSubMonotoneTagData.high]
theorem lowIdentity_4 (x : Tag R) : ρ.low (fun _ : Unit => x) = ρ.K x := by simp [PreorderSubMonotoneTagData.low]

theorem lowBound_2 {u u₀ : C} (h : r.TagMatrixCondition u u₀) (c : ℝ) (b : κ → Tag R) :
    ρ.U ⟨u, c⟩ ≤ ρ.U ⟨u₀, c⟩ ⊔ ρ.low b := by
  have e := fun v => relEqENNReal_7 ρ (fun o : Option Unit => o.elim ⟨v, c⟩ fun _ => ⟨u₀, c⟩) b
  simp only [elimIdentity_51, lowIdentityTagGt] at e
  have hu0 := e u₀
  rw [sup_idem] at hu0
  have h1 := ρ.M.rel_add (A := ρ.U ⟨u, c⟩ ⊔ ρ.U ⟨u₀, c⟩ ⊔ ρ.low b) le_sup_right
    (sup_le_sup_right le_sup_right _)
  rw [ρ.M.relIdentity, ρ.M.relIdentity] at h1
  have h0 : ρ.M.rel (ρ.U ⟨u, c⟩ ⊔ ρ.U ⟨u₀, c⟩ ⊔ ρ.low b) (ρ.U ⟨u₀, c⟩ ⊔ ρ.low b) ≤ 0 := by
    have hf : ρ.M.rel (ρ.U ⟨u₀, c⟩) (ρ.low b) ≠ ⊤ := by rw [hu0]; exact ENNReal.coe_ne_top
    rw [← ENNReal.add_le_add_iff_right hf, zero_add, ← h1, e, hu0]
    exact_mod_cast h b (fun _ : Unit => ⟨u₀, c⟩) (fun _ _ => 1) c
  exact le_sup_left.trans (le_sup_left.trans (ρ.M.strict (le_zero_iff.1 h0)))

theorem tagIsGLBLe {τ t₀ : R} (h : r.TagMatrixCondition_2 τ t₀) (c : ℝ) (a : ι → Tag C) :
    ρ.K ⟨t₀, c⟩ ⊓ ρ.high a ≤ ρ.K ⟨τ, c⟩ := by
  have e := fun v => relEqENNReal_7 ρ a fun o : Option Unit => o.elim ⟨v, c⟩ fun _ => ⟨t₀, c⟩
  simp only [lowIdentity_16, lowIdentity_4] at e
  have ht := e t₀
  rw [inf_idem] at ht
  have h1 := relIdentity_61 (M := ρ.M.toMeasuredSubmoduleSystem) (ρ.high a) (ρ.K ⟨t₀, c⟩) (ρ.K ⟨τ, c⟩)
  rw [inf_comm (ρ.K ⟨t₀, c⟩)] at h1
  have h0 : ρ.M.rel (ρ.high a ⊓ ρ.K ⟨t₀, c⟩) (ρ.K ⟨τ, c⟩) ≤ 0 := by
    have hf : ρ.M.rel (ρ.high a) (ρ.K ⟨t₀, c⟩) ≠ ⊤ := by rw [ht]; exact ENNReal.coe_ne_top
    rw [← ENNReal.add_le_add_iff_left hf, add_zero, ← h1, e, ht]
    exact_mod_cast h (fun _ : Unit => ⟨t₀, c⟩) a (fun _ _ => 1) c
  exact (inf_comm _ _).trans_le (ρ.M.strict (le_zero_iff.1 h0))

section cut
variable (k₀ : Tag R) (γ : ℝ → C) (c b : ℝ)

private theorem pderivEqAeval : ∃ G, IsGLB {A | ∃ y ≥ (0 : ℝ), A = ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀} G ∧
    ∀ ε > (0 : ℝ≥0∞), ∃ t : Finset (ρ.Sub Unit),
      (t : Set _) ⊆ {A | ∃ y ≥ (0 : ℝ), A = ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀} ∧
        ρ.M.rel (t.inf id) G ≤ ε :=
  isGLBGtSub ρ.M _ (ρ.K k₀) (ρ.U ⟨γ 0, c - 0 * b⟩ ⊔ ρ.K k₀) ⟨0, le_rfl, rfl⟩
    (by rintro _ ⟨y, -, rfl⟩; exact le_sup_right)
    (by rw [ρ.M.relIdentity, relEqENNReal_3]; exact ENNReal.coe_ne_top)

theorem isGLBEqMul :
    IsGLB {A | ∃ y ≥ (0 : ℝ), A = ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀} (ρ.aevalEqRange k₀ γ c b) := by
  have h := (pderivEqAeval ρ k₀ γ c b).imp fun _ h => h.1
  rw [PreorderSubMonotoneTagData.aevalEqRange, dite_eq_left h]
  exact h.choose_spec

theorem leRflZeroMulLe {y : ℝ} (hy : 0 ≤ y) : ρ.aevalEqRange k₀ γ c b ≤ ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀ :=
  (isGLBEqMul ρ k₀ γ c b).1 ⟨y, hy, rfl⟩

theorem traceEqZero_2 {A : ρ.Sub Unit} (h : ∀ y ≥ (0 : ℝ), A ≤ ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀) :
    A ≤ ρ.aevalEqRange k₀ γ c b :=
  (isGLBEqMul ρ k₀ γ c b).2 <| by rintro _ ⟨y, hy, rfl⟩; exact h y hy

theorem relBound_31 {ε : ℝ≥0∞} (hε : 0 < ε) : ∃ Y : Finset ℝ, (∀ y ∈ Y, 0 ≤ y) ∧
    ρ.M.rel (Y.inf fun y => ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀) (ρ.aevalEqRange k₀ γ c b) ≤ ε := by
  obtain ⟨G, hG, ht⟩ := pderivEqAeval ρ k₀ γ c b
  obtain ⟨t, htsImpl, hle⟩ := ht ε hε
  rw [hG.unique (isGLBEqMul ρ k₀ γ c b)] at hle
  simp only [Set.subset_def, mem_coe, Set.mem_ofPred_eq] at htsImpl
  choose! f rEqZero hf using htsImpl
  refine ⟨t.image f, by simpa using rEqZero,
    (ρ.M.relBound_3 (Finset.le_inf fun A hA => ?_) _).trans hle⟩
  rw [id, hf A hA]
  exact Finset.inf_le (mem_image_of_mem f hA)

theorem univInProof_2 {c c' b b' : ℝ} (hc : c ≤ c') (hb : b' ≤ b) :
    ρ.aevalEqRange k₀ γ c b ≤ ρ.aevalEqRange k₀ γ c' b' :=
  traceEqZero_2 ρ k₀ γ c' b' fun y hy => (leRflZeroMulLe ρ k₀ γ c b hy).trans <|
    sup_le_sup_right (ρ.monotoneInProof_7 (show (⟨γ y, c - y * b⟩ : Tag C) ≤ ⟨γ y, c' - y * b'⟩ from
      ⟨rfl, by nlinarith⟩)) _

theorem relEqENNReal_43 (h : r.LocSubmoduleCondition_2) (x : Tag C) {δ : ℝ} (hδ : 0 ≤ δ) :
    ρ.M.rel (ρ.U (x.up δ) ⊔ ρ.K k₀) (ρ.U x ⊔ ρ.K k₀) =
      ENNReal.ofReal ((Real.exp δ - 1) * r.ackMembership k₀ x) := by
  have hx : ρ.U x ≤ ρ.U (x.up δ) := ρ.monotoneInProof_7 ⟨rfl, le_add_of_nonneg_right hδ⟩
  have hn : (r.N (fun _ : Unit => k₀) (fun _ => x.up δ) 1 : ℝ) = Real.exp δ * r.ackMembership k₀ x :=
    h.col _ (fun _ => x) 1 δ
  have e := ρ.M.rel_add (A := ρ.U (x.up δ) ⊔ ρ.K k₀) le_sup_right (sup_le_sup_right hx _)
  rw [ρ.M.relIdentity, ρ.M.relIdentity, relEqENNReal_3, relEqENNReal_3] at e
  rw [ENNReal.eq_sub_of_add_eq ENNReal.coe_ne_top e.symm, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_sub _ (NNReal.coe_nonneg _), hn, PreorderMatrixColTagData.ackMembership]
  ring_nf

theorem isGLBIdentity (h : r.LocSubmoduleCondition_2) :
    IsGLB {A | ∃ b' < b, A = ρ.aevalEqRange k₀ γ c b'} (ρ.aevalEqRange k₀ γ c b) := by
  refine ⟨by rintro _ ⟨b', hb', rfl⟩; exact univInProof_2 ρ k₀ γ le_rfl hb'.le,
    fun G hG => traceEqZero_2 ρ k₀ γ c b fun y hy => ρ.M.strict (le_zero_iff.1 ?_)⟩
  have ht : Tendsto (fun η : ℝ =>
      ENNReal.ofReal ((Real.exp (y * η) - 1) * r.ackMembership k₀ ⟨γ y, c - y * b⟩)) (𝓝[>] 0) (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    refine ENNReal.tendsto_ofReal (tendsto_nhdsWithin_of_tendsto_nhds ?_)
    simpa using ((by fun_prop : Continuous fun η : ℝ =>
      (Real.exp (y * η) - 1) * r.ackMembership k₀ ⟨γ y, c - y * b⟩)).tendsto 0
  refine ge_of_tendsto ht (eventually_nhdsWithin_of_forall fun η (hη : 0 < η) => ?_)
  rw [← relEqENNReal_43 ρ k₀ h _ (mul_nonneg hy hη.le)]
  have e : (⟨γ y, c - y * (b - η)⟩ : Tag C) = Tag.up (y * η) ⟨γ y, c - y * b⟩ :=
    Tag.ext rfl (by simp only [Tag.up]; ring)
  exact ρ.M.relBound_3 (e ▸ (hG ⟨b - η, by linarith, rfl⟩).trans (leRflZeroMulLe ρ k₀ γ c _ hy)) _

variable (ρ' : PreorderSubMonotoneTagData r')

theorem basicEmptyGt_2 (x : Tag C) :
    SubInfinitePlaceBasicTagCases ρ ρ' (fun _ : Unit => k₀) Unit (ρ.U x ⊔ ρ.K k₀) (ρ'.U x ⊔ ρ'.K k₀) := by
  simpa [matrixEqUniv, topIdentity_7, nIdentity, lowIdentity_4] using SubInfinitePlaceBasicTagCases.basic (ρ := ρ) (ρ' := ρ')
    (b₀ := fun _ : Unit => k₀) (fun _ : Unit => x) (Empty.elim : Empty → Tag R)
    (Matrix.of fun (_ : Unit) (_ : Unit) => (1 : ℚ)) 0 (1 : Matrix Unit Unit ℚ)

theorem infGt_2 {Y : Finset ℝ} (hY : Y.Nonempty) (x : ℝ → Tag C) :
    SubInfinitePlaceBasicTagCases ρ ρ' (fun _ : Unit => k₀) Unit
    (Y.inf fun y => ρ.U (x y) ⊔ ρ.K k₀) (Y.inf fun y => ρ'.U (x y) ⊔ ρ'.K k₀) := by
  induction hY using Finset.Nonempty.cons_induction with
  | singleton a => simpa using basicEmptyGt_2 ρ k₀ ρ' (x a)
  | cons a s _ _ ih => simpa using (basicEmptyGt_2 ρ k₀ ρ' (x a)).inf ih

private theorem tendstoGtRel_12 {ε : ℕ → ℝ≥0∞} (hε : Tendsto ε atTop (𝓝 0)) {Y Z : ℕ → Finset ℝ}
    (hY : ∀ n, ρ.M.rel ((Y n).inf fun y => ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀) (ρ.aevalEqRange k₀ γ c b) ≤ ε n)
    (algebraMapInProof_154 : ∀ n, Y n ⊆ Z n) (hZImpl : ∀ n, ∀ y ∈ Z n, 0 ≤ y) :
    Tendsto (fun n => ρ.M.rel ((Z n).inf fun y => ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀) (ρ.aevalEqRange k₀ γ c b) +
      ρ.M.rel (ρ.aevalEqRange k₀ γ c b) ((Z n).inf fun y => ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀)) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hε (fun _ => zero_le)
    fun n => ?_
  rw [ρ.M.rel_eq_zero_of_le (Finset.le_inf fun y hy => leRflZeroMulLe ρ k₀ γ c b (hZImpl n y hy)), add_zero]
  exact (ρ.M.relBound_3 (Finset.inf_mono (algebraMapInProof_154 n)) _).trans (hY n)

theorem readGt : SubInfinitePlaceBasicTagCases ρ ρ' (fun _ : Unit => k₀) Unit (ρ.aevalEqRange k₀ γ c b) (ρ'.aevalEqRange k₀ γ c b) := by
  have hn (n : ℕ) : 0 < ((n : ℝ≥0∞))⁻¹ := ENNReal.inv_pos.2 (ENNReal.natCast_ne_top n)
  choose Y hY0Impl hY using fun n => relBound_31 ρ k₀ γ c b (hn n)
  choose Y' hHgmem hY' using fun n => relBound_31 ρ' k₀ γ c b (hn n)
  have hZImpl (n : ℕ) : ∀ y ∈ insert 0 (Y n ∪ Y' n), 0 ≤ y := by
    simp only [mem_insert, mem_union]
    rintro y (rfl | hy | hy); exacts [le_rfl, hY0Impl n y hy, hHgmem n y hy]
  exact SubInfinitePlaceBasicTagCases.lim (fun n => infGt_2 ρ k₀ ρ' (insert_nonempty 0 (Y n ∪ Y' n)) _)
    (tendstoGtRel_12 ρ k₀ γ c b ENNReal.tendsto_inv_nat_nhds_zero hY
      (fun _ => subset_union_left.trans (subset_insert _ _)) hZImpl)
    (tendstoGtRel_12 ρ' k₀ γ c b ENNReal.tendsto_inv_nat_nhds_zero hY'
      (fun _ => subset_union_right.trans (subset_insert _ _)) hZImpl)
end cut

end ArithmeticProofFramework.FlatRealization.InfMonoPreorderTheory
