module
public import P.Framework.SubmoduleSystems.L2Filtrations.MemLpGtMeasure
public import P.Framework.SubmoduleSystems.L2Filtrations.AEqTop

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
namespace L2Filtration
variable {L : Type*} [CompleteRankLattice L]

def withBotRecBotCoe (x : L2Filtration L) (a : WithBot ℝ) : L := WithBot.recBotCoe ⊤ x.step a
@[simp] theorem botEqTop (x : L2Filtration L) : x.withBotRecBotCoe ⊥ = ⊤ := rfl
@[simp] theorem stepIdentity_49 (x : L2Filtration L) (a : ℝ) : x.withBotRecBotCoe a = x.step a := rfl
theorem antitoneInProof_18 (x : L2Filtration L) : Antitone x.withBotRecBotCoe := by
  intro a b h
  induction a <;> induction b <;> simp at h ⊢
  exact x.anti h

def mvPolynomialEqLam (a : WithBot ℝ) : Set ℝ := {t | a ≤ t}
@[simp] theorem botEqUniv : mvPolynomialEqLam ⊥ = univ := by ext; simp [mvPolynomialEqLam]
@[simp] theorem iciIdentity_5 (a : ℝ) : mvPolynomialEqLam a = Ici a := by ext; simp [mvPolynomialEqLam]
theorem maxEqInter (a b : WithBot ℝ) : mvPolynomialEqLam (max a b) = mvPolynomialEqLam a ∩ mvPolynomialEqLam b := by ext; simp [mvPolynomialEqLam]
theorem measurableSetInProof_16 (a : WithBot ℝ) : MeasurableSet (mvPolynomialEqLam a) := by
  induction a <;> simp

abbrev DepDistCondition := WithBot ℝ × WithBot ℝ
def distBound_4 (p : DepDistCondition) : Set (ℝ × ℝ) := mvPolynomialEqLam p.1 ×ˢ mvPolynomialEqLam p.2
def distBound_6 (x y : L2Filtration L) (p : DepDistCondition) : L := x.withBotRecBotCoe p.1 ⊓ y.withBotRecBotCoe p.2

theorem measurableSetDistBound (p : DepDistCondition) : MeasurableSet (distBound_4 p) :=
  (measurableSetInProof_16 _).prod (measurableSetInProof_16 _)
theorem distBoundIdentity_19 (p q : DepDistCondition) : distBound_4 (p ⊔ q) = distBound_4 p ∩ distBound_4 q := by
  rw [distBound_4, distBound_4, distBound_4, prod_inter_prod, ← maxEqInter, ← maxEqInter]
  rfl
theorem realEqDistBound (x y : L2Filtration L) (p : DepDistCondition) : (jointRankMeasure x y).real (distBound_4 p) = val (distBound_6 x y p) := by
  obtain ⟨a, b⟩ := p
  induction a <;> induction b <;>
    simp [distBound_4, distBound_6, measureIdentity_5, totalRank, measureEqStep_3, measureEqStep_2, jointRankMeasure_Ici_prod_Ici, -Ici_prod_Ici]

theorem supIdentity_17 (x y : L2Filtration L) (s t : Finset DepDistCondition) :
    s.sup (distBound_6 x y) ⊓ t.sup (distBound_6 x y) = (s ×ˢ t).sup fun q => distBound_6 x y (q.1 ⊔ q.2) :=
  supIdentity_5 x.antitoneInProof_18 y.antitoneInProof_18 s t

private theorem supIdentity_27 (x y : L2Filtration L) {J : Type*} (s : Finset J) (p : J → DepDistCondition) (q : DepDistCondition) :
    s.sup (fun j => distBound_6 x y (p j)) ⊓ distBound_6 x y q = s.sup fun j => distBound_6 x y (p j ⊔ q) := by
  classical
  simpa [Finset.sup_image, Finset.product_singleton, Finset.sup_map, Function.comp_def] using
    supIdentity_17 x y (s.image p) {q}

private theorem distBoundIdentity_22 (s t : Finset DepDistCondition) :
    (⋃ p ∈ s, distBound_4 p) ∩ (⋃ q ∈ t, distBound_4 q) = ⋃ r ∈ s ×ˢ t, distBound_4 (r.1 ⊔ r.2) := by
  ext z
  simp only [mem_inter_iff, mem_iUnion, Finset.mem_product, distBoundIdentity_19, exists_prop, Prod.exists]
  aesop

theorem supEqMeasure (x y : L2Filtration L) {J : Type*} (s : Finset J) (p : J → DepDistCondition) :
    val (s.sup fun j => distBound_6 x y (p j)) = (jointRankMeasure x y).real (⋃ j ∈ s, distBound_4 (p j)) := by
  classical
  induction s using Finset.induction_on generalizing p with
  | empty => simp [CompleteRankLattice.val_bot]
  | insert k s hk ih =>
    have m := Finset.measurableSet_biUnion s fun j _ => measurableSetDistBound (p j)
    have h₁ := RealValuedLattice.val_sup_add_val_inf (distBound_6 x y (p k)) (s.sup fun j => distBound_6 x y (p j))
    have h₂ := measureReal_union_add_inter (μ := jointRankMeasure x y) (s := distBound_4 (p k)) m
      (measure_ne_top _ _) (measure_ne_top _ _)
    have h₃ := ih fun j => p j ⊔ p k
    have e : distBound_4 (p k) ∩ ⋃ j ∈ s, distBound_4 (p j) = ⋃ j ∈ s, distBound_4 (p j ⊔ p k) := by
      simp only [inter_iUnion₂, distBoundIdentity_19, inter_comm]
    rw [inf_comm, supIdentity_27] at h₁
    rw [e, ← h₃, realEqDistBound, ← ih p] at h₂
    rw [Finset.sup_insert, Finset.set_biUnion_insert]
    linarith

def DepTauCardDepData (x y : L2Filtration L) (U : L) (A : Set (ℝ × ℝ)) : Prop :=
  ∃ s : Finset DepDistCondition, U = s.sup (distBound_6 x y) ∧ A = ⋃ p ∈ s, distBound_4 p

namespace DepTauCardDepData
variable {x y : L2Filtration L} {U V : L} {A B : Set (ℝ × ℝ)}
theorem numberFieldEqOne : DepTauCardDepData x y ⊥ ∅ := ⟨∅, by simp, by simp⟩
theorem distBound_144 (p : DepDistCondition) : DepTauCardDepData x y (distBound_6 x y p) (distBound_4 p) := ⟨{p}, by simp, by simp⟩
theorem top : DepTauCardDepData x y ⊤ univ := ⟨{(⊥, ⊥)}, by simp [distBound_6], by simp [distBound_4]⟩
theorem submoduleEqTop (h : DepTauCardDepData x y U A) (h' : DepTauCardDepData x y V B) : DepTauCardDepData x y (U ⊔ V) (A ∪ B) := by
  classical
  obtain ⟨s, rfl, rfl⟩ := h
  obtain ⟨t, rfl, rfl⟩ := h'
  exact ⟨s ∪ t, Finset.sup_union.symm, (Finset.set_biUnion_union s t _).symm⟩
theorem degreeOfLeN (h : DepTauCardDepData x y U A) (h' : DepTauCardDepData x y V B) : DepTauCardDepData x y (U ⊓ V) (A ∩ B) := by
  classical
  obtain ⟨s, rfl, rfl⟩ := h
  obtain ⟨t, rfl, rfl⟩ := h'
  refine ⟨(s ×ˢ t).image fun r => r.1 ⊔ r.2, ?_, ?_⟩
  · rw [supIdentity_17, Finset.sup_image]; rfl
  · rw [distBoundIdentity_22, Finset.set_biUnion_finset_image]
theorem aevalEqC (h : DepTauCardDepData x y U A) : val U = (jointRankMeasure x y).real A := by
  obtain ⟨s, rfl, rfl⟩ := h
  simpa using supEqMeasure x y s id
theorem measurableSetInProof_10 (h : DepTauCardDepData x y U A) : MeasurableSet A := by
  obtain ⟨s, -, rfl⟩ := h
  exact Finset.measurableSet_biUnion s fun p _ => measurableSetDistBound p
theorem zModIff (h : DepTauCardDepData x y U A) {𝒜 : Sublattice L} (bot : ⊥ ∈ 𝒜) (top : ⊤ ∈ 𝒜) (hx : ∀ a, x.step a ∈ 𝒜)
    (hy : ∀ a, y.step a ∈ 𝒜) : U ∈ 𝒜 := by
  obtain ⟨s, rfl, -⟩ := h
  exact Finset.sup_induction (p := (· ∈ 𝒜)) bot (fun _ ha _ hb => 𝒜.sup_mem ha hb)
    fun ⟨a, b⟩ _ => 𝒜.inf_mem (by induction a <;> simp [top, hx]) (by induction b <;> simp [top, hy])
end DepTauCardDepData

end L2Filtration
end ArithmeticProofFramework
