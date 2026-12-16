import P.CanonicalClassInequality.NodeLengthInequality.Uniform
import P.CanonicalClassInequality.NodeLengthInequality.ToFunMatrixZMod

noncomputable section

namespace Arithmetic.Parshin.CanonicalClassInequality.CharZeroTrdegCondition

open FunctionFieldCurves
open scoped Classical

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]
  {ι : Type} [Fintype ι]

variable (Ω) in
def gramEqDet (s : ι → F) (l : ι → L) : F := ∑ i, coeffEqSupport Ω (l i) * s i

lemma addIdentity_7 (s : ι → F) (l l' : ι → L) : gramEqDet Ω s (l + l') = gramEqDet Ω s l + gramEqDet Ω s l' := by
  simp [gramEqDet, coeffEqSupport, add_mul, Finset.sum_add_distrib]

lemma spanIdentityEq (s : ι → F) (c : L) (l : ι → L) : gramEqDet Ω s (c • l) = coeffEqSupport Ω c * gramEqDet Ω s l := by
  simp [gramEqDet, coeffEqSupport, Finset.mul_sum, mul_assoc]

lemma finsuppIdentity_3 (s : ι → F) (j : ι) : gramEqDet Ω s (Pi.single j (1 : L)) = s j := by
  simp [gramEqDet, coeffEqSupport, Pi.single_apply]

variable (L Ω) in
def addSubgroupDep (s : ι → F) (P : F → Prop) (h0 : P 0) (haddImpl : ∀ a b, P a → P b → P (a + b))
    (hsmulImpl : ∀ (c : L) a, P a → P (coeffEqSupport Ω c * a)) : Submodule L (ι → L) where
  carrier := {l | P (gramEqDet Ω s l)}
  zero_mem' := by simpa [gramEqDet, coeffEqSupport] using h0
  add_mem' := fun {a b} ha hb => by
    show P (gramEqDet Ω s (a + b))
    rw [addIdentity_7]
    exact haddImpl _ _ ha hb
  smul_mem' := fun c l hl => by
    show P (gramEqDet Ω s (c • l))
    rw [spanIdentityEq]
    exact hsmulImpl c _ hl

lemma submoduleExistsLeKerOfNotMemGt (s : ι → F) (P : F → Prop) (h0 : P 0) (haddImpl : ∀ a b, P a → P b → P (a + b))
    (hsmulImpl : ∀ (c : L) a, P a → P (coeffEqSupport Ω c * a)) (v : ι → L) (hvImpl : ¬ P (gramEqDet Ω s v)) :
    EvalGtNcardCondition L Ω s fun q => ¬ P q := by
  obtain ⟨f, hfv, hle⟩ :=
    Submodule.exists_le_ker_of_notMem (p := addSubgroupDep L Ω s P h0 haddImpl hsmulImpl) (v := v) hvImpl
  set z : ι → L := fun i => f fun j => if i = j then 1 else 0
  have hf : ∀ l, f l = l ⬝ᵥ z := fun l => by
    rw [LinearMap.pi_apply_eq_sum_univ f l]
    simp [dotProduct, z]
  refine ⟨{z}, fun h => hfv ?_, fun l hl hP => hl z (Finset.mem_singleton_self z) ?_⟩
  · rw [hf, ← Finset.mem_singleton.mp h, dotProduct_zero]
  · rw [← hf]
    exact LinearMap.mem_ker.mp (hle (show l ∈ addSubgroupDep L Ω s P h0 haddImpl hsmulImpl from hP))

variable (L) in
lemma arithmeticInProof_4 (s : ι → F) (p : F → Prop) (h : ∀ l : ι → L, p (gramEqDet Ω s l)) : EvalGtNcardCondition L Ω s p :=
  ⟨∅, by simp, fun l _ => h l⟩

lemma addGt_50 {s : ι → F} {p p' : F → Prop} (h : EvalGtNcardCondition L Ω s p) (h' : EvalGtNcardCondition L Ω s p') :
    EvalGtNcardCondition L Ω s fun q => p q ∧ p' q := by
  obtain ⟨Z, hZImpl, hp⟩ := h
  obtain ⟨Z', hZ', hp'⟩ := h'
  refine ⟨Z ∪ Z', by simp [hZImpl, hZ'], fun l hl => ⟨hp l fun z hz => hl z ?_, hp' l fun z hz => hl z ?_⟩⟩
  · exact Finset.mem_union_left _ hz
  · exact Finset.mem_union_right _ hz

lemma mulLeMulOfNonnegRightDimPos {s : ι → F} {p p' : F → Prop} (h : EvalGtNcardCondition L Ω s p) (hp : ∀ q, p q → p' q) :
    EvalGtNcardCondition L Ω s p' := by
  obtain ⟨Z, hZImpl, h⟩ := h
  exact ⟨Z, hZImpl, fun l hl => hp _ (h l hl)⟩

lemma inductionOnEmptyMem {α : Type} (s : ι → F) (𝒱 : Finset α) (p : α → F → Prop)
    (h : ∀ V ∈ 𝒱, EvalGtNcardCondition L Ω s (p V)) : EvalGtNcardCondition L Ω s fun q => ∀ V ∈ 𝒱, p V q := by
  induction 𝒱 using Finset.induction_on with
  | empty => exact arithmeticInProof_4 L s _ fun l V hV => absurd hV (Finset.notMem_empty V)
  | insert a S _ ih =>
    refine mulLeMulOfNonnegRightDimPos (addGt_50 (h a (Finset.mem_insert_self a S))
      (ih fun V hV => h V (Finset.mem_insert_of_mem hV))) fun q hq V hV => ?_
    rcases Finset.mem_insert.mp hV with rfl | hV
    · exact hq.1
    · exact hq.2 V hV

variable (L) in
def submoduleInProof_571 (z : ι → L) : Submodule L (ι → L) where
  carrier := {l | l ⬝ᵥ z = 0}
  zero_mem' := by simp
  add_mem' := fun {a b} (ha : a ⬝ᵥ z = 0) (hb : b ⬝ᵥ z = 0) => by
    show (a + b) ⬝ᵥ z = 0
    rw [add_dotProduct, ha, hb, add_zero]
  smul_mem' := fun c l (hl : l ⬝ᵥ z = 0) => by
    show (c • l) ⬝ᵥ z = 0
    rw [smul_dotProduct, hl, smul_zero]

lemma existsImageSubmodule_2 [Infinite L] (s : ι → F) (p : F → Prop) (h : EvalGtNcardCondition L Ω s p) :
    ∃ l : ι → L, p (gramEqDet Ω s l) := by
  obtain ⟨Z, hZImpl, hp⟩ := h
  have htop : ⊤ ∉ Z.image (submoduleInProof_571 L) := by
    simp only [Finset.mem_image, not_exists, not_and]
    intro z hz he
    obtain ⟨j, hj⟩ := Function.ne_iff.mp (ne_of_mem_of_not_mem hz hZImpl)
    have hmem : Pi.single j (1 : L) ∈ submoduleInProof_571 L z := he ▸ Submodule.mem_top
    exact hj (by simpa [submoduleInProof_571, single_dotProduct] using hmem)
  obtain ⟨l, hl⟩ := (Set.ne_univ_iff_exists_notMem _).mp
    (Subspace.biUnion_ne_univ_of_top_notMem htop)
  refine ⟨l, hp l fun z hz h0 => hl ?_⟩
  simp only [Set.mem_iUnion]
  exact ⟨submoduleInProof_571 L z, Finset.mem_image_of_mem _ hz, h0⟩

end Arithmetic.Parshin.CanonicalClassInequality.CharZeroTrdegCondition

namespace Arithmetic.Parshin.CanonicalClassInequality

open FunctionFieldCurves CharZeroTrdegCondition
open scoped Classical

theorem hoverNeIff : ArithmeticCondition_239 := by
  intro L Ω F _ _ _ _ _ _ ι _ s
  refine ⟨fun p hp => existsImageSubmodule_2 s p hp, fun hs 𝒱 hoverImpl => ?_⟩
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hs
  have hNeInProof : EvalGtNcardCondition L Ω s fun q => q ≠ 0 :=
    submoduleExistsLeKerOfNotMemGt (Ω := Ω) s (fun q => q = 0) rfl (fun a b ha hb => by rw [ha, hb, add_zero])
      (fun c a ha => by rw [ha, mul_zero]) (Pi.single j 1) (by rw [finsuppIdentity_3]; exact hj)
  refine mulLeMulOfNonnegRightDimPos (addGt_50 hNeInProof (inductionOnEmptyMem s 𝒱 _ fun V hV => ?_)) fun q hq => hq
  set m := Finset.univ.sup fun i => V.valuation (s i) with hm
  have hc : ∀ c : L, V.valuation (coeffEqSupport Ω c : F) ≤ 1 := fun c =>
    (V.valuation_le_one_iff _).mpr (hoverImpl V hV c)
  have hjm : V.valuation (s j) ≤ m := Finset.le_sup (f := fun i => V.valuation (s i))
    (Finset.mem_univ j)
  have hm0 : 0 < m := lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hj)) hjm
  obtain ⟨i0, -, hi0Impl⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨j, Finset.mem_univ j⟩
    fun i => V.valuation (s i)
  have hlt : EvalGtNcardCondition L Ω s fun q => ¬ V.valuation q < m :=
    submoduleExistsLeKerOfNotMemGt s (fun q => V.valuation q < m) (by simpa using hm0)
      (fun a b ha hb => Valuation.map_add_lt _ ha hb)
      (fun c a ha => by
        rw [Valuation.map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_left' (hc c)) ha)
      (Pi.single i0 1) (by rw [finsuppIdentity_3, ← hi0Impl]; exact lt_irrefl _)
  have hle : EvalGtNcardCondition L Ω s fun q => V.valuation q ≤ m :=
    arithmeticInProof_4 L s _ fun l => Valuation.map_sum_le _ fun i _ => by
      rw [Valuation.map_mul]
      exact (mul_le_of_le_one_left' (hc (l i))).trans
        (Finset.le_sup (f := fun i => V.valuation (s i)) (Finset.mem_univ i))
  exact mulLeMulOfNonnegRightDimPos (addGt_50 hle hlt) fun q hq => le_antisymm hq.1 (not_lt.mp hq.2)

end Arithmetic.Parshin.CanonicalClassInequality
