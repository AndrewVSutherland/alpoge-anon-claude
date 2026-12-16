import P.EffectiveHeightBounds.SuccessiveMinima.ArithmeticFixedDegreeCondition2

noncomputable section
namespace Arithmetic.FixedDegree
open NumberField Matrix
open scoped Classical

namespace NumberFieldFinitePlaceCondition_15

theorem prodEqRelIndex {G G' : Type*} [AddGroup G] [AddGroup G'] (H K : AddSubgroup G)
    (H' K' : AddSubgroup G') :
    (H.prod H').relIndex (K.prod K') = H.relIndex K * H'.relIndex K' := by
  let f : (K.prod K') →+ K × K' :=
    { toFun := fun x => (⟨x.1.1, x.2.1⟩, ⟨x.1.2, x.2.2⟩)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hf : Function.Surjective f := fun p => ⟨⟨(p.1.1, p.2.1), p.1.2, p.2.2⟩, rfl⟩
  have hc : (H.prod H').addSubgroupOf (K.prod K') =
      ((H.addSubgroupOf K).prod (H'.addSubgroupOf K')).comap f := by
    ext x
    simp [f, AddSubgroup.mem_addSubgroupOf, AddSubgroup.mem_prod]
  rw [AddSubgroup.relIndex, AddSubgroup.relIndex, AddSubgroup.relIndex, hc,
    AddSubgroup.index_comap_of_surjective _ hf, AddSubgroup.index_prod]

def toFunTail (F : Type) [Field F] (n : ℕ) : (Fin (n + 1) → F) ≃+ (Fin 1 → F) × (Fin n → F) where
  toFun a := (fun _ => a 0, Fin.tail a)
  invFun p := Fin.cons (p.1 0) p.2
  left_inv a := Fin.cons_self_tail a
  right_inv p := by
    ext i
    · simp [Subsingleton.elim i 0]
    · simp
  map_add' _ _ := rfl

variable {F : Type} [Field F] {n : ℕ}

theorem mulIdentity_594 (d : F) (B : Matrix (Fin n) (Fin n) F) (a : Fin (n + 1) → F) :
    (matrixInProof_251 d B *ᵥ a) 0 = d * a 0 := by
  simp [matrixInProof_251, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

theorem succEqTail (d : F) (B : Matrix (Fin n) (Fin n) F) (a : Fin (n + 1) → F)
    (i : Fin n) : (matrixInProof_251 d B *ᵥ a) i.succ = (B *ᵥ Fin.tail a) i := by
  simp [matrixInProof_251, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.tail]

variable [NumberField F]

theorem addEqProd (w : FinitePlace F) :
    addSubgroupInProof_17 (n + 1) w = ((addSubgroupInProof_17 1 w).prod (addSubgroupInProof_17 n w)).comap (toFunTail F n) := by
  ext a
  rw [AddSubgroup.mem_comap, AddSubgroup.mem_prod]
  change (∀ k, w (a k) ≤ 1) ↔ (∀ _ : Fin 1, w (a 0) ≤ 1) ∧ ∀ k, w (Fin.tail a k) ≤ 1
  simp [Fin.forall_fin_succ, Fin.tail]

theorem prodIdentity_85 (w : FinitePlace F) (d : F)
    (B : Matrix (Fin n) (Fin n) F) :
    addSubgroupInProof_19 w (matrixInProof_251 d B) =
      ((addSubgroupInProof_19 w !![d]).prod (addSubgroupInProof_19 w B)).comap (toFunTail F n) := by
  ext a
  rw [AddSubgroup.mem_comap, AddSubgroup.mem_prod]
  change (∀ k, w ((matrixInProof_251 d B *ᵥ a) k) ≤ 1) ↔
    (∀ k, w ((!![d] *ᵥ fun _ : Fin 1 => a 0) k) ≤ 1) ∧ ∀ k, w ((B *ᵥ Fin.tail a) k) ≤ 1
  simp only [Fin.forall_fin_succ, mulIdentity_594, succEqTail]
  simp [Matrix.mulVec, dotProduct]

end NumberFieldFinitePlaceCondition_15

theorem unfoldRelIndex : NumberFieldFinitePlaceCondition_15 := by
  intro F _ _ n w d B
  unfold equivFinInfinitePlace
  change (addSubgroupInProof_17 (n + 1) w).relIndex (addSubgroupInProof_19 w (matrixInProof_251 d B)) =
    (addSubgroupInProof_17 1 w).relIndex (addSubgroupInProof_19 w !![d]) * (addSubgroupInProof_17 n w).relIndex (addSubgroupInProof_19 w B)
  rw [NumberFieldFinitePlaceCondition_15.addEqProd, NumberFieldFinitePlaceCondition_15.prodIdentity_85,
    AddSubgroup.comap_equiv_eq_map_symm, AddSubgroup.comap_equiv_eq_map_symm,
    AddSubgroup.relIndex_map_map_of_injective _ _ (NumberFieldFinitePlaceCondition_15.toFunTail F n).symm.injective,
    NumberFieldFinitePlaceCondition_15.prodEqRelIndex]

end Arithmetic.FixedDegree
