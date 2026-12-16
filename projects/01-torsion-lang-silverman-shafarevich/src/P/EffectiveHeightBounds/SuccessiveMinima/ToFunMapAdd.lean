import P.EffectiveHeightBounds.SuccessiveMinima.ArithmeticFixedDegreeCondition

noncomputable section
namespace Arithmetic.FixedDegree
open NumberField Module Matrix
open scoped Classical

namespace NumberFieldMatrixCondition_25

variable {F ι : Type} [Field F] {s : ℕ}

def isLe (j : Fin (s + 1)) (a : Fin j → F) : Fin s → F :=
  fun i => if h : i.val < j.val then a ⟨i.val, h⟩ else 0

theorem castLEIdentity_3 (j : Fin (s + 1)) (a : Fin j → F) (k : Fin j) :
    isLe j a (Fin.castLE j.is_le k) = a k := by
  simp [isLe]

theorem injectiveInProof_104 (j : Fin (s + 1)) :
    Function.Injective (isLe (F := F) j) := by
  intro a b h
  funext k
  rw [← castLEIdentity_3 j a k, ← castLEIdentity_3 j b k, h]

theorem singleCastLE (j : Fin (s + 1)) (k : Fin j) :
    isLe (F := F) j (Pi.single k 1) = Pi.single (Fin.castLE j.is_le k) 1 := by
  funext i
  by_cases h : i.val < j.val
  · simp [isLe, h, Pi.single_apply, Fin.ext_iff]
  · have hNeInProof : i ≠ Fin.castLE j.is_le k := fun e => h (e ▸ k.is_lt)
    simp [isLe, h, hNeInProof]

theorem submatrixIdentity_21 (M : Matrix ι (Fin s) F) (j : Fin (s + 1)) (a : Fin j → F) :
    M.submatrix id (Fin.castLE j.is_le) *ᵥ a = M *ᵥ isLe j a := by
  funext l
  simp only [mulVec, dotProduct, submatrix_apply, id]
  refine Fintype.sum_of_injective (Fin.castLE j.is_le) (Fin.castLE_injective _) _ _ ?_ ?_
  · intro i hi
    have h : ¬ i.val < j.val := fun h => hi ⟨⟨i.val, h⟩, rfl⟩
    simp [isLe, h]
  · intro k
    rw [castLEIdentity_3]

theorem matrixIdentity_688 [NumberField F] [Fintype ι] [DecidableEq ι] (V : Matrix ι (Fin s) F) (C : Matrix (Fin s) (Fin s) F)
    (j : Fin (s + 1)) (a : Fin j → F) :
    matrixInProof_306 V C j *ᵥ a = V *ᵥ (C *ᵥ isLe j a) := by
  rw [matrixInProof_306, submatrixIdentity_21, mulVec_mulVec]

theorem matrixEqMul_50 [NumberField F] [Fintype ι] [DecidableEq ι] (V : Matrix ι (Fin s) F) (C : Matrix (Fin s) (Fin s) F)
    (P : Matrix ι ι F) (j : Fin (s + 1)) (a : Fin j → F) :
    (P * matrixInProof_306 V C j) *ᵥ a = (P * V) *ᵥ (C *ᵥ isLe j a) := by
  rw [← mulVec_mulVec, matrixIdentity_688, mulVec_mulVec]

section primeAlgebraicNumbers
variable [NumberField F] [Fintype ι] [DecidableEq ι]

theorem matrixIff_30 (V : Matrix ι (Fin s) F) (Φ : FinitePlace F → Matrix ι ι F)
    (C : Matrix (Fin s) (Fin s) F) (j : Fin (s + 1)) (a : Fin j → F) :
    a ∈ addSubgroupInProof_7 (matrixInProof_306 V C j) Φ ↔
      C *ᵥ isLe j a ∈ addSubgroupInProof_7 V Φ := by
  simp only [addSubgroupInProof_7, Set.mem_ofPred_eq, matrixEqMul_50]

theorem matrixIdentity_704 (V : Matrix ι (Fin s) F) (C : Matrix (Fin s) (Fin s) F)
    (j : Fin (s + 1)) (a : Fin j → F) :
    infinitePlaceInProof_2 (matrixInProof_306 V C j) a = infinitePlaceInProof_2 V (C *ᵥ isLe j a) := by
  simp only [infinitePlaceInProof_2, matrixIdentity_688]

end primeAlgebraicNumbers

def toFunMapAdd_10 (C : Matrix (Fin s) (Fin s) F) (j : Fin (s + 1)) :
    (Fin j → F) →ₗ[F] (Fin s → F) where
  toFun a := C *ᵥ isLe j a
  map_add' a b := by
    rw [← mulVec_add]
    congr 1
    funext i
    simp only [isLe, Pi.add_apply]
    split_ifs <;> simp
  map_smul' c a := by
    rw [RingHom.id_apply, ← mulVec_smul]
    congr 1
    funext i
    simp only [isLe, Pi.smul_apply]
    split_ifs <;> simp

theorem isLeIdentity (C : Matrix (Fin s) (Fin s) F) (j : Fin (s + 1)) :
    ⇑(toFunMapAdd_10 C j) = fun a => C *ᵥ isLe j a :=
  rfl

theorem singleEqCastLE (C : Matrix (Fin s) (Fin s) F) (j : Fin (s + 1)) (k : Fin j) :
    C *ᵥ isLe j (Pi.single k 1) = fun i => C i (Fin.castLE j.is_le k) := by
  rw [singleCastLE, mulVec_single_one]
  rfl

theorem castLEIsLe (C : Matrix (Fin s) (Fin s) F) (j : Fin (s + 1)) (k : Fin j) :
    (fun k' i => C i k') '' {k' | k' < Fin.castLE j.is_le k} ⊆
      (fun a => C *ᵥ isLe j a) ''
        ((fun k' => (Pi.single k' 1 : Fin j → F)) '' {k' | k' < k}) := by
  rintro _ ⟨k', hk', rfl⟩
  have hlt : k'.val < k.val := hk'
  refine ⟨Pi.single ⟨k'.val, hlt.trans k.is_lt⟩ 1, ⟨⟨k'.val, hlt.trans k.is_lt⟩, hlt, rfl⟩, ?_⟩
  change C *ᵥ isLe j _ = _
  rw [singleEqCastLE]
  rfl

end NumberFieldMatrixCondition_25

open NumberFieldMatrixCondition_25 in
theorem injectiveMulVecInjectiveOfDetNe : NumberFieldMatrixCondition_25 := by
  intro F ι _ _ _ _ s V Φ S hV C hC j
  have hinj : Function.Injective fun a => C *ᵥ isLe j a :=
    (mulVec_injective_of_det_ne_zero hC.1).comp (injectiveInProof_104 j)
  refine ⟨⟨fun a b h => ?_, hV.2⟩, fun k => ⟨?_, fun a ha hspanImpl => ?_⟩, fun k => ?_⟩
  · rw [matrixIdentity_688, matrixIdentity_688] at h
    exact hinj (hV.1 h)
  · rw [matrixIff_30, singleEqCastLE]
    exact (hC.2 _).1
  · rw [matrixIff_30] at ha
    rw [matrixIdentity_704, matrixIdentity_704, singleEqCastLE]
    refine (hC.2 _).2 _ ha fun hmem => hspanImpl ?_
    have h' := Submodule.span_mono (R := F) (castLEIsLe C j k) hmem
    rw [← isLeIdentity (C := C), Submodule.span_image] at h'
    obtain ⟨b, hb, hba⟩ := h'
    rwa [← hinj hba]
  · rw [matrixIdentity_704, singleEqCastLE]

end Arithmetic.FixedDegree
