module
public import P.GaloisGeometryBaseChange.BaseChangeData.Ext

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
open Filter Topology
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework

namespace BasisRestrictScalarsLatticeHomTheory


variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  (b : Module.Basis D ℚ L)

def matrixEnd (W : Type) [AddCommGroup W] [Module ℚ W] : Matrix D D ℚ →ₐ[ℚ] Module.End ℚ (D → W) where
  toFun t := arithmeticAction W t
  map_one' := arithmeticActionEqLinearMap
  map_mul' s t := arithmeticActionIdentity_12 s t
  map_zero' := arithmeticActionEqZero_2
  map_add' s t := arithmeticActionIdentity_26 s t
  commutes' r := by
    show arithmeticAction W (algebraMap ℚ (Matrix D D ℚ) r) = algebraMap ℚ (Module.End ℚ (D → W)) r
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, arithmeticActionIdentity_22, arithmeticActionEqLinearMap]
    rfl

def MvPolynomialNumberFieldCondition (_b : Module.Basis D ℚ L) (W : Type) : Type := D → W

variable (W : Type) [AddCommGroup W] [Module ℚ W]

instance : AddCommGroup (MvPolynomialNumberFieldCondition b W) := inferInstanceAs (AddCommGroup (D → W))

instance : Module ℚ (MvPolynomialNumberFieldCondition b W) := inferInstanceAs (Module ℚ (D → W))

def endInProof_13 : L →+* Module.End ℚ (MvPolynomialNumberFieldCondition b W) :=
  ((matrixEnd (D := D) W).comp (Algebra.leftMulMatrix b)).toRingHom

instance : Module L (MvPolynomialNumberFieldCondition b W) := Module.compHom (MvPolynomialNumberFieldCondition b W) (endInProof_13 b W)

variable {W}

theorem arithmeticActionLeftMulMatrix (a : L) (y : MvPolynomialNumberFieldCondition b W) :
    a • y = (arithmeticAction W (Algebra.leftMulMatrix b a) (y : D → W) : D → W) := rfl

instance : IsScalarTower ℚ L (MvPolynomialNumberFieldCondition b W) where
  smul_assoc q a y := by
    show arithmeticAction W (Algebra.leftMulMatrix b (q • a)) (y : D → W) = q • arithmeticAction W (Algebra.leftMulMatrix b a) y
    rw [map_smul]
    exact actIdentity (W := W) q _ (y : D → W)

variable (W) in
def matrixInProof_137 (κ : Type) : (κ → MvPolynomialNumberFieldCondition b W) ≃ₗ[ℚ] (κ × D → W) where
  toFun x p := (x p.1 : D → W) p.2
  invFun y k := (fun c => y (k, c) : D → W)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

theorem matrixInProof_665 {κ : Type} (x : κ → MvPolynomialNumberFieldCondition b W) (k : κ) (c : D) :
    matrixInProof_137 b W κ x (k, c) = (x k : D → W) c := rfl

theorem sumApplyMem {ι : Type} (s : Finset ι) (f : ι → MvPolynomialNumberFieldCondition b W) (c : D) :
    ((∑ i ∈ s, f i : MvPolynomialNumberFieldCondition b W) : D → W) c = ∑ i ∈ s, (f i : D → W) c :=
  Finset.sum_apply c s f

theorem matrixEqArithmeticAction_3 {κ κ' : Type} [Fintype κ] (t : Matrix κ' κ L) (x : κ → MvPolynomialNumberFieldCondition b W) :
    matrixInProof_137 b W κ' (arithmeticAction (MvPolynomialNumberFieldCondition b W) t x) = arithmeticAction W (idealMemAdjoin b t) (matrixInProof_137 b W κ x) := by
  funext p
  obtain ⟨k, c⟩ := p
  rw [matrixInProof_665, arithmeticActionEqSum, arithmeticActionEqSum, Fintype.sum_prod_type, sumApplyMem]
  refine Finset.sum_congr rfl fun i _ => ?_
  show (∑ c', Algebra.leftMulMatrix b (t k i) c c' • (x i : D → W) c') = _
  refine Finset.sum_congr rfl fun c' _ => ?_
  rw [Algebra.leftMulMatrix_eq_repr_mul]
  rfl

theorem arithmeticActionIdentity_63 {κ : Type} [Fintype κ] [DecidableEq κ] (a : L) (x : κ → MvPolynomialNumberFieldCondition b W) :
    arithmeticAction (MvPolynomialNumberFieldCondition b W) (a • (1 : Matrix κ κ L)) x = a • x := by
  rw [actIdentity, arithmeticActionEqEval]

def submoduleInProof_197 {κ : Type} (S : Submodule L (κ → MvPolynomialNumberFieldCondition b W)) : Submodule ℚ (κ × D → W) :=
  (S.restrictScalars ℚ).map (matrixInProof_137 b W κ : (κ → MvPolynomialNumberFieldCondition b W) →ₗ[ℚ] (κ × D → W))

theorem submoduleIff_27 {κ : Type} {S : Submodule L (κ → MvPolynomialNumberFieldCondition b W)} {y : κ × D → W} :
    y ∈ submoduleInProof_197 b S ↔ (matrixInProof_137 b W κ).symm y ∈ S := by
  rw [submoduleInProof_197, Submodule.mem_map_equiv, Submodule.restrictScalars_mem]

theorem submoduleIff_19 {κ : Type} {S T : Submodule L (κ → MvPolynomialNumberFieldCondition b W)} :
    submoduleInProof_197 b S ≤ submoduleInProof_197 b T ↔ S ≤ T := by
  constructor
  · intro h x hx
    have hy : matrixInProof_137 b W κ x ∈ submoduleInProof_197 b S := by
      rw [submoduleIff_27, LinearEquiv.symm_apply_apply]; exact hx
    have := h hy
    rwa [submoduleIff_27, LinearEquiv.symm_apply_apply] at this
  · intro h y hy
    rw [submoduleIff_27] at hy ⊢
    exact h hy

theorem submoduleIdentity_33 {κ : Type} (S T : Submodule L (κ → MvPolynomialNumberFieldCondition b W)) :
    submoduleInProof_197 b (S ⊓ T) = submoduleInProof_197 b S ⊓ submoduleInProof_197 b T := by
  ext y
  simp only [Submodule.mem_inf, submoduleIff_27]

theorem submoduleIdentity_39 {κ : Type} (S T : Submodule L (κ → MvPolynomialNumberFieldCondition b W)) :
    submoduleInProof_197 b (S ⊔ T) = submoduleInProof_197 b S ⊔ submoduleInProof_197 b T := by
  have h : (S ⊔ T).restrictScalars ℚ = S.restrictScalars ℚ ⊔ T.restrictScalars ℚ :=
    map_sup (Submodule.restrictScalarsLatticeHom ℚ L (κ → MvPolynomialNumberFieldCondition b W)) S T
  rw [submoduleInProof_197, submoduleInProof_197, submoduleInProof_197, h, Submodule.map_sup]

theorem botIdentity_14 {κ : Type} : submoduleInProof_197 b (⊥ : Submodule L (κ → MvPolynomialNumberFieldCondition b W)) = ⊥ := by
  ext y
  rw [submoduleIff_27, Submodule.mem_bot, Submodule.mem_bot, LinearEquiv.map_eq_zero_iff]

theorem topIdentity_16 {κ : Type} : submoduleInProof_197 b (⊤ : Submodule L (κ → MvPolynomialNumberFieldCondition b W)) = ⊤ := by
  ext y
  simp only [submoduleIff_27, Submodule.mem_top]

theorem submoduleIdentity_43 {κ κ' : Type} [Fintype κ] (t : Matrix κ' κ L) (S : Submodule L (κ → MvPolynomialNumberFieldCondition b W)) :
    submoduleInProof_197 b (S.map (arithmeticAction (MvPolynomialNumberFieldCondition b W) t)) = (submoduleInProof_197 b S).map (arithmeticAction W (idealMemAdjoin b t)) := by
  ext y
  rw [submoduleIff_27, Submodule.mem_map, Submodule.mem_map]
  constructor
  · rintro ⟨x, hx, hxy⟩
    refine ⟨matrixInProof_137 b W κ x, ?_, ?_⟩
    · rw [submoduleIff_27, LinearEquiv.symm_apply_apply]; exact hx
    · rw [← matrixEqArithmeticAction_3, hxy, LinearEquiv.apply_symm_apply]
  · rintro ⟨z, hz, hzy⟩
    rw [submoduleIff_27] at hz
    refine ⟨(matrixInProof_137 b W κ).symm z, hz, ?_⟩
    rw [← hzy, LinearEquiv.eq_symm_apply, matrixEqArithmeticAction_3, LinearEquiv.apply_symm_apply]

theorem submoduleIdentity_38 {κ κ' : Type} [Fintype κ] (t : Matrix κ' κ L) (S : Submodule L (κ' → MvPolynomialNumberFieldCondition b W)) :
    submoduleInProof_197 b (S.comap (arithmeticAction (MvPolynomialNumberFieldCondition b W) t)) = (submoduleInProof_197 b S).comap (arithmeticAction W (idealMemAdjoin b t)) := by
  ext y
  rw [submoduleIff_27, Submodule.mem_comap, Submodule.mem_comap, submoduleIff_27]
  have h : (matrixInProof_137 b W κ').symm (arithmeticAction W (idealMemAdjoin b t) y) = arithmeticAction (MvPolynomialNumberFieldCondition b W) t ((matrixInProof_137 b W κ).symm y) := by
    rw [LinearEquiv.symm_apply_eq, matrixEqArithmeticAction_3, LinearEquiv.apply_symm_apply]
  rw [h]

def submoduleInProof_264 {κ : Type} [Fintype κ] [DecidableEq κ] (S : Submodule ℚ (κ × D → W))
    (h : ∀ a : L, S.map (arithmeticAction W (idealMemAdjoin b (a • (1 : Matrix κ κ L)))) ≤ S) : Submodule L (κ → MvPolynomialNumberFieldCondition b W) where
  carrier := {x | matrixInProof_137 b W κ x ∈ S}
  add_mem' := by
    intro x y hx hy
    show matrixInProof_137 b W κ (x + y) ∈ S
    rw [map_add]; exact S.add_mem hx hy
  zero_mem' := by
    show matrixInProof_137 b W κ 0 ∈ S
    rw [map_zero]; exact S.zero_mem
  smul_mem' := by
    intro a x hx
    show matrixInProof_137 b W κ (a • x) ∈ S
    rw [← arithmeticActionIdentity_63, matrixEqArithmeticAction_3]
    exact h a (Submodule.mem_map_of_mem hx)

theorem submoduleEqS {κ : Type} [Fintype κ] [DecidableEq κ] (S : Submodule ℚ (κ × D → W))
    (h : ∀ a : L, S.map (arithmeticAction W (idealMemAdjoin b (a • (1 : Matrix κ κ L)))) ≤ S) : submoduleInProof_197 b (submoduleInProof_264 b S h) = S := by
  ext y
  rw [submoduleIff_27]
  show matrixInProof_137 b W κ ((matrixInProof_137 b W κ).symm y) ∈ S ↔ y ∈ S
  rw [LinearEquiv.apply_symm_apply]

end BasisRestrictScalarsLatticeHomTheory

end ZeroFreeHalfPlane.Field
