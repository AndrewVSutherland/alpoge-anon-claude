module

public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.SubBound

@[expose] public section

open scoped BigOperators Kronecker
noncomputable section
namespace ArithmeticProofFramework.BasisTensorProductTheory
open SubmoduleSystem SubmoduleSystem.Sub FiniteMassSubmoduleSystem
universe u

section Blocks
variable {R : Type} [CommRing R] {ι κ J J' : Type} [Fintype ι] [Fintype κ] [Fintype J] [Fintype J']

omit [Fintype κ] in
theorem arithmeticActionIdentity_46 {W : Type u} [AddCommGroup W] [Module R W] [DecidableEq J]
    (t : Matrix κ ι R) (x : ι × J → W) (j : J) :
    (fun k => arithmeticAction W (Matrix.blockDiagonal fun _ : J => t) x (k, j)) =
      arithmeticAction W t fun i => x (i, j) := by
  funext k
  simp [arithmeticActionEqSum, Fintype.sum_prod_type, Matrix.blockDiagonal_apply, ite_smul]

theorem subIdentity_30 {M : SubmoduleSystem.{u} R} [DecidableEq J] (t : Matrix κ ι R) (A : J → M.Sub ι) :
    (Sub.pi A).map (Matrix.blockDiagonal fun _ : J => t) = Sub.pi fun j => (A j).map t := by
  ext y
  simp only [specIffTop, submoduleSystemIff]
  refine ⟨?_, fun h => ?_⟩
  · rintro ⟨x, hx, rfl⟩ j
    exact ⟨_, hx j, (arithmeticActionIdentity_46 t x j).symm⟩
  choose x hx hxy using h
  exact ⟨fun p => x p.2 p.1, hx, funext fun ⟨k, j⟩ =>
    (congrFun (arithmeticActionIdentity_46 t _ j) k).trans (congrFun (hxy j) k)⟩

theorem subBound_23 {M : SubmoduleSystem.{u} R} [DecidableEq ι] (P : Matrix J' J R) (A : M.Sub ι) :
    (Sub.pi fun _ : J => A).map ((1 : Matrix ι ι R) ⊗ₖ P) ≤ Sub.pi fun _ : J' => A := by
  refine comapSubmoduleIff.2 fun x hx => submoduleSystemIffArithmeticAction.2 (submoduleSystemIff.2 fun j' => ?_)
  convert Submodule.sum_mem _ (t := Finset.univ) fun j _ =>
    Submodule.smul_mem _ (P j' j) (submoduleSystemIff.1 hx j) using 1
  funext k
  simp [arithmeticActionEqSum, Fintype.sum_prod_type, Matrix.one_apply, ite_smul, Finset.sum_apply]

theorem subIdentity_59 {M : SubmoduleSystem.{u} R} [DecidableEq ι] [DecidableEq J'] {P : Matrix J' J R}
    {Q : Matrix J J' R}
    (h : P * Q = 1) (A : M.Sub ι) :
    (Sub.pi fun _ : J => A).map ((1 : Matrix ι ι R) ⊗ₖ P) = Sub.pi fun _ : J' => A := by
  refine le_antisymm (subBound_23 P A) ?_
  have := monoIdentity ((1 : Matrix ι ι R) ⊗ₖ P) (subBound_23 Q A)
  rwa [hIdentity, ← Matrix.mul_kronecker_mul, Matrix.one_mul, h, Matrix.one_kronecker_one,
    Sub.matrixEqS] at this

omit [Fintype κ] [Fintype J] in
theorem selEqSubmatrix (f : κ → ι) (t : Matrix ι J R) : selImpl R f * t = t.submatrix f id := by
  ext k j
  rw [Matrix.mul_apply, Finset.sum_eq_single (f k)] <;> simp +contextual [selImpl]

omit [Fintype ι] [Fintype J] in
theorem selEqSubmatrix_2 (t : Matrix J κ R) (e : κ ≃ ι) : t * selImpl R e = t.submatrix id e.symm := by
  ext j i
  rw [Matrix.mul_apply, Finset.sum_eq_single (e.symm i)] <;>
    simp +contextual [selImpl, Equiv.eq_symm_apply, eq_comm]

theorem subIdentity_72 {M : FiniteMassSubmoduleSystem.{u} R} [DecidableEq ι] {t : Matrix κ ι R} {s : Matrix ι κ R}
    (h : s * t = 1)
    (A : M.Sub ι) : rank (A.map t : M.Sub κ) = rank A := by
  rw [rank_eq_rank_map_add_rank_inf_ker t A, SubmoduleSystem.Sub.comapSubmoduleEqBot h, inf_bot_eq, FiniteMassSubmoduleSystem.rank_bot, add_zero]

theorem selIdentity_6 {M : FiniteMassSubmoduleSystem.{u} R} (e : κ ≃ ι) (A : M.Sub ι) :
    rank (A.map (selImpl R e) : M.Sub κ) = rank A := by
  classical
  exact subIdentity_72 (s := selImpl R e.symm) (by rw [selIdentity, e.self_comp_symm, oneIdentity_6]) A
end Blocks

section Reindex
variable {R : Type} [CommRing R] {M : SubmoduleSystem.{u} R} {ι J J' : Type} [Fintype ι] [Fintype J] [Fintype J']

private theorem subIdentity_342 (B : J → J' → M.Sub ι) :
    (Sub.pi fun p : J' × J => B p.2 p.1).map (selImpl R (Equiv.prodAssoc ι J' J)) =
      Sub.pi fun j => Sub.pi fun j' => B j j' := by
  ext y
  simp only [selIff, submoduleSystemIff]
  refine ⟨?_, fun h => ⟨y ∘ (Equiv.prodAssoc ι J' J).symm, fun p => h p.2 p.1, by funext; simp⟩⟩
  rintro ⟨x, hx, rfl⟩ j j'
  exact hx (j', j)
end Reindex

section CoeffEvalCondition
variable {K F E : Type} [Field K] [Field F] [Field E] [Algebra K F] [Algebra K E]
  {n m m' ι κ : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype m']
  [DecidableEq m']

def matrixInProof_179 (b : Module.Basis n K F) (t : Matrix κ ι F) : Matrix (κ × n) (ι × n) K :=
  Matrix.of fun k i => Algebra.leftMulMatrix b (t k.1 i.1) k.2 i.2

theorem matrixEqRepr (b : Module.Basis n K F) (t : Matrix κ ι F) (k : κ × n) (i : ι × n) :
    matrixInProof_179 b t k i = b.repr (t k.1 i.1 * b i.2) k.2 := by
  simp [matrixInProof_179, Algebra.leftMulMatrix_eq_repr_mul]

theorem matrixIdentity_234 (b : Module.Basis n K F) (t : Matrix κ ι K) :
    matrixInProof_179 b (t.map (algebraMap K F)) = Matrix.blockDiagonal fun _ : n => t := by
  ext ⟨k, a⟩ ⟨i, c⟩
  by_cases hac : a = c <;>
    simp [matrixEqRepr, Matrix.blockDiagonal_apply, ← Algebra.smul_def, hac]

variable [Fintype ι] [Fintype κ] {M : FiniteMassSubmoduleSystem.{u} K}

theorem matrixIdentity_711 [DecidableEq ι] [DecidableEq κ] (c : Module.Basis m K E)
    (c' : Module.Basis m' K E) (t : Matrix κ ι E) :
    matrixInProof_179 c t = ((1 : Matrix κ κ K) ⊗ₖ c.toMatrix c') * matrixInProof_179 c' t *
      ((1 : Matrix ι ι K) ⊗ₖ c'.toMatrix c) := by
  have key : ∀ x : E, Algebra.leftMulMatrix c x =
      c.toMatrix c' * Algebra.leftMulMatrix c' x * c'.toMatrix c := fun x => by
    rw [Algebra.leftMulMatrix_apply, Algebra.leftMulMatrix_apply,
      basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix]
  ext ⟨k, a⟩ ⟨i, d⟩
  simp only [matrixInProof_179, Matrix.of_apply, key]
  simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, ite_mul, Finset.sum_ite_irrel]

theorem subProductSubmodules_2 (c : Module.Basis m K E) (c' : Module.Basis m' K E) (t : Matrix κ ι E)
    (A : M.Sub ι) :
    rank (M := M) ((Sub.pi fun _ : m => A).map (matrixInProof_179 c t)) =
      rank (M := M) ((Sub.pi fun _ : m' => A).map (matrixInProof_179 c' t)) := by
  classical
  have h₁ := Module.Basis.toMatrix_mul_toMatrix_flip c' c
  rw [matrixIdentity_711 c c' t, ← hIdentity, ← hIdentity, subIdentity_59 h₁,
    subIdentity_72 (by rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, h₁, Matrix.one_kronecker_one])]

theorem subProductSubmodules [Algebra F E] [IsScalarTower K F E] (b : Module.Basis n K F)
    (d : Module.Basis m F E)
    (t : Matrix κ ι F) (A : M.Sub ι) :
    rank (M := M) ((Sub.pi fun _ : n × m => A).map (matrixInProof_179 (b.smulTower d) (t.map (algebraMap F E)))) =
      Fintype.card m * rank (M := M) ((Sub.pi fun _ : n => A).map (matrixInProof_179 b t)) := by
  have hmat : matrixInProof_179 (b.smulTower d) (t.map (algebraMap F E)) =
      selImpl K (Equiv.prodAssoc κ n m).symm * Matrix.blockDiagonal (fun _ : m => matrixInProof_179 b t) *
        selImpl K (Equiv.prodAssoc ι n m) := by
    rw [selEqSubmatrix, selEqSubmatrix_2]
    ext ⟨k, a, p⟩ ⟨i, a', p'⟩
    have hx : algebraMap F E (t k i) * (b a' • d p') = (t k i * b a') • d p' := by
      rw [Algebra.smul_def, Algebra.smul_def, map_mul, mul_assoc]
    by_cases hp : p = p' <;>
      simp [matrixEqRepr, Module.Basis.smulTower_repr, hx, Matrix.blockDiagonal_apply, hp]
  rw [hmat, ← hIdentity, ← hIdentity, selIdentity_6,
    subIdentity_342 (fun (_ : m) (_ : n) => A), subIdentity_30, submoduleSystemEqSum]
  simp

theorem cardInProof_43 (φ : F →ₐ[K] E) (b : Module.Basis n K F) (c : Module.Basis m K E)
    (t : Matrix κ ι F) (A : M.Sub ι) :
    Fintype.card n * rank (M := M) ((Sub.pi fun _ : m => A).map (matrixInProof_179 c (t.map φ))) =
      Fintype.card m * rank (M := M) ((Sub.pi fun _ : n => A).map (matrixInProof_179 b t)) := by
  let _ : Algebra F E := φ.toRingHom.toAlgebra
  have : IsScalarTower K F E := IsScalarTower.of_algebraMap_eq fun x => (φ.commutes x).symm
  have : Module.Finite K E := Module.Finite.of_basis c
  have : Module.Finite F E := Module.Finite.of_restrictScalars_finite K F E
  let d := Module.finBasis F E
  rw [show t.map φ = t.map (algebraMap F E) from rfl, subProductSubmodules_2 c (b.smulTower d),
    subProductSubmodules, ← Module.finrank_eq_card_basis c,
    Module.finrank_eq_card_basis (b.smulTower d), Fintype.card_prod]
  push_cast
  ring

theorem subIdentity_38 (b : Module.Basis n K F) (t : Matrix κ ι F) (U : ι → M.Sub Unit) :
    (Sub.pi fun _ : n => Sub.pi U).map (matrixInProof_179 b (Matrix.of fun k (p : Unit × ι) => t k p.2)) =
      (⨆ p : ι × n, Sub.columnImage (fun r => matrixInProof_179 b t r p) (U p.1) : M.Sub (κ × n)) := by
  classical
  have hmat : matrixInProof_179 b (Matrix.of fun k (p : Unit × ι) => t k p.2) =
      (Matrix.of fun r (q : Unit × (ι × n)) => matrixInProof_179 b t r q.2) *
        selImpl K (Equiv.prodAssoc Unit ι n).symm := by
    rw [selEqSubmatrix_2]
    ext ⟨k, a⟩ ⟨⟨u, i⟩, c⟩
    simp [matrixInProof_179]
  rw [hmat, ← subIdentity_342 (M := M.toSubmoduleSystem) fun (_ : n) => U, hIdentity, Matrix.mul_assoc,
    selIdentity, Equiv.self_comp_symm, oneIdentity_6, Matrix.mul_one]
  exact (FiniteMassSubmoduleSystem.submoduleSystemIdentity_2 (matrixInProof_179 b t) fun p => U p.1).symm
end CoeffEvalCondition

end ArithmeticProofFramework.BasisTensorProductTheory
