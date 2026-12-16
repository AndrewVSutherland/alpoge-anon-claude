module
public import P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.GeneralPosition
public import P.GaloisGaussianGeometry.RelativeSizeBounds.FoundationsLemmas2

@[expose] public section

noncomputable section
namespace ArithmeticProofFramework
namespace InfAssocFromRowsTheory
open SubmoduleSystem SubmoduleSystem.Sub Matrix
universe u

private theorem elimIff_2 {α β W : Type*} [Zero W] {a : α → W} {b : β → W} :
    Sum.elim a b = 0 ↔ a = 0 ∧ b = 0 := by simp [funext_iff, Sum.forall]

section Calculus
variable {R : Type} [CommRing R] {M : SubmoduleSystem.{u} R} {ι κ μ ι' κ' : Type}

theorem tIdentity_6 (t : Matrix κ ι ℤ) : intMatrixCast ℤ t = t := by ext; simp
theorem matrixEqOne_10 [DecidableEq ι] : intMatrixCast R (1 : Matrix ι ι ℤ) = 1 :=
    Matrix.map_one _ Int.cast_zero Int.cast_one
theorem matrixEqZero_103 : intMatrixCast R (0 : Matrix κ ι ℤ) = 0 := Matrix.map_zero _ Int.cast_zero
theorem selIdentitySelEq (t : Matrix κ ι ℤ) : intMatrixCast R (-t) = -intMatrixCast R t := Matrix.map_neg _ Int.cast_neg t
theorem selIdentity_2 (f : κ → ι) : intMatrixCast R (selImpl ℤ f) = selImpl R f := mulVecLinInProof_2 (Int.castRingHom R) f
theorem mulIdentity_45 [Fintype κ] (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) : intMatrixCast R (s * t) =
    intMatrixCast R s * intMatrixCast R t :=
  Matrix.map_mul (f := Int.castRingHom R)
theorem fromRowsIdentity_4 (s : Matrix κ ι ℤ) (t : Matrix μ ι ℤ) :
    intMatrixCast R (fromRows s t) = fromRows (intMatrixCast R s) (intMatrixCast R t) := by ext (i | i) j <;> rfl
theorem matrixIdentity_406 (s : Matrix ι κ ℤ) (t : Matrix ι μ ℤ) :
    intMatrixCast R (fromCols s t) = fromCols (intMatrixCast R s) (intMatrixCast R t) := by ext i (j | j) <;> rfl
theorem fromBlocksIdentity_14 (s : Matrix κ ι ℤ) (t : Matrix κ' ι' ℤ) :
    intMatrixCast R (fromBlocks s 0 0 t) = fromBlocks (intMatrixCast R s) 0 0 (intMatrixCast R t) := by
  ext (i | i) (j | j) <;> simp
theorem isUnitIdentity_4 [Fintype ι] [Fintype κ] (t : Matrix κ ι ℚ) :
    ∃ (c : ℚ) (t' : Matrix κ ι ℤ), IsUnit c ∧ t = c • intMatrixCast ℚ t' := by
  let D := ∏ k, ∏ i, (t k i).den
  have hD : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.2 <| Finset.prod_ne_zero_iff.2 fun k _ =>
    Finset.prod_ne_zero_iff.2 fun i _ => (t k i).den_ne_zero
  have key : ∀ q : ℚ, q.den ∣ D → ((q.num * (D / q.den : ℕ) : ℤ) : ℚ) = q * D := by
    rintro q ⟨e, he⟩
    rw [he, Nat.mul_div_cancel_left _ q.den_pos]
    push_cast
    rw [← Rat.mul_den_eq_num]; ring
  refine ⟨(D : ℚ)⁻¹, Matrix.of fun k i => (t k i).num * (D / (t k i).den : ℕ),
      (inv_ne_zero hD).isUnit, ?_⟩
  ext k i
  simp only [Matrix.smul_apply, Matrix.map_apply, Matrix.of_apply, smul_eq_mul]
  rw [key _ ((Finset.dvd_prod_of_mem (fun i => (t k i).den) (Finset.mem_univ i)).trans
    (Finset.dvd_prod_of_mem (fun k => ∏ i, (t k i).den) (Finset.mem_univ k)))]
  field_simp

variable [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ι'] [Fintype κ']

theorem subIdentity_33 (s : Matrix κ ι R) (t : Matrix μ ι R) :
    comap (fromRows s t) (⊥ : M.Sub (κ ⊕ μ)) = comap s ⊥ ⊓ comap t ⊥ :=
  Sub.aEqB fun x => by simp only [Sub.iffIff, Sub.submoduleSystemIffArithmeticAction, Sub.subIff_3, arithmeticActionEqElim,
      elimIff_2]

theorem supLeLe (v : Matrix ι κ R) {U : κ → M.Sub Unit} {V : M.Sub Unit} (h : ∀ i, U i ≤ V) :
    isUnitGtElim v U ≤ V.pow ι := Finset.sup_le fun i _ => by
  have := Sub.arithmeticActionSumMemLe (Matrix.of fun j (_ : Unit) => v j i) (U i)
  rw [Sub.nIdentity] at this
  exact this.trans fun _ hx => Sub.aevalMemSubmodule_3.2 fun j => h i (Sub.aevalMemSubmodule_3.1 hx j)

theorem matrixEqInl (v : Matrix ι κ R) (v' : Matrix ι κ' R) (U : κ → M.Sub Unit) (U' : κ' → M.Sub Unit) :
    isUnitGtElim (fromCols v v') (Sum.elim U U') = isUnitGtElim v U ⊔ isUnitGtElim v' U' := by
  simp only [Sub.isUnitGtElim]
  rw [← Finset.univ_disjSum_univ, Finset.sup_disjSum]
  rfl

theorem fromBlocksEqDirectSumSubmodules_2 (v : Matrix ι κ R) (v' : Matrix ι' κ' R) (U : κ → M.Sub Unit) (U' : κ' → M.Sub Unit) :
    isUnitGtElim (fromBlocks v 0 0 v') (Sum.elim U U') = (isUnitGtElim v U).directSum (isUnitGtElim v' U') := by
  classical
  have hl : isUnitGtElim (fromRows v (0 : Matrix ι' κ R)) U =
      (isUnitGtElim v U).map (fromRows (1 : Matrix ι ι R) 0) := by
    rw [Sub.algebraMapMemSubmodule_3, fromRows_mul, Matrix.one_mul, Matrix.zero_mul]
  have hr : isUnitGtElim (fromRows (0 : Matrix ι κ' R) v') U' =
      (isUnitGtElim v' U').map (fromRows (0 : Matrix ι ι' R) 1) := by
    rw [Sub.algebraMapMemSubmodule_3, fromRows_mul, Matrix.one_mul, Matrix.zero_mul]
  rw [← fromCols_fromRows_eq_fromBlocks, matrixEqInl, hl, hr, ← Sub.directSumSubmodulesIdentity,
    fromCols_fromRows_eq_fromBlocks, fromBlocks_one, Sub.matrixEqS]

theorem subEqSel (U : κ → M.Sub Unit) : Sub.pi U = isUnitGtElim (selImpl R Prod.snd) U := by
  classical
  have e : (fun j (q : Unit × κ) => selImpl R Prod.snd j q.2) =
      (1 : Matrix (Unit × κ) (Unit × κ) R) := by
    ext ⟨⟨⟩, j⟩ ⟨⟨⟩, j'⟩; simp [selImpl, one_apply, eq_comm]
  rw [Sub.subIdentity_17, e, Sub.matrixEqS]

theorem directSumSubmodulesEqComap_5 (X : M.Sub ι) (X' : M.Sub ι') (k : Matrix κ ι R) (k' : Matrix κ' ι' R) (p : Matrix μ ι R)
    (p' : Matrix μ ι' R) :
    (X.directSum X' ⊓ comap (fromRows (fromBlocks k 0 0 k') (fromCols p (-p'))) ⊥).map (fromCols p 0) =
      (X ⊓ comap k ⊥).map p ⊓ (X' ⊓ comap k' ⊥).map p' := Sub.aEqB fun y => by
  simp only [Sub.specIffTop, Sub.iffIff, Sub.directSumSubmodulesIffInl, Sub.submoduleSystemIffArithmeticAction, Sub.subIff_3, arithmeticActionEqElim,
      arithmeticActionEqElim_2,
    arithmeticActionIdentity_6, arithmeticActionEqZero, arithmeticActionIdentity_11, add_zero, zero_add, elimIff_2, add_neg_eq_zero]
  constructor
  · rintro ⟨x, ⟨⟨h, h'⟩, ⟨hk, hk'⟩, hp⟩, rfl⟩
    exact ⟨⟨_, ⟨h, hk⟩, rfl⟩, _, ⟨h', hk'⟩, hp.symm⟩
  · rintro ⟨⟨a, ⟨ha, hk⟩, rfl⟩, a', ⟨ha', hk'⟩, hp⟩
    exact ⟨Sum.elim a a', ⟨⟨ha, ha'⟩, ⟨hk, hk'⟩, hp.symm⟩, rfl⟩
end Calculus

structure PosSubmoduleEquivTendstoLocallyData (A ι : Type) : Type 1 where
  (ρ κ μ : Type)
  [finiteIndexInProof_15 : Fintype ρ]
  [keyInProof_5 : Fintype κ]
  [fromRowsInProof_3 : Fintype μ]
  v : Matrix ρ κ ℤ
  a : κ → A
  k : Matrix μ ρ ℤ
  p : Matrix ι ρ ℤ
attribute [instance] PosSubmoduleEquivTendstoLocallyData.finiteIndexInProof_15 PosSubmoduleEquivTendstoLocallyData.keyInProof_5 PosSubmoduleEquivTendstoLocallyData.fromRowsInProof_3

namespace PosSubmoduleEquivTendstoLocallyData
variable {A ι κ : Type} [Fintype ι] [Fintype κ] {R : Type} [CommRing R] {M : SubmoduleSystem.{u} R}

def eval (d : PosSubmoduleEquivTendstoLocallyData A ι) (U : A → M.Sub Unit) : M.Sub ι :=
  (isUnitGtElim (intMatrixCast R d.v) (fun i => U (d.a i)) ⊓ comap (intMatrixCast R d.k) ⊥).map (intMatrixCast R d.p)

def gen (a : A) : PosSubmoduleEquivTendstoLocallyData A Unit := ⟨Unit, Unit, Unit, 1, fun _ => a, 0, 1⟩
def map (t : Matrix κ ι ℤ) (d : PosSubmoduleEquivTendstoLocallyData A ι) : PosSubmoduleEquivTendstoLocallyData A κ := ⟨d.ρ, d.κ, d.μ, d.v, d.a, d.k, t * d.p⟩
def degreeOfLeN (d d' : PosSubmoduleEquivTendstoLocallyData A ι) : PosSubmoduleEquivTendstoLocallyData A ι :=
  ⟨d.ρ ⊕ d'.ρ, d.κ ⊕ d'.κ, (d.μ ⊕ d'.μ) ⊕ ι, fromBlocks d.v 0 0 d'.v, Sum.elim d.a d'.a,
    fromRows (fromBlocks d.k 0 0 d'.k) (fromCols d.p (-d'.p)), fromCols d.p 0⟩

variable (U : A → M.Sub Unit)

theorem genIdentity_9 (a : A) : (gen a).eval U = U a := by
  have h0 : comap (0 : Matrix Unit Unit R) (⊥ : M.Sub Unit) = ⊤ := top_unique fun x _ => by simp
  have h1 : (Matrix.of fun i (_ : Unit) => (1 : Matrix Unit Unit R) i default) = 1 := by ext; simp
  have e : (gen a).eval U = Sub.map (intMatrixCast R (1 : Matrix Unit Unit ℤ))
      (isUnitGtElim (intMatrixCast R (1 : Matrix Unit Unit ℤ)) (fun _ : Unit => U a) ⊓ comap (intMatrixCast R (0 : Matrix Unit Unit ℤ)) ⊥) := rfl
  rw [e, matrixEqOne_10, matrixEqZero_103, h0, inf_top_eq, Sub.matrixEqS]
  simp only [Sub.isUnitGtElim, Finset.univ_unique, Finset.sup_singleton]
  show Sub.map _ (U a) = U a
  rw [h1, Sub.matrixEqS]

theorem evalIdentity_17 (t : Matrix κ ι ℤ) (d : PosSubmoduleEquivTendstoLocallyData A ι) :
    (d.map t).eval U = (d.eval U).map (intMatrixCast R t) := by
  unfold eval
  rw [Sub.hIdentity, ← mulIdentity_45]
  rfl

theorem evalIdentity_20 (d d' : PosSubmoduleEquivTendstoLocallyData A ι) : (d.degreeOfLeN d').eval U = d.eval U ⊓ d'.eval U := by
  have hU : (fun i => U (Sum.elim d.a d'.a i)) =
      Sum.elim (fun i => U (d.a i)) (fun i => U (d'.a i)) := by
    funext i; cases i <;> rfl
  show Sub.map (intMatrixCast R (fromCols d.p 0)) (isUnitGtElim (intMatrixCast R (fromBlocks d.v 0 0 d'.v))
    (fun i => U (Sum.elim d.a d'.a i)) ⊓ comap (intMatrixCast R (fromRows (fromBlocks d.k 0 0 d'.k) (fromCols d.p (-d'.p)))) ⊥) = _
  rw [hU, matrixIdentity_406, fromBlocksIdentity_14, fromRowsIdentity_4, fromBlocksIdentity_14, matrixIdentity_406,
      selIdentitySelEq, matrixEqZero_103,
    fromBlocksEqDirectSumSubmodules_2, directSumSubmodulesEqComap_5]
  rfl

theorem evalEqX {M : SubmoduleSystem.{u} ℚ} {U : A → M.Sub Unit} (top : ∃ a, U a = ⊤) {S : M.Sub ι}
    (h : GeneratedBy (Set.range U) ι S) : ∃ d : PosSubmoduleEquivTendstoLocallyData A ι, d.eval U = S := by
  obtain ⟨a₀, ha₀⟩ := top
  obtain ⟨w, rfl⟩ := (SubmoduleSystem.submoduleSystemIffSubmodule U S).1 h
  obtain ⟨n, m, a, k, p, hw⟩ := w.subEqSubmoduleSystem
  obtain ⟨c, k', hc, rfl⟩ := isUnitIdentity_4 k
  obtain ⟨c', p', hc', rfl⟩ := isUnitIdentity_4 p
  refine ⟨⟨Unit × Fin n, Fin n, Fin m, selImpl ℤ Prod.snd, fun j => (a j).elim a₀ id, k', p'⟩, ?_⟩
  have e : (fun j => U ((a j).elim a₀ id)) = fun j => (a j).elim ⊤ U :=
      funext fun j => by cases a j <;> simp [ha₀]
  rw [hw M U, Sub.smulMemMapSmulEq hc', Sub.comapSubmoduleIdentity_6 hc]
  show Sub.map _ (isUnitGtElim (intMatrixCast ℚ (selImpl ℤ Prod.snd)) (fun j => U ((a j).elim a₀ id)) ⊓ _) = _
  rw [selIdentity_2, ← subEqSel, e]

theorem existsMatrixSub {M : FiniteMassSubmoduleSystem.{u} R} (U : A → M.Sub Unit) (d : PosSubmoduleEquivTendstoLocallyData A ι) : FiniteMassSubmoduleSystem.rank (M := M) (d.eval U) =
    FiniteMassSubmoduleSystem.rank (M := M) (isUnitGtElim (intMatrixCast R (fromRows d.k d.p * d.v)) fun i => U (d.a i)) -
      FiniteMassSubmoduleSystem.rank (M := M) (isUnitGtElim (intMatrixCast R (d.k * d.v)) fun i => U (d.a i)) := by
  rw [eval, mulIdentity_45, mulIdentity_45, fromRowsIdentity_4, ← Sub.algebraMapMemSubmodule_3, ← Sub.algebraMapMemSubmodule_3]
  have h1 := FiniteMassSubmoduleSystem.rank_eq_rank_map_add_rank_inf_ker (M := M) (intMatrixCast R d.p) ((isUnitGtElim (intMatrixCast R d.v) fun i => U (d.a i)) ⊓ comap (intMatrixCast R d.k) ⊥)
  have h2 := FiniteMassSubmoduleSystem.rank_eq_rank_map_add_rank_inf_ker (M := M) (intMatrixCast R d.k) (isUnitGtElim (intMatrixCast R d.v) fun i => U (d.a i))
  have h3 := FiniteMassSubmoduleSystem.rank_eq_rank_map_add_rank_inf_ker (M := M) (fromRows (intMatrixCast R d.k) (intMatrixCast R d.p)) (isUnitGtElim (intMatrixCast R d.v) fun i => U (d.a i))
  rw [subIdentity_33, ← inf_assoc] at h3
  linarith
end PosSubmoduleEquivTendstoLocallyData

end InfAssocFromRowsTheory
end ArithmeticProofFramework
