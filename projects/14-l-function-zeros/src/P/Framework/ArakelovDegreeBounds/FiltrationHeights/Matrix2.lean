module

public import P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.SIdentity

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework
universe u

open Classical in
def matrixInProof_76 (R : Type) [CommRing R] {ι κ : Type} (f : κ → ι) : Matrix κ ι R :=
  fun k i => if i = f k then 1 else 0
theorem matrixIdentity_112 {R S : Type} [CommRing R] [CommRing S] {ι κ : Type} (φ : R →+* S) (f : κ → ι) :
    (matrixInProof_76 R f).map φ = matrixInProof_76 S f := mulVecLinInProof_2 φ f
theorem matrixEqSubmatrix {R : Type} [CommRing R] {ι κ μ : Type} [Fintype ι] (f : κ → ι)
    (t : Matrix ι μ R) :
    matrixInProof_76 R f * t = t.submatrix f id := by
  classical
  ext k m
  simp [matrixInProof_76, Matrix.mul_apply]
theorem matrixEqOne_21 {R : Type} [CommRing R] {ι κ : Type} [Fintype ι] [DecidableEq κ]
    {f : κ → ι}
    (hf : Function.Injective f) : matrixInProof_76 R f * (matrixInProof_76 R f).transpose = 1 := by
  ext k k'
  simp [matrixEqSubmatrix, matrixInProof_76, Matrix.one_apply, hf.eq_iff]
theorem matrixEqOne_32 (R : Type) [CommRing R] (ι J : Type) [Fintype ι] [Fintype J]
    [DecidableEq (ι × J)] :
    ∑ j : J, (matrixInProof_76 R fun i : ι => (i, j)).transpose * matrixInProof_76 R (fun i : ι => (i, j)) = 1 := by
  classical
  ext ⟨a, b⟩ ⟨c, d⟩
  simp [Matrix.sum_apply, Matrix.mul_apply, matrixInProof_76, Matrix.one_apply, ite_and]
theorem matrixEqOne_16 (R : Type) [CommRing R] (ι : Type) [Fintype ι] [DecidableEq ι] :
    ∑ j : ι, (matrixInProof_76 R fun _ : Unit => j).transpose * matrixInProof_76 R (fun _ : Unit => j) = 1 := by
  ext a c
  simp [Matrix.sum_apply, Matrix.mul_apply, matrixInProof_76, Matrix.one_apply]

section Action
variable {R : Type} [CommRing R] {W : Type u} [AddCommGroup W] [Module R W]
  {ι κ μ : Type} [Fintype ι] [Fintype κ]
omit [Fintype κ] in
theorem arithmeticActionIdentity_19 (f : κ → ι) (x : ι → W) : arithmeticAction W (matrixInProof_76 R f) x = fun k => x (f k) :=
  arithmeticActionIdentity_7 f x
end Action

namespace SubmoduleSystem.Sub
variable {R : Type} [CommRing R] {M : SubmoduleSystem.{u} R} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

theorem infIff {J : Type} {s : Finset J} {A : J → M.Sub ι} {x} :
    x ∈ (s.inf A).1 ↔ ∀ j ∈ s, x ∈ (A j).1 := by
  induction s using Finset.cons_induction with
  | empty => rw [Finset.inf_empty]; exact iff_of_true (xMemSub _) (by simp)
  | cons a s ha ih => rw [Finset.inf_cons, iffIff, ih]; simp

theorem comapSubmoduleLeB (t : Matrix κ ι R) (B : M.Sub κ) : (B.comap t).map t ≤ B :=
  (galoisConnectionSub_2 t).l_u_le B
theorem aLeComapSubmodule (t : Matrix κ ι R) (A : M.Sub ι) : A ≤ (A.map t).comap t :=
  (galoisConnectionSub_2 t).le_u_l A
theorem leInfInfLeLeftLe (t : Matrix κ ι R) (A B : M.Sub ι) : (A ⊓ B).map t ≤ A.map t ⊓ B.map t :=
  le_inf (monoIdentity t inf_le_left) (monoIdentity t inf_le_right)
theorem matrixLeS (c : R) (t : Matrix κ ι R) (A : M.Sub ι) : A.map (c • t) ≤ A.map t := by
  rw [xMembership_4]; rintro _ ⟨x, hx, rfl⟩
  exact specIffTop.2 ⟨c • x, A.1.smul_mem c hx, by rw [actIdentity, map_smul]⟩
theorem comapSubmoduleEqBot [DecidableEq ι] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : s * t = 1) :
    comap t (⊥ : M.Sub κ) = ⊥ := by
  refine le_antisymm (xMembership_4.2 fun x hx => ?_) bot_le
  rw [submoduleSystemIffArithmeticAction, subIff_3] at hx
  rw [subIff_3, ← arithmeticActionEqEval (R := R) (W := M.W) x, ← h, arithmeticActionIdentity, hx, map_zero]
theorem subEqTop_5 [DecidableEq κ] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : t * s = 1) :
    (⊤ : M.Sub ι).map t = ⊤ := by
  refine le_antisymm le_top (xMembership_4.2 fun y _ => ?_)
  exact specIffTop.2 ⟨arithmeticAction M.W s y, xMemSub _, by rw [arithmeticActionIdentity_4, h, arithmeticActionEqEval]⟩
theorem comapSubmoduleIdentity_13 [DecidableEq ι] [DecidableEq κ] {t : Matrix κ ι R} {s : Matrix ι κ R}
    (h : s * t = 1)
    (A : M.Sub ι) : A.map t = comap (1 - t * s) ⊥ ⊓ A.comap s := by
  apply aEqB; intro y
  rw [iffIff, submoduleSystemIffArithmeticAction, submoduleSystemIffArithmeticAction, subIff_3, specIffTop, arithmeticActionIdentity_8, arithmeticActionEqEval, arithmeticActionIdentity, sub_eq_zero]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have e : arithmeticAction M.W s (arithmeticAction M.W t x) = x := by rw [arithmeticActionIdentity_4, h, arithmeticActionEqEval]
    exact ⟨by rw [e], by rw [e]; exact hx⟩
  · rintro ⟨e, hs⟩
    exact ⟨_, hs, e.symm⟩

theorem comapSubmoduleIff_4 {f : κ → ι} {B : M.Sub κ} {x} :
    x ∈ (B.comap (matrixInProof_76 R f)).1 ↔ (fun k => x (f k)) ∈ B.1 :=
  comapSubmoduleIff_2

theorem arithmeticActionSumMemLe (t : Matrix κ ι R) (U : M.Sub Unit) : (pow ι U).map t ≤ pow κ U := by
  rw [xMembership_4]; intro y hy
  obtain ⟨x, hx, rfl⟩ := specIffTop.1 hy
  rw [aevalMemSubmodule_3] at hx ⊢; intro k
  have e : (fun _ : Unit => arithmeticAction M.W t x k) = ∑ i, t k i • fun _ : Unit => x i := by
    funext u; simp [arithmeticActionEqSum, Finset.sum_apply]
  rw [e]; exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hx i)
theorem powEqObj [DecidableEq κ] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : t * s = 1)
    (U : M.Sub Unit) :
    (pow ι U).map t = pow κ U := by
  refine le_antisymm (arithmeticActionSumMemLe t U) ?_
  calc pow κ U = ((pow κ U).map s).map t := by rw [hIdentity, h, matrixEqS]
    _ ≤ (pow ι U).map t := monoIdentity t (arithmeticActionSumMemLe   s U)
theorem nIdentity (U : M.Sub Unit) : pow Unit U = U :=
  aEqB fun x => by rw [aevalMemSubmodule_3]; exact ⟨fun h => h (), fun h _ => h⟩
theorem directSumSubmodulesIdentity_6 {ι' κ' : Type} [Fintype ι'] [Fintype κ'] (t : Matrix κ ι R)
    (t' : Matrix κ' ι' R)
    (A : M.Sub ι) (A' : M.Sub ι') :
    (A.directSum A').map (Matrix.fromBlocks t 0 0 t') = (A.map t).directSum (A'.map t') := by
  apply aEqB; intro y
  simp only [specIffTop, directSumSubmodulesIffInl, arithmeticActionEqElim_2, arithmeticActionEqZero, add_zero, zero_add]
  constructor
  · rintro ⟨x, ⟨hl, hr⟩, rfl⟩
    exact ⟨⟨_, hl, rfl⟩, ⟨_, hr, rfl⟩⟩
  · rintro ⟨⟨a, ha, singleIdentity⟩, ⟨b, hb, evalIdentity⟩⟩
    exact ⟨Sum.elim a b, ⟨ha, hb⟩, by ext (i | i); exacts [congrFun singleIdentity i, congrFun evalIdentity i]⟩
theorem directSumSubmodulesIdentity {ι' : Type} [Fintype ι'] (t : Matrix κ ι R) (t' : Matrix κ ι' R)
    (A : M.Sub ι) (A' : M.Sub ι') :
    (A.directSum A').map (Matrix.fromCols t t') = A.map t ⊔ A'.map t' := by
  apply aEqB; intro w
  simp only [specIffTop, directSumSubmodulesIffInl, addIff_3, arithmeticActionIdentity_6]
  constructor
  · rintro ⟨x, ⟨hl, hr⟩, rfl⟩
    exact ⟨_, ⟨_, hl, rfl⟩, _, ⟨_, hr, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
    exact ⟨Sum.elim a b, ⟨ha, hb⟩, rfl⟩
theorem productSubmodulesEqUniv {J : Type} [Fintype J] (A : J → M.Sub ι) :
    pi A = Finset.univ.inf fun j => (A j).comap (matrixInProof_76 R fun i => (i, j)) :=
  subEqUniv A
theorem univLeB [DecidableEq κ] {J : Type} [Fintype J] (P : J → Matrix ι κ R)
    (I : J → Matrix κ ι R)
    (h : ∑ j, I j * P j = 1) {A : J → M.Sub ι} {B : M.Sub κ} (hA : ∀ j, (A j).map (I j) ≤ B) :
    (Finset.univ.inf fun j => (A j).comap (P j)) ≤ B := by
  rw [xMembership_4]; intro x hx
  rw [infIff] at hx
  have key : arithmeticAction M.W (∑ j, I j * P j) x = ∑ j, arithmeticAction M.W (I j * P j) x :=
    map_sum (AddMonoidHom.mk' (fun t : Matrix κ κ R => arithmeticAction M.W t x) (arithmeticActionIdentity_5 · · x)) _ _
  rw [← arithmeticActionEqEval (R := R) (W := M.W) x, ← h, key]
  exact B.1.sum_mem fun j _ => xMembership_4.1 (hA j) _
    (specIffTop.2 ⟨_, submoduleSystemIffArithmeticAction.1 (hx j (Finset.mem_univ j)), (arithmeticActionIdentity _ _ _).symm⟩)
theorem matrixLeProductSubmodules {J : Type} [Fintype J] (A : J → M.Sub ι) (j : J) :
    (A j).map (matrixInProof_76 R fun i => (i, j)).transpose ≤ pi A := by
  rw [xMembership_4]; intro y hy
  obtain ⟨x, hx, rfl⟩ := specIffTop.1 hy
  rw [submoduleSystemIff]; intro j'
  by_cases hj : j' = j
  · subst hj; convert hx using 1; funext i; classical simp [arithmeticActionEqSum, matrixInProof_76]
  · convert (A j').1.zero_mem using 1; funext i; simp [arithmeticActionEqSum, matrixInProof_76, hj]
theorem matrixLeUniv (U : ι → M.Sub Unit) (j : ι) : (U j).map (matrixInProof_76 R fun _ => j).transpose ≤
    Finset.univ.inf fun j' => (U j').comap (matrixInProof_76 R fun _ => j') := by
  rw [xMembership_4]; intro y hy
  obtain ⟨x, hx, rfl⟩ := specIffTop.1 hy
  rw [infIff]; intro j' _
  rw [comapSubmoduleIff_4]
  by_cases hj : j' = j
  · subst hj; convert hx using 1; funext u; simp [arithmeticActionEqSum, matrixInProof_76]
  · convert (U j').1.zero_mem using 1; funext u; simp [arithmeticActionEqSum, matrixInProof_76, hj]
end SubmoduleSystem.Sub

end ArithmeticProofFramework
