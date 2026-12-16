module

public import P.GaloisGaussianGeometry.RelativeSizeBounds.FoundationsLemmas2

@[expose] public section

open scoped ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
universe u

theorem arithmeticActionIdentity_46 {R : Type} [CommRing R] {W : Type u} [AddCommGroup W] [Module R W]
    {ι κ J : Type} [Fintype ι] [Fintype J] [DecidableEq J] (t : J → Matrix κ ι R) (x : ι × J → W)
    (j : J) :
    (fun k => arithmeticAction W (Matrix.blockDiagonal t) x (k, j)) = arithmeticAction W (t j) fun i => x (i, j) := by
  funext k; simp [arithmeticActionEqSum, Matrix.blockDiagonal_apply, Fintype.sum_prod_type]

namespace SubmoduleSystem.Sub
variable {R : Type} [CommRing R] {M : SubmoduleSystem.{u} R} {ι κ J : Type} [Fintype ι] [Fintype κ] [Fintype J]

theorem productSubmodulesIdentity_3 [DecidableEq J] (t : J → Matrix κ ι R) (A : J → M.Sub ι) :
    (pi A).map (Matrix.blockDiagonal t) = pi fun j => (A j).map (t j) := by
  refine Sub.ext fun x => ⟨fun hx => ?_, fun h => ?_⟩
  · obtain ⟨y, hy, rfl⟩ := specIffTop.1 hx
    exact submoduleSystemIff.2 fun j => specIffTop.2 ⟨_, submoduleSystemIff.1 hy j, (arithmeticActionIdentity_46 t y j).symm⟩
  choose y hy e using submoduleSystemIff.1 h
  exact specIffTop.2 ⟨fun p => y p.2 p.1, submoduleSystemIff.2 hy,
    funext fun p => (congrFun (arithmeticActionIdentity_46 t _ p.2) p.1).trans (congrFun (e p.2) p.1)⟩

theorem productSubmodulesIdentity_2 [DecidableEq J] (t : J → Matrix κ ι R) (B : J → M.Sub κ) :
    (pi B).comap (Matrix.blockDiagonal t) = pi fun j => (B j).comap (t j) :=
  Sub.ext fun x => by simp only [submoduleSystemIffArithmeticAction, submoduleSystemIff, arithmeticActionIdentity_46]

omit [Fintype κ] in
theorem arithmeticActionMembership {t : Matrix κ ι R} {x : ι → M.W} {U : ι → M.Sub Unit} {V : M.Sub Unit} (k : κ)
    (hx : ∀ i, (fun _ : Unit => x i) ∈ (U i).1)
    (h : ∀ i, (U i).map (t k i • (1 : Matrix Unit Unit R)) ≤ V) :
    (fun _ : Unit => arithmeticAction M.W t x k) ∈ V.1 := by
  convert V.1.sum_mem (t := Finset.univ) fun i _ => h i (specIffTop.2 ⟨_, hx i, rfl⟩) using 1
  funext; simp [arithmeticActionEqSum, Finset.sum_apply]

end SubmoduleSystem.Sub

namespace MeasuredSubmoduleSystem
variable {R : Type} [CommRing R] (M : MeasuredSubmoduleSystem.{u} R) {ι J : Type} [Fintype ι] [Fintype J]
open SubmoduleSystem SubmoduleSystem.Sub

theorem relBound_50 (U : M.toSubmoduleSystem.Sub Unit) (V : J → M.toSubmoduleSystem.Sub Unit) {X : M.toSubmoduleSystem.Sub J}
    (h : ∀ x ∈ X.1, ∀ j, (fun _ : Unit => x j) ∈ (V j).1) :
    ∑ j, M.rel U (V j) ≤ M.rel (U.pow J) X := by
  classical
  let C (j : J) := (V j).comap (selImpl R fun _ : Unit => j)
  let Y (s : Finset J) := U.pow J ⊓ s.inf C
  have key (s : Finset J) : ∑ j ∈ s, M.rel U (V j) ≤ M.rel (U.pow J) (Y s) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      have hU : U ≤ (Y s).map (selImpl R fun _ => a) := Sub.iffIffConst.2 fun u hu => specIffTop.2
        ⟨Pi.single a (u ()), by
          simp only [Y, subMatrixEq, infIdentity, Finset.inf_eq_iInf, Submodule.mem_inf,
            Submodule.mem_iInf]
          refine ⟨aevalMemSubmodule_3.2 fun i => ?_, fun j hj => comapSubmoduleIff_2.2 ?_⟩ <;>
            simp only [Pi.single_apply, Function.comp_def] <;> split_ifs with e
          exacts [hu, U.1.zero_mem, absurd (e ▸ hj) ha, (V j).1.zero_mem], by ext; simp⟩
      rw [Finset.sum_insert ha,
        show Y (insert a s) = Y s ⊓ C a by simp only [Y, Finset.inf_insert]; ac_rfl,
        M.rel_add inf_le_left inf_le_left, M.rel_inf (Y s), add_comm]
      exact add_le_add ih ((M.relBound_3 hU _).trans_eq (M.relIdentity_6 _ _ _))
  exact (key _).trans <| (M.relBound _ <| le_inf inf_le_left <| Finset.le_inf fun j _ =>
    inf_le_right.trans <| Sub.iffIffConst.2 fun x hx => comapSubmoduleIff_2.2 (h x hx j)).trans_eq
    (M.rel_inf _ _)

end MeasuredSubmoduleSystem

end ArithmeticProofFramework
