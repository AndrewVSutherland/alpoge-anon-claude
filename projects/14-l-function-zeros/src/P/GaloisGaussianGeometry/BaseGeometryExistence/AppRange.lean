module

public import P.Framework.SubmoduleSystems.FiniteMassSystems.BaseChange
public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.Matrix
public import P.Framework.GaussianModels.StepRankIntegrals.ArithmeticGaussianGeometry

@[expose] public section

noncomputable section
namespace ArithmeticProofFramework
open BasisTensorProductTheory

universe u

theorem FiniteMassSubmoduleSystem.BaseChange.appRange (P : Nat.Primes) [Fact P.1.Prime] {M : FiniteMassSubmoduleSystem.{u} (ZMod P.1)} {N : FiniteMassSubmoduleSystem.{u} (AlgebraicClosureZMod P)}
    (B : FiniteMassSubmoduleSystem.BaseChange M N) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι (AlgebraicClosureZMod P)) (A : M.Sub ι) :
    FiniteMassSubmoduleSystem.rank (M := N) ((B.app ι A).map (t.map (· ^ P.1))) = FiniteMassSubmoduleSystem.rank (M := N) ((B.app ι A).map t) := by
  classical
  let S : Set (AlgebraicClosureZMod P) := Set.range fun q : κ × ι => t q.1 q.2
  let F : IntermediateField (ZMod P.1) (AlgebraicClosureZMod P) := IntermediateField.adjoin (ZMod P.1) S
  have : FiniteDimensional (ZMod P.1) F :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  let b := Module.finBasis (ZMod P.1) F
  let tFImpl : Matrix κ ι F := fun k i => ⟨t k i, IntermediateField.subset_adjoin _ _ ⟨(k, i), rfl⟩⟩
  have : CharP (AlgebraicClosureZMod P) P.1 := charP_of_injective_algebraMap (algebraMap (ZMod P.1) (AlgebraicClosureZMod P)).injective P.1
  have : CharP F P.1 := charP_of_injective_algebraMap (algebraMap (ZMod P.1) F).injective P.1
  let σ : F →ₐ[ZMod P.1] F :=
    { frobenius F P.1 with
      commutes' := fun c => by
        change (algebraMap (ZMod P.1) F c) ^ P.1 = algebraMap (ZMod P.1) F c
        rw [← map_pow, ZMod.pow_card] }
  have h1 : tFImpl.map F.val = t := by ext k i; rfl
  have h2 : (tFImpl.map σ).map F.val = t.map (· ^ P.1) := by
    ext k i
    change ((σ (tFImpl k i) : F) : AlgebraicClosureZMod P) = t k i ^ P.1
    change (((tFImpl k i) ^ P.1 : F) : AlgebraicClosureZMod P) = t k i ^ P.1
    rfl
  have r1 := B.reg F b tFImpl A
  have r2 := B.reg F b (tFImpl.map σ) A
  have mapDomainEqDegree := cardInProof_43 (M := M) σ b b tFImpl A
  rw [h1] at r1
  rw [h2] at r2
  change _ = FiniteMassSubmoduleSystem.rank (M := M) ((SubmoduleSystem.Sub.pi fun _ => A).map (matrixInProof_179 b tFImpl)) at r1
  change _ = FiniteMassSubmoduleSystem.rank (M := M) ((SubmoduleSystem.Sub.pi fun _ => A).map (matrixInProof_179 b (tFImpl.map σ))) at r2
  have pos : (0 : ℝ) < Fintype.card (Fin (Module.finrank (ZMod P.1) F)) := by
    rw [Fintype.card_fin]
    exact_mod_cast Module.finrank_pos
  refine mul_left_cancel₀ pos.ne' ?_
  rw [r1, r2]
  exact mul_left_cancel₀ pos.ne' mapDomainEqDegree

end ArithmeticProofFramework
