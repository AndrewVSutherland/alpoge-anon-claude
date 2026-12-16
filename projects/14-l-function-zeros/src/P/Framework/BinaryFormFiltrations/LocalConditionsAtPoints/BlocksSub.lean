module
public import P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.AppSub

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
namespace SubVecMulTheory
open RadialMetricAction IsCompleteCAT0 BinaryForms SubmoduleSystem.Sub FiniteMassSubmoduleSystem
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {ι κ ι' κ' : Type} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ']

def subInProof_50 (A : M.Sub ι) : ℝ := rank (⊤ : M.Sub ι) - rank A

theorem subLeSubLeftMonotoneLe {A B : M.Sub ι} (h : A ≤ B) : subInProof_50 B ≤ subInProof_50 A :=
  sub_le_sub_left (FiniteMassSubmoduleSystem.strictMono_rank.monotone h) _

theorem comapSubmoduleSub_2 (t : Matrix κ ι K) (B : M.Sub κ) :
    subInProof_50 (M := M) (B.comap t) = subInProof_50 B - subInProof_50 (M := M) (map t ⊤ ⊔ B) := by
  have h := congrArg ENNReal.toReal (M.rel_map t ⊤ B)
  rw [FiniteMassSubmoduleSystem.relIdentity_4, FiniteMassSubmoduleSystem.relIdentity_4] at h
  simp only [RealValuedLattice.rel, subCardEq, inf_of_le_right (le_sup_right : B ≤ map t ⊤ ⊔ B), top_inf_eq] at h
  simp only [subInProof_50]
  linarith

private theorem subMonotoneLe (J : Matrix κ' κ K) (gEqInl : map J (⊤ : M.Sub κ) = ⊤) (C : M.Sub κ) :
    subInProof_50 (C.map J) ≤ subInProof_50 C := by
  have h1 := FiniteMassSubmoduleSystem.rank_eq_rank_map_add_rank_inf_ker J (⊤ : M.Sub κ)
  have h2 := FiniteMassSubmoduleSystem.rank_eq_rank_map_add_rank_inf_ker J C
  have h3 := FiniteMassSubmoduleSystem.strictMono_rank.monotone (inf_le_inf_right (SubmoduleSystem.Sub.comap J (⊥ : M.Sub κ')) (le_top (a := C)))
  rw [gEqInl] at h1
  simp only [subInProof_50]
  linarith

theorem comapSubmoduleSubmoduleSystem {t : Matrix κ ι K} {t' : Matrix κ' ι' K} {J : Matrix κ' κ K} {B : M.Sub κ} {B' : M.Sub κ'}
    (gEqInl : map J (⊤ : M.Sub κ) = ⊤) (ht : map J (map t (⊤ : M.Sub ι)) ≤ map t' ⊤) (hB : B.map J ≤ B') :
    subInProof_50 B' - subInProof_50 (M := M) (B'.comap t') ≤ subInProof_50 B - subInProof_50 (M := M) (B.comap t) := by
  have hC : map J (map t ⊤ ⊔ B) ≤ map t' ⊤ ⊔ B' := by
    rw [SubmoduleSystem.Sub.subDirectSumSubmodules]
    exact sup_le_sup ht hB
  have := (subLeSubLeftMonotoneLe hC).trans (subMonotoneLe J gEqInl _)
  rw [comapSubmoduleSub_2 t B, comapSubmoduleSub_2 t' B']
  linarith

section Blocks
variable {J : Type} [Fintype J] {τ : J → Type} [∀ j, Fintype (τ j)] {f : ∀ j, τ j → ι}

theorem sumIdentity_135 (hf : Function.Bijective fun p : Σ j, τ j => f p.1 p.2) (A : ∀ j, M.Sub (τ j)) :
    subInProof_50 (ComapEqTruncTheory.subInProof_55 f A) = ∑ j, subInProof_50 (A j) := by
  have htop : ComapEqTruncTheory.subInProof_55 f (fun j => (⊤ : M.Sub (τ j))) = ⊤ := by
    simp only [ComapEqTruncTheory.subInProof_55, SubmoduleSystem.Sub.subEqTop_2, iInf_top]
  have h := ComapEqTruncTheory.sumIdentity_34 hf fun j => (⊤ : M.Sub (τ j))
  rw [htop] at h
  simp only [subInProof_50, Finset.sum_sub_distrib, h, ComapEqTruncTheory.sumIdentity_34 hf A]

theorem submoduleSystemSub_28 (A : J → M.Sub ι) : subInProof_50 (M := M) (SubmoduleSystem.Sub.pi A) = ∑ j, subInProof_50 (A j) := by
  simp only [subInProof_50, FiniteMassSubmoduleSystem.submoduleSystemEqSum, Finset.sum_sub_distrib, FiniteMassSubmoduleSystem.rank_top_eq_card_mul_mass, Fintype.card_prod, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  push_cast
  ring
end Blocks

theorem sumBound_66 {L X V τ : Type} [Fintype L] [Fintype X] [Fintype V] [Fintype τ] [DecidableEq X] [DecidableEq τ]
    (E : L → M.Sub ι) (ℓ : X → V → L) (hℓ : ∀ x, Function.Injective (ℓ x)) (J : X → Matrix τ ι K)
    (S : X → Matrix ι τ K) (hS : ∀ x y, J x * S y = if x = y then 1 else 0) (B : X → V → M.Sub τ)
    (hB : ∀ x v, (E (ℓ x v)).map (J x) ≤ B x v) :
    ∑ x, (∑ v, subInProof_50 (B x v) - subInProof_50 (⨅ v, B x v)) ≤ ∑ l, subInProof_50 (E l) - subInProof_50 (⨅ l, E l) := by
  classical
  let J' : Matrix ((τ × V) × X) (ι × L) K :=
    Matrix.of fun q p => if p.2 = ℓ q.2 q.1.2 then J q.2 q.1.1 p.1 else 0
  let S' : Matrix (ι × L) ((τ × V) × X) K :=
    Matrix.of fun p q => if p.2 = ℓ q.2 q.1.2 then S q.2 p.1 q.1.1 else 0
  have hJ' : ∀ z s v x,
      arithmeticAction M.W J' z ((s, v), x) = arithmeticAction M.W (J x) (fun i => z (i, ℓ x v)) s := by
    intro z s v x
    simp only [arithmeticActionEqSum, J', Matrix.of_apply, Fintype.sum_prod_type, ite_smul, zero_smul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
  have hJSubsetIci : J' * S' = 1 := by
    ext ⟨⟨s, v⟩, x⟩ ⟨⟨s', v'⟩, x'⟩
    simp only [J', S', Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type, ite_mul, mul_ite, zero_mul,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
    rw [← Matrix.mul_apply, hS, Matrix.one_apply]
    by_cases hx : x = x'
    · subst hx
      simp only [ite_true, (hℓ x).eq_iff, Matrix.one_apply, Prod.mk.injEq, and_true]
      split_ifs <;> simp_all
    · simp [hx]
  have gEqInl : map J' (⊤ : M.Sub (ι × L)) = ⊤ :=
    top_unique (SubmoduleSystem.Sub.iffIffConst.2 fun y _ => ⟨arithmeticAction M.W S' y, trivial, by rw [arithmeticActionIdentity_4, hJSubsetIci, arithmeticActionEqEval]⟩)
  have ht : map J' (map (selImpl K Prod.fst) (⊤ : M.Sub ι)) ≤ map (selImpl K fun q : (τ × V) × X => (q.1.1, q.2)) ⊤ := by
    rintro _ ⟨_, ⟨w, -, rfl⟩, rfl⟩
    refine ⟨fun p => arithmeticAction M.W (J p.2) w p.1, trivial, funext fun ⟨⟨s, v⟩, x⟩ => ?_⟩
    simp only [arithmeticActionIdentity_7, hJ', Function.comp_apply]
  have hB' : (SubmoduleSystem.Sub.pi E).map J' ≤ SubmoduleSystem.Sub.pi fun x => SubmoduleSystem.Sub.pi (B x) := by
    rintro _ ⟨z, hz, rfl⟩
    refine SubmoduleSystem.Sub.submoduleSystemIff.2 fun x => SubmoduleSystem.Sub.submoduleSystemIff.2 fun v => ?_
    have := SubmoduleSystem.Sub.iffIffConst.1 (hB x v) ⟨_, SubmoduleSystem.Sub.submoduleSystemIff.1 hz (ℓ x v), rfl⟩
    simpa only [hJ'] using this
  have h1 : (SubmoduleSystem.Sub.pi E).comap (selImpl K Prod.fst) = ⨅ l, E l := SubmoduleSystem.Sub.ext fun z => by
    simp only [SubmoduleSystem.Sub.comapSubmoduleIff_2, SubmoduleSystem.Sub.submoduleSystemIff, ComapEqTruncTheory.iffKeyInf, Function.comp_apply]
  have h2 : (SubmoduleSystem.Sub.pi fun x => SubmoduleSystem.Sub.pi (B x)).comap (selImpl K fun q : (τ × V) × X => (q.1.1, q.2)) =
      SubmoduleSystem.Sub.pi fun x => ⨅ v, B x v := SubmoduleSystem.Sub.ext fun z => by
    simp only [SubmoduleSystem.Sub.comapSubmoduleIff_2, SubmoduleSystem.Sub.submoduleSystemIff, ComapEqTruncTheory.iffKeyInf, Function.comp_apply]
  have key := comapSubmoduleSubmoduleSystem gEqInl ht hB'
  rw [h1, h2] at key
  simp only [submoduleSystemSub_28] at key
  rw [Finset.sum_sub_distrib]
  linarith

end SubVecMulTheory
end ArithmeticProofFramework.ResidueGeometry
