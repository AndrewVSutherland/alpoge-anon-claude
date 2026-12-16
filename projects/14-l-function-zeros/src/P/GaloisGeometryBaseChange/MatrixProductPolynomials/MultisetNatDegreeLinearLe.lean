module
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.SaturatedHull
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.TruncComapEq
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.IsUnitGtElim
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.WithBotHomogenize
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.SupportMonomialEq
public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.RelLeENNReal

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.BinaryForms ArithmeticProofFramework.BinaryForms.ComapEqTruncTheory ArithmeticProofFramework.BinaryForms.DetFinTwoValSuccTheory ArithmeticProofFramework.BinaryForms.ValInjValAddNatTheory

variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {k : ℕ} (D : BinaryForms.Data M k)

def matrixMatrixProd (m : Multiset (Fin k)) : K[X] := (m.map fun v => rowPolynomial (D.g v) 0).prod

def multisetInProof : Multiset (Fin k) := Finset.univ.val.bind fun v => Multiset.replicate (2 * D.R v) v

def subInProof_77 (e : ℕ) (m : Multiset (Fin k)) (N : ℕ) : M.Sub (Fin N) :=
  (D.generatedSections e (N + Multiset.card m)).comap (polyMulMatrix (matrixMatrixProd D m) N (N + Multiset.card m))

theorem natDegreeLeMultiset (m : Multiset (Fin k)) : (matrixMatrixProd D m).natDegree ≤ Multiset.card m := by
  induction m using Multiset.induction_on with
  | empty => simp [matrixMatrixProd]
  | cons v m ih =>
    simp only [matrixMatrixProd, Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons] at ih ⊢
    exact (natDegree_mul_le).trans (by have := natDegreeLeOne_2 (D.g v) 0; omega)

theorem multisetMapZeroEq (e : ℕ) : subInProof_77 D e 0 e = D.sections e := by
  simp only [subInProof_77, matrixMatrixProd, Multiset.map_zero, Multiset.prod_zero, Multiset.card_zero, Nat.add_zero,
    oneIdentity_11, D.aIdentityFamEq]
  exact SubmoduleSystem.Sub.comapIffValuation_4 _

theorem multisetIdentity {e : ℕ} (he : e ≤ 2 * D.sumR + 1) : subInProof_77 D e (multisetInProof D) e = D.saturatedHullFamily e e := by
  have hcard : Multiset.card (multisetInProof D) = 2 * D.sumR := by
    rw [multisetInProof, Multiset.card_bind, BinaryForms.Data.sumR, Finset.mul_sum]
    show (Finset.univ.val.map fun v => Multiset.card (Multiset.replicate (2 * D.R v) v)).sum = ∑ v, 2 * D.R v
    simp only [Multiset.card_replicate]
    rfl
  have hprodImpl : matrixMatrixProd D (multisetInProof D) = D.vanishingPoly := by
    simp [matrixMatrixProd, multisetInProof, Multiset.map_bind, Multiset.prod_bind, BinaryForms.Data.vanishingPoly,
      Finset.prod_eq_multiset_prod]
  simp only [subInProof_77, hprodImpl, BinaryForms.Data.saturatedHullFamily, min_eq_left he]
  rw [hcard]

theorem matrixLeAdd_7 {e e' : ℕ} (he : e ≤ e') (α β : K) :
    (D.generatedSections e e').map (linearMulMatrix α β e') ≤ D.generatedSections e (e' + 1) := by
  rw [SubmoduleSystem.Sub.comapSubmoduleIff_3, BinaryForms.Data.generatedSections, BinaryForms.Data.generatedSections]
  refine iSup_le fun i => ?_
  have hi := i.isLt
  rw [← SubmoduleSystem.Sub.comapSubmoduleIff_3, SubmoduleSystem.Sub.hIdentity, matrixIdentity_30,
    eIdentity_2 _ (by rw [natDegree_X_pow]; omega)]
  have hsplit : (C α * X + C β) * X ^ (i : ℕ) = C α * X ^ ((i : ℕ) + 1) + C β * X ^ (i : ℕ) := by ring
  rw [hsplit, addIdentity_326, mulIdentity_392, mulIdentity_392]
  refine (PadicValIntPureTheory.addBound_21 _ _ _).trans (sup_le ?_ ?_)
  · exact (SubmoduleSystem.Sub.matrixLeS _ _ _).trans
      (le_iSup_of_le (⟨(i : ℕ) + 1, by omega⟩ : Fin (e' + 1 - e + 1)) le_rfl)
  · exact (SubmoduleSystem.Sub.matrixLeS _ _ _).trans
      (le_iSup_of_le (⟨(i : ℕ), by omega⟩ : Fin (e' + 1 - e + 1)) le_rfl)

theorem matrixIdentity_1117 (F : K[X]) {N j : ℕ} (hF : F.natDegree ≤ j) (α β : K) :
    polyMulMatrix F (N + 1) (N + j + 1) * linearMulMatrix α β N = linearMulMatrix α β (N + j) * polyMulMatrix F N (N + j) := by
  have h1 := natDegree_linear_le (a := α) (b := β)
  rw [matrixIdentity_30, matrixIdentity_30, eIdentity_2 _ (by omega), eIdentity_2 _ (by omega), mul_comm F]

theorem comapSubmoduleIdentity_46 (e : ℕ) (v : Fin k) (m : Multiset (Fin k)) (N : ℕ) :
    subInProof_77 D e (v ::ₘ m) N = (subInProof_77 D e m (N + 1)).comap (linearMulMatrix (D.g v 0 0) (D.g v 0 1) N) := by
  have h1 := natDegree_linear_le (a := D.g v 0 0) (b := D.g v 0 1)
  have aevalEqEvalEval : rowPolynomial (D.g v) 0 * (m.map fun w => rowPolynomial (D.g w) 0).prod =
      (m.map fun w => rowPolynomial (D.g w) 0).prod * (C (D.g v 0 0) * X + C (D.g v 0 1)) := by
    rw [mul_comm]; rfl
  simp only [subInProof_77, matrixMatrixProd, Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
  rw [SubmoduleSystem.Sub.comapEqV, matrixIdentity_30, eIdentity_2 _ (by omega), aevalEqEvalEval, Multiset.card_cons,
    show N + (Multiset.card m + 1) = N + 1 + Multiset.card m by omega]

theorem matrixLeAdd {e N : ℕ} {m : Multiset (Fin k)} (he : e ≤ N + Multiset.card m) (α β : K) :
    (subInProof_77 D e m N).map (linearMulMatrix α β N) ≤ subInProof_77 D e m (N + 1) := by
  rw [SubmoduleSystem.Sub.comapSubmoduleIff_3, subInProof_77, subInProof_77, SubmoduleSystem.Sub.comapEqV,
    show N + 1 + Multiset.card m = N + Multiset.card m + 1 by omega,
    matrixIdentity_1117 _ (natDegreeLeMultiset D m), ← SubmoduleSystem.Sub.comapEqV]
  exact SubmoduleSystem.Sub.monotoneSetoid _ (SubmoduleSystem.Sub.comapSubmoduleIff_3.1 (matrixLeAdd_7 D he α β))

theorem submoduleSystemSubLe_2 {e N : ℕ} {m : Multiset (Fin k)} (he : e ≤ N + Multiset.card m) (v : Fin k) :
    subInProof_77 D e m N ≤ subInProof_77 D e (v ::ₘ m) N := by
  rw [comapSubmoduleIdentity_46, ← SubmoduleSystem.Sub.comapSubmoduleIff_3]
  exact matrixLeAdd D he _ _

variable [Infinite K]

theorem comapSubmoduleIdentity_96 {α β : K} (h : D.subalgebraMvPolynomial (β, -α)) {e e' : ℕ} (he : e ≤ e') :
    (D.generatedSections e (e' + 1)).comap (linearMulMatrix α β e') = D.generatedSections e e' := by
  have hab : (α, β) ≠ 0 := by
    rintro h0
    have hα : α = 0 := congrArg Prod.fst h0
    have hβ : β = 0 := congrArg Prod.snd h0
    exact h.1 (by simp [hα, hβ])
  have hq : C α * X + C β ≠ 0 := by
    intro h0
    apply hab
    have h1 := congrArg (fun f => f.coeff 1) h0
    have h0Impl := congrArg (fun f => f.coeff 0) h0
    simp at h1 h0Impl
    simp [h1, h0Impl]
  refine le_antisymm ?_ (SubmoduleSystem.Sub.comapSubmoduleIff_3.1 (matrixLeAdd_7 D he α β))
  have hC : (D.generatedSections e (e' + 1)).comap (linearMulMatrix α β e') ≤ D.sections e' := by
    rw [← D.comapSubmoduleIdentity_5 h e']
    exact SubmoduleSystem.Sub.monotoneSetoid _ (D.famLe (by omega))
  have hmapImpl : ((D.generatedSections e (e' + 1)).comap (linearMulMatrix α β e')).map (linearMulMatrix α β e') ≤
      (D.generatedSections e e').map (linearMulMatrix α β e') := by
    rw [← D.addIdentity_271 hab he]
    exact le_inf (SubmoduleSystem.Sub.comapSubmoduleLeB _ _) (SubmoduleSystem.Sub.monoIdentity _ hC)
  have hinj : SubmoduleSystem.Sub.comap (M := M.toSubmoduleSystem) (linearMulMatrix α β e') ⊥ = ⊥ := by
    rw [matrixIdentity_30]
    exact submoduleSystemSub_5 hq e' 1 natDegree_linear_le
  calc (D.generatedSections e (e' + 1)).comap (linearMulMatrix α β e')
      ≤ ((D.generatedSections e e').map (linearMulMatrix α β e')).comap (linearMulMatrix α β e') := SubmoduleSystem.Sub.comapSubmoduleIff_3.1 hmapImpl
    _ = D.generatedSections e e' := by rw [SubmoduleSystem.Sub.algebraMapEqI, hinj, sup_bot_eq]

theorem comapSubmoduleIdentity_25 {α β : K} (h : D.subalgebraMvPolynomial (β, -α)) {e N : ℕ} {m : Multiset (Fin k)}
    (he : e ≤ N + Multiset.card m) :
    (subInProof_77 D e m (N + 1)).comap (linearMulMatrix α β N) = subInProof_77 D e m N := by
  rw [subInProof_77, subInProof_77, SubmoduleSystem.Sub.comapEqV,
    show N + 1 + Multiset.card m = N + Multiset.card m + 1 by omega,
    matrixIdentity_1117 _ (natDegreeLeMultiset D m), ← SubmoduleSystem.Sub.comapEqV, comapSubmoduleIdentity_96 D h he]

end ZeroFreeHalfPlane
