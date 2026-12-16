module
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.TruncComapEq
public import P.Framework.ArakelovDegreeBounds.MapDegreeDefects.Matrix

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework
namespace BinaryForms
namespace ValCastSuccValSuccTheory
open SubmoduleSystem.Sub FiniteMassSubmoduleSystem ComapEqTruncTheory
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

section Directed
variable {ι κ J : Type} [Fintype ι] [Fintype κ] [Nonempty J]

theorem comapSubmoduleIdentity_71 (t : Matrix κ ι K) {A : J → M.Sub κ} (h : Directed (· ≤ ·) A) :
    comap t (⨆ j, A j : M.Sub κ) = (⨆ j, (A j).comap t : M.Sub ι) := by
  refine CompleteRankLattice.monotoneDirectedEq (f := fun B : M.Sub κ => (B.comap t : M.Sub ι))
    (fun _ _ hxy => SubmoduleSystem.Sub.monotoneSetoid t hxy) (C := 1) (fun x y hxy => ?_) h
  have h₁ := ENNReal.toReal_mono (FiniteMassSubmoduleSystem.relDistinct x y) (M.relBound_8 t x y)
  rw [FiniteMassSubmoduleSystem.relIdentity_4, FiniteMassSubmoduleSystem.relIdentity_4] at h₁
  simp only [RealValuedLattice.rel, inf_eq_right.2 hxy, inf_eq_right.2 (SubmoduleSystem.Sub.monotoneSetoid t hxy)] at h₁
  linarith

theorem subLeC {A : J → M.Sub ι} (h : Directed (· ≤ ·) A) {c : ℝ} (hc : ∀ j, rank (A j) ≤ c) :
    rank (⨆ j, A j : M.Sub ι) ≤ c :=
  (CompleteRankLattice.isLUBGt h).2 (Set.forall_mem_range.2 hc)
end Directed

inductive ConsDirectedCases : K[X] → ℕ → Prop
  | one : ConsDirectedCases 1 0
  | cons {α β : K} (h : (α, β) ≠ 0) {q : K[X]} {m : ℕ} : ConsDirectedCases q m → ConsDirectedCases ((C α * X + C β) * q) (m + 1)

theorem ConsDirectedCases.minpolyBound {q : K[X]} {m : ℕ} (h : ConsDirectedCases q m) : q.natDegree ≤ m := by
  induction h with
  | one => simp
  | @cons α β _ q m _ ih => exact natDegree_mul_le.trans (by have := natDegreeLeOne α β; omega)

theorem ConsDirectedCases.mul {q q' : K[X]} {m m' : ℕ} (h : ConsDirectedCases q m) (h' : ConsDirectedCases q' m') : ConsDirectedCases (q * q') (m' + m) := by
  induction h with
  | one => simpa using h'
  | cons h₀ _ ih => rw [mul_assoc, ← Nat.add_assoc]; exact ih.cons h₀

theorem succProdUnivSucc {m : ℕ} (l : Fin m → K × K) (hl : ∀ i, l i ≠ 0) :
    ConsDirectedCases (∏ i, (C (l i).1 * X + C (l i).2)) m := by
  induction m with
  | zero => simpa using (ConsDirectedCases.one : ConsDirectedCases (1 : K[X]) 0)
  | succ m ih => rw [Fin.prod_univ_succ]; exact ConsDirectedCases.cons (hl 0) (ih _ fun i => hl i.succ)

theorem ConsDirectedCases.prodIdentity_13 {q : K[X]} {m : ℕ} (h : ConsDirectedCases q m) :
    ∃ l : Fin m → K × K, (∀ i, l i ≠ 0) ∧ q = ∏ i, (C (l i).1 * X + C (l i).2) := by
  induction h with
  | one => exact ⟨Fin.elim0, fun i => i.elim0, by simp⟩
  | @cons α β h₀ q m _ ih =>
    obtain ⟨l, hl, rfl⟩ := ih
    exact ⟨Fin.cons (α, β) l, fun i => Fin.cases h₀ hl i, by simp [Fin.prod_univ_succ]⟩

section CompatPerfectRingTheory_2
variable {a : GradedFamily M}

abbrev directedInProof (K : Type) [Field K] := {x : K[X] × ℕ // ConsDirectedCases x.1 x.2}

instance : Nonempty (directedInProof K) := ⟨⟨(1, 0), ConsDirectedCases.one⟩⟩

def rootIff_2 (a : GradedFamily M) (e : ℕ) (x : directedInProof K) : M.Sub (Fin e) := (a (e + x.1.2)).comap (polyMulMatrix x.1.1 e (e + x.1.2))

theorem rootIffIdentity (a : GradedFamily M) (e : ℕ) : a.famInProof_9 e = ⨆ x, rootIff_2 a e x := by
  dsimp only [GradedFamily.famInProof_9]
  refine le_antisymm (iSup_le fun m => iSup_le fun l => iSup_le fun hl => ?_) (iSup_le ?_)
  · exact le_iSup (rootIff_2 a e) ⟨(_, m), succProdUnivSucc l hl⟩
  · rintro ⟨⟨q, m⟩, hq⟩
    obtain ⟨l, hl, rfl⟩ := ConsDirectedCases.prodIdentity_13 (q := q) (m := m) hq
    exact le_iSup_of_le m (le_iSup_of_le l (le_iSup_of_le hl le_rfl))

theorem comapSubmoduleBound_2 {q : K[X]} {m e e' : ℕ} (h : ConsDirectedCases q m) (he : e' = e + m) :
    (a e').comap (polyMulMatrix q e e') ≤ a.famInProof_9 e := by
  subst he
  rw [rootIffIdentity]
  exact le_iSup (rootIff_2 a e) ⟨(q, m), h⟩

theorem famBound_2 (a : GradedFamily M) (e : ℕ) : a e ≤ a.famInProof_9 e := by
  have h := comapSubmoduleBound_2 (a := a) (ConsDirectedCases.one (K := K)) (Nat.add_zero e).symm
  rwa [oneIdentity_11, SubmoduleSystem.Sub.comapIffValuation_4] at h

theorem comapSubmoduleLeE (h : a.FamIsSaturatedCondition) {q q' : K[X]} {e e' e'' : ℕ} (hq : q.natDegree + e ≤ e')
    (hq' : q'.natDegree + e' ≤ e'') : (a e').comap (polyMulMatrix q e e') ≤ (a e'').comap (polyMulMatrix (q' * q) e e'') := by
  rw [← eIdentity_2 q' hq e'', ← SubmoduleSystem.Sub.comapEqV]
  exact SubmoduleSystem.Sub.monotoneSetoid _ (SubmoduleSystem.Sub.comapSubmoduleIff.1 (eqZeroOrPosSubsingletonLe h fun j hj => by omega))

theorem directedLeRootIff (h : a.FamIsSaturatedCondition) (e : ℕ) : Directed (· ≤ ·) (rootIff_2 a e) := by
  rintro ⟨⟨q, m⟩, hq⟩ ⟨⟨q', m'⟩, hq'⟩
  have : q.natDegree ≤ m := hq.minpolyBound
  have : q'.natDegree ≤ m' := hq'.minpolyBound
  refine ⟨⟨(q' * q, m + m'), hq'.mul hq⟩, ?_, ?_⟩ <;> dsimp only [rootIff_2]
  · exact comapSubmoduleLeE h (by omega) (by omega)
  · simp only [mul_comm q' q]
    exact comapSubmoduleLeE h (by omega) (by omega)

theorem isSaturated_5 (h : a.FamIsSaturatedCondition) : a.famInProof_9.IsSaturated := by
  intro α β e h₀
  have hle : (C α * X + C β).natDegree + e ≤ e + 1 := by have := natDegreeLeOne α β; omega
  refine le_antisymm ?_ ?_
  · rw [rootIffIdentity a (e + 1), comapSubmoduleIdentity_71 _ (directedLeRootIff h (e + 1))]
    refine iSup_le fun ⟨⟨q, m⟩, hq⟩ => ?_
    dsimp only [rootIff_2]
    rw [SubmoduleSystem.Sub.comapEqV, matrixIdentity_30, eIdentity_2 (e := e) (e' := e + 1) q hle (e + 1 + m), mul_comm q]
    exact comapSubmoduleBound_2 (hq.cons h₀) (by omega)
  · rw [rootIffIdentity a e]
    refine iSup_le fun ⟨⟨q, m⟩, hq⟩ => ?_
    have := hq.minpolyBound
    dsimp only [rootIff_2] at *
    refine le_trans ?_ (SubmoduleSystem.Sub.monotoneSetoid (linearMulMatrix α β e) (comapSubmoduleBound_2 (e := e + 1) hq rfl))
    rw [SubmoduleSystem.Sub.comapEqV, matrixIdentity_30, eIdentity_2 (e := e) (e' := e + 1) q hle (e + 1 + m), mul_comm q]
    exact comapSubmoduleLeE h (e' := e + m) (by omega) (by omega)

end CompatPerfectRingTheory_2

theorem univSub {J : Type} [Fintype J] (S : M.Sub Unit) : (piSubspace fun _ : J => S) = S.pow J :=
  SubmoduleSystem.Sub.ext fun x => (iffEquivIdentity _ x).trans SubmoduleSystem.Sub.aevalMemSubmodule_3.symm

private theorem isCoprimeInProof_14 {α β : K} (h : (α, β) ≠ 0) : IsCoprime α β := by
  by_cases hα : α = 0
  · have hβ : β ≠ 0 := fun hβ => h (by rw [hα, hβ]; rfl)
    exact ⟨0, β⁻¹, by simp [hβ]⟩
  · exact ⟨α⁻¹, 0, by simp [hα]⟩

theorem famGt_2 (S : M.Sub Unit) : GradedFamily.IsSaturated fun e => piSubspace fun _ : Fin e => S := by
  intro α β e h₀
  show (piSubspace fun _ : Fin (e + 1) => S).comap (linearMulMatrix α β e) = piSubspace fun _ : Fin e => S
  rw [univSub, univSub]
  obtain ⟨s, hs⟩ := matrixEqOne_15 (isCoprimeInProof_14 h₀) e
  refine le_antisymm ?_ (SubmoduleSystem.Sub.comapSubmoduleIff.1 (SubmoduleSystem.Sub.arithmeticActionSumMemLe _ S))
  calc _ = ((S.pow (Fin (e + 1))).comap (linearMulMatrix α β e)).map (s * linearMulMatrix α β e) := by
        rw [hs, SubmoduleSystem.Sub.matrixEqS]
    _ ≤ (S.pow (Fin (e + 1))).map s := by
        rw [← SubmoduleSystem.Sub.hIdentity]; exact SubmoduleSystem.Sub.monoIdentity s (SubmoduleSystem.Sub.comapSubmoduleIff.2 le_rfl)
    _ = S.pow (Fin e) := SubmoduleSystem.Sub.powEqObj hs S

theorem addIdentity_104 (g : Matrix (Fin 2) (Fin 2) K) (α β : K) (e : ℕ) :
    symPowMatrix g (e + 1) * linearMulMatrix α β e =
      linearMulMatrix (α * g 0 0 + β * g 1 0) (α * g 0 1 + β * g 1 1) e * symPowMatrix g e := by
  ext r i
  rw [supportMonomialEqSucc, matrixIdentity_30,
    show symPowMatrix g e = detNeZero_2 (fun j : Fin e => rowPolynomial g 0 ^ (j : ℕ) * rowPolynomial g 1 ^ (e - 1 - j)) e from rfl,
    mulIdentity_126 _ (natDegreeLtE g) (e + 1)]
  simp only [symPowMatrix, detNeZero_2, Fin.val_succ, Fin.val_castSucc]
  rw [← coeff_mul_C, ← coeff_mul_C, ← coeff_add]
  congr 2
  have hi := i.isLt
  obtain ⟨k, hk⟩ : ∃ k, e - 1 - (i : ℕ) = k := ⟨_, rfl⟩
  rw [show e + 1 - 1 - ((i : ℕ) + 1) = k by omega, show e + 1 - 1 - (i : ℕ) = k + 1 by omega, hk]
  simp only [rowPolynomial, C_add, C_mul]
  ring

theorem matrixEqComapSubmodule_2 (γ : GL (Fin 2) K) {e : ℕ} (A : M.Sub (Fin e)) :
    A.map (symPowMatrix (γ : Matrix (Fin 2) (Fin 2) K) e) = A.comap (symPowMatrix (γ⁻¹ : GL (Fin 2) K) e) :=
  SubmoduleSystem.Sub.comapSubmoduleIdentity (by rw [← matrixIdentity_16, Units.inv_mul, matrixEqOne_3])
    (by rw [← matrixIdentity_16, Units.mul_inv, matrixEqOne_3]) A

private theorem valueNeZero_82 {g : Matrix (Fin 2) (Fin 2) K} (hd : g.det ≠ 0) {α β : K} (h : (α, β) ≠ 0) :
    (α * g 0 0 + β * g 1 0, α * g 0 1 + β * g 1 1) ≠ 0 := by
  rw [Matrix.det_fin_two] at hd
  rw [Ne, Prod.mk_eq_zero] at h ⊢
  rintro ⟨h₁, h₂⟩
  refine h ⟨(mul_eq_zero.1 ?_).resolve_right hd, (mul_eq_zero.1 ?_).resolve_right hd⟩
  · linear_combination g 1 1 * h₁ - g 1 0 * h₂
  · linear_combination g 0 0 * h₂ - g 0 1 * h₁

theorem famGtComapSubmodule (γ : GL (Fin 2) K) {a : GradedFamily M} (h : a.IsSaturated) :
    GradedFamily.IsSaturated fun e => (a e).comap (symPowMatrix (γ : Matrix (Fin 2) (Fin 2) K) e) := by
  intro α β e h₀
  dsimp only
  rw [SubmoduleSystem.Sub.comapEqV, addIdentity_104, ← SubmoduleSystem.Sub.comapEqV,
    h _ _ _ (valueNeZero_82 (Matrix.isUnits_det_units γ).ne_zero h₀)]

theorem famGtMatrix (γ : GL (Fin 2) K) {a : GradedFamily M} (h : a.IsSaturated) :
    GradedFamily.IsSaturated fun e => (a e).map (symPowMatrix (γ : Matrix (Fin 2) (Fin 2) K) e) := by
  simpa only [matrixEqComapSubmodule_2] using famGtComapSubmodule γ⁻¹ h

end ValCastSuccValSuccTheory
end BinaryForms
end ArithmeticProofFramework
