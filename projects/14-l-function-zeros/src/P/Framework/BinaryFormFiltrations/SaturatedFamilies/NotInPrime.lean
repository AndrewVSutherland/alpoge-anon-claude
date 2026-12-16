module
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.StabImC
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.HAVal
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.SubIsCompl

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.SubAddChooseEqTheory
open FiniteMassSubmoduleSystem
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} (G : SubalgebraEndIdemSupportIdentityData_2 M)

private theorem submoduleSystemSubMem_5 {f : M.toSubmoduleSystem.subalgebraEnd} {A : M.Sub Unit} {w : M.W} (hw : w ∈ analyticAtIdentity A) :
    f.1 w ∈ analyticAtIdentity (A.subInProof_3 f) :=
  SubmoduleSystem.Sub.iffIffSub.2 ⟨fun _ => w, hw, rfl⟩

theorem iSupMem {f : M.toSubmoduleSystem.subalgebraEnd} {i : ℤ} {S : M.Sub Unit}
    (h : ∀ l ≥ i, integrableGtNorm (f * G.π l) ≤ S) {w : M.W} (hw : w ∈ analyticAtIdentity (G.oneLeFinrank i)) : f.1 w ∈ analyticAtIdentity S :=
  hALe ((G.mulIdentity_142 f i).trans_le (iSup₂_le h)) (submoduleSystemSubMem_5 hw)

theorem iSupMem_2 {f : M.toSubmoduleSystem.subalgebraEnd} {i : ℤ} {S : M.Sub Unit}
    (h : ∀ l < i, integrableGtNorm (f * G.π l) ≤ S) {w : M.W} (hw : w ∈ analyticAtIdentity (G.valuationStrictBound_2 i)) : f.1 w ∈ analyticAtIdentity S :=
  hALe ((G.mulIdentity_339 f i).trans_le (iSup₂_le h)) (submoduleSystemSubMem_5 hw)

theorem subalgebraEndLeS (S : M.Sub Unit) : integrableGtNorm (0 : M.toSubmoduleSystem.subalgebraEnd) ≤ S :=
  (botIff.2 rfl).trans_le bot_le

theorem leISupLe_2 {i l : ℤ} (h : i ≤ l) : integrableGtNorm (G.π l) ≤ G.oneLeFinrank i := G.leISupOfLeLe h
theorem leISupLe_3 {i l : ℤ} (h : l < i) : integrableGtNorm (G.π l) ≤ G.valuationStrictBound_2 i := G.leISupOfLeLe_2 h

theorem leRflMem (i : ℤ) (w : M.W) : (G.π i).1 w ∈ analyticAtIdentity (G.oneLeFinrank i) :=
  hALe (G.leISupOfLeLe le_rfl) (submoduleSystemSubMem_5 trivial)

theorem supportIdentityMem {i : ℤ} {w : M.W} (hw : w ∈ analyticAtIdentity (G.oneLeFinrank (i + 1))) (S : M.Sub Unit) :
    (G.π i).1 w ∈ analyticAtIdentity S :=
  iSupMem G (fun l hl => by rw [G.supportIdentity i l (by omega)]; exact subalgebraEndLeS S) hw

theorem eqOrNeSubMulMem {i : ℤ} {S : M.Sub Unit} (h₁ : G.valuationStrictBound_2 i ≤ S) (h₂ : S ≤ G.valuationStrictBound_2 (i + 1))
    {w : M.W} (hw : w ∈ analyticAtIdentity S) : (G.π i).1 w ∈ analyticAtIdentity S := by
  have sumMemSubmodule_2 : (1 - G.π i).1 w ∈ analyticAtIdentity S := by
    refine hALe h₁ (iSupMem_2 G (i := i + 1) (fun l hl => ?_) (hALe h₂ hw))
    rw [sub_mul, one_mul]
    rcases (Int.lt_add_one_iff.1 hl).lt_or_eq with hl | rfl
    · rw [G.supportIdentity i l hl.ne', sub_zero]
      exact G.leISupOfLeLe_2 hl
    · rw [G.idem, sub_self]
      exact subalgebraEndLeS _
  exact sub_sub_cancel w ((G.π i).1 w) ▸ sub_mem hw sumMemSubmodule_2

theorem sumIdentity_139 (s : Finset ℤ) (l : ℤ) :
    (∑ i ∈ s, G.π i) * G.π l = if l ∈ s then G.π l else 0 := by
  simp [Finset.sum_mul, G.mulIdentity_76]

theorem icoMembership_4 (T : ℤ) (w : M.W) :
    (1 - ∑ i ∈ Finset.Ico (-T) T, G.π i).1 w ∈ analyticAtIdentity (G.oneLeFinrank T ⊔ G.valuationStrictBound_2 (-T)) := by
  refine hALe (A := integrableGtNorm _) ?_ (submoduleSystemSubMem_5 trivial)
  rw [G.mulIdentity_406]
  refine iSup_le fun l => ?_
  rw [sub_mul, one_mul, sumIdentity_139 G]
  split_ifs with hl
  · rw [sub_self]
    exact subalgebraEndLeS _
  · rw [sub_zero]
    rcases lt_or_ge l (-T) with h | h
    · exact (G.leISupOfLeLe_2 h).trans le_sup_right
    · exact (G.leISupOfLeLe (by simp_all)).trans le_sup_left

def notInPrime (idealMvPolynomial_2 : ℤ → M.Sub Unit) (T : ℤ) : M.Sub Unit :=
  G.oneLeFinrank T ⊔ G.valuationStrictBound_2 (-T) ⊔ (Finset.Ico (-T) T).sup fun i => G.oneLeFinrank i ⊓ idealMvPolynomial_2 i

variable {idealMvPolynomial_2 : ℤ → M.Sub Unit} {T : ℤ}

theorem wMemNotInPrime {w : M.W} (h : ∀ i ∈ Finset.Ico (-T) T, (G.π i).1 w ∈ analyticAtIdentity (idealMvPolynomial_2 i)) :
    w ∈ analyticAtIdentity (notInPrime G idealMvPolynomial_2 T) := by
  have split : (1 - ∑ i ∈ Finset.Ico (-T) T, G.π i).1 w
      + ∑ i ∈ Finset.Ico (-T) T, (G.π i).1 w = w := by simp
  rw [← split]
  refine add_mem (hALe le_sup_left (icoMembership_4 G T w))
    (hALe le_sup_right (Submodule.sum_mem _ fun i hi => ?_))
  exact hALe (Finset.le_sup (f := fun i => G.oneLeFinrank i ⊓ idealMvPolynomial_2 i) hi) ⟨leRflMem G i w, h i hi⟩

theorem sumMemNotInPrime (h₁ : ∀ i, G.valuationStrictBound_2 i ≤ idealMvPolynomial_2 i) (h₂ : ∀ i, idealMvPolynomial_2 i ≤ G.valuationStrictBound_2 (i + 1))
    {J : Type} [Fintype J] {f : J → M.W} {b : J → K} {c : ℤ → K}
    (h : ∀ i ∈ Finset.Ico (-T) T, ∀ j, f j ∈ analyticAtIdentity (G.oneLeFinrank (i + 1)) ∨ f j ∈ analyticAtIdentity (idealMvPolynomial_2 i) ∨ b j = c i) :
    (G.instMulIdentityCard c).1 (∑ j, f j) - ∑ j, b j • f j ∈ analyticAtIdentity (notInPrime G idealMvPolynomial_2 T) := by
  refine wMemNotInPrime G fun i hi => ?_
  have hπ : (G.π i).1 ((G.instMulIdentityCard c).1 (∑ j, f j)) = c i • (G.π i).1 (∑ j, f j) :=
    congrArg (fun g : M.toSubmoduleSystem.subalgebraEnd => g.1 (∑ j, f j)) (G.mulIdentity_78 c i)
  rw [map_sub, hπ, map_sum, map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun j _ => ?_
  rw [map_smul, ← sub_smul]
  rcases h i hi j with hj | hj | hj
  · exact Submodule.smul_mem _ _ (supportIdentityMem G hj _)
  · exact Submodule.smul_mem _ _ (eqOrNeSubMulMem G (h₁ i) (h₂ i) hj)
  · simp [hj]

theorem supLeCard {J : Type} (s : Finset J) (A : J → M.Sub Unit) :
    rank (s.sup A) ≤ ∑ j ∈ s, rank (A j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [FiniteMassSubmoduleSystem.rank_bot]
  | insert a s ha ih =>
    rw [Finset.sup_insert, Finset.sum_insert ha]
    exact (addBound_38 _ _).trans (by gcongr)

theorem notInPrimeLeIco :
    rank (notInPrime G idealMvPolynomial_2 T) ≤
      rank (G.oneLeFinrank T) + rank (G.valuationStrictBound_2 (-T)) + ∑ i ∈ Finset.Ico (-T) T, rank (G.oneLeFinrank i ⊓ idealMvPolynomial_2 i) :=
  (addBound_38 _ _).trans (add_le_add (addBound_38 _ _) (supLeCard _ _))

end ArithmeticProofFramework.ResidueGeometry.SubAddChooseEqTheory
