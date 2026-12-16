module

public import P.Framework.SubmoduleSystems.MeasuredSystems.RelIdentity
public import P.Framework.SubmoduleSystems.MeasuredSystems.DirectedPartialSups

@[expose] public section

open Filter Topology
open scoped ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.RelAddEdistTheory
universe u
open SubmoduleSystem SubmoduleSystem.Sub

section CompleteMeasuredSubmoduleSystem
variable {R : Type} [CommRing R] {M : FiniteMassSubmoduleSystem.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem relEqCard_4 :
    M.rel (⊤ : M.toSubmoduleSystem.Sub ι) ⊥ = Fintype.card ι * M.rel (⊤ : M.toSubmoduleSystem.Sub Unit) ⊥ := by
  simpa using relEqCard_3 M.toMeasuredSubmoduleSystem ι (⊤ : M.toSubmoduleSystem.Sub Unit) ⊥

theorem relDistinct_23 : M.rel (⊤ : M.toSubmoduleSystem.Sub ι) ⊥ ≠ ∞ :=
  relEqCard_4 (M := M) (ι := ι) ▸ ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) M.fin

theorem relDistinct (A B : M.toSubmoduleSystem.Sub ι) : M.rel A B ≠ ∞ :=
  ne_top_of_le_ne_top relDistinct_23 (relBound_11 M.toMeasuredSubmoduleSystem le_top bot_le)

theorem relDistinct_22 (A B : ℕ → M.toSubmoduleSystem.Sub ι) : (⨆ n, M.rel (A n) (B n)) ≠ ∞ :=
  ne_top_of_le_ne_top relDistinct_23 (iSup_le fun _ => relBound_11 M.toMeasuredSubmoduleSystem le_top bot_le)

abbrev lengthInProof (A : M.toSubmoduleSystem.Sub ι) : ℝ := (M.rel A ⊥).toReal

theorem relIdentity_41 (A B : M.toSubmoduleSystem.Sub ι) : lengthInProof A = (M.rel A B).toReal + lengthInProof (A ⊓ B) := by
  unfold lengthInProof
  rw [M.rel_add (B := A ⊓ B) bot_le inf_le_left, M.rel_inf,
    ENNReal.toReal_add (relDistinct _ _) (relDistinct _ _)]

theorem relIdentity_69 {A B : M.toSubmoduleSystem.Sub ι} (h : B ≤ A) : lengthInProof A = (M.rel A B).toReal + lengthInProof B := by
  rw [relIdentity_41 A B, inf_eq_right.2 h]

theorem addIdentity_263 (A B : M.toSubmoduleSystem.Sub ι) : lengthInProof (A ⊔ B) + lengthInProof (A ⊓ B) = lengthInProof A + lengthInProof B := by
  rw [relIdentity_69 (le_sup_right : B ≤ A ⊔ B), relIdentity M.toMeasuredSubmoduleSystem A B, relIdentity_41 A B]
  ring

theorem strictMonoSub_2 : StrictMono (lengthInProof : M.toSubmoduleSystem.Sub ι → ℝ) := fun A B hAB => by
  rw [relIdentity_69 hAB.le]
  linarith [ENNReal.toReal_pos (fun h => hAB.not_ge (M.strict h)) (relDistinct B A)]

theorem tendstoBound_10 (A : ℕ → M.toSubmoduleSystem.Sub ι) (h : Monotone A) :
    ∃ B, (∀ n, A n ≤ B) ∧ Tendsto (fun n => lengthInProof (A n)) atTop (𝓝 (lengthInProof B)) := by
  obtain ⟨B, hB, hT⟩ := M.complete.up A h (relDistinct_22 A fun _ => A 0)
  refine ⟨B, fun n => M.strict (hB n), ?_⟩
  simp_rw [fun n => eq_sub_of_add_eq' (relIdentity_69 (M.strict (hB n))).symm]
  simpa using tendsto_const_nhds.sub ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hT)

theorem tendstoBound_11 (A : ℕ → M.toSubmoduleSystem.Sub ι) (h : Antitone A) :
    ∃ B, (∀ n, B ≤ A n) ∧ Tendsto (fun n => lengthInProof (A n)) atTop (𝓝 (lengthInProof B)) := by
  obtain ⟨B, hB, hT⟩ := M.complete.down A h (relDistinct_22 (fun _ => A 0) A)
  refine ⟨B, fun n => M.strict (hB n), ?_⟩
  simp_rw [fun n => relIdentity_69 (M.strict (hB n))]
  simpa using ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hT).add tendsto_const_nhds

@[reducible] def subInProof_125 : RealValuedLattice (M.toSubmoduleSystem.Sub ι) where
  val := lengthInProof
  val_sup_add_val_inf := addIdentity_263
  strict := strictMonoSub_2
  up A h _ := tendstoBound_10 A h
  down A h _ := tendstoBound_11 A h

theorem existsIsLUB (s : Set (M.toSubmoduleSystem.Sub ι)) : ∃ B, IsLUB s B :=
  @RealValuedLattice.existsIsLUB_2 _ _ (subInProof_125 (M := M) (ι := ι)) _ s

theorem existsIsGLB (s : Set (M.toSubmoduleSystem.Sub ι)) : ∃ B, IsGLB s B :=
  @RealValuedLattice.existsIsGLB_2 _ _ (subInProof_125 (M := M) (ι := ι)) _ s

theorem addIdentity_220 {A K : M.toSubmoduleSystem.Sub ι} {A' : M.toSubmoduleSystem.Sub κ} (h : M.rel A' ⊥ = M.rel A K) :
    lengthInProof A = lengthInProof A' + lengthInProof (A ⊓ K) := by
  simpa only [lengthInProof, h] using relIdentity_41 A K
end CompleteMeasuredSubmoduleSystem

theorem submoduleSystemIdentity_2 {R : Type} [CommRing R] {M : SubmoduleSystem.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι R) (U : ι → M.Sub Unit) : ⨆ i, (Sub.columnImage (fun k => t k i) (U i)).1 =
      ((Sub.pi U).map (Matrix.of fun k (p : Unit × ι) => t k p.2)).1 := by
  classical
  refine le_antisymm (iSup_le fun i x hx => ?_) fun y hy => ?_
  · obtain ⟨w, hw, rfl⟩ := Sub.scalarColumnImageIff.1 hx
    refine Sub.specIffTop.2 ⟨fun p => if p.2 = i then w else 0, Sub.submoduleSystemIff.2 fun j => ?_, ?_⟩
    · by_cases hj : j = i <;> simp_all [← Pi.zero_def]
    · ext k
      simp [arithmeticActionEqSum, Fintype.sum_prod_type]
  · obtain ⟨x, hx, rfl⟩ := Sub.specIffTop.1 hy
    convert Submodule.sum_mem _ (t := .univ) fun i _ =>
      Submodule.mem_iSup_of_mem i (Sub.scalarColumnImageIff.2 ⟨x ((), i), Sub.submoduleSystemIff.1 hx i, rfl⟩) using 1
    ext k
    simp [arithmeticActionEqSum, Fintype.sum_prod_type]

section strictInProof_6
variable {L L' : Type*} [CompleteRankLattice L] [CompleteRankLattice L'] (f : BoundedLatticeHom L L')
  (hvImpl : ∀ a, val (f a) = val a)
include hvImpl

theorem iSupLeOrderHomClassEq {J : Sort*} (a : J → L) : f (⨆ j, a j) = ⨆ j, f (a j) := by
  suffices ∀ {J : Type _} (a : J → L), f (⨆ j, a j) = ⨆ j, f (a j) by
    rw [← iSup_plift_down a, ← iSup_plift_down fun j => f (a j)]; 
    
    exact this _
  intro J a
  refine (RealValuedLattice.aEqB_3 (OrderHomClass.mono f).le_map_iSup ?_).symm
  rw [hvImpl]
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  obtain ⟨s, hs⟩ := CompleteRankLattice.supStrictBound a hε
  have := RealValuedLattice.strictMonotoneLe ((map_finset_sup f s a).trans_le
    (Finset.sup_le fun j _ => le_iSup (fun j => f (a j)) j))
  linarith [hvImpl (s.sup a)]

theorem leIInfOrderHomClassEq {J : Sort*} (a : J → L) : f (⨅ j, a j) = ⨅ j, f (a j) := by
  suffices ∀ {J : Type _} (a : J → L), f (⨅ j, a j) = ⨅ j, f (a j) by
    rw [← iInf_plift_down a, ← iInf_plift_down fun j => f (a j)]; exact this _
  intro J a
  refine RealValuedLattice.aEqB_3 (OrderHomClass.mono f).map_iInf_le ?_
  rw [hvImpl]
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  obtain ⟨s, hs⟩ := CompleteRankLattice.infLtAdd a hε
  have := RealValuedLattice.strictMonotoneLe ((Finset.le_inf fun j _ => iInf_le (fun j => f (a j)) j).trans_eq
    (map_finset_inf f s a).symm)
  linarith [hvImpl (s.inf a)]
end strictInProof_6

end ArithmeticProofFramework.RelAddEdistTheory
