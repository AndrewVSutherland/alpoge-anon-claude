module

public import P.Framework.SubmoduleSystems.FiniteMassSystems.SubOrderIso

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.MapRelIffMapInfTheory
universe u
open SubmoduleSystem SubmoduleSystem.Sub
variable {R : Type} [CommRing R]

theorem relGt_2 (M : MeasuredSubmoduleSystem.{u} R) (c : ℝ≥0) :
    SubmoduleSystemRelSubRelMapData_2 M.toSubmoduleSystem fun A B => c * M.rel A B where
  relEqZero h := by rw [M.rel_eq_zero_of_le h, mul_zero]
  hRelIdentity A B := by rw [M.rel_inf]
  rel_add h₁ h₂ := by rw [M.rel_add h₁ h₂, mul_add]
  rel_map t A B := by rw [M.rel_map]

private theorem eNNRealMulISupNe_2 {c : ℝ≥0} (hc : c ≠ 0) {f : ℕ → ℝ≥0∞}
    (h : (⨆ n, c * f n) ≠ ∞) : (⨆ n, f n) ≠ ∞ :=
  fun h' => h (by rw [← ENNReal.mul_iSup, h', ENNReal.mul_top (by simpa)])

theorem relGt_3 (M : FiniteMassSubmoduleSystem.{u} R) (c : ℝ≥0) (hc : c ≠ 0) (h) :
    StrictSubRelRelMapData_2 (MeasuredSubmoduleSystem.subringLinearMap M.toSubmoduleSystem (fun A B => c * M.rel A B) h) where
  strict hAB := M.strict ((mul_eq_zero.mp hAB).resolve_left (by simpa))
  complete := by
    refine ⟨fun A hA hs => ?_, fun A hA hs => ?_⟩
    · obtain ⟨B, h₁, h₂⟩ := M.complete.up A hA (eNNRealMulISupNe_2 hc hs)
      exact ⟨B, fun n => by simp [h₁ n], by simpa using ENNReal.Tendsto.const_mul h₂ (by simp)⟩
    · obtain ⟨B, h₁, h₂⟩ := M.complete.down A hA (eNNRealMulISupNe_2 hc hs)
      exact ⟨B, fun n => by simp [h₁ n], by simpa using ENNReal.Tendsto.const_mul h₂ (by simp)⟩
  fin := ENNReal.mul_ne_top ENNReal.coe_ne_top M.fin

section Matrix2g
variable {κ : Type} [Fintype κ]

theorem submoduleSystemGtRel_3 (M : MeasuredSubmoduleSystem.{u} R) (A B : M.toSubmoduleSystem.Sub κ) (hBA : B ≤ A) :
    SubmoduleSystemRelSubRelMapData_2 (SubmoduleSystem.sNeMass A B hBA) fun S T => M.rel (subInProof_58 S) (subInProof_58 T) where
  relEqZero h := M.rel_eq_zero_of_le (iffSubmoduleIffSub.mpr h)
  hRelIdentity S T := by rw [subtypeSubmoduleIdentityEq_2, M.rel_inf]
  rel_add h₁ h₂ := M.rel_add (iffSubmoduleIffSub.mpr h₁) (iffSubmoduleIffSub.mpr h₂)
  rel_map t S T := by
    rw [subtypeSubmoduleIdentityEq_3, matrixIdentity_187, sup_assoc, sup_eq_right.mpr (subIdentityBotLeLe T), M.rel_map,
      comapSubmoduleIdentity_22, ← M.rel_inf _ (_ ⊓ A.mvPolynomialIffEval _), ← inf_assoc, inf_right_comm,
      inf_eq_left.mpr (leTopSubIdentityLe S), M.rel_inf]

theorem submoduleSystemGtRel_4 (M : CompleteMeasuredSubmoduleSystem.{u} R) (A B : M.toSubmoduleSystem.Sub κ) (hBA : B ≤ A) (h : M.rel A B ≠ ∞) (h') :
    StrictSubRelRelMapData_2 (MeasuredSubmoduleSystem.subringLinearMap (SubmoduleSystem.sNeMass A B hBA) (fun S T => M.rel (subInProof_58 S) (subInProof_58 T)) h') where
  strict hST := iffSubmoduleIffSub.mp (M.strict hST)
  complete := by
    refine ⟨fun {ι} _ S hS hs => ?_, fun {ι} _ S hS hs => ?_⟩
    · obtain ⟨X, h₁, h₂⟩ :=
        M.complete.up (fun n => subInProof_58 (S n)) (fun m n hmn => iffSubmoduleIffSub.mpr (hS hmn)) hs
      have hle n : subInProof_58 (S n) ≤ X ⊓ A.mvPolynomialIffEval ι ⊔ B.mvPolynomialIffEval ι :=
        le_sup_of_le_left (le_inf (M.strict (h₁ n)) (leTopSubIdentityLe _))
      have hX : X ⊓ A.mvPolynomialIffEval ι ⊔ B.mvPolynomialIffEval ι ≤ X :=
        sup_le inf_le_left ((subIdentityBotLeLe (S 0)).trans (M.strict (h₁ 0)))
      refine ⟨subInProof_67 hBA X, fun n => ?_, ?_⟩ <;> simp only [existsSubInjectiveEq]
      · exact M.rel_eq_zero_of_le (hle n)
      · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h₂ (fun _ => zero_le)
          fun n => le_add_self.trans_eq (M.rel_add (hle n) hX).symm
    · obtain ⟨X, h₁, h₂⟩ :=
        M.complete.down (fun n => subInProof_58 (S n)) (fun m n hmn => iffSubmoduleIffSub.mpr (hS hmn)) hs
      have hle n : X ⊓ A.mvPolynomialIffEval ι ⊔ B.mvPolynomialIffEval ι ≤ subInProof_58 (S n) :=
        sup_le (inf_le_left.trans (M.strict (h₁ n))) (subIdentityBotLeLe _)
      have hX : X ≤ X ⊓ A.mvPolynomialIffEval ι ⊔ B.mvPolynomialIffEval ι :=
        le_sup_of_le_left (le_inf le_rfl ((M.strict (h₁ 0)).trans (leTopSubIdentityLe _)))
      refine ⟨subInProof_67 hBA X, fun n => ?_, ?_⟩ <;> simp only [existsSubInjectiveEq]
      · exact M.rel_eq_zero_of_le (hle n)
      · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h₂ (fun _ => zero_le)
          fun n => le_self_add.trans_eq (M.rel_add hX (hle n)).symm
  fin := by
    have e (C : M.toSubmoduleSystem.Sub κ) : supportEqAlgebraMap (Equiv.punitProd κ).symm C = C.mvPolynomialIffEval Unit := by
      ext x
      rw [iffSub_5, Sub.subIff_7]
      exact ⟨fun hx _ => hx, fun hx => hx ()⟩
    simpa only [subIdentity_24, subIdentity_27, ← e, relIdentity_57]
end Matrix2g

section Pi
variable {J : Type} {ι κ : Type} [Fintype ι] [Fintype κ]
section Comp
variable {N : J → SubmoduleSystem.{u} R}
def subSubmoduleSystem_2 (N : J → SubmoduleSystem.{u} R) (ι : Type) [Fintype ι] : (∀ j, (N j).Sub ι) ≃o (SubmoduleSystem.productSubmodules N).Sub ι where
  toFun := productSubmodulesSub
  invFun := subInProof_52
  left_inv := sIdentity_10
  right_inv := aIdentity_11
  map_rel_iff' := iffSubIffSub

theorem monotoneSubmoduleSystemLe {A B : (SubmoduleSystem.productSubmodules N).Sub ι} (h : A ≤ B) (j : J) : subInProof_52 A j ≤ subInProof_52 B j :=
  (subSubmoduleSystem_2 N ι).symm.monotone h j

theorem mapInfSubmoduleSystemEq (A B : (SubmoduleSystem.productSubmodules N).Sub ι) (j : J) :
    subInProof_52 (A ⊓ B) j = subInProof_52 A j ⊓ subInProof_52 B j :=
  congrFun ((subSubmoduleSystem_2 N ι).symm.map_inf A B) j

theorem mapSupMatrixEq (A B : (SubmoduleSystem.productSubmodules N).Sub ι) (j : J) :
    subInProof_52 (A ⊔ B) j = subInProof_52 A j ⊔ subInProof_52 B j :=
  congrFun ((subSubmoduleSystem_2 N ι).symm.map_sup A B) j

theorem convLhsMatrixEq (t : Matrix κ ι R) (A : (SubmoduleSystem.productSubmodules N).Sub ι) (j : J) :
    subInProof_52 (A.map t) j = (subInProof_52 A j).map t := by
  rw [← aIdentity_11 A, ← subTheoreGt, sIdentity_10, sIdentity_10]

theorem comapSubmoduleIdentity_63 (t : Matrix κ ι R) (A : (SubmoduleSystem.productSubmodules N).Sub κ) (j : J) :
    subInProof_52 (A.comap t) j = (subInProof_52 A j).comap t := by
  rw [← aIdentity_11 A, ← comapSubmoduleIdentity_9, sIdentity_10, sIdentity_10]
end Comp

variable [Fintype J]
theorem submoduleSystemGtRel (M : J → FiniteMassSubmoduleSystem.{u} R) : SubmoduleSystemRelSubRelMapData_2 (SubmoduleSystem.productSubmodules fun j => (M j).toSubmoduleSystem)
    fun A B => ∑ j, (M j).rel (subInProof_52 A j) (subInProof_52 B j) where
  relEqZero h := Finset.sum_eq_zero fun j _ => (M j).rel_eq_zero_of_le (monotoneSubmoduleSystemLe h j)
  hRelIdentity A B := Finset.sum_congr rfl fun j _ => by rw [mapInfSubmoduleSystemEq, (M j).rel_inf]
  rel_add h₁ h₂ := (Finset.sum_congr rfl fun j _ =>
    (M j).rel_add (monotoneSubmoduleSystemLe h₁ j) (monotoneSubmoduleSystemLe h₂ j)).trans Finset.sum_add_distrib
  rel_map t A B := Finset.sum_congr rfl fun j _ => by
    rw [mapSupMatrixEq, convLhsMatrixEq, comapSubmoduleIdentity_63, (M j).rel_map]

private theorem neTopOfLeNeTopISupMonoNe {f : ℕ → J → ℝ≥0∞} (h : (⨆ n, ∑ j, f n j) ≠ ∞) (j : J) :
    (⨆ n, f n j) ≠ ∞ :=
  ne_top_of_le_ne_top h <| iSup_mono fun _ =>
    Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ j)

theorem submoduleSystemGtRel_2 (M : J → FiniteMassSubmoduleSystem.{u} R) (h) : StrictSubRelRelMapData_2 (MeasuredSubmoduleSystem.subringLinearMap (SubmoduleSystem.productSubmodules fun j => (M j).toSubmoduleSystem)
    (fun A B => ∑ j, (M j).rel (subInProof_52 A j) (subInProof_52 B j)) h) where
  strict hAB := (subSubmoduleSystem_2 _ _).symm.le_iff_le.mp fun j =>
    (M j).strict (Finset.sum_eq_zero_iff.mp hAB j (Finset.mem_univ j))
  complete := by
    refine ⟨fun A hA hs => ?_, fun A hA hs => ?_⟩
    · choose X h₁ h₂ using fun j => (M j).complete.up (fun n => subInProof_52 (A n) j)
        (fun m n hmn => monotoneSubmoduleSystemLe (hA hmn) j) (neTopOfLeNeTopISupMonoNe hs j)
      refine ⟨productSubmodulesSub X, fun n => ?_, ?_⟩ <;> simp only [sIdentity_10]
      exacts [Finset.sum_eq_zero fun j _ => h₁ j n,
        by simpa using tendsto_finsetSum _ fun j _ => h₂ j]
    · choose X h₁ h₂ using fun j => (M j).complete.down (fun n => subInProof_52 (A n) j)
        (fun m n hmn => monotoneSubmoduleSystemLe (hA hmn) j) (neTopOfLeNeTopISupMonoNe hs j)
      refine ⟨productSubmodulesSub X, fun n => ?_, ?_⟩ <;> simp only [sIdentity_10]
      exacts [Finset.sum_eq_zero fun j _ => h₁ j n,
        by simpa using tendsto_finsetSum _ fun j _ => h₂ j]
  fin := by
    simp only [← subEqTop_8, ← subEqBot_11, sIdentity_10]
    exact ENNReal.sum_ne_top.mpr fun j _ => (M j).fin

end Pi

end ArithmeticProofFramework.MapRelIffMapInfTheory
