import P.AbcPolynomialMethod.WittExtensionAxioms.ArithmeticAllDegreesFormCondition

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.MixedDepthWittComparison.DepFactTheory_2
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits ArithmeticProofFramework.PrimePowerModules ArithmeticProofFramework.PrimePowerModules.WittCellGeometry Arithmetic.AllDegreesForm RadialMetricAction

namespace PrimeNeZeroCondition_79
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGeometry.ResidueGaussianGeometry p} {n : ℕ} {ζ : BotStepLinesCases W n} {κ : ℝ}
  {σ : Type} [Fintype σ] [DecidableEq σ] {j : σ → ℕ} {E : σ × Bool → MixedSampleSpace → ZMod (p ^ n)}

omit [Fintype σ] in
theorem insertEqSingle {β : σ} {T : Finset σ} (h : β ∉ T) : aevalIdentity_3 (insert β T) = Pi.single β 1 + aevalIdentity_3 T := by
  ext β' : 1
  by_cases e : β' = β
  · simp [aevalIdentity_3, e, h]
  · simp [aevalIdentity_3, e]

omit [Fintype σ] in
theorem aevalIdentityEqZero_18 : aevalIdentity_3 (∅ : Finset σ) = 0 := by
  ext β : 1
  simp [aevalIdentity_3]

theorem valueEqZero_1065 (d : CardSubMembershipCondition ζ κ j E) : fractionRingSubring ζ j E 0 0 0 = 0 := by
  obtain ⟨_, _, zeta⟩ := d.ex.zeta
  have h := zeta.smul (submoduleZMod_57 0 E) 0 (submoduleZMod_56 n j 0 0) (d.submoduleZModGt_8 0)
  have w : submoduleZMod_56 n j (0 : σ → ℝ≥0) 0 = 0 := funext fun q => by simp [submoduleZMod_56]
  simp only [zero_smul, RadialMetricAction.valueEqZero_3] at h
  change ζ (submoduleZMod_57 0 E) (submoduleZMod_56 n j 0 0) = 0
  rw [w]
  exact h

theorem insertIdentity_4 (d : CardSubMembershipCondition ζ κ j E) {β : σ} {T : Finset σ} (h : β ∉ T) :
    fractionRingSubring ζ j E 0 (aevalIdentity_3 (insert β T)) 0 = (d.prodIdentity_5 β 0).up ⊞₂ fractionRingSubring ζ j E 0 (aevalIdentity_3 T) 0 := by
  have single := d.singleEqProdIdentity_2 0 β
  simp only [Pi.zero_apply, Int.cast_zero] at single
  rw [← single, ← d.addIdentity_143, insertEqSingle h, add_zero]

theorem subZeroLeTop {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} (φ : mvPolynomialMatrix M) : LocSubmoduleCondition_2 φ 0 0 0 := fun a => by
  rw [sub_zero, L2Filtration.stepEqBot]
  split_ifs
  · exact le_top
  · exact (SubmoduleSystem.Sub.subEqBot_5 φ).le

theorem commuteEqOrNeGt (d : CardSubMembershipCondition ζ κ j E) {D : ℕ} {c : ℝ} (u : ∀ β, PrimeZModWittVectorStabData (d.prodIdentity_5 β) D c)
    (ξ : WittCoordinatePolynomials.Pt p σ (intermediateFieldAlgebraicClosure p)) (β : σ) {y : W.M.F} {ε : ℝ}
    (h : LocSubmoduleCondition_2 ((u β).U (ξ β)).1 (d.prodIdentity_5 β 0).up y ε) :
    LocSubmoduleCondition_2 (univToList fun β => ((u β).U (ξ β)).1) (d.prodIdentity_5 β 0).up y ε := by
  set f : σ → mvPolynomialMatrix W.M := fun β => ((u β).U (ξ β)).1
  have mvPolynomialNeAeval : ∀ a b, Commute (f a) (f b) := fun a b => by
    rcases eq_or_ne a b with rfl | ne
    · exact Commute.refl _
    · exact ((u a).over (ξ a)).commuteInProof_6 (d.prodIdentity_15 ne) ((u b).over (ξ b))
  have mem : β ∈ (Finset.univ : Finset σ).toList := Finset.mem_toList.2 (Finset.mem_univ β)
  have nd := Finset.nodup_toList (Finset.univ : Finset σ)
  have split : univToList f = f β * ((Finset.univ.toList.erase β).map f).prod := by
    rw [univToList, ← List.prod_cons, ← List.map_cons]
    exact ((List.perm_cons_erase mem).map f).prod_eq' (List.pairwise_map.2 (List.pairwise_of_forall fun a b => mvPolynomialNeAeval a b))
  have adjoinLeSubmodule : ∀ a, ResidueGeometry.Stab ((Finset.univ.toList.erase β).map f).prod ((d.prodIdentity_5 β 0).up.step a) := fun a =>
    List.prod_induction (fun φ => ResidueGeometry.Stab φ _) (fun _ _ h h' => h.mul h') (ResidueGeometry.Stab.ackMembership _) fun x hx => by
      obtain ⟨β', hβ', rfl⟩ := List.mem_map.1 hx
      have ne : β' ≠ β := (nd.mem_erase_iff.1 hβ').1
      exact (u β').stabInProof_10 (ξ β') fun z => (d.prodIdentity_15 ne z 0).1 a
  rw [split]
  simpa using h.mul (LocSubmoduleCondition_2.subZeroSubmoduleSystem adjoinLeSubmodule)

end PrimeNeZeroCondition_79

open PrimeNeZeroCondition_79 in
theorem coneShift : PrimeNeZeroCondition_79 := by
  intro p _ _ W n ζ κ σ _ _ j E d D c u ξ t cone ε coneShift_2 coneShift_3 shift T
  induction T using Finset.induction_on with
  | empty =>
    rw [aevalIdentityEqZero_18, valueEqZero_1065 d, coneShift_2, Finset.card_empty, Nat.cast_zero, zero_mul]
    exact subZeroLeTop _
  | insert β T hβ ih =>
    rw [insertIdentity_4 d hβ, coneShift_3 β T hβ, Finset.card_insert_of_notMem hβ, Nat.cast_succ, add_one_mul]
    exact ((commuteEqOrNeGt d u ξ β (shift β)).box ih).mono (add_comm _ _).le

end Arithmetic.AllDegreesForm.MixedDepthWittComparison.DepFactTheory_2
