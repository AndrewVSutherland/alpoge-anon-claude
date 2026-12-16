module

public import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.IsClosed
public import P.Framework.PrimePowerFiltrations.GoodRuleTowers.ComapSubmodule

@[expose] public section

open MeasureTheory
noncomputable section
namespace ArithmeticProofFramework
variable {L : Type*} [CompleteRankLattice L] {𝒟 : Set L} {Ω : Type*} [mΩ : MeasurableSpace Ω]

theorem L2Filtration.IsOpposite.botTop_2 {x x' : L2Filtration L} (h : L2Filtration.IsOpposite x x') :
    TopBotSupIInfSubtypeData {S | L2Filtration.PairingsCancelAt x x' S} := by
  obtain ⟨hb, ht, hs, hi, hc⟩ := h.supClosedInclusion
  exact ⟨ht, hb, fun a ha b hb => hs ha hb, fun a ha b hb => hi ha hb, fun a ha => hc ha⟩

namespace TopBotSupIInfSubtypeData
variable (h : TopBotSupIInfSubtypeData 𝒟) (C : MeasurableSpaceMeasureFinCellData Ω L)

@[reducible] def measurableSpaceInProof_2 : MeasurableSpace Ω where
  MeasurableSet' E := MeasurableSet E ∧ C.cell E ∈ 𝒟 ∧ C.cell Eᶜ ∈ 𝒟
  measurableSet_empty := ⟨MeasurableSet.empty, by rw [C.cellEqBot]; exact h.bot,
    by rw [Set.compl_empty, C.hCellEqTop]; exact h.top⟩
  measurableSet_compl E hE := ⟨hE.1.compl, hE.2.2, by rw [compl_compl]; exact hE.2.1⟩
  measurableSet_iUnion E hE := ⟨MeasurableSet.iUnion fun n => (hE n).1,
    by rw [C.cellIdentity_2 fun n => (hE n).1]; exact h.limSupMem fun n => (hE n).2.1,
    by rw [Set.compl_iUnion, C.cellIdentity fun n => (hE n).1.compl]
       exact h.limInfMem fun n => (hE n).2.2⟩

theorem measurableMeasurableSpace {g : Ω → ℝ} (hg : Measurable g) (up : ∀ a, C.cell {ω | a ≤ g ω} ∈ 𝒟)
    (totalDegreeIffEval : ∀ a, C.cell {ω | a ≤ -g ω} ∈ 𝒟) : Measurable[h.measurableSpaceInProof_2 C] g := by
  refine @measurable_of_Ici ℝ Ω _ _ _ (h.measurableSpaceInProof_2 C) _ _ _ g fun a => ?_
  have hlt : {ω | a ≤ g ω}ᶜ = ⋃ n : ℕ, {ω | -(a - 1 / (n + 1)) ≤ -g ω} := by
    ext ω
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, Set.mem_iUnion, neg_le_neg_iff]
    constructor
    · intro hω
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hω)
      exact ⟨n, by linarith⟩
    · rintro ⟨n, hn⟩
      have : (0 : ℝ) < 1 / (n + 1) := by positivity
      linarith
  change MeasurableSet {ω | a ≤ g ω} ∧ C.cell {ω | a ≤ g ω} ∈ 𝒟 ∧ C.cell {ω | a ≤ g ω}ᶜ ∈ 𝒟
  refine ⟨measurableSet_le measurable_const hg, up a, ?_⟩
  rw [hlt, C.cellIdentity_2 (E := fun n : ℕ => {ω | -(a - 1 / (n + 1)) ≤ -g ω})
    fun n => measurableSet_le measurable_const hg.neg]
  exact h.limSupMem fun n => totalDegreeIffEval _

include h in
theorem cellMembership {J : Type*} {g : Ω → J → ℝ} (hg : Measurable g)
    (up : ∀ i a, C.cell {ω | a ≤ g ω i} ∈ 𝒟) (totalDegreeIffEval : ∀ i a, C.cell {ω | a ≤ -g ω i} ∈ 𝒟)
    {F : Set (J → ℝ)}
    (hF : MeasurableSet F) : C.cell (g ⁻¹' F) ∈ 𝒟 := by
  have hm : Measurable[h.measurableSpaceInProof_2 C] g :=
    (@measurable_pi_iff Ω J (fun _ => ℝ) (h.measurableSpaceInProof_2 C) _ g).2 fun i =>
      h.measurableMeasurableSpace C (measurable_pi_iff.1 hg i) (up i) (totalDegreeIffEval i)
  obtain ⟨-, hc, -⟩ := hm hF
  exact hc
end TopBotSupIInfSubtypeData

end ArithmeticProofFramework
