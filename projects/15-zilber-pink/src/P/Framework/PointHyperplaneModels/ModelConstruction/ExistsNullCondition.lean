module

public import P.Framework.PointHyperplaneModels.ModelConstruction.AlgebraMapEqIsUnit
public import P.Framework.PointHyperplaneModels.ModelConstruction.DownActSmul
public import P.Framework.PointHyperplaneModels.ModelConstruction.DenseDenseBaseToNNRealCoeData
public import P.Framework.PointHyperplaneModels.ModelConstruction.TgtSrc
import P.Framework.PointHyperplaneModels.ModelConstruction.ExistsSubgroupZModNullCondition

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable [IsAlgClosed K]
open PointHyperplaneModel
theorem nullConditionMemBoxCondition (O : FamIsClosedIInterData K (eventuallyFixingGL p)) (X : PointHyperplaneModel O.a) :
    ∃ (O' : FamIsClosedIInterData K (eventuallyFixingGL p)) (d : ZModSubAppLeComapData O.a O'.a) (X' : PointHyperplaneModel O'.a) (𝒟 : Set (PointHyperplaneModel O'.a)),
      d.NullCondition X X' ∧ X' ∈ 𝒟 ∧ (∀ Y ∈ 𝒟, ∀ Z ∈ 𝒟, Compatible Y Z) ∧
      (∀ Y ∈ 𝒟, ∀ Z ∈ 𝒟, ∀ s t : ℚ≥0, ∃ W ∈ 𝒟,
        IsBoxSum ((s : ℝ≥0) • Y) ((t : ℝ≥0) • Z) W) ∧
      ∀ Y ∈ 𝒟, ∃ P ∈ 𝒟, ExpSymCondition Y P := by
  obtain ⟨τ, hτ⟩ := CompatPerfectRingTheory_2.tIdentity_10
  obtain ⟨Ω, d, Y, hX, hY, inrInProof_39⟩ := CompatPerfectRingTheory_2.existsSubgroupZModNullCondition O X τ
  have mLeN_3 : ∀ t m, ∃ n ≥ m, CompatPerfectRingTheory_2.combBoxCondition Y n t := fun t m => by
    obtain ⟨n, hnm, rfl⟩ := hτ t m
    exact ⟨n, hnm, inrInProof_39 n⟩
  refine ⟨Ω, d, Y 0, Set.range Y, hX, Set.mem_range_self 0, ?_, ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩; exact hY i j
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ s t
    obtain ⟨n, hn, h⟩ := mLeN_3 (.comb i j s t) (i + j)
    exact ⟨Y (n + 1), Set.mem_range_self _, h (by omega) (by omega)⟩
  · rintro _ ⟨i, rfl⟩
    obtain ⟨n, hn, h⟩ := mLeN_3 (.adj i) i
    exact ⟨Y (n + 1), Set.mem_range_self _, h hn⟩
private theorem denseRangeInProof_5 : Dense (Set.range (NNRat.cast : ℚ≥0 → ℝ≥0)) := by
  refine dense_of_exists_between fun a b hab => ?_
  obtain ⟨q, haq, hqb⟩ := exists_rat_btwn (NNReal.coe_lt_coe.2 hab)
  have hq : (0 : ℚ) ≤ q := by exact_mod_cast a.2.trans haq.le
  refine ⟨_, ⟨⟨q, hq⟩, rfl⟩, ?_, ?_⟩ <;> rw [← NNReal.coe_lt_coe] <;>
    simpa using by assumption
section Mono
variable {M : FiniteMassSubmoduleSystem.{0} K} {a : Action (eventuallyFixingGL p) M} (hM : M.mass = 1) {X Y P P' : PointHyperplaneModel a}
include hM
private theorem compatPlace (h : ExpSymCondition X P) (e : Eqv X Y) : ExpSymCondition Y P :=
  ⟨h.compat.congr e ⟨rfl, rfl⟩, h.placeInProof, by rw [← e.S hM, h.eq, completionIdentity, completionIdentity, e.setoidInProof]⟩
private theorem smulMulIdentity_2 {l l' c c' : ℝ≥0} (h : ExpSymCondition (l • X) P) (h' : ExpSymCondition (l' • X) P')
    (hc : Compatible P P') (e : c * (p * l) = c' * l') : Le (c • P) (c' • P') := by
  have up := (h.le hM).2.smul c
  have down := (h'.le hM).1.smul c'
  rw [PointHyperplaneModel.mulIdentity_29, PointHyperplaneModel.mulIdentity_29, mul_assoc c, e, ← PointHyperplaneModel.mulIdentity_29] at up
  exact up.trans down (hc.smul c c')
private theorem castNeZeroOutGe {l l' : ℝ≥0} (h : ExpSymCondition (l • X) P) (h' : ExpSymCondition (l' • X) P')
    (hc : Compatible P P')
    (sat : ∀ s t : ℚ≥0, ∃ Y Q : PointHyperplaneModel a, IsBoxSum ((s : ℝ≥0) • P) ((t : ℝ≥0) • P') Y ∧
      ExpSymCondition Y Q ∧ Compatible P Q ∧ Compatible P' Q)
    (h0 : 0 < l) (h₁ : l < l') (h₂ : l' < p * l) : Le P P' ∧ Le P' ((p : ℝ≥0) • P) := by
  have hp : (p : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hl' : l' ≠ 0 := (h0.trans h₁).ne'
  have hplImpl : p * l ≠ 0 := mul_ne_zero hp h0.ne'
  have lift : ∀ {Q : PointHyperplaneModel a}, Compatible P Q → Compatible ((p : ℝ≥0) • P) Q := fun hQ => by
    simpa only [PointHyperplaneModel.xIdentity_5] using hQ.smul p 1
  refine ⟨downActSmul hM h'.placeInProof h.placeInProof hc sat (θ := l' / (p * l)) ?_ ?_, ?_⟩
  · rwa [← mul_div_assoc, mul_div_mul_left _ _ hp, one_lt_div h0]
  · simpa only [PointHyperplaneModel.xIdentity_5] using smulMulIdentity_2 hM h h' hc (c := l' / (p * l)) (c' := 1)
      (by rw [one_mul, div_mul_cancel₀ _ hplImpl])
  refine downActSmul hM ((iffCastNeZeroOut hM).2 h.placeInProof) h'.placeInProof (lift hc).symm (θ := l / l') ?_ ?_ ?_
  · intro s t
    obtain ⟨Y, Q, hY, hQ, hPQ, hP'Q⟩ := sat (t * p) s
    refine ⟨Y, Q, ?_, hQ, hP'Q, lift hPQ⟩
    rw [PointHyperplaneModel.mulIdentity_29]
    simpa using hY.symm
  · rwa [← mul_div_assoc, one_lt_div (h0.trans h₁)]
  · exact smulMulIdentity_2 hM h' h hc.symm (by field_simp)
end Mono
theorem rangeNNRat {M : FiniteMassSubmoduleSystem.{0} K} {a : Action (eventuallyFixingGL p) M} (hM : M.mass = 1) {X : PointHyperplaneModel a}
    {𝒟 : Set (PointHyperplaneModel a)}
    (hX : X ∈ 𝒟) (hc : ∀ Y ∈ 𝒟, ∀ Z ∈ 𝒟, Compatible Y Z)
    (hs : ∀ Y ∈ 𝒟, ∀ Z ∈ 𝒟, ∀ s t : ℚ≥0, ∃ W ∈ 𝒟,
      IsBoxSum ((s : ℝ≥0) • Y) ((t : ℝ≥0) • Z) W)
    (hP : ∀ Y ∈ 𝒟, ∃ P ∈ 𝒟, ExpSymCondition Y P) : Nonempty (DenseDenseBaseToNNRealCoeData X) := by
  have pick : ∀ l : ℝ≥0, ∃ P ∈ 𝒟, ∀ q : ℚ≥0, (q : ℝ≥0) = l → ExpSymCondition (l • X) P := by
    intro l
    by_cases hl : ∃ q : ℚ≥0, (q : ℝ≥0) = l
    · obtain ⟨q, rfl⟩ := hl
      obtain ⟨W, hW, hsum⟩ := hs X hX X hX q 0
      obtain ⟨P, hdInProof, hWP⟩ := hP W hW
      have e := boxCondition_3 X q 0; rw [add_zero] at e
      refine ⟨P, hdInProof, fun _ _ => compatPlace hM hWP ?_⟩
      simp only [NNRat.cast_zero] at hsum
      exact ⟨hsum.2.1.trans e.2.1.symm, hsum.2.2.trans e.2.2.symm⟩
    · exact ⟨X, hX, fun q hq => (hl ⟨q, hq⟩).elim⟩
  choose P hdInProof hdimLe_2 using pick
  have hMem_6 : ∀ l ∈ Set.range (NNRat.cast : ℚ≥0 → ℝ≥0), ExpSymCondition (l • X) (P l) := by
    rintro _ ⟨q, rfl⟩; exact hdimLe_2 _ q rfl
  refine ⟨⟨_, denseRangeInProof_5, P, hMem_6, fun l _ => hc X hX _ (hdInProof l),
    fun l _ l' _ => hc _ (hdInProof l) _ (hdInProof l'),
    fun l hl l' hl' => castNeZeroOutGe hM (hMem_6 l hl) (hMem_6 l' hl') (hc _ (hdInProof l) _ (hdInProof l'))
      fun s t => ?_⟩⟩
  obtain ⟨W, hW, hsum⟩ := hs _ (hdInProof l) _ (hdInProof l') s t
  obtain ⟨Q, hQ, hWLePow⟩ := hP W hW
  exact ⟨W, Q, hsum, hWLePow, hc _ (hdInProof l) _ hQ, hc _ (hdInProof l') _ hQ⟩
theorem existsNullCondition_4 (O : FamIsClosedIInterData K (eventuallyFixingGL p)) (X : PointHyperplaneModel O.a) :
    ∃ (O' : FamIsClosedIInterData K (eventuallyFixingGL p)) (d : ZModSubAppLeComapData O.a O'.a) (X' : PointHyperplaneModel O'.a),
      d.NullCondition X X' ∧ Nonempty (SpectralRepresentation X') := by
  obtain ⟨O', d, X', 𝒟, hd, hX, hc, hs, hP⟩ := nullConditionMemBoxCondition O X
  exact ⟨O', d, X', hd, (rangeNNRat O'.one hX hc hs hP).elim fun P => P.outPrime O'.one⟩
end ArithmeticProofFramework.ResidueGeometry
