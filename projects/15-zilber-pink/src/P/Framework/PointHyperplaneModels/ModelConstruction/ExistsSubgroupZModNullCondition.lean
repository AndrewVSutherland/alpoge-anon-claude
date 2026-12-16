module

public import P.Framework.PointHyperplaneModels.ModelConstruction.CombBoxCondition

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.CompatPerfectRingTheory_2
open RadialMetricAction IsCompleteCAT0 PointHyperplaneModel

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
theorem valuedLeMultiplicative (S : ∀ n, mvPolynomialInProof_2 K p n) (d : ∀ n, ZModSubAppLeComapData (S n).O.a (S (n + 1)).O.a)
    (aevalIff_3 : ∀ n, ∀ i ≤ n, (d n).NullCondition ((S n).G i) ((S (n + 1)).G i)) :
    ∃ (Ω : FamIsClosedIInterData K (eventuallyFixingGL p)) (l : ∀ n, ZModSubAppLeComapData (S n).O.a Ω.a) (Y : ℕ → PointHyperplaneModel Ω.a),
      ∀ n, ∀ i ≤ n, (l n).NullCondition ((S n).G i) (Y i) := by
  obtain ⟨Ω, l, hl, hip⟩ := evalEqTotalDegree (fun n ↦ (S n).O) d
  have up : ∀ i n, i ≤ n → radius (((S n).G i).f 0) = radius (((S i).G i).f 0) ∧
      (l n).linearMapIff (((S n).G i).f 0) = (l i).linearMapIff (((S i).G i).f 0) ∧
      (l n).linearMapIff (((S n).G i).h 0) = (l i).linearMapIff (((S i).G i).h 0) := fun i n h ↦ by
    induction n, h using Nat.le_induction with
    | base => exact ⟨rfl, rfl, rfl⟩
    | succ n h ih => rw [(aevalIff_3 n i h).1, (aevalIff_3 n i h).2, hl, hl, ZModSubAppLeComapData.linearMapIff, matrixIdentityLipschitzWithEq]; exact ih
  have keep : ∀ i, (l i).DifferentiableOnIccCondition ((S i).G i) := fun i ↦ matrixIdentityTop _ _ <|
    hip i (fun m ↦ ((S m).G i).f 0) (fun m ↦ ((S m).G i).h 0) _ fun m hm ↦ ⟨(aevalIff_3 m i hm).1,
      (aevalIff_3 m i hm).2, (matrixIdentity_21 ((S m).G i).antipodal).2.1.trans (by rw [(up i m hm).1])⟩
  exact ⟨Ω, l, fun i ↦ ((S i).G i).map (l i) (keep i),
    fun n i h ↦ ⟨(up i n h).2.1.symm, (up i n h).2.2.symm⟩⟩

variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] [IsAlgClosed K]
theorem combBoxCondition.nullCondition {n : ℕ} {S : mvPolynomialInProof_2 K p (n + 1)} {t : SubmoduleSystemSubElimInrDepthData} (h : combBoxCondition S.G n t)
    {Ω : FamIsClosedIInterData K (eventuallyFixingGL p)} {l : ZModSubAppLeComapData S.O.a Ω.a} {Y : ℕ → PointHyperplaneModel Ω.a}
    (hl : ∀ i ≤ n + 1, l.NullCondition (S.G i) (Y i)) : combBoxCondition Y n t := by
  cases t
  exacts [fun a b ↦ boxCondition_6 (h a b) ((hl _ a.step).smul _) ((hl _ b.step).smul _)
    (hl _ le_rfl), fun a ↦ (h a).nullCondition S.O.one (hl _ a.step) (hl _ le_rfl)]

theorem existsSubgroupZModNullCondition (O : FamIsClosedIInterData K (eventuallyFixingGL p)) (X : PointHyperplaneModel O.a) (τ : ℕ → SubmoduleSystemSubElimInrDepthData) :
    ∃ (Ω : FamIsClosedIInterData K (eventuallyFixingGL p)) (d : ZModSubAppLeComapData O.a Ω.a) (Y : ℕ → PointHyperplaneModel Ω.a), d.NullCondition X (Y 0) ∧
      (∀ i j, Compatible (Y i) (Y j)) ∧ ∀ n, combBoxCondition Y n (τ n) := by
  choose T e aevalIff_3 done using fun n (S : mvPolynomialInProof_2 K p n) ↦ S.polynomialIdentity_2
  let S : ∀ n, mvPolynomialInProof_2 K p n := fun n ↦
    Nat.rec ⟨O, fun _ ↦ X, fun _ _ _ _ ↦ X.topConstSmul⟩ (fun n S ↦ T n S (τ n)) n
  obtain ⟨Ω, l, Y, h⟩ := valuedLeMultiplicative S (fun n ↦ e n (S n) (τ n)) fun n ↦ aevalIff_3 n (S n) (τ n)
  refine ⟨Ω, l 0, Y, h 0 0 le_rfl, fun i j ↦ ?_, fun n ↦ (done n _ _).nullCondition (h (n + 1))⟩
  have a : i ≤ i + j := le_self_add
  exact ((h _ i a).topBoxCondition (h _ j le_add_self) ((S _).compat i a j le_add_self)).1

end ArithmeticProofFramework.ResidueGeometry.CompatPerfectRingTheory_2
