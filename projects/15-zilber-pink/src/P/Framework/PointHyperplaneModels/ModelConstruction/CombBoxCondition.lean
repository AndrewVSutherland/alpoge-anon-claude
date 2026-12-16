module

public import P.Framework.PointHyperplaneModels.ModelConstruction.AlgebraMapEqIsUnit

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.CompatPerfectRingTheory_2
open RadialMetricAction IsCompleteCAT0 PointHyperplaneModel

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
section Images
variable {M N : FiniteMassSubmoduleSystem.{0} K} {a : Action (eventuallyFixingGL p) M} {b : Action (eventuallyFixingGL p) N}
theorem boxCondition_6 {d : ZModSubAppLeComapData a b} {X Y Z : PointHyperplaneModel a} {X' Y' Z' : PointHyperplaneModel b} (h : IsBoxSum X Y Z)
    (hX : d.NullCondition X X') (hY : d.NullCondition Y Y') (hZImpl : d.NullCondition Z Z') : IsBoxSum X' Y' Z' := by
  have hc := (hX.topBoxCondition hY h.1).1
  have hs := hX.mprInProof hY h (boxConditionBox hc)
  exact ⟨hc, hZImpl.1.trans hs.1.symm, hZImpl.2.trans hs.2.symm⟩
theorem matrixIdentityTop (d : ZModSubAppLeComapData a b) (X : PointHyperplaneModel a)
    (h : conePairing (d.linearMapIff (X.f 0)) (d.linearMapIff (X.h 0)) = -radius (X.f 0) ^ 2) : d.DifferentiableOnIccCondition X :=
  valueEqZero_68 (by rw [ZModSubAppLeComapData.linearMapIff, ZModSubAppLeComapData.linearMapIff, matrixIdentityLipschitzWithEq, matrixIdentityLipschitzWithEq, (matrixIdentity_21 X.antipodal).1])
    (by rw [h, ZModSubAppLeComapData.linearMapIff, matrixIdentityLipschitzWithEq])
end Images

inductive SubmoduleSystemSubElimInrDepthData : Type
  | comb (i j : ℕ) (s t : ℚ≥0)
  | adj (i : ℕ)
  deriving Countable
instance : Nonempty SubmoduleSystemSubElimInrDepthData := ⟨.adj 0⟩
theorem tIdentity_10 : ∃ τ : ℕ → SubmoduleSystemSubElimInrDepthData, ∀ t m, ∃ n ≥ m, τ n = t := by
  obtain ⟨f, hf⟩ := exists_surjective_nat SubmoduleSystemSubElimInrDepthData
  refine ⟨fun n => f n.unpair.1, fun t m => ?_⟩
  obtain ⟨k, rfl⟩ := hf t
  exact ⟨Nat.pair k m, Nat.right_le_pair k m, by simp⟩

structure mvPolynomialInProof_2 (K : Type) [Field K] (p : ℕ) [Fact p.Prime] (n : ℕ) : Type 1 where
  O : FamIsClosedIInterData K (eventuallyFixingGL p)
  G : ℕ → PointHyperplaneModel O.a
  compat : ∀ i ≤ n, ∀ j ≤ n, Compatible (G i) (G j)
section Snoc
variable {M : FiniteMassSubmoduleSystem.{0} K} {a : Action (eventuallyFixingGL p) M} {G : ℕ → PointHyperplaneModel a} {n : ℕ} {W : PointHyperplaneModel a}
def iteEqLeftIteEqRight (G : ℕ → PointHyperplaneModel a) (n : ℕ) (W : PointHyperplaneModel a) (i : ℕ) : PointHyperplaneModel a := if i ≤ n then G i else W
theorem iteEqLeftIteEqRightEq_4 {i : ℕ} (h : i ≤ n) : iteEqLeftIteEqRight G n W i = G i := ite_eq_left h
theorem addEqW_2 : iteEqLeftIteEqRight G n W (n + 1) = W := ite_eq_right (Nat.not_succ_le_self n)
theorem unfoldExacts_4 (h : ∀ i ≤ n, ∀ j ≤ n, Compatible (G i) (G j)) (hW : ∀ i ≤ n, Compatible (G i) W)
    (i j : ℕ) : Compatible (iteEqLeftIteEqRight G n W i) (iteEqLeftIteEqRight G n W j) := by
  unfold iteEqLeftIteEqRight; split_ifs with hi hj hj
  exacts [h i hi j hj, hW i hi, (hW j hj).symm, W.topConstSmul]
private theorem topSmulStep {X Y : PointHyperplaneModel a} (h : Compatible X Y) (s : ℝ≥0) : Compatible (s • X) Y :=
  ⟨Y.antipodal.smulStep h.1 s, Y.antipodal.smulStep h.2.1 s, Y.antipodal.smulStep h.2.2.1 s,
    Y.antipodal.smulStep h.2.2.2 s⟩
end Snoc

variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
def combBoxCondition {M : FiniteMassSubmoduleSystem.{0} K} {a : Action (eventuallyFixingGL p) M} (G : ℕ → PointHyperplaneModel a) (n : ℕ) : SubmoduleSystemSubElimInrDepthData → Prop
  | .comb i j s t => i ≤ n → j ≤ n → IsBoxSum ((s : ℝ≥0) • G i) ((t : ℝ≥0) • G j) (G (n + 1))
  | .adj i => i ≤ n → ExpSymCondition (G i) (G (n + 1))
private theorem nullConditionBound {n : ℕ} (S : mvPolynomialInProof_2 K p n) (W : PointHyperplaneModel S.O.a) (hW : ∀ i ≤ n, Compatible (S.G i) W)
    (t : SubmoduleSystemSubElimInrDepthData) (h : combBoxCondition (iteEqLeftIteEqRight S.G n W) n t) : ∃ (T : mvPolynomialInProof_2 K p (n + 1)) (d : ZModSubAppLeComapData S.O.a T.O.a),
      (∀ i ≤ n, d.NullCondition (S.G i) (T.G i)) ∧ combBoxCondition T.G n t :=
  ⟨⟨S.O, iteEqLeftIteEqRight S.G n W, fun i _ j _ => unfoldExacts_4 S.compat hW i j⟩, (SubAppZModLeComapData.reflImpl _).valueNonnegPolynomialLe,
    fun i hi => by dsimp only; rw [iteEqLeftIteEqRightEq_4 hi]; exact ⟨rfl, rfl⟩, h⟩
variable [IsAlgClosed K]
theorem mvPolynomialInProof_2.polynomialIdentity_2 {n : ℕ} (S : mvPolynomialInProof_2 K p n) (t : SubmoduleSystemSubElimInrDepthData) : ∃ (T : mvPolynomialInProof_2 K p (n + 1)) (d : ZModSubAppLeComapData S.O.a T.O.a),
    (∀ i ≤ n, d.NullCondition (S.G i) (T.G i)) ∧ combBoxCondition T.G n t := by
  cases t with
  | comb i j s t =>
    by_cases hij : i ≤ n ∧ j ≤ n
    · have hc := (S.compat i hij.1 j hij.2).smul (s : ℝ≥0) (t : ℝ≥0)
      refine nullConditionBound S (PointHyperplaneModel.box _ _ hc) (fun k hk => ?_) _ fun _ _ => ?_
      · exact ((boxConditionBox hc).topBoxCondition (topSmulStep (S.compat i hij.1 k hk) _)
          (topSmulStep (S.compat j hij.2 k hk) _)).symm
      · rw [addEqW_2, iteEqLeftIteEqRightEq_4 hij.1, iteEqLeftIteEqRightEq_4 hij.2]; exact boxConditionBox hc
    · exact nullConditionBound S (S.G 0) (fun k hk => S.compat k hk 0 n.zero_le) _
        fun hi hj => (hij ⟨hi, hj⟩).elim
  | adj i =>
    by_cases hi : i ≤ n
    · obtain ⟨O', d, G', P, hd, hP, hHomogeneousIdentity⟩ := algebraMapEqIsUnit S.O (fun k : Fin (n + 1) => S.G k) (fun k l =>
        S.compat k (Nat.le_of_lt_succ k.2) l (Nat.le_of_lt_succ l.2)) ⟨i, Nat.lt_succ_of_le hi⟩
      refine ⟨⟨O', fun k => if hk : k < n + 1 then G' ⟨k, hk⟩ else P, fun k _ l _ => ?_⟩, d,
        fun k hk => ?_, fun _ => ?_⟩
      · split_ifs with hk hl hl
        exacts [((hd ⟨k, hk⟩).topBoxCondition (hd ⟨l, hl⟩)
          (S.compat k (Nat.le_of_lt_succ hk) l (Nat.le_of_lt_succ hl))).1, hP ⟨k, hk⟩,
          (hP ⟨l, hl⟩).symm, P.topConstSmul]
      · dsimp only; rw [dite_eq_left (Nat.lt_succ_of_le hk)]
        exact hd ⟨k, Nat.lt_succ_of_le hk⟩
      · dsimp only; rw [dite_eq_left (Nat.lt_succ_of_le hi), dite_eq_right (lt_irrefl _)]
        exact hHomogeneousIdentity
    · exact nullConditionBound S (S.G 0) (fun k hk => S.compat k hk 0 n.zero_le) _ fun h => (hi h).elim

end ArithmeticProofFramework.ResidueGeometry.CompatPerfectRingTheory_2
