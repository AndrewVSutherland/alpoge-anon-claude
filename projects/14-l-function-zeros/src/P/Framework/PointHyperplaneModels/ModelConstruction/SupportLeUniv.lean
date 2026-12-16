module

public import P.Framework.PointHyperplaneModels.ModelAxioms.Isomorphic

@[expose] public section

open Filter Module Submodule
open scoped NNReal
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.Top
open RadialMetricAction
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : FiniteMassSubmoduleSystem.{0} K} {a : Action (eventuallyFixingGL p) M}
  {Q : SubDegLowFlagData a}
def supportLeUniv (Q : SubDegLowFlagData a) (B : submoduleAddSubmonoid p) : M.F := haveI : Nonempty M.F := ⟨0⟩; Classical.epsilon (BotStepLinesCases Q B)

variable {B B' C : submoduleAddSubmonoid p} {ξ : M.F} {d : FpSpace p}
theorem epsilonSpec (Q : SubDegLowFlagData a) (B : submoduleAddSubmonoid p) [FiniteDimensional (ZMod p) B] : BotStepLinesCases Q B (supportLeUniv Q B) :=
  Classical.epsilon_spec (cardNeZero Q B)

variable (hQ : Q.AtTopHQCondition)
include hQ
theorem botEqZero_5 : supportLeUniv Q ⊥ = 0 := (epsilonSpec Q ⊥).isomorphicImpl hQ .bot
theorem epsilonSpecIsomorphicEq [FiniteDimensional (ZMod p) B] (hd : d ∉ B) :
    supportLeUniv Q (aevalNeIdeal d ⊔ B) = Q.F d ⊞₂ supportLeUniv Q B := by
  exact (epsilonSpec Q _).isomorphicImpl hQ ((epsilonSpec Q B).step hd)
theorem finiteDimensionalZModEq_2 (hd : d ≠ 0) : supportLeUniv Q (aevalNeIdeal d) = Q.F d := by
  simpa [botEqZero_5 hQ] using epsilonSpecIsomorphicEq hQ (B := ⊥) (by simpa using hd)
theorem toLinearMapIdentity_3 (g : eventuallyFixingGL p) (B : submoduleAddSubmonoid p) [FiniteDimensional (ZMod p) B] :
    a.smul g (supportLeUniv Q B) = supportLeUniv Q (B.map g.1.toLinearMap) := by
  exact ((epsilonSpec Q B).map g).isomorphicImpl hQ (epsilonSpec Q _)
theorem powEqFinrank_3 (B : submoduleAddSubmonoid p) [FiniteDimensional (ZMod p) B] :
    radius (supportLeUniv Q B) ^ 2 = sNeMass Q * finrank (ZMod p) B := (epsilonSpec Q B).powEqFinrank hQ
theorem matrixBound_213 [FiniteDimensional (ZMod p) B] (le : C ≤ B) {t : ℝ}
    (ht : ∀ u ∈ B, u ≠ 0 → t ≤ conePairing ξ (Q.F u)) :
    conePairing ξ (supportLeUniv Q C) - t * finrank (ZMod p) C ≤ conePairing ξ (supportLeUniv Q B) - t * finrank (ZMod p) B := by
  refine submoduleFgIffFiniteDimensional (P := fun D => conePairing ξ (supportLeUniv Q C) - t * finrank (ZMod p) C ≤
    conePairing ξ (supportLeUniv Q D) - t * finrank (ZMod p) D) le le_rfl fun D d basisDerivation_2 dBImpl derivationInProof_6 ih => ?_
  have := Submodule.finiteDimensional_of_le basisDerivation_2
  rw [epsilonSpecIsomorphicEq hQ derivationInProof_6, finrankIdentity_9 derivationInProof_6]
  linarith [matrixBound ξ (Q.F d) (supportLeUniv Q D), ht d dBImpl (dNeZero derivationInProof_6)]
theorem matrixEqFinrank_2 [FiniteDimensional (ZMod p) B] (le : C ≤ B) :
    conePairing (supportLeUniv Q C) (supportLeUniv Q B) = sNeMass Q * finrank (ZMod p) C := by
  have := Submodule.finiteDimensional_of_le le
  have lines := (epsilonSpec Q B).finrankZModMem hQ
  have up := matrixBound_213 hQ le lines
  rw [matrixEqPow, powEqFinrank_3 hQ, sub_self] at up
  linarith [(epsilonSpec Q C).finrankBound_24 fun u hu u0 => lines u (le hu) u0, matrixIdentity (supportLeUniv Q C) (supportLeUniv Q B)]
theorem finrankLeMatrix [FiniteDimensional (ZMod p) B] [FiniteDimensional (ZMod p) B'] (le : C ≤ B)
    (le' : C ≤ B') : sNeMass Q * finrank (ZMod p) C ≤ conePairing (supportLeUniv Q B) (supportLeUniv Q B') := by
  have h := matrixBound_213 hQ le' (ξ := supportLeUniv Q B) (t := 0) fun u _ u0 =>
    (matrixIdentity _ _).trans_ge ((epsilonSpec Q B).valueNonneg_140 u0)
  linarith [matrixEqFinrank_2 hQ le, matrixIdentity (supportLeUniv Q C) (supportLeUniv Q B)]
theorem coordInProof_8 {n n' : M.F} (h : L2Filtration.IsOpposite n n') (hk : ∀ i, L2Filtration.PairingsCancelOnSteps n n' (Q.F (e p i)))
    (s : Finset ℕ) : L2Filtration.PairingsCancelOnSteps n n' (supportLeUniv Q (coordImpl p s)) := by
  induction s using Finset.induction_on with
  | empty => rw [coordEqBot, botEqZero_5 hQ]; exact (h.sEqStep _).2 (evalIff_2 _ _)
  | insert i s hi ih =>
    rw [coordIdentity_6, epsilonSpecIsomorphicEq hQ (coordIff_2.not.2 hi)]
    exact (h.sEqStep _).2 (IdealIndRenameBindData.box h ((h.sEqStep _).1 (hk i)) ((h.sEqStep _).1 ih))
omit hQ in
theorem eqOrNeFix {G : PointHyperplaneModel a} (h : Q.AtTopCondition_3 G) (i : ℕ) : G.IsBalancedAt 0 (Q.F (e p i)) := by
  obtain hi | hi := lt_or_ge i 2
  · interval_cases i; exacts [h.1, h.2]
  let g := subgroupZMod_5 p 1 i
  have ⟨e0, s0⟩ : g.1 (e p 0) = e p 0 ∧ toLinearMapOnePoint g (coordFunctional p 0) = coordFunctional p 0 := by
    simp [g, subgroupZMod_5, Equiv.swap_apply_of_ne_of_ne zero_ne_one (by omega : 0 ≠ i)]
  rw [toLinearMapOnePoint] at s0
  have e1 : g.1 (e p 1) = e p i := by simp [g, subgroupZMod_5]
  change L2Filtration.PairingsCancelOnSteps (G.F (e p 0)) (G.H (coordFunctional p 0)) _
  rw [← e0, ← s0, ← e1, ← G.smul_F g _ (valueNeZero_3 0), ← G.smul_H g _ (eventuallyGtAtTopMono 0),
    ← Q.subgroupZMod_4 g _ (valueNeZero_3 1)]
  exact (coneInProof_4 _ _).2 h.2

end ArithmeticProofFramework.ResidueGeometry.Top
