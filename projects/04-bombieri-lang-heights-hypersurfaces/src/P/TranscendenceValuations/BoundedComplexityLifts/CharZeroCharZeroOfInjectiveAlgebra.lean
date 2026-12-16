import P.TranscendenceValuations.BoundedComplexityLifts.Grp
import P.TranscendenceValuations.BoundedComplexityLifts.KIdeal
import P.PureShimuraBounds.ZariskiClosureBounds.ExistsMemNotMemOfNcardLtNcardNotCountableUniv
set_option autoImplicit false
open MvPolynomial FunctionFieldHeights GrpLeadingCoeffNeZeroTheory
noncomputable section

namespace BoundedComplexity.K
namespace IntermediateFieldUncountable
variable {g : ℕ} {c : AlgebraicClosureCarrier}
theorem matrixInProof_334 (h : PureShimuraBounds.IsAlgebraicSubringCondition g c) : matrixInProof_2 (g + 2) c :=
  UniqueAlgEquivFinprodInductionTheory.matrixInProof_455 (h.imp fun _ a => ⟨a.1, a.2.1, fun i => by have := a.2.2.1 i; rw [Int.abs_eq_natAbs] at this; exact_mod_cast this, a.2.2.2⟩)
theorem memLiftsLiftsIffCoeffLifts (h : matrixInProof_2 g c) : PureShimuraBounds.IsAlgebraicSubringCondition (U 1 g) c := by
  obtain ⟨p, a, b, l, e⟩ := UniqueAlgEquivFinprodInductionTheory.matrixIffNatDegree.1 h
  have u : 2 ^ g ≤ U 1 g := ((PureShimuraBounds.primePadicAlgCl_2.arrIdentity le_rfl).trans (ack_le_ack (by omega) le_rfl : ack 4 g ≤ ack 6 g)).trans (addBound_171 (k := 1) (xIdentity_71 g).ge)
  refine ⟨p, a, b.trans (xBound_3 1 g), fun i => ?_, e⟩
  have : (p.coeff i).natAbs ≤ UniqueAlgEquivFinprodInductionTheory.expLeY p := by
    by_cases m : i ∈ p.support
    · exact Finset.single_le_sum (f := fun i => (p.coeff i).natAbs) (fun _ _ => Nat.zero_le _) m
    · simp [Polynomial.notMem_support_iff.1 m]
  rw [Int.abs_eq_natAbs]
  exact_mod_cast this.trans (l.trans u)
theorem valuationLePow (g : ℕ) : ack 4 (g + 18) + 2 ≤ U 2 g := by
  have := ack_strictMono_right 4 (show g + 18 < g + 19 by omega)
  have := ack_strictMono_right 4 (show g + 19 < g + 20 by omega)
  have : ack 4 (g + 20) ≤ U 2 g := (ack_le_ack (by omega) (le_trans (by omega) (addBound_56 0 g)) : ack 4 (g + 20) ≤ ack 6 (U 1 g)).trans
    (addBound_171 (k := 1) (c := 1) le_rfl)
  omega
end IntermediateFieldUncountable
open IntermediateFieldUncountable
theorem charZeroCharZeroOfInjectiveAlgebra_22 : IntermediateFieldUncountable := fun K σ _ _ _ _ _ g _ _ => by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap AlgebraicClosureCarrier K).injective
  have b := addBound_56 0 g
  have u : U 1 (g + 1) ≤ U 2 g := matrixInProof_45 (b := 0 + 1) (by omega)
  refine ⟨PureShimuraBounds.primePadicAlgCl_2.commuteIdentityImp (T := intermediateFieldInProof_43 K) (fun _ => PureShimuraBounds.primePadicAlgCl_2.subalgebraEqY) fun _ _ => PureShimuraBounds.primePadicAlgCl_2.coreEqY,
    PureShimuraBounds.primePadicAlgCl_2.commuteIdentityImp (T := intermediateFieldInProof_75 K) (fun w : {O : ValuationSubring K // O ≠ ⊤} => PureShimuraBounds.subringInProof_34.pderivGt (v := w.1.valuation))
      fun w w' : {O : ValuationSubring K // O ≠ ⊤} => PureShimuraBounds.subringInProof_34.sMemEval (PureShimuraBounds.subringInProof_34.oneLtValuation w.2) (PureShimuraBounds.subringInProof_34.oneLtValuation w'.2),
    fun _ => PureShimuraBounds.primePadicAlgCl_2.replaceAckMembership (T := intermediateFieldInProof_43 K) (fun _ => PureShimuraBounds.primePadicAlgCl_2.subalgebraEqY) (fun _ _ => PureShimuraBounds.primePadicAlgCl_2.coreEqY) fun _ => oneEqY_2, fun c h => ?_,
    fun c h => algebraMapIff_2.2 (memLiftsLiftsIffCoeffLifts h), fun S => ⟨fun h _ z _ z' e => h z z' fun P p => ?_, fun h z z' e => h () z () z' fun P Q p q => ?_⟩⟩
  · obtain ⟨c, rfl⟩ := pNeNatDegree (k := AlgebraicClosureCarrier) h
    exact ⟨c, matrixInProof_334 (algebraMapIff_2.1 h), rfl⟩
  · have t : ∀ P : MvPolynomial σ AlgebraicClosureCarrier, matrixInProof_9 (g + 1) P → PureShimuraBounds.matrixInProof_9 (U 2 g) (map (algebraMap AlgebraicClosureCarrier K) (rename (co K σ).symm P)) := fun P p =>
      have p := p.supportEqAlgebraMap (by omega) (co K σ).symm.injective
      matrixIff_4.2 ⟨p.1.trans ((xBound_3 1 _).trans u), fun m => PureShimuraBounds.AckLeAckLtAckRightTheory.subringMono (memLiftsLiftsIffCoeffLifts (p.2 m)) u⟩
    have : PureShimuraBounds.ev z _ = PureShimuraBounds.ev z _ ↔ PureShimuraBounds.ev z' _ = PureShimuraBounds.ev z' _ := e _ _ (t P (p.mono g.le_succ)) (t 0 (matrixMvPolynomial_10 (by omega)))
    rw [aevalIdentity_11, aevalIdentity_11, aevalIdentity_11, aevalIdentity_11] at this
    simpa [rename_rename] using this
  · have s := matrixAck p q
    obtain ⟨D, d⟩ := algebraMapIdentity_4 (k := AlgebraicClosureCarrier) s
    rw [← d, matrixIff_4] at s
    have := valuationLePow g
    have := e _ (matrixInProof_9.supportEqAlgebraMap (P := D) ⟨s.1.trans (by omega), fun m => (matrixInProof_334 (s.2 m)).mono this⟩ (by omega) (co K σ).injective)
    rw [← aevalIdentity_11, ← aevalIdentity_11, d, PureShimuraBounds.ev, PureShimuraBounds.ev, map_sub, map_sub, sub_eq_zero, sub_eq_zero] at this
    exact this
end BoundedComplexity.K
