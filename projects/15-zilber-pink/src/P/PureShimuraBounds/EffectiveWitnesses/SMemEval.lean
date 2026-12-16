import P.SpecialClosureComplexity.AdicRootDecompositions.MatrixAevalSubalgebra
import P.PureShimuraBounds.EffectiveWitnesses.SubmoduleIsHomogeneousCondition

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 3000
namespace PureShimuraBounds.NumberFieldFullCondition
open PureShimura

theorem ackBoundContainsSpecialLinear {S : EvenAevalIdentityValuationData} {D : Dt} {n R : ℕ} (h : submoduleInProof_61 S D n R) : CardConditionSpanBoundCondition S D n R := by
  obtain ⟨c, l, r, z, hz, -⟩ := h
  refine ⟨c, l, r, z, fun D ι X M a b c d e f => ?_⟩
  obtain ⟨⟨w, h1, h2, h3⟩, h4⟩ := hz D ι X M a b c d e f
  exact ⟨⟨w, h1, h2⟩, fun Ξ powerSeriesCoeff_13 => let ⟨s, 𝔇, _, _, h5, _⟩ := h3 Ξ powerSeriesCoeff_13; ⟨s, 𝔇, h5⟩, h4⟩
theorem ackBound_5 {R : ℕ} (b : ContainsSpecialLinearImpl R) : (ack 6)^[T.mvPolynomialInProof_3 8] R ≤ ack 8 R := by
  have t : ∀ c, (ack 6)^[c] R ≤ ack 7 (R + c) := fun c => by
    induction c with
    | zero => exact (lt_ack_right 7 R).le
    | succ c h => rw [Function.iterate_succ_apply', ← add_assoc, ack_succ_succ]; exact ack_mono_right 6 h
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (n := R) (by unfold ContainsSpecialLinearImpl at b; omega)
  have p : T.mvPolynomialInProof_3 8 ≤ 2 ^ r := le_trans (by norm_num [T.mvPolynomialInProof_3]) (Nat.pow_le_pow_right two_pos (show 2700 ≤ r by unfold ContainsSpecialLinearImpl at b; omega))
  have q := @Nat.lt_two_pow_self r
  rw [ack_succ_succ]
  refine (t _).trans (ack_mono_right 7 (le_trans ?_ (ack_mono_left r (show 3 ≤ 7 + 1 by decide))))
  generalize T.mvPolynomialInProof_3 8 = x at p
  show _ ≤ ack 3 r
  rw [ack_three, pow_add]; omega
theorem sMemEval (ty : SpecialClosureComplexity.AevalIdentitySubmoduleSubmodule) (el : SpecialClosureComplexity.topInProof_5) (derivationCondition_2 : E.DerivationCondition) (dimInProof_2 : F.LieValuationPrimesCondition) (aut : SiegelModularVarieties.F.SubfieldCountableCondition) (cn : AutomorphicForms.BasisAevalIdentityCondition) (up : SpecialClosureComplexity.MemPtsSubMembershipCondition_2) (isHomogeneousIdentity : SpecialClosureComplexity.SubmoduleCompletionBaseCondition)
    (fr : RangeGenCondition) {F : ℕ → ℕ} (g : submoduleCompletion F) (frameInProof_7 : ∀ R, ack 8 R ≤ F R) {S : EvenAevalIdentityValuationData} {D D' : Dt} {R : ℕ} (cr : InvariantKernel.PlaceValuationIdentityCondition D) (a : SizedSubringUnivDescPochhammerClass D R) (b : SizedSubringUnivDescPochhammerClass D' R)
    (polynomialMvPolynomial : ∀ n R', R ≤ R' → D.n ≤ n → n ≤ R' → CardConditionSpanBoundCondition S D n (F R')) :
    ∃ n ≤ F R, ∀ j R', R ≤ R' → j ≤ R' → IsUltrametricDistFderivIdentity (casesZero F R') (submoduleInProof_334 D D' n j) := by
  let _ : T.Sc := ⟨ack 6, ack_mono_right 6, fun _ => le_rfl⟩
  let _ : T.SizedImpl Dt := ⟨fun X => .subringLinearMap (SizedSubringUnivDescPochhammerClass X)⟩
  have : X.SizedSubringUnivDescPochhammerClass := ⟨fun X R (h : ∃ r ≤ R, SizedSubringUnivDescPochhammerClass X r) => h.elim fun _ h => ⟨h.2.sz.1.trans h.1, fun i j k =>
    (Int.natCast_natAbs _).ge.trans (Nat.cast_le.2 ((h.2.sz.2 i j k).trans h.1))⟩⟩
  have e : ∀ R', R ≤ R' → T.ValuationSubringValuationCondition (T.mvPolynomialInProof_3 8) R' ≤ F R' := fun R' l => (ackBound_5 (le_trans a.factorialBound l)).trans (frameInProof_7 R')
  have i : ∀ x, x ≤ F x := fun x => (lt_ack_right 8 x).le.trans (frameInProof_7 x)
  obtain ⟨c₁, l, h⟩ := (AdicIndexBounds.matrixAevalSubalgebra ty (fun X => .subringLinearMap (el X) fun R (h : ∃ r ≤ R, SizedSubringUnivDescPochhammerClass X r) => h.elim fun _ h =>
      h.2.existsLeNatAbs.imp fun _ x => ⟨x.1.trans (h.1.trans (T.rBound_3 _ _)), x.2⟩)
    (AdicIndexBounds.Ab.finInProof_13 cn up isHomogeneousIdentity fun n s => ⟨n * n * s + n + (n.factorial + 2 * n + (1 + n ^ 2 + 3 * n ^ 2)), (fr n).2.2.2.2 s⟩) derivationCondition_2 dimInProof_2 aut S
    D D' cr).matrixAckMembership (R := R) ⟨⟨R, le_rfl, a⟩, R, le_rfl, b⟩
  obtain ⟨c, k, r, z, w⟩ := polynomialMvPolynomial (max D.n c₁) (F R) (i R) (le_max_left _ _) (max_le (a.sz.1.trans (i R)) (le_trans l (e R le_rfl)))
  obtain ⟨n, l, h⟩ := (h c r z fun D ι Y M s k => w D ι Y M s (k.trans (le_max_right _ _))).matrixAckMembership (R := R) ⟨⟨R, le_rfl, a⟩, R, le_rfl, b⟩
  refine ⟨n, le_trans l (e R le_rfl), fun j R' p q => ?_⟩
  have u := (i R').trans (i _)
  exact ((h j).matrixAckMembership (R := F (F R')) ⟨⟨⟨⟨R, p.trans u, a⟩, R, p.trans u, b⟩, k.trans (g.mono (g.mono p))⟩, q.trans u⟩).imp fun c x =>
    ⟨le_trans x.1 ((e _ (p.trans u)).trans (Function.monotone_iterate_of_id_le i (by decide : 3 ≤ 99) R')), x.2⟩
end PureShimuraBounds.NumberFieldFullCondition
