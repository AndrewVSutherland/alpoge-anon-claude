module
public import P.GaloisPrimeEstimates.ResidueCoordinates.BasisRepr

@[expose] public section

noncomputable section
open scoped NumberField
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ZeroFreeHalfPlane.Field

namespace CardFilterValLtMeasureRealBiUnionTheory

def ackMembership {M : ℕ} (M₀ : ℕ) (p : ZMod M × ZMod M₀) : ZMod M₀ :=
  if p.1.val < M₀ then (p.1.val : ZMod M₀) else p.2

def map {D : Type} {M : ℕ} (M₀ : ℕ) (p : expIdentity D M × expIdentity D M₀) : expIdentity D M₀ :=
  fun j => ackMembership M₀ (p.1 j, p.2 j)

def idealAbsNorm_10 {M M₀ : ℕ} [NeZero M] [NeZero M₀] (h : M₀ ≤ M) (c : ZMod M₀) :
    {p : ZMod M × ZMod M₀ // ackMembership M₀ p = c} ≃ ZMod M where
  toFun p := if p.1.1.val < M₀ then (p.1.2.val : ZMod M) else p.1.1
  invFun z := if hz : z.val < M₀ then
      ⟨((c.val : ZMod M), (z.val : ZMod M₀)), by
        have hc : (c.val : ZMod M).val = c.val := ZMod.val_cast_of_lt ((ZMod.val_lt c).trans_le h)
        simp only [ackMembership, hc, ZMod.val_lt c, if_true, ZMod.natCast_zmod_val]⟩
    else ⟨(z, c), by simp only [ackMembership, hz, if_false]⟩
  left_inv p := by
    rcases p with ⟨⟨x, y⟩, hp⟩
    simp only [ackMembership] at hp
    by_cases hx : x.val < M₀
    · rw [if_pos hx] at hp
      have hy : (y.val : ZMod M).val = y.val := ZMod.val_cast_of_lt ((ZMod.val_lt y).trans_le h)
      have hcx : c.val = x.val := by rw [← hp, ZMod.val_cast_of_lt hx]
      simp only [hx, if_true, hy, ZMod.val_lt y, dif_pos, hcx, ZMod.natCast_zmod_val]
    · rw [if_neg hx] at hp
      simp only [hx, if_false, dif_neg, not_false_eq_true, hp]
  right_inv z := by
    by_cases hz : z.val < M₀
    · have hc : (c.val : ZMod M).val = c.val := ZMod.val_cast_of_lt ((ZMod.val_lt c).trans_le h)
      have hz' : ((z.val : ZMod M₀)).val = z.val := ZMod.val_cast_of_lt hz
      simp only [hz, dif_pos, hc, ZMod.val_lt c, if_true, hz', ZMod.natCast_zmod_val]
    · simp only [hz, dif_neg, not_false_eq_true, if_false]

def expIdentityZMod_2 {D : Type} {M M₀ : ℕ} (c : expIdentity D M₀) :
    {p : expIdentity D M × expIdentity D M₀ // map M₀ p = c} ≃ ∀ j, {p : ZMod M × ZMod M₀ // ackMembership M₀ p = c j} where
  toFun p j := ⟨(p.1.1 j, p.1.2 j), congrFun p.2 j⟩
  invFun f := ⟨(fun j => (f j).1.1, fun j => (f j).1.2), funext fun j => (f j).2⟩
  left_inv p := rfl
  right_inv f := rfl

theorem cardEqFintypeCardCardCongr {D : Type} [Fintype D] [DecidableEq D] {M M₀ : ℕ} [NeZero M] [NeZero M₀] (h : M₀ ≤ M) :
    SubmoduleCondition_3 (map (D := D) (M := M) M₀) := by
  classical
  intro c
  rw [Nat.card_eq_fintype_card, Fintype.card_congr (expIdentityZMod_2 c), Fintype.card_pi,
    Finset.prod_congr rfl fun j _ => Fintype.card_congr (idealAbsNorm_10 h (c j))]
  simp [Fintype.card_prod, Fintype.card_fun, ZMod.card, Finset.prod_const]

theorem univEqSub_3 {M M₀ : ℕ} [NeZero M] (h : M₀ ≤ M) :
    (Finset.univ.filter fun z : ZMod M => M₀ ≤ z.val).card = M - M₀ := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne M)
  have h1 : (Finset.univ.filter fun z : Fin (n + 1) => (z : ℕ) < M₀).card = M₀ := by
    rw [Fin.card_filter_val_lt]
    omega
  have h2 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (n + 1))))
    (fun z : Fin (n + 1) => (z : ℕ) < M₀)
  simp only [Finset.card_univ, Fintype.card_fin, not_lt] at h2
  show (Finset.univ.filter fun z : Fin (n + 1) => M₀ ≤ (z : ℕ)).card = _
  omega

theorem univEqSub_2 {M M₀ : ℕ} [NeZero M] (h : M₀ ≤ M) [DecidablePred fun z : ZMod M => M₀ ≤ z.val] :
    (Finset.univ.filter fun z : ZMod M => M₀ ≤ z.val).card = M - M₀ := by
  convert univEqSub_3 h

end CardFilterValLtMeasureRealBiUnionTheory

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]

theorem expIdentityLeCard_7 (b : Module.Basis D ℤ (𝓞 L)) {M M₀ : ℕ} [NeZero M] [NeZero M₀] (h : M₀ ≤ M) (X : MixedSampleSpace → expIdentity D M)
    (hX : IsUniformLocal X) :
    ∃ X' : MixedSampleSpace → expIdentity D M₀, IsUniformLocal X' ∧
      eventProbability (fun o => lieLeNorm b (X o) ≠ lieLeNorm b (X' o)) ≤ (Fintype.card D : ℝ) * ((M : ℝ) - M₀) / M := by
  classical
  obtain ⟨Y, hY, hYX⟩ := ArithmeticProofFramework.ResidueGeometry.isRatLeSqrt (expIdentity D M₀) hX.1
  have hP : IsUniformLocal (pairVariables X Y) := ArithmeticProofFramework.ResidueGeometry.indepIff.2 ⟨hX, hY, hYX.symm⟩
  have hU : IsUniformLocal (fun o => CardFilterValLtMeasureRealBiUnionTheory.map M₀ (X o, Y o)) := IsUniformLocal.comp hP (CardFilterValLtMeasureRealBiUnionTheory.cardEqFintypeCardCardCongr h)
  refine ⟨fun o => CardFilterValLtMeasureRealBiUnionTheory.map M₀ (X o, Y o), hU, ?_⟩
  have hsub : ∀ o, lieLeNorm b (X o) ≠ lieLeNorm b (CardFilterValLtMeasureRealBiUnionTheory.map M₀ (X o, Y o)) → ∃ j ∈ (Finset.univ : Finset D),
      M₀ ≤ (X o j).val := by
    intro o hNeInProof
    by_contra hallImpl
    push_neg at hallImpl
    apply hNeInProof
    unfold ZeroFreeHalfPlane.Field.lieLeNorm
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj := hallImpl j (Finset.mem_univ j)
    simp only [CardFilterValLtMeasureRealBiUnionTheory.map, CardFilterValLtMeasureRealBiUnionTheory.ackMembership, if_pos hj, ZMod.val_cast_of_lt hj]
  have hcoord : ∀ j, eventProbability (fun o => M₀ ≤ (X o j).val) = ((M : ℝ) - M₀) / M := by
    intro j
    have hEvalAddMonoidHomIdentity : IsUniformLocal (fun o => X o j) :=
      IsUniformLocal.comp hX (cardEqFintypeCardCardSubtype (Pi.evalAddMonoidHom (fun _ : D => ZMod M) j) fun z => ⟨fun _ => z, rfl⟩)
    rw [ArithmeticProofFramework.ResidueGeometry.AbsSubLeExpectEqSumDivCardTheory.indepGtExpectCongrGt hEvalAddMonoidHomIdentity (fun z : ZMod M => M₀ ≤ z.val), Finset.expect_eq_sum_div_card]
    simp only [Finset.card_univ, ZMod.card]
    congr 1
    have hs : (∑ i : ZMod M, if M₀ ≤ i.val then (1 : ℝ) else 0) = (M : ℝ) - M₀ := by
      rw [Finset.sum_boole, CardFilterValLtMeasureRealBiUnionTheory.univEqSub_2 h, Nat.cast_sub h]
    convert hs
  calc eventProbability (fun o => lieLeNorm b (X o) ≠ lieLeNorm b (CardFilterValLtMeasureRealBiUnionTheory.map M₀ (X o, Y o)))
      ≤ eventProbability (fun o => ∃ j ∈ (Finset.univ : Finset D), M₀ ≤ (X o j).val) := ArithmeticProofFramework.ResidueGeometry.AbsSubLeExpectEqSumDivCardTheory.measureRealMonoSubmoduleLe hsub
    _ ≤ ∑ j ∈ (Finset.univ : Finset D), eventProbability (fun o => M₀ ≤ (X o j).val) := by
        unfold ArithmeticProofFramework.ResidueGeometry.eventProbability
        have hsetImpl : {ω : MixedSampleSpace | ∃ j ∈ (Finset.univ : Finset D), M₀ ≤ (X ω j).val} =
            ⋃ j ∈ (Finset.univ : Finset D), {ω | M₀ ≤ (X ω j).val} := by
          ext ω
          simp
        rw [hsetImpl]
        exact MeasureTheory.measureReal_biUnion_finset_le _ _
    _ = (Fintype.card D : ℝ) * ((M : ℝ) - M₀) / M := by
        simp only [hcoord, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

end ZeroFreeHalfPlane.Field.QuantitativeImpl
