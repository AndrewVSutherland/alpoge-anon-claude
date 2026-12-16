module

public import P.GaloisPrimeEstimates.ResidueCoordinates.SumBound
public import P.FrobeniusLocalAnalysis.IntegralBasisDigits.BasisOneLeCardLeHouseData
public import P.GaloisPrimeEstimates.ResidueCoordinates.ZModBound

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped BigOperators
namespace ZeroFreeHalfPlane.Field.PushNegValAddOfLtTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ZeroFreeHalfPlane.Field MulAddModSelfRightAddMulModSelfTheory

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D]

theorem addBound_361 (P Q : MixedSampleSpace → Prop) : eventProbability (fun ω => P ω ∨ Q ω) ≤ eventProbability P + eventProbability Q := by
  have h := sumBound_3 (fun (i : Bool) ω => if i then P ω else Q ω)
  have e : (fun ω => ∃ i : Bool, (if i then P ω else Q ω)) = fun ω => P ω ∨ Q ω := by
    funext ω
    apply propext
    constructor
    · rintro ⟨i, hi⟩
      cases i
      · exact Or.inr (by simpa using hi)
      · exact Or.inl (by simpa using hi)
    · rintro (h | h)
      · exact ⟨true, by simpa using h⟩
      · exact ⟨false, by simpa using h⟩
  rw [e] at h
  simpa [Fintype.sum_bool, add_comm] using h

theorem evalAddMonoidHomZModGt_8 {n : ℕ} [NeZero n] {E : MixedSampleSpace → expIdentity D n} (hE : IsUniformLocal E) (j : D) :
    IsUniformLocal (fun ω => E ω j) :=
  IsUniformLocal.comp hE (cardEqFintypeCardCardSubtype (Pi.evalAddMonoidHom (fun _ : D => ZMod n) j) fun z => ⟨fun _ => z, rfl⟩)

theorem zModIdentity_127 (b : Module.Basis D ℤ O) {q hLogBound_2 : ℕ} [NeZero q] [NeZero hLogBound_2] {z : ZMod q}
    {u : ZMod hLogBound_2} {s : ℤ} {B : ℕ} (hs : s.natAbs ≤ B) (h1 : B ≤ u.val) (h2 : u.val + B < hLogBound_2)
    (h3 : z.val + hLogBound_2 < q) :
    ((z + ((u.val : ℤ) : ZMod q) - (s : ZMod q)).val : ℤ) = (z.val : ℤ) + ((u - (s : ZMod hLogBound_2)).val : ℤ) := by
  have hs1 : -(B : ℤ) ≤ s := by omega
  have hs2Impl : s ≤ (B : ℤ) := by omega
  have toFunFinsupp : u - (s : ZMod hLogBound_2) = (((u.val : ℤ) - s : ℤ) : ZMod hLogBound_2) := by
    push_cast
    rw [ZMod.natCast_zmod_val]
  have eXImpl : z + ((u.val : ℤ) : ZMod q) - (s : ZMod q) = (((z.val : ℤ) + ((u.val : ℤ) - s) : ℤ) : ZMod q) := by
    push_cast
    rw [ZMod.natCast_zmod_val]
    ring
  have hLogLeU : ((hLogBound_2 : ℕ) : ℤ) > 0 := by exact_mod_cast NeZero.pos hLogBound_2
  rw [toFunFinsupp, eXImpl, ZMod.val_intCast, ZMod.val_intCast]
  rw [Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega)]

theorem addLeCard_7 (b : Module.Basis D ℤ O) {q hLogBound_2 : ℕ} [NeZero q] [NeZero hLogBound_2]
    {Z X : MixedSampleSpace → expIdentity D q} {U : MixedSampleSpace → expIdentity D hLogBound_2} {t : MixedSampleSpace → O} (hZImpl : IsUniformLocal Z) (hU : IsUniformLocal U)
    (hX : ∀ ω, X ω = Z ω + expIdentity_2 b q (lieLeNorm b (U ω)) - expIdentity_2 b q (t ω)) {B : ℕ}
    (hB : ∀ ω, univSup_2 b (t ω) ≤ B) :
    eventProbability (fun ω => lieLeNorm b (X ω) ≠ lieLeNorm b (Z ω) + lieLeNorm b (U ω - expIdentity_2 b hLogBound_2 (t ω))) ≤
      (Fintype.card D : ℝ) * (2 * (B : ℝ) / hLogBound_2 + (hLogBound_2 : ℝ) / q) := by
  classical
  set A : D → MixedSampleSpace → Prop := fun j ω =>
    (U ω j).val < B ∨ (hLogBound_2 ≤ (U ω j).val + B ∨ q ≤ (Z ω j).val + hLogBound_2) with hA
  have hsub : ∀ ω, lieLeNorm b (X ω) ≠ lieLeNorm b (Z ω) + lieLeNorm b (U ω - expIdentity_2 b hLogBound_2 (t ω)) → ∃ j, A j ω := by
    intro ω hUnivGtGood
    by_contra hc
    push_neg at hc
    apply hUnivGtGood
    apply b.repr.injective
    ext j
    obtain ⟨g1, g2, continuousLinearMapInProof⟩ : B ≤ (U ω j).val ∧ (U ω j).val + B < hLogBound_2 ∧ (Z ω j).val + hLogBound_2 < q := by
      have := hc j
      simp only [hA, not_or, not_lt, not_le] at this
      exact ⟨this.1, this.2.1, this.2.2⟩
    have hs : (b.repr (t ω) j).natAbs ≤ B :=
      le_trans (Finset.le_sup (f := fun j => (b.repr (t ω) j).natAbs) (Finset.mem_univ j)) (hB ω)
    rw [map_add, Finsupp.add_apply, reprIdentity b, reprIdentity b, reprIdentity b, hX ω]
    have key := zModIdentity_127 b (z := Z ω j) hs g1 g2 continuousLinearMapInProof
    simpa [expIdentity_2, reprIdentity b, Pi.sub_apply, Pi.add_apply] using key
  have hcoord : ∀ j, eventProbability (A j) ≤ 2 * (B : ℝ) / hLogBound_2 + (hLogBound_2 : ℝ) / q := by
    intro j
    have a1 := ZeroFreeHalfPlane.MulModMulRightOfPredOrTheory.zModCardLe (evalAddMonoidHomZModGt_8 hU j) B
    have a2 := ZeroFreeHalfPlane.MulModMulRightOfPredOrTheory.addBound_112 (evalAddMonoidHomZModGt_8 hU j) B
    have a3 := ZeroFreeHalfPlane.MulModMulRightOfPredOrTheory.addBound_112 (evalAddMonoidHomZModGt_8 hZImpl j) hLogBound_2
    have oneMemPow := addBound_361 (fun ω => (U ω j).val < B) (fun ω => hLogBound_2 ≤ (U ω j).val + B ∨ q ≤ (Z ω j).val + hLogBound_2)
    have powBoundInProof := addBound_361 (fun ω => hLogBound_2 ≤ (U ω j).val + B) (fun ω => q ≤ (Z ω j).val + hLogBound_2)
    have e : (2 * (B : ℝ) / hLogBound_2) = (B : ℝ) / hLogBound_2 + (B : ℝ) / hLogBound_2 := by ring
    rw [e]
    exact oneMemPow.trans (by linarith)
  calc eventProbability (fun ω => lieLeNorm b (X ω) ≠ lieLeNorm b (Z ω) + lieLeNorm b (U ω - expIdentity_2 b hLogBound_2 (t ω)))
      ≤ eventProbability (fun ω => ∃ j, A j ω) := ArithmeticProofFramework.ResidueGeometry.AbsSubLeExpectEqSumDivCardTheory.measureRealMonoSubmoduleLe hsub
    _ ≤ ∑ j, eventProbability (A j) := sumBound_3 A
    _ ≤ ∑ _j : D, (2 * (B : ℝ) / hLogBound_2 + (hLogBound_2 : ℝ) / q) := Finset.sum_le_sum fun j _ => hcoord j
    _ = (Fintype.card D : ℝ) * (2 * (B : ℝ) / hLogBound_2 + (hLogBound_2 : ℝ) / q) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end ZeroFreeHalfPlane.Field.PushNegValAddOfLtTheory
