module

public import P.FrobeniusLocalAnalysis.IntegralBasisDigits.DisjointUnion
public import P.FrobeniusLocalAnalysis.IntegralBasisDigits.BasisOneLeCardLeHouseData
public import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData.RingHomSurjectiveAddMulDivLeftTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem zIdentity_57 {a M N : ℕ} [NeZero a] [NeZero M] (hN : N = a * M) {z z' : ZMod a} {h h' : ZMod M}
    (he : ((z.val + a * h.val : ℕ) : ZMod N) = ((z'.val + a * h'.val : ℕ) : ZMod N)) : z = z' ∧ h = h' := by
  subst hN
  have ha : 0 < a := Nat.pos_of_ne_zero (NeZero.ne a)
  have bound : ∀ (y : ZMod a) (k : ZMod M), y.val + a * k.val < a * M := fun y k => by
    have hy := ZMod.val_lt y
    have hk := ZMod.val_lt k
    calc y.val + a * k.val < a + a * k.val := by omega
      _ = a * (k.val + 1) := by ring
      _ ≤ a * M := Nat.mul_le_mul_left _ hk
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (bound z h), Nat.mod_eq_of_lt (bound z' h')] at he
  have hz : z.val = z'.val := by
    have := congrArg (· % a) he
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ZMod.val_lt z),
      Nat.mod_eq_of_lt (ZMod.val_lt z')] at this
    exact this
  have hh : h.val = h'.val := by
    have := congrArg (· / a) he
    simp only [Nat.add_mul_div_left _ _ ha, Nat.div_eq_of_lt (ZMod.val_lt z),
      Nat.div_eq_of_lt (ZMod.val_lt z'), zero_add] at this
    exact this
  exact ⟨ZMod.val_injective _ hz, ZMod.val_injective _ hh⟩

theorem finrankBoundEqZMod (E : LocalResolutionData L) (r : ℕ) {q : ℕ} (Y : MixedSampleSpace → expIdentity E.w.D q) (o : MixedSampleSpace) (j : E.w.D) :
    E.finrankBound r Y o j = ((Y o j).val : ZMod (E.P ^ r)) := by
  show (((E.w.linearIndependentMemSubmodule 1).repr (lieLeNorm (E.w.linearIndependentMemSubmodule 1) (Y o)) j : ℤ) : ZMod (E.P ^ r)) = _
  rw [reprIdentity]
  exact Int.cast_natCast _

theorem coeffIdentityGt (E : LocalResolutionData L) {ι : Type} [Fintype ι] [DecidableEq ι] (r e : ℕ)
    (X : MixedSampleSpace → expIdentity E.w.D (E.P ^ e * E.Υ ^ 2)) (Y : MixedSampleSpace → expIdentity E.w.D (E.P ^ e))
    (H : MixedSampleSpace → expIdentity E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) (T : ι → MixedSampleSpace → expIdentity E.w.D (E.P ^ e)) (hr : r ≤ e)
    (hU : IsUniformLocal (fun ω => (X ω, Y ω, H ω, fun z => T z ω))) :
    IsUniformLocal (pairVariables X fun ω => (E.coeffIdentity (E.submoduleExpIdentity_3 r Y H (E.P ^ e * E.Υ ^ 4)) X ω, fun z => T z ω)) := by
  have hN : E.P ^ e * E.Υ ^ 4 = E.P ^ r * (E.P ^ (e - r) * E.Υ ^ 4) := by
    rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hr]
  have hdvd : E.P ^ r ∣ E.P ^ e := pow_dvd_pow _ hr
  let g : ZMod (E.P ^ e) →+* ZMod (E.P ^ r) := ZMod.castHom hdvd (ZMod (E.P ^ r))
  have hg : Function.Surjective g := ZMod.ringHom_surjective g
  let explicitBounds_11 : expIdentity E.w.D (E.P ^ e) →+ expIdentity E.w.D (E.P ^ r) := AddMonoidHom.compLeft g.toAddMonoidHom E.w.D
  have hDiscrEqOne : Function.Surjective explicitBounds_11 := fun y =>
    ⟨fun c => (hg (y c)).choose, funext fun c => (hg (y c)).choose_spec⟩
  let f1 : expIdentity E.w.D (E.P ^ e * E.Υ ^ 2) × expIdentity E.w.D (E.P ^ e) × expIdentity E.w.D (E.P ^ (e - r) * E.Υ ^ 4) ×
      (ι → expIdentity E.w.D (E.P ^ e)) →+ expIdentity E.w.D (E.P ^ e * E.Υ ^ 2) × expIdentity E.w.D (E.P ^ r) ×
      expIdentity E.w.D (E.P ^ (e - r) * E.Υ ^ 4) × (ι → expIdentity E.w.D (E.P ^ e)) :=
    (AddMonoidHom.id _).prodMap (explicitBounds_11.prodMap (AddMonoidHom.id _))
  have hf1 : Function.Surjective f1 := by
    rintro ⟨x, y, h, t⟩
    obtain ⟨y', hy'⟩ := hDiscrEqOne y
    exact ⟨(x, y', h, t), by simp [f1, hy']⟩
  have h1 := IsUniformLocal.comp hU (cardEqFintypeCardCardSubtype f1 hf1)
  let φ : expIdentity E.w.D (E.P ^ e * E.Υ ^ 2) × expIdentity E.w.D (E.P ^ r) × expIdentity E.w.D (E.P ^ (e - r) * E.Υ ^ 4) ×
      (ι → expIdentity E.w.D (E.P ^ e)) → expIdentity E.w.D (E.P ^ e * E.Υ ^ 2) ×
      (expIdentity E.w.D (E.P ^ e * E.Υ ^ 4) × (ι → expIdentity E.w.D (E.P ^ e))) := fun q =>
    (q.1, fun j => (((q.2.1 j).val + E.P ^ r * (q.2.2.1 j).val : ℕ) : ZMod (E.P ^ e * E.Υ ^ 4)) +
      (((q.1 j).val : ℕ) : ZMod (E.P ^ e * E.Υ ^ 4)), q.2.2.2)
  have hφ : Function.Bijective φ := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, ?_⟩
    · rintro ⟨x, z, h, t⟩ ⟨x', z', h', t'⟩ he
      simp only [φ, Prod.mk.injEq] at he
      obtain ⟨rfl, hw, rfl⟩ := he
      have key : ∀ j, z j = z' j ∧ h j = h' j := fun j => by
        have hj := congrFun hw j
        exact zIdentity_57 hN (add_right_cancel hj)
      have hz : z = z' := funext fun j => (key j).1
      have hh : h = h' := funext fun j => (key j).2
      subst hz
      subst hh
      rfl
    · simp only [Fintype.card_prod, Fintype.card_fun, ZMod.card]
      rw [hN, mul_pow]
      ring
  have h2 := IsUniformLocal.comp h1 (uniqueApplySymmApply (Equiv.ofBijective φ hφ))
  convert h2 using 1
  funext ω
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  funext j
  show (((E.finrankBound r Y ω j).val + E.P ^ r * (H ω j).val : ℕ) : ZMod (E.P ^ e * E.Υ ^ 4)) +
      (((X ω j).val : ℕ) : ZMod (E.P ^ e * E.Υ ^ 4)) =
    (((g (Y ω j)).val + E.P ^ r * (H ω j).val : ℕ) : ZMod (E.P ^ e * E.Υ ^ 4)) +
      (((X ω j).val : ℕ) : ZMod (E.P ^ e * E.Υ ^ 4))
  rw [finrankBoundEqZMod]
  simp only [g, ZMod.castHom_apply, ZMod.cast_eq_val]

end ArtinLSeries.LocalResolutionData.RingHomSurjectiveAddMulDivLeftTheory

end
