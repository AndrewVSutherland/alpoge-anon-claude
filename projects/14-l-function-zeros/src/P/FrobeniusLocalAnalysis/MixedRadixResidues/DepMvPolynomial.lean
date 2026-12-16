module
public import P.FrobeniusLocalAnalysis.MixedRadixResidues.FinrankBoundIdentity

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace IsGaloisNeZeroTheory_3.NatCastZmodValPropTheory_2

theorem succLtOfLeOfLtLt {m k N : ℕ} [NeZero m] [NeZero k] (hN : N = m * k) {a a' : ZMod m} {h h' : ZMod k}
    (e : ((a.val + m * h.val : ℕ) : ZMod N) = ((a'.val + m * h'.val : ℕ) : ZMod N)) : a = a' ∧ h = h' := by
  have hlt : ∀ (b : ZMod m) (g : ZMod k), b.val + m * g.val < N := by
    intro b g
    have hb := ZMod.val_lt b
    have hg := ZMod.val_lt g
    rw [hN]
    calc b.val + m * g.val < m + m * g.val := by omega
      _ = m * (g.val + 1) := by ring
      _ ≤ m * k := Nat.mul_le_mul_left _ hg
  have e' := congrArg ZMod.val e
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (hlt a h), Nat.mod_eq_of_lt (hlt a' h')] at e'
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have h1 : a.val = a'.val := by
    have := congrArg (· % m) e'
    simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ZMod.val_lt a), Nat.mod_eq_of_lt (ZMod.val_lt a')]
      using this
  rw [h1] at e'
  have h2 : h.val = h'.val := Nat.eq_of_mul_eq_mul_left hm (Nat.add_left_cancel e')
  exact ⟨ZMod.val_injective _ h1, ZMod.val_injective _ h2⟩

def expIdentityTop (E : LocalResolutionData L) (ι : Type) (r : ℕ) :
    (ι → expIdentity E.w.D (E.P ^ r)) × (ι → expIdentity E.w.D (E.localResolutionData r)) → (ι → expIdentity E.w.D E.top) :=
  fun p i j => (((p.1 i j).val + E.P ^ r * (p.2 i j).val : ℕ) : ZMod E.top)

theorem bijectiveInProof_6 (E : LocalResolutionData L) (ι : Type) [Fintype ι] [DecidableEq ι] {r : ℕ}
    (hr : r ≤ ⌈E.Z ^ 5⌉₊) : Function.Bijective (expIdentityTop E ι r) := by
  have : NeZero (E.P ^ r) := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun p p' e => ?_, ?_⟩
  · have hij : ∀ i j, p.1 i j = p'.1 i j ∧ p.2 i j = p'.2 i j := fun i j =>
      succLtOfLeOfLtLt (topEqPow_2 E hr) (congrFun (congrFun e i) j)
    exact Prod.ext (funext fun i => funext fun j => (hij i j).1) (funext fun i => funext fun j => (hij i j).2)
  · simp only [Fintype.card_prod, Fintype.card_pi, ZMod.card, Finset.prod_const, Finset.card_univ]
    rw [topEqPow_2 E hr, mul_pow, mul_pow]

def zMod_39 (E : LocalResolutionData L) {ι : Type} [Fintype ι] (G : Matrix ι ι ℤ) (r : ℕ) {naturalInProof_52 : ι → ℕ}
    (hD : ∀ i, E.P ^ r ∣ naturalInProof_52 i) : (∀ i, expIdentity E.w.D (naturalInProof_52 i)) →+ (ι → expIdentity E.w.D (E.P ^ r)) where
  toFun d i j := ∑ l, G i l • ZMod.castHom (hD l) (ZMod (E.P ^ r)) (d l j)
  map_zero' := by
    funext i j
    simp
  map_add' d d' := by
    funext i j
    simp only [Pi.add_apply, map_add, smul_add, Finset.sum_add_distrib]

theorem zModIdentity_101 (E : LocalResolutionData L) {ι : Type} [Fintype ι] (G : Matrix ι ι ℤ) (r : ℕ) {naturalInProof_52 : ι → ℕ}
    [∀ i, NeZero (naturalInProof_52 i)] (hD : ∀ i, E.P ^ r ∣ naturalInProof_52 i) (D : ∀ i, MixedSampleSpace → expIdentity E.w.D (naturalInProof_52 i)) (i : ι) (o : MixedSampleSpace) :
    E.submoduleExpIdentity_6 G r D i o = zMod_39 E G r hD (fun l => D l o) i := by
  funext j
  simp only [LocalResolutionData.submoduleExpIdentity_6, zMod_39, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Finset.sum_apply, Pi.smul_apply,
    ReduceCtorEqCastEqValTheory.finrankBoundEqZMod, zModIdentity_70 (hD _)]

theorem surjectiveZMod (E : LocalResolutionData L) {ι : Type} [Fintype ι] [DecidableEq ι] (G : Matrix ι ι ℤ) (r : ℕ)
    {naturalInProof_52 : ι → ℕ} [∀ i, NeZero (naturalInProof_52 i)] (hD : ∀ i, E.P ^ r ∣ naturalInProof_52 i) (hG : G.det = 1) :
    Function.Surjective (zMod_39 E G r hD) := by
  have : NeZero (E.P ^ r) := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩
  intro a
  refine ⟨fun l j => (((∑ m, G.adjugate l m • a m j).val : ℕ) : ZMod (naturalInProof_52 l)), ?_⟩
  funext i j
  simp only [zMod_39, AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_natCast, ZMod.natCast_zmod_val, Finset.smul_sum,
    smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul]
  have hm : ∀ m, ∑ l, G i l * G.adjugate l m = (G * G.adjugate) i m := fun m => (Matrix.mul_apply).symm
  simp only [hm, Matrix.mul_adjugate, hG, one_smul, Matrix.one_apply, ite_smul, zero_smul, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte]

def zMod_125 {ι D Y : Type} {mvPolynomialGt_2 naturalInProof_52 : ι → ℕ} :
    (∀ i, D → ZMod (mvPolynomialGt_2 i)) × ((∀ i, D → ZMod (naturalInProof_52 i)) × Y) ≃ (∀ i, D → ZMod (mvPolynomialGt_2 i)) × ((∀ i, D → ZMod (naturalInProof_52 i)) × Y)
    where
  toFun p := (fun i j => p.1 i j - (((p.2.1 i j).val : ℕ) : ZMod (mvPolynomialGt_2 i)), p.2)
  invFun p := (fun i j => p.1 i j + (((p.2.1 i j).val : ℕ) : ZMod (mvPolynomialGt_2 i)), p.2)
  left_inv p := by simp
  right_inv p := by simp

def depMvPolynomial_2 {A B : Type} [AddCommGroup B] (f : A → B) : A × B ≃ A × B where
  toFun p := (p.1, p.2 + f p.1)
  invFun p := (p.1, p.2 - f p.1)
  left_inv p := by simp
  right_inv p := by simp

end IsGaloisNeZeroTheory_3.NatCastZmodValPropTheory_2

end ArtinLSeries.LocalResolutionData

end
