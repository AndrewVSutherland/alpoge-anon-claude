module
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.PrimeAlgebraicNumbers
public import P.GaloisPrimeEstimates.ProfileRealization.DivLtIffLtMulValNatCast
public import P.GaloisPrimeEstimates.ResidueCoordinates.AddLeCard

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData.SumProductRightUnivProductUnivTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl.CoprimePowRightIffSplitTheory

section mvPolynomialInProof_6
variable {q m : ℕ} [NeZero q] [NeZero m]

def zModMatrix_4 (p : (ZMod m × Fin (q / m)) × ZMod q) : ZMod q :=
  if p.2.val < q / m * m then zMod_73 p.1 else p.2

theorem cardInProof_112 (c : ZMod q) :
    Fintype.card {p // zModMatrix_4 (q := q) (m := m) p = c} = q / m * m := by
  classical
  rw [Fintype.card_subtype, Finset.card_filter, ← Finset.univ_product_univ, Finset.sum_product_right]
  have hT : ∀ y : ZMod q, (∑ s : ZMod m × Fin (q / m), if zModMatrix_4 (s, y) = c then 1 else 0) =
      (if y.val < q / m * m then (if c.val < q / m * m then 1 else 0) else 0) +
        (if y = c then (if c.val < q / m * m then 0 else q / m * m) else 0) := by
    intro y
    by_cases h : y.val < q / m * m
    · have hyc : y = c → c.val < q / m * m := fun e => e ▸ h
      simp only [zModMatrix_4, h, ite_true]
      by_cases hc : c.val < q / m * m
      · have hs : ∀ s : ZMod m × Fin (q / m),
            (zMod_73 s = c) ↔ (((c.val : ZMod m), (⟨c.val / m, (Nat.div_lt_iff_lt_mul (NeZero.pos m)).2 hc⟩ :
              Fin (q / m))) = s) :=
          fun s => eq_comm.trans (zModIff_4 hc s).symm
        simp only [hs, Finset.sum_ite_eq, Finset.mem_univ, ite_true, hc]
        split_ifs <;> simp
      · have hs : ∀ s : ZMod m × Fin (q / m), zMod_73 s ≠ c := by
          rintro s rfl; exact hc (by rw [zModEqAdd_2]; exact addLtMul s)
        have hNeInProof : y ≠ c := fun e => hc (e ▸ h)
        simp [hs, hc, hNeInProof]
    · simp only [zModMatrix_4, h, ite_false]
      by_cases hyc : y = c
      · subst hyc
        simp only [h, ite_false, ite_true, zero_add]
        simp [Finset.card_univ, ZMod.card, Nat.mul_comm]
      · simp [hyc]
  rw [Finset.sum_congr rfl fun y _ => hT y, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ]
  simp only [Finset.mem_univ, ite_true]
  by_cases hc : c.val < q / m * m
  · simp only [hc, ite_true, Finset.sum_boole, Nat.cast_id, add_zero]
    have hl : (Finset.univ.filter fun y : ZMod q => y.val < q / m * m).card = q / m * m := by
      rw [← Fintype.card_subtype]; exact univIdentity_8
    simpa using hl
  · simp [hc]

def zMod_190 {D : Type} (p : (D → ZMod m × Fin (q / m)) × (D → ZMod q)) : D → ZMod q :=
  fun j => zModMatrix_4 (p.1 j, p.2 j)

theorem zMod_194 {D : Type} [Fintype D] [DecidableEq D] : SubmoduleCondition_3 (zMod_190 (q := q) (m := m) (D := D)) := by
  intro c
  let e : {p // zMod_190 (q := q) (m := m) p = c} ≃
      ((j : D) → {r : (ZMod m × Fin (q / m)) × ZMod q // zModMatrix_4 r = c j}) :=
    { toFun := fun p j => ⟨(p.1.1 j, p.1.2 j), congrFun p.2 j⟩
      invFun := fun r => ⟨(fun j => (r j).1.1, fun j => (r j).1.2), funext fun j => (r j).2⟩
      left_inv := fun p => rfl
      right_inv := fun r => rfl }
  rw [Nat.card_congr e, Nat.card_pi]
  simp only [Nat.card_eq_fintype_card, cardInProof_112, Fintype.card_prod, Fintype.card_pi, ZMod.card,
    Fintype.card_fin, Finset.prod_const, Finset.card_univ]
  rw [← mul_pow, ← mul_pow]
  ring

end mvPolynomialInProof_6

theorem zModIdentity_107 {O D : Type} [CommRing O] [Fintype D] [DecidableEq D] (b : Module.Basis D ℤ O) (a : ℕ) {q : ℕ}
    (x : expIdentity D q) : expIdentity_2 b a (lieLeNorm b x) = fun j => (((x j).val : ℕ) : ZMod a) := by
  funext j
  simp only [expIdentity_2, ZeroFreeHalfPlane.Field.lieLeNorm, map_sum, map_zsmul, Module.Basis.repr_self, Finsupp.coe_finsetSum,
    Finset.sum_apply, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp

end ArtinLSeries.LocalResolutionData.SumProductRightUnivProductUnivTheory

end
