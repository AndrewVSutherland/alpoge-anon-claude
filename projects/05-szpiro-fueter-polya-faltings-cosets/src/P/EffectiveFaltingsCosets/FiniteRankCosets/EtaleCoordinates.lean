module
public import P.EffectiveFaltingsCosets.GenericPointSpecialisation.ArithmeticAction

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.LiftCondition_5
open MvPolynomial

structure EtaleCoordinates (S : UltrafilterTendstoTendstoCharZero) (O : ValuationSubring S.E) : Type where
  o : Fin (S.r + 1)
  e : Fin (S.r + 1) → S.E
  mvPolynomialInProof_35 : S.ω.AevalCondition o e
  pointInProof_5 : (0 : S.G.Point S.E).SrcCompatAevalIffTgtData e
  integral : ∀ l, e l ∈ O
  add : ∀ (p q : S.G.Point S.E) x y (γ γ' : O.ValueGroup), p.SrcCompatAevalIffTgtData x → q.SrcCompatAevalIffTgtData y → x o = 1 → y o = 1 → γ < 1 →
    γ' < 1 → (∀ l, O.valuation (x l - e l) ≤ γ) → (∀ l, O.valuation (y l - e l) ≤ γ') →
    ∃ z, (p + q).SrcCompatAevalIffTgtData z ∧ z o = 1 ∧ ∀ l, O.valuation (z l - x l - y l + e l) ≤ γ * γ'

namespace EtaleCoordinates
variable {S : UltrafilterTendstoTendstoCharZero} {O : ValuationSubring S.E} (C : EtaleCoordinates S O)

def imLmEqReLm (Y : S.G.Point S.E) : Fin (S.r + 1) → S.E :=
  open Classical in if h : ∃ y, Y.SrcCompatAevalIffTgtData y ∧ y C.o = 1 then h.choose else C.e

def size (Y : S.G.Point S.E) : O.ValueGroup :=
  Finset.univ.sup' Finset.univ_nonempty fun l => O.valuation (C.imLmEqReLm Y l - C.e l)

def MatrixDerivationCondition (Y : S.G.Point S.E) : Prop :=
  ∃ y, Y.SrcCompatAevalIffTgtData y ∧ y C.o = 1 ∧ ∀ l, O.valuation (y l - C.e l) < 1

theorem yIdentity_19 {Y : S.G.Point S.E} {y} (hY : Y.SrcCompatAevalIffTgtData y) (hy : y C.o = 1) : C.imLmEqReLm Y = y := by
  have h : ∃ y, Y.SrcCompatAevalIffTgtData y ∧ y C.o = 1 := ⟨y, hY, hy⟩
  unfold imLmEqReLm
  rw [dif_pos h]
  obtain ⟨hz, hzo⟩ := h.choose_spec
  obtain ⟨u, -, hu⟩ := hz.existsAlgebraMapRange hY
  have hu1 : u = 1 := by simpa [hu, hzo] using hy
  rw [hu1, one_smul] at hu
  exact hu.symm

theorem MatrixDerivationCondition.hasImpl {Y : S.G.Point S.E} (h : C.MatrixDerivationCondition Y) : Y.SrcCompatAevalIffTgtData (C.imLmEqReLm Y) ∧ C.imLmEqReLm Y C.o = 1 := by
  obtain ⟨y, hY, hy, -⟩ := h
  rw [C.yIdentity_19 hY hy]
  exact ⟨hY, hy⟩

theorem sizeIffValuation (Y : S.G.Point S.E) (γ : O.ValueGroup) :
    C.size Y ≤ γ ↔ ∀ l, O.valuation (C.imLmEqReLm Y l - C.e l) ≤ γ := by
  simp [size, Finset.sup'_le_iff]

theorem sizeEqValuation (Y : S.G.Point S.E) : ∃ l, C.size Y = O.valuation (C.imLmEqReLm Y l - C.e l) := by
  obtain ⟨l, -, hl⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    fun l => O.valuation (C.imLmEqReLm Y l - C.e l)
  exact ⟨l, hl⟩

theorem MatrixDerivationCondition.sizeLtOne {Y : S.G.Point S.E} (h : C.MatrixDerivationCondition Y) : C.size Y < 1 := by
  obtain ⟨y, hY, hy, hl⟩ := h
  rw [size, Finset.sup'_lt_iff]
  intro l _
  rw [C.yIdentity_19 hY hy]
  exact hl l

theorem ltOfLeOfLtYIdentity {Y : S.G.Point S.E} {y} (hY : Y.SrcCompatAevalIffTgtData y) (hy : y C.o = 1) (h : C.size Y < 1) :
    C.MatrixDerivationCondition Y := by
  refine ⟨y, hY, hy, fun l => lt_of_le_of_lt ?_ h⟩
  rw [← C.yIdentity_19 hY hy]
  exact (C.sizeIffValuation Y _).1 le_rfl l

theorem yIdentityEq : C.imLmEqReLm 0 = C.e := C.yIdentity_19 C.pointInProof_5 C.mvPolynomialInProof_35.2.1

theorem sizeEqZero : C.size 0 = 0 := by
  refine le_antisymm ?_ zero_le'
  rw [sizeIffValuation, yIdentityEq]
  intro l
  simp

theorem MatrixDerivationCondition.yEqZero_10 {Y : S.G.Point S.E} (h : C.MatrixDerivationCondition Y) (h0 : C.size Y = 0) : Y = 0 := by
  obtain ⟨hY, -⟩ := h.hasImpl
  have he : C.imLmEqReLm Y = C.e := by
    funext l
    have hl := (C.sizeIffValuation Y 0).1 h0.le l
    exact sub_eq_zero.1 ((Valuation.zero_iff _).1 (le_antisymm hl zero_le'))
  rw [he] at hY
  exact hY.ext C.pointInProof_5

theorem valuationValuationLeOneIff_2 {u : S.G.Point S.E} (h : S.ArithmeticActionToGrpCondition O u 0) : C.MatrixDerivationCondition u := by
  obtain ⟨x, y, hx, hy, ⟨hxO, o', -, hOneIdentity_24⟩, hxy⟩ := h
  obtain ⟨c, -, rfl⟩ := C.pointInProof_5.existsAlgebraMapRange hy
  have he : ∀ l, O.valuation (C.e l) ≤ 1 := fun l => (O.valuation_le_one_iff _).2 (C.integral l)
  have hxl : ∀ l, O.valuation (x l) ≤ 1 := fun l => (O.valuation_le_one_iff _).2 (hxO l)
  have hMulEqZero_10 : C.e C.o = 1 := C.mvPolynomialInProof_35.2.1
  have hdiff : ∀ l, O.valuation (x l - c * C.e l) < 1 := fun l => by simpa using hxy l
  have hc : 1 ≤ O.valuation c := by
    by_contra hc
    push_neg at hc
    have h1 : O.valuation (c * C.e o') < 1 := by
      rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' (he o')) hc
    have h2 : O.valuation (x o') < 1 :=
      calc O.valuation (x o') = O.valuation ((x o' - c * C.e o') + c * C.e o') := by congr 1; ring
        _ ≤ max _ _ := Valuation.map_add _ _ _
        _ < 1 := max_lt (hdiff o') h1
    exact h2.ne hOneIdentity_24
  have hcoImpl : O.valuation (x C.o - c) < 1 := by simpa [hMulEqZero_10] using hdiff C.o
  have hxo : O.valuation (x C.o) = 1 := by
    have hxc : O.valuation (x C.o) = O.valuation c :=
      calc O.valuation (x C.o) = O.valuation ((x C.o - c) + c) := by congr 1; ring
        _ = O.valuation c := Valuation.map_add_eq_of_lt_right _ (lt_of_lt_of_le hcoImpl hc)
    exact le_antisymm (hxl _) (hxc ▸ hc)
  have hx0 : x C.o ≠ 0 := fun h0 => by simp [h0] at hxo
  refine ⟨(x C.o)⁻¹ • x, hx.smul (inv_ne_zero hx0), by simp [hx0], fun l => ?_⟩
  have hidImpl : ((x C.o)⁻¹ • x) l - C.e l = (x C.o)⁻¹ * ((x l - c * C.e l) - (x C.o - c) * C.e l) := by
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp
    ring
  rw [hidImpl, map_mul, map_inv₀, hxo, inv_one, one_mul]
  refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt (hdiff l) ?_)
  rw [map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_right' (he l)) hcoImpl

theorem MatrixDerivationCondition.valuationLeSize {Q : S.G.Point S.E} (h : C.MatrixDerivationCondition Q) (m : ℕ) : C.MatrixDerivationCondition (m • Q) ∧
    ∀ l, O.valuation (C.imLmEqReLm (m • Q) l - C.e l - m * (C.imLmEqReLm Q l - C.e l)) ≤ C.size Q * C.size Q := by
  obtain ⟨hQ, hIsOpenEqErase⟩ := h.hasImpl
  have hs := h.sizeLtOne
  have uniformPoints_2 : ∀ l, O.valuation (C.imLmEqReLm Q l - C.e l) ≤ C.size Q := (C.sizeIffValuation Q _).1 le_rfl
  have hss : C.size Q * C.size Q ≤ C.size Q := mul_le_of_le_one_left' hs.le
  induction m with
  | zero =>
    rw [zero_nsmul, C.yIdentityEq]
    refine ⟨⟨C.e, C.pointInProof_5, C.mvPolynomialInProof_35.2.1, fun l => by simp⟩, fun l => by simp⟩
  | succ m ih =>
    obtain ⟨hm, hml⟩ := ih
    obtain ⟨hM, hOrderOfEqP⟩ := hm.hasImpl
    have hvImpl : O.valuation (m : S.E) ≤ 1 := (O.valuation_le_one_iff _).2 (natCast_mem O m)
    have hx : ∀ l, O.valuation (C.imLmEqReLm (m • Q) l - C.e l) ≤ C.size Q := fun l =>
      calc O.valuation (C.imLmEqReLm (m • Q) l - C.e l)
          = O.valuation ((C.imLmEqReLm (m • Q) l - C.e l - m * (C.imLmEqReLm Q l - C.e l)) +
              m * (C.imLmEqReLm Q l - C.e l)) := by congr 1; ring
        _ ≤ max _ _ := Valuation.map_add _ _ _
        _ ≤ C.size Q := max_le ((hml l).trans hss)
            (by rw [map_mul]; exact (mul_le_of_le_one_left' hvImpl).trans (uniformPoints_2 l))
    obtain ⟨z, hz, hzo, hzlImpl⟩ := C.add (m • Q) Q _ _ (C.size Q) (C.size Q) hM hQ hOrderOfEqP hIsOpenEqErase hs hs hx uniformPoints_2
    rw [succ_nsmul, C.yIdentity_19 hz hzo]
    refine ⟨⟨z, hz, hzo, fun l => ?_⟩, fun l => ?_⟩
    · refine lt_of_le_of_lt ?_ hs
      calc O.valuation (z l - C.e l)
          = O.valuation ((z l - C.imLmEqReLm (m • Q) l - C.imLmEqReLm Q l + C.e l) +
              ((C.imLmEqReLm (m • Q) l - C.e l) + (C.imLmEqReLm Q l - C.e l))) := by congr 1; ring
        _ ≤ max _ _ := Valuation.map_add _ _ _
        _ ≤ C.size Q := max_le ((hzlImpl l).trans hss)
            ((Valuation.map_add _ _ _).trans (max_le (hx l) (uniformPoints_2 l)))
    · push_cast
      calc O.valuation (z l - C.e l - (m + 1) * (C.imLmEqReLm Q l - C.e l))
          = O.valuation ((z l - C.imLmEqReLm (m • Q) l - C.imLmEqReLm Q l + C.e l) +
              (C.imLmEqReLm (m • Q) l - C.e l - m * (C.imLmEqReLm Q l - C.e l))) := by congr 1; ring
        _ ≤ max _ _ := Valuation.map_add _ _ _
        _ ≤ _ := max_le (hzlImpl l) (hml l)

theorem MatrixDerivationCondition.sizeLeMax_3 {Q : S.G.Point S.E} (h : C.MatrixDerivationCondition Q) (m : ℕ) :
    C.size (m • Q) ≤ max (O.valuation (m : S.E)) (C.size Q) * C.size Q := by
  obtain ⟨-, hml⟩ := EtaleCoordinates.MatrixDerivationCondition.valuationLeSize C h m
  rw [sizeIffValuation]
  intro l
  have uniformPoints_2 := (C.sizeIffValuation Q _).1 le_rfl l
  calc O.valuation (C.imLmEqReLm (m • Q) l - C.e l)
      = O.valuation ((C.imLmEqReLm (m • Q) l - C.e l - m * (C.imLmEqReLm Q l - C.e l)) +
          m * (C.imLmEqReLm Q l - C.e l)) := by congr 1; ring
    _ ≤ max _ _ := Valuation.map_add _ _ _
    _ ≤ _ := max_le ((hml l).trans (mul_le_mul' (le_max_right _ _) le_rfl))
        (by rw [map_mul]; exact mul_le_mul' (le_max_left _ _) uniformPoints_2)

end EtaleCoordinates
end Corollaries.LogCotangent.LiftCondition_5
