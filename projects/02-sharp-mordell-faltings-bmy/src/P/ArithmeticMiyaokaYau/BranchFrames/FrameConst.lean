import P.ArithmeticMiyaokaYau.BranchFrames.AuxNatCast
import P.CurvesOverFunctionFields.RepartitionDuality.ValuationIdentityDistinct

noncomputable section

namespace Arithmetic.Parshin.DataImpl

open Module FunctionFieldCurves IntermediateField SpecialisationHeights UnivFilterCondition Filter DynamicalSetting Val
open scoped Classical NNReal

variable {k K : Type} [Field k] [Field K] [Algebra k K]

def SrcCompatAevalIffTgtData (y : PlaceImpl k K) (a : K) (c : k) : Prop := y.oneLeFinrank 0 a ∧ y.val a = c

variable [IrreducibleSubmoduleCondition k K] (cl : CardInjectiveSupportMonomialPrimes) {y : PlaceImpl k K} {a a' : K} {c c' : k}
include cl

theorem formsIffCoeff {X : Frame k K} {w : ℕ} : a ∈ X.R w 0 ↔ ∀ y : PlaceImpl k K, y.oneLeFinrank (-(w * X.K y)) a := by
  rw [Frame.R, cl.placeCondition]
  simp

theorem SrcCompatAevalIffTgtData.const (c : k) : SrcCompatAevalIffTgtData y (algebraMap k K c) c :=
  ⟨y.algebraMapInProof_4 cl.ratFunc c, y.algebraMapEqC cl.unfoldVAdd cl.addValuationWithTop cl.ratFunc cl.ratFunc_2 c⟩

theorem SrcCompatAevalIffTgtData.add (h : SrcCompatAevalIffTgtData y a c) (h' : SrcCompatAevalIffTgtData y a' c') : SrcCompatAevalIffTgtData y (a + a') (c + c') :=
  ⟨cl.addValuationWithTop k K y 0 _ _ h.1 h'.1, by rw [y.addNePadicValRat cl.unfoldVAdd cl.addValuationWithTop cl.ratFunc cl.ratFunc_2 h.1 h'.1, h.2, h'.2]⟩

theorem SrcCompatAevalIffTgtData.mul (h : SrcCompatAevalIffTgtData y a c) (h' : SrcCompatAevalIffTgtData y a' c') : SrcCompatAevalIffTgtData y (a * a') (c * c') :=
  ⟨by simpa using y.algebraMapInProof_3 cl.unfoldVAdd h.1 h'.1,
    by rw [y.algebraMapInProof_2 cl.unfoldVAdd cl.addValuationWithTop cl.ratFunc cl.ratFunc_2 h.1 h'.1, h.2, h'.2]⟩

theorem SrcCompatAevalIffTgtData.smul (h : SrcCompatAevalIffTgtData y a c) (e : k) : SrcCompatAevalIffTgtData y (e • a) (e * c) := by
  rw [Algebra.smul_def]
  exact (SrcCompatAevalIffTgtData.const cl e).mul cl h

theorem SrcCompatAevalIffTgtData.existsCharZeroIsAlgClosed (h : SrcCompatAevalIffTgtData y a c) : SrcCompatAevalIffTgtData y (-a) (-c) := by simpa using h.smul cl (-1)

theorem SrcCompatAevalIffTgtData.intermediateFieldGt (h : SrcCompatAevalIffTgtData y a c) (h' : SrcCompatAevalIffTgtData y a' c') : SrcCompatAevalIffTgtData y (a - a') (c - c') := by
  simpa [sub_eq_add_neg] using h.add cl (h'.existsCharZeroIsAlgClosed cl)

theorem SrcCompatAevalIffTgtData.mprInProof {ι : Type} (s : Finset ι) {f : ι → K} {g : ι → k} (h : ∀ i ∈ s, SrcCompatAevalIffTgtData y (f i) (g i)) :
    SrcCompatAevalIffTgtData y (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  induction s using Finset.induction_on with
  | empty => simpa using SrcCompatAevalIffTgtData.const cl (y := y) 0
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (by simp)).add cl (ih fun j hj => h j (by simp [hj]))

theorem SrcCompatAevalIffTgtData.inlMemInr {ι : Type} (s : Finset ι) {f : ι → K} {g : ι → k} (h : ∀ i ∈ s, SrcCompatAevalIffTgtData y (f i) (g i)) :
    SrcCompatAevalIffTgtData y (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  induction s using Finset.induction_on with
  | empty => simpa using SrcCompatAevalIffTgtData.const cl (y := y) 1
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (h i (by simp)).mul cl (ih fun j hj => h j (by simp [hj]))

theorem SrcCompatAevalIffTgtData.pow (h : SrcCompatAevalIffTgtData y a c) (n : ℕ) : SrcCompatAevalIffTgtData y (a ^ n) (c ^ n) := by
  simpa using SrcCompatAevalIffTgtData.inlMemInr cl (Finset.range n) fun _ _ => h

theorem SrcCompatAevalIffTgtData.leTransZeroLeOne (h : y.oneLeFinrank 1 (a - algebraMap k K c)) : SrcCompatAevalIffTgtData y a c :=
  ⟨by simpa using cl.addValuationWithTop k K y 0 _ _ (y.leTransInProof zero_le_one h) (y.algebraMapInProof_4 cl.ratFunc c),
    y.aevalEqC cl.unfoldVAdd cl.addValuationWithTop cl.ratFunc cl.ratFunc_2 h⟩

theorem SrcCompatAevalIffTgtData.oneLeFinrank (h : SrcCompatAevalIffTgtData y a c) : y.oneLeFinrank 1 (a - algebraMap k K c) := h.2 ▸ cl.ratFunc_2 k K y a h.1

theorem SrcCompatAevalIffTgtData.fderivIdentity (h : SrcCompatAevalIffTgtData y a c) (hc : c ≠ 0) : SrcCompatAevalIffTgtData y a⁻¹ c⁻¹ := by
  have ha : a ≠ 0 := by
    rintro rfl
    exact hc (h.2.symm.trans (by simpa using (SrcCompatAevalIffTgtData.const cl (y := y) 0).2))
  have h0 : y.oneLeFinrank 0 a⁻¹ := by
    rw [y.valuationIdentityIff (inv_ne_zero ha), y.orderIdentity cl.unfoldVAdd ha]
    by_contra h1
    exact hc (h.2.symm.trans (SrcCompatAevalIffTgtData.leTransZeroLeOne cl (by simpa using (y.valuationIdentityIff ha).mpr (by omega))).2)
  have h1 := (h.mul cl ⟨h0, rfl⟩).2
  rw [mul_inv_cancel₀ ha, show y.val (1 : K) = 1 by simpa using (SrcCompatAevalIffTgtData.const cl (y := y) 1).2] at h1
  exact ⟨h0, eq_inv_of_mul_eq_one_right h1.symm⟩

theorem SrcCompatAevalIffTgtData.valuationEqOne_2 (h : ¬y.oneLeFinrank 0 a) : SrcCompatAevalIffTgtData y a⁻¹ 0 := by
  have ha : a ≠ 0 := fun e => h (.inl e)
  rw [y.valuationIdentityIff ha] at h
  exact SrcCompatAevalIffTgtData.leTransZeroLeOne cl (by simpa using (y.valuationIdentityIff (inv_ne_zero ha)).mpr (by rw [y.orderIdentity cl.unfoldVAdd ha]; omega))

theorem algebraMapSucc {n : ℤ} (h : y.oneLeFinrank n a) (m : ℕ) : y.oneLeFinrank (m * n) (a ^ m) := by
  induction m with
  | zero => simpa using y.algebraMapInProof_4 cl.ratFunc 1
  | succ m ih => simpa [pow_succ, add_mul] using y.algebraMapInProof_3 cl.unfoldVAdd ih h

theorem SrcCompatAevalIffTgtData.endInProof_2 {X : Frame k K} (h : SrcCompatAevalIffTgtData y X.x c) {s : ℕ} (b : Fin s → k) : SrcCompatAevalIffTgtData y (endInProof_2 X b) (∏ i, (c - b i)) :=
  SrcCompatAevalIffTgtData.inlMemInr cl _ fun i _ => h.intermediateFieldGt cl (.const cl (b i))

theorem valuationIdentityExistsLe (X : Frame k K) (h : y.oneLeFinrank 0 a) : y.oneLeFinrank (-X.K y) (X.D a) := by
  have hz := y.evalIdentity_6 cl.ratFunc_3
  obtain ⟨h1, h2⟩ := X.valuationIdentityDistinct cl.ratFunc cl.frameCondition cl.derivationCondition cl.ratFunc_9 y hz
  have h3 := (cl.ratFunc_11 k K y y.aevalIff_4 (((X.D y.aevalIff_4)⁻¹ • X.D).restrictScalars ℤ) 0 hz (by simp)).1.mpr
    (by simp [h1]) a ((cl.placeCondition_2 k K y a).mpr h)
  have h4 := y.algebraMapInProof_3 cl.unfoldVAdd ((y.valuationIdentityIff h1).mpr le_rfl) ((cl.placeCondition_2 k K y _).mp h3)
  simpa [h1, h2] using h4

end Arithmetic.Parshin.DataImpl
