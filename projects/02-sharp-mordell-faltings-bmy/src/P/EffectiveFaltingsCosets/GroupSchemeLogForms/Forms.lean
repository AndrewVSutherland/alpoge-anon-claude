module
public import P.EffectiveFaltingsCosets.SubvarietyHeightBounds.Specialises

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open MvPolynomial

namespace ApplyEqIffEqSymmApplyValDivEqDivTheory
variable {k : Type} [Field k] {t : ℕ}

def castAddSucc (i : Fin t) : Fin (t + t + 1) := (Fin.castAdd t i).succ

def natAddSucc (i : Fin t) : Fin (t + t + 1) := (Fin.natAdd t i).succ

theorem lIdentity_4 (l : Fin (t + t + 1)) : l = 0 ∨ (∃ i, l = castAddSucc i) ∨ ∃ i, l = natAddSucc i := by
  induction l using Fin.cases with
  | zero => exact Or.inl rfl
  | succ j =>
    induction j using Fin.addCases with
    | left i => exact Or.inr (Or.inl ⟨i, rfl⟩)
    | right i => exact Or.inr (Or.inr ⟨i, rfl⟩)

@[simp] theorem valueNeZero_315 (i : Fin t) : castAddSucc i ≠ 0 := Fin.succ_ne_zero _
@[simp] theorem valueNeZero_204 (i : Fin t) : natAddSucc i ≠ 0 := Fin.succ_ne_zero _

theorem fEqG_19 {α : Type} {f g : Fin (t + t + 1) → α} (h0 : f 0 = g 0) (hu : ∀ i, f (castAddSucc i) = g (castAddSucc i))
    (hvImpl : ∀ i, f (natAddSucc i) = g (natAddSucc i)) : f = g := by
  funext l
  rcases lIdentity_4 l with rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩
  exacts [h0, hu i, hvImpl i]

def imLmEqReLm {L : Type} [Field L] (w : Fin t → Lˣ) : Fin (t + t + 1) → L :=
  Fin.cons 1 (Fin.append (fun i => (w i : L)) fun i => ((w i)⁻¹ : Lˣ))

section coords
variable {L : Type} [Field L] (w : Fin t → Lˣ)
@[simp] theorem yIdentityEq : imLmEqReLm w 0 = 1 := rfl
@[simp] theorem consSuccAppendRightEq (i : Fin t) : imLmEqReLm w (castAddSucc i) = w i := by
  simp [imLmEqReLm, castAddSucc]
@[simp] theorem consSuccAppendRightEq_2 (i : Fin t) : imLmEqReLm w (natAddSucc i) = ((w i : L))⁻¹ := by
  simp only [imLmEqReLm, natAddSucc, Fin.cons_succ, Fin.append_right, Units.val_inv_eq_inv_val]
end coords

def swap : Fin (t + t + 1) → Fin (t + t + 1) :=
  Fin.cons (0 : Fin (t + t + 1)) (Fin.append (fun i => natAddSucc i) fun i => castAddSucc i : Fin (t + t) → Fin (t + t + 1))

@[simp] theorem swapEqZero_2 : swap (0 : Fin (t + t + 1)) = 0 := rfl
@[simp] theorem swapIdentity_6 (i : Fin t) : swap (castAddSucc i) = natAddSucc i := by simp [swap, castAddSucc]
@[simp] theorem swapIdentity_12 (i : Fin t) : swap (natAddSucc i) = castAddSucc i := by
  simp only [swap, natAddSucc, Fin.cons_succ, Fin.append_right]

variable (k t)

def equations : Fin t → MvPolynomial (Fin (t + t + 1)) k :=
  fun i => X (castAddSucc i) * X (natAddSucc i) - X 0 ^ 2

theorem homogeneousEquations : Homogeneous (equations k t) := fun _ =>
  ⟨2, ((isHomogeneous_X k _).mul (isHomogeneous_X k _)).sub ((isHomogeneous_X k _).pow 2)⟩

def indexInsert (b : Fin (t + t + 1)) : Finset (Fin (t + t + 1)) := if b = 0 then ∅ else Finset.univ

def coeff (a : Fin t) (b l : Fin (t + t + 1)) : MvPolynomial (Fin (t + t + 1)) k :=
  if l = castAddSucc a then (if b = 0 then X (natAddSucc a) else X b) else if l = 0 then -X b else 0

variable {k t}

theorem indexInsertIff {b : Fin (t + t + 1)} : indexInsert t b = ∅ ↔ b = 0 := by
  unfold indexInsert
  split_ifs with h
  · simp [h]
  · exact ⟨fun h' => absurd h' Finset.univ_nonempty.ne_empty, fun h' => absurd h' h⟩

theorem interiorIff {L : Type} [Field L] {x : Fin (t + t + 1) → L} : Interior (indexInsert t) x ↔ x 0 ≠ 0 := by
  refine ⟨fun ⟨o, ho, h⟩ => ?_, fun h => ⟨0, indexInsertIff.2 rfl, h⟩⟩
  rwa [indexInsertIff.1 ho] at h

section values
variable {L : Type} [Field L] [Algebra k L] {x : Fin (t + t + 1) → L}

theorem aevalEqPow_13 (i : Fin t) :
    aeval x (equations k t i) = x (castAddSucc i) * x (natAddSucc i) - x 0 ^ 2 := by
  simp [equations]

theorem valueNeZero_326 (hx : ∀ i, aeval x (equations k t i) = 0) (h0 : x 0 ≠ 0) (l : Fin (t + t + 1)) : x l ≠ 0 := by
  rcases lIdentity_4 l with rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · exact h0
  · intro h
    have := hx i
    rw [aevalEqPow_13, h, zero_mul, zero_sub, neg_eq_zero] at this
    exact h0 (pow_eq_zero_iff two_ne_zero |>.1 this)
  · intro h
    have := hx i
    rw [aevalEqPow_13, h, mul_zero, zero_sub, neg_eq_zero] at this
    exact h0 (pow_eq_zero_iff two_ne_zero |>.1 this)

theorem logValueEqSub (hx : ∀ i, aeval x (equations k t i) = 0) (h0 : x 0 ≠ 0) (a : Fin t) (b : Fin (t + t + 1))
    (hb : x b ≠ 0) (y : Fin (t + t + 1) → L) :
    logValue 1 (coeff k t a b) (indexInsert t b) b x y = y (castAddSucc a) / x (castAddSucc a) - y 0 / x 0 := by
  have hu := valueNeZero_326 hx h0 (castAddSucc a)
  have he := hx a
  rw [aevalEqPow_13] at he
  have hu0 : (0 : Fin (t + t + 1)) ≠ castAddSucc a := (valueNeZero_315 a).symm
  unfold logValue
  rw [Fintype.sum_eq_add (castAddSucc a) 0 (valueNeZero_315 a) fun l hl => by simp [coeff, hl.1, hl.2]]
  by_cases hb0Impl : b = 0
  · subst hb0Impl
    simp only [coeff, if_true, indexInsert, Finset.notMem_empty, if_false, hu0, aeval_X, map_neg]
    have hvImpl : x (natAddSucc a) = x 0 ^ 2 / x (castAddSucc a) := by
      rw [eq_div_iff hu]
      linear_combination he
    rw [hvImpl]
    field_simp
    ring
  · simp only [coeff, hb0Impl, hu0, if_true, if_false, indexInsert, Finset.mem_univ, aeval_X, map_neg]
    field_simp
    ring

end values

variable (k t) in
abbrev formsImpl : LogForms (equations k t) where
  M := 1
  g := t
  c := coeff k t
  Λ := indexInsert t
  homogeneous a b l := by
    unfold coeff
    split_ifs
    exacts [isHomogeneous_X k _, isHomogeneous_X k _, (isHomogeneous_X k _).neg, isHomogeneous_zero _ _ _]
  unit _ _ _ x hx hi _ _ l _ := valueNeZero_326 hx (interiorIff.1 hi) l
  radial _ _ _ x hx hi a b hb := by
    have h0 := interiorIff.1 hi
    rw [logValueEqSub hx h0 a b hb, div_self (valueNeZero_326 hx h0 _), div_self h0, sub_self]
  glue _ _ _ x y hxy hi a b b' hb hb' := by
    have hx : ∀ i, aeval x (equations k t i) = 0 := fun i => (hxy.2 i).1
    have h0 := interiorIff.1 hi
    rw [logValueEqSub hx h0 a b hb, logValueEqSub hx h0 a b' hb']


section points
variable {L : Type} [Field L] [Algebra k L]

theorem aevalEqZero_61 (w : Fin t → Lˣ) (i : Fin t) : aeval (imLmEqReLm w) (equations k t i) = 0 := by
  simp [aevalEqPow_13]

theorem existsOneNeZeroUnits {x : Fin (t + t + 1) → L} (hx : ∀ i, aeval x (equations k t i) = 0) (h0 : x 0 = 1) :
    ∃ w : Fin t → Lˣ, x = imLmEqReLm w := by
  have hNeInProof := valueNeZero_326 hx (by rw [h0]; exact one_ne_zero)
  refine ⟨fun i => Units.mk0 _ (hNeInProof (castAddSucc i)), fEqG_19 (by simp [h0]) (fun i => by simp) fun i => ?_⟩
  have := hx i
  rw [aevalEqPow_13, h0, one_pow, sub_eq_zero] at this
  rw [consSuccAppendRightEq_2, Units.val_mk0]
  exact eq_inv_of_mul_eq_one_right this

theorem injectiveInProof_252 : Function.Injective (imLmEqReLm (t := t) (L := L)) := fun w w' h =>
  funext fun i => Units.ext (by simpa using congrFun h (castAddSucc i))

theorem formsIffAeval {o : Fin (t + t + 1)} {x : Fin (t + t + 1) → L} :
    (formsImpl k t).AevalCondition o x ↔ o = 0 ∧ x 0 = 1 ∧ ∀ i, aeval x (equations k t i) = 0 := by
  refine ⟨fun ⟨ho, h1, h2⟩ => ?_, ?_⟩
  · obtain rfl := indexInsertIff.1 ho
    exact ⟨rfl, h1, h2⟩
  · rintro ⟨rfl, h1, h2⟩
    exact ⟨indexInsertIff.2 rfl, h1, h2⟩

variable (k) in
theorem existsFormsPoint (w : Fin t → Lˣ) : ∃ P : (formsImpl k t).Point L, P.SrcCompatAevalIffTgtData (imLmEqReLm w) :=
  LogForms.Point.existsPoint (homogeneousEquations k t) (aevalEqZero_61 w) (interiorIff.2 (by simp))

variable (k) in
def toPointImpl (w : Fin t → Lˣ) : (formsImpl k t).Point L := (existsFormsPoint k w).choose

variable (k) in
theorem equationsInProof (w : Fin t → Lˣ) : (toPointImpl k w).SrcCompatAevalIffTgtData (imLmEqReLm w) := (existsFormsPoint k w).choose_spec

theorem xIdentity_220 {P : (formsImpl k t).Point L} {w : Fin t → Lˣ} {x : Fin (t + t + 1) → L}
    (hw : P.SrcCompatAevalIffTgtData (imLmEqReLm w)) (hx : P.SrcCompatAevalIffTgtData x) (h0 : x 0 = 1) : x = imLmEqReLm w := by
  obtain ⟨c, -, rfl⟩ := hw.existsAlgebraMapRange hx
  have hc : c = 1 := by simpa using h0
  simp [hc]

variable (k) in
theorem bijectiveInProof_8 : Function.Bijective (toPointImpl k (t := t) (L := L)) := by
  refine ⟨fun w w' h => ?_, fun P => ?_⟩
  · have h' : (toPointImpl k w).SrcCompatAevalIffTgtData (imLmEqReLm w') := by rw [h]; exact equationsInProof k w'
    exact (injectiveInProof_252 (xIdentity_220 (equationsInProof                      k w) h' (by simp))).symm
  · obtain ⟨o, x, hx, hP⟩ := LogForms.Point.existsPointSmul (homogeneousEquations k t) P
    obtain ⟨rfl, h0, he⟩ := formsIffAeval.1 hx
    obtain ⟨w, rfl⟩ := existsOneNeZeroUnits he h0
    exact ⟨w, (equationsInProof k w).ext hP⟩

variable (k L) in
def toAffinePoint_23 : (formsImpl k t).Point L ≃ Additive (Fin t → Lˣ) :=
  (Equiv.ofBijective _ (bijectiveInProof_8 k)).symm.trans Additive.ofMul

theorem ofMulIdentity_3 (w : Fin t → Lˣ) : (toAffinePoint_23 k L).symm (.ofMul w) = toPointImpl k w := rfl

theorem additiveToMul (P : (formsImpl k t).Point L) : P.SrcCompatAevalIffTgtData (imLmEqReLm (Additive.toMul (toAffinePoint_23 k L P))) := by
  have h := equationsInProof k (Additive.toMul (toAffinePoint_23 k L P))
  rwa [← ofMulIdentity_3, ofMul_toMul, Equiv.symm_apply_apply] at h

theorem ofMulIff {P : (formsImpl k t).Point L} {w : Fin t → Lˣ} :
    toAffinePoint_23 k L P = .ofMul w ↔ P.SrcCompatAevalIffTgtData (imLmEqReLm w) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · simpa [h] using additiveToMul P
  · rw [Equiv.apply_eq_iff_eq_symm_apply, ofMulIdentity_3]
    exact ((equationsInProof k w).ext h).symm

variable (k L) in
def formsPoint : AddCommGroup ((formsImpl k t).Point L) := (toAffinePoint_23 k L).addCommGroup

theorem swapIdentity_9 (w w' : Fin t → Lˣ) : (fun l => imLmEqReLm w l * imLmEqReLm w' (swap l)) = imLmEqReLm (w / w') :=
  fEqG_19 (by simp) (fun i => by simp [div_eq_mul_inv]) fun i => by simp [div_eq_mul_inv, mul_comm]

theorem valueIdentity_10 (w : Fin t → Lˣ) (a : Fin t) (D : Derivation k L L) :
    (formsImpl k t).value a 0 (imLmEqReLm w) D = (w a : L)⁻¹ * D (w a) := by
  have hu0 : (0 : Fin (t + t + 1)) ≠ castAddSucc a := (valueNeZero_315 a).symm
  show ∑ l, aeval (imLmEqReLm w) (coeff k t a 0 l) * D (imLmEqReLm w l) = _
  rw [Fintype.sum_eq_add (castAddSucc a) 0 (valueNeZero_315 a) fun l hl => by simp [coeff, hl.1, hl.2]]
  simp [coeff, hu0]

theorem subIdentity_84 (D : Derivation k L L) {p q : L} (hp : p ≠ 0) (hq : q ≠ 0) :
    (p / q)⁻¹ * D (p / q) = p⁻¹ * D p - q⁻¹ * D q := by
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp

end points

variable (k t) in
def mvPolynomialInProof_878 (_ : Fin 1) (l : Fin (t + t + 1)) : MvPolynomial (Fin (t + t + 1) ⊕ Fin (t + t + 1)) k :=
  X (Sum.inl l) * X (Sum.inr (swap l))

variable (k t) in
def formsInProof_10 : (formsImpl k t).GroupLaw where
  group L _ _ := formsPoint k L
  n := 1
  law := mvPolynomialInProof_878 k t
  complete L _ _ P Q x y hP hQ := by
    refine ⟨0, 0, ?_⟩
    simp only [mvPolynomialInProof_878, map_mul, aeval_X, Sum.elim_inl, Sum.elim_inr, swapEqZero_2]
    exact mul_ne_zero (interiorIff.1 hP.interiorInProof) (interiorIff.1 hQ.interiorInProof)
  sound L _ _ P Q x y hP hQ j _ _ := by
    obtain ⟨c, hc, rfl⟩ := (additiveToMul P).existsAlgebraMapRange hP
    obtain ⟨d, hd, rfl⟩ := (additiveToMul Q).existsAlgebraMapRange hQ
    have h : (fun l => aeval (Sum.elim (c • imLmEqReLm (Additive.toMul (toAffinePoint_23 k L P)))
        (d • imLmEqReLm (Additive.toMul (toAffinePoint_23 k L Q)))) (mvPolynomialInProof_878 k t j l)) =
        (c * d) • imLmEqReLm (Additive.toMul (toAffinePoint_23 k L P) / Additive.toMul (toAffinePoint_23 k L Q)) := by
      rw [← swapIdentity_9]
      funext l
      simp only [mvPolynomialInProof_878, map_mul, aeval_X, Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, smul_eq_mul]
      ring
    rw [h]
    exact (equationsInProof k _).smul (mul_ne_zero hc hd)
  invariant L _ _ P Q x y z o o' finiteIndexInProof_20 hP hQ hz hx hy hzcImpl a D := by
    obtain ⟨rfl, hx0, -⟩ := formsIffAeval.1 hx
    obtain ⟨rfl, hy0, -⟩ := formsIffAeval.1 hy
    obtain ⟨rfl, hz0Impl, -⟩ := formsIffAeval.1 hzcImpl
    have hR : ((formsPoint k L).sub P Q).SrcCompatAevalIffTgtData
        (imLmEqReLm (Additive.toMul (toAffinePoint_23 k L P) / Additive.toMul (toAffinePoint_23 k L Q))) := equationsInProof k _
    rw [xIdentity_220 (additiveToMul P) hP hx0, xIdentity_220 (additiveToMul Q) hQ hy0,
      xIdentity_220 hR hz hz0Impl]
    rw [valueIdentity_10, valueIdentity_10, valueIdentity_10]
    simp only [Pi.div_apply, Units.val_div_eq_div_val]
    exact subIdentity_84 D (Units.ne_zero _) (Units.ne_zero _)

theorem formsInProof_9 : (formsImpl k t).ValuationIdentityElimCondition := by
  intro L _ _ o x hx D hD l
  obtain ⟨rfl, h0, he⟩ := formsIffAeval.1 hx
  obtain ⟨w, rfl⟩ := existsOneNeZeroUnits he h0
  have hu : ∀ i, D (w i : L) = 0 := fun i => by
    have h := hD i
    rw [valueIdentity_10] at h
    simpa using h
  rcases lIdentity_4 l with rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · simp
  · simp [hu]
  · simp [Derivation.leibniz_inv, hu]

theorem formsClosed : (formsImpl k t).Closed := by
  intro L _ _ o x hx a D D'
  obtain ⟨rfl, h0, he⟩ := formsIffAeval.1 hx
  obtain ⟨w, rfl⟩ := existsOneNeZeroUnits he h0
  simp only [valueIdentity_10, Derivation.leibniz, Derivation.leibniz_inv, Derivation.commutator_apply, smul_eq_mul]
  ring

end ApplyEqIffEqSymmApplyValDivEqDivTheory

open ApplyEqIffEqSymmApplyValDivEqDivTheory in
theorem ofMulIff_2 (k : Type) [Field k] (t : ℕ) :
    ∃ G : (formsImpl k t).GroupLaw, (formsImpl k t).ValuationIdentityElimCondition ∧ (formsImpl k t).Closed ∧
      ∀ (L : Type) [Field L] [Algebra k L], ∃ e : G.Point L ≃+ Additive (Fin t → Lˣ),
        ∀ P w, e P = .ofMul w ↔ P.SrcCompatAevalIffTgtData (imLmEqReLm w) := by
  refine ⟨formsInProof_10 k t, formsInProof_9, formsClosed, fun L _ _ => ⟨{ toAffinePoint_23 k L with map_add' := ?_ },
    fun P w => ofMulIff⟩⟩
  intro P Q
  exact (toAffinePoint_23 k L).apply_symm_apply _

end Corollaries.LogCotangent
