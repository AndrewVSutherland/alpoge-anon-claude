import P.PadicFrobeniusMethod.WeightSupportedMatrices.SubalgebraDerivationCondition
import P.PadicFrobeniusMethod.WeightSupportedMatrices.RowCoordinates

set_option autoImplicit false
set_option linter.style.haveILetI false
noncomputable section
namespace PureShimura.PadicPlaces.idealMvPolynomial_6
open Matrix MvPolynomial matrixInProof_3 IsLocalRing
attribute [local instance 10000] Ring.toIntAlgebra
variable {p : ℕ} {D : Dt} (C : D.BaseBaseIsAlgebraicYData) (w : valuationSubringInProof p)

abbrev rtImpl (y : MatrixMvPolynomialCondition D.n ℝ) (i j : Fin (C.r 3)) : ℂ := C.θ 3 y j / C.θ 3 y i
def U (h : MvPolynomial (Fin (C.r 3)) ℤ) (y : MatrixMvPolynomialCondition D.n ℝ) : Prop := ∃ i, HasDerivAtCondition w C i y ∧ w.V.valuation (aeval (rtImpl C y i) h) = 1
def Pt (y : MatrixMvPolynomialCondition D.n ℝ) (v : Fin (C.r 3) → ℂ) : Prop := y ∈ D.X ∧ SiegelModularVarieties.IdealIndRenameBindData v (C.θ 3 y)
variable {C w}
theorem residueIffSubmonoidEnd (z : w.V) : w.V.valuation z = 1 ↔ residue w.V z ≠ 0 :=
  (w.V.valuation_eq_one_iff z).symm.trans (residue_ne_zero_iff_isUnit z).symm
theorem isLocalRingIffValuation (z : w.V) : w.V.valuation z < 1 ↔ residue w.V z = 0 :=
  (w.V.valuation_lt_one_iff z).symm.trans (residue_eq_zero_iff z).symm
theorem matrixEqMul_63 : residue w.V p = 0 := (isLocalRingIffValuation _).1 w.lt
theorem valuationIff_58 {y : MatrixMvPolynomialCondition D.n ℝ} {i : Fin (C.r 3)} (c : HasDerivAtCondition w C i y) {k : ℕ} {h : MvPolynomial (Fin (C.r 3)) ℤ} (hh : h.IsHomogeneous k) :
    U C w h y ↔ w.V.valuation (aeval (rtImpl C y i) h) = 1 := by
  refine ⟨fun ⟨i', c', e⟩ => ?_, fun e => ⟨i, c, e⟩⟩
  have a : rtImpl C y i = fun j => rtImpl C y i i' * rtImpl C y i' j := funext fun j => by
    have := c'.2.1
    simp only [rtImpl]; field_simp
  have b : w.V.valuation (rtImpl C y i i') = 1 := (w.V.valuation_eq_one_iff ⟨_, c.2.2.1 i'⟩).1
    (IsUnit.of_mul_eq_one ⟨_, c'.2.2.1 i⟩ (Subtype.ext ((congrFun a i).symm.trans (div_self c.2.1))))
  rw [a, submoduleMemSubring hh, map_mul, map_pow, b, e, one_pow, one_mul]
theorem h2NegNeZero {y : MatrixMvPolynomialCondition D.n ℝ} {i : Fin (C.r 3)} (u : U C w (X i) y) : HasDerivAtCondition w C i y := by
  obtain ⟨i', ⟨hy, n, m, T, hT, t⟩, e⟩ := u
  rw [aeval_X] at e
  have a : ∀ j, w.V.valuation (rtImpl C y i j) = w.V.valuation (rtImpl C y i' j) := fun j => by
    rw [← div_one (w.V.valuation (rtImpl C y i' j)), ← e, ← map_div₀, div_div_div_cancel_right₀ n]
  refine ⟨hy, fun z => ?_, fun j => ?_, T, hT, fun j hj => (a j).trans (t j hj)⟩
  · simp [rtImpl, z] at e
  · rw [← w.V.valuation_le_one_iff, a, w.V.valuation_le_one_iff]; exact m j
theorem impMulDivCan {y : MatrixMvPolynomialCondition D.n ℝ} {i : Fin (C.r 3)} (c : HasDerivAtCondition w C i y) : U C w (X i) y := ⟨i, c, by simp [rtImpl, c.2.1]⟩
theorem impMulDivCancel {y : MatrixMvPolynomialCondition D.n ℝ} (c : MvPolynomialIsHomogeneousCondition_4 w C y) : submoduleAddSubmonoid w C 3 0 y y := c.imp fun _ c => ⟨c, c, fun _ _ _ => by simp⟩
theorem Pt.subringLinearMap {y : MatrixMvPolynomialCondition D.n ℝ} {i : Fin (C.r 3)} (h : y ∈ D.X) (n : C.θ 3 y i ≠ 0) : Pt C y (rtImpl C y i) :=
  ⟨h, _, n, funext fun _ => (mul_div_cancel₀ _ n).symm⟩
theorem Pt.smImpl {y : MatrixMvPolynomialCondition D.n ℝ} {v v'} {c : ℂ} (h : Pt C y v) (e : ∀ j, v j = c * v' j) : Pt C y v' := by
  obtain ⟨h, t, n, q⟩ := h
  have q' : C.θ 3 y = (t * c) • v' := funext fun j => by simp [q, e, mul_assoc]
  exact ⟨h, t * c, fun z => (C.base 3 three_pos dvd_rfl).1.model.ne y h (by rw [q', z, zero_smul]), q'⟩
theorem Pt.subMembership {y y' : MatrixMvPolynomialCondition D.n ℝ} {v} (h : Pt C y v) (h' : Pt C y' v) : ∃ γ ∈ D.subMembership 3, y' = arithmeticAction γ y := by
  obtain ⟨h, t, n, q⟩ := h
  obtain ⟨h', t', n', q'⟩ := h'
  exact ((C.base 3 three_pos dvd_rfl).1.sep y h y' h').1 ⟨t' / t, div_ne_zero n' n, by rw [q, q', smul_smul, div_mul_cancel₀ _ n]⟩
theorem Pt.arithmeticActionImpl {y : MatrixMvPolynomialCondition D.n ℝ} {v} (h : Pt C y v) {γ} (g : γ ∈ D.subMembership 3) : Pt C (arithmeticAction γ y) v := by
  have m := (C.wf _ _ _ _ ((C.one y h.1 _ fun _ => γ.1).2 ⟨γ, g, rfl, fun _ _ _ _ => by simp⟩)).2.1
  obtain ⟨h, t, n, q⟩ := h
  obtain ⟨t', n', q'⟩ := ((C.base 3 three_pos dvd_rfl).1.sep y h _ m).2 ⟨γ, g, rfl⟩
  exact ⟨m, t' * t, mul_ne_zero n' n, by rw [q', q, smul_smul]⟩
theorem Pt.logLeLogHeight {y y' : MatrixMvPolynomialCondition D.n ℝ} {v v'} (h : Pt C y v) (h' : Pt C y' v') {τ : ℂ ≃+* ℂ} (z : τ (C.ζ 3) = C.ζ 3)
    (e : ∀ j, τ (v j) = v' j) : ∃ u, C.SrcTgtCoreConditionToRData τ y y' u := by
  obtain ⟨a, b⟩ := C.ex 3 τ three_pos dvd_rfl z
  obtain ⟨y₁, u, m, c⟩ := a y h.1
  obtain ⟨-, h₁, t₁⟩ := b y y₁ u m c
  obtain ⟨h, t, n, q⟩ := h
  obtain ⟨γ, g, rfl⟩ := (Pt.smImpl (C := C) (c := τ t) ⟨h₁, t₁⟩ fun j => by simp [q, e]).subMembership h'
  exact ⟨_, C.mul _ _ _ _ _ _ _ m ((C.one y₁ h₁ _ fun _ => γ.1).2 ⟨γ, g, rfl, fun _ _ _ _ => by simp⟩)⟩
theorem Pt.evalLePow {y : MatrixMvPolynomialCondition D.n ℝ} {v} (h : Pt C y v) (i j) : rtImpl C y i j = v j / v i := by
  obtain ⟨-, t, n, q⟩ := h
  simp [rtImpl, q, mul_div_mul_left _ _ n]
variable {s : DepTauCardDepData} {K : IntermediateField ℚ ℂ} {N : ℕ}
theorem baseThreePosMem {g : DomIsDomainIsUnitSubringData C s K N} {x : g.R →+* ℂ} {y : MatrixMvPolynomialCondition D.n ℝ} {E} (o : g.subringInProof_3 x y E) :
    y ∈ D.X ∧ C.θ 3 y g.i ≠ 0 ∧ ∀ j, x (g.f j) = rtImpl C y g.i j := by
  obtain ⟨hy, -, e, -⟩ := g.fr x y E o
  have n : C.θ 3 y g.i ≠ 0 := fun z => (C.base 3 three_pos dvd_rfl).1.model.ne y hy (funext fun j => by
    rw [← e, z, mul_zero]; rfl)
  exact ⟨hy, n, fun j => eq_div_of_mul_eq n (e j)⟩
theorem aevalIffEval_2 {g : DomIsDomainIsUnitSubringData C s K N} {x : g.R →+* ℂ} {y : MatrixMvPolynomialCondition D.n ℝ} {E} (o : g.subringInProof_3 x y E) : Pt C y fun j => x (g.f j) :=
  (funext (baseThreePosMem o).2.2).symm ▸ Pt.subringLinearMap (baseThreePosMem o).1 (baseThreePosMem o).2.1
theorem aevalIdentityValuation {g : DomIsDomainIsUnitSubringData C s K N} {x : g.R →+* w.V} {y : MatrixMvPolynomialCondition D.n ℝ} {E} (o : g.subringInProof_3 (w.V.subtype.comp x) y E) : HasDerivAtCondition w C g.i y := by
  obtain ⟨hy, n, e⟩ := baseThreePosMem o
  obtain ⟨T, hT, t⟩ := g.aevalIdentity_3
  exact ⟨hy, n, fun j => (congrArg (· ∈ w.V) (e j)).mp (x (g.f j)).2, T, hT, fun j hj =>
    (congrArg w.V.valuation (e j)).symm.trans ((w.V.valuation_eq_one_iff _).1 ((t j hj).map x))⟩
variable [hp : Fact p.Prime]
abbrev idealSpan_3 (p : ℕ) (R : Type) [CommRing R] : R →+* R ⧸ Ideal.span {(p : R)} := Ideal.Quotient.mk _
omit hp in
theorem matrixIdentity_91 {R : Type} [CommRing R] {r : R} : idealSpan_3 p R r = 0 ↔ (p : R) ∣ r :=
  Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton
def idealSpan_2 (p : ℕ) {R S : Type} [CommRing R] [CommRing S] (x : R →+* S) : R ⧸ Ideal.span {(p : R)} →+* S ⧸ Ideal.span {(p : S)} :=
  Ideal.Quotient.lift _ ((idealSpan_3 p S).comp x) fun r hr => matrixIdentity_91.2 (by simpa using map_dvd x (Ideal.mem_span_singleton.1 hr))
theorem val {a : EtaleCoordinates w C s 3} {i f} (c : OverSpecOpensData a i f) {x y E} (o : a.subringInProof_3 x y E) (h : MvPolynomial (Fin (C.r 3)) ℤ) :
    (x (aeval f h) : ℂ) = aeval (rtImpl C y i) h :=
  (aevalIdentity_86 (w.V.subtype.comp x) f h).trans (congrArg (aeval · h) (funext (c x y E o).2))
def subringMvPolynomial_3 (c a : EtaleCoordinates w C s 3) (η : a.R →+* c.R) : Prop := ∀ x y E, c.subringInProof_3 x y E → ∃ E', a.subringInProof_3 (x.comp η) y E'
def SubringSubtypeCondition (a : EtaleCoordinates w C s 3) (g : DomIsDomainIsUnitSubringData C s K N) (j : g.R →+* a.R) : Prop :=
  ∀ x y E, a.subringInProof_3 x y E → ∃ E', g.subringInProof_3 (w.V.subtype.comp (x.comp j)) y E'
theorem SubringSubtypeCondition.isTranscendenceBasisEqTrdeg {a : EtaleCoordinates w C s 3} {g : DomIsDomainIsUnitSubringData C s K N} {j : g.R →+* a.R} (h : SubringSubtypeCondition a g j) : OverSpecOpensData a g.i fun l => j (g.f l) :=
  fun x y E o => (h x y E o).elim fun _ o => ⟨aevalIdentityValuation o, (baseThreePosMem o).2.2⟩
theorem subringMvPolynomial_3.isTranscendenceBasisEqTrdeg {c a : EtaleCoordinates w C s 3} {η} (h : subringMvPolynomial_3 c a η) {i f} (k : OverSpecOpensData a i f) : OverSpecOpensData c i fun l => η (f l) :=
  fun x y E o => (h x y E o).elim fun _ o => k _ _ _ o
theorem existsValuationSubringAlgebraMap {a : EtaleCoordinates w C s 3} {i f} (c : OverSpecOpensData a i f) {x y E} (o : a.subringInProof_3 x y E) : Pt C y fun j => x (f j) :=
  (funext (c x y E o).2).symm ▸ Pt.subringLinearMap (c x y E o).1.1 (c x y E o).1.2.1
structure InsertRangeCondition (𝒢 : Set (DomIsDomainIsUnitSubringData C s K N)) (𝔱 : CoeffConstantZeroCondition D.n) (𝒜 : Set (EtaleCoordinates w C s 3)) : Prop where
  all : ∀ a ∈ 𝒜, ∀ x, ∃ y E, a.subringInProof_3 x y E
  dom : ∀ a ∈ 𝒜, IsDomain (a.R ⧸ Ideal.span {(p : a.R)})
  isTranscendenceBasisEqTrdeg : ∀ a ∈ 𝒜, ∃ i f, OverSpecOpensData a i f
  eta : ∀ a ∈ 𝒜, ∀ i f, OverSpecOpensData a i f → ∃ h : (a.R ⧸ Ideal.span {(p : a.R)})ˣ,
    h.1 ∈ Subring.closure (Set.range fun j => idealSpan_3 p a.R (f j)) ∧
      (Subring.closure (insert h⁻¹.1 (Set.range fun j => idealSpan_3 p a.R (f j)))).subtype.Etale
  fin : ∃ 𝓕 ⊆ 𝒜, 𝓕.Finite ∧ ∀ y, MvPolynomialIsHomogeneousCondition_4 w C y → ∃ a ∈ 𝓕, ∃ x E, a.subringInProof_3 x y E
  ballContinuousAt : ∀ y, MvPolynomialIsHomogeneousCondition_4 w C y → ∃ a ∈ 𝒜, ∃ g ∈ 𝒢, ∃ j x E, SubringSubtypeCondition a g j ∧ a.subringInProof_3 x y E
  adjoinMembership_2 : ∀ k h h', h.IsHomogeneous k → h'.IsHomogeneous k → (∃ y, U C w h y) → (∃ y, U C w h' y) → ∃ y, U C w (h * h') y
  red : ∀ y y' i, HasDerivAtCondition w C i y → HasDerivAtCondition w C i y' → (∀ j, w.V.valuation (rtImpl C y i j - rtImpl C y' i j) < 1) → submoduleAddSubmonoid w C 3 0 y y'
  meet : ∀ a ∈ 𝒜, ∀ b ∈ 𝒜, ∀ x x' y E E', a.subringInProof_3 x y E → b.subringInProof_3 x' y E' → ∃ c ∈ 𝒜, ∃ η η', subringMvPolynomial_3 c a η ∧ subringMvPolynomial_3 c b η'
  ord : ∃ a ∈ 𝒜, ∃ g ∈ 𝒢, ∃ ι φ δ j, SubringSubtypeCondition a g ι ∧ Lift a φ ∧ DenEqvCondition D D (p ^ j) δ ∧ (∀ t ∈ 𝔱, δ *ᵥ t = t) ∧
    ∀ x y E, a.subringInProof_3 x y E → ∃ γ ∈ D.subMembership 3, ∃ E', a.subringInProof_3 (x.comp φ) (algebraicIndependentEqZero δ (arithmeticAction γ y)) E'
  mvPolynomialEqT : ∀ a ∈ 𝒜, ∀ x : a.R →+* ResidueField w.V, ∃ x' : a.R →+* w.V, (residue w.V).comp x' = x
variable {𝒢 : Set (DomIsDomainIsUnitSubringData C s K N)} {𝔱 : CoeffConstantZeroCondition D.n} {𝒜 : Set (EtaleCoordinates w C s 3)} (A : InsertRangeCondition 𝒢 𝔱 𝒜) {a : EtaleCoordinates w C s 3} (ha : a ∈ 𝒜)
include A ha
theorem InsertRangeCondition.subringEqOne {r : a.R} (n : ¬ (p : a.R) ∣ r) : ∃ x y E, a.subringInProof_3 x y E ∧ w.V.valuation (x r) = 1 := by
  haveI := A.dom a ha
  haveI := existsIntermediateFieldCountable w.V
  haveI : CharP (ResidueField w.V) p := (CharP.charP_iff_prime_eq_zero hp.out).2 (by rw [← map_natCast (residue w.V), matrixEqMul_63])
  obtain ⟨f, e, -⟩ := a.etaleLam
  obtain ⟨ψ, h⟩ := mvPolynomialEqAeval e (ResidueField w.V) (mt matrixIdentity_91.1 n)
  obtain ⟨x, hx⟩ := A.mvPolynomialEqT a ha (ψ.comp (idealSpan_3 p a.R))
  obtain ⟨y, E, o⟩ := A.all a ha x
  exact ⟨x, y, E, o, (residueIffSubmonoidEnd _).2 (DFunLike.congr_fun hx r ▸ h)⟩
variable {i : Fin (C.r 3)} {f : Fin (C.r 3) → a.R} (c : OverSpecOpensData a i f)
include c
theorem InsertRangeCondition.ackMembership : idealSpan_3 p a.R (f i) = 1 := by
  rw [← sub_eq_zero, ← map_one (idealSpan_3 p a.R), ← map_sub, matrixIdentity_91]
  by_contra n
  obtain ⟨x, y, E, o, e⟩ := A.subringEqOne ha n
  have : x (f i) = 1 := Subtype.ext (((c x y E o).2 i).trans (div_self (c x y E o).1.2.1))
  simp [this] at e
theorem InsertRangeCondition.intermediateFieldGt {h : MvPolynomial (Fin (C.r 3)) ℤ} (n : ¬ ∃ y, U C w h y) : (p : a.R) ∣ aeval f h := by_contra fun m => by
  obtain ⟨x, y, E, o, e⟩ := A.subringEqOne ha m
  exact n ⟨y, i, (c x y E o).1, val c o h ▸ e⟩
theorem InsertRangeCondition.colLeSpan {k : ℕ} {h : MvPolynomial (Fin (C.r 3)) ℤ} (hh : h.IsHomogeneous k) : (p : a.R) ∣ aeval f h ↔ ¬ ∃ y, U C w h y := by
  refine ⟨fun d ⟨y₀, u₀⟩ => ?_, A.intermediateFieldGt ha c⟩
  obtain ⟨𝓕, constantCoeffEqAdd, singleMembership, comapIffValuation⟩ := A.fin
  let J := fun (b : EtaleCoordinates w C s 3) (h : MvPolynomial (Fin (C.r 3)) ℤ) => ∃ i f, OverSpecOpensData b i f ∧ (p : b.R) ∣ aeval f h
  have key : ∀ b ∈ 𝒜, J b h ∨ ∃ k h, IsHomogeneous h k ∧ J b h ∧ ∃ y, U C w h y := fun b hb => by
    refine or_iff_not_imp_right.2 fun n => ?_
    obtain ⟨i', f', c'⟩ := A.isTranscendenceBasisEqTrdeg b hb
    haveI := A.dom a ha
    haveI := A.dom b hb
    obtain ⟨_, e, -⟩ := a.etaleLam
    obtain ⟨_, e', -⟩ := b.etaleLam
    refine ⟨i', f', c', matrixIdentity_91.1 ((aevalIdentity_86 _ _ _).trans (dim e e' (isAlgebraicInProof_25 (A.eta a ha i f c)) (A.ackMembership ha c) (fun k P hP z => ?_) hh
      ((aevalIdentity_86 _ _ _).symm.trans (matrixIdentity_91.2 d))))⟩
    exact (aevalIdentity_86 _ _ _).symm.trans (matrixIdentity_91.2 (A.intermediateFieldGt ha c fun u => n ⟨k, P, hP, ⟨i', f', c', matrixIdentity_91.1 ((aevalIdentity_86 _ _ _).trans z)⟩, u⟩))
  have : ∃ k h, IsHomogeneous h k ∧ (∀ b ∈ 𝓕, J b h) ∧ ∃ y, U C w h y := by
    clear comapIffValuation
    induction 𝓕, singleMembership using Set.Finite.induction_on with
    | empty => exact ⟨k, h, hh, fun _ => False.elim, y₀, u₀⟩
    | @insert b 𝓕 _ _ ih =>
      obtain ⟨k₁, h₁, a₁, b₁, y₁, i₁, c₁, u₁⟩ := ih ((Set.subset_insert _ _).trans constantCoeffEqAdd)
      obtain ⟨k₂, h₂, a₂, b₂, y₂, i₂, c₂, lamSubmodule⟩ := (key b (constantCoeffEqAdd (Set.mem_insert _ _))).elim (fun j => ⟨k, h, hh, j, y₀, u₀⟩) id
      have t₁ := a₁.mul (isHomogeneous_X_pow (R := ℤ) i₁ k₂)
      have t₂ := (isHomogeneous_X_pow (R := ℤ) i₂ k₁).mul a₂
      refine ⟨_, _, t₁.mul t₂, fun b' hb' => ?_, A.adjoinMembership_2 _ _ _ t₁ t₂ ⟨y₁, i₁, c₁, by simp [rtImpl, c₁.2.1, u₁]⟩
        ⟨y₂, i₂, c₂, by simp [rtImpl, c₂.2.1, lamSubmodule]⟩⟩
      rcases hb' with rfl | hb'
      · obtain ⟨i, f, c, d⟩ := b₂
        exact ⟨i, f, c, by simp only [map_mul]; exact (d.mul_left _).mul_left _⟩
      · obtain ⟨i, f, c, d⟩ := b₁ b' hb'
        exact ⟨i, f, c, by simp only [map_mul]; exact (d.mul_right _).mul_right _⟩
  obtain ⟨k, h, hh, j, y, u⟩ := this
  obtain ⟨b, hb, x, E, o⟩ := comapIffValuation y (u.imp fun _ => And.left)
  obtain ⟨i, f, c, r, d⟩ := j b hb
  have := (valuationIff_58 (c x y E o).1 hh).1 u
  rw [← val c o, residueIffSubmonoidEnd, d, map_mul, map_natCast, map_mul, matrixEqMul_63, zero_mul] at this
  exact this rfl
theorem InsertRangeCondition.aevalEqU {x y E} (o : a.subringInProof_3 x y E) (σ : w.V →+* w.V) (n : ∀ z : w.V, w.V.valuation (z - σ z : ℂ) < 1)
    (e : ∀ j, σ (x (f j)) = x (f j)) : σ.comp x = x := by
  obtain ⟨y', E', o'⟩ := A.all a ha (σ.comp x)
  obtain ⟨γ, g, q⟩ := (existsValuationSubringAlgebraMap c o').subMembership (v := fun j => σ (x (f j))) (by simpa only [e] using existsValuationSubringAlgebraMap c o)
  refine ((a.metricStrictBound x y E o y).1 (impMulDivCancel (a.fr x y E o).1)).unique ⟨⟨E' * γ⁻¹.1.map (Int.castRingHom ℂ),
    ((a.fr _ _ _ o').2.2 _ _).2 ⟨γ, g, q, ?_⟩⟩, fun _ => n _⟩ ⟨⟨E, o⟩, fun _ => by simp⟩
  show E' * γ⁻¹.1.map (Int.castRingHom ℂ) * γ.1.map (Int.castRingHom ℂ) = E'
  rw [Matrix.mul_assoc, ← Matrix.map_mul, γ.inv_mul, Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one]
omit c
theorem InsertRangeCondition.powDvdR (k : ℕ) {r : a.R} (h : ∀ x : a.R →+* w.V, (p : w.V) ^ k ∣ x r) : (p : a.R) ^ k ∣ r := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨r, rfl⟩ := ih fun x => (pow_dvd_pow _ k.le_succ).trans (h x)
    refine pow_succ (p : a.R) k ▸ mul_dvd_mul_left _ (by_contra fun n => ?_)
    obtain ⟨x, -, -, -, e⟩ := A.subringEqOne ha n
    have := h x
    rw [map_mul, map_pow, map_natCast, pow_succ, mul_dvd_mul_iff_left (pow_ne_zero _ (Nat.cast_ne_zero.2 hp.out.ne_zero))] at this
    obtain ⟨z, q⟩ := this
    rw [residueIffSubmonoidEnd, q, map_mul, matrixEqMul_63, zero_mul] at e
    exact e rfl
theorem InsertRangeCondition.etaleLam {b : EtaleCoordinates w C s 3} (hb : b ∈ 𝒜) {η} (h : subringMvPolynomial_3 b a η) : (idealSpan_2 p η).Etale := by
  obtain ⟨i, f, c⟩ := A.isTranscendenceBasisEqTrdeg a ha
  refine idealQuotientMap _ (subringClosure_2 (A.eta a ha i f c)) (subringClosure_2 (A.eta b hb i _ (h.isTranscendenceBasisEqTrdeg c))) fun P e => ?_
  obtain ⟨k, Q, hh, t⟩ := hom i P
  rw [← t _ _ (A.ackMembership ha c), ← aevalIdentity_86] at e ⊢
  exact matrixIdentity_91.2 ((A.colLeSpan ha c hh).2 ((A.colLeSpan hb (h.isTranscendenceBasisEqTrdeg c) hh).1 (aevalIdentity_86 η f Q ▸ matrixIdentity_91.1 e)))
theorem InsertRangeCondition.mvPolynomialNeAeval {b : EtaleCoordinates w C s 3} (hb : b ∈ 𝒜) : ∃ c ∈ 𝒜, ∃ η η', subringMvPolynomial_3 c a η ∧ subringMvPolynomial_3 c b η' := by
  obtain ⟨i, f, c⟩ := A.isTranscendenceBasisEqTrdeg a ha
  obtain ⟨i', f', c'⟩ := A.isTranscendenceBasisEqTrdeg b hb
  haveI := A.dom a ha
  haveI := A.dom b hb
  haveI := existsIntermediateFieldCountable w.V
  haveI : CharP (ResidueField w.V) p := (CharP.charP_iff_prime_eq_zero hp.out).2 (by rw [← map_natCast (residue w.V), matrixEqMul_63])
  let k := AlgebraicClosure (FractionRing (a.R ⧸ Ideal.span {(p : a.R)}))
  obtain ⟨ψ, ijImpl⟩ : ∃ ψ : (a.R ⧸ Ideal.span {(p : a.R)}) →+* k, Function.Injective ψ := ⟨(algebraMap (FractionRing (a.R ⧸ Ideal.span {(p : a.R)})) k).comp
    (algebraMap _ _), fun _ _ h => IsFractionRing.injective (a.R ⧸ Ideal.span {(p : a.R)}) (FractionRing (a.R ⧸ Ideal.span {(p : a.R)}))
      ((algebraMap (FractionRing (a.R ⧸ Ideal.span {(p : a.R)})) k).injective h)⟩
  have key : ∀ n (h : MvPolynomial _ ℤ), h.IsHomogeneous n →
      (aeval (fun j => idealSpan_3 p b.R (f' j)) h = 0 ↔ aeval (fun j => ψ (idealSpan_3 p a.R (f j))) h = 0) := fun n h hh => by
    rw [← aevalIdentity_86, ← aevalIdentity_86 ψ, ← aevalIdentity_86, map_eq_zero_iff _ ijImpl, matrixIdentity_91, matrixIdentity_91, A.colLeSpan ha c hh, A.colLeSpan hb c' hh]
  have n : ψ (idealSpan_3 p a.R (f i')) ≠ 0 := by simpa [A.ackMembership hb c'] using key 1 _ (isHomogeneous_X ℤ i')
  obtain ⟨ψ', e⟩ := ext (isAlgebraicInProof_25 (A.eta b hb i' f' c')) (fun j => (ψ (idealSpan_3 p a.R (f i')))⁻¹ * ψ (idealSpan_3 p a.R (f j))) fun P => by
    obtain ⟨k, h, hh, t⟩ := hom i' P
    rw [← t _ _ (A.ackMembership hb c'), ← t _ (fun j => (ψ (idealSpan_3 p a.R (f i')))⁻¹ * ψ (idealSpan_3 p a.R (f j))) (inv_mul_cancel₀ n), submoduleMemSubring hh,
      key k h hh, mul_eq_zero, or_iff_right (pow_ne_zero _ (inv_ne_zero n))]
  obtain ⟨_, etaleLam, -⟩ := a.etaleLam
  obtain ⟨_, et', -⟩ := b.etaleLam
  obtain ⟨χ, χ', r⟩ := valuationStrictBound_4 etaleLam et' ψ ψ' (ResidueField w.V)
  obtain ⟨x, hx⟩ := A.mvPolynomialEqT a ha (χ.comp (idealSpan_3 p a.R))
  obtain ⟨x', hx'⟩ := A.mvPolynomialEqT b hb (χ'.comp (idealSpan_3 p b.R))
  obtain ⟨y, E, o⟩ := A.all a ha x
  obtain ⟨y', E', o'⟩ := A.all b hb x'
  have r' : ∀ l, residue w.V (x (f l)) = residue w.V (x (f i')) * residue w.V (x' (f' l)) := fun l =>
    (DFunLike.congr_fun hx _).trans ((r _ _ _ (by rw [e, mul_inv_cancel_left₀ n])).trans
      (congrArg₂ _ (DFunLike.congr_fun hx _).symm (DFunLike.congr_fun hx' _).symm))
  have n' : residue w.V (x (f i')) ≠ 0 := left_ne_zero_of_mul (r' i ▸ (DFunLike.congr_fun hx (f i)).trans_ne (by
    rw [RingHom.comp_apply, A.ackMembership ha c, map_one]; exact one_ne_zero))
  have ch : HasDerivAtCondition w C i' y := h2NegNeZero ⟨i, (c x y E o).1, by rw [← val c o, aeval_X]; exact (residueIffSubmonoidEnd _).2 n'⟩
  obtain ⟨x'', ⟨⟨E'', finiteIndexInProof_20⟩, -⟩, -⟩ := (b.metricStrictBound x' y' E' o' y).1 (A.red y' y i' (c' x' y' E' o').1 ch fun j => by
    have := (isLocalRingIffValuation (x' (f' j) - ⟨_, ch.2.2.1 j⟩)).2 (by
      rw [map_sub, sub_eq_zero]
      refine mul_left_cancel₀ n' ?_
      rw [← r', ← map_mul]
      refine congrArg _ (Subtype.ext ?_)
      have := ch.2.1
      rw [MulMemClass.coe_mul, (c x y E o).2, (c x y E o).2]; field_simp)
    rwa [AddSubgroupClass.coe_sub, (c' x' y' E' o').2] at this)
  exact A.meet a ha b hb x x'' y E E'' o finiteIndexInProof_20
theorem InsertRangeCondition.valuationStrictBound (valuationEqMinpoly : PadicFrobenius.CoprimeSubalgebraConditionCondition) {b : EtaleCoordinates w C s 3} (hb : b ∈ 𝒜) {i f i' f'} (c : OverSpecOpensData a i f) (c' : OverSpecOpensData b i' f') {W k : Type}
    [CommRing W] [Field k] [IsAlgClosed k] (padicIntDistinct : IsAdicComplete (Ideal.span {(p : W)}) W) (e : (W ⧸ Ideal.span {(p : W)}) ≃+* k)
    (x : a.R →+* W) (ijImpl : ∀ r, (p : W) ∣ x r → (p : a.R) ∣ r) :
    ∃ x' : b.R →+* W, (∀ r, (p : W) ∣ x' r → (p : b.R) ∣ r) ∧ ∀ l, x (f l) = x (f i') * x' (f' l) := by
  obtain ⟨d, hd, η, η', v, v'⟩ := A.mvPolynomialNeAeval ha hb
  haveI := A.dom a ha
  haveI := A.dom b hb
  haveI := A.dom d hd
  obtain ⟨ψ, q, hApplyMk⟩ := mvPolynomialIdentity_4 (A.etaleLam ha hd v) (e.toRingHom.comp (idealSpan_2 p x)) (e.injective.comp ((injective_iff_map_eq_zero _).2 fun r h => by
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r
    exact matrixIdentity_91.2 (ijImpl r (matrixIdentity_91.1 h))))
  have q' : ∀ r, idealSpan_3 p W (x r) = e.symm (ψ (idealSpan_3 p d.R (η r))) := fun r => e.eq_symm_apply.2 (DFunLike.congr_fun q (idealSpan_3 p a.R r)).symm
  obtain ⟨φ, etaleLam, finiteTypeEqSpec⟩ := a.etaleLam
  obtain ⟨ζ, ⟨z1Impl, z2Impl⟩, -⟩ := valuationEqMinpoly p _ d.R (fun i => η (a.t i)) ⟨d.aevalMemSubmodule_2, d.tendstoGtCompletion⟩ ⟨_, etaleInProof_3 etaleLam (A.etaleLam ha hd v), fun i => congrArg _ (finiteTypeEqSpec i)⟩
    W _ padicIntDistinct (Ideal.mem_span_singleton_self _) ((e.symm.toRingHom.comp ψ).comp (idealSpan_3 p d.R)) (fun i => x (a.t i)) fun i => q' _
  obtain rfl : ζ.comp η = x := (valuationEqMinpoly p _ a.R a.t ⟨a.aevalMemSubmodule_2, a.tendstoGtCompletion⟩ a.etaleLam W _ padicIntDistinct (Ideal.mem_span_singleton_self _) ((idealSpan_3 p W).comp x)
    (fun i => x (a.t i)) fun _ => rfl).unique ⟨RingHom.ext fun r => (DFunLike.congr_fun z1Impl (η r)).trans (q' r).symm, z2Impl⟩ ⟨rfl, fun _ => rfl⟩
  refine ⟨ζ.comp η', fun r h => matrixIdentity_91.1 (injectiveInProof_112 (A.etaleLam hb hd v') (hApplyMk (e.symm.injective ?_))), fun l => ?_⟩
  · rw [map_zero, map_zero, map_zero]
    exact (DFunLike.congr_fun z1Impl (η' r)).symm.trans (matrixIdentity_91.2 h)
  · refine (congrArg ζ (sub_eq_zero.1 ((aevalIdentity_5.1 d.tendstoGtCompletion).1 _ fun n => A.powDvdR hd n fun ξ => ?_))).trans (map_mul _ _ _)
    obtain ⟨y, E, o⟩ := A.all d hd ξ
    have := (v'.isTranscendenceBasisEqTrdeg c' ξ y E o).1.2.1
    rw [sub_zero, map_sub, map_mul, show ξ (η (f l)) = ξ (η (f i')) * ξ (η' (f' l)) from Subtype.ext (by
      rw [MulMemClass.coe_mul, (v.isTranscendenceBasisEqTrdeg c ξ y E o).2, (v.isTranscendenceBasisEqTrdeg c ξ y E o).2, (v'.isTranscendenceBasisEqTrdeg c' ξ y E o).2]; field_simp), sub_self]
    exact dvd_zero _
omit A ha hp in
theorem trdegEqAdd (y : MatrixMvPolynomialCondition D.n ℝ) : algebraicIndependentEqZero (D := D) (D' := D) 1 y = y := by
  rw [algebraicIndependentEqZero, Matrix.map_one _ Rat.cast_zero Rat.cast_one, one_mulVec]
omit A ha in
theorem varAtlas (valuationEqMinpoly : PadicFrobenius.CoprimeSubalgebraConditionCondition) (e : PadicFrobenius.padicAlgCl D C p)
    (mvPolynomialEqT : ∀ a ∈ e.𝒜 3, ∀ x : a.R →+* ResidueField e.w.V, ∃ x' : a.R →+* e.w.V, (residue e.w.V).comp x' = x) :
    InsertRangeCondition e.𝒢 e.𝔱 (e.𝒜 3) := by
  have pMemIdeal : ∀ {c a : EtaleCoordinates e.w C e.s 3} {η g}, Over c a η g 1 → subringMvPolynomial_3 c a η := fun h x y E o =>
    let ⟨_, E', _, o', _⟩ := h.2.2.2 x y E o; ⟨E', trdegEqAdd y ▸ o'⟩
  have un : ∀ {h y}, subfieldInProof_2 e.w C (map (algebraMap ℤ _) h) y ↔ U C e.w h y := fun {h y} =>
    exists_congr fun i => and_congr_right fun _ => by rw [aeval_map_algebraMap]
  have ws : ∀ {h}, (∃ y, U C e.w h y) → ∃ y ∈ D.submoduleSubmodule ⊤ D.y₀, subfieldInProof_2 e.w C (map (algebraMap ℤ _) h) y := fun ⟨y, u⟩ =>
    ⟨y, ⟨u.elim fun _ c => c.1.1, (Pi.basisFun ℝ _).sum_repr (y - D.y₀) ▸ sum_mem fun i _ => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨Pi.single i 1, trivial, funext fun j => by simp [isAdicCompleteIdeal, Pi.single_apply, apply_ite]⟩)⟩, un.2 u⟩
  have existsCastSubmatrix : ∀ y, MvPolynomialIsHomogeneousCondition_4 e.w C y → ∃ a ∈ e.𝒜 3, ∃ g ∈ e.𝒢, ∃ j x E, SubringSubtypeCondition a g j ∧ a.subringInProof_3 x y E := fun y h => by
    obtain ⟨g, hg, x, E, o, m⟩ := e.addGtCard.2.2.2.evalEqFderiv p hp.out e.fix.1 e.w y h
    obtain ⟨a, ha, j, x', q, -, -, on⟩ := e.matrixInProof_50.ballContinuousAt g hg (x.codRestrict e.w.V m) y E o
    exact ⟨a, ha, g, hg, j, x', E, fun x y E o => ⟨E, (on x y E).1 o⟩, (on x' y E).2 (q.symm ▸ o)⟩
  refine ⟨e.matrixInProof_50.all, fun a h => (e.matrixInProof_50.phi _ a h).1, fun a h => (e.matrixInProof_50.fn _ a h).imp fun _ => Exists.imp fun _ => And.left,
    e.matrixInProof_50.eta _, e.matrixInProof_50.fin 1 (Nat.coprime_one_left p), existsCastSubmatrix, fun k h h' a b c d => ?_,
    fun y y' i a b c => (e.oneLtLog.red y y').2 ⟨i, a, b, c⟩, fun a ha b hb x x' y E E' o o' => ?_, ?_, mvPolynomialEqT⟩
  · obtain ⟨_, α, -, -, -, -, u⟩ := e.oneLtLog.dense.1 k _ _ (a.map _) (b.map _) (ws c) (ws d)
    exact ⟨_, un.1 (by rwa [_root_.map_mul])⟩
  · obtain ⟨c, hc, η, η', _, _, _, v, v', -⟩ := e.matrixInProof_50.meet _ a ha b hb x x' y E E' o o'
    exact ⟨c, hc, η, η', pMemIdeal v, pMemIdeal v'⟩
  obtain ⟨k, h, -, ⟨i, ch, -⟩, -⟩ := e.oneLtLog.idealIdentity_2.2
  obtain ⟨a, ha, g, hg, j, x, E, inrLeValuation, on⟩ := existsCastSubmatrix D.y₀ ⟨i, ch⟩
  haveI := (e.matrixInProof_50.phi _ a ha).1
  haveI : CharP (a.R ⧸ Ideal.span {(p : a.R)}) p := (CharP.charP_iff_prime_eq_zero hp.out).2 (by
    rw [← map_natCast (idealSpan_3 p a.R), matrixIdentity_91])
  obtain ⟨φ, ⟨q, -⟩, -⟩ := valuationEqMinpoly p _ a.R a.t ⟨a.aevalMemSubmodule_2, a.tendstoGtCompletion⟩ a.etaleLam a.R _ a.tendstoGtCompletion (Ideal.mem_span_singleton_self _)
    ((frobenius _ p).comp (Ideal.Quotient.mk _)) (fun i => a.t i ^ p) fun i => by simp [frobenius_def]
  have natDegreeEqQ : Lift a φ := fun f => Ideal.Quotient.eq.1 (by simpa [frobenius_def] using DFunLike.congr_fun q f)
  have h1 : D.Hom D 1 := ⟨fun x => by simp, fun y hy => (congrArg (· ∈ D.X) (trdegEqAdd y)).mpr hy⟩
  have hk : DenEqvCondition D D 1 1 := by
    refine ⟨one_pos, h1, 1, h1, mul_one _, mul_one _, fun i j => ⟨?_, ?_⟩⟩ <;> rw [one_apply] <;> split_ifs <;> simp
  obtain ⟨b, hb, η, c, x', φ', v, -, -, l', fl⟩ := e.matrixInProof_50.can _ a ha φ x _ E natDegreeEqQ on
    (e.matrixInProof_50.hs _ a ha φ 1 1 x E natDegreeEqQ (Nat.coprime_one_left p) hk ((trdegEqAdd _).symm ▸ on))
  obtain ⟨⟨n, hn⟩, t, -⟩ := e.oneLtLog.mulEqPow_2
  refine ⟨b, hb, g, hg, η.comp j, φ', e.δ, n, fun x y E o => (pMemIdeal v x y E o).elim fun _ => inrLeValuation _ _ _, l', hn, t, fun x y E o => ?_⟩
  obtain ⟨γ, hγ, -, _, E', -, o', -⟩ := e.matrixInProof_50.ord b hb φ' l' fl x y E o
  have : algebraicIndependentEqZero (D := D) (D' := D) (e.δ * isAlgebraicIff γ.1) y = algebraicIndependentEqZero (D := D) (D' := D) e.δ (arithmeticAction γ y) := by
    rw [algebraicIndependentEqZero, algebraicIndependentEqZero, arithmeticAction, mulVec_mulVec]
    congr 1
    ext i j
    simp [mul_apply]
  exact ⟨γ, hγ, E', this ▸ o'⟩

end PureShimura.PadicPlaces.idealMvPolynomial_6
