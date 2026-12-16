module
public import P.SmallPlaneModels.ChartEquations.ModByMonicHomApplyIteEqRight

@[expose] public section

noncomputable section

open Polynomial
open scoped Polynomial.Bivariate

namespace Arithmetic.CurveReduction

abbrev ClosedCarrier_2 (ι : Type) : Type 1 := ∀ (R : Type) [CommRing R], (ι → R) → Prop

abbrev ClosedCarrier (ι : Type) : Type 1 := ∀ (R : Type) [CommRing R], (ι → R) → R[X][Y]

variable {ι ι' : Type}

def ClosedImpl (P : ClosedCarrier_2 ι) : Prop :=
  ∃ I : Ideal (MvPolynomial ι ℤ), ∀ (R : Type) [CommRing R] (x : ι → R),
    P R x ↔ ∀ q ∈ I, MvPolynomial.aeval x q = 0

def NumberFieldIdealCondition_2 (E : ClosedCarrier ι) : Prop :=
  ∀ (R S : Type) [CommRing R] [CommRing S] (f : R →+* S) (x : ι → R),
    E S (fun l => f (x l)) = (E R x).map (mapRingHom f)

private theorem polynomialIdentity_10 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (x : ι → R)
    (q : MvPolynomial ι ℤ) : f (MvPolynomial.aeval x q) = MvPolynomial.aeval (fun l => f (x l)) q := by
  have := congrArg (fun g : MvPolynomial ι ℤ →ₐ[ℤ] S => g q) (MvPolynomial.comp_aeval x f.toIntAlgHom)
  simpa using this

private theorem closedInProof_33 {P : ClosedCarrier_2 ι} (T : Set (MvPolynomial ι ℤ))
    (hT : ∀ (R : Type) [CommRing R] (x : ι → R), P R x ↔ ∀ q ∈ T, MvPolynomial.aeval x q = 0) : ClosedImpl P := by
  refine ⟨Ideal.span T, fun R _ x => (hT R x).trans ⟨fun h q hq => ?_, fun h q hq => h q (Ideal.subset_span hq)⟩⟩
  have hle : Ideal.span T ≤ RingHom.ker (MvPolynomial.aeval x) :=
    Ideal.span_le.mpr fun q hq => RingHom.mem_ker.mpr (h q hq)
  exact RingHom.mem_ker.mp (hle hq)

namespace NumberFieldIdealCondition_2

variable {E E' : ClosedCarrier ι}

theorem existsArithmeticAbelianHeights (l : ι) : NumberFieldIdealCondition_2 fun _ _ x => C (C (x l)) := by
  intro R S _ _ f x
  simp

theorem natCast (n : ℕ) : NumberFieldIdealCondition_2 (ι := ι) fun R _ _ => (n : R[X][Y]) := by
  intro R S _ _ f x
  simp

theorem ackMembership : NumberFieldIdealCondition_2 (ι := ι) fun R _ _ => (1 : R[X][Y]) := by
  intro R S _ _ f x
  simp

theorem closedInProof_13 : NumberFieldIdealCondition_2 (ι := ι) fun R _ _ => (C X : R[X][Y]) := by
  intro R S _ _ f x
  simp

theorem closedInProof_10 : NumberFieldIdealCondition_2 (ι := ι) fun R _ _ => (Y : R[X][Y]) := by
  intro R S _ _ f x
  simp

theorem add (h : NumberFieldIdealCondition_2 E) (h' : NumberFieldIdealCondition_2 E') : NumberFieldIdealCondition_2 fun R _ x => E R x + E' R x := by
  intro R S _ _ f x
  simp only [h R S f x, h' R S f x, Polynomial.map_add]

theorem intermediateFieldGt (h : NumberFieldIdealCondition_2 E) (h' : NumberFieldIdealCondition_2 E') : NumberFieldIdealCondition_2 fun R _ x => E R x - E' R x := by
  intro R S _ _ f x
  simp only [h R S f x, h' R S f x, Polynomial.map_sub]

theorem mul (h : NumberFieldIdealCondition_2 E) (h' : NumberFieldIdealCondition_2 E') : NumberFieldIdealCondition_2 fun R _ x => E R x * E' R x := by
  intro R S _ _ f x
  simp only [h R S f x, h' R S f x, Polynomial.map_mul]

theorem pow (h : NumberFieldIdealCondition_2 E) (n : ℕ) : NumberFieldIdealCondition_2 fun R _ x => E R x ^ n := by
  intro R S _ _ f x
  simp only [h R S f x, Polynomial.map_pow]

theorem mprInProof {α : Type} (s : Finset α) {E : α → ClosedCarrier ι} (h : ∀ a ∈ s, NumberFieldIdealCondition_2 (E a)) :
    NumberFieldIdealCondition_2 fun R _ x => ∑ a ∈ s, E a R x := by
  intro R S _ _ f x
  rw [Polynomial.map_sum]
  exact Finset.sum_congr rfl fun a ha => h a ha R S f x

theorem inlMemInr {α : Type} (s : Finset α) {E : α → ClosedCarrier ι} (h : ∀ a ∈ s, NumberFieldIdealCondition_2 (E a)) :
    NumberFieldIdealCondition_2 fun R _ x => ∏ a ∈ s, E a R x := by
  intro R S _ _ f x
  rw [Polynomial.map_prod]
  exact Finset.prod_congr rfl fun a ha => h a ha R S f x

theorem derivPowerSeries (h : NumberFieldIdealCondition_2 E) : NumberFieldIdealCondition_2 fun R _ x => Polynomial.derivative (E R x) := by
  intro R S _ _ f x
  simp only [h R S f x, Polynomial.derivative_map]

theorem arithmeticGt_5 (h : NumberFieldIdealCondition_2 E) : NumberFieldIdealCondition_2 fun R _ x => Arithmetic.CurveReduction.arithmeticGt_5 (E R x) := by
  intro R S _ _ f x
  simp only [h R S f x, mapRingHomIdentity_16]

theorem arithmeticGt_4 (h : NumberFieldIdealCondition_2 E) (h' : NumberFieldIdealCondition_2 E') : NumberFieldIdealCondition_2 fun R _ x => Arithmetic.CurveReduction.arithmeticGt_4 (E R x) (E' R x) := by
  intro R S _ _ f x
  simp only [h R S f x, h' R S f x, mapRingHomIdentity_25]

theorem arithmeticGt {E'' : ClosedCarrier ι} (h : NumberFieldIdealCondition_2 E) (h' : NumberFieldIdealCondition_2 E') (h'' : NumberFieldIdealCondition_2 E'') :
    NumberFieldIdealCondition_2 fun R _ x => Arithmetic.CurveReduction.arithmeticGt (E R x) (E' R x) (E'' R x) := by
  intro R S _ _ f x
  simp only [h R S f x, h' R S f x, h'' R S f x, mapRingHomIdentity_2]

theorem divModByMonicUnique (h : NumberFieldIdealCondition_2 E) (h' : NumberFieldIdealCondition_2 E') (hm : ∀ (R : Type) [CommRing R] (x : ι → R), (E' R x).Monic) :
    NumberFieldIdealCondition_2 fun R _ x => E R x %ₘ E' R x := by
  intro R S _ _ f x
  simp only [h R S f x, h' R S f x, Polynomial.map_modByMonic _ (hm R x)]

theorem polynomialMapDivByMonicGt (h : NumberFieldIdealCondition_2 E) (h' : NumberFieldIdealCondition_2 E') (hm : ∀ (R : Type) [CommRing R] (x : ι → R), (E' R x).Monic) :
    NumberFieldIdealCondition_2 fun R _ x => E R x /ₘ E' R x := by
  intro R S _ _ f x
  simp only [h R S f x, h' R S f x, Polynomial.map_divByMonic _ (hm R x)]

private theorem bivariateIdentity_3 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (p : R[X][Y]) :
    Bivariate.swap (p.map (mapRingHom f)) = (Bivariate.swap p).map (mapRingHom f) := by
  induction p using Polynomial.induction_on' with
  | add p p' hp hp' => simp only [Polynomial.map_add, map_add, hp, hp']
  | monomial n q =>
    induction q using Polynomial.induction_on' with
    | add q q' hq hq' => simp only [Polynomial.map_add, map_add, hq, hq']
    | monomial m r => simp [Polynomial.map_monomial, Bivariate.swap_monomial_monomial]

theorem swap (h : NumberFieldIdealCondition_2 E) : NumberFieldIdealCondition_2 fun R _ x => Bivariate.swap (E R x) := by
  intro R S _ _ f x
  simp only [h R S f x, bivariateIdentity_3]

theorem coeffGt_3 (h : NumberFieldIdealCondition_2 E) (j : ℕ) : NumberFieldIdealCondition_2 fun R _ x => C ((E R x).coeff j) := by
  intro R S _ _ f x
  simp [h R S f x, Polynomial.coeff_map]

theorem coeff (h : NumberFieldIdealCondition_2 E) (i j : ℕ) : NumberFieldIdealCondition_2 fun R _ x => C (C (((E R x).coeff j).coeff i)) := by
  intro R S _ _ f x
  simp [h R S f x, Polynomial.coeff_map]

theorem arithmeticGt_3 {d : ℕ} (l : ArithmeticCarrier_4 d → ι) : NumberFieldIdealCondition_2 fun _ _ x => Arithmetic.CurveReduction.arithmeticGt_3 fun q => x (l q) := by
  intro R S _ _ f x
  exact mapRingHomIdentity_9 f _

theorem arithmeticGt_6 {d : ℕ} (l : ArithmeticCarrier_4 d → ι) :
    NumberFieldIdealCondition_2 fun _ _ x => Arithmetic.CurveReduction.arithmeticGt_6 fun q => x (l q) := by
  intro R S _ _ f x
  exact mapRingHomIdentity_11 f _

theorem arithmeticPolynomial (n : ℕ) (a : Fin (n + 1) × Fin (n - 1)) :
    NumberFieldIdealCondition_2 (ι := ι) fun R _ _ => Arithmetic.CurveReduction.arithmeticPolynomial R n a := by
  intro R S _ _ f x
  simp [Arithmetic.CurveReduction.arithmeticPolynomial, Polynomial.map_monomial]

theorem comp (h : NumberFieldIdealCondition_2 E) (j : ι → ι') : NumberFieldIdealCondition_2 fun R _ x => E R fun l => x (j l) := by
  intro R S _ _ f x
  exact h R S f fun l => x (j l)

private theorem mvPolynomialIdentity_545 (h : NumberFieldIdealCondition_2 E) (R : Type) [CommRing R] (x : ι → R) :
    E R x = (E (MvPolynomial ι ℤ) MvPolynomial.X).map (mapRingHom (MvPolynomial.aeval x).toRingHom) := by
  have hx : (fun l => (MvPolynomial.aeval x).toRingHom (MvPolynomial.X l : MvPolynomial ι ℤ)) = x := funext fun l => by
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X]
  have := h (MvPolynomial ι ℤ) R (MvPolynomial.aeval x).toRingHom MvPolynomial.X
  rwa [hx] at this

end NumberFieldIdealCondition_2

namespace ClosedImpl

variable {P Q : ClosedCarrier_2 ι} {E E' : ClosedCarrier ι}

theorem congr (h : ClosedImpl P) (hPQ : ∀ (R : Type) [CommRing R] (x : ι → R), P R x ↔ Q R x) : ClosedImpl Q := by
  obtain ⟨I, hI⟩ := h
  exact ⟨I, fun R _ x => (hPQ R x).symm.trans (hI R x)⟩

theorem aEqZero (h : NumberFieldIdealCondition_2 E) : ClosedImpl fun R _ x => E R x = 0 := by
  refine closedInProof_33 (Set.range fun p : ℕ × ℕ => ((E (MvPolynomial ι ℤ) MvPolynomial.X).coeff p.2).coeff p.1)
    fun R _ x => ?_
  rw [h.mvPolynomialIdentity_545 R x, Set.forall_mem_range]
  constructor
  · intro hE p
    have := congrArg (fun u : R[X][Y] => (u.coeff p.2).coeff p.1) hE
    simpa [Polynomial.coeff_map] using this
  · intro hE
    ext j i
    simpa [Polynomial.coeff_map] using hE (i, j)

theorem eq (h : NumberFieldIdealCondition_2 E) (h' : NumberFieldIdealCondition_2 E') : ClosedImpl fun R _ x => E R x = E' R x :=
  (aEqZero (h.intermediateFieldGt h')).congr fun _ _ _ => sub_eq_zero

theorem mvPolynomialEqAlgebraMap_2 (q q' : MvPolynomial ι ℤ) :
    ClosedImpl fun _ _ x => MvPolynomial.aeval x q = MvPolynomial.aeval x q' :=
  closedInProof_33 {q - q'} fun _ _ x => by simp [sub_eq_zero]

theorem mulIdentity_10 (h : NumberFieldIdealCondition_2 E) (h' : NumberFieldIdealCondition_2 E') (hm : ∀ (R : Type) [CommRing R] (x : ι → R), (E R x).Monic) :
    ClosedImpl fun R _ x => E R x ∣ E' R x :=
  (aEqZero (h'.divModByMonicUnique h hm)).congr fun R _ x => Polynomial.modByMonic_eq_zero_iff_dvd (hm R x)

theorem depGt (h : ClosedImpl P) (h' : ClosedImpl Q) : ClosedImpl fun R _ x => P R x ∧ Q R x := by
  obtain ⟨I, hI⟩ := h
  obtain ⟨J, hJImpl⟩ := h'
  refine closedInProof_33 ((I : Set (MvPolynomial ι ℤ)) ∪ J) fun R _ x => ?_
  rw [hI R x, hJImpl R x]
  simp only [Set.mem_union, SetLike.mem_coe]
  exact ⟨fun hx q hq => hq.elim (hx.1 q) (hx.2 q), fun hx => ⟨fun q hq => hx q (.inl hq), fun q hq => hx q (.inr hq)⟩⟩

theorem forall' {α : Sort*} {P : α → ClosedCarrier_2 ι} (h : ∀ a, ClosedImpl (P a)) : ClosedImpl fun R _ x => ∀ a, P a R x := by
  choose I hI using h
  refine closedInProof_33 (⋃ a, (I a : Set (MvPolynomial ι ℤ))) fun R _ x => ?_
  simp only [hI _ R x, Set.mem_iUnion, SetLike.mem_coe]
  exact ⟨fun hx q ⟨a, hq⟩ => hx a q hq, fun hx a q hq => hx q ⟨a, hq⟩⟩

theorem comp (h : ClosedImpl P) (j : ι → ι') : ClosedImpl fun R _ x => P R fun l => x (j l) := by
  obtain ⟨I, hI⟩ := h
  refine closedInProof_33 (MvPolynomial.rename j '' (I : Set (MvPolynomial ι ℤ))) fun R _ x => ?_
  rw [hI R, Set.forall_mem_image]
  simp only [MvPolynomial.aeval_rename, SetLike.mem_coe]
  rfl

theorem map (h : ClosedImpl P) {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {x : ι → R} (hx : P R x) :
    P S fun l => f (x l) := by
  obtain ⟨I, hI⟩ := h
  refine (hI S _).mpr fun q hq => ?_
  rw [← polynomialIdentity_10, (hI R x).mp hx q hq, map_zero]

theorem polynomialMonic (h : ClosedImpl P) {R Ω : Type} [CommRing R] {S : Ω → Type} [∀ o, CommRing (S o)]
    (f : ∀ o, R →+* S o) (hf : ∀ r, (∀ o, f o r = 0) → r = 0) {x : ι → R} (hx : ∀ o, P (S o) fun l => f o (x l)) :
    P R x := by
  obtain ⟨I, hI⟩ := h
  refine (hI R x).mpr fun q hq => hf _ fun o => ?_
  rw [polynomialIdentity_10]
  exact (hI (S o) _).mp (hx o) q hq

theorem mapRingHomGt_2 {α : Type} [DecidableEq α] {d : ℕ} (l : α → ArithmeticCarrier_4 d → ι) {v : α → ClosedCarrier ι}
    (h : ∀ a, NumberFieldIdealCondition_2 (v a)) : ClosedImpl fun R _ x => CoeffCondition_9 (fun a q => x (l a q)) fun a => v a R x := by
  refine forall' fun a => forall' fun b => ?_
  have hE : NumberFieldIdealCondition_2 fun R _ x =>
      ∑ q : ArithmeticCarrier_4 d, C (C (x (l a q))) * C (C (((v b R x).coeff q.1.2.val).coeff q.1.1.val)) :=
    NumberFieldIdealCondition_2.mprInProof _ fun q _ => (NumberFieldIdealCondition_2.existsArithmeticAbelianHeights _).mul ((h b).coeff _ _)
  refine (eq hE (NumberFieldIdealCondition_2.natCast (if a = b then 1 else 0))).congr fun R _ x => ?_
  have hc : (((if a = b then 1 else 0 : ℕ)) : R[X][Y]) = C (C (if a = b then 1 else 0)) := by
    split_ifs <;> simp
  simp only [← map_mul, ← map_sum, hc, C_inj]
  rfl

end ClosedImpl

end Arithmetic.CurveReduction
