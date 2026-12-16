module

public import P.EffectiveFunctionFields.PrimitiveElementModels.ValuationConditionArithmetic2
public import P.EffectiveFunctionFields.PrimitiveElementModels.AlgOfSizeOfDigitsFin
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.RingTheory.Polynomial.RationalRoot

noncomputable section

namespace Arithmetic.AbelianHeights.ThetaNullHeight.ValuationConditionArithmetic.ValuationConditionArithmetic_4

open Arithmetic.V.EffectiveForm EffectiveAlgebra.MinimalPrimTheory

section Bezout
open Polynomial

variable {R : Type} [CommRing R]

theorem logDistinct (f g : R[X]) {m n : ℕ} (hf : f.natDegree ≤ m) (hg : g.natDegree ≤ n) (hm : 0 < m) :
    ∃ p q : R[X], f * p + g * q = C (f.resultant g m n) ∧ q.natDegree < m ∧
      ∀ k, ∃ c : Fin (m + n) → R, (∀ i, c i = 0 ∨ c i = 1) ∧
        q.coeff k = ∑ i, (sylvester f g m n).adjugate i ⟨0, by omega⟩ * c i := by
  classical
  let one : R[X]_(m + n) := degreeLT.basis R (m + n) ⟨0, by omega⟩
  have honeImpl : (one : R[X]) = 1 := by simp [one]
  let V := adjSylvester (m := m) (n := n) f g one
  have hV : V = ∑ i, (sylvester f g m n).adjugate i ⟨0, by omega⟩ • degreeLT.basisProd R m n i := by
    simp only [V, adjSylvester, one, Matrix.toLin_self]
    rfl
  have hidImpl : f * (V.2 : R[X]) + g * (V.1 : R[X]) = C (f.resultant g m n) := by
    have h := congr(($(sylveserMap_comp_adjSylvester f g hf hg) one).1)
    simpa [V, honeImpl, Algebra.smul_def] using h
  refine ⟨V.2, V.1, hidImpl, ?_, fun k => ⟨fun i => ((degreeLT.basisProd R m n i).1 : R[X]).coeff k, fun i => ?_, ?_⟩⟩
  · have h1 := V.1.2
    rw [mem_degreeLT] at h1
    by_cases h0 : (V.1 : R[X]) = 0
    · rw [h0, natDegree_zero]; exact hm
    · exact (natDegree_lt_iff_degree_lt h0).2 h1
  · induction i using Fin.addCases with
    | left j =>
      simp only [degreeLT.basisProd_castAdd, degreeLT.basis_val, coeff_X_pow]
      split_ifs <;> simp
    | right j => simp [degreeLT.basisProd_natAdd]
  · rw [hV]
    simp only [Prod.fst_sum, Prod.smul_fst, Submodule.coe_sum, Submodule.coe_smul, finset_sum_coeff, coeff_smul,
      smul_eq_mul]

end Bezout

open MvPolynomial

section PairFilterLogUpdateCommData
variable {σ : Type}

theorem boundedDegreeMembership_2 {τ : Type} {g : ℕ} (s : Finset τ) (f : τ → MvPolynomial σ ℤ) (h : ∀ i ∈ s, Bounded g (f i)) :
    Bounded (g + s.card) (∑ i ∈ s, f i) :=
  ((boundedDegree_2 σ τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 s f h).1

theorem boundedDegree_7 {g g' : ℕ} (h : g ≤ g') {q : Polynomial (MvPolynomial σ ℤ)} (hq : NatDegreeBoundedDegreeCondition g q) :
    NatDegreeBoundedDegreeCondition g' q :=
  ⟨hq.1.trans h, fun k => boundedDegree_8 h (hq.2 k)⟩

theorem mvPolynomialOptionEquivLeft {g g' : ℕ} {P Q : Polynomial (MvPolynomial σ ℤ)} (hP : NatDegreeBoundedDegreeCondition g P)
    (hQ : NatDegreeBoundedDegreeCondition g' Q) : NatDegreeBoundedDegreeCondition (2 * (g + g') + 1) (P * Q) := by
  classical
  have hdegImpl : (P * Q).natDegree ≤ g + g' := Polynomial.natDegree_mul_le.trans (add_le_add hP.1 hQ.1)
  refine ⟨hdegImpl.trans (by omega), fun k => ?_⟩
  by_cases hk : k ≤ g + g'
  · rw [Polynomial.coeff_mul]
    refine boundedDegree_8 ?_ (boundedDegreeMembership_2 _ _ fun x _ => boundedDegree_3 (hP.2 x.1) (hQ.2 x.2))
    rw [Finset.Nat.card_antidiagonal]
    omega
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
    exact boundedDegreeMvPolynomial_3 _

theorem boundedDegreeHomogeneousComponent {g : ℕ} {φ : MvPolynomial σ ℤ} (h : Bounded g φ) (j : ℕ) :
    Bounded g (homogeneousComponent j φ) := by
  classical
  have hs : (homogeneousComponent j φ).support ⊆ φ.support := by
    rw [support_homogeneousComponent]; exact Finset.filter_subset _ _
  refine ⟨le_trans ?_ h.1, le_trans ?_ h.2⟩
  · unfold totalDegree; exact Finset.sup_mono hs
  · calc ∑ a ∈ (homogeneousComponent j φ).support, ((homogeneousComponent j φ).coeff a).natAbs
        ≤ ∑ a ∈ (homogeneousComponent j φ).support, (φ.coeff a).natAbs :=
          Finset.sum_le_sum fun a _ => by rw [coeff_homogeneousComponent]; split_ifs <;> simp
      _ ≤ _ := Finset.sum_le_sum_of_subset hs

theorem boundedDegreeCard_3 {τ : Type} [Fintype τ] [DecidableEq τ] {b : ℕ} (M : Matrix τ τ (MvPolynomial σ ℤ))
    (h : ∀ i j, Bounded b (M i j)) (i j : τ) :
    Bounded (Fintype.card τ * (b + Fintype.card τ)) (M.adjugate i j) := by
  rw [Matrix.adjugate_apply]
  refine boundedDegreeCard _ fun k l => ?_
  rw [Matrix.updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]
    split_ifs
    · simpa using boundedDegreeMvPolynomial_4 (σ := σ) (g := b) 1 (by simpa using Nat.one_le_two_pow)
    · exact boundedDegreeMvPolynomial_3 _
  · exact h _ _

end PairFilterLogUpdateCommData

section Expansion
variable {σ K L : Type} [Field K] [Field L] [Algebra K L]

theorem aevalEqAlgebraMap_3 {A : Type} [CommRing A] {P : MvPolynomial σ ℤ} {d : ℕ}
    (hP : P.IsHomogeneous d) (a : A) (z : σ → A) : aeval (fun j => a * z j) P = a ^ d * aeval z P := by
  classical
  rw [aeval_def, aeval_def, eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hw := hP (mem_support_iff.mp hm)
  simp only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one, Finsupp.sum] at hw
  simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hw]
  ring

theorem aevalEqAlgebraMap_2 {P : MvPolynomial σ ℤ} {d : ℕ} (hP : P.IsHomogeneous d) (T : L)
    (κ : σ → K) : aeval (fun j => T * algebraMap K L (κ j)) P = T ^ d * algebraMap K L (aeval κ P) := by
  rw [aevalEqAlgebraMap_3 hP, show (fun j => algebraMap K L (κ j)) = algebraMap K L ∘ κ from rfl,
    aeval_algebraMap_apply]

def powerSeriesExpand (κ : σ → K) (N : MvPolynomial σ ℤ) : Polynomial K :=
  ∑ m ∈ Finset.range (N.totalDegree + 1), Polynomial.C (aeval κ (homogeneousComponent m N)) * Polynomial.X ^ m

theorem coeffEqAeval_6 (κ : σ → K) (N : MvPolynomial σ ℤ) (k : ℕ) :
    (powerSeriesExpand κ N).coeff k = aeval κ (homogeneousComponent k N) := by
  classical
  simp only [powerSeriesExpand, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow, Finset.sum_ite_eq,
    Finset.mem_range]
  split_ifs with h
  · rfl
  · rw [homogeneousComponent_eq_zero _ _ (by omega), map_zero]

theorem polynomialEqAeval_7 (T : L) (κ : σ → K) (N : MvPolynomial σ ℤ) :
    Polynomial.aeval T (powerSeriesExpand κ N) = aeval (fun j => T * algebraMap K L (κ j)) N := by
  conv_rhs => rw [← sum_homogeneousComponent N]
  simp only [powerSeriesExpand, map_sum, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [aevalEqAlgebraMap_2 (homogeneousComponent_isHomogeneous m N)]
  ring

def polynomialInProof_49 (κ : σ → K) (c : K) (wt : ℕ) (Q : Polynomial (MvPolynomial σ ℤ)) : Polynomial K :=
  ∑ i ∈ Finset.range (Q.natDegree + 1), powerSeriesExpand κ (Q.coeff i) * Polynomial.C (c ^ i) * Polynomial.X ^ (wt * i)

theorem polynomialEqEval_16 (T : L) (κ : σ → K) (c : K) (wt : ℕ) (Q : Polynomial (MvPolynomial σ ℤ)) :
    Polynomial.aeval T (polynomialInProof_49 κ c wt Q) =
      Q.eval₂ (aeval (fun j => T * algebraMap K L (κ j))).toRingHom (algebraMap K L c * T ^ wt) := by
  rw [Polynomial.eval₂_eq_sum_range, polynomialInProof_49, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, polynomialEqAeval_7, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, mul_pow, ← pow_mul]
  ring

def finrankLeCard (wt j : ℕ) (Q : Polynomial (MvPolynomial σ ℤ)) : Polynomial (MvPolynomial σ ℤ) :=
  ∑ i ∈ (Finset.range (Q.natDegree + 1)).filter (fun i => wt * i ≤ j),
    Polynomial.monomial i (homogeneousComponent (j - wt * i) (Q.coeff i))

theorem coeffEqHomogeneousComponent_2 (wt j : ℕ) (Q : Polynomial (MvPolynomial σ ℤ)) (i : ℕ) :
    (finrankLeCard wt j Q).coeff i = if wt * i ≤ j then homogeneousComponent (j - wt * i) (Q.coeff i) else 0 := by
  classical
  simp only [finrankLeCard, Polynomial.finset_sum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq',
    Finset.sum_ite_eq, Finset.mem_filter, Finset.mem_range]
  by_cases h : i < Q.natDegree + 1
  · simp [h]
  · simp [h, Polynomial.coeff_eq_zero_of_natDegree_lt (show Q.natDegree < i by omega)]

theorem evalEqAlgebraMap_2 (T : L) (κ : σ → K) (c : K) (wt j : ℕ) (Q : Polynomial (MvPolynomial σ ℤ)) :
    (finrankLeCard wt j Q).eval₂ (aeval (fun k => T * algebraMap K L (κ k))).toRingHom (algebraMap K L c * T ^ wt) =
      T ^ j * algebraMap K L ((polynomialInProof_49 κ c wt Q).coeff j) := by
  classical
  have hcoeff : (polynomialInProof_49 κ c wt Q).coeff j = ∑ i ∈ (Finset.range (Q.natDegree + 1)).filter (fun i => wt * i ≤ j),
      aeval κ (homogeneousComponent (j - wt * i) (Q.coeff i)) * c ^ i := by
    rw [Finset.sum_filter, polynomialInProof_49, Polynomial.finset_sum_coeff]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.coeff_mul_X_pow', Polynomial.coeff_mul_C, coeffEqAeval_6]
  rw [hcoeff, finrankLeCard, Polynomial.eval₂_finset_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hle : wt * i ≤ j := (Finset.mem_filter.1 hi).2
  have hT : T ^ j = T ^ (j - wt * i) * T ^ (wt * i) := by rw [← pow_add, Nat.sub_add_cancel hle]
  rw [Polynomial.eval₂_monomial]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [aevalEqAlgebraMap_2 (homogeneousComponent_isHomogeneous _ _), map_mul, map_pow, mul_pow, ← pow_mul,
    hT]
  ring

end Expansion

section Cone
variable {ι α β : Type} [Fintype α] [Fintype β] {K L : Type} [Field K] [Field L] [CharZero L] [Algebra K L]
  {s ρ n : ℕ} {w : ι → K} {θ : α → ι} {u : β → ι} {T : L}

open Arithmetic.AbelianHeights.ThetaNullHeight.LiftCondition_3

theorem formsIdentity_3 {S S' : Type} [CommRing S] [CommRing S'] (φ : S →+* S') {m : ℕ} (ℓ : Fin m → β × α × α → ℤ)
    (ρ : ℕ) (θ : α → ι) (u : β → ι) (x : Option ι → S) (j : Fin m) :
    φ (formsImpl ℓ ρ θ u x j) = formsImpl ℓ ρ θ u (φ ∘ x) j := by
  simp [formsImpl, isHomogeneousEqEval_2, map_sum, map_mul, map_pow, map_intCast]

theorem algebraMapIdentity_89 (C : LiftCondition_3.Cone s ρ w θ u T n) (j : Fin (n + 2)) :
    formsEncodeBound C j = T * algebraMap K L (formsImpl C.ℓ ρ θ u (fun o : Option ι => o.elim 1 w) j) := by
  have h := formsIdentity_3 (algebraMap K L) C.ℓ ρ θ u (fun o : Option ι => o.elim 1 w) j
  rw [h, formsEncodeBound, formsImpl, formsImpl, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [isHomogeneousEqEval_2, encodeBound, Function.comp, Option.elim, map_one]
  ring

theorem aevalNeZero_21 (C : LiftCondition_3.Cone s ρ w θ u T n) {Δ : MvPolynomial (Fin (n + 2)) ℤ}
    (hΔ : Δ ≠ 0) : aeval (formsEncodeBound C) Δ ≠ 0 := by
  have h : aeval (formsEncodeBound C) Δ = aeval (R := ℚ) (formsEncodeBound C) (map (Int.castRingHom ℚ) Δ) := by
    rw [show (Int.castRingHom ℚ) = algebraMap ℤ ℚ from rfl, aeval_map_algebraMap]
  rw [h]
  intro h0
  apply hΔ
  have h1 : map (Int.castRingHom ℚ) Δ = 0 := C.indep.eq_zero_of_aeval_eq_zero _ h0
  exact MvPolynomial.map_injective _ (Int.castRingHom ℚ).injective_int (by rw [h1, map_zero])

theorem derivationIdentity_12 (C : LiftCondition_3.Cone s ρ w θ u T n) (P Q : Polynomial (MvPolynomial (Fin (n + 2)) ℤ)) :
    derivationInProof_2 C (P * Q) = derivationInProof_2 C P * derivationInProof_2 C Q := Polynomial.eval₂_mul _ _

theorem derivationIdentity_103 (C : LiftCondition_3.Cone s ρ w θ u T n) (P Q : Polynomial (MvPolynomial (Fin (n + 2)) ℤ)) :
    derivationInProof_2 C (P + Q) = derivationInProof_2 C P + derivationInProof_2 C Q := Polynomial.eval₂_add _ _

theorem derivationEqMvPolynomial (C : LiftCondition_3.Cone s ρ w θ u T n) (a : MvPolynomial (Fin (n + 2)) ℤ) :
    derivationInProof_2 C (Polynomial.C a) = aeval (formsEncodeBound C) a := by simp [derivationInProof_2]

theorem primeInProof_31 (C : LiftCondition_3.Cone s ρ w θ u T n) : Prime C.F := by
  refine ⟨C.monic.ne_zero, fun hu => ?_, fun a b hab => ?_⟩
  · have h1 := (C.minimal 1).2 hu.dvd
    simp at h1
  · have h := (C.minimal (a * b)).2 hab
    rw [Polynomial.eval₂_mul, mul_eq_zero] at h
    exact h.imp (C.minimal a).1 (C.minimal b).1

theorem natDegreePos_8 (C : LiftCondition_3.Cone s ρ w θ u T n) : 0 < C.F.natDegree := by
  by_contra h
  have hF : C.F = 1 := Polynomial.eq_one_of_monic_natDegree_zero C.monic (by omega)
  exact (primeInProof_31 C).not_unit (by rw [hF]; exact isUnit_one)

theorem resultantNeZero (C : LiftCondition_3.Cone s ρ w θ u T n) (P : Polynomial (MvPolynomial (Fin (n + 2)) ℤ))
    (hP : derivationInProof_2 C P ≠ 0) : C.F.resultant P C.F.natDegree P.natDegree ≠ 0 := by
  classical
  have hinj : Function.Injective (algebraMap (MvPolynomial (Fin (n + 2)) ℤ)
      (FractionRing (MvPolynomial (Fin (n + 2)) ℤ))) := IsFractionRing.injective _ _
  have hirr : Irreducible (C.F.map (algebraMap (MvPolynomial (Fin (n + 2)) ℤ)
      (FractionRing (MvPolynomial (Fin (n + 2)) ℤ)))) :=
    (C.monic.irreducible_iff_irreducible_map_fraction_map).1 (primeInProof_31 C).irreducible
  have hnd : ¬ C.F ∣ P := fun h => hP ((C.minimal P).2 h)
  have hcop := hirr.coprime_iff_not_dvd.2 fun h => hnd ((Polynomial.map_dvd_map _ hinj C.monic).1 h)
  have h := Polynomial.resultant_ne_zero _ _ hcop
  rw [Polynomial.natDegree_map_eq_of_injective hinj, Polynomial.natDegree_map_eq_of_injective hinj,
    Polynomial.resultant_map_map] at h
  exact fun h0 => h (by rw [h0, map_zero])

def bound (g : ℕ) : ℕ := (11 * g + 3) * (21 * g + 6) + 14 * g + 3

theorem sqrtLeExp {G : ℕ → ℕ} (hG : ValuationCondition G) (g : ℕ) : bound g ≤ G^[2000] g := by
  have h2 : g + 2 ≤ G^[2] g := hG.up (i := 1) (by simpa using hG.addBound_4 g) (by norm_num)
  have h3 : 1000 * (g + 2) ≤ G^[3] g := hG.mulLeMax (hG.powBoundInProof_7 g) h2
  have h4 : 1000 * (g + 2) * (g + 2) ≤ G^[4] g := hG.mulLeMax h3 (hG.up h2 (by norm_num))
  refine le_trans ?_ (hG.up h4 (by norm_num))
  unfold bound
  nlinarith

theorem sMemEval (hT : Transcendental K T) (C : LiftCondition_3.Cone s ρ w θ u T n) (c0 : K)
    (hy : C.y = algebraMap K L c0 * T ^ C.wt) {g : ℕ} (hF : NatDegreeBoundedDegreeCondition g C.F)
    (D : MvPolynomial (Fin (n + 2)) ℤ) (num : Option ι → Polynomial (MvPolynomial (Fin (n + 2)) ℤ))
    (hDb : Bounded g D) (hnum : ∀ o, NatDegreeBoundedDegreeCondition g (num o)) (hD0 : D ≠ 0)
    (isHomogeneousTotalDegree_4 : D.IsHomogeneous D.totalDegree) (heval : ∀ o, derivationInProof_2 C (num o) = aeval (formsEncodeBound C) D * encodeBound T w o)
    (a b : ι) (ha : w a ≠ 0) (hb : w b ≠ 0) :
    ∃ (D' : MvPolynomial (Fin (n + 2)) ℤ) (p : Polynomial (MvPolynomial (Fin (n + 2)) ℤ)),
      Bounded (bound g) D' ∧ NatDegreeBoundedDegreeCondition (bound g) p ∧ D' ≠ 0 ∧ D'.IsHomogeneous D'.totalDegree ∧
      derivationInProof_2 C p * (encodeBound T w none * encodeBound T w (some a) * encodeBound T w (some b)) = aeval (formsEncodeBound C) D' := by
  classical
  obtain ⟨κ, hκ⟩ : ∃ κ : Fin (n + 2) → K, ∀ j, formsEncodeBound C j = T * algebraMap K L (κ j) := ⟨_, algebraMapIdentity_89 C⟩
  have ht : formsEncodeBound C = fun j => T * algebraMap K L (κ j) := funext hκ
  have logHeightLeFinrank : ∀ Q, derivationInProof_2 C Q =
      Q.eval₂ (aeval (fun j => T * algebraMap K L (κ j))).toRingHom (algebraMap K L c0 * T ^ C.wt) := fun Q => by
    rw [derivationInProof_2, ht, hy]
  have hMulEqAlgebraMap : encodeBound T w none * encodeBound T w (some a) * encodeBound T w (some b) = T * algebraMap K L (w a * w b) := by
    simp only [encodeBound, Option.elim, map_mul]; ring
  have hD : aeval (formsEncodeBound C) D = T ^ D.totalDegree * algebraMap K L (aeval κ D) := by
    rw [ht, aevalEqAlgebraMap_2 isHomogeneousTotalDegree_4]
  let P := num none * num (some a) * num (some b)
  have hAlgebraicNumbersDivisibility : derivationInProof_2 C P = aeval (formsEncodeBound C) D ^ 3 * (T * algebraMap K L (w a * w b)) := by
    rw [← hMulEqAlgebraMap]; simp only [P, derivationIdentity_12, heval]; ring
  have hPNeBot : derivationInProof_2 C P ≠ 0 := by
    rw [hAlgebraicNumbersDivisibility]
    exact mul_ne_zero (pow_ne_zero _ (aevalNeZero_21 C hD0))
      (mul_ne_zero hT.ne_zero ((map_ne_zero _).2 (mul_ne_zero ha hb)))
  have hN := resultantNeZero C P hPNeBot
  obtain ⟨p1, q, hidImpl, hPolynomialIntegral, hqc⟩ := logDistinct C.F P le_rfl le_rfl (natDegreePos_8 C)
  have hMvPolynomialEqZero_3 : derivationInProof_2 C C.F = 0 := (C.minimal C.F).2 dvd_rfl
  have hNt : aeval (formsEncodeBound C) (C.F.resultant P C.F.natDegree P.natDegree) = derivationInProof_2 C q * derivationInProof_2 C P := by
    have h := congrArg (derivationInProof_2 C) hidImpl
    rw [derivationIdentity_103, derivationIdentity_12, derivationIdentity_12, hMvPolynomialEqZero_3, derivationEqMvPolynomial] at h
    rw [← h]; ring
  have aevalEqEvalEval : powerSeriesExpand κ (C.F.resultant P C.F.natDegree P.natDegree) = polynomialInProof_49 κ c0 C.wt q *
      Polynomial.C (aeval κ D ^ 3 * (w a * w b)) * Polynomial.X ^ (3 * D.totalDegree + 1) := by
    refine sub_eq_zero.1 (transcendental_iff.1 hT _ ?_)
    rw [map_sub, polynomialEqAeval_7, ← ht, hNt, map_mul, map_mul, polynomialEqEval_16, ← logHeightLeFinrank, hAlgebraicNumbersDivisibility, hD]
    simp only [Polynomial.aeval_C, map_pow, Polynomial.aeval_X, map_mul]
    ring
  obtain ⟨k, hk⟩ : ∃ k, homogeneousComponent k (C.F.resultant P C.F.natDegree P.natDegree) ≠ 0 := by
    by_contra h
    push_neg at h
    apply hN
    rw [← sum_homogeneousComponent (C.F.resultant P C.F.natDegree P.natDegree)]
    exact Finset.sum_eq_zero fun i _ => h i
  have hAevalDistinct_11 : aeval κ (homogeneousComponent k (C.F.resultant P C.F.natDegree P.natDegree)) ≠ 0 := by
    intro h0
    apply aevalNeZero_21 C hk
    rw [ht, aevalEqAlgebraMap_2 (homogeneousComponent_isHomogeneous _ _), h0, map_zero, mul_zero]
  have hTotalDegreeLePow := congrArg (fun f => Polynomial.coeff f k) aevalEqEvalEval
  simp only [coeffEqAeval_6, Polynomial.coeff_mul_X_pow', Polynomial.coeff_mul_C] at hTotalDegreeLePow
  have hk3 : 3 * D.totalDegree + 1 ≤ k := by
    by_contra h
    rw [if_neg h] at hTotalDegreeLePow
    exact hAevalDistinct_11 hTotalDegreeLePow
  obtain ⟨j, rfl⟩ : ∃ j, k = j + (3 * D.totalDegree + 1) := ⟨k - (3 * D.totalDegree + 1), by omega⟩
  rw [if_pos hk3, Nat.add_sub_cancel] at hTotalDegreeLePow
  have hP : NatDegreeBoundedDegreeCondition (10 * g + 3) P :=
    boundedDegree_7 (by omega) (mvPolynomialOptionEquivLeft (mvPolynomialOptionEquivLeft (hnum none) (hnum (some a))) (hnum (some b)))
  have hS : C.F.natDegree + P.natDegree ≤ 11 * g + 3 := by have := hF.1; have := hP.1; omega
  have hNormLeX : ∀ i i', Bounded (10 * g + 3) (Polynomial.sylvester C.F P C.F.natDegree P.natDegree i i') := by
    intro i i'
    rcases polynomialIdentity_47 C.F P C.F.natDegree P.natDegree i i' with h | ⟨k', h⟩ | ⟨k', h⟩ <;> rw [h]
    · exact boundedDegreeMvPolynomial_3 _
    · exact boundedDegree_8 (by omega) (hF.2 k')
    · exact hP.2 k'
  have hSb : (C.F.natDegree + P.natDegree) * (10 * g + 3 + (C.F.natDegree + P.natDegree)) ≤
      (11 * g + 3) * (21 * g + 6) := Nat.mul_le_mul hS (by omega)
  have hMulIdentityEqSqrt : Bounded ((11 * g + 3) * (21 * g + 6)) (C.F.resultant P C.F.natDegree P.natDegree) := by
    have h1 := boundedDegreeCard _ hNormLeX
    rw [Fintype.card_fin] at h1
    exact boundedDegree_8 hSb h1
  have hqb : ∀ i, Bounded ((11 * g + 3) * (21 * g + 6) + (11 * g + 3)) (q.coeff i) := by
    intro i
    obtain ⟨c, symbolInProof_7, hc⟩ := hqc i
    rw [hc]
    have h0 : 0 < C.F.natDegree + P.natDegree := by have := natDegreePos_8 C; omega
    have h1 := boundedDegreeMembership_2 (g := (C.F.natDegree + P.natDegree) * (10 * g + 3 + (C.F.natDegree + P.natDegree)))
      (Finset.univ : Finset (Fin (C.F.natDegree + P.natDegree)))
      (fun i' => (Polynomial.sylvester C.F P C.F.natDegree P.natDegree).adjugate i' ⟨0, h0⟩ * c i') fun i' _ => by
        have h2 := boundedDegreeCard_3 _ hNormLeX i' ⟨0, h0⟩
        rw [Fintype.card_fin] at h2
        rcases symbolInProof_7 i' with h3 | h3 <;> simp only [h3, mul_zero, mul_one]
        · exact boundedDegreeMvPolynomial_3 _
        · exact h2
    rw [Finset.card_univ, Fintype.card_fin] at h1
    exact boundedDegree_8 (by linarith) h1
  refine ⟨homogeneousComponent (j + (3 * D.totalDegree + 1)) (C.F.resultant P C.F.natDegree P.natDegree),
    finrankLeCard C.wt j q * Polynomial.C (D ^ 3), ?_, ?_, hk, ?_, ?_⟩
  · exact boundedDegree_8 (by unfold bound; linarith) (boundedDegreeHomogeneousComponent hMulIdentityEqSqrt _)
  · refine ⟨?_, fun i => ?_⟩
    · refine (Polynomial.natDegree_mul_C_le _ _).trans ?_
      refine (Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun i hi => ?_).trans ((hPolynomialIntegral.le.trans hF.1).trans
        (by unfold bound; nlinarith))
      rw [coeffEqHomogeneousComponent_2, Polynomial.coeff_eq_zero_of_natDegree_lt (by exact_mod_cast hi), map_zero, ite_self]
    · rw [Polynomial.coeff_mul_C, coeffEqHomogeneousComponent_2]
      have frameInProof_9 := boundedDegree_4 hDb 3
      split_ifs
      · exact boundedDegree_8 (by unfold bound; linarith) (boundedDegree_3 (boundedDegreeHomogeneousComponent (hqb i) _) frameInProof_9)
      · rw [zero_mul]; exact boundedDegreeMvPolynomial_3 _
  · rw [(homogeneousComponent_isHomogeneous _ _).totalDegree hk]
    exact homogeneousComponent_isHomogeneous _ _
  · rw [derivationIdentity_12, derivationEqMvPolynomial, map_pow, hD, logHeightLeFinrank, evalEqAlgebraMap_2, hMulEqAlgebraMap, ht,
      aevalEqAlgebraMap_2 (homogeneousComponent_isHomogeneous _ _), hTotalDegreeLePow, pow_add]
    simp only [map_mul, map_pow]
    ring

end Cone

end Arithmetic.AbelianHeights.ThetaNullHeight.ValuationConditionArithmetic.ValuationConditionArithmetic_4

namespace Arithmetic.AbelianHeights.ThetaNullHeight.ValuationConditionArithmetic

open Arithmetic.V.EffectiveForm EffectiveAlgebra.MinimalPrimTheory ValuationConditionArithmetic_4

public theorem inverse : ValuationConditionArithmetic_4 := by
  intro hW G hG _ E s g ρ n ι α β L _ _ _ _ _ _ w θ u T _ _ hsg hT C D num hDb hnum hD0 isHomogeneousTotalDegree_4 _ heval a b ha hb
  obtain ⟨c0, hy⟩ := hW E.K L s ρ n ι α β w θ u T hT C
  have hF : NatDegreeBoundedDegreeCondition g C.F := ⟨C.size.2.1.1.trans hsg, fun k => boundedDegree_8 hsg (C.size.2.1.2 k)⟩
  obtain ⟨D', p, h1, h2, h3, h4, h5⟩ := sMemEval hT C c0 hy hF D num hDb hnum hD0 isHomogeneousTotalDegree_4 heval a b ha hb
  exact ⟨D', p, boundedDegree_8 (sqrtLeExp hG g) h1, boundedDegree_7 (sqrtLeExp hG g) h2, h3, h4, h5⟩

end Arithmetic.AbelianHeights.ThetaNullHeight.ValuationConditionArithmetic
