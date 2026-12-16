module
public import P.AbcPolynomialMethod.WittGroupRepresentations.AevalEqPolynomial

@[expose] public section

noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.EndSpecialLinearGroupRangeRatFunc
open MvPolynomial WittVectorDegrees.ToIMulGeomSumTheory

variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] {dep : ι → ℕ} {A : Type} [CommRing A]

def tendstoGtAtTop_3 (v : elimInr dep) : idealMvPowerSeries A dep →ₐ[A] Polynomial A :=
  aeval fun u => if u = v then Polynomial.X else 0

theorem coeffIdentity_69 (v : elimInr dep) (T : idealMvPowerSeries A dep) (s : ℕ) :
    (tendstoGtAtTop_3 v T).coeff s = T.coeff (Finsupp.single v s) := by
  induction T using MvPolynomial.induction_on generalizing s with
  | C a =>
    rw [show tendstoGtAtTop_3 v (C a) = Polynomial.C a from aeval_C _ _, Polynomial.coeff_C, coeff_C]
    simp only [eq_comm (a := (0 : ProjectiveVarietiesCondition dep)), Finsupp.single_eq_zero]
  | add P Q hP hQ => simp [hP, hQ]
  | mul_X P u hP =>
    have hX : tendstoGtAtTop_3 v (X u : idealMvPowerSeries A dep) = if u = v then Polynomial.X else 0 := aeval_X _ _
    rw [map_mul, hX, coeff_mul_X']
    by_cases hu : u = v
    · subst hu
      rcases s with _ | s
      · simp
      · simp [Polynomial.coeff_mul_X, hP, Finsupp.single_add]
    · simp [hu]

def singleWittVector_2 (p : ℕ) [Fact p.Prime] {S : Type} [CommRing S] (l : ι) (i : ℕ) (τ : S) : Pt p ι S :=
  Pi.single l (wittVector_6 p i τ)

theorem coeffIdentity_123 {S : Type} [CommRing S] (l l' : ι) (i j : ℕ) (τ : S) :
    (singleWittVector_2 p l i τ l').coeff j = if l' = l ∧ j = i then τ else 0 := by
  rw [singleWittVector_2, Pi.single_apply]
  by_cases h : l' = l <;> simp [h, wittVectorIdentity_18]

theorem powIdentity_407 {S : Type} [CommRing S] [CharP S p] (l : ι) (i : ℕ) (τ : S) :
    p • singleWittVector_2 p l i τ = singleWittVector_2 p l (i + 1) (τ ^ p) := by
  ext l' j
  rw [Pi.smul_apply, nsmul_eq_mul, mul_comm]
  rcases j with _ | j
  · simp [WittVector.mul_charP_coeff_zero, coeffIdentity_123]
  · rw [WittVector.mul_charP_coeff_succ, coeffIdentity_123, coeffIdentity_123]
    by_cases h : l' = l ∧ j = i <;> simp [h, (Fact.out : p.Prime).ne_zero]

theorem depEqPolynomial (v : elimInr dep) (m : ℕ) (T : idealMvPowerSeries A dep) :
    ev A dep (singleWittVector_2 p v.1.1 v.1.2 (Polynomial.X ^ m : Polynomial A)) T =
      Polynomial.expand A m (tendstoGtAtTop_3 v T) := by
  rw [← AlgHom.comp_apply]
  congr 1
  refine algHom_ext fun u => ?_
  have hX : tendstoGtAtTop_3 v (X u : idealMvPowerSeries A dep) = if u = v then Polynomial.X else 0 := aeval_X _ _
  rw [depEqCoeff, coeffIdentity_123, AlgHom.comp_apply, hX]
  rcases eq_or_ne u v with rfl | h
  · simp
  · rw [if_neg h, if_neg fun ⟨a, b⟩ => h (Subtype.ext (Prod.ext a b)), map_zero]

omit [DecidableEq ι] in
theorem depIdentity_68 {S : Type} [CommRing S] [Algebra A S] {T : idealMvPowerSeries A dep} (h0 : constantCoeff T = 1)
    (h : ∀ x y : Pt p ι S, ev A dep (x + y) T = ev A dep x T * ev A dep y T) (x : Pt p ι S)
    (k : ℕ) : ev A dep (k • x) T = ev A dep x T ^ k := by
  induction k with
  | zero => rw [zero_smul, pow_zero, depEqAlgebraMap_2, h0, map_one]
  | succ k ih => rw [succ_nsmul, h, ih, ← pow_succ]

theorem depEqCoeff_2 [CharP A p] {T : idealMvPowerSeries A dep} (h0 : constantCoeff T = 1)
    (h : ∀ x y : Pt p ι (Polynomial A), ev A dep (x + y) T = ev A dep x T * ev A dep y T)
    (v : elimInr dep) (s : ℕ) :
    (ev A dep (singleWittVector_2 p v.1.1 (v.1.2 + 1) (Polynomial.X ^ p : Polynomial A)) T).coeff (s * p) =
      T.coeff (Finsupp.single v s) ^ p := by
  rw [← powIdentity_407, depIdentity_68 h0 h, ← pow_one (Polynomial.X : Polynomial A), depEqPolynomial,
    Polynomial.expand_one, ← Polynomial.map_frobenius_expand, Polynomial.coeff_map,
    Polynomial.coeff_expand_mul (Fact.out : p.Prime).pos, coeffIdentity_69, frobenius_def]

theorem depEqAlgebraMap_3 {S : Type} [CommRing S] [Algebra A S] (l : ι) (τ : S) (T : idealMvPowerSeries A dep) :
    ev A dep (singleWittVector_2 p l (dep l) τ) T = algebraMap A S (constantCoeff T) := by
  rw [← depEqAlgebraMap_2 (p := p) (ι := ι) (S := S) T]
  congr 1
  refine algHom_ext fun u => ?_
  rw [depEqCoeff, depEqCoeff, coeffIdentity_123, if_neg]
  · simp
  · rintro ⟨hl, hi⟩
    exact absurd (hi ▸ hl ▸ u.2) (lt_irrefl _)

end ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.EndSpecialLinearGroupRangeRatFunc
