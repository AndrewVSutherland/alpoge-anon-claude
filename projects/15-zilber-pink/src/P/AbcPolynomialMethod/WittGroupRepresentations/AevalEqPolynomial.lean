module
public import P.AbcPolynomialMethod.WittCoordinatePolynomials.MvPolynomialIffAeval

@[expose] public section

noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.EndSpecialLinearGroupRangeRatFunc
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {A : Type} [CommRing A]

variable (p) in
def aevalEqPolynomial_2 (I J L : ProjectiveVarietiesCondition dep) : ℤ := (D p ℤ J (monomial L 1)).coeff I

theorem monomialIdentity_25 (I J L : ProjectiveVarietiesCondition dep) :
    (D p A J (monomial L 1)).coeff I = (aevalEqPolynomial_2 p I J L : A) := by
  rw [← map_one (Int.castRingHom A), ← map_monomial, mvPolynomialIdentity_45, coeff_map, aevalEqPolynomial_2, eq_intCast]

theorem addIdentity_471 [DecidableEq ι] {I J L : ProjectiveVarietiesCondition dep} (h : aevalEqPolynomial_2 p I J L ≠ 0) :
    mapDomainEqDegree p L = mapDomainEqDegree p I + mapDomainEqDegree p J := by
  have hI : I ∈ (D p ℤ J (monomial L (1 : ℤ))).support := mem_support_iff.mpr h
  obtain ⟨b, hb, e⟩ := addIdentity_12 (p := p) hI
  rwa [Finset.mem_singleton.1 (support_monomial_subset hb)] at e

theorem unfoldEndEq (I J L : ProjectiveVarietiesCondition dep) : aevalEqPolynomial_2 p I J L = aevalEqPolynomial_2 p J I L := by
  have e := congrArg (fun E => constantCoeff (E (monomial L (1 : ℤ))))
    (commuteInProof_19 (p := p) (K := ℤ) I J).eq
  simp only [Module.End.mul_apply, constantCoeffEqCoeff] at e
  exact e

private theorem coeffEqQ (Q : idealMvPowerSeries A dep) {s : Finset (ProjectiveVarietiesCondition dep)} (hs : Q.support ⊆ s) :
    ∑ L ∈ s, Q.coeff L • monomial L (1 : A) = Q := calc
  _ = ∑ L ∈ s, monomial L (Q.coeff L) :=
    Finset.sum_congr rfl fun L _ => by rw [smul_monomial, smul_eq_mul, mul_one]
  _ = ∑ L ∈ Q.support, monomial L (Q.coeff L) :=
    (Finset.sum_subset hs fun L _ hL => by rw [notMem_support_iff.mp hL, monomial_zero]).symm
  _ = Q := Q.as_sum.symm

theorem coeffIdentity_32 (I J : ProjectiveVarietiesCondition dep) (Q : idealMvPowerSeries A dep) {s : Finset (ProjectiveVarietiesCondition dep)} (hs : Q.support ⊆ s) :
    (D p A J Q).coeff I = ∑ L ∈ s, aevalEqPolynomial_2 p I J L • Q.coeff L := by
  conv_lhs => rw [← coeffEqQ Q hs]
  rw [map_sum, coeff_sum]
  refine Finset.sum_congr rfl fun L _ => ?_
  rw [map_smul, coeff_smul, monomialIdentity_25, zsmul_eq_mul, smul_eq_mul, mul_comm]

section points
variable {S : Type} [CommRing S] [Algebra A S]

omit [Fact p.Prime] in
theorem supportIdentity_7 (z : Pt p ι S) (Q : idealMvPowerSeries A dep) {s : Finset (ProjectiveVarietiesCondition dep)} (hs : Q.support ⊆ s) :
    ev A dep z Q = ∑ I ∈ s, Q.coeff I • ev A dep z (monomial I 1) := by
  conv_lhs => rw [← coeffEqQ Q hs]
  exact (map_sum _ _ _).trans (Finset.sum_congr rfl fun I _ => map_smul _ _ _)

theorem depEqAlgebraMap {B : Type} [CommRing B] [Algebra B S] (y : Pt p ι A) (I : ProjectiveVarietiesCondition dep) :
    ev B dep (Pt.map (algebraMap A S) y) (monomial I 1) =
      algebraMap A S (ev A dep y (monomial I 1)) := by
  simp only [ev, aeval_monomial, map_one, one_mul, map_finsuppProd, map_pow, Pt.map,
    WittVector.map_coeff]

theorem depEqAlgebraMap_2 (Q : idealMvPowerSeries A dep) :
    ev A dep (0 : Pt p ι S) Q = algebraMap A S (constantCoeff Q) := by
  have e : ev A dep (0 : Pt p ι S) = (Algebra.ofId A S).comp (ev A dep (0 : Pt p ι A)) :=
    algHom_ext fun v => by simp [depEqCoeff]
  rw [e, AlgHom.comp_apply, depEqConstantCoeff, Algebra.ofId_apply]

theorem coeffIdentity_77 {T : idealMvPowerSeries A dep}
    (h : ∀ x y : Pt p ι (idealMvPowerSeries (idealMvPowerSeries A dep) dep), ev A dep (x + y) T = ev A dep x T * ev A dep y T)
    (I : ProjectiveVarietiesCondition dep) : D p A I T = C (T.coeff I) * T := by
  have h1 : ev A dep (Pt.map (C : idealMvPowerSeries A dep →+* idealMvPowerSeries (idealMvPowerSeries A dep) dep) (aevalIdentity p dep A)) T = C T := by
    let φ := IsScalarTower.toAlgHom A (idealMvPowerSeries A dep) (idealMvPowerSeries (idealMvPowerSeries A dep) dep)
    exact (subfieldIdentity φ (aevalIdentity p dep A) T).symm.trans (congrArg φ (depEqQ T))
  have h2 : ev A dep (aevalIdentity p dep (idealMvPowerSeries A dep)) T = MvPolynomial.map C T := by
    have e := depEqQ (p := p) (MvPolynomial.map (algebraMap A (idealMvPowerSeries A dep)) T)
    rw [ev, aeval_map_algebraMap] at e
    exact e
  rw [pderivIdentity_2, isRelPrimeBind, h, h1, h2, coeff_C_mul, coeff_map, mul_comm]

theorem depIdentity_45 {T : idealMvPowerSeries A dep} (h : ∀ I, D p A I T = C (T.coeff I) * T) (x y : Pt p ι S) :
    ev A dep (x + y) T = ev A dep x T * ev A dep y T := by
  classical
  have h₁ : (isRelPrimeBind p dep A T).support ⊆ (isRelPrimeBind p dep A T).support ∪ T.support :=
    Finset.subset_union_left
  have h₂ : T.support ⊆ (isRelPrimeBind p dep A T).support ∪ T.support := Finset.subset_union_right
  rw [aevalIdentity_10 x y T h₁, supportIdentity_7 y T h₂, Finset.mul_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [h I, map_mul, algHom_C, Algebra.smul_def]
  ring

end points

theorem monoMemSubmodule {K E : Type} [CommRing K] [Ring E] [Algebra K E] {s s' : Set E}
    {M : Submodule K E} (h : ∀ a ∈ s, ∀ b ∈ s', a * b ∈ M) {x y : E}
    (hx : x ∈ Submodule.span K s) (hy : y ∈ Submodule.span K s') : x * y ∈ M := by
  have hM : Submodule.span K s * Submodule.span K s' ≤ M := by
    rw [Submodule.span_mul_span, Submodule.span_le]
    rintro _ ⟨a, ha, b, hb, rfl⟩
    exact h a ha b hb
  exact hM (Submodule.mul_mem_mul hx hy)

theorem sumMembership_17 [DecidableEq ι] {K E : Type} [CommRing K] [AddCommGroup E] [Module K E]
    {M : Submodule K E} (I J : ProjectiveVarietiesCondition dep) (s : Finset (ProjectiveVarietiesCondition dep)) {t : ProjectiveVarietiesCondition dep → E}
    (h : ∀ L, mapDomainEqDegree p L = mapDomainEqDegree p I + mapDomainEqDegree p J → t L ∈ M) : ∑ L ∈ s, aevalEqPolynomial_2 p I J L • t L ∈ M := by
  refine M.sum_mem fun L _ => ?_
  rcases eq_or_ne (aevalEqPolynomial_2 p I J L) 0 with h0 | h0
  · simp [h0]
  · exact zsmul_mem (h L (addIdentity_471 h0)) _

end ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.EndSpecialLinearGroupRangeRatFunc
