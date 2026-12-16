module
public import P.AbcPolynomialMethod.WittCoordinatePolynomials.MvPolynomialIffAeval
public import P.AbcPolynomialMethod.WittGroupRepresentations.AffineHeight
import P.AbcPolynomialMethod.WittGroupRepresentations.SingleWittVector
import P.AbcPolynomialMethod.WittGroupRepresentations.ExistsLift

@[expose] public section

noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

variable (p) in
structure DepConstantCoeffDepData {A : Type} [CommRing A] (T : idealMvPowerSeries A dep) : Prop where
  zero : constantCoeff T = 1
  add : ∀ (S : Type) [CommRing S] [Algebra A S] (x y : Pt p ι S),
    ev A dep (x + y) T = ev A dep x T * ev A dep y T

variable (p) in
def submoduleInProof_113 (K : Type) [CommRing K] {A : Type} [CommRing A] [Algebra K A] (T : idealMvPowerSeries A dep) (w : ι → ℕ) :
    Submodule K A :=
  Submodule.span K {x | ∃ I, mapDomainEqDegree p I = w ∧ x = T.coeff I}

section comm
variable {A : Type} [CommRing A] {T : idealMvPowerSeries A dep}

theorem DepConstantCoeffDepData.algebraMapIdentity_36 (h : DepConstantCoeffDepData p T) (I : ProjectiveVarietiesCondition dep) : D p A I T = C (T.coeff I) * T :=
  EndSpecialLinearGroupRangeRatFunc.coeffIdentity_77 (h.add _) I

theorem DepConstantCoeffDepData.mulMemIteratedPreimage (K : Type) [CommRing K] [Algebra K A] (h : DepConstantCoeffDepData p T) {w w' : ι → ℕ} {x y : A}
    (hx : x ∈ submoduleInProof_113 p K T w) (hy : y ∈ submoduleInProof_113 p K T w') : x * y ∈ submoduleInProof_113 p K T (w + w') := by
  refine EndSpecialLinearGroupRangeRatFunc.monoMemSubmodule ?_ hx hy
  rintro _ ⟨I, rfl, rfl⟩ _ ⟨J, rfl, rfl⟩
  rw [mul_comm, ← coeff_C_mul, ← h.algebraMapIdentity_36, EndSpecialLinearGroupRangeRatFunc.coeffIdentity_32 I J T subset_rfl]
  exact EndSpecialLinearGroupRangeRatFunc.sumMembership_17 I J _ fun L hL => Submodule.subset_span ⟨L, hL, rfl⟩

theorem DepConstantCoeffDepData.coeffIdentity_40 (hp : (p : A) = 0) (h : DepConstantCoeffDepData p T) (l : ι) (i s : ℕ) (hi : i + 1 < dep l) :
    T.coeff (Finsupp.single ⟨(l, i), by dsimp only; omega⟩ s) ^ p =
      T.coeff (Finsupp.single ⟨(l, i + 1), hi⟩ s) := by
  nontriviality A
  haveI : CharP A p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr hp
  rw [← EndSpecialLinearGroupRangeRatFunc.depEqCoeff_2 h.zero (h.add _) ⟨(l, i), by dsimp only; omega⟩ s]
  exact (congrArg (Polynomial.coeff · (s * p)) (EndSpecialLinearGroupRangeRatFunc.depEqPolynomial (p := p) ⟨(l, i + 1), hi⟩ p T)).trans
    ((Polynomial.coeff_expand_mul (Fact.out : p.Prime).pos _ s).trans (EndSpecialLinearGroupRangeRatFunc.coeffIdentity_69 _ T s))

theorem DepConstantCoeffDepData.coeffEqZero_16 (hp : (p : A) = 0) (h : DepConstantCoeffDepData p T) (v : elimInr dep)
    (hvImpl : v.1.2 + 1 = dep v.1.1) {s : ℕ} (hs : s ≠ 0) : T.coeff (Finsupp.single v s) ^ p = 0 := by
  nontriviality A
  haveI : CharP A p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr hp
  rw [← EndSpecialLinearGroupRangeRatFunc.depEqCoeff_2 h.zero (h.add _), hvImpl, EndSpecialLinearGroupRangeRatFunc.depEqAlgebraMap_3]
  simp [Polynomial.algebraMap_apply, Polynomial.coeff_C, hs, (Fact.out : p.Prime).ne_zero]
end comm

variable {K : Type} [Field K] [Infinite K] {E : Type} [Ring E] [Algebra K E] {t : ProjectiveVarietiesCondition dep →₀ E}

theorem SubmoduleFinrankBoundCondition.commuteInProof_6 (h : SubmoduleFinrankBoundCondition p K t) (I J : ProjectiveVarietiesCondition dep) : Commute (t I) (t J) := by
  simp only [Commute, SemiconjBy, EndSpecialLinearGroupRangeRatFunc.mulEqSupport h, EndSpecialLinearGroupRangeRatFunc.unfoldEndEq I J]

theorem SubmoduleFinrankBoundCondition.mulMemIteratedPreimage (h : SubmoduleFinrankBoundCondition p K t) {S S' S'' : (ι → ℕ) → Prop}
    (hS : ∀ w w', S w → S' w' → S'' (w + w'))
    {x y : E} (hx : x ∈ iteratedPreimage p K t S) (hy : y ∈ iteratedPreimage p K t S') : x * y ∈ iteratedPreimage p K t S'' := by
  refine EndSpecialLinearGroupRangeRatFunc.monoMemSubmodule ?_ hx hy
  rintro _ ⟨I, a, rfl⟩ _ ⟨J, b, rfl⟩
  rw [EndSpecialLinearGroupRangeRatFunc.mulEqSupport h]
  exact EndSpecialLinearGroupRangeRatFunc.sumMembership_17 I J _ fun L hL => Submodule.subset_span ⟨L, hL ▸ hS _ _ a b, rfl⟩

theorem SubmoduleFinrankBoundCondition.injectiveIdentity_3 (h : SubmoduleFinrankBoundCondition p K t) : ∃ (A : Type) (_ : CommRing A) (_ : Algebra K A)
    (f : A →ₐ[K] E) (T : idealMvPowerSeries A dep), Function.Injective f ∧ DepConstantCoeffDepData p T ∧ (∀ I, f (T.coeff I) = t I) ∧
      ∀ y : Pt p ι K, f (ev A dep (Pt.map (algebraMap K A) y) T) = val t y := by
  have hc : IsMulCommutative (Algebra.adjoin K (Set.range t)) :=
    Algebra.isMulCommutative_adjoin K (by rintro _ ⟨I, rfl⟩ _ ⟨J, rfl⟩ -; exact h.commuteInProof_6 I J)
  letI : CommRing (Algebra.adjoin K (Set.range t)) :=
    { (inferInstance : Ring (Algebra.adjoin K (Set.range t))) with mul_comm := hc.is_comm.comm }
  let f := (Algebra.adjoin K (Set.range t)).val
  have hf : Function.Injective f := Subtype.val_injective
  obtain ⟨T, hs, hT⟩ := EndSpecialLinearGroupRangeRatFunc.exists_liftImpl t f.toRingHom hf
    fun I => ⟨⟨t I, Algebra.subset_adjoin ⟨I, rfl⟩⟩, rfl⟩
  have hT' : ∀ I, f (T.coeff I) = t I := hT
  refine ⟨_, inferInstance, inferInstance, f, T, hf,
    ⟨hf ((hT' 0).trans (h.zero.trans (map_one f).symm)),
      fun S _ _ => EndSpecialLinearGroupRangeRatFunc.depIdentity_45 fun J => ?_⟩,
    hT', fun y => ?_⟩
  · refine MvPolynomial.ext _ _ fun I => hf ?_
    simp only [EndSpecialLinearGroupRangeRatFunc.coeffIdentity_32 I J T hs, coeff_C_mul, map_sum, map_mul, map_zsmul, hT',
      EndSpecialLinearGroupRangeRatFunc.mulEqSupport h, EndSpecialLinearGroupRangeRatFunc.unfoldEndEq I J]
  · simp only [EndSpecialLinearGroupRangeRatFunc.supportIdentity_7 _ T hs, map_sum, val, Finsupp.sum, EndSpecialLinearGroupRangeRatFunc.depEqAlgebraMap,
      smul_eq_mul, map_mul, hT', AlgHom.commutes, Algebra.smul_def (A := E), Algebra.commutes]

theorem fNeSubalgebra (N : ℝ) : ∃ t : ProjectiveVarietiesCondition dep →₀ Module.End K (submoduleDep_5 p dep K N), SubmoduleFinrankBoundCondition p K t ∧
    (∀ I Q, (t I Q : idealMvPowerSeries K dep) = D p K I Q) ∧
      ∀ (y : Pt p ι K) Q, (val t y Q : idealMvPowerSeries K dep) = algebraicIndependentEqZero dep K y Q :=
  ⟨_, EndSpecialLinearGroupRangeRatFunc.depInProof_56 N, EndSpecialLinearGroupRangeRatFunc.depIdentity_39, EndSpecialLinearGroupRangeRatFunc.depIdentity_46⟩

theorem finsuppIdentity_21 [CharP K p] (l : ι) (i s : ℕ) (hi : i + 1 < dep l) :
    D p K (Finsupp.single (⟨(l, i), by dsimp only; omega⟩ : elimInr dep) s) ^ p =
      D p K (Finsupp.single (⟨(l, i + 1), hi⟩ : elimInr dep) s) := by
  refine LinearMap.ext fun Q => ?_
  obtain ⟨N, hN⟩ := EndSpecialLinearGroupRangeRatFunc.qMemDep_8 (p := p) Q
  obtain ⟨A, _, _, f, T, -, hT, hf, -⟩ :=
    (EndSpecialLinearGroupRangeRatFunc.depInProof_56 (p := p) (dep := dep) (K := K) N).injectiveIdentity_3
  have key := congrArg f (hT.coeffIdentity_40 (by simp [← map_natCast (algebraMap K A)]) l i s hi)
  rw [map_pow, hf, hf] at key
  exact (EndSpecialLinearGroupRangeRatFunc.depEqPow _ p ⟨Q, hN⟩).symm.trans (by rw [key, EndSpecialLinearGroupRangeRatFunc.depIdentity_39])

theorem powMemSubmodule_3 (I : ProjectiveVarietiesCondition dep) (k : ℕ) :
    D p K I ^ k ∈ Submodule.span K {x | ∃ J : ProjectiveVarietiesCondition dep, mapDomainEqDegree p J = k • mapDomainEqDegree p I ∧ x = D p K J} := by
  induction k with
  | zero => exact Submodule.subset_span ⟨0, by ext; simp [mapDomainEqDegree], by rw [pow_zero, depEqOne]⟩
  | succ k ih =>
    rw [pow_succ']
    refine EndSpecialLinearGroupRangeRatFunc.monoMemSubmodule (s := {D p K I}) ?_ (Submodule.subset_span rfl) ih
    rintro _ rfl _ ⟨J, hJImpl, rfl⟩
    rw [mulEqDepIdentity]
    refine Submodule.sum_mem _ fun L hL => Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨L, by rw [succ_nsmul', ← hJImpl]; simpa using hL, rfl⟩)

end ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
