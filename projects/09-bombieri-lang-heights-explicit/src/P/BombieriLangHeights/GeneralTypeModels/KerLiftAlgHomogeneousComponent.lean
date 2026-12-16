import P.BombieriLangHeights.SearchProcedures.IsAdmissible
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

noncomputable section

namespace Arithmetic.SearchHeights

open MvPolynomial Arithmetic.V.SchemeSetting Arithmetic.Hyperbolic

namespace HyperbolicCondition

theorem monotoneGtStep {N : ℕ} {S S' : Set (Space N)} (h : S ⊆ S') {L : ℝ} {p q : Space N}
    (hc : Chain S L p q) : Chain S' L p q := by
  induction hc with
  | refl p c hc0 => exact .refl p c hc0
  | step L p X a c hX hBallMembership_5 ha hc0 _ ih =>
    exact .step L p X a c hX (fun z hz => h (hBallMembership_5 z hz)) ha hc0 ih

theorem impInl {N : ℕ} {S S' Δ Δ' : Set (Space N)} (hS : S' ⊆ S) (hΔ : Δ ⊆ Δ')
    (h : HyperbolicModulo S Δ) : HyperbolicModulo S' Δ' := by
  intro p hp q hq hpq
  rcases h p (hS hp) q (hS hq) fun ε hε =>
      (hpq ε hε).imp fun L hL => ⟨hL.1, monotoneGtStep hS hL.2⟩ with h | h
  · exact Or.inl h
  · exact Or.inr ⟨hΔ h.1, hΔ h.2⟩

variable (k : IntermediateField ℚ ℂ) {M : ℕ} (y : Fin (M + 1) → ℂ)

def coneImpl : MvPolynomial (Fin (M + 1)) k →ₐ[k] Polynomial ℂ :=
  aeval fun i => Polynomial.C (y i) * Polynomial.X

theorem coneEqPolynomial {q : MvPolynomial (Fin (M + 1)) k} {d : ℕ} (hq : q.IsHomogeneous d) :
    coneImpl k y q = Polynomial.C (aeval y q) * Polynomial.X ^ d := by
  conv_lhs => rw [q.as_sum]
  conv_rhs => rw [q.as_sum]
  rw [map_sum, map_sum, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun v hvImpl => ?_
  have hdegImpl : ∑ i ∈ v.support, v i = d := by
    simpa [Finsupp.weight_apply, Finsupp.sum] using hq (mem_support_iff.mp hvImpl)
  simp only [coneImpl, aeval_monomial, Finsupp.prod, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, hdegImpl, map_mul, map_prod, map_pow, Polynomial.algebraMap_apply]
  ring

theorem coneEqPolynomial_2 (p : MvPolynomial (Fin (M + 1)) k) (i : ℕ) :
    coneImpl k y (homogeneousComponent i p) =
      Polynomial.C (aeval y (homogeneousComponent i p)) * Polynomial.X ^ i :=
  coneEqPolynomial k y (homogeneousComponent_isHomogeneous i p)

theorem coneEqAeval (p : MvPolynomial (Fin (M + 1)) k) (d : ℕ) :
    (coneImpl k y p).coeff d = aeval y (homogeneousComponent d p) := by
  conv_lhs => rw [← sum_homogeneousComponent p]
  rw [map_sum, Polynomial.finsetSum_coeff]
  simp only [coneEqPolynomial_2, Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [homogeneousComponent_eq_zero _ _ (by simp only [Finset.mem_range] at h; omega), map_zero]

theorem fMemRingHom {f : MvPolynomial (Fin (M + 1)) k} {a : ℕ} (hf : f.IsHomogeneous a)
    (hy : aeval y f = 0) : f ∈ RingHom.ker (coneImpl k y) := by
  rw [RingHom.mem_ker, coneEqPolynomial k y hf, hy, map_zero, zero_mul]

theorem homogeneousComponentMemRingHom {p : MvPolynomial (Fin (M + 1)) k}
    (hp : p ∈ RingHom.ker (coneImpl k y)) (d : ℕ) : homogeneousComponent d p ∈ RingHom.ker (coneImpl k y) := by
  refine fMemRingHom k y (homogeneousComponent_isHomogeneous d p) ?_
  rw [← coneEqAeval, RingHom.mem_ker.mp hp, Polynomial.coeff_zero]

theorem fNotMemRingHom {f : MvPolynomial (Fin (M + 1)) k} {a : ℕ} (hf : f.IsHomogeneous a)
    (hy : aeval y f ≠ 0) : f ∉ RingHom.ker (coneImpl k y) := by
  rw [RingHom.mem_ker, coneEqPolynomial k y hf]
  exact mul_ne_zero (Polynomial.C_ne_zero.mpr hy) (pow_ne_zero _ Polynomial.X_ne_zero)

variable {y} {b : Fin (M + 1)}

theorem ringHomNotMem_2 (hb : y b = 1) : X b ∉ RingHom.ker (coneImpl k y) :=
  fNotMemRingHom k y (isHomogeneous_X k b) (by simp [hb])

def dimKer (hb : y b = 1) : ProjVariety k where
  M := M
  ideal := RingHom.ker (coneImpl k y)
  isPrime := RingHom.ker_isPrime _
  homogeneous _ hp d := homogeneousComponentMemRingHom k y hp d
  relevant := ⟨b, ringHomNotMem_2 k hb⟩


abbrev FractionRingPolynomialCarrier : Type := FractionRing (Polynomial ℂ)

variable {k}

def mvPolynomialIdeal (hb : y b = 1) :
    MvPolynomial (Fin ((dimKer k hb).M + 1)) k ⧸ (dimKer k hb).ideal →ₐ[k] FractionRingPolynomialCarrier :=
  (IsScalarTower.toAlgHom k (Polynomial ℂ) FractionRingPolynomialCarrier).comp (Ideal.kerLiftAlg (coneImpl k y))

theorem injectiveInProof_86 (hb : y b = 1) : Function.Injective (mvPolynomialIdeal (k := k) hb) :=
  (IsFractionRing.injective (Polynomial ℂ) FractionRingPolynomialCarrier).comp (Ideal.kerLiftAlg_injective _)

def lift (hb : y b = 1) : (dimKer k hb).FracFieldInProof →ₐ[k] FractionRingPolynomialCarrier :=
  IsFractionRing.liftAlgHom (injectiveInProof_86 (k := k) hb)

variable (k) in
def valueEqZero_23 : ℂ →ₐ[k] FractionRingPolynomialCarrier :=
  (IsScalarTower.toAlgHom k (Polynomial ℂ) FractionRingPolynomialCarrier).comp (Polynomial.CAlgHom)

theorem algebraMapIdentity_538 (z : ℂ) : valueEqZero_23 k z = algebraMap (Polynomial ℂ) FractionRingPolynomialCarrier (Polynomial.C z) := rfl

theorem liftEqAlgebraMap (hb : y b = 1) (i : Fin (M + 1)) : lift hb ((dimKer k hb).coordImpl i) =
    algebraMap (Polynomial ℂ) FractionRingPolynomialCarrier (Polynomial.C (y i) * Polynomial.X) := by
  unfold lift ProjVariety.coordImpl
  refine (IsFractionRing.lift_algebraMap (g := (mvPolynomialIdeal (k := k) hb).toRingHom)
    (injectiveInProof_86 (k := k) hb) _).trans ?_
  change algebraMap (Polynomial ℂ) FractionRingPolynomialCarrier
    (Ideal.kerLiftAlg (coneImpl k y) (Ideal.Quotient.mk (RingHom.ker (coneImpl k y)) (X i))) = _
  rw [Ideal.kerLiftAlg_mk]
  simp [coneImpl]

theorem liftIdentity_42 (hb : y b = 1) (i j : Fin (M + 1)) :
    lift hb ((dimKer k hb).coordImpl i / (dimKer k hb).coordImpl j) = valueEqZero_23 k (y i) / valueEqZero_23 k (y j) := by
  have hX : algebraMap (Polynomial ℂ) FractionRingPolynomialCarrier Polynomial.X ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ (IsFractionRing.injective _ _)]
    exact Polynomial.X_ne_zero
  rw [map_div₀, liftEqAlgebraMap, liftEqAlgebraMap, algebraMapIdentity_538, algebraMapIdentity_538, map_mul, map_mul,
    mul_div_mul_right _ _ hX]

theorem dimKerEqIntermediateField (hb : y b = 1) : (dimKer k hb).functionFieldInProof.map (lift hb) =
    (IntermediateField.adjoin k (Set.range y)).map (valueEqZero_23 k) := by
  rw [ProjVariety.functionFieldInProof, IntermediateField.adjoin_map, IntermediateField.adjoin_map]
  apply le_antisymm
  · rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨_, ⟨i, j, -, rfl⟩, rfl⟩
    erw [liftIdentity_42]
    exact div_mem (IntermediateField.subset_adjoin _ _ ⟨y i, ⟨i, rfl⟩, rfl⟩)
      (IntermediateField.subset_adjoin _ _ ⟨y j, ⟨j, rfl⟩, rfl⟩)
  · rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    refine IntermediateField.subset_adjoin _ _ ⟨_, ⟨i, b, ringHomNotMem_2 k hb, rfl⟩, ?_⟩
    erw [liftIdentity_42]
    rw [hb, map_one, div_one]

def isomorphicImpl_2 (hb : y b = 1) : (dimKer k hb).functionFieldInProof ≃ₐ[k] IntermediateField.adjoin k (Set.range y) :=
  ((IntermediateField.equivMap _ (lift hb)).trans
    (IntermediateField.equivOfEq (dimKerEqIntermediateField hb))).trans
    (IntermediateField.equivMap _ (valueEqZero_23 k)).symm

open scoped IntermediateField.algebraAdjoinAdjoin in
variable (k y) in
theorem existsHasTrdegIntermediateField : ∃ n, HasTrdeg k (IntermediateField.adjoin k (Set.range y)) n := by
  have : Algebra.FiniteType k (Algebra.adjoin k (Set.range y)) :=
    (Subalgebra.fg_iff_finiteType _).mp (Subalgebra.fg_def.mpr ⟨_, Set.finite_range y, rfl⟩)
  have : FaithfulSMul k (Algebra.adjoin k (Set.range y)) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (algebraMap k _).injective
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis k (Algebra.adjoin k (Set.range y))
  have hfin : Finite s := Cardinal.lt_aleph0_iff_finite.mp
    (hs.cardinalMk_eq_trdeg ▸ trdeg_lt_aleph0_of_finiteType)
  exact ⟨Nat.card s, _,
    (hs.algebraMap_comp (A := IntermediateField.adjoin k (Set.range y))).comp_equiv
      (Finite.equivFin s).symm⟩

end HyperbolicCondition

theorem posHasTrdeg : HyperbolicCondition := by
  intro hMod logHeightInProof_12 k _ N S Δ y b e h hHyp hb hS hh hΔ hyh
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by have := b.pos; omega⟩
  open HyperbolicCondition in
  obtain ⟨n, s, hs⟩ := existsHasTrdegIntermediateField k y
  have hV : HasTrdeg k (HyperbolicCondition.dimKer k hb).functionFieldInProof n :=
    ⟨_, (HyperbolicCondition.isomorphicImpl_2 hb).symm.isTranscendenceBasis hs⟩
  have : CharZero (HyperbolicCondition.dimKer k hb).functionFieldInProof :=
    charZero_of_injective_algebraMap (algebraMap k _).injective
  have hG : 0 < n → HasTrdegPluriFormCondition k (HyperbolicCondition.dimKer k hb).functionFieldInProof n :=
    fun hn0Impl => hMod k (HyperbolicCondition.dimKer k hb) n e h hn0Impl hV hh
      (HyperbolicCondition.fNotMemRingHom k y hh hyh)
      (HyperbolicCondition.impInl
        (fun x hx => hS x hx.1 fun _ f hf hfy => hx.2 f (HyperbolicCondition.fMemRingHom k y hf hfy))
        (fun x hx => hΔ x hx) hHyp)
  exact logHeightInProof_12.2 _ _ (HyperbolicCondition.isomorphicImpl_2 hb).toRingEquiv (logHeightInProof_12.1 k _ n hV hG)

end Arithmetic.SearchHeights
