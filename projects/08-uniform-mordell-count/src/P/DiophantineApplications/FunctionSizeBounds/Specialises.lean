module
public import P.DiophantineApplications.CurveDerivativeSizes.ArithmeticConditionCondition

@[expose] public section

noncomputable section
namespace Arithmetic.CurveFunctionFields
open Module Polynomial IntermediateField Corollaries.Curves Arithmetic.V

namespace CharZeroPointCondition_9

section Point
variable {R S : Type} [Field R] [Field S] (w : PointImpl R S)

theorem pointEq {x : R} (hx : x ∈ w.A) : w.val x = w.φ ⟨x, hx⟩ := by
  simp [PointImpl.val, hx]

theorem addNePadicValRat {x y : R} (hx : x ∈ w.A) (hy : y ∈ w.A) : w.val (x + y) = w.val x + w.val y := by
  rw [pointEq w hx, pointEq w hy, pointEq w (w.A.add_mem hx hy), ← map_add]; rfl

theorem algebraMapInProof_2 {x y : R} (hx : x ∈ w.A) (hy : y ∈ w.A) : w.val (x * y) = w.val x * w.val y := by
  rw [pointEq w hx, pointEq w hy, pointEq w (w.A.mul_mem hx hy), ← map_mul]; rfl

theorem valuationEqOne : w.val 1 = 1 := by
  rw [pointEq w w.A.one_mem]; exact map_one w.φ

theorem valueEqZero_2 : w.val 0 = 0 := by
  rw [pointEq w w.A.zero_mem]; exact map_zero w.φ

theorem valuationEqUnder {x : R} (hx : x ∈ w.A) (n : ℕ) : w.val (x ^ n) = w.val x ^ n := by
  induction n with
  | zero => simp [valuationEqOne]
  | succ n ih => rw [pow_succ, algebraMapInProof_2 w (w.A.pow_mem hx n) hx, ih, pow_succ]

theorem sumIdentity_490 {ι : Type} (s : Finset ι) (f : ι → R) (h : ∀ i ∈ s, f i ∈ w.A) :
    ∑ i ∈ s, f i ∈ w.A ∧ w.val (∑ i ∈ s, f i) = ∑ i ∈ s, w.val (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [valueEqZero_2, w.A.zero_mem]
  | insert a s ha ih =>
    have ih := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have hfaImpl := h a (Finset.mem_insert_self a s)
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact ⟨w.A.add_mem hfaImpl ih.1, by rw [addNePadicValRat w hfaImpl ih.1, ih.2]⟩

theorem eqOrNeInvZeroEq {x : R} (hx : x ∈ w.A) (hx' : x⁻¹ ∈ w.A) (h0 : x ≠ 0) : w.val x⁻¹ = (w.val x)⁻¹ := by
  have h := algebraMapInProof_2 w hx hx'
  rw [mul_inv_cancel₀ h0, valuationEqOne] at h
  exact eq_inv_of_mul_eq_one_right h.symm

theorem valuationNeZero {x : R} (hx : x ∈ w.A) (hx' : x⁻¹ ∈ w.A) (h0 : x ≠ 0) : w.val x ≠ 0 := by
  intro h
  have h1 := algebraMapInProof_2 w hx hx'
  rw [mul_inv_cancel₀ h0, valuationEqOne, h, zero_mul] at h1
  exact one_ne_zero h1

end Point

section Spec
variable {k F : Type} [Field k] [Field F] (z : PointImpl k F)

theorem coeffIdentity_205 (B : k[X]) (j : ℕ) : (supportMonomial_8 z B).coeff j = z.val (B.coeff j) := by
  classical
  simp only [supportMonomial_8, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, valueEqZero_2]

theorem natDegreeBound_38 (B : k[X]) : (supportMonomial_8 z B).natDegree ≤ B.natDegree :=
  natDegree_le_iff_coeff_eq_zero.mpr fun j hj => by
    rw [coeffIdentity_205, coeff_eq_zero_of_natDegree_lt hj, valueEqZero_2]

theorem supportMonomialEqZero_2 : supportMonomial_8 z 0 = 0 := by simp [supportMonomial_8]

theorem valueNeZero_147 {B : k[X]} (h : z.val B.leadingCoeff ≠ 0) : supportMonomial_8 z B ≠ 0 := fun h0 => h (by
  rw [Polynomial.leadingCoeff, ← coeffIdentity_205, h0, coeff_zero])

theorem specEqCoeff (G : k[X][X]) (i : ℕ) : (spec z G).coeff i = supportMonomial_8 z (G.coeff i) := by
  classical
  simp only [spec, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, supportMonomialEqZero_2]

theorem specEqNatDegree (G : k[X][X]) (h : z.val G.leadingCoeff.leadingCoeff ≠ 0) :
    (spec z G).natDegree = G.natDegree :=
  natDegree_eq_of_le_of_coeff_ne_zero
    (natDegree_le_iff_coeff_eq_zero.mpr fun j hj => by
      rw [specEqCoeff, coeff_eq_zero_of_natDegree_lt hj, supportMonomialEqZero_2])
    (by rw [specEqCoeff]; exact valueNeZero_147 z h)

variable {K K' : Type} [Field K] [Algebra k K] [Field K'] [Algebra F K'] (w : PointImpl K K')

theorem mvPolynomialIdentity_16
    (hz : ∀ c ∈ z.A, algebraMap k K c ∈ w.A ∧ w.val (algebraMap k K c) = algebraMap F K' (z.val c))
    {t : K} (ht : t ∈ w.A) {B : k[X]} (hB : ∀ j, B.coeff j ∈ z.A) :
    aeval t B ∈ w.A ∧ w.val (aeval t B) = aeval (w.val t) (supportMonomial_8 z B) := by
  have htermImpl : ∀ j ∈ B.support, algebraMap k K (B.coeff j) * t ^ j ∈ w.A := fun j _ =>
    w.A.mul_mem (hz _ (hB j)).1 (w.A.pow_mem ht j)
  have hs := sumIdentity_490 w B.support _ htermImpl
  have heq : aeval t B = ∑ j ∈ B.support, algebraMap k K (B.coeff j) * t ^ j := by
    rw [aeval_def, eval₂_eq_sum, Polynomial.sum_def]
  refine ⟨heq ▸ hs.1, ?_⟩
  rw [heq, hs.2, supportMonomial_8, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [algebraMapInProof_2 w (hz _ (hB j)).1 (w.A.pow_mem ht j), (hz _ (hB j)).2, valuationEqUnder w ht, aeval_monomial]

end Spec

section Basis
variable {k K F K' : Type} [Field k] [Field K] [Algebra k K] [Field F] [Field K'] [Algebra F K']

variable (F) in
def SpecialisesImpl (w : PointImpl K K') (t' : K') (x : K) : Prop := x ∈ w.A ∧ w.val x ∈ F⟮t'⟯

variable (F) in
def SpecialisesReprCondition {t : K} {ι : Type} (b : Basis ι k⟮t⟯ K) (w : PointImpl K K') (t' : K') (x : K) : Prop :=
  ∀ a, SpecialisesImpl F w t' (b.repr x a : K)

variable {w : PointImpl K K'} {t' : K'}

theorem SpecialisesImpl.add {x y : K} (hx : SpecialisesImpl F w t' x) (hy : SpecialisesImpl F w t' y) :
    SpecialisesImpl F w t' (x + y) :=
  ⟨w.A.add_mem hx.1 hy.1, by rw [addNePadicValRat w hx.1 hy.1]; exact add_mem hx.2 hy.2⟩

theorem SpecialisesImpl.mul {x y : K} (hx : SpecialisesImpl F w t' x) (hy : SpecialisesImpl F w t' y) :
    SpecialisesImpl F w t' (x * y) :=
  ⟨w.A.mul_mem hx.1 hy.1, by rw [algebraMapInProof_2 w hx.1 hy.1]; exact mul_mem hx.2 hy.2⟩

theorem specialisesInProof_11 : SpecialisesImpl F w t' 0 := ⟨w.A.zero_mem, by rw [valueEqZero_2]; exact zero_mem _⟩

theorem specialisesInProof_12 : SpecialisesImpl F w t' 1 := ⟨w.A.one_mem, by rw [valuationEqOne]; exact one_mem _⟩

theorem specialisesMembership {ι : Type} (s : Finset ι) (f : ι → K) (h : ∀ i ∈ s, SpecialisesImpl F w t' (f i)) :
    SpecialisesImpl F w t' (∑ i ∈ s, f i) := by
  have hs := sumIdentity_490 w s f fun i hi => (h i hi).1
  exact ⟨hs.1, by rw [hs.2]; exact sum_mem fun i hi => (h i hi).2⟩

variable {t : K} {ι : Type} (b : Basis ι k⟮t⟯ K)

theorem rangeIdentity_11 [Fintype ι] (hb : ∀ a, b a ∈ w.A) {x : K} (hx : SpecialisesReprCondition F b w t' x) :
    x ∈ w.A ∧ w.val x = ∑ a, (⟨w.val (b.repr x a), (hx a).2⟩ : F⟮t'⟯) • w.val (b a) := by
  have htermImpl : ∀ a ∈ Finset.univ, ((b.repr x a : k⟮t⟯) : K) * b a ∈ w.A := fun a _ =>
    w.A.mul_mem (hx a).1 (hb a)
  have hs := sumIdentity_490 w Finset.univ _ htermImpl
  have heq : x = ∑ a, ((b.repr x a : k⟮t⟯) : K) * b a := by
    conv_lhs => rw [← b.sum_repr x]
    rfl
  refine ⟨heq ▸ hs.1, ?_⟩
  calc w.val x = w.val (∑ a, ((b.repr x a : k⟮t⟯) : K) * b a) := congrArg w.val heq
    _ = _ := by
      rw [hs.2]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [algebraMapInProof_2 w (hx a).1 (hb a)]
      rfl

theorem reprIdentity_38 [Fintype ι] (hb : ∀ a, b a ∈ w.A) (b' : Basis ι F⟮t'⟯ K') (hb' : ∀ a, b' a = w.val (b a)) {x : K}
    (hx : SpecialisesReprCondition F b w t' x) (a : ι) : (b'.repr (w.val x) a : K') = w.val (b.repr x a) := by
  rw [(rangeIdentity_11 b hb hx).2]
  simp_rw [← hb']
  rw [b'.repr_sum_self]

theorem reprSelfFinsupp_2 [DecidableEq ι] (l : ι) : SpecialisesReprCondition F b w t' (b l) := fun a => by
  rw [b.repr_self, Finsupp.single_apply]
  split_ifs
  · exact specialisesInProof_12
  · exact specialisesInProof_11

theorem SpecialisesReprCondition.add {x y : K} (hx : SpecialisesReprCondition F b w t' x) (hy : SpecialisesReprCondition F b w t' y) :
    SpecialisesReprCondition F b w t' (x + y) := fun a => by
  rw [map_add, Finsupp.add_apply, IntermediateField.coe_add]
  exact (hx a).add (hy a)

theorem SpecialisesReprCondition.smul {x : K} (hx : SpecialisesReprCondition F b w t' x) {s : k⟮t⟯}
    (hs : SpecialisesImpl F w t' (s : K)) : SpecialisesReprCondition F b w t' (s • x) := fun a => by
  rw [map_smul, Finsupp.smul_apply, smul_eq_mul, IntermediateField.coe_mul]
  exact hs.mul (hx a)

theorem sumMembership_101 {κ : Type} (s : Finset κ) (f : κ → K) (h : ∀ i ∈ s, SpecialisesReprCondition F b w t' (f i)) :
    SpecialisesReprCondition F b w t' (∑ i ∈ s, f i) := fun a => by
  rw [map_sum, Finsupp.finsetSum_apply, AddSubmonoidClass.coe_finsetSum]
  exact specialisesMembership s _ fun i hi => h i hi a

theorem sumMembershipSmul [Fintype ι] (c : ι → K) (hc : ∀ a, c a ∈ k⟮t⟯) (hs : ∀ a, SpecialisesImpl F w t' (c a)) :
    SpecialisesReprCondition F b w t' (∑ a, c a * b a) := by
  classical
  refine sumMembership_101 b _ _ fun a _ => ?_
  have h := (reprSelfFinsupp_2 (w := w) (t' := t') (F := F) b a).smul b (s := ⟨c a, hc a⟩) (hs a)
  exact h

theorem SpecialisesReprCondition.mul [Fintype ι] (finiteIndexInProof_17 : ∀ l l', SpecialisesReprCondition F b w t' (b l * b l')) {x y : K}
    (hx : SpecialisesReprCondition F b w t' x) (hy : SpecialisesReprCondition F b w t' y) : SpecialisesReprCondition F b w t' (x * y) := by
  have hbx : ∀ l, SpecialisesReprCondition F b w t' (b l * y) := by
    intro l
    rw [← b.sum_repr y, Finset.mul_sum]
    refine sumMembership_101 b _ _ fun l' _ => ?_
    rw [mul_smul_comm]
    exact (finiteIndexInProof_17 l l').smul b (hy l')
  rw [← b.sum_repr x, Finset.sum_mul]
  refine sumMembership_101 b _ _ fun l _ => ?_
  rw [smul_mul_assoc]
  exact (hbx l).smul b (hx l)

end Basis

section Trace
variable {k K F K' : Type} [Field k] [Field K] [Algebra k K] [Field F] [Field K'] [Algebra F K']
  {w : PointImpl K K'} {t' : K'} {t : K} {ι : Type} [Fintype ι] (b : Basis ι k⟮t⟯ K)

theorem traceIdentity_69 [DecidableEq ι] (hb : ∀ a, b a ∈ w.A) (b' : Basis ι F⟮t'⟯ K') (hb' : ∀ a, b' a = w.val (b a))
    (finiteIndexInProof_17 : ∀ l l', SpecialisesReprCondition F b w t' (b l * b l')) {x : K} (hx : SpecialisesReprCondition F b w t' x) :
    w.val (Algebra.trace k⟮t⟯ K x : K) = (Algebra.trace F⟮t'⟯ K' (w.val x) : K') := by
  have hxa : ∀ a, SpecialisesReprCondition F b w t' (x * b a) := fun a => hx.mul b finiteIndexInProof_17 (reprSelfFinsupp_2 b a)
  rw [Algebra.trace_eq_matrix_trace b, Algebra.trace_eq_matrix_trace b', Matrix.trace, Matrix.trace]
  simp only [Matrix.diag, Algebra.leftMulMatrix_eq_repr_mul]
  rw [AddSubmonoidClass.coe_finsetSum, AddSubmonoidClass.coe_finsetSum,
    (sumIdentity_490 w _ _ fun a _ => (hxa a a).1).2]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hb' a, ← algebraMapInProof_2 w (rangeIdentity_11 b hb hx).1 (hb a), reprIdentity_38 b hb b' hb' (hxa a)]

theorem topLeSubmodule_8 (hb : ∀ a, b a ∈ w.A) (finiteIndexInProof_17 : ∀ l l', SpecialisesReprCondition F b w t' (b l * b l'))
    (h1 : SpecialisesReprCondition F b w t' 1) {y : K} (hy : SpecialisesReprCondition F b w t' y) {y' : K'} (hyv : w.val y = y')
    (hadj : Algebra.adjoin F⟮t'⟯ {y'} = ⊤) :
    ⊤ ≤ Submodule.span F⟮t'⟯ (Set.range fun a => w.val (b a)) := by
  have hpowImpl : ∀ n : ℕ, SpecialisesReprCondition F b w t' (y ^ n) := by
    intro n
    induction n with
    | zero => simpa using h1
    | succ n ih => rw [pow_succ]; exact ih.mul b finiteIndexInProof_17 hy
  have hmem : ∀ n : ℕ, y' ^ n ∈ Submodule.span F⟮t'⟯ (Set.range fun a => w.val (b a)) := by
    intro n
    rw [← hyv, ← valuationEqUnder w (rangeIdentity_11 b hb hy).1, (rangeIdentity_11 b hb (hpowImpl n)).2]
    exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
  intro v _
  have hvImpl : v ∈ Algebra.adjoin F⟮t'⟯ {y'} := hadj ▸ Algebra.mem_top
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hvImpl
  obtain ⟨p, rfl⟩ := hvImpl
  rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_eq_sum_range]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hmem i)

end Trace

section Rational
variable {k K F K' : Type} [Field k] [Field K] [Algebra k K] [Field F] [Field K'] [Algebra F K']

theorem exists_mem_mul_algebraMap_eq_of_mem_map {t : K} (s : k⟮t⟯) :
    ∃ p q : k[X], aeval t q ≠ 0 ∧ (s : K) = aeval t p * (aeval t q)⁻¹ := by
  obtain ⟨p, q, h⟩ := (IntermediateField.mem_adjoin_simple_iff k (s : K)).mp s.2
  by_cases hq : aeval t q = 0
  · exact ⟨0, 1, by simp, by rw [h, hq, div_zero]; simp⟩
  · exact ⟨p, q, hq, by rw [h, div_eq_mul_inv]⟩

theorem specialisesAeval (z : PointImpl k F) (w : PointImpl K K')
    (hz : ∀ c ∈ z.A, algebraMap k K c ∈ w.A ∧ w.val (algebraMap k K c) = algebraMap F K' (z.val c))
    {t : K} (ht : t ∈ w.A) {t' : K'} (htv : w.val t = t') {p q : k[X]}
    (hp : ∀ j, p.coeff j ∈ z.A) (hq : ∀ j, q.coeff j ∈ z.A) (hq0Impl : aeval t q ≠ 0) (hinv : (aeval t q)⁻¹ ∈ w.A) :
    SpecialisesImpl F w t' (aeval t p * (aeval t q)⁻¹) := by
  have hP := mvPolynomialIdentity_16 z w hz ht hp
  have hQ := mvPolynomialIdentity_16 z w hz ht hq
  refine ⟨w.A.mul_mem hP.1 hinv, ?_⟩
  rw [algebraMapInProof_2 w hP.1 hinv, eqOrNeInvZeroEq w hQ.1 hinv hq0Impl, hP.2, hQ.2, htv]
  exact mul_mem (algebra_adjoin_le_adjoin F _ (aeval_mem_adjoin_singleton F _))
    (inv_mem (algebra_adjoin_le_adjoin F _ (aeval_mem_adjoin_singleton F _)))

end Rational

section Derivation
open TrivSqZeroExt

theorem ratFuncEqOne {F K : Type} [Field F] [CharZero F] [Field K] [Algebra F K] {t : K}
    (ht : Transcendental F t) [FiniteDimensional F⟮t⟯ K] : ∃ D : Derivation F K K, D t = 1 := by
  classical
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  have hx : AlgebraicIndependent F (fun _ : Unit => t) := algebraicIndependent_unique_type_iff.mpr ht
  let hValueNonneg_29 : MvPolynomial Unit F →ₐ[F] TrivSqZeroExt K K := MvPolynomial.aeval fun _ => inl t + inr 1
  have h0 : (fstHom F K K).comp hValueNonneg_29 = MvPolynomial.aeval fun _ : Unit => t :=
    MvPolynomial.algHom_ext fun i => by simp [hValueNonneg_29]
  have h0Impl : ∀ p, (hValueNonneg_29 p).fst = MvPolynomial.aeval (fun _ : Unit => t) p := fun p => by
    rw [← h0]; rfl
  have hunit : ∀ y : nonZeroDivisors (MvPolynomial Unit F), IsUnit (hValueNonneg_29 y) := by
    intro y
    rw [isUnit_iff_isUnit_fst, h0Impl, isUnit_iff_ne_zero]
    intro h
    exact nonZeroDivisors.coe_ne_zero y (hx (by rw [h, map_zero]))
  let σ1 : FractionRing (MvPolynomial Unit F) →+* TrivSqZeroExt K K :=
    IsLocalization.lift (M := nonZeroDivisors (MvPolynomial Unit F)) (g := hValueNonneg_29.toRingHom) hunit
  have hσ1 : ∀ p, σ1 (algebraMap (MvPolynomial Unit F) (FractionRing (MvPolynomial Unit F)) p) = hValueNonneg_29 p :=
    fun p => IsLocalization.lift_eq _ _
  let : Algebra F (FractionRing (MvPolynomial Unit F)) := OreLocalization.instAlgebra
  let L := IntermediateField.adjoin F (Set.range fun _ : Unit => t)
  let e : FractionRing (MvPolynomial Unit F) ≃+* L := hx.aevalEquivField.toRingEquiv
  have he : ∀ p, (e (algebraMap (MvPolynomial Unit F) (FractionRing (MvPolynomial Unit F)) p) : K) =
      MvPolynomial.aeval (fun _ : Unit => t) p := hx.aevalEquivField_algebraMap_apply_coe
  let trivSqZeroExtToRingHom : L →+* TrivSqZeroExt K K := σ1.comp e.symm.toRingHom
  have hfst : ∀ l : L, (trivSqZeroExtToRingHom l).fst = l := by
    intro l
    obtain ⟨a, rfl⟩ := e.surjective l
    have key : (fstHom F K K).toRingHom.comp σ1 = L.val.toRingHom.comp e.toRingHom := by
      refine IsLocalization.ringHom_ext (nonZeroDivisors (MvPolynomial Unit F)) (RingHom.ext fun p => ?_)
      show (σ1 (algebraMap _ _ p)).fst = ((e (algebraMap _ _ p) : L) : K)
      rw [hσ1, h0Impl, he]
    show (σ1 (e.symm (e a))).fst = ((e a : L) : K)
    rw [RingEquiv.symm_apply_apply]
    exact RingHom.congr_fun key a
  have hvalImpl : ∀ (p : MvPolynomial Unit F) (y : K) (hy : y ∈ L), MvPolynomial.aeval (fun _ : Unit => t) p = y →
      trivSqZeroExtToRingHom ⟨y, hy⟩ = hValueNonneg_29 p := by
    intro p y hy hpy
    have : e.symm ⟨y, hy⟩ = algebraMap (MvPolynomial Unit F) (FractionRing (MvPolynomial Unit F)) p := by
      rw [RingEquiv.symm_apply_eq]
      exact Subtype.ext ((he p).trans hpy).symm
    show σ1 (e.symm _) = _
    rw [this, hσ1]
  have hL : L = F⟮t⟯ := by simp only [L, Set.range_const]
  have : FiniteDimensional L K := by rw [hL]; infer_instance
  have : Algebra.IsSeparable L K := Algebra.IsAlgebraic.isSeparable_of_perfectField
  have : Algebra.FormallyEtale L K := Algebra.FormallyEtale.of_isSeparable L K
  let : Algebra L (TrivSqZeroExt K K) := trivSqZeroExtToRingHom.toAlgebra
  let π : TrivSqZeroExt K K →ₐ[L] K :=
    { (fstHom F K K).toRingHom with commutes' := fun l => hfst l }
  have hπ : Function.Surjective π := fun y => ⟨inl y, rfl⟩
  have hkerImpl : IsNilpotent (RingHom.ker π) := by
    refine ⟨2, ?_⟩
    rw [pow_two, Ideal.zero_eq_bot, eq_bot_iff, Ideal.mul_le]
    intro a ha c hc
    rw [RingHom.mem_ker] at ha hc
    change a.fst = 0 at ha
    change c.fst = 0 at hc
    rw [Ideal.mem_bot]
    ext <;> simp [ha, hc]
  let σ : K →ₐ[L] TrivSqZeroExt K K := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id L K) π hπ hkerImpl
  have hσ : ∀ y, (σ y).fst = y := fun y => Algebra.FormallySmooth.liftOfSurjective_apply _ π hπ hkerImpl y
  have hMatrixZModEqAdd : ∀ (y : K) (hy : y ∈ L), σ y = trivSqZeroExtToRingHom ⟨y, hy⟩ := fun y hy => σ.commutes ⟨y, hy⟩
  have hC : ∀ c : F, σ (algebraMap F K c) = inl (algebraMap F K c) := by
    intro c
    have hAlgebraMapLeT : algebraMap F K c ∈ L := L.algebraMap_mem c
    rw [hMatrixZModEqAdd _ hAlgebraMapLeT, hvalImpl (MvPolynomial.C c) _ hAlgebraMapLeT (MvPolynomial.aeval_C _ _)]
    simp only [hValueNonneg_29, MvPolynomial.aeval_C]
    rfl
  let f : K →ₗ[F] K :=
    { toFun := fun y => (σ y).snd
      map_add' := fun a c => by simp
      map_smul' := fun c y => by
        simp only [Algebra.smul_def, map_mul, hC, snd_mul, fst_inl, snd_inl, smul_zero, add_zero,
          RingHom.id_apply]
        rfl }
  refine ⟨Derivation.mk' f fun a c => ?_, ?_⟩
  · simp only [f, LinearMap.coe_mk, AddHom.coe_mk, map_mul, snd_mul, hσ, smul_eq_mul, op_smul_eq_mul]
    ring
  · have eNNRealOfReal_9 : t ∈ L := IntermediateField.subset_adjoin _ _ ⟨(), rfl⟩
    show (σ t).snd = 1
    rw [hMatrixZModEqAdd t eNNRealOfReal_9, hvalImpl (MvPolynomial.X ()) t eNNRealOfReal_9 (MvPolynomial.aeval_X _ _)]
    simp only [hValueNonneg_29, MvPolynomial.aeval_X, snd_add, snd_inl, snd_inr, zero_add]

end Derivation

end CharZeroPointCondition_9

open CharZeroPointCondition_9 in
theorem targetElim : CharZeroPointCondition_9 := by
  intro k K _ _ _ _ G t y 𝓑 hM hcoverHstep_2
  subst hcoverHstep_2
  classical
  let target : Option (Fin (𝓑.m + 1)) → K := fun o => o.elim y 𝓑.dual
  have hquot : ∀ r : Option (Fin (𝓑.m + 1)) × Fin (𝓑.m + 1), ∃ p q : k[X], aeval 𝓑.t q ≠ 0 ∧
      ((𝓑.ω.repr (target r.1) r.2 : k⟮𝓑.t⟯) : K) = aeval 𝓑.t p * (aeval 𝓑.t q)⁻¹ := fun r => exists_mem_mul_algebraMap_eq_of_mem_map _
  choose num den hden hnd using hquot
  let c₀ := G.leadingCoeff.leadingCoeff
  let inlGtEqToX : Finset k := Finset.univ.biUnion fun l => Finset.univ.biUnion fun l' =>
    Finset.univ.biUnion fun a => (𝓑.table l l' a).coeffs
  let intermediateFieldInProof_23 : Finset k := Finset.univ.biUnion fun r => (num r).coeffs ∪ (den r).coeffs
  refine ⟨insert c₀ (insert c₀⁻¹ (inlGtEqToX ∪ intermediateFieldInProof_23)),
    insert 𝓑.t (Finset.univ.image 𝓑.ω ∪ Finset.univ.image fun r => (aeval 𝓑.t (den r))⁻¹), ?_⟩
  intro F _ _ z hZMembership_4 K' _ _ t' y' hM' w hMInProof_3 hz htv hyv
  have hcoefImpl : ∀ B : k[X], B.coeffs ⊆ inlGtEqToX ∪ intermediateFieldInProof_23 → ∀ j, B.coeff j ∈ z.A := by
    intro B hB j
    by_cases hj : B.coeff j = 0
    · rw [hj]; exact z.A.zero_mem
    · exact hZMembership_4.1 _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hB (coeff_mem_coeffs hj))))
  have hTableIdentity_2 : ∀ l l' a j, (𝓑.table l l' a).coeff j ∈ z.A := fun l l' a =>
    hcoefImpl _ fun x hx => Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨l, Finset.mem_univ _,
      Finset.mem_biUnion.mpr ⟨l', Finset.mem_univ _, Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, hx⟩⟩⟩)
  have hBoundedDegreeIdentity_13 : ∀ r j, (num r).coeff j ∈ z.A := fun r => hcoefImpl _ fun x hx =>
    Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, Finset.mem_union_left _ hx⟩)
  have hDenEqHcoef : ∀ r j, (den r).coeff j ∈ z.A := fun r => hcoefImpl _ fun x hx =>
    Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, Finset.mem_union_right _ hx⟩)
  have ht : 𝓑.t ∈ w.A := hMInProof_3.1 _ (Finset.mem_insert_self _ _)
  have hb : ∀ a, 𝓑.ω a ∈ w.A := fun a => hMInProof_3.1 _ (Finset.mem_insert_of_mem
    (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ a))))
  have hinv : ∀ r, (aeval 𝓑.t (den r))⁻¹ ∈ w.A := fun r => hMInProof_3.1 _ (Finset.mem_insert_of_mem
    (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ r))))
  have hspec : ∀ r : Option (Fin (𝓑.m + 1)) × Fin (𝓑.m + 1), SpecialisesImpl F w t' (𝓑.ω.repr (target r.1) r.2 : K) := fun r => by
    rw [hnd r]
    exact specialisesAeval z w hz ht htv (hBoundedDegreeIdentity_13 r) (hDenEqHcoef r) (hden r) (hinv r)
  have hSpecialisesIdentity_6 : ∀ l l' a, SpecialisesImpl F w t' (aeval 𝓑.t (𝓑.table l l' a)) := fun l l' a => by
    have h := mvPolynomialIdentity_16 z w hz ht (hTableIdentity_2 l l' a)
    exact ⟨h.1, by rw [h.2, htv]; exact algebra_adjoin_le_adjoin F _ (aeval_mem_adjoin_singleton F _)⟩
  have finiteIndexInProof_17 : ∀ l l', SpecialisesReprCondition F 𝓑.ω w t' (𝓑.ω l * 𝓑.ω l') := fun l l' => by
    rw [𝓑.mul_eq]
    exact sumMembershipSmul _ _ (fun a => algebra_adjoin_le_adjoin k _ (aeval_mem_adjoin_singleton k _))
      (hSpecialisesIdentity_6 l l')
  have hy : SpecialisesReprCondition F 𝓑.ω w t' y := fun a => hspec (none, a)
  have hSpanGtWithLp : ∀ l, SpecialisesReprCondition F 𝓑.ω w t' (𝓑.dual l) := fun l a => hspec (some l, a)
  have h1 : SpecialisesReprCondition F 𝓑.ω w t' 1 := 𝓑.hOneIdentity_2 ▸ reprSelfFinsupp_2 _ 0
  have hG0Impl : G ≠ 0 := ne_zero_of_natDegree_gt hM.natDegree_pos
  have hc₀ : c₀ ≠ 0 := leadingCoeff_ne_zero.mpr (leadingCoeff_ne_zero.mpr hG0Impl)
  have hMemInsertSelfDistinct_3 : z.val c₀ ≠ 0 := valuationNeZero z (hZMembership_4.1 _ (Finset.mem_insert_self _ _))
    (hZMembership_4.1 _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))) hc₀
  have hrank : finrank F⟮t'⟯ K' = 𝓑.m + 1 := by
    rw [← hM'.natDegree_eq, specEqNatDegree z G hMemInsertSelfDistinct_3, hM.natDegree_eq, finrank_eq_card_basis 𝓑.ω,
      Fintype.card_fin]
  have : FiniteDimensional F⟮t'⟯ K' := Module.finite_of_finrank_pos (by rw [hrank]; omega)
  have hadj : Algebra.adjoin F⟮t'⟯ {y'} = ⊤ := by
    have htop : IntermediateField.adjoin F⟮t'⟯ {y'} = ⊤ := by
      apply IntermediateField.restrictScalars_injective F
      rw [adjoin_simple_adjoin_simple, restrictScalars_top]
      exact hM'.adjoin_eq
    rw [← adjoin_simple_toSubalgebra_of_isAlgebraic (IsIntegral.of_finite _ _).isAlgebraic, htop,
      IntermediateField.top_toSubalgebra]
  have hspImpl := topLeSubmodule_8 𝓑.ω hb finiteIndexInProof_17 h1 hy hyv hadj
  have hli : LinearIndependent F⟮t'⟯ (fun a => w.val (𝓑.ω a)) :=
    linearIndependent_of_top_le_span_of_card_eq_finrank hspImpl (by rw [hrank, Fintype.card_fin])
  let b' := Basis.mk hli hspImpl
  have hb' : ∀ a, b' a = w.val (𝓑.ω a) := fun a => Basis.mk_apply hli hspImpl a
  obtain ⟨D, hD⟩ := ratFuncEqOne hM'.transcendental
  refine ⟨{
      t := t'
      transcendental := hM'.transcendental
      m := 𝓑.m
      ω := b'
      d := 𝓑.d
      hOneIdentity_2 := by rw [hb', 𝓑.hOneIdentity_2, valuationEqOne]
      d_zero := 𝓑.d_zero
      d_pos := 𝓑.d_pos
      algebraMapEqAeval_2 := fun l hl => ?_
      table := fun l l' a => supportMonomial_8 z (𝓑.table l l' a)
      mul_eq := fun l l' => ?_
      hTableLeAdd := fun l l' a h => ?_
      dual := fun l => w.val (𝓑.dual l)
      traceEqRepr := fun l l' => ?_
      D := D
      hOneIdentity := hD }, Equiv.refl _, rfl, fun a => ?_⟩
  · apply Subtype.ext
    rw [hb', ← traceIdentity_69 𝓑.ω hb b' hb' finiteIndexInProof_17 (reprSelfFinsupp_2 _ l), 𝓑.algebraMapEqAeval_2 l hl]
    simp [valueEqZero_2]
  · rw [hb', hb', ← algebraMapInProof_2 w (hb l) (hb l'), 𝓑.mul_eq,
      (sumIdentity_490 w _ _ fun a _ => w.A.mul_mem (hSpecialisesIdentity_6 l l' a).1 (hb a)).2]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [algebraMapInProof_2 w (hSpecialisesIdentity_6 l l' a).1 (hb a), (mvPolynomialIdentity_16 z w hz ht (hTableIdentity_2 l l' a)).2, htv, hb']
  · have hT : 𝓑.table l l' a ≠ 0 := fun h0 => h (by rw [h0, supportMonomialEqZero_2])
    exact (Nat.add_le_add_right (natDegreeBound_38 z _) _).trans (𝓑.hTableLeAdd l l' a hT)
  · apply Subtype.ext
    rw [hb', ← algebraMapInProof_2 w (hb l) (rangeIdentity_11 𝓑.ω hb (hSpanGtWithLp l')).1,
      ← traceIdentity_69 𝓑.ω hb b' hb' finiteIndexInProof_17 ((reprSelfFinsupp_2 _ l).mul _ finiteIndexInProof_17 (hSpanGtWithLp l')), 𝓑.traceEqRepr]
    split_ifs <;> simp [valuationEqOne, valueEqZero_2]
  · show w.val (𝓑.t ^ (a.2 : ℕ) * 𝓑.dual a.1) = t' ^ (a.2 : ℕ) * w.val (𝓑.dual a.1)
    rw [algebraMapInProof_2 w (w.A.pow_mem ht _) (rangeIdentity_11 𝓑.ω hb (hSpanGtWithLp a.1)).1, valuationEqUnder w ht, htv]

end Arithmetic.CurveFunctionFields
