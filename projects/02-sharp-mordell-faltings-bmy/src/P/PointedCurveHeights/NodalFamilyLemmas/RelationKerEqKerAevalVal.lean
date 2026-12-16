import P.PointedCurveHeights.NodalFamilyLemmas.RestrictAtlas

noncomputable section

namespace Arithmetic.SmoothCurve.NodalFamilyLemmas



namespace filterDistinctNeIff

open MvPolynomial

section
variable {A B k : Type} [CommRing A] [CommRing B] [Field k] [Algebra A B] [Algebra A k]
  [Algebra B k] [IsScalarTower A B k] {n : ℕ}
  (P : Algebra.Presentation A B (Fin (n + 1)) (Fin n))

def valueImpl : MvPolynomial (Fin (n + 1)) A →ₐ[A] k :=
  (IsScalarTower.toAlgHom A B k).comp (aeval P.val)

lemma valueEqAlgebraMap_2 (p : MvPolynomial (Fin (n + 1)) A) :
    valueImpl P p = algebraMap B k (aeval P.val p) := rfl

def filterInProof_3 (z : Fin (n + 1) → k) : MvPolynomial (Fin (n + 1)) A →ₗ[A] k :=
  ∑ j, z j • ((valueImpl (k := k) P).toLinearMap ∘ₗ (pderiv (R := A) j).toLinearMap)

lemma filterEqValue (z : Fin (n + 1) → k) (p : MvPolynomial (Fin (n + 1)) A) :
    filterInProof_3 P z p = ∑ j, z j * valueImpl P (pderiv j p) := by
  simp [filterInProof_3, smul_eq_mul]

lemma filterEqAeval (z : Fin (n + 1) → k) (p q : MvPolynomial (Fin (n + 1)) A) :
    filterInProof_3 P z (p * q) = valueImpl P p * filterInProof_3 P z q + valueImpl P q * filterInProof_3 P z p := by
  simp only [filterEqValue, Derivation.leibniz, smul_eq_mul, map_add, map_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma valueInProof_4 (a : Fin n) : valueImpl (k := k) P (P.relation a) = 0 := by
  simp [valueEqAlgebraMap_2]

lemma filterEqZero_8 {z : Fin (n + 1) → k} (hz : ∀ a, filterInProof_3 P z (P.relation a) = 0)
    (p : MvPolynomial (Fin (n + 1)) A) (hp : aeval P.val p = 0) : filterInProof_3 P z p = 0 := by
  have hmem : p ∈ Ideal.span (Set.range P.relation) := by
    rw [P.span_range_relation_eq_ker, P.ker_eq_ker_aeval_val]
    exact hp
  obtain ⟨c, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 hmem
  simp [map_sum, filterEqAeval, hz, valueInProof_4]

lemma filterIdentity_41 {z : Fin (n + 1) → k} (hz : ∀ a, filterInProof_3 P z (P.relation a) = 0)
    {p q : MvPolynomial (Fin (n + 1)) A} (h : aeval P.val p = aeval P.val q) :
    filterInProof_3 P z p = filterInProof_3 P z q := by
  have := filterEqZero_8 P hz (p - q) (by rw [map_sub, h, sub_self])
  rwa [map_sub, sub_eq_zero] at this

def aevalEqPolynomial (z : Fin (n + 1) → k) (hz : ∀ a, filterInProof_3 P z (P.relation a) = 0) :
    Derivation A B k where
  toFun b := filterInProof_3 P z (P.σ b)
  map_add' b c := by
    rw [← map_add]
    exact filterIdentity_41 P hz (by simp)
  map_smul' a b := by
    rw [RingHom.id_apply, ← map_smul]
    exact filterIdentity_41 P hz (by simp [map_smul])
  map_one_eq_zero' := by
    change filterInProof_3 P z (P.σ 1) = 0
    rw [filterIdentity_41 P hz (q := 1) (by simp)]
    simp [filterEqValue]
  leibniz' a b := by
    change filterInProof_3 P z (P.σ (a * b)) = a • filterInProof_3 P z (P.σ b) + b • filterInProof_3 P z (P.σ a)
    rw [filterIdentity_41 P hz (q := P.σ a * P.σ b) (by simp), filterEqAeval]
    simp [valueEqAlgebraMap_2, Algebra.smul_def]

lemma filterFilterIdentityEq (z : Fin (n + 1) → k) (hz : ∀ a, filterInProof_3 P z (P.relation a) = 0)
    (m : Fin (n + 1)) : aevalEqPolynomial P z hz (P.val m) = z m := by
  change filterInProof_3 P z (P.σ (P.val m)) = z m
  rw [filterIdentity_41 P hz (q := MvPolynomial.X m) (by simp), filterEqValue]
  simp [pderiv_X, Pi.single_apply]

lemma filterDistinct (δ : Derivation A B B)
    (hP : ∀ p, δ (aeval P.val p) = aeval P.val (jacobianWith P.relation p))
    (hk : ∀ b, algebraMap B k (δ b) = 0) (i : Fin (n + 1)) :
    ∃ z : Fin (n + 1) → k, z ≠ 0 ∧ z i = 0 ∧ ∀ a, filterInProof_3 P z (P.relation a) = 0 := by
  set M : Matrix (Fin (n + 1)) (Fin (n + 1)) (MvPolynomial (Fin (n + 1)) A) :=
    Matrix.of fun a b =>
      pderiv b (Fin.cons (α := fun _ => _) (MvPolynomial.X i) P.relation a) with hM
  have hdetImpl : ((valueImpl (k := k) P).toRingHom.mapMatrix M).det = 0 := by
    rw [← RingHom.map_det (valueImpl (k := k) P).toRingHom M]
    have h := hk (aeval P.val (MvPolynomial.X (R := A) i))
    rw [hP] at h
    exact h
  obtain ⟨z, hz0Impl, hz⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdetImpl
  refine ⟨z, hz0Impl, ?_, fun a => ?_⟩
  · have h0 := congrFun hz 0
    simpa [Matrix.mulVec, dotProduct, hM, pderiv_X, Pi.single_apply] using h0
  · have ha := congrFun hz a.succ
    simp only [Matrix.mulVec, dotProduct, hM, RingHom.mapMatrix_apply, Matrix.map_apply,
      Matrix.of_apply, Fin.cons_succ, Pi.zero_apply] at ha
    rw [filterEqValue, ← ha]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _

end

end filterDistinctNeIff

theorem filterDistinctNeIff : TangentSmoothEtaleChartCondition_4 := by
  intro _ A B _ _ _ δ hδ k _ _ _ _ hk
  obtain ⟨n, P, hP⟩ := hδ
  obtain ⟨z, hz0Impl, -, hz⟩ := filterDistinctNeIff.filterDistinct P δ hP hk 0
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hz0Impl
  obtain ⟨w, hw0, hwjImpl, hw⟩ := filterDistinctNeIff.filterDistinct P δ hP hk j
  obtain ⟨l, hl⟩ := Function.ne_iff.1 hw0
  refine ⟨filterDistinctNeIff.aevalEqPolynomial P z hz, filterDistinctNeIff.aevalEqPolynomial P w hw, P.val j, P.val l, ?_⟩
  rw [filterDistinctNeIff.filterFilterIdentityEq, filterDistinctNeIff.filterFilterIdentityEq, filterDistinctNeIff.filterFilterIdentityEq, filterDistinctNeIff.filterFilterIdentityEq, hwjImpl,
    mul_zero]
  exact mul_ne_zero hj hl

end Arithmetic.SmoothCurve.NodalFamilyLemmas
