module
public import P.FixedDegreeWittMethod.BlowupSubstitution.ArithmeticConditionCondition

@[expose] public section

noncomputable section
namespace Arithmetic.V.GrowthSteps
open MvPolynomial ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials

section EtaleCoordinates_2
variable {F Ω V : Type}

private def mvPolynomialInProof_436 [CommRing F] [CommRing Ω] [Algebra F Ω] (l : Ω →ₗ[F] F) :
    MvPolynomial V Ω →+ MvPolynomial V F where
  toFun := AddMonoidAlgebra.map l.toAddMonoidHom
  map_zero' := AddMonoidAlgebra.map_zero _
  map_add' := AddMonoidAlgebra.map_add _

private theorem mvPolynomialEqCoeff_12 [CommRing F] [CommRing Ω] [Algebra F Ω] (l : Ω →ₗ[F] F)
    (q : MvPolynomial V Ω) (n : V →₀ ℕ) : (mvPolynomialInProof_436 l q).coeff n = l (q.coeff n) :=
  rfl

private theorem mvPolynomialIdentity_163 [CommRing F] [CommRing Ω] [Algebra F Ω] (l : Ω →ₗ[F] F)
    (c : MvPolynomial V Ω) (g : MvPolynomial V F) :
    mvPolynomialInProof_436 l (c * map (algebraMap F Ω) g) = mvPolynomialInProof_436 l c * g := by
  classical
  ext n
  rw [mvPolynomialEqCoeff_12, coeff_mul, coeff_mul, map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [coeff_map, mvPolynomialEqCoeff_12, mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul,
    mul_comm]

open Classical in
private theorem basisOfVectorSpace [Field F] [Field Ω] [Algebra F Ω] (q : MvPolynomial V Ω) :
    let b := Module.Basis.ofVectorSpace F Ω
    q = ∑ k ∈ q.support.biUnion fun n => (b.repr (q.coeff n)).support,
      C (b k) * map (algebraMap F Ω) (mvPolynomialInProof_436 (b.coord k) q) := by
  intro b
  ext n
  rw [coeff_sum]
  simp only [coeff_C_mul, coeff_map, mvPolynomialEqCoeff_12, Module.Basis.coord_apply]
  have hsub : (b.repr (q.coeff n)).support ⊆
      q.support.biUnion fun n => (b.repr (q.coeff n)).support := by
    by_cases hn : n ∈ q.support
    · exact Finset.subset_biUnion_of_mem (fun n => (b.repr (q.coeff n)).support) hn
    · rw [notMem_support_iff.mp hn, map_zero, Finsupp.support_zero]
      exact Finset.empty_subset _
  conv_lhs => rw [← b.linearCombination_repr (q.coeff n), Finsupp.linearCombination_apply]
  rw [Finsupp.sum_of_support_subset _ hsub (fun i a => a • b i) fun i _ => zero_smul F (b i)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Algebra.smul_def, mul_comm]

open Classical in
private theorem evalNeIdeal_2 [Field F] [Field Ω] [Algebra F Ω]
    (S : Set (MvPolynomial V F)) (f₀ : MvPolynomial V F) (s : MvPolynomial V Ω) (a : V → Ω)
    (hs : eval a s ≠ 0)
    (hmem : s * map (algebraMap F Ω) f₀ ∈ Ideal.span (map (algebraMap F Ω) '' S)) :
    ∃ q : MvPolynomial V F, eval a (map (algebraMap F Ω) q) ≠ 0 ∧ q * f₀ ∈ Ideal.span S := by
  set b := Module.Basis.ofVectorSpace F Ω
  have hk : ∃ k, eval a (map (algebraMap F Ω) (mvPolynomialInProof_436 (b.coord k) s)) ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    apply hs
    rw [basisOfVectorSpace (F := F) s, map_sum]
    exact Finset.sum_eq_zero fun k _ => by rw [map_mul, h k, mul_zero]
  obtain ⟨k, hk⟩ := hk
  refine ⟨mvPolynomialInProof_436 (b.coord k) s, hk, ?_⟩
  rw [← Ideal.submodule_span_eq] at hmem
  obtain ⟨t, ht, c, hc⟩ := (Submodule.mem_span_image_iff_exists_fun _).1 hmem
  rw [← mvPolynomialIdentity_163, ← hc, map_sum]
  refine Ideal.sum_mem _ fun i _ => ?_
  rw [smul_eq_mul, mvPolynomialIdentity_163]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span (ht i.2))

end EtaleCoordinates_2

section NumberFieldInfinitePlaceCondition_5
variable {R F Ω V : Type} [CommRing R] [IsDomain R] [Field F] [Algebra R F] [IsFractionRing R F]
  [Field Ω] [Algebra F Ω]

omit [IsDomain R] [IsFractionRing R F] in
private theorem dNeMvPolynomial (b : R) (q : MvPolynomial V F)
    (hq : ∀ y ∈ q.coeffs, IsLocalization.IsInteger R (b • y)) :
    ∃ q' : MvPolynomial V R, map (algebraMap R F) q' = C (algebraMap R F b) * q := by
  have hr : C (algebraMap R F b) * q ∈ Set.range (map (algebraMap R F)) := by
    rw [mem_range_map_iff_coeffs_subset]
    intro y hy
    obtain ⟨n, hn, rfl⟩ := mem_coeffs_iff.mp hy
    rw [mem_support_iff, coeff_C_mul] at hn
    rw [coeff_C_mul]
    have hqnImpl : q.coeff n ∈ q.coeffs :=
      coeff_mem_coeffs n (right_ne_zero_of_mul hn)
    obtain ⟨r, hr⟩ := hq _ hqnImpl
    exact ⟨r, by rw [hr, Algebra.smul_def]⟩
  exact hr

open Classical in
private theorem evalNeIdeal (S : Set (MvPolynomial V R)) (f₀ : MvPolynomial V R)
    (q : MvPolynomial V F) (a : V → Ω) (hq : eval a (map (algebraMap F Ω) q) ≠ 0)
    (hmem : q * map (algebraMap R F) f₀ ∈ Ideal.span (map (algebraMap R F) '' S)) :
    ∃ t : MvPolynomial V R, eval a (map ((algebraMap F Ω).comp (algebraMap R F)) t) ≠ 0 ∧
      t * f₀ ∈ Ideal.span S := by
  rw [← Ideal.submodule_span_eq] at hmem
  obtain ⟨u, hu, c, hc⟩ := (Submodule.mem_span_image_iff_exists_fun _).1 hmem
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors R)
    ((insert q (Finset.univ.image c)).biUnion fun y => y.coeffs)
  have hint : ∀ y ∈ insert q (Finset.univ.image c), ∃ y' : MvPolynomial V R,
      map (algebraMap R F) y' = C (algebraMap R F b) * y := fun y hy =>
    dNeMvPolynomial (b : R) y fun z hz => hb z (Finset.mem_biUnion.mpr ⟨y, hy, hz⟩)
  obtain ⟨t, ht⟩ := hint q (Finset.mem_insert_self _ _)
  choose c' hc' using fun i => hint (c i)
    (Finset.mem_insert_of_mem (Finset.mem_image_of_mem c (Finset.mem_univ i)))
  have hb0Impl : algebraMap R F b ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective R F)).mpr (nonZeroDivisors.coe_ne_zero b)
  refine ⟨t, ?_, ?_⟩
  · rw [← map_map, ht, map_mul, map_C, map_mul, eval_C]
    exact mul_ne_zero ((map_ne_zero_iff _ (algebraMap F Ω).injective).mpr hb0Impl) hq
  · have heq : t * f₀ = ∑ i, c' i * (i : MvPolynomial V R) := by
      apply map_injective _ (IsFractionRing.injective R F)
      rw [map_mul, ht, map_sum, mul_assoc, ← hc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, hc' i, smul_eq_mul, mul_assoc]
    rw [heq]
    exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (Ideal.subset_span (hu i.2))

end NumberFieldInfinitePlaceCondition_5

open Classical in
private theorem evalNeIdeal_3 {R Ω V : Type} [CommRing R] [IsDomain R] [Field Ω]
    (e : R →+* Ω) (he : Function.Injective e) (S : Set (MvPolynomial V R)) (f₀ : MvPolynomial V R)
    (s : MvPolynomial V Ω) (a : V → Ω) (hs : eval a s ≠ 0)
    (hmem : s * map e f₀ ∈ Ideal.span (map e '' S)) :
    ∃ t : MvPolynomial V R, eval a (map e t) ≠ 0 ∧ t * f₀ ∈ Ideal.span S := by
  let _ : Algebra (FractionRing R) Ω := (IsFractionRing.lift he).toAlgebra
  have hcomp : (algebraMap (FractionRing R) Ω).comp (algebraMap R (FractionRing R)) = e :=
    RingHom.ext fun r => IsFractionRing.lift_algebraMap he r
  have hmapImpl : ∀ q : MvPolynomial V R, map e q =
      map (algebraMap (FractionRing R) Ω) (map (algebraMap R (FractionRing R)) q) := fun q => by
    rw [map_map, hcomp]
  have hfunImpl : ⇑(map e : MvPolynomial V R →+* MvPolynomial V Ω) = fun q =>
      map (algebraMap (FractionRing R) Ω) (map (algebraMap R (FractionRing R)) q) := funext hmapImpl
  rw [hmapImpl, hfunImpl] at hmem
  obtain ⟨q, hq, hMaximalIdealIdentity⟩ := evalNeIdeal_2
    (map (algebraMap R (FractionRing R)) '' S) _ s a hs (by simpa only [Set.image_image] using hmem)
  obtain ⟨t, ht, htmemImpl⟩ := evalNeIdeal S f₀ q a hq hMaximalIdealIdentity
  exact ⟨t, by rwa [hcomp] at ht, htmemImpl⟩

section Variables
variable {m : ℕ} {K ι : Type} [Field K] (T : Finset ι)

private def elimInr_46 (v : elimInr fun _ : ι => m + 1) (h : v.1.1 ∈ T) : elimInr fun _ : T => m + 1 :=
  ⟨(⟨v.1.1, h⟩, v.1.2), v.2⟩

private def elimInr_41 (w : elimInr fun _ : T => m + 1) : elimInr fun _ : ι => m + 1 :=
  ⟨(w.1.1.1, w.1.2), w.2⟩

private def mvPolynomialElimInr [DecidableEq ι] :
    MvPolynomial (elimInr fun _ : ι => m + 1) K →ₐ[K]
      MvPolynomial (elimInr fun _ : ι => m + 1) (MvPolynomial (elimInr fun _ : T => m + 1) K) :=
  aeval fun v => if h : v.1.1 ∈ T then C (X (elimInr_46 T v h)) else X v

private def mvPolynomialElimInr_8 :
    MvPolynomial (elimInr fun _ : ι => m + 1) (MvPolynomial (elimInr fun _ : T => m + 1) K) →+*
      MvPolynomial (elimInr fun _ : ι => m + 1) K :=
  eval₂Hom (rename (elimInr_41 T)).toRingHom X

private theorem qIdentity_10 [DecidableEq ι] (q : MvPolynomial (elimInr fun _ : ι => m + 1) K) :
    mvPolynomialElimInr_8 T (mvPolynomialElimInr T q) = q := by
  induction q using MvPolynomial.induction_on with
  | C r => simp [mvPolynomialElimInr, mvPolynomialElimInr_8, MvPolynomial.algebraMap_apply]
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | mul_X p v hp =>
    rw [map_mul, map_mul, hp]
    congr 1
    by_cases h : v.1.1 ∈ T
    · simp only [mvPolynomialElimInr, mvPolynomialElimInr_8, aeval_X, h, dite_true, coe_eval₂Hom, eval₂_C]
      rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, rename_X]
      rfl
    · simp [mvPolynomialElimInr, mvPolynomialElimInr_8, h]

end Variables

private theorem depEqCoeff {p : ℕ} {ι : Type} (K : Type) [Field K] (d : ι → ℕ) {S : Type} [CommRing S]
    [Algebra K S] (z : Pt p ι S) (v : elimInr d) : ev K d z (X v) = (z v.1.1).coeff v.1.2 :=
  aeval_X _ _

private theorem toRingHomIdentity_3 {p : ℕ} {m : ℕ} {K Ω ι : Type} [Field K] [Field Ω]
    [Algebra K Ω] [DecidableEq ι] (T : Finset ι) (x : Pt p ι Ω)
    (q : MvPolynomial (elimInr fun _ : ι => m + 1) K) :
    mvPolynomialElimInr_3 T x q =
      map (ev K (fun _ : T => m + 1) fun l => x l).toRingHom (mvPolynomialElimInr T q) := by
  induction q using MvPolynomial.induction_on with
  | C r => simp [mvPolynomialElimInr_3, mvPolynomialElimInr, MvPolynomial.algebraMap_apply]
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p v hp =>
    rw [map_mul, map_mul, map_mul, hp]
    congr 1
    by_cases h : v.1.1 ∈ T
    · simp only [mvPolynomialElimInr_3, coeffInProof_4, aeval_X, h, ↓reduceIte, AlgHom.toRingHom_eq_coe,
        mvPolynomialElimInr, elimInr_46, ↓reduceDIte, map_C, RingHom.coe_coe, C_inj]
      exact (depEqCoeff K (fun _ : T => m + 1) (fun l => x l) ⟨(⟨v.1.1, h⟩, v.1.2), v.2⟩).symm
    · simp [mvPolynomialElimInr_3, mvPolynomialElimInr, h]

private theorem addEqEval_2 {p : ℕ} {m : ℕ} {K Ω ι : Type} [Field K] [Field Ω] [Algebra K Ω]
    (T : Finset ι) (x : Pt p ι Ω)
    (u : MvPolynomial (elimInr fun _ : ι => m + 1) (MvPolynomial (elimInr fun _ : T => m + 1) K)) :
    ev K (fun _ : ι => m + 1) x (mvPolynomialElimInr_8 T u) =
      eval (coeffInProof_4 x) (map (ev K (fun _ : T => m + 1) fun l => x l).toRingHom u) := by
  induction u using MvPolynomial.induction_on with
  | C r =>
    have hr : (ev K (fun _ : ι => m + 1) x).comp (rename (elimInr_41 T)) =
        ev K (fun _ : T => m + 1) fun l => x l := by
      apply MvPolynomial.algHom_ext
      intro w
      simp only [AlgHom.comp_apply, rename_X, depEqCoeff]
      rfl
    simp only [mvPolynomialElimInr_8, coe_eval₂Hom, eval₂_C, map_C, eval_C]
    exact DFunLike.congr_fun hr r
  | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]
  | mul_X p v hp =>
    rw [map_mul, map_mul, map_mul, map_mul, hp]
    simp [mvPolynomialElimInr_8, ev, coeffInProof_4]

theorem htmemToRingHom : PrimeInjectiveCondition_2 := by
  intro p _ m K Ω ι _ _ _ _ T x hInj G f s hs hmem
  obtain ⟨t, ht, htmemImpl⟩ := evalNeIdeal_3
    (ev K (fun _ : T => m + 1) fun l => x l).toRingHom hInj (mvPolynomialElimInr T '' G) (mvPolynomialElimInr T f) s
    (coeffInProof_4 x) hs (by
      have hfunImpl : ⇑(mvPolynomialElimInr_3 T x) = fun q =>
          map (ev K (fun _ : T => m + 1) fun l => x l).toRingHom (mvPolynomialElimInr T q) :=
        funext (toRingHomIdentity_3 T x)
      rw [hfunImpl] at hmem
      simpa only [Set.image_image] using hmem)
  refine ⟨mvPolynomialElimInr_8 T t, ?_, ?_⟩
  · rw [addEqEval_2]
    exact ht
  · have h := Ideal.mem_map_of_mem (mvPolynomialElimInr_8 T) htmemImpl
    rw [Ideal.map_span, Set.image_image] at h
    simp only [qIdentity_10, Set.image_id'] at h
    rwa [map_mul, qIdentity_10] at h

end Arithmetic.V.GrowthSteps
