module
public import P.EffectiveHeightBounds.FueterPolyaRationalCase.Closed

@[expose] public section

namespace Arithmetic.Deduction.RationalValues
namespace EndConditionCondition
open Polynomial

variable {M : Type} [Field M] [CharZero M]

theorem aevalAevalEqAeval {A : Type} [CommRing A] [Algebra ℚ A] (u v : A) (F : BinaryPolynomialImpl) :
    aevalAeval u v F = (F.map (aeval (R := ℚ) u).toRingHom).eval v := by
  induction F using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, Polynomial.map_add, eval_add, hp, hq]
  | monomial n c => simp

theorem aevalAevalEqRed {A B : Type} [CommRing A] [CommRing B] [Algebra ℚ A] [Algebra ℚ B]
    (f : A →ₐ[ℚ] B) (u v : A) (F : BinaryPolynomialImpl) : f (aevalAeval u v F) = aevalAeval (f u) (f v) F := by
  induction F using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial n c => simp [Polynomial.aeval_algHom_apply]

theorem derivWeierstrassPEqZero (D : Derivation ℚ M M) {b : M} (hb : IsAlgebraic ℚ b) : D b = 0 := by
  have hi := hb.isIntegral
  have hsep : (minpoly ℚ b).Separable := (minpoly.irreducible hi).separable
  have h := D.map_aeval (minpoly ℚ b) b
  rw [minpoly.aeval, map_zero] at h
  exact (smul_eq_zero.mp h.symm).resolve_left (hsep.aeval_derivative_ne_zero (minpoly.aeval ℚ b))

theorem coeffEqDerivative_2 (F : BinaryPolynomialImpl) (n : ℕ) : (diagonalEqSubmoduleZMod F).coeff n = derivative (F.coeff n) := by
  rw [diagonalEqSubmoduleZMod, finsetSum_coeff]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · simp [notMem_support_iff.mp h]

theorem addIdentity_327 (F G : BinaryPolynomialImpl) : diagonalEqSubmoduleZMod (F + G) = diagonalEqSubmoduleZMod F + diagonalEqSubmoduleZMod G := by
  ext1 n; simp [coeffEqDerivative_2]

theorem monomialIdentity_14 (n : ℕ) (c : ℚ[X]) : diagonalEqSubmoduleZMod (monomial n c) = monomial n (derivative c) := by
  ext1 m; simp only [coeffEqDerivative_2, coeff_monomial]; split_ifs <;> simp

theorem aevalAevalIdentity_19 (D : Derivation ℚ M M) (u v : M) (F : BinaryPolynomialImpl) :
    D (aevalAeval u v F) = aevalAeval u v (diagonalEqSubmoduleZMod F) * D u + aevalAeval u v (derivative F) * D v := by
  induction F using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, addIdentity_327, hp, hq]; ring
  | monomial n c =>
    rw [monomialIdentity_14, aevalAevalEqAeval, aevalAevalEqAeval, aevalAevalEqAeval]
    simp [derivative_monomial, D.leibniz, D.leibniz_pow, D.map_aeval]
    ring

theorem oMembership_5 {O : ValuationSubring M} {g : M[X]} (hm : g.Monic) (hc : ∀ n, g.coeff n ∈ O)
    {z : M} (hz : g.eval z = 0) : z ∈ O := by
  by_cases hn : g.natDegree = 0
  · rw [hm.natDegree_eq_zero.mp hn, eval_one] at hz
    exact absurd hz one_ne_zero
  rw [← O.valuation_le_one_iff]
  by_contra hf
  push Not at hf
  rw [eval_eq_sum_range, Finset.sum_range_succ, hm.coeff_natDegree, one_mul,
    add_eq_zero_iff_eq_neg] at hz
  apply_fun O.valuation at hz
  rw [Valuation.map_neg, map_pow] at hz
  refine ne_of_lt ?_ hz
  refine O.valuation.map_sum_lt (pow_ne_zero _ (hf.trans' zero_lt_one).ne') fun i hi => ?_
  rw [map_mul, map_pow]
  exact mul_lt_of_le_one_of_lt ((O.valuation_le_one_iff _).mpr (hc i))
    (pow_lt_pow_right₀ hf (Finset.mem_range.mp hi))


section Val
variable (O : ValuationSubring M)

omit [CharZero M] in
theorem valuationLtOne_17 {u w : M} (hu : u ∈ O) (hw : O.valuation w < 1) : O.valuation (u * w) < 1 := by
  rw [map_mul]
  exact mul_lt_of_le_one_of_lt ((O.valuation_le_one_iff _).mpr hu) hw

theorem valuationEqOne_61 (hQ : ∀ q : ℚ, (q : M) ∈ O) {q : ℚ} (hq : q ≠ 0) : O.valuation (q : M) = 1 := by
  have hu : IsUnit (⟨q, hQ q⟩ : O) :=
    isUnit_iff_exists_inv.mpr ⟨(⟨(q⁻¹ : ℚ), hQ _⟩ : O), Subtype.ext (by simp [hq])⟩
  exact (O.valuation_eq_one_iff _).mp hu

def subalgebraInProof_169 (hQ : ∀ q : ℚ, (q : M) ∈ O) : Subalgebra ℚ M :=
  { O.toSubring with algebraMap_mem' := fun q => by simpa using hQ q }

theorem aevalAevalMemSubalgebra (hQ : ∀ q : ℚ, (q : M) ∈ O) {u v : M} (hu : u ∈ O) (hvImpl : v ∈ O) (F : BinaryPolynomialImpl) :
    aevalAeval u v F ∈ O := by
  have h := aevalAevalEqRed (subalgebraInProof_169 O hQ).val (⟨u, hu⟩ : subalgebraInProof_169 O hQ) ⟨v, hvImpl⟩ F
  simp only [Subalgebra.coe_val] at h
  rw [← h]
  exact (aevalAeval (⟨u, hu⟩ : subalgebraInProof_169 O hQ) ⟨v, hvImpl⟩ F).2

theorem valuationLtOne_36 (hQ : ∀ q : ℚ, (q : M) ∈ O) {a b c : M} (ha : a ∈ O) (hb : b ∈ O) (hc : c ∈ O)
    (hab : O.valuation (a - b) < 1) (F : BinaryPolynomialImpl) :
    O.valuation (aevalAeval a c F - aevalAeval b c F) < 1 := by
  obtain ⟨k, hk⟩ : ((⟨a, ha⟩ : subalgebraInProof_169 O hQ) - ⟨b, hb⟩) ∣
      aevalAeval (⟨a, ha⟩ : subalgebraInProof_169 O hQ) ⟨c, hc⟩ F - aevalAeval ⟨b, hb⟩ ⟨c, hc⟩ F := by
    rw [← Bivariate.aevalAeval_swap (⟨c, hc⟩ : subalgebraInProof_169 O hQ) ⟨a, ha⟩ F,
      ← Bivariate.aevalAeval_swap (⟨c, hc⟩ : subalgebraInProof_169 O hQ) ⟨b, hb⟩ F, aevalAevalEqAeval,
      aevalAevalEqAeval]
    exact sub_dvd_eval_sub (⟨a, ha⟩ : subalgebraInProof_169 O hQ) ⟨b, hb⟩ _
  have h := congrArg (⇑(subalgebraInProof_169 O hQ).val) hk
  simp only [map_sub, map_mul, aevalAevalEqRed, Subalgebra.coe_val] at h
  rw [h, mul_comm]
  exact valuationLtOne_17 O k.2 hab

theorem intermediateFieldLtOne [IsAlgClosed M] (h : (algebraicClosure ℚ M)[X]) (hm : h.Monic) (w : M)
    (hw : O.valuation ((h.map (algebraMap (algebraicClosure ℚ M) M)).eval w) < 1) :
    ∃ b : M, IsAlgebraic ℚ b ∧ O.valuation (w - b) < 1 := by
  have : IsAlgClosed (algebraicClosure ℚ M) := IsAlgClosure.isAlgClosed ℚ
  rw [(IsAlgClosed.splits h).eq_prod_roots_of_monic hm, Polynomial.map_multiset_prod,
    eval_multiset_prod, Multiset.map_map, Multiset.map_map, map_multiset_prod,
    Multiset.map_map] at hw
  by_contra hNeInProof
  push Not at hNeInProof
  refine not_le.mpr hw (Multiset.one_le_prod_of_one_le fun t ht => ?_)
  obtain ⟨r, -, rfl⟩ := Multiset.mem_map.mp ht
  simpa using hNeInProof _ (mem_algebraicClosure_iff.mp r.2)

end Val

section Pos
variable (P : ComputableIrreducibleCondition M) (O : ValuationSubring M)

theorem aevalAevalInProof_9 : P.MvPolynomialIsHomogeneousCondition_10 O 0 :=
  ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, fun i => i.elim0, by simp⟩

theorem hcAppend {φ ψ : M} (h₁ : P.MvPolynomialIsHomogeneousCondition_10 O φ) (h₂ : P.MvPolynomialIsHomogeneousCondition_10 O ψ) :
    P.MvPolynomialIsHomogeneousCondition_10 O (φ + ψ) := by
  obtain ⟨n, c, u, v, hc, rfl⟩ := h₁
  obtain ⟨m, c', u', v', hc', rfl⟩ := h₂
  refine ⟨n + m, Fin.append c c', Fin.append u u', Fin.append v v', fun i => ?_, ?_⟩
  · exact Fin.addCases (fun i => by simpa using hc i) (fun i => by simpa using hc' i) i
  · simp [Fin.sum_univ_add]

theorem aevalAevalInProof_7 {c u v : M} (hc : O.valuation c < 1) :
    P.MvPolynomialIsHomogeneousCondition_10 O (c * (P.arithmeticEqMvPolynomial u v / (u * v))) :=
  ⟨1, fun _ => c, fun _ => u, fun _ => v, fun _ => hc, by simp⟩

theorem sumMembership_92 {ι : Type} (s : Finset ι) (f : ι → M) (h : ∀ i ∈ s, P.MvPolynomialIsHomogeneousCondition_10 O (f i)) :
    P.MvPolynomialIsHomogeneousCondition_10 O (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using aevalAevalInProof_9 P O
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact hcAppend P O (h a (by simp)) (ih fun i hi => h i (by simp [hi]))

end Pos

theorem evalEqRoots_2 [IsAlgClosed M] [DecidableEq M] {g a : M[X]} (hm : g.Monic)
    (hs : g.Separable)
    (ha : a.degree < g.natDegree) {y : M} (hy : g.eval y ≠ 0) :
    a.eval y / g.eval y = ∑ ρ ∈ g.roots.toFinset, a.eval ρ / (derivative g).eval ρ / (y - ρ) := by
  classical
  have hnd : g.roots.Nodup := nodup_roots hs
  have primeCondition_26 : Lagrange.nodal g.roots.toFinset id = g := by
    rw [Lagrange.nodal]
    conv_rhs =>
      rw [← prod_multiset_X_sub_C_of_monic_of_roots_card_eq hm IsAlgClosed.card_roots_eq_natDegree]
    rw [Finset.prod_eq_multiset_prod, Multiset.toFinset_val, hnd.dedup]
    rfl
  have hcard : g.roots.toFinset.card = g.natDegree := by
    rw [Multiset.toFinset_card_of_nodup hnd, IsAlgClosed.card_roots_eq_natDegree]
  have hSubmoduleEqBy : ∀ ρ ∈ g.roots.toFinset, y ≠ id ρ := by
    intro ρ hρ h
    apply hy
    rw [h]
    exact (mem_roots hm.ne_zero).mp (Multiset.mem_toFinset.mp hρ)
  have key := Lagrange.eval_interpolate_not_at_node (fun ρ => a.eval (id ρ)) hSubmoduleEqBy
  rw [← Lagrange.eq_interpolate (Set.injOn_id _) (by rwa [hcard]), primeCondition_26] at key
  rw [key, mul_div_cancel_left₀ _ hy]
  refine Finset.sum_congr rfl fun ρ hρ => ?_
  rw [Lagrange.nodalWeight_eq_eval_nodal_erase_inv,
    ← Lagrange.eval_nodal_derivative_eval_node_eq hρ, primeCondition_26]
  simp only [id]
  ring

theorem inlEqRange (hS : SubmoduleColIdentityCondition) : EndCondition := by
  classical
  intro M _ _ _ P O G A hG hsmImpl hadj hQ transcendentalAlgebraMap_9
  obtain ⟨hDual_36, hDual_37, hDual_38, hAevalNeAevalBind⟩ := P.dual
  set g : M[X] := G.map (aeval (R := ℚ) P.x).toRingHom with hg
  set a : M[X] := A.map (aeval (R := ℚ) P.x).toRingHom with ha
  have logHeightLeFinrank : ∀ (u : M) (F : BinaryPolynomialImpl),
      aevalAeval P.x u F = (F.map (aeval (R := ℚ) P.x).toRingHom).eval u :=
    fun u F => aevalAevalEqAeval _ _ _
  have hxt : ∀ w : ℚ[X], w ≠ 0 → aeval P.x w ≠ 0 := fun w hw h0 => by
    have h := derivWeierstrassPEqZero P.D₁ ⟨w, hw, h0⟩
    rw [hDual_36] at h
    exact one_ne_zero h
  have hgm : g.Monic := hG.map _
  obtain ⟨w, p, q, hw, hpq⟩ := hS G hG hsmImpl
  have hsep : g.Separable := by
    have h : p.map (aeval (R := ℚ) P.x).toRingHom * g + q.map (aeval (R := ℚ) P.x).toRingHom *
        derivative g = C (aeval P.x w) := by
      have h0 := congrArg (Polynomial.map (aeval (R := ℚ) P.x).toRingHom) hpq
      rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C,
        ← derivative_map,
        ← hg] at h0
      exact h0
    refine ⟨C (aeval P.x w)⁻¹ * p.map (aeval (R := ℚ) P.x).toRingHom,
      C (aeval P.x w)⁻¹ * q.map (aeval (R := ℚ) P.x).toRingHom, ?_⟩
    rw [mul_assoc, mul_assoc, ← mul_add, h, ← C_mul, inv_mul_cancel₀ (hxt w hw), C_1]
  have differentiableAtInProof_33 : ∀ ρ : M, aevalAeval P.x ρ (derivative G) = (derivative g).eval ρ := fun ρ => by
    rw [logHeightLeFinrank, hg, derivative_map]
  have oneLeExpExp : ∀ ρ : M, g.eval ρ = 0 → aevalAeval P.x ρ G = 0 ∧ (derivative g).eval ρ ≠ 0 ∧
      P.D₂ ρ = 0 ∧ aevalAeval P.x ρ (diagonalEqSubmoduleZMod G) + (derivative g).eval ρ * P.D₁ ρ = 0 := by
    intro ρ hρ
    have hG0Impl : aevalAeval P.x ρ G = 0 := (logHeightLeFinrank ρ G).trans hρ
    have hd : (derivative g).eval ρ ≠ 0 := by
      simpa using hsep.aeval_derivative_ne_zero (x := ρ) (by simpa using hρ)
    have h1 := aevalAevalIdentity_19 P.D₁ P.x ρ G
    have h2 := aevalAevalIdentity_19 P.D₂ P.x ρ G
    rw [hG0Impl, map_zero, hDual_36, mul_one, differentiableAtInProof_33] at h1
    rw [hG0Impl, map_zero, hDual_38, mul_zero, zero_add, differentiableAtInProof_33] at h2
    exact ⟨hG0Impl, hd, (mul_eq_zero.mp h2.symm).resolve_left hd, h1.symm⟩
  have hy : g.eval P.y ≠ 0 := fun h => by
    have h2 := (oneLeExpExp _ h).2.2.1
    rw [hAevalNeAevalBind] at h2
    exact one_ne_zero h2
  have hdegImpl : a.degree < g.natDegree := by
    rw [hG.natDegree_map]
    calc a.degree ≤ a.natDegree := degree_le_natDegree
      _ ≤ A.natDegree := by exact_mod_cast natDegree_map_le
      _ < G.natDegree := by exact_mod_cast hadj.1
  change P.MvPolynomialIsHomogeneousCondition_10 O (aevalAeval P.x P.y A / aevalAeval P.x P.y G)
  rw [logHeightLeFinrank, logHeightLeFinrank, ← ha, ← hg, evalEqRoots_2 hgm hsep hdegImpl hy]
  refine sumMembership_92 P O _ _ fun ρ hρ => ?_
  have kInProof : g.eval ρ = 0 := (mem_roots hgm.ne_zero).mp (Multiset.mem_toFinset.mp hρ)
  obtain ⟨hG0Impl, hd, hAevalAeval_20, himp⟩ := oneLeExpExp ρ kInProof
  have hSubmoduleEqBy : P.y - ρ ≠ 0 := fun h => by
    rw [sub_eq_zero.mp h, hAevalAeval_20] at hAevalNeAevalBind
    exact zero_ne_one hAevalNeAevalBind
  have hMulEqMulNonneg_3 : aevalAeval P.x ρ A = a.eval ρ := by rw [logHeightLeFinrank, ha]
  by_cases hx : P.x ∉ O
  · have hx0 : P.x ≠ 0 := fun h => hx (h ▸ O.zero_mem)
    have hc := hadj.2 M O P.x ρ hQ hx hG0Impl
    rw [hMulEqMulNonneg_3, differentiableAtInProof_33] at hc
    have hj : P.arithmeticEqMvPolynomial P.x (P.y - ρ) = 1 := by simp [ComputableIrreducibleCondition.arithmeticEqMvPolynomial, hDual_36, hDual_38, hAevalNeAevalBind, hAevalAeval_20]
    convert aevalAevalInProof_7 P O hc using 1
    rw [hj]
    field_simp
  push Not at hx
  have aevalEqEvalEval : ∀ c : ℚ[X], aeval P.x c ∈ O := fun c => by
    simpa using aevalAevalMemSubalgebra O hQ hx hx (C c)
  obtain ⟨n, hn, submoduleZMod_125⟩ : ∃ n : ℚ[X], n ≠ 0 ∧ O.valuation (aeval P.x n) ≠ 1 := by
    simpa [LeadInlCarrier] using transcendentalAlgebraMap_9
  have hlt : O.valuation (aeval P.x n) < 1 :=
    lt_of_le_of_ne ((O.valuation_le_one_iff _).mpr (aevalEqEvalEval n)) submoduleZMod_125
  obtain ⟨α, hα, hIdealIdentity_14⟩ := intermediateFieldLtOne O
    ((n * C n.leadingCoeff⁻¹).map (algebraMap ℚ (algebraicClosure ℚ M)))
    ((monic_mul_leadingCoeff_inv hn).map _) P.x (by
      rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq, eval_map_algebraMap, map_mul, aeval_C,
        map_mul, show algebraMap ℚ M n.leadingCoeff⁻¹ = ((n.leadingCoeff⁻¹ : ℚ) : M) by simp,
        valuationEqOne_61 O hQ (inv_ne_zero (leadingCoeff_ne_zero.mpr hn)), mul_one]
      exact hlt)
  have hMemLpEqMemLpIndicatorIffRestrict : α ∈ O := by
    have h : P.x - α ∈ O := (O.valuation_le_one_iff _).mp hIdealIdentity_14.le
    simpa using O.sub_mem hx h
  have hAbsurdIdentity : ρ ∈ O :=
    oMembership_5 hgm (fun k => by simpa [hg, coeff_map] using aevalEqEvalEval (G.coeff k)) kInProof
  obtain ⟨β, hβ, hAlgebraMapIdentity_141⟩ := intermediateFieldLtOne O
    (G.map (aeval (R := ℚ) (⟨α, mem_algebraicClosure_iff.mpr hα⟩ : algebraicClosure ℚ M)).toRingHom)
    (hG.map _) ρ (by
      have e : (G.map (aeval (R := ℚ) (⟨α, mem_algebraicClosure_iff.mpr hα⟩ :
          algebraicClosure ℚ M)).toRingHom).map (algebraMap (algebraicClosure ℚ M) M) =
          G.map (aeval (R := ℚ) α).toRingHom := by
        rw [Polynomial.map_map]
        congr 1
        refine RingHom.ext fun c => ?_
        simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        rw [← aeval_algebraMap_apply]
        rfl
      rw [e, ← aevalAevalEqAeval, ← sub_zero (aevalAeval α ρ G), ← hG0Impl]
      exact valuationLtOne_36 O hQ hMemLpEqMemLpIndicatorIffRestrict hx hAbsurdIdentity (by rw [← Valuation.map_neg, neg_sub]; exact hIdealIdentity_14) G)
  obtain ⟨p', q', r', hsmImpl_2⟩ := hsmImpl
  have hk := congrArg (aevalAeval P.x ρ) hsmImpl_2
  simp only [map_add, map_mul, map_one, hG0Impl, mul_zero, add_zero, differentiableAtInProof_33] at hk
  have key : (derivative g).eval ρ * (aevalAeval P.x ρ q' - aevalAeval P.x ρ p' * P.D₁ ρ) = 1 := by
    linear_combination hk - aevalAeval P.x ρ p' * himp
  have e1 : P.arithmeticEqMvPolynomial (P.x - α) (P.y - ρ) = 1 := by
    simp [ComputableIrreducibleCondition.arithmeticEqMvPolynomial, hDual_36, hDual_38, hAevalNeAevalBind, hAevalAeval_20, derivWeierstrassPEqZero P.D₁ hα, derivWeierstrassPEqZero P.D₂ hα]
  have e2 : P.arithmeticEqMvPolynomial (ρ - β) (P.y - ρ) = P.D₁ ρ := by
    simp [ComputableIrreducibleCondition.arithmeticEqMvPolynomial, hDual_37, hAevalNeAevalBind, hAevalAeval_20, derivWeierstrassPEqZero P.D₁ hβ, derivWeierstrassPEqZero P.D₂ hβ]
  have hSubDistinct_3 : P.x - α ≠ 0 := fun h => by
    have h1 := derivWeierstrassPEqZero P.D₁ (show IsAlgebraic ℚ P.x from (sub_eq_zero.mp h) ▸ hα)
    rw [hDual_36] at h1
    exact one_ne_zero h1
  have hsplit : a.eval ρ / (derivative g).eval ρ / (P.y - ρ) =
      a.eval ρ * aevalAeval P.x ρ q' * (P.x - α) *
          (P.arithmeticEqMvPolynomial (P.x - α) (P.y - ρ) / ((P.x - α) * (P.y - ρ))) +
        -(a.eval ρ * aevalAeval P.x ρ p' * (ρ - β)) *
          (P.arithmeticEqMvPolynomial (ρ - β) (P.y - ρ) / ((ρ - β) * (P.y - ρ))) := by
    have hinv : a.eval ρ / (derivative g).eval ρ =
        a.eval ρ * (aevalAeval P.x ρ q' - aevalAeval P.x ρ p' * P.D₁ ρ) := by
      rw [div_eq_iff hd]
      linear_combination (-(a.eval ρ)) * key
    rw [hinv, e1, e2]
    by_cases hSubEqZero : ρ - β = 0
    · have hD : P.D₁ ρ = 0 := by rw [sub_eq_zero.mp hSubEqZero]; exact derivWeierstrassPEqZero P.D₁ hβ
      rw [hSubEqZero, hD]
      field_simp
      ring
    · field_simp
      ring
  rw [hsplit]
  have haO : a.eval ρ ∈ O := hMulEqMulNonneg_3 ▸ aevalAevalMemSubalgebra O hQ hx hAbsurdIdentity A
  refine hcAppend P O (aevalAevalInProof_7 P O ?_) (aevalAevalInProof_7 P O ?_)
  · exact valuationLtOne_17 O (mul_mem haO (aevalAevalMemSubalgebra O hQ hx hAbsurdIdentity q')) hIdealIdentity_14
  · rw [Valuation.map_neg]
    exact valuationLtOne_17 O (mul_mem haO (aevalAevalMemSubalgebra O hQ hx hAbsurdIdentity p')) hAlgebraMapIdentity_141

end EndConditionCondition

theorem indicatorIdentity_7 : EndConditionCondition := EndConditionCondition.inlEqRange

end Arithmetic.Deduction.RationalValues
