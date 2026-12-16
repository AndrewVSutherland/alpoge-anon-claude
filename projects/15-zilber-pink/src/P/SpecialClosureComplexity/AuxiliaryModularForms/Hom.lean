import P.SpecialClosureComplexity.AuxiliaryModularForms.MemSubtypeFinSigmaFinEquiv
import P.SpecialClosureComplexity.AuxiliaryModularForms.AddSubmonoidHomC
import P.SpecialClosureComplexity.AuxiliaryModularForms.QuotientGroupOutEq
import P.SpecialClosureComplexity.AlgebraicDependenceBounds.AutIsUnitIffAnd

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.AuxiliaryModularForms.A
open MvPolynomial
attribute [local instance] MvPolynomial.algebraMvPolynomial

theorem aevalEqU (aut : SiegelModularVarieties.F.SubfieldCountableCondition) {c : ℂ} (h : ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ subringInProof_41, σ a = a) → σ c = c) : c ∈ subringInProof_41 := by_contra fun n => by
  haveI : Countable subringInProof_41 := W.MonicScaleRootsIffCoeffScaleRootsTheory.countableAlgebraicNumbers
  haveI := W.MonicScaleRootsIffCoeffScaleRootsTheory.countablePolynomial subringInProof_41
  have k : ∀ c ∉ subringInProof_41, Function.Injective (Polynomial.aeval c : Polynomial subringInProof_41 →ₐ[subringInProof_41] ℂ).toRingHom := fun c n =>
    transcendental_iff_injective.1 fun a => n (subringIffIsAlgebraic.2 ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).1 (a.restrictScalars ℤ)))
  obtain ⟨σ, e⟩ := W.MonicScaleRootsIffCoeffScaleRootsTheory.rankIdentity aut _ _ (k c n) (k (c + 1) fun m => n ((add_mem_cancel_right (one_mem _)).1 m))
  exact one_ne_zero (left_eq_add.1 ((h σ fun a m => show σ (algebraMap subringInProof_41 ℂ ⟨a, m⟩) = algebraMap subringInProof_41 ℂ ⟨a, m⟩ by
    simpa using e (.C ⟨a, m⟩)).symm.trans (by simpa using e .X)))
section
variable {σ R : Type} [Fintype σ] [CommRing R] [Algebra ℂ R] {V : ℕ → Submodule ℂ R} {x : σ → R} {δ : σ → Derivation ℂ R R}
  {𝔇 : MvPolynomial σ ℂ} {d q : ℕ} (h : recInl V x δ 𝔇 d)
include h
theorem coeffEqSupport (i₀ : σ) {G : σ → R} (m : ∀ i, G i ∈ V q) (e : ∀ j, G i₀ * x j ^ q = G j * x i₀ ^ q) : ∃ c : ℂ, G i₀ = c • x i₀ ^ q := by
  haveI := h.dom.1
  have x0 : ∀ i, algebraMap R (FractionRing R) (x i) ^ q ≠ 0 := fun i => pow_ne_zero _
    ((map_ne_zero_iff _ (IsFractionRing.injective R _)).2 ((pEqZero h).ne_zero i))
  have i : IsIntegral ℂ (algebraMap R (FractionRing R) (G i₀) / algebraMap R _ (x i₀) ^ q) := by_contra fun n => by
    obtain ⟨O, o, n⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn (R := (integralClosure ℂ _).toSubring) n
    obtain ⟨v, hvImpl⟩ : ∃ v : Valuation R O.ValueGroup, ∀ r, O.valuation (algebraMap R _ r) = v r := ⟨O.valuation.comap _, fun _ => rfl⟩
    obtain ⟨j, -, hj⟩ := Finset.univ.exists_max_image (fun i => v (x i)) ⟨i₀, Finset.mem_univ _⟩
    rw [(div_eq_div_iff (x0 i₀) (x0 j)).2 (by simpa only [map_mul, map_pow] using congrArg (algebraMap R (FractionRing R)) (e j)),
      ← O.valuation_le_one_iff, map_div₀, map_pow, hvImpl, hvImpl] at n
    have lt : v (x j) ^ q < v (G j) := lt_of_not_ge fun l => n (div_le_one_of_le₀ l zero_le)
    have t0 := zero_le.trans_lt lt
    have finsuppAntidiagIffDegree : ∀ μ, v (aeval x (monomial μ (1 : ℂ))) ≤ v (x j) ^ μ.degree := fun μ => by
      induction μ using Finsupp.induction_linear with
      | zero => simp
      | add a b ha hb => rw [map_add, ← one_mul (1 : ℂ), ← monomial_mul, map_mul, map_mul, pow_add]; exact mul_le_mul' ha hb
      | single i n =>
        rw [← X_pow_eq_monomial, map_pow, aeval_X, Finsupp.degree_single, map_pow]
        exact pow_le_pow_left' (hj i (Finset.mem_univ _)) n
    obtain ⟨P, p1, p2⟩ := h.dom.2 (G j)
    rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, p1.coeff_natDegree, map_one, one_mul, Finset.sum_range] at p2
    refine (map_pow v (G j) P.natDegree).not_lt (AddSubmonoid.closure_induction (motive := fun r _ => v r < v (G j) ^ P.natDegree) ?_
      (v.map_zero.trans_lt (pow_pos t0 _)) (fun _ _ _ _ => v.map_add_lt) (propGramCard h ⊤ (φ := fun i : Fin P.natDegree => G j ^ i.1)
        (fun i => powMemMul_8 h (m j) i) (powMemMul_8 h (m j) _) (fun i => -P.coeff i) (by
          simp only [map_neg, neg_mul, Finset.sum_neg_distrib]; exact neg_eq_of_add_eq_zero_right p2)))
    rintro _ ⟨c, -, _, ⟨i, μ, e, rfl⟩, rfl⟩
    obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_lt i.2
    replace e : μ.degree + i * q = (i + l + 1) * q := e.trans (congrArg (· * q) hl)
    rw [Algebra.smul_def, map_mul, map_mul, map_pow]
    generalize i.1 = a at e hl
    refine (mul_le_of_le_one_left' ((hvImpl _).ge.trans ((O.valuation_le_one_iff _).2 (o isIntegral_algebraMap)))).trans_lt ?_
    rw [hl, add_assoc, add_comm, pow_add]
    exact mul_lt_mul_of_pos_right ((finsuppAntidiagIffDegree μ).trans_lt (by
      rw [show μ.degree = q * (l + 1) by linarith, pow_mul]; exact pow_lt_pow_left₀ lt zero_le l.succ_ne_zero)) (pow_pos t0 _)
  obtain ⟨c, e⟩ := minpoly.mem_range_of_degree_eq_one ℂ _ (IsAlgClosed.degree_eq_one_of_irreducible ℂ (minpoly.irreducible i))
  exact ⟨c, IsFractionRing.injective R (FractionRing R) (by
    rw [Algebra.smul_def, map_mul, map_pow, ← IsScalarTower.algebraMap_apply, e, div_mul_cancel₀ _ (x0 i₀)])⟩
theorem submoduleMemSubring (aut : SiegelModularVarieties.F.SubfieldCountableCondition) {I : Type} (t : I → R) (H : ∀ τ : ℂ ≃+* ℂ, (∀ a ∈ subringInProof_41, τ a = a) → ∃ χ : ℂ, χ ≠ 0 ∧ ∀ i
    (P : Polynomial (MvPolynomial σ ℂ)), P.eval₂ (aeval x).toRingHom (t i) = 0 →
      (P.map (map τ.toRingHom)).eval₂ (aeval x).toRingHom (χ • t i) = 0) : ∃ ρ : ℂ, ρ ≠ 0 ∧ ∀ i, ValuationSubringValuationCondition x subringInProof_41 (ρ • t i) :=
  isDedekindDomainNeIsIntegral h subringInProof_41 fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ e e₀ => by
  have I := fun r : R => Algebra.IsIntegral.isIntegral (R := MvPolynomial σ ℂ) r
  have smImpl : ∀ (c : ℂ) (r : R), (C c : MvPolynomial σ ℂ) • r = c • r := fun c r => by simp [Algebra.smul_def, e]
  have mp : ∀ c ≠ 0, ∀ r : R, minpoly (MvPolynomial σ ℂ) (c • r) = (minpoly _ r).scaleRoots (C c) := fun c c0 r =>
    smImpl c r ▸ IsIntegrallyClosed.minpoly_smul (C_ne_zero.2 c0) (I r)
  rw [← e] at H
  choose! χ hYIdentity H using H
  have co : ∀ τ : ℂ ≃+* ℂ, (∀ a ∈ subringInProof_41, τ a = a) → ∀ i m μ, τ (((minpoly (MvPolynomial σ ℂ) (t i)).coeff m).coeff μ) =
      χ τ ^ ((minpoly (MvPolynomial σ ℂ) (t i)).natDegree - m) * ((minpoly (MvPolynomial σ ℂ) (t i)).coeff m).coeff μ :=
    fun τ a i m μ => by
    have := Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic (I _)) ((minpoly.monic (I _)).map _)
      (minpoly.isIntegrallyClosed_dvd (I _) (H τ a i _ (minpoly.aeval _ _)))
      (by rw [mp _ (hYIdentity τ a), Polynomial.natDegree_scaleRoots]; exact Polynomial.natDegree_map_le)
    rw [← coeff_C_mul, map_pow, mul_comm, ← Polynomial.coeff_scaleRoots, ← mp _ (hYIdentity τ a), ← this, Polynomial.coeff_map, coeff_map]
    rfl
  by_cases! z : ∀ i, t i = 0
  · exact ⟨1, one_ne_zero, fun i => by rw [z, smul_zero]; exact (padicAlgCl_2 x subringInProof_41).isIntegralElem_zero⟩
  obtain ⟨i₀, z⟩ := z
  obtain ⟨μ₀, c0⟩ := ne_zero_iff.1 fun o : (minpoly (MvPolynomial σ ℂ) (t i₀)).coeff 0 = 0 => z (by
    simpa using Polynomial.aeval_eq_zero_of_dvd_aeval_eq_zero (Polynomial.irreducible_X.dvd_symm (minpoly.irreducible (I _))
      (Polynomial.X_dvd_iff.2 o)) (minpoly.aeval _ (t i₀)))
  have n0 := minpoly.natDegree_pos (I (t i₀))
  obtain ⟨ρ, hρ⟩ := IsAlgClosed.exists_pow_nat_eq (((minpoly (MvPolynomial σ ℂ) (t i₀)).coeff 0).coeff μ₀)⁻¹ n0
  have ackBound_4 := ne_zero_pow n0.ne' (hρ.trans_ne (inv_ne_zero c0))
  refine ⟨ρ, ackBound_4, fun i => ?_⟩
  obtain ⟨Q, q1Impl, -, q2Impl⟩ := Polynomial.lifts_and_natDegree_eq_and_monic ((Polynomial.lifts_iff_coeff_lifts (f := map subringInProof_41.subtype) _).2
    fun m => mem_range_map_iff_coeffs_subset.2 fun c hc => ⟨⟨c, cMemSubring c (IsIntegral.of_pow n0 (isIntegral_algebraMap
      (x := (⟨c ^ (minpoly (MvPolynomial σ ℂ) (t i₀)).natDegree, aevalEqU aut fun τ a => by
        obtain ⟨μ, -, rfl⟩ := mem_coeffs_iff.1 hc
        have := congrArg τ hρ
        rw [map_inv₀, co τ a, Nat.sub_zero, mul_inv, ← hρ, map_pow, eq_inv_mul_iff_mul_eq₀ (pow_ne_zero _ (hYIdentity τ a)), ← mul_pow] at this
        rw [mp ρ ackBound_4, Polynomial.coeff_scaleRoots, mul_comm, ← map_pow C, coeff_C_mul, map_pow, map_mul, co τ a, map_pow,
          ← mul_assoc, ← mul_pow, mul_comm (τ ρ), mul_pow, pow_right_comm, this, pow_right_comm, mul_pow]⟩ : subringInProof_41))))⟩, rfl⟩)
    (minpoly.monic (I (ρ • t i)))
  exact ⟨Q, q2Impl, by rw [aevalIdentity_213, ← Polynomial.eval₂_map, q1Impl, ← e]; exact minpoly.aeval _ _⟩
end
theorem evalIdentity_146 {κ : Type} (τ : ℂ ≃+* ℂ) {P : MvPolynomial κ ℂ} {j : ℕ} (h : P.IsHomogeneous j) {u v : κ → ℂ} {a : ℂ}
    (e : τ ∘ u = a • v) : τ (eval u P) = a ^ j * eval v (map τ.toRingHom P) := by
  rw [show τ (eval u P) = _ from map_eval τ.toRingHom u P, show τ.toRingHom ∘ u = _ from e]
  exact W.NsmulLeNsmulLeftAddNsmulTheory.evalIdentity_28 (RingHom.id ℂ) (h.map _) a v
theorem bkImpl {κ : Type} (τ : ℂ ≃+* ℂ) {u v : κ → ℂ} (h : SiegelModularVarieties.IdealIndRenameBindData (fun i => τ.symm (v i)) u) : ∃ a : ℂ, a ≠ 0 ∧ τ ∘ u = a • v :=
  h.elim fun a e => ⟨τ a, (_root_.map_ne_zero τ).2 e.1, funext fun i => by simp [e.2]⟩
open SpecialClosureComplexity.BallDifferentiableOnCondition Z.subringInProof
section
variable {D : Dt} {Γ : Subgroup (memPts D.n)} {M w : ℕ}
theorem hom (autInProof_2 : IsDomainSubmoduleCondition) : ∀ Γ ≤ D.subMembership 3, ∀ k, ∀ r ∈ submoduleInProof_9 M w Γ k, ∀ (y : D.X) t, mvPolynomialGerm y t r = t ^ k * mvPolynomialGerm y 1 r :=
  fun Γ l k r m y t => (congrFun (((autInProof_2 D M w).2.2.2.2 Γ l k r).1 m).2 (y, t)).trans (congrArg _ (difPosCastEq y.2 r))
theorem inlEqOne (cn : AutomorphicForms.BasisAevalIdentityCondition) (addBound_2 : MonodromyFramework.BasisDifferentiableCondition) (autInProof_2 : IsDomainSubmoduleCondition) (lv : SpecialClosureComplexity.MatrixZModCondition D Γ M) : ∃ (I : Type) (_ : Fintype I)
    (ε : I → D.X → ℂ → subringPadicAlgCl D M w →ₐ[ℂ] ℂ), (∀ Γ' ≤ D.subMembership 3, Γ ≤ Γ' → ∀ k, ∀ r ∈ submoduleInProof_9 M w Γ' k, ∀ i y t, ε i y t r = mvPolynomialGerm y t r) ∧
      (∃ i, ∀ k, ∀ r ∈ submoduleInProof_9 M w (D.subMembership M) k, ∀ y t, ε i y t r = mvPolynomialGerm y t r) ∧ ∀ k, ∀ u ∈ submoduleInProof_9 M w (D.subMembership M) k,
        (∃ u' ∈ submoduleInProof_9 M w Γ k, ∀ y t, mvPolynomialGerm y t u' = ∑ i, ε i y t u) ∧ ∀ i, ∃ v : subringPadicAlgCl D M w, ∀ y t, mvPolynomialGerm y t v = ε i y t u := by
  obtain ⟨c, -⟩ := addBound_2 D
  have expLeNorm := lv.2.2.1.trans lv.2.2.2
  have isHomogeneousIdentity := fun Γ l k r => ((autInProof_2 D M w).2.2.2.2 Γ l k r).1
  obtain ⟨I, _, γ, gcdInProof_2, gcdInProof_3, hzInProof_3⟩ := effectiveFaltingsIffRoot lv.1 (le_refl (D.subMembership M)) lv.2.2.2
  obtain ⟨ε, hε⟩ : ∃ ε : I → D.X → ℂ → subringPadicAlgCl D M w →ₐ[ℂ] ℂ, ∀ Γ ≤ D.subMembership 3, ∀ k, ∀ r ∈ submoduleInProof_9 M w Γ k, ∀ i y t,
      ε i y t r = t ^ k * GaloisActionOnPoints.idealInProof D (L.idealIdentity ℝ (γ i)) (w * k) (instMulIdentityCard r) y :=
    ⟨fun i y t => mvPolynomialGerm ⟨_, addSubgroupMembership (lv.2.2.2 (gcdInProof_2 i)) y.2⟩ (t / D.castGt ((L.idealIdentity ℝ (γ i)).map Complex.ofReal) y ^ w), fun Γ l k r m i y t => by
      rw [hom autInProof_2 Γ l k r m, ← difPosCastEq, div_pow, ← pow_mul, div_mul_eq_mul_div, mul_div_assoc]; rfl⟩
  have lieLeNorm : ∀ Γ' ≤ D.subMembership 3, ∀ i, γ i ∈ Γ' → ∀ k, ∀ r ∈ submoduleInProof_9 M w Γ' k, ∀ y t, ε i y t r = mvPolynomialGerm y t r := fun Γ' l i l' k r m y t => by
    rw [hε _ l k r m, hom autInProof_2 _ l k r m, ← difPosCastEq y.2]
    refine congrArg _ ((div_eq_iff (pow_ne_zero _ (GaloisActionOnPoints.K.castGtDistinct cn (GaloisActionOnPoints.K.idealIdentity_7 cn (l l')) y.2).1)).2
      (((isHomogeneousIdentity _ l k r m).1.2 _ l' y y.2).trans ((mul_comm _ _).trans ?_)))
    exact congrArg (fun A => _ * D.castGt A y ^ _) (Matrix.ext fun _ _ => (Complex.ofReal_intCast _).symm)
  refine ⟨I, inferInstance, ε, fun Γ' l l' k r m i => lieLeNorm Γ' l i (l' (gcdInProof_2 i)) k r m, (gcdInProof_3 1 (one_mem _)).imp fun i a =>
    lieLeNorm _ expLeNorm i (inv_mem_iff.1 (one_mul (γ i)⁻¹ ▸ a)), fun k u m => ⟨(mk lv (trace cn c lv.2.2.2 gcdInProof_2 gcdInProof_3 hzInProof_3 (isHomogeneousIdentity _ expLeNorm _ u m).1)).imp
      fun u' a => ⟨a.1, fun y t => ?_⟩, fun i => (mk ⟨lv.1, lv.2.1, le_rfl, expLeNorm⟩ (idealMemSubMembership cn c (lv.2.2.2 (gcdInProof_2 i))
        (isHomogeneousIdentity _ expLeNorm _ u m).1)).imp fun v a y t => by rw [hom autInProof_2 _ expLeNorm _ _ a.1, a.2, hε _ expLeNorm _ u m]⟩⟩
  simp only [hom autInProof_2 _ lv.2.2.2 _ _ a.1 y t, a.2, hε _ expLeNorm _ u m, Finset.mul_sum]
end

set_option maxHeartbeats 800000 in
theorem isUnitGtElim {S : EvenAevalIdentityValuationData} (aut : SiegelModularVarieties.F.SubfieldCountableCondition) (cn : AutomorphicForms.BasisAevalIdentityCondition) (addBound_2 : MonodromyFramework.BasisDifferentiableCondition) (autInProof_2 : IsDomainSubmoduleCondition) (singleIdentity_5 : UniformBoundsSubringCondition S) : SubmoduleAdjoinCondition S := fun n =>
  ⟨0, fun D Γ M w Ξ Y s 𝔇 β h x _ _ ch dl _ => by
  obtain ⟨lv, valueEqZero_22⟩ := ch.subMembership
  have expLeNorm := lv.2.2.1.trans lv.2.2.2
  have finrankIdentity_2 : ∀ Γ, SpecialClosureComplexity.MatrixZModCondition D Γ M → ∃ δ, recInl (submoduleInProof_9 M w Γ) x δ 𝔇 (𝔇.totalDegree - 1) := fun Γ l => by
    obtain ⟨x', δ, a, b⟩ := singleIdentity_5 D Γ M w Ξ Y s 𝔇 β h ⟨ch.emb, ch.analyticAtLeTrans, l, valueEqZero_22⟩
    exact ⟨δ, (funext fun i => Subtype.ext ((a i).1.trans (dl i).1.symm) : x' = x) ▸ b⟩
  have valueEqZero_22 : SpecialClosureComplexity.MatrixZModCondition D (D.subMembership M) M := ⟨lv.1, lv.2.1, le_rfl, expLeNorm⟩
  obtain ⟨⟨δ, hLeTransIdentity_32⟩, _, addBound⟩ := And.intro (finrankIdentity_2 _ valueEqZero_22) (finrankIdentity_2 _ ⟨lv.1, lv.2.1, expLeNorm, le_rfl⟩)
  haveI := hLeTransIdentity_32.dom.1
  letI := (padicAlgCl_2 x subringInProof_41).toAlgebra
  have isHomogeneousIdentity := fun Γ l k r => ((autInProof_2 D M w).2.2.2.2 Γ l k r).1
  have hom := hom (D := D) (M := M) (w := w) autInProof_2
  have ext : ∀ {a b : subringPadicAlgCl D M w}, (∀ y t, mvPolynomialGerm y t a = mvPolynomialGerm y t b) → a = b := fun e => Subtype.ext (funext fun p => e p.1 p.2)
  have ex : ∀ (y : D.X) t, mvPolynomialGerm y t ∘ x = t • s y := fun y t => funext fun i => (congrFun (dl i).1 _).trans (by simp [hat])
  obtain ⟨ρ, _, z, -, -, ⟨finsuppStrictBound, -, e, P, hP, ⟨y₀, m₀, i₀, n₀⟩, par⟩, ⟨A, -, hA⟩, -⟩ := ch.emb
  generalize S.C D = C at *
  obtain ⟨⟨-, ⟨q, q0, wt⟩, -⟩, elimInProof_8⟩ := C.base M lv.1 lv.2.1
  obtain ⟨⟨-, ⟨q', -, maxAbsoluteValue⟩, -⟩, a3⟩ := C.base 3 three_pos dvd_rfl
  have hMvPolynomialIsHomogeneous : ∀ j (Q : MvPolynomial _ ℂ), Q.IsHomogeneous (w * j) → ∃ r ∈ submoduleInProof_9 M w (D.subMembership M) (q * j), ∀ (y : D.X) t,
      mvPolynomialGerm y t r = t ^ (q * j) * eval (C.θ M y) Q := fun j Q a => (mk valueEqZero_22 (f := fun y => eval (C.θ M y) Q)
    (mul_left_comm q w j ▸ (wt _ _).2 ⟨Q, a, fun _ _ => rfl⟩)).imp fun r b => ⟨b.1, fun y t => by rw [hom _ expLeNorm _ r b.1, b.2]⟩
  have hSubmoduleMembership_3 : ∀ j, ∀ r ∈ submoduleInProof_9 M w (D.subMembership M) (q * j), ∃ Q : MvPolynomial _ ℂ, Q.IsHomogeneous (w * j) ∧ ∀ y : D.X,
      mvPolynomialGerm y 1 r = eval (C.θ M y) Q := fun j r a => ((wt _ _).1 (mul_left_comm w q j ▸ (isHomogeneousIdentity _ expLeNorm _ r a).1)).imp fun Q b =>
    ⟨b.1, fun y => (difPosCastEq y.2 r).symm.trans (b.2 y y.2)⟩
  obtain ⟨g, idealIdentity, hg⟩ := mk (k := q' * e) ⟨lv.1, lv.2.1, expLeNorm, le_rfl⟩ (f := fun y => eval (C.θ 3 y) (P i₀ ^ w))
    ((by ring : q' * (e * w) = w * (q' * e)) ▸ (maxAbsoluteValue _ _).2 ⟨_, (hP i₀).1.pow w, fun _ _ => rfl⟩)
  have g0Impl : g * x 0 ≠ 0 := mul_ne_zero (fun o => pow_ne_zero w n₀ (by rw [← map_pow, ← hg ⟨y₀, m₀⟩, o, map_zero]))
    ((pEqZero hLeTransIdentity_32).ne_zero 0)
  have totalDegreeIffEval : ∀ r : subringPadicAlgCl D M w, (∀ y : D.X, eval (C.θ 3 y) (P i₀) ≠ 0 → s y 0 ≠ 0 → ∀ t, mvPolynomialGerm y t r = 0) → r = 0 := fun r a => by
    have k : ∀ t, ∀ y : D.X, mvPolynomialGerm y 1 (g * x 0) * mvPolynomialGerm y t r = 0 := fun t y => mul_eq_zero.2 (or_iff_not_imp_left.2 fun o => by
      rw [map_mul, hg, map_pow, mul_eq_zero, not_or] at o
      exact a y (ne_zero_pow finsuppStrictBound.ne' o.1) (congrFun (castInProof_7 dl y) 0 ▸ o.2) t)
    exact (mul_eq_zero.1 (ext fun y t => by
      rw [map_mul, hom _ le_rfl _ _ (addBound.grImpl.2.2 _ _ _ idealIdentity _ (addBound.grImpl.2.1 0)), mul_assoc, k, mul_zero, map_zero])).resolve_left g0Impl
  choose t t1 t2 using fun i => hMvPolynomialIsHomogeneous 1 (X i ^ w) (mul_comm 1 w ▸ (isHomogeneous_X ℂ i).pow w)
  obtain ⟨ρ, ackBound_4, it⟩ := submoduleMemSubring hLeTransIdentity_32 aut t fun τ a => by
    have fx : ∀ c, IsAlgebraic ℚ c → τ.symm c = c := fun c m => τ.symm_apply_eq.2 (a c (subringIffIsAlgebraic.2 m)).symm
    have key : ∀ y' : D.X, eval (C.θ 3 y') (P i₀) ≠ 0 → ∃ (y : D.X) (a b : ℂ), a ≠ 0 ∧ b ≠ 0 ∧ τ ∘ C.θ M y = a • C.θ M y' ∧
        τ ∘ s y = b • s y' := fun y' n => by
      obtain ⟨y, u, m, c⟩ := (C.ex M _ lv.1 lv.2.1 (fx _ elimInProof_8)).1 y' y'.2
      obtain ⟨-, hy, p⟩ := (C.ex M _ lv.1 lv.2.1 (fx _ elimInProof_8)).2 _ _ u m c
      obtain ⟨⟨a₁, n1, e1⟩, a₃, toNNRealSubmodule, e3Impl⟩ := And.intro (bkImpl τ p)
        (bkImpl τ ((C.ex 3 _ three_pos dvd_rfl (fx _ a3)).2 _ _ u m (C.wf _ _ _ _ m).2.2.1).2.2)
      obtain ⟨⟨l, hl⟩, l', hl'⟩ := And.intro (par y hy) (par y' y'.2)
      have k : ∀ i, τ l * τ (z y i) = a₃ ^ e * (l' * z y' i) := fun i => by
        have := evalIdentity_146 τ (hP i).1 e3Impl
        rwa [show map τ.toRingHom (P i) = P i from MvPolynomial.ext _ _ fun μ => (coeff_map _ _ _).trans
          (a _ (subringIffIsAlgebraic.2 ((hP i).2 μ))), congrFun hl i, congrFun hl' i, Pi.smul_apply, smul_eq_mul, map_mul] at this
      replace n : l' * z y' i₀ ≠ 0 := (congrFun hl' i₀).symm.trans_ne n
      have analyticAtInProof := left_ne_zero_of_mul ((k i₀).trans_ne (mul_ne_zero (pow_ne_zero _ toNNRealSubmodule) n))
      refine ⟨⟨y, hy⟩, a₁, (τ l)⁻¹ * (a₃ ^ e * l'), n1, mul_ne_zero (inv_ne_zero analyticAtInProof) (mul_ne_zero (pow_ne_zero _ toNNRealSubmodule)
        (left_ne_zero_of_mul n)), e1, funext fun i => ?_⟩
      simp only [hA, Function.comp, Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul, map_intCast, Pi.smul_apply,
        smul_eq_mul, Finset.mul_sum, (eq_inv_mul_iff_mul_eq₀ analyticAtInProof).2 (k _)]
      exact Finset.sum_congr rfl fun _ _ => by ring
    choose Q q1Impl q2Impl using fun i => hSubmoduleMembership_3 1 _ (powMemMul_8 hLeTransIdentity_32 (hLeTransIdentity_32.grImpl.2.1 i) q)
    choose G g1 g2 using fun i => hMvPolynomialIsHomogeneous 1 _ ((q1Impl i).map τ.toRingHom)
    choose! y a b a0 b0Impl singleIdentity evalIdentity using key
    simp only [mul_one] at q1Impl g1 g2 t2
    have xs : ∀ (y : D.X) t i, mvPolynomialGerm y t (x i) = t * s y i := fun y t => congrFun (ex y t)
    have k : ∀ y' : D.X, eval (C.θ 3 y') (P i₀) ≠ 0 → ∀ t i, mvPolynomialGerm y' t (G i) = (b y' ^ q / a y' ^ w) * mvPolynomialGerm y' t (x i) ^ q :=
      fun y' n t i => by
      have := evalIdentity_146 τ (q1Impl i) (singleIdentity y' n)
      rw [← q2Impl, map_pow, xs, one_mul, map_pow, show τ _ = b y' * s y' i from congrFun (evalIdentity y' n) i] at this
      rw [g2, xs, div_mul_eq_mul_div, eq_div_iff (pow_ne_zero _ (a0 y' n))]
      linear_combination (exp := 1) -t ^ q * this
    obtain ⟨c, hc⟩ := coeffEqSupport hLeTransIdentity_32 0 g1 fun j => sub_eq_zero.1 (totalDegreeIffEval _ fun y' n _ t => by
      simp only [map_sub, map_mul, map_pow, k y' n]; ring)
    replace hc : ∀ y' : D.X, eval (C.θ 3 y') (P i₀) ≠ 0 → s y' 0 ≠ 0 → c = b y' ^ q / a y' ^ w := fun y' n n' =>
      mul_right_cancel₀ (pow_ne_zero q n') (by simpa [hc, xs] using k y' n 1 0)
    refine ⟨c⁻¹, inv_ne_zero fun o => one_ne_zero (totalDegreeIffEval 1 fun y' n n' _ => absurd ((hc y' n n').symm.trans o)
      (div_ne_zero (pow_ne_zero _ (b0Impl y' n)) (pow_ne_zero _ (a0 y' n)))), fun i R o => totalDegreeIffEval _ fun y' n n' l => ?_⟩
    have := congrArg (τ.toRingHom.comp (mvPolynomialGerm (y y') (τ.symm (l / b y'))).toRingHom) o
    rw [map_zero, Polynomial.hom_eval₂] at this
    refine (Polynomial.hom_eval₂ _ _ (mvPolynomialGerm y' l).toRingHom _).trans (.trans ?_ this)
    have := b0Impl y' n
    rw [Polynomial.eval₂_map]
    congr 1
    · refine ringHom_ext (fun c => by simp) fun j => ?_
      simp [xs, show τ _ = b y' * s y' j from congrFun (evalIdentity y' n) j]
      field_simp
    · simp [t2, hc y' n n', show τ _ = a y' * C.θ M y' i from congrFun (singleIdentity y' n) i, mul_pow, div_pow]
      ring
  refine ⟨q, q0, ?_⟩
  rintro _ ⟨j, rfl⟩ r m
  obtain ⟨I, _, ε, lieLeNorm, ⟨i₁, -⟩, epImpl⟩ := inlEqOne (w := w) cn addBound_2 autInProof_2 lv
  have tr : ∀ u ∈ submoduleInProof_9 M w (D.subMembership M) (q * j), ValuationSubringValuationCondition x subringInProof_41 u → ∃ u' ∈ submoduleInProof_9 M w Γ (q * j), ValuationSubringValuationCondition x subringInProof_41 u' ∧ ∀ y t, mvPolynomialGerm y t u' = ∑ i, ε i y t u :=
    fun u m ⟨R, r1, r2⟩ => by
    obtain ⟨⟨u', u1, primrecGtUnpair⟩, v⟩ := epImpl _ u m
    choose v v2 using v
    refine ⟨u', u1, (ext fun y t => by simp only [primrecGtUnpair, map_sum, v2] : ∑ i, v i = u') ▸ IsIntegral.sum _ fun i _ =>
      ⟨R, r1, ext fun y t => ?_⟩, primrecGtUnpair⟩
    have := congrArg (ε i y t).toRingHom r2
    rw [map_zero, Polynomial.hom_eval₂] at this
    refine (Polynomial.hom_eval₂ _ (padicAlgCl_2 x subringInProof_41) (mvPolynomialGerm y t).toRingHom _).trans (.trans ?_ (this.trans (map_zero _).symm))
    congr 1
    exacts [ringHom_ext (fun c => by simp [padicAlgCl_2]) fun l => by simp [padicAlgCl_2, lieLeNorm _ le_rfl lv.2.2.2 _ _ (addBound.grImpl.2.1 l)], v2 i y t]
  obtain ⟨Q, q1Impl, q2Impl⟩ := hSubmoduleMembership_3 j r (Submodule.span_mono (by exact fun _ ⟨f, a, b⟩ => ⟨f, baseSubMembershipSubset lv.2.2.1 a, b⟩) m)
  have dg : ∀ μ ∈ Q.support, μ.degree = w * j := fun μ a => by_contra fun o => mem_support_iff.1 a (q1Impl.coeff_eq_zero o)
  choose! u u1 primrecGtUnpair using fun μ (a : μ ∈ Q.support) => hMvPolynomialIsHomogeneous j _ (isHomogeneous_monomial (ρ ^ j) (dg μ a))
  choose! u' v1 v2 v3 using fun μ (a : μ ∈ Q.support) => tr _ (u1 μ a) (IsIntegral.of_pow finsuppStrictBound ((ext fun y l => by
    simp only [map_prod, map_pow, map_smul, smul_eq_mul, t2, primrecGtUnpair μ a, eval_monomial, eval_X, Finsupp.prod_pow, mul_pow,
      Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← Finsupp.degree_eq_sum, dg μ a]
    rw [Finset.prod_congr rfl fun i _ => pow_right_comm _ _ _, Finset.prod_pow]
    ring : ∏ i, (ρ • t i) ^ μ i = u μ ^ w) ▸ IsIntegral.prod _ fun i _ => IsIntegral.pow (it i) _))
  have r1 : r = ∑ μ ∈ Q.support, (Q.coeff μ / ρ ^ j) • u μ := ext fun y l => by
    rw [hom _ lv.2.2.2 _ r m, q2Impl, map_sum, eval_eq, Finset.mul_sum]
    exact Finset.sum_congr rfl fun μ a => by rw [map_smul, primrecGtUnpair μ a, eval_monomial, smul_eq_mul, Finsupp.prod]; field_simp
  haveI : Nonempty I := ⟨i₁⟩
  refine (Submodule.smul_mem_iff _ (Nat.cast_ne_zero.2 Fintype.card_ne_zero : (Fintype.card I : ℂ) ≠ 0)).1 ((ext fun y l => ?_ :
    ∑ μ ∈ Q.support, (Q.coeff μ / ρ ^ j) • u' μ = (Fintype.card I : ℂ) • r) ▸ sum_mem fun μ a => Submodule.smul_mem _ _
      (Submodule.subset_span (by exact ⟨v1 μ a, v2 μ a⟩)))
  rw [map_smul, smul_eq_mul, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const,
    Finset.sum_congr rfl fun i _ => (lieLeNorm _ lv.2.2.2 le_rfl _ r m i y l).symm, map_sum,
    Finset.sum_congr rfl fun μ a => (map_smul _ _ _).trans ((congrArg _ (v3 μ a y l)).trans Finset.smul_sum), Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => by rw [congrArg (ε i y l) r1]; simp only [map_sum, map_smul]⟩

end PureShimura.AuxiliaryModularForms.A
