import P.TranscendenceValuations.DerivativeValuationBounds.RelativeInequalityAt
import P.TranscendenceValuations.DerivativeValuationBounds.VsIsIntegralCoeffOfDvd

set_option autoImplicit false
noncomputable section

namespace ProjectiveVarieties.B.CharZeroSubmoduleCondition
open Polynomial UniformBounds.VsExistsDerivativeMulEqAndIsTheory
section root
variable {k K : Type} [Field k] [Field K] [Algebra k K]

omit [Algebra k K] in
theorem comapAlgebraMap_2 (f : k →+* K) (O : ValuationSubring K) : (O.comap f).valuation.IsEquiv (O.valuation.comap f) :=
  Valuation.isEquiv_iff_val_le_one.2 (((O.comap f).valuation_le_one_iff _).trans (O.valuation_le_one_iff _).symm)
theorem pm {A : Type} [CommRing A] (f : A →+* K) (N : Subring K) (h : ∀ x, f x ∈ N) {θ : K} (hθ : θ ∈ N) (g : A[X]) : g.eval₂ f θ ∈ N := by
  rw [eval₂_eq_sum_range]
  exact sum_mem fun i _ => mul_mem (h _) (pow_mem hθ i)
theorem valuationEqOne_126 {O : ValuationSubring K} {a b : K} (ha : a ∈ O) (hb : b ∈ O) (h : O.valuation (a * b) = 1) : O.valuation a = 1 :=
  le_antisymm ((O.valuation_le_one_iff _).2 ha) (h.ge.trans ((map_mul _ _ _).trans_le (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 hb))))

theorem finrankIdentity {O : ValuationSubring K} {θ : K} {χ : k[X]} (etaleLam : UniformBounds.Et O θ χ) (N : Subring K) (hN : ∀ x : k, algebraMap k K x ∈ O → algebraMap k K x ∈ N) (hNMembership_3 : θ ∈ N)
    (a : K) (measureInProof_2 : a ∈ IntermediateField.adjoin k {θ}) (ha : a ∈ O) : ∃ g ∈ N, ∃ h ∈ N, O.valuation h = 1 ∧ a * h = g := by
  obtain ⟨m, e, c, d⟩ := etaleLam
  obtain ⟨p, valuationLtOne_3, i, pi⟩ := monicEqAlgebraMap (k := k) O (a := a) (by
    have := IntermediateField.adjoin.finiteDimensional (K := k) (x := θ) ⟨χ, m, e⟩
    exact IntermediateField.isAlgebraic_iff.1 (Algebra.IsAlgebraic.isAlgebraic (R := k) (⟨a, measureInProof_2⟩ : IntermediateField.adjoin k {θ})))
  have hc : ∀ x : k, algebraMap k K x ∈ O ↔ x ∈ O.comap (algebraMap k K) := fun _ => Iff.rfl
  generalize O.comap (algebraMap k K) = A at p valuationLtOne_3 pi hc
  have hA : ∀ x : A, algebraMap A K x ∈ O := fun x => (hc x).2 x.2
  have ikImpl : IsIntegral k θ := ⟨χ, m, e⟩
  obtain ⟨χ₀, rfl, -, m₀⟩ := lifts_and_degree_eq_and_monic (f := algebraMap A k)
    ((lifts_iff_coeff_lifts _).2 fun j => ⟨⟨_, (hc _).1 (c j)⟩, rfl⟩) m
  have lift : ∀ g : k[X], (∀ i, IsIntegral A (g.coeff i)) → ∃ g₀ : A[X], g₀.map (algebraMap A k) = g := fun g hg =>
    (mem_lifts _).1 ((lifts_iff_coeff_lifts _).2 fun j => IsIntegrallyClosed.isIntegral_iff.1 (hg j))
  obtain ⟨q, hq⟩ := minpoly.dvd k θ e
  have mvPolynomialInProof_5 : q.Monic := (minpoly.monic ikImpl).of_mul_monic_left (hq ▸ m)
  have hIsIntegralCoeffOfDvdIdentity := isIntegral_coeff_of_dvd χ₀ _ m₀ (minpoly.monic ikImpl) ⟨q, hq⟩
  obtain ⟨μ₀, hμ⟩ := lift _ hIsIntegralCoeffOfDvdIdentity
  obtain ⟨q₀, rfl⟩ := lift _ (isIntegral_coeff_of_dvd χ₀ q m₀ mvPolynomialInProof_5 ⟨_, hq.trans (mul_comm _ _)⟩)
  have hθ : θ ∈ O := isIntegralGtPow hA ⟨χ₀, m₀, by rwa [aeval_map_algebraMap] at e⟩
  have E : ∀ g : A[X], aeval θ g ∈ O := pm _ O.toSubring hA hθ
  have hValuationIdentity_25 : O.valuation (aeval θ (derivative (minpoly k θ))) = 1 := by
    rw [hq, derivative_mul, map_add, map_mul, map_mul, minpoly.aeval, zero_mul, add_zero, aeval_map_algebraMap] at d
    refine valuationEqOne_126 ?_ (E q₀) d
    rw [← hμ, derivative_map, aeval_map_algebraMap]
    exact E _
  let ψ : k[X] →ₐ[A] K := (aeval θ : k[X] →ₐ[k] K).restrictScalars A
  have hMulEqMapMul_2 : a ∈ ψ.range := by
    have : a ∈ (IntermediateField.adjoin k {θ}).toSubalgebra := measureInProof_2
    rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic ikImpl.isAlgebraic, Algebra.adjoin_singleton_eq_range_aeval] at this
    exact this
  let B : Subalgebra A K := integralClosure A K ⊓ ψ.range
  have : Algebra.IsIntegral A B := ⟨fun x => (isIntegral_algHom_iff B.val Subtype.val_injective).1 x.2.1⟩
  have G : ∀ y : B, aeval θ (derivative (minpoly k θ)) * y ∈ N := fun y => by
    obtain ⟨g, hg, integrableGt⟩ := exists_derivative_mul_eq_and_isIntegral_coeff (φ := ψ.rangeRestrict) ψ.rangeRestrict_surjective
      (minpoly.monic ikImpl) hIsIntegralCoeffOfDvdIdentity (Ideal.ext fun f => by
        rw [RingHom.mem_ker, Ideal.mem_span_singleton, minpoly.dvd_iff]
        exact Subtype.ext_iff) (y := ⟨y, y.2.2⟩) ((isIntegral_algHom_iff ψ.range.val Subtype.val_injective).1 y.2.1)
    obtain ⟨g₀, rfl⟩ := lift g integrableGt
    have h : aeval θ (derivative (minpoly k θ)) * y = aeval θ (g₀.map (algebraMap A k)) := congrArg Subtype.val hg
    rw [h, aeval_map_algebraMap]
    exact pm (algebraMap A K) N (fun x : A => hN x (hA x)) hNMembership_3 g₀
  obtain ⟨s, b, sumLeIsNonarchimedean, hb⟩ := mvPolynomialEqEval (B := B) (O := O) (fun b => isIntegralGtPow hA b.2.1) ha
    (fun c hc => ⟨⟨c * a, isIntegral_trans (A := B) _ hc, mul_mem c.2.2 hMulEqMapMul_2⟩, rfl⟩) _ (p.map (algebraMap A B)) le_rfl
    (by rw [aeval_map_algebraMap, valuationLtOne_3]) ⟨i, by rw [coeff_map, pi, map_one, map_one, map_one]⟩
  have hb' : (b : K) = s * a := hb
  have vs' : O.valuation (s : K) = 1 := sumLeIsNonarchimedean
  exact ⟨_, G b, _, G s, by rw [map_mul, hValuationIdentity_25, vs', one_mul], by rw [hb']; ring⟩

theorem valuationIdentity_2 {O : ValuationSubring K} {θ : K} {χ : k[X]} (etaleLam : UniformBounds.Et O θ χ) {γ : O.ValueGroup} (gcdInProof_2 : γ < 1) (h : ∀ x : k, O.valuation (algebraMap k K x) < 1 → O.valuation (algebraMap k K x) ≤ γ)
    (a : K) (measureInProof_2 : a ∈ IntermediateField.adjoin k {θ}) (ha : O.valuation a < 1) : O.valuation a ≤ γ := by
  have hvImpl : ∀ x : O.comap (algebraMap k K), x ∈ IsLocalRing.maximalIdeal _ → O.valuation (algebraMap k K x) < 1 := fun x m =>
    (comapAlgebraMap_2 _ O).lt_one_iff_lt_one.1 ((ValuationSubring.valuation_lt_one_iff _ x).1 m)
  have hc : ∀ x : k, algebraMap k K x ∈ O ↔ x ∈ O.comap (algebraMap k K) := fun _ => Iff.rfl
  generalize O.comap (algebraMap k K) = A at hvImpl hc
  have hA : ∀ x : A, algebraMap A K x ∈ O := fun x => (hc x).2 x.2
  obtain ⟨_, ⟨g, rfl⟩, u, -, u1, e⟩ := finrankIdentity etaleLam (eval₂RingHom (algebraMap A K) θ).range (fun x m => ⟨C ⟨x, (hc x).1 m⟩, eval₂_C _ _⟩) ⟨X, eval₂_X _ _⟩ a measureInProof_2 ((O.valuation_le_one_iff _).1 ha.le)
  have va : O.valuation a = O.valuation (aeval θ g) := by rw [← mul_one (O.valuation a), ← u1, ← map_mul, e]; rfl
  obtain ⟨m, e, c, d⟩ := etaleLam
  obtain ⟨χ₀, rfl, -, m₀⟩ := lifts_and_degree_eq_and_monic (f := algebraMap A k) ((lifts_iff_coeff_lifts _).2 fun j => ⟨⟨_, (hc _).1 (c j)⟩, rfl⟩) m
  rw [aeval_map_algebraMap] at e
  rw [derivative_map, aeval_map_algebraMap] at d
  have hθ : θ ∈ O := isIntegralGtPow hA ⟨χ₀, m₀, e⟩
  have E : ∀ g : A[X], aeval θ g ∈ O := pm _ O.toSubring hA hθ
  have smImpl : ∀ p : A[X], p.map (IsLocalRing.residue A) = 0 → O.valuation (aeval θ p) ≤ γ := fun p z => by
    rw [aeval_def, eval₂_eq_sum_range]
    refine Valuation.map_sum_le _ fun i _ => (map_mul _ _ _).trans_le ((mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (pow_mem hθ i))).trans (h _ (hvImpl _ ?_)))
    exact (IsLocalRing.residue_eq_zero_iff _).1 ((coeff_map _ i).symm.trans (by rw [z, coeff_zero]))
  obtain ⟨I, hI⟩ : ∃ I : Ideal A[X], ∀ p, p ∈ I ↔ O.valuation (aeval θ p) < 1 :=
    ⟨(IsLocalRing.maximalIdeal O).comap ((aeval θ : A[X] →ₐ[A] K).toRingHom.codRestrict O E), fun p => O.valuation_lt_one_iff _⟩
  have sj := map_surjective _ (IsLocalRing.residue_surjective (R := A))
  obtain ⟨μ, hμ⟩ := (IsPrincipalIdealRing.principal (I.map (mapRingHom (IsLocalRing.residue A)))).principal
  obtain ⟨μ, hIdealMemMapIffOfSurjective, rfl⟩ := (Ideal.mem_map_iff_of_surjective (mapRingHom (IsLocalRing.residue A)) sj).1 (hμ.ge (Ideal.mem_span_singleton_self μ))
  have natDegreeBound : ∀ p ∈ I, ∃ r : A[X], p.map (IsLocalRing.residue A) = μ.map (IsLocalRing.residue A) * r.map (IsLocalRing.residue A) := fun p m => by
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.1 (hμ.le (Ideal.mem_map_of_mem _ m))
    obtain ⟨r, rfl⟩ := sj r
    exact ⟨r, hr⟩
  obtain ⟨r, hr⟩ := natDegreeBound χ₀ ((hI _).2 (by rw [e, map_zero]; exact zero_lt_one))
  obtain ⟨s, hs⟩ := natDegreeBound g ((hI _).2 (va ▸ ha))
  have r1 : O.valuation (aeval θ r) = 1 := ((O.valuation_le_one_iff _).2 (E r)).eq_of_not_lt fun l => by
    have a1 := (hI _).2 ((smImpl (derivative (χ₀ - μ * r)) (by rw [← derivative_map, Polynomial.map_sub, Polynomial.map_mul, hr, sub_self, derivative_zero])).trans_lt gcdInProof_2)
    have a2 := I.add_mem a1 (I.add_mem (I.mul_mem_left (derivative μ) ((hI r).2 l)) (I.mul_mem_right (derivative r) hIdealMemMapIffOfSurjective))
    rw [derivative_sub, derivative_mul, sub_add_cancel] at a2
    exact ((hI _).1 a2).ne d
  have := smImpl (g * r - s * χ₀) (by rw [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_mul, hr, hs]; ring)
  rwa [map_sub, map_mul, map_mul, e, mul_zero, sub_zero, map_mul, r1, mul_one, ← va] at this

theorem isDiscreteValuationRingNeTop (O : ValuationSubring K) [IsDiscreteValuationRing O] {t : K} (t0 : t ≠ 0) (t1 : O.valuation t < 1) : ∃ (π ε : K) (e : ℕ), e ≠ 0 ∧ O.valuation ε = 1 ∧ t = ε * π ^ e ∧ UniformBounds.IooCarrierCondition O π := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible O
  obtain ⟨e, u, h⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible (x := (⟨t, (O.valuation_le_one_iff _).1 t1.le⟩ : O)) (fun z => t0 (congrArg Subtype.val z)) hπ
  have h : t = (u : O) * (π : K) ^ e := congrArg Subtype.val h
  refine ⟨π, (u : O), e, fun z => t1.ne (by rw [h, z, pow_zero, mul_one, O.valuation_unit]), O.valuation_unit u, h, fun z => hπ.ne_zero (Subtype.ext z),
    (O.valuation_lt_one_iff π).1 hπ.not_isUnit, fun a l => ?_⟩
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.1 (hπ.maximalIdeal_eq.le ((O.valuation_lt_one_iff ⟨a, (O.valuation_le_one_iff _).1 l.le⟩).2 l))
  rw [show a = π * c from congrArg Subtype.val hc, map_mul]
  exact mul_le_of_le_one_right' (O.valuation_le_one c)

theorem valuationEqUniformBounds {O : ValuationSubring K} {ε : k} {η : K} {e : ℕ} (e0 : e ≠ 0) (matrixInProof_91 : O.valuation (e : K) = 1) (v : O.valuation (algebraMap k K ε) = 1) (h : η ^ e = algebraMap k K ε) :
    O.valuation η = 1 ∧ UniformBounds.Et O η (X ^ e - C ε) := by
  have a : O.valuation η = 1 := (pow_eq_one_iff_of_nonneg zero_le e0).1 (by rw [← map_pow, h, v])
  refine ⟨a, monic_X_pow_sub_C _ e0, by simp [h], fun n => ?_, by simp [derivative_X_pow, a, matrixInProof_91]⟩
  rw [coeff_sub, map_sub, coeff_X_pow, coeff_C, apply_ite (algebraMap k K), apply_ite (algebraMap k K), map_one, map_zero]
  refine sub_mem ?_ ?_ <;> split_ifs
  exacts [one_mem _, zero_mem _, (O.valuation_le_one_iff _).1 v.le, zero_mem _]
end root

section algebraicIndependentIdentity
open MvPolynomial
variable {k Ω σ σ₀ τ κ : Type} [Field k] [Field Ω] [Algebra k Ω] {O : ValuationSubring Ω}

theorem aevalElim (e : σ₀ → σ) (i : σ) (he : ∀ j, j ≠ i → ∃ a, e a = j) (Q : MvPolynomial σ k) : ∃ Q₀ R, Q = rename e Q₀ + MvPolynomial.X i * R := by
  induction Q using MvPolynomial.induction_on with
  | C a => exact ⟨MvPolynomial.C a, 0, by simp⟩
  | add p q hp hq =>
    obtain ⟨a, b, rfl⟩ := hp
    obtain ⟨c, d, rfl⟩ := hq
    exact ⟨a + c, b + d, by rw [map_add]; ring⟩
  | mul_X p j hp =>
    by_cases h : j = i
    · exact ⟨0, p, by rw [h, map_zero, zero_add, mul_comm]⟩
    obtain ⟨a, b, rfl⟩ := hp
    obtain ⟨l, rfl⟩ := he j h
    exact ⟨a * MvPolynomial.X l, b * MvPolynomial.X (e l), by rw [map_mul, rename_X]; ring⟩
theorem ofRealIdentity_4 {A : Type} [CommRing A] (f : A →+* Ω) (N : Subring Ω) (h : ∀ x, f x ∈ N) {w : σ → Ω} (hw : ∀ j, w j ∈ N) (P : MvPolynomial σ A) : MvPolynomial.eval₂ f w P ∈ N :=
  MvPolynomial.eval₂_mem (fun _ _ => h _) hw
theorem cardDistinct {A : Type} [CommRing A] (f : A →+* Ω) {w : σ → Ω} (hw : ∀ j, w j ∈ O) (P : MvPolynomial σ A) (h : ∀ α, O.valuation (f (P.coeff α)) < 1) : O.valuation (MvPolynomial.eval₂ f w P) < 1 := by
  rw [MvPolynomial.eval₂_eq]
  exact Valuation.map_sum_lt _ one_ne_zero fun α _ => (map_mul _ _ _).trans_lt
    ((mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (prod_mem fun j _ => pow_mem (hw j) _))).trans_lt (h α))
theorem algebraicIndependent (ok : ∀ c, algebraMap k Ω c ∈ O) {y : σ → Ω} (hy : ∀ j, y j ∈ O) (e : σ₀ → σ) (i : σ) (he : ∀ j, j ≠ i → ∃ a, e a = j) (y0Impl : y i ≠ 0) (y1Impl : O.valuation (y i) < 1)
    (h : ∀ Q : MvPolynomial σ₀ k, O.valuation (MvPolynomial.aeval (y ∘ e) Q) < 1 → Q = 0) : AlgebraicIndependent k y := algebraicIndependent_iff.2 fun Q z => by_contra fun q0 => by
  obtain ⟨n, P, nd, rfl⟩ := WfDvdMonoid.max_power_factor q0 (MvPolynomial.X_prime (i := i)).irreducible
  rw [map_mul, map_pow, MvPolynomial.aeval_X] at z
  replace z := (mul_eq_zero.1 z).resolve_left (pow_ne_zero _ y0Impl)
  obtain ⟨Q₀, R, rfl⟩ := aevalElim e i he P
  rw [map_add, aeval_rename, map_mul, MvPolynomial.aeval_X] at z
  suffices q : Q₀ = 0 from nd ⟨R, by rw [q, map_zero, zero_add]⟩
  refine h Q₀ ?_
  rw [eq_neg_of_add_eq_zero_left z, Valuation.map_neg, map_mul]
  exact (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (ofRealIdentity_4 _ O.toSubring ok hy R))).trans_lt y1Impl

theorem finrankBound (O : ValuationSubring Ω) : ∃ (S : Type) (_ : Field S) (r : Ω → S), ∀ (A : Type) [CommRing A] (f : A →+* Ω), (∀ a, f a ∈ O) → ∃ ρ : A →+* S, (∀ a, ρ a = r (f a)) ∧
    ∀ (ν : Type) (y : ν → Ω), (∀ l, y l ∈ O) → ∀ Q : MvPolynomial ν A, MvPolynomial.eval₂ ρ (r ∘ y) Q = 0 ↔ O.valuation (MvPolynomial.eval₂ f y Q) < 1 := by
  classical
  obtain ⟨S, _, φ, hφ⟩ : ∃ (S : Type) (_ : Field S) (φ : O →+* S), ∀ a, φ a = 0 ↔ O.valuation a < 1 :=
    ⟨_, inferInstance, IsLocalRing.residue O, fun a => (IsLocalRing.residue_eq_zero_iff a).trans (O.valuation_lt_one_iff a)⟩
  obtain ⟨r, hr⟩ : ∃ r : Ω → S, ∀ x h, r x = φ ⟨x, h⟩ := ⟨fun x => if h : x ∈ O then φ ⟨x, h⟩ else 0, fun x h => dite_eq_left h⟩
  refine ⟨S, inferInstance, r, fun A _ f hf => ⟨φ.comp (f.codRestrict O hf), fun a => (hr _ (hf a)).symm, fun ν y hy Q => ?_⟩⟩
  have a := eval₂_comp_left φ (f.codRestrict O hf) (fun l => ⟨y l, hy l⟩) Q
  have b : ((MvPolynomial.eval₂ (f.codRestrict O hf) (fun l => (⟨y l, hy l⟩ : O)) Q : O) : Ω) = MvPolynomial.eval₂ f y Q := eval₂_comp_left O.subtype (f.codRestrict O hf) (fun l => ⟨y l, hy l⟩) Q
  rw [show r ∘ y = φ ∘ fun l => ⟨y l, hy l⟩ from funext fun l => hr _ (hy l), ← a, ← b]
  exact hφ _
theorem prodGt {R S W : Type} [CommRing R] [IsDomain R] [Field S] [Algebra R S] [CommRing W] {w : κ → S} (i : AlgebraicIndependent R w) (ρ : W →+* S) (al : ∀ a, IsAlgebraic R (ρ a))
    (P : MvPolynomial κ W) (z : MvPolynomial.eval₂ ρ w P = 0) (α : κ →₀ ℕ) : ρ (P.coeff α) = 0 := by
  obtain ⟨ρ', e⟩ : ∃ ρ' : W →+* Subalgebra.algebraicClosure R S, ρ = (algebraMap _ S).comp ρ' := ⟨ρ.codRestrict _ al, rfl⟩
  rw [e, ← MvPolynomial.eval₂_map, ← MvPolynomial.aeval_def] at z
  rw [e, RingHom.comp_apply, ← MvPolynomial.coeff_map, algebraicIndependent_iff.1 i.subalgebraAlgebraicClosure _ z]
  exact map_zero _

theorem algebraicIndependentIdentity (ok : ∀ c, algebraMap k Ω c ∈ O) {u : τ → Ω} {w : κ → Ω} (hu : ∀ j, u j ∈ O) (hw : ∀ j, w j ∈ O) (i : τ) (u0 : u i ≠ 0) (u1 : O.valuation (u i) < 1)
    (h : ∀ P : MvPolynomial (τ ⊕ κ) k, P ≠ 0 → .inl i ∉ P.vars → O.valuation (MvPolynomial.aeval (Sum.elim u w) P) = 1) {W : Type} [CommRing W] (j : W →+* Ω) (hOMembership_6 : ∀ a, j a ∈ O)
    (ja : ∀ a, IsAlgebraic (Algebra.adjoin k (Set.range u)) (j a)) (P : MvPolynomial κ W) (l : O.valuation (MvPolynomial.eval₂ j w P) < 1) (α : κ →₀ ℕ) : O.valuation (j (P.coeff α)) < 1 := by
  classical
  obtain ⟨S, _, r, hr⟩ := finrankBound O
  obtain ⟨_, rk⟩ : ∃ _ : Algebra k S, ∀ (ν : Type) (y : ν → Ω), (∀ l, y l ∈ O) → ∀ Q : MvPolynomial ν k, MvPolynomial.aeval (r ∘ y) Q = 0 ↔ O.valuation (MvPolynomial.aeval y Q) < 1 :=
    (hr k _ ok).elim fun γ h => ⟨γ.toAlgebra, h.2⟩
  obtain ⟨ρ, realInProof_37, impCastHomEq⟩ := hr W j hOMembership_6
  obtain ⟨e, subIdentity_4, e1, e2⟩ : ∃ e : κ ⊕ {l // l ≠ i} → τ ⊕ κ, e.Injective ∧ (∀ l, e l ≠ .inl i) ∧ r ∘ Sum.elim u w ∘ e = Sum.elim (r ∘ w) fun l => r (u l.1) :=
    ⟨Sum.elim .inr fun l => .inl l, Sum.inr_injective.sumElim (Sum.inl_injective.comp Subtype.val_injective) fun _ _ => Sum.inr_ne_inl,
      Sum.forall.2 ⟨fun _ => Sum.inr_ne_inl, fun l z => l.2 (Sum.inl_injective z)⟩, funext (Sum.forall.2 ⟨fun _ => rfl, fun _ => rfl⟩)⟩
  have hs : ∀ l, Sum.elim u w l ∈ O := Sum.forall.2 ⟨hu, hw⟩
  have i1Impl : AlgebraicIndependent k (r ∘ Sum.elim u w ∘ e) := algebraicIndependent_iff.2 fun Q z => by_contra fun q0 => by
    have a := h (rename e Q) ((map_ne_zero_iff _ (rename_injective e subIdentity_4)).2 q0) fun m => (mem_vars_rename e Q m).elim fun l z => e1 l z.2
    rw [aeval_rename] at a
    exact ((rk _ _ (fun l => hs (e l)) Q).1 z).ne a
  rw [e2] at i1Impl
  obtain ⟨i2Impl, i3Impl⟩ := AlgebraicIndependent.sumElim_iff.1 i1Impl
  have al : ∀ a, IsAlgebraic (Algebra.adjoin k (Set.range fun l : {l // l ≠ i} => r (u l.1))) (ρ a) := fun a => by_contra fun n => by
    have i4Impl := AlgebraicIndependent.option_iff.2 ⟨i2Impl, n⟩
    have hy : ∀ o : Option τ, o.elim (j a) u ∈ O := Option.forall.2 ⟨hOMembership_6 a, hu⟩
    have e3Impl : (fun o : Option {l // l ≠ i} => o.elim (ρ a) fun l => r (u l.1)) = r ∘ (fun o : Option τ => o.elim (j a) u) ∘ Option.map Subtype.val :=
      funext (Option.forall.2 ⟨realInProof_37 a, fun _ => rfl⟩)
    rw [e3Impl] at i4Impl
    have powBoundInProof_12 : AlgebraicIndependent k fun o : Option τ => o.elim (j a) u := algebraicIndependent ok hy (Option.map (Subtype.val : {l // l ≠ i} → τ)) (some i) (by
      rintro (_ | l) z
      exacts [⟨none, rfl⟩, ⟨some ⟨l, fun y => z (congrArg some y)⟩, rfl⟩]) u0 u1 fun Q z => algebraicIndependent_iff.1 i4Impl Q ((rk _ _ (fun o => hy _) Q).2 z)
    exact (AlgebraicIndependent.option_iff.1 powBoundInProof_12).2 (ja a)
  have z := impCastHomEq κ w hw (MvPolynomial.C (P.coeff α))
  rw [MvPolynomial.eval₂_C, MvPolynomial.eval₂_C] at z
  exact z.1 (prodGt i3Impl ρ al P ((impCastHomEq κ w hw P).2 l) α)

theorem push {A B ι : Type} [Field A] [Field B] {_ : Algebra ℚ A} {_ : Algebra ℚ B} (f : A →+* B) {y : ι → A} {a : A} (h : IsAlgebraic (Algebra.adjoin ℚ (Set.range y)) a) :
    IsAlgebraic (Algebra.adjoin ℚ (Set.range (f ∘ y))) (f a) :=
  h.ringHom_of_comp_eq ((f.comp (algebraMap _ A)).codRestrict _ fun x => Algebra.adjoin_le (S := (Algebra.adjoin ℚ (Set.range (f ∘ y))).comap f.toRatAlgHom)
    (Set.range_subset_iff.2 fun i => Algebra.subset_adjoin ⟨i, rfl⟩) x.2) f (fun _ _ e => Subtype.ext (f.injective (congrArg Subtype.val e))) rfl

theorem intermediateFieldGt {x : σ → Ω} (h : AlgebraicIndependent k x) : ∃ (F : Type) (_ : Field F) (_ : Algebra k F) (_ : Algebra F Ω) (t : σ → F),
    IsTranscendenceBasis k t ∧ x = algebraMap F Ω ∘ t := by
  have : Algebra.IsAlgebraic (MvPolynomial σ k) (FractionRing (MvPolynomial σ k)) := IsLocalization.isAlgebraic _ (nonZeroDivisors _)
  have i : Function.Injective (MvPolynomial.aeval (R := k) x).toRingHom := algebraicIndependent_iff_injective_aeval.1 h
  exact ⟨FractionRing (MvPolynomial σ k), inferInstance, _, (IsFractionRing.lift i).toAlgebra, _,
    (IsTranscendenceBasis.mvPolynomial σ k).algebraMap_comp, funext fun j => ((IsFractionRing.lift_algebraMap i _).trans (MvPolynomial.aeval_X x j)).symm⟩
end algebraicIndependentIdentity

section core
variable {E Ω κ : Type} [Field E] [Field Ω] [Algebra E Ω] {O : ValuationSubring Ω} {w : κ → Ω}

theorem mvPolynomialEqT (W : Subring E) {P : MvPolynomial κ E} (h : ∀ α, P.coeff α ∈ W) : ∃ Q, MvPolynomial.map W.subtype Q = P :=
  ⟨∑ α ∈ P.support, MvPolynomial.monomial α ⟨_, h α⟩, by simp only [map_sum, MvPolynomial.map_monomial]; exact (MvPolynomial.as_sum P).symm⟩
def detLog {R : Type} [CommRing R] (O : ValuationSubring Ω) (e : R →+* Ω) : Subring Ω where
  carrier := {x | ∃ a b, O.valuation (e b) = 1 ∧ x * e b = e a}
  one_mem' := ⟨1, 1, by simp, one_mul _⟩
  zero_mem' := ⟨0, 1, by simp, by simp⟩
  mul_mem' := fun ⟨a, b, p, q⟩ ⟨c, d, r, s⟩ => ⟨a * c, b * d, by rw [map_mul, map_mul, p, r, one_mul], by rw [map_mul, map_mul, ← q, ← s]; ring⟩
  add_mem' := fun ⟨a, b, p, q⟩ ⟨c, d, r, s⟩ => ⟨a * d + c * b, b * d, by rw [map_mul, map_mul, p, r, one_mul], by rw [map_add, map_mul, map_mul, map_mul, ← q, ← s]; ring⟩
  neg_mem' := fun ⟨a, b, p, q⟩ => ⟨-a, b, p, by rw [map_neg, ← q, neg_mul]⟩
theorem xMemDetLog_2 {R : Type} [CommRing R] {e : R →+* Ω} {x g h : Ω} (a : g ∈ detLog O e) (b : h ∈ detLog O e) (v : O.valuation h = 1) (z : x * h = g) : x ∈ detLog O e := by
  obtain ⟨a, b', p, q⟩ := a
  obtain ⟨c, d, r, s⟩ := b
  exact ⟨a * d, c * b', by rw [map_mul, ← s, map_mul, map_mul, v, r, p, one_mul, one_mul], by rw [map_mul, map_mul, ← q, ← s, ← z]; ring⟩
theorem linearIndependentGtSubmodule [CharZero Ω] {R : Type} [CommRing R] (e : R →+* Ω) {χ : Polynomial Ω} {θ : Ω} (m : χ.Monic) (z : χ.eval θ = 0) (d : O.valuation ((derivative χ).eval θ) = 1) (c : ∀ n, χ.coeff n ∈ detLog O e) :
    ∃ (B : R) (ψ : R[X]), O.valuation (e B) = 1 ∧ ψ.Monic ∧ ψ.eval₂ e (e B * θ) = 0 ∧ O.valuation ((derivative ψ).eval₂ e (e B * θ)) = 1 := by
  choose a b b1Impl differentiableOnIdentity using c
  obtain ⟨B, powBoundInProof_77, hB⟩ : ∃ B, O.valuation (e B) = 1 ∧ ∀ n < χ.natDegree, b n ∣ B :=
    ⟨∏ n ∈ Finset.range χ.natDegree, b n, by simp only [map_prod, b1Impl, Finset.prod_const_one], fun n h => Finset.dvd_prod_of_mem b (Finset.mem_range.2 h)⟩
  obtain ⟨ψ, hψ, -, hLiftsAndNatDegreeEqAndMonicScale⟩ := lifts_and_natDegree_eq_and_monic (f := e) (p := χ.scaleRoots (e B)) ((lifts_iff_coeff_lifts _).2 fun n => by
    rw [coeff_scaleRoots]
    rcases lt_trichotomy n χ.natDegree with h | rfl | h
    · obtain ⟨r, hr⟩ := hB n h
      obtain ⟨l, hl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.sub_ne_zero_of_lt h)
      exact ⟨a n * r * B ^ l, by rw [hl, pow_succ', map_mul, map_mul, map_pow, ← differentiableOnIdentity, mul_assoc _ (e (b n)), ← map_mul, ← hr, mul_assoc]⟩
    · exact ⟨1, by simp [m.coeff_natDegree]⟩
    · exact ⟨0, by simp [coeff_eq_zero_of_natDegree_lt h]⟩) ((monic_scaleRoots_iff _).2 m)
  refine ⟨B, ψ, powBoundInProof_77, hLiftsAndNatDegreeEqAndMonicScale, by rw [eval₂_eq_eval_map, hψ, scaleRoots_eval_mul, z, mul_zero], ?_⟩
  have i : (χ.scaleRoots (e B)).comp (C (e B) * X) = C (e B ^ χ.natDegree) * χ := Polynomial.funext fun r => by simp [eval_comp, scaleRoots_eval_mul]
  have j := congrArg derivative i
  rw [derivative_comp, derivative_C_mul, derivative_C_mul] at j
  have := congrArg (fun p => O.valuation (p.eval θ)) j
  simp only [derivative_X, eval_mul, eval_comp, eval_C, eval_X, eval_pow, map_mul, map_pow, powBoundInProof_77, d, one_pow, one_mul, mul_one] at this
  rwa [eval₂_eq_eval_map, ← derivative_map, hψ]

variable (hw : ∀ j, w j ∈ O) (G : ∀ P : MvPolynomial κ E, (∀ α, algebraMap E Ω (P.coeff α) ∈ O) → O.valuation (MvPolynomial.aeval w P) < 1 → ∀ α, O.valuation (algebraMap E Ω (P.coeff α)) < 1)
include hw G
theorem idealEqLog {P : MvPolynomial κ E} (h : P ≠ 0) : ∃ α, P.coeff α ≠ 0 ∧ (∀ β, algebraMap E Ω ((P.coeff α)⁻¹ * P.coeff β) ∈ O) ∧
    O.valuation (algebraMap E Ω (P.coeff α)⁻¹ * MvPolynomial.aeval w P) = 1 := by
  obtain ⟨α, m, l⟩ := Finset.exists_max_image P.support (fun β => O.valuation (algebraMap E Ω (P.coeff β))) (MvPolynomial.support_nonempty.2 h)
  have c0 := MvPolynomial.mem_support_iff.1 m
  have v0 : 0 < O.valuation (algebraMap E Ω (P.coeff α)) := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 ((_root_.map_ne_zero _).2 c0))
  have a : ∀ β, algebraMap E Ω ((MvPolynomial.C (P.coeff α)⁻¹ * P).coeff β) ∈ O := fun β => by
    rw [← O.valuation_le_one_iff, MvPolynomial.coeff_C_mul, map_mul, map_mul, map_inv₀, map_inv₀, inv_mul_le_one₀ v0]
    by_cases m : β ∈ P.support
    · exact l β m
    · rw [MvPolynomial.notMem_support_iff.1 m, map_zero, map_zero]; exact zero_le
  have b : O.valuation (MvPolynomial.aeval w (MvPolynomial.C (P.coeff α)⁻¹ * P)) = 1 := ((O.valuation_le_one_iff _).2 (MvPolynomial.eval₂_mem (s := O.toSubring) (fun β _ => a β) hw)).eq_of_not_lt fun n =>
    (G _ a n α).ne (by rw [MvPolynomial.coeff_C_mul, inv_mul_cancel₀ c0, map_one, map_one])
  rw [map_mul, MvPolynomial.aeval_C] at b
  exact ⟨α, c0, fun β => MvPolynomial.coeff_C_mul β _ P ▸ a β, b⟩
theorem adjoinEqTop : AlgebraicIndependent E w := algebraicIndependent_iff.2 fun P z => by_contra fun h => by
  obtain ⟨α, -, -, b⟩ := idealEqLog hw G h
  rw [z, mul_zero, map_zero] at b
  exact zero_ne_one b
theorem algebraMapMemO_9 {P : MvPolynomial κ E} (h : MvPolynomial.aeval w P ∈ O) (β : κ →₀ ℕ) : algebraMap E Ω (P.coeff β) ∈ O := by
  by_cases p0 : P = 0
  · rw [p0]
    exact (map_zero (algebraMap E Ω)).symm ▸ O.zero_mem
  obtain ⟨α, c0, a, b⟩ := idealEqLog hw G p0
  have c : algebraMap E Ω (P.coeff α) ∈ O := mvPolynomialIdentity b (by rwa [mul_right_comm, ← map_mul, inv_mul_cancel₀ c0, map_one, one_mul])
  have := mul_mem c (a β)
  rwa [← map_mul, mul_inv_cancel_left₀ c0] at this

variable (T : Subfield Ω) (V : Subring E) (hV : ∀ a, a ∈ V ↔ algebraMap E Ω a ∈ O ∧ algebraMap E Ω a ∈ T) (ev : MvPolynomial κ V →+* Ω)
  (he : ∀ P, ev P = MvPolynomial.aeval w (MvPolynomial.map V.subtype P))
omit hw G in
include he in
theorem evalEqMatrix (N : Subring Ω) (h : ∀ a : V, algebraMap E Ω a ∈ N) (hNMembership_2 : ∀ j, w j ∈ N) (P : MvPolynomial κ V) : ev P ∈ N := by
  rw [he]
  exact MvPolynomial.eval₂_mem (fun β _ => by rw [MvPolynomial.coeff_map]; exact h _) hNMembership_2
include hV he
theorem isHomogeneousEqEval {x : Ω} (m : x ∈ Subfield.closure (algebraMap E Ω '' {a | algebraMap E Ω a ∈ T} ∪ Set.range w)) (o : x ∈ O) : x ∈ detLog O ev := by
  have r : ∀ y ∈ Subring.closure (algebraMap E Ω '' {a | algebraMap E Ω a ∈ T} ∪ Set.range w), ∃ P : MvPolynomial κ E, (∀ α, algebraMap E Ω (P.coeff α) ∈ T) ∧ MvPolynomial.aeval w P = y := fun y hy => by
    obtain ⟨P, rfl⟩ := (Subring.closure_le (t := ((MvPolynomial.aeval w).toRingHom.comp (MvPolynomial.map (T.comap (algebraMap E Ω)).subtype)).range)).2 (by
      rintro _ (⟨a, h, rfl⟩ | ⟨j, rfl⟩)
      exacts [⟨MvPolynomial.C ⟨a, h⟩, by simp⟩, ⟨MvPolynomial.X j, by simp⟩]) hy
    exact ⟨MvPolynomial.map (T.comap (algebraMap E Ω)).subtype P, fun α => by rw [MvPolynomial.coeff_map]; exact (P.coeff α).2, rfl⟩
  obtain ⟨y, hy, z, hz, rfl⟩ := Subfield.mem_closure_iff.1 m
  obtain ⟨P, p, rfl⟩ := r y hy
  obtain ⟨Q, q, rfl⟩ := r z hz
  by_cases q0 : Q = 0
  · rw [q0, map_zero, div_zero]
    exact zero_mem _
  obtain ⟨α, c0, a, b⟩ := idealEqLog hw G q0
  have z0 : MvPolynomial.aeval w Q ≠ 0 := fun z => q0 (algebraicIndependent_iff.1 (adjoinEqTop hw G) Q z)
  have s : ∀ R : MvPolynomial κ E, MvPolynomial.aeval w (MvPolynomial.C (Q.coeff α)⁻¹ * R) = algebraMap E Ω (Q.coeff α)⁻¹ * MvPolynomial.aeval w R := fun R => by rw [map_mul, MvPolynomial.aeval_C]
  have e : MvPolynomial.aeval w P / MvPolynomial.aeval w Q * MvPolynomial.aeval w (MvPolynomial.C (Q.coeff α)⁻¹ * Q) = MvPolynomial.aeval w (MvPolynomial.C (Q.coeff α)⁻¹ * P) := by
    rw [s, s, mul_left_comm, div_mul_cancel₀ _ z0]
  rw [← s] at b
  have l : ∀ R : MvPolynomial κ E, (∀ α, algebraMap E Ω (R.coeff α) ∈ T) → MvPolynomial.aeval w (MvPolynomial.C (Q.coeff α)⁻¹ * R) ∈ O →
      ∃ R₀, ev R₀ = MvPolynomial.aeval w (MvPolynomial.C (Q.coeff α)⁻¹ * R) := fun R t o => (mvPolynomialEqT V fun β => (hV _).2 ⟨algebraMapMemO_9 hw G o β, by
        rw [MvPolynomial.coeff_C_mul, map_mul, map_inv₀]
        exact mul_mem (inv_mem (q α)) (t β)⟩).imp fun R₀ h => by rw [he, h]
  obtain ⟨Q₀, hQ⟩ := l Q q ((O.valuation_le_one_iff _).1 b.le)
  obtain ⟨P₀, hP⟩ := l P p (e ▸ mul_mem o ((O.valuation_le_one_iff _).1 b.le))
  exact ⟨P₀, Q₀, hQ ▸ b, by rw [hP, hQ, e]⟩

theorem monicEqValuation (hTMembership_2 : ∀ j, w j ∈ T) (overSpec : ∀ a : E, (∀ (s : Ω →+* Ω) (s' : E →+* E), (∀ y ∈ T, s y = y) → (∀ a, algebraMap E Ω (s' a) = s (algebraMap E Ω a)) → s' a = a) → algebraMap E Ω a ∈ T)
    {θ : Ω} (hTMembership_6 : θ ∈ T) {ψ : (MvPolynomial κ V)[X]} (m : ψ.Monic) (z : ψ.eval₂ ev θ = 0) (d : O.valuation ((derivative ψ).eval₂ ev θ) = 1) :
    ∃ χ : (MvPolynomial κ V)[X], χ.Monic ∧ Irreducible (χ.map (MvPolynomial.map V.subtype)) ∧ χ.eval₂ ev θ = 0 ∧ O.valuation ((derivative χ).eval₂ ev θ) = 1 := by
  let _ : Algebra (MvPolynomial κ E) Ω := (MvPolynomial.aeval w).toRingHom.toAlgebra
  let _ : Algebra (MvPolynomial κ V) Ω := ev.toAlgebra
  have : FaithfulSMul (MvPolynomial κ E) Ω := (faithfulSMul_iff_algebraMap_injective _ _).2 (algebraicIndependent_iff_injective_aeval.1 (adjoinEqTop hw G))
  have e1 : ev = (algebraMap (MvPolynomial κ E) Ω).comp (MvPolynomial.map V.subtype) := RingHom.ext he
  have e2 : ∀ p : (MvPolynomial κ V)[X], p.eval₂ ev θ = aeval θ (p.map (MvPolynomial.map V.subtype)) := fun p => by rw [aeval_def, eval₂_map, ← e1]
  have oMembership : ∀ P, ev P ∈ O := evalEqMatrix V ev he O.toSubring (fun a => ((hV _).1 a.2).1) hw
  have hMvPolynomialIdentity_55 : θ ∈ O := isIntegralGtPow (A := MvPolynomial κ V) oMembership ⟨ψ, m, z⟩
  have i : IsIntegral (MvPolynomial κ E) θ := ⟨_, m.map _, (e2 ψ).symm.trans z⟩
  obtain ⟨g, hg⟩ := minpoly.isIntegrallyClosed_dvd i ((e2 ψ).symm.trans z)
  have memSupportIffCoeffSum := minpoly.monic i
  have c : ∀ p : (MvPolynomial κ E)[X], p.Monic → p ∣ ψ.map (MvPolynomial.map V.subtype) → ∀ n, algebraMap _ Ω (p.coeff n) ∈ O := fun p mp natDegreeBound n => by
    have := isIntegralGtPow (A := MvPolynomial κ V) oMembership (isIntegral_coeff_of_dvd ψ (p.map (algebraMap _ Ω)) m (mp.map _) (by
      have := Polynomial.map_dvd (algebraMap (MvPolynomial κ E) Ω) natDegreeBound
      rwa [Polynomial.map_map, ← e1] at this) n)
    rwa [coeff_map] at this
  obtain ⟨χ, hχ, -, hLiftsAndNatDegreeEqAndMonicMv⟩ := lifts_and_natDegree_eq_and_monic (f := MvPolynomial.map V.subtype) ((lifts_iff_coeff_lifts _).2 fun n => mvPolynomialEqT V fun β =>
    (hV _).2 ⟨algebraMapMemO_9 hw G (c _ memSupportIffCoeffSum ⟨g, hg⟩ n) β, overSpec _ fun s s' a b => by
      have k : s.comp (algebraMap (MvPolynomial κ E) Ω) = (algebraMap (MvPolynomial κ E) Ω).comp (MvPolynomial.map s') :=
        MvPolynomial.ringHom_ext (fun r => by simp [RingHom.algebraMap_toAlgebra, b]) fun j => by simp [RingHom.algebraMap_toAlgebra, a _ (hTMembership_2 j)]
      have r := hom_eval₂ (minpoly (MvPolynomial κ E) θ) (algebraMap _ Ω) s θ
      rw [← aeval_def, minpoly.aeval, map_zero, k, a θ hTMembership_6, ← eval₂_map] at r
      rw [← MvPolynomial.coeff_map, ← coeff_map, eq_of_monic_of_dvd_of_natDegree_le memSupportIffCoeffSum (memSupportIffCoeffSum.map _) (minpoly.isIntegrallyClosed_dvd i r.symm) natDegree_map_le]⟩) memSupportIffCoeffSum
  refine ⟨χ, hLiftsAndNatDegreeEqAndMonicMv, hχ ▸ minpoly.irreducible i, by rw [e2, hχ, minpoly.aeval], valuationEqOne_126 (b := aeval θ g) (pm ev O.toSubring oMembership hMvPolynomialIdentity_55 _) ?_ ?_⟩
  · rw [aeval_def, eval₂_eq_sum_range]
    exact sum_mem fun n _ => mul_mem (c g (memSupportIffCoeffSum.of_mul_monic_left (hg ▸ m.map _)) ⟨_, hg.trans (mul_comm _ _)⟩ n) (pow_mem hMvPolynomialIdentity_55 n)
  · rw [e2, ← derivative_map, hg, derivative_mul, map_add, map_mul, map_mul, minpoly.aeval, zero_mul, add_zero] at d
    rwa [e2, ← derivative_map, hχ]

theorem sMemEval [CharZero Ω] (hTMembership_2 : ∀ j, w j ∈ T) (overSpec : ∀ a : E, (∀ (s : Ω →+* Ω) (s' : E →+* E), (∀ y ∈ T, s y = y) → (∀ a, algebraMap E Ω (s' a) = s (algebraMap E Ω a)) → s' a = a) → algebraMap E Ω a ∈ T)
    {L : Type} [Field L] [Algebra L Ω] (hL : ∀ c, algebraMap L Ω c ∈ Subfield.closure (algebraMap E Ω '' {a | algebraMap E Ω a ∈ T} ∪ Set.range w)) {θ : Ω} (hTMembership_6 : θ ∈ T) {χ₀ : L[X]} (etaleLam : UniformBounds.Et O θ χ₀) :
    ∃ (θ' : Ω) (χ : (MvPolynomial κ V)[X]), χ.Monic ∧ Irreducible (χ.map (MvPolynomial.map V.subtype)) ∧ χ.eval₂ ev θ' = 0 ∧ O.valuation ((derivative χ).eval₂ ev θ') = 1 ∧
      ∀ s ∈ IntermediateField.adjoin L {θ}, s ∈ O → s ∈ detLog O (eval₂RingHom ev θ') := by
  have q := fun c => isHomogeneousEqEval hw G T V hV ev he (hL c)
  obtain ⟨B, ψ, powBoundInProof_77, m, z, d⟩ := linearIndependentGtSubmodule (O := O) ev (etaleLam.1.map (algebraMap L Ω)) ((eval_map_algebraMap _ _).trans etaleLam.2.1) (by rw [derivative_map, eval_map_algebraMap]; exact etaleLam.2.2.2)
    fun n => (coeff_map (algebraMap L Ω) n).symm ▸ q _ (etaleLam.2.2.1 n)
  have hPowEqLeMulOfOneLeLeft : ev B ∈ T := evalEqMatrix V ev he T.toSubring (fun a => ((hV _).1 a.2).2) hTMembership_2 B
  obtain ⟨χ, c1, c2, c3Impl, ofNatCond⟩ := monicEqValuation hw G T V hV ev he hTMembership_2 overSpec (mul_mem hPowEqLeMulOfOneLeLeft hTMembership_6) m z d
  refine ⟨_, χ, c1, c2, c3Impl, ofNatCond, fun s a b => ?_⟩
  obtain ⟨g, g1, h, h1, v, e⟩ := finrankIdentity etaleLam (detLog O (eval₂RingHom ev (ev B * θ))) (fun x o => by
    obtain ⟨a, b, u, v⟩ := q x o
    exact ⟨C a, C b, by simpa using u, by simpa using v⟩) ⟨X, C B, by simpa using powBoundInProof_77, by simp [mul_comm]⟩ s a b
  exact xMemDetLog_2 g1 h1 v e
end core

section tower
open IntermediateField
variable {K Ω σ τ κ : Type} [Field K] [Field Ω] {O : ValuationSubring Ω}
theorem comapIffValuation_9 (f : K →+* Ω) {x : K} : (O.comap f).valuation x < 1 ↔ O.valuation (f x) < 1 := (comapAlgebraMap_2 f O).lt_one_iff_lt_one
theorem comapIffValuation_10 (f : K →+* Ω) {x : K} : (O.comap f).valuation x = 1 ↔ O.valuation (f x) = 1 := (comapAlgebraMap_2 f O).eq_one_iff_eq_one
theorem comapIffValuation_5 (f : K →+* Ω) {x y : K} : (O.comap f).valuation x ≤ (O.comap f).valuation y ↔ O.valuation (f x) ≤ O.valuation (f y) := comapAlgebraMap_2 f O x y
variable [CharZero K] [CharZero Ω] [Algebra K Ω] [Fintype σ] [DecidableEq σ]

theorem split (uniformBounds_20 : UniformBounds.IsTranscendenceBasisOverCondition) {p : ℕ} {t : Fin p → K} (fg : UniformBounds.IntermediateFieldCharZeroCondition ℚ K) (ht : AlgebraicIndependent ℚ t) {u : σ → K} {i : σ} (hu : UniformBounds.IsTranscendenceBasisValuation ℚ (O.comap (algebraMap K Ω)) u i) :
    (∀ z, IsAlgebraic (adjoin ℚ (Set.range (algebraMap K Ω ∘ t))) z → z ∈ O) ∨ ∃ (q : ℕ) (u₀ : Fin p → K) (w : Fin q → K) (i₀ : Fin p), UniformBounds.IsTranscendenceBasisValuation ℚ (O.comap (algebraMap K Ω)) (Sum.elim u₀ w) (.inl i₀) ∧
      ∀ z : Ω, IsAlgebraic (adjoin ℚ (Set.range (algebraMap K Ω ∘ t))) z ↔ IsAlgebraic (Algebra.adjoin ℚ (Set.range (algebraMap K Ω ∘ u₀))) z := by
  have c : p ≤ Fintype.card σ := by simpa using ht.cardinalMk_le_trdeg.trans_eq hu.1.cardinalMk_eq_trdeg.symm
  obtain ⟨e⟩ : Nonempty (Fin p ⊕ Fin (Fintype.card σ - p) ≃ σ) := ⟨Fintype.equivOfCardEq (by simp; omega)⟩
  obtain ⟨F, _, _, _, s, hs, rfl⟩ := intermediateFieldGt ht
  have : IsScalarTower ℚ F K := .of_algebraMap_eq' (Subsingleton.elim _ _)
  rcases uniformBounds_20 ℚ F K fg _ _ s (u ∘ e) (O.comap (algebraMap K Ω)) (e.symm i) hs ⟨(isTranscendenceBasis_equiv e).2 hu.1, by simpa using hu.2.1, fun P a b => by
    rw [← MvPolynomial.aeval_rename]
    exact hu.2.2 _ ((map_ne_zero_iff _ (MvPolynomial.rename_injective e e.injective)).2 a) fun m => (MvPolynomial.mem_vars_rename e P m).elim fun l z => b (by rw [← z.2, e.symm_apply_apply]; exact z.1)⟩
    with h | ⟨u₀, w, i₀, a, b, -⟩
  · refine Or.inl fun z hz => isIntegralGtPow (fun x => ?_) hz.isIntegral
    obtain ⟨y, hy⟩ := (adjoin_le_iff (T := ((algebraMap K Ω).comp (algebraMap F K)).toRatAlgHom.fieldRange)).2 (Set.range_subset_iff.2 fun j => ⟨s j, rfl⟩) x.2
    exact Set.mem_of_eq_of_mem hy.symm (h y)
  · refine Or.inr ⟨_, _, w, i₀, a, fun z => isAlgebraic_adjoin_iff.trans ⟨.adjoin_of_forall_isAlgebraic ?_, .adjoin_of_forall_isAlgebraic ?_⟩⟩
    · rintro _ ⟨⟨j, rfl⟩, -⟩
      exact push ((algebraMap K Ω).comp (algebraMap F K)) (b.1.isAlgebraic.isAlgebraic (s j))
    · rintro _ ⟨⟨j, rfl⟩, -⟩
      exact push ((algebraMap K Ω).comp (algebraMap F K)) (hs.isAlgebraic.isAlgebraic (u₀ j))

theorem dataAt (uniformBounds : UniformBounds.UpdateSubringCondition) (eta : UniformBounds.ValuationSubringPolynomialCondition) [IsAlgClosed Ω] (fg : UniformBounds.IntermediateFieldCharZeroCondition ℚ K) {x : σ → K} {i : σ} (hx : UniformBounds.IsTranscendenceBasisValuation ℚ (O.comap (algebraMap K Ω)) x i) :
    ∃ (L : Type) (_ : Field L) (_ : CharZero L) (_ : Algebra K L) (_ : Algebra L Ω) (_ : IsScalarTower K L Ω) (ρ : L) (e : ℕ), UniformBounds.IntermediateFieldCharZeroCondition ℚ L ∧ 0 < e ∧ algebraMap L Ω ρ ^ e = algebraMap K Ω (x i) ∧
      UniformBounds.IooCarrierCondition (O.comap (algebraMap L Ω)) ρ ∧ UniformBounds.IsTranscendenceBasisValuation ℚ (O.comap (algebraMap L Ω)) (Function.update (algebraMap K L ∘ x) i ρ) i ∧
        ∀ δ : Derivation ℤ Ω Ω, UniformBounds.DifferentiableOnIccCondition δ O (Set.range (algebraMap K Ω)) → UniformBounds.DifferentiableOnIccCondition δ O (Set.range (algebraMap L Ω)) := by
  have := (uniformBounds ℚ K fg σ _ x i hx).1.1
  obtain ⟨π, ε, e, e0, hComapAlgebraMap_3, hπ, hAlgebraMapNeZero_2, isUnitInProof_122, hVNotMem⟩ := isDiscreteValuationRingNeTop (O.comap (algebraMap K Ω)) (hx.1.1.ne_zero i) hx.2.1
  obtain ⟨η, hη⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K Ω ε) (Nat.pos_of_ne_zero e0)
  obtain ⟨hValuationEqMapDiv, etaleLam⟩ := valuationEqUniformBounds (O := O) e0 (by simpa using (comapIffValuation_10 _).1 (hx.2.2 (MvPolynomial.C (e : ℚ)) (MvPolynomial.C_ne_zero.2 (Nat.cast_ne_zero.2 e0)) (by rw [MvPolynomial.vars_C]; simp))) ((comapIffValuation_10 _).1 hComapAlgebraMap_3) hη
  obtain ⟨L, _, _, _, _, _, hL⟩ : ∃ (L : Type) (_ : Field L) (_ : Algebra K L) (_ : Algebra L Ω) (_ : IsScalarTower K L Ω) (_ : FiniteDimensional K L), Set.range (algebraMap L Ω) = adjoin K {η} :=
    ⟨K⟮η⟯, inferInstance, inferInstance, inferInstance, inferInstance, adjoin.finiteDimensional ⟨_, etaleLam.1, etaleLam.2.1⟩, Subtype.range_val⟩
  have : CharZero L := (algebraMap L Ω).charZero
  have f1 := fg_top_iff.1 fg
  have f2 : UniformBounds.IntermediateFieldCharZeroCondition ℚ L := fg_top_iff.2 (.comp ℚ K L)
  obtain ⟨η, rfl⟩ := hL.ge (mem_adjoin_simple_self K η)
  have m : algebraMap L Ω (η * algebraMap K L π) = algebraMap L Ω η * algebraMap K Ω π := by rw [map_mul, ← IsScalarTower.algebraMap_apply]
  have v : O.valuation (algebraMap L Ω (η * algebraMap K L π)) = O.valuation (algebraMap K Ω π) := by rw [m, map_mul, hValuationEqMapDiv, one_mul]
  have un : UniformBounds.IooCarrierCondition (O.comap (algebraMap L Ω)) (η * algebraMap K L π) := ⟨fun z => hAlgebraMapNeZero_2 (by simpa [z] using v.symm), (comapIffValuation_9 _).2 (v.trans_lt ((comapIffValuation_9 _).1 isUnitInProof_122)), fun a l =>
    (comapIffValuation_5 _).2 ((valuationIdentity_2 etaleLam ((comapIffValuation_9 _).1 isUnitInProof_122) (fun y h => (comapIffValuation_5 _).1 (hVNotMem y ((comapIffValuation_9 _).2 h))) _ (hL.le ⟨a, rfl⟩) ((comapIffValuation_9 _).1 l)).trans_eq v.symm)⟩
  refine ⟨L, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, _, e, f2, Nat.pos_of_ne_zero e0, by rw [m, mul_pow, hη, hπ, map_mul, map_pow], un,
    (uniformBounds ℚ L f2 σ _ _ i ⟨hx.1.algebraMap_comp, (comapIffValuation_9 _).2 ?_, fun P a b => (comapIffValuation_10 _).2 ?_⟩).2.2.2.1 _ un, fun δ h => hL ▸ eta K Ω O _ _ δ etaleLam h⟩
  · rw [Function.comp_apply, ← IsScalarTower.algebraMap_apply]
    exact (comapIffValuation_9 _).1 hx.2.1
  · rw [MvPolynomial.aeval_algebraMap_apply, ← IsScalarTower.algebraMap_apply]
    exact (comapIffValuation_10 _).1 (hx.2.2 P a b)

variable [Fintype τ] [DecidableEq τ] [Fintype κ] [DecidableEq κ] (E : IntermediateField ℚ Ω) {u : τ → K} (hE : ∀ z, z ∈ E ↔ IsAlgebraic (Algebra.adjoin ℚ (Set.range (algebraMap K Ω ∘ u))) z)
include hE
theorem valuationLtIsAlgebraic (uniformBounds : UniformBounds.UpdateSubringCondition) [Algebra.IsAlgebraic K Ω] (fg : UniformBounds.IntermediateFieldCharZeroCondition ℚ K) {w : κ → K} {i : τ} (h : UniformBounds.IsTranscendenceBasisValuation ℚ (O.comap (algebraMap K Ω)) (Sum.elim u w) (.inl i)) : (∀ j, (algebraMap K Ω ∘ w) j ∈ O) ∧
    (∀ P : MvPolynomial κ E, (∀ α, algebraMap E Ω (P.coeff α) ∈ O) → O.valuation (MvPolynomial.aeval (algebraMap K Ω ∘ w) P) < 1 → ∀ α, O.valuation (algebraMap E Ω (P.coeff α)) < 1) ∧
      Algebra.IsAlgebraic (Algebra.adjoin E (Set.range (algebraMap K Ω ∘ w))) Ω := by
  obtain ⟨⟨-, ok⟩, m, -⟩ := uniformBounds ℚ K fg _ _ _ _ h
  refine ⟨fun j => m (.inr j), fun P c l α => ?_, ⟨fun z => ?_⟩⟩
  · obtain ⟨P, rfl⟩ := mvPolynomialEqT (O.toSubring.comap (algebraMap E Ω)) c
    rw [MvPolynomial.coeff_map]
    refine algebraicIndependentIdentity (k := ℚ) (u := algebraMap K Ω ∘ u) (w := algebraMap K Ω ∘ w) (fun c => IsScalarTower.algebraMap_apply ℚ K Ω c ▸ ok c) (fun j => m (.inl j)) (fun j => m (.inr j)) i
      ((_root_.map_ne_zero _).2 (h.1.1.ne_zero (.inl i))) ((comapIffValuation_9 _).1 h.2.1) (fun Q a b => ?_) ((algebraMap E Ω).comp (Subring.subtype _)) (fun a => a.2) (fun a => (hE _).1 a.1.2) P
      (by rwa [MvPolynomial.aeval_def, MvPolynomial.eval₂_map] at l) α
    rw [← Sum.comp_elim, MvPolynomial.aeval_algebraMap_apply]
    exact (comapIffValuation_10 _).1 (h.2.2 Q a b)
  · refine IsAlgebraic.tower_top_of_subalgebra_le (B := (Algebra.adjoin E (Set.range (algebraMap K Ω ∘ w))).restrictScalars ℚ) (Algebra.adjoin_le ?_)
      ((h.1.algebraMap_comp (A := Ω)).isAlgebraic.isAlgebraic z)
    rintro _ ⟨j | j, rfl⟩
    · exact (Algebra.adjoin E _).algebraMap_mem ⟨_, (hE _).2 (isAlgebraic_algebraMap (⟨_, Algebra.subset_adjoin ⟨j, rfl⟩⟩ : Algebra.adjoin ℚ (Set.range (algebraMap K Ω ∘ u))))⟩
    · exact Algebra.subset_adjoin (R := E) ⟨j, rfl⟩

theorem algebraMapMemEval (existsMvPolynomialTotalDegree : UniformBounds.IsIntegralComapCondition) [IsGalois K Ω] (fg : UniformBounds.IntermediateFieldCharZeroCondition ℚ K) {x : τ ⊕ κ → K} {i : τ ⊕ κ} (h : UniformBounds.IsTranscendenceBasisValuation ℚ (O.comap (algebraMap K Ω)) x i) (un : UniformBounds.IooCarrierCondition (O.comap (algebraMap K Ω)) (x i))
    (algebraMapInl_3 : ∀ j, algebraMap K Ω (x (.inl j)) ∈ E) {w : κ → Ω} (cardSubmodule : ∀ j, algebraMap K Ω (x (.inr j)) = w j) (hw : ∀ j, w j ∈ O)
    (G : ∀ P : MvPolynomial κ E, (∀ α, algebraMap E Ω (P.coeff α) ∈ O) → O.valuation (MvPolynomial.aeval w P) < 1 → ∀ α, O.valuation (algebraMap E Ω (P.coeff α)) < 1)
    (V : Subring E) (hV : ∀ a, a ∈ V ↔ algebraMap E Ω a ∈ O ∧ algebraMap E Ω a ∈ (algebraMap K Ω).fieldRange) (ev : MvPolynomial κ V →+* Ω)
    (he : ∀ P, ev P = MvPolynomial.aeval w (MvPolynomial.map V.subtype P)) :
    ∃ (θ : Ω) (χ : (MvPolynomial κ V)[X]), χ.Monic ∧ Irreducible (χ.map (MvPolynomial.map V.subtype)) ∧ χ.eval₂ ev θ = 0 ∧ O.valuation ((derivative χ).eval₂ ev θ) = 1 ∧
      ∀ s, algebraMap K Ω s ∈ O → algebraMap K Ω s ∈ detLog O (eval₂RingHom ev θ) := by
  obtain ⟨θ, χ₀, top, m, z, c, d⟩ := (existsMvPolynomialTotalDegree ℚ K fg _ _ x i h).2 un
  have overSpec : ∀ a : E, (∀ (s : Ω →+* Ω) (s' : E →+* E), (∀ y ∈ (algebraMap K Ω).fieldRange, s y = y) → (∀ a, algebraMap E Ω (s' a) = s (algebraMap E Ω a)) → s' a = a) →
      algebraMap E Ω a ∈ (algebraMap K Ω).fieldRange := fun a g => (InfiniteGalois.mem_range_algebraMap_iff_fixed (algebraMap E Ω a)).2 fun s => by
    obtain ⟨s', hs⟩ : ∃ s' : Ω →+* Ω, ∀ y, s' y = s y := ⟨s.toRingEquiv.toRingHom, fun _ => rfl⟩
    have fx : ∀ y, s' (algebraMap K Ω y) = algebraMap K Ω y := fun y => (hs _).trans (s.commutes y)
    have st : ∀ b : E, s' (algebraMap E Ω b) ∈ E := fun b => (hE _).2 (by
      rw [show algebraMap K Ω ∘ u = s' ∘ algebraMap K Ω ∘ u from funext fun j => (fx _).symm]
      exact push s' ((hE _).1 b.2))
    exact (hs _).symm.trans (congrArg Subtype.val (g s' ((s'.comp (algebraMap E Ω)).codRestrict E st) (by rintro _ ⟨y, rfl⟩; exact fx y) fun _ => rfl))
  have hL : ∀ N : Subfield Ω, (∀ j, algebraMap K Ω (x j) ∈ N) → ∀ c : adjoin ℚ (Set.range x), algebraMap _ Ω c ∈ N := fun N n c =>
    (Subfield.closure_le (t := N.comap (algebraMap K Ω))).2 (by
      rintro _ (⟨r, rfl⟩ | ⟨j, rfl⟩)
      exacts [SubfieldClass.ratCast_mem (N.comap (algebraMap K Ω)) r, n j]) c.2
  obtain ⟨θ', χ, c1, c2, c3Impl, ofNatCond, ofNatCond_2⟩ := sMemEval hw G _ V hV ev he (fun j => ⟨_, cardSubmodule j⟩) overSpec (hL _ (Sum.forall.2 ⟨fun j => Subfield.subset_closure (Or.inl ⟨⟨_, algebraMapInl_3 j⟩, ⟨_, rfl⟩, rfl⟩),
    fun j => Subfield.subset_closure (Or.inr ⟨j, (cardSubmodule j).symm⟩)⟩)) (θ := algebraMap K Ω θ) ⟨θ, rfl⟩ (χ₀ := χ₀)
    ⟨m, by rw [aeval_algebraMap_apply, z, map_zero], c, by rw [aeval_algebraMap_apply]; exact (comapIffValuation_10 _).1 d⟩
  exact ⟨θ', χ, c1, c2, c3Impl, ofNatCond, fun s => ofNatCond_2 _ ((adjoin_simple_le_iff (K := (adjoin _ {algebraMap K Ω θ}).comap (IsScalarTower.toAlgHom (adjoin ℚ (Set.range x)) K Ω))).2
    (mem_adjoin_simple_self _ (algebraMap K Ω θ)) (top.ge trivial))⟩
end tower
end ProjectiveVarieties.B.CharZeroSubmoduleCondition
