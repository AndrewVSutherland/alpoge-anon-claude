import P.TranscendenceValuations.SeparableDerivations.DEqAdd
import P.TranscendenceValuations.ResidueMaps.TransitionMap
set_option autoImplicit false

namespace UniformPoints.InvLeOneAdjoinSpanTheory.C
open IntermediateField Set UniformBounds UniformBoundedness.ReductionModP.J
variable {k K M σ : Type} [Field k] [Field K] [Field M] [Algebra k M] (δ : Derivation k M M) {f g y : M}
theorem algebraicIndependentEqZero {F : Type} [Field F] [CharZero F] [Algebra F M] (h : ∀ c, δ (algebraMap F M c) = 0) (n : δ f ≠ 0) : Transcendental F f := fun a => by
  have e : ∀ p : Polynomial F, δ (Polynomial.aeval f p) = Polynomial.aeval f p.derivative * δ f := fun p => by
    induction p using Polynomial.induction_on' with
    | add p q a b => simp only [map_add, a, b, add_mul]
    | monomial n c =>
      rw [Polynomial.aeval_monomial, Polynomial.derivative_monomial, Polynomial.aeval_monomial, δ.leibniz, δ.leibniz_pow, h, map_mul, map_natCast]
      simp only [smul_eq_mul, nsmul_eq_mul]
      ring
  exact mul_ne_zero ((minpoly.irreducible a.isIntegral).separable.aeval_derivative_ne_zero (minpoly.aeval F f)) n (by rw [← e, minpoly.aeval, map_zero])
theorem valGt (a : f ≠ 0) (b : g ≠ 0) : δ (f * g) / (f * g) = δ f / f + δ g / g := by
  rw [δ.leibniz, smul_eq_mul, smul_eq_mul, div_add_div _ _ a b, add_comm, mul_comm g]
theorem mvPolynomialInProof_15 (a : f ≠ 0) (n : ℤ) : δ (f ^ n) / f ^ n = n * (δ f / f) := by
  rw [δ.leibniz_zpow, zpow_sub_one₀ a, smul_eq_mul, zsmul_eq_mul, div_eq_iff (zpow_ne_zero n a)]
  ring
theorem mvPolynomialPolynomial (s : Finset σ) {f : σ → M} (a : ∀ i, f i ≠ 0) : δ (∏ i ∈ s, f i) / ∏ i ∈ s, f i = ∑ i ∈ s, δ (f i) / f i := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s n ih => rw [Finset.prod_cons, Finset.sum_cons, valGt δ (a i) (Finset.prod_ne_zero_iff.2 fun i _ => a i), ih]
theorem valuationBound_14 {I : ValuationSubring M} [IsDiscreteValuationRing I] (un : IooCarrierCondition I y⁻¹) (f : M) : ∃ c : ℕ, I.valuation f ≤ I.valuation y ^ c := by
  by_cases m : f ∈ I
  · exact ⟨0, ((I.valuation_le_one_iff _).2 m).trans_eq (pow_zero _).symm⟩
  have pairIdentity : f ≠ 0 := fun e => m (e ▸ zero_mem I)
  obtain ⟨ϖ, p⟩ := IsDiscreteValuationRing.exists_irreducible I
  obtain ⟨n, a⟩ := IsDiscreteValuationRing.associated_pow_irreducible (x := (⟨f⁻¹, (I.mem_or_inv_mem f).resolve_left m⟩ : I)) (fun e => inv_ne_zero pairIdentity (congrArg Subtype.val e)) p
  obtain ⟨u, e⟩ := a.dvd.trans (pow_dvd_pow_of_dvd (Ideal.mem_span_singleton.1 (p.maximalIdeal_eq ▸
    (I.valuation_lt_one_iff ⟨y⁻¹, (I.valuation_le_one_iff _).1 un.2.1.le⟩).2 un.2.1)) n)
  replace e : y⁻¹ ^ n = f⁻¹ * u := congrArg Subtype.val e
  rw [eq_inv_mul_iff_mul_eq₀ pairIdentity, inv_pow, mul_inv_eq_iff_eq_mul₀ (pow_ne_zero n (inv_eq_zero.not.1 un.1))] at e
  exact ⟨n, by rw [e, map_mul, map_pow]; exact mul_le_of_le_one_left' (I.valuation_le_one u)⟩
theorem trdegBound_3 {A B : Type} [Field A] [Field B] [Algebra A M] [Algebra B M] [Algebra B K] [Algebra K M] [IsScalarTower B K M] (ty : Transcendental K y)
    (n : ¬ Algebra.IsAlgebraic B K) (f : A →+* B) (h : ∀ x, algebraMap A M x = algebraMap B M (f x)) : 2 ≤ Algebra.trdeg A M := by
  let _ := f.toAlgebra
  have : IsScalarTower A B M := .of_algebraMap_eq h
  have := Algebra.transcendental_iff_not_isAlgebraic.2 n
  have : Algebra.Transcendental K M := ⟨y, ty⟩
  rw [← trdeg_add_eq A B, ← trdeg_add_eq B K, ← one_add_one_eq_two]
  exact le_add_left (add_le_add (Cardinal.one_le_iff_pos.2 (trdeg_pos _ _)) (Cardinal.one_le_iff_pos.2 (trdeg_pos _ _)))
variable [CharZero k] [Fintype σ] [DecidableEq σ]
theorem centerInvariant (vEqZero : MatrixIsHomogeneousCondition) (natDegreeBound : UpdateSubringCondition) {z ξ : σ → M} {E : σ → Derivation k M M} (isHomogeneousIdentity : subringInProof_4 z E) (n : evalInProof E ξ ≠ 0) (x0 : ∀ i, ξ i ≠ 0) {a : σ → ℤ} (ha : ∀ i, δ (ξ i) / ξ i = a i)
    {j : σ} (evalFderiv : a j ≠ 0) (s : ℤ) : ∃ O π, KillKillData k O ∧ IooCarrierCondition O π ∧ (∀ f ≠ 0, ∀ r : ℤ, δ f / f = r → (r ≠ 0 → O.valuation f ≠ 1) ∧ (r = s → 1 ≤ O.valuation f)) ∧
      ∀ u, (∀ i, u i ∈ O) → O.valuation (evalInProof E u) ≤ O.valuation π * O.valuation (evalInProof E ξ / ∏ i, ξ i) := by
  have := zeroLocusGt k M
  obtain ⟨N, b, inlInr_2, b0Impl, bs, hN⟩ : ∃ (N : Matrix σ σ ℤ) (b : ℤ), N.det ≠ 0 ∧ b ≠ 0 ∧ s * b ≤ 0 ∧ ∀ i, ∑ l, N l i * a l = if j = i then b else 0 := by
    obtain ⟨ε, e0, e⟩ : ∃ ε ≠ (0 : ℤ), s * (ε * a j) ≤ 0 := (le_total (s * a j) 0).elim (fun h => ⟨1, one_ne_zero, by linarith⟩) fun h => ⟨-1, by decide, by linarith⟩
    have d : (Matrix.updateRow 1 j a).det = a j := by rw [← Matrix.cramer_transpose_apply, Matrix.transpose_one, Matrix.cramer_one]; rfl
    refine ⟨ε • (Matrix.updateRow 1 j a).adjugate, ε * a j, ?_, mul_ne_zero e0 evalFderiv, e, fun i => ?_⟩
    · rw [Matrix.det_smul, Matrix.det_adjugate, d]
      exact mul_ne_zero (pow_ne_zero _ e0) (pow_ne_zero _ evalFderiv)
    · have := congrFun₂ (Matrix.mul_adjugate (Matrix.updateRow 1 j a)) j i
      rw [Matrix.mul_apply, Matrix.updateRow_self, d] at this
      simp only [Matrix.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, mul_comm (Matrix.adjugate _ _ _), this, Matrix.one_apply, mul_ite, mul_one, mul_zero]
  obtain ⟨η, h0, hη⟩ : ∃ η : σ → M, (∀ i, η i ≠ 0) ∧ ∀ (d : Derivation k M M) i, d (η i) / η i = ∑ l, N l i * (d (ξ l) / ξ l) :=
    ⟨fun i => ∏ l, ξ l ^ N l i, fun i => Finset.prod_ne_zero_iff.2 fun l _ => zpow_ne_zero _ (x0 l), fun d i =>
      (mvPolynomialPolynomial d _ fun l => zpow_ne_zero _ (x0 l)).trans (Finset.sum_congr rfl fun l _ => mvPolynomialInProof_15 d (x0 l) _)⟩
  have he : ∀ i, δ (η i) / η i = (if j = i then b else 0 : ℤ) := fun i => by simp only [hη, ha, ← hN, Int.cast_sum, Int.cast_mul]
  have hj : δ (η j) / η j = b := by rw [he, ite_eq_left rfl]
  have hi : ∀ i ≠ j, δ (η i) = 0 := fun i q => (div_eq_zero_iff.1 (by rw [he, ite_eq_right q.symm, Int.cast_zero])).resolve_right (h0 i)
  have e : evalInProof E η = (∏ i, η i) * (evalInProof E ξ / (∏ i, ξ i) * N.det) := by
    rw [div_eq_inv_mul, ← Finset.prod_inv_distrib, evalInProof, evalInProof, ← Matrix.det_mul_row, Int.cast_det, ← Matrix.det_mul, ← Matrix.det_mul_row]
    exact congrArg _ (Matrix.ext fun s i => ((div_eq_iff (h0 i)).1 (hη (E s) i)).trans ((mul_comm _ _).trans (congrArg _ (Finset.sum_congr rfl fun l _ =>
      (mul_comm _ _).trans (congrArg (· * _) (div_eq_inv_mul _ _))))))
  have tb := UniformBounds.IsAlgebraicFieldHomCongrTheory.subalgebraInProof_3.isTranscendenceBasisInProof_5 isHomogeneousIdentity.tb (D := E) (h := η) (e ▸ mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => h0 i)
    (mul_ne_zero (div_ne_zero n (Finset.prod_ne_zero_iff.2 fun i _ => x0 i)) (Int.cast_ne_zero.2 inlInr_2)))
  obtain ⟨F, hF⟩ : ∃ F : IntermediateField k M, ∀ f, f ∈ F ↔ δ f = 0 :=
    ⟨{ carrier := {f | δ f = 0}
       mul_mem' := fun {f g} (p : _ = _) (q : _ = _) => (δ.leibniz f g).trans (by rw [p, q, smul_zero, smul_zero, add_zero])
       add_mem' := fun {f g} (p : _ = _) (q : _ = _) => (map_add δ f g).trans (by rw [p, q, add_zero])
       algebraMap_mem' := δ.map_algebraMap
       inv_mem' := fun f (p : _ = _) => (δ.leibniz_inv f).trans (by rw [p, smul_zero]) }, fun _ => .rfl⟩
  obtain ⟨O, -, t1, un⟩ := valuationEqOne_42 (f := (Polynomial.aeval (R := F) (η j)).toRingHom) (transcendental_iff_injective.1 (algebraicIndependentEqZero δ (fun c => (hF _).1 c.2) fun z =>
    b0Impl (Int.cast_eq_zero.1 (hj.symm.trans (by rw [z, zero_div]))))) Polynomial.prime_X
  replace t1 : O.valuation (η j) < 1 := by simpa using t1
  replace un : ∀ f ≠ 0, δ f = 0 → O.valuation f = 1 := fun f p q => by
    simpa using un (.C ⟨f, (hF f).2 q⟩) fun d => p (congrArg Subtype.val (Polynomial.coeff_C_zero.symm.trans (Polynomial.X_dvd_iff.1 d)))
  obtain ⟨comapInProof, -, ⟨π, isUnitMemMaximalIdeal⟩, -, lt, -⟩ := natDegreeBound k M isHomogeneousIdentity.fg σ O η j ⟨tb, t1, fun P p q => un _ (mt (algebraicIndependent_iff.1 tb.1 P) p) ((hF _).1 (by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
    exact sum_mem fun d m => mul_mem (F.algebraMap_mem _) (prod_mem fun i w => pow_mem ((hF _).2 (hi i fun z => q ((MvPolynomial.mem_vars_iff_mem_support j).2 ⟨d, m, z ▸ w⟩))) _)))⟩
  obtain ⟨⟨Δ, hHasFiniteSupportIdentity, -⟩, ch⟩ := vEqZero k M isHomogeneousIdentity.fg σ η tb
  have psImpl : ∀ f ≠ 0, 0 < O.valuation f := fun f => (Valuation.pos_iff _).2
  refine ⟨O, π, comapInProof, isUnitMemMaximalIdeal, fun f p r h => ?_, fun u m => ?_⟩
  · have w := mul_ne_zero (zpow_ne_zero b p) (zpow_ne_zero (-r) (h0 j))
    have := un _ w ((div_eq_zero_iff.1 (by rw [valGt δ (left_ne_zero_of_mul w) (right_ne_zero_of_mul w), mvPolynomialInProof_15 δ p, mvPolynomialInProof_15 δ (h0 j), h, hj, Int.cast_neg]; ring)).resolve_right w)
    rw [map_mul, map_zpow₀, map_zpow₀, zpow_neg, mul_inv_eq_one₀ (zpow_pos (psImpl _ (h0 j)) r).ne'] at this
    refine ⟨fun q z => q ((zpow_eq_one_iff_right₀ zero_le t1.ne).1 (by rw [← this, z, one_zpow])), fun q => not_lt.1 fun z => ?_⟩
    refine (zpow_lt_one₀ (psImpl f p) z (mul_self_pos.2 b0Impl)).not_ge ?_
    rw [zpow_mul, this, ← zpow_mul, q]
    exact one_le_zpow_of_nonpos₀ (psImpl _ (h0 j)) t1.le bs
  · have := isUnitMemMaximalIdeal.2.2 _ ((lt Δ hHasFiniteSupportIdentity u).2 m)
    rw [(ch z E isHomogeneousIdentity).2 Δ hHasFiniteSupportIdentity u, e, map_mul, map_mul, map_mul, map_prod, Finset.prod_eq_single j (fun i _ q => un _ (h0 i) (hi i q)) fun q => (q (Finset.mem_univ j)).elim,
      un _ (Int.cast_ne_zero.2 inlInr_2) (δ.map_intCast _), mul_one, mul_right_comm, ← map_mul, mul_comm (η j)]
    exact mul_le_mul' this le_rfl
variable [Algebra k K] [Algebra K M] [IsScalarTower k K M] {R : ℕ → Submodule k K} {c : ℕ}
omit [CharZero k] in
theorem zMemRange (ty : Transcendental K y) {n : ℕ} {g : K} (h : algebraMap K M g * y ^ n ∈ Submodule.span k {f | ∃ a ≤ c, ∃ g ∈ R a, f = algebraMap K M g * y ^ a}) : g ∈ R n := by
  obtain ⟨p, e, m⟩ : ∃ p : Polynomial K, Polynomial.aeval y p = algebraMap K M g * y ^ n ∧ p.coeff n ∈ R n := by
    refine Submodule.span_induction (p := fun f _ => ∃ p : Polynomial K, Polynomial.aeval y p = f ∧ p.coeff n ∈ R n) ?_ ⟨0, map_zero _, zero_mem _⟩ ?_ ?_ h
    · rintro _ ⟨a, -, g, m, rfl⟩
      refine ⟨.monomial a g, Polynomial.aeval_monomial _, ?_⟩
      rw [Polynomial.coeff_monomial]
      split_ifs with q
      exacts [q ▸ m, zero_mem _]
    · rintro _ _ - - ⟨p, rfl, a⟩ ⟨q, rfl, b⟩
      exact ⟨p + q, map_add _ _ _, Polynomial.coeff_add p q n ▸ add_mem a b⟩
    · rintro t _ - ⟨p, rfl, a⟩
      exact ⟨algebraMap k K t • p, by rw [map_smul, algebraMap_smul], by rw [Polynomial.coeff_smul, algebraMap_smul]; exact Submodule.smul_mem _ t a⟩
  rwa [transcendental_iff_injective.1 ty (e.trans (Polynomial.aeval_monomial _).symm), Polynomial.coeff_monomial, ite_eq_left rfl] at m
omit [CharZero k] in
theorem starIdentity (ty : Transcendental K y) {S : Set K} (n : ¬ Algebra.IsAlgebraic (adjoin k S) K) {T : Set M} (h : T ⊆ algebraMap K M '' S) : 2 ≤ Algebra.trdeg (adjoin k T) M := by
  have le : adjoin k T ≤ (adjoin k S).map (IsScalarTower.toAlgHom k K M) := adjoin_le_iff.2 (h.trans (image_mono (subset_adjoin k S)))
  let e := (adjoin k S).equivMap (IsScalarTower.toAlgHom k K M)
  exact trdegBound_3 ty n (e.symm.toAlgHom.comp (IntermediateField.inclusion le)).toRingHom fun x => (congrArg Subtype.val (e.apply_symm_apply (IntermediateField.inclusion le x))).symm
variable {z : σ → K} {D : σ → Derivation k K K} {E : Option σ → Derivation k M M} (isHomogeneousIdentity : subringInProof_4 z D) (submoduleZMod : subringInProof_4 (Option.elim · y (algebraMap K M ∘ z)) E)
include isHomogeneousIdentity submoduleZMod
theorem algebraMapIdentity_6 (s : Option σ) (g : K) : E s (algebraMap K M g) = algebraMap K M (s.elim 0 fun b => D b g) := by
  have := isHomogeneousIdentity.totalDegreeEqAeval_2
  refine (differentialEqAevalAeval isHomogeneousIdentity.dual (IsScalarTower.toAlgHom k K M) (E s) g).trans ((Finset.sum_congr rfl fun b _ => congrArg (· * _) (submoduleZMod.dual s (some b))).trans ?_)
  cases s <;> simp
theorem idealSpan_4 : Transcendental K y :=
  have := zeroLocusGt k K
  algebraicIndependentEqZero (E none) (fun g => (algebraMapIdentity_6 isHomogeneousIdentity submoduleZMod none g).trans (map_zero _)) (((submoduleZMod.dual none none).trans (ite_eq_left rfl)).trans_ne one_ne_zero)
theorem colIdentity {f : Option σ → M} {a : Option σ → ℕ} (h : ∀ i, ∃ g, f i = algebraMap K M g * y ^ a i) : ∃ G, y ^ 2 * evalInProof E f = algebraMap K M G * y ^ (1 + ∑ i, a i) := by
  have : ∀ (s : Option σ) i, ∃ x : K, s.elim y (fun _ => 1) * E s (f i) = y ^ a i * algebraMap K M x := fun s i => by
    obtain ⟨g, e⟩ := h i
    rw [e, Derivation.leibniz, Derivation.leibniz_pow, algebraMapIdentity_6 isHomogeneousIdentity submoduleZMod, show E s y = _ from submoduleZMod.dual s none]
    cases s with
    | none => exact ⟨a i * g, by cases a i <;> simp; ring⟩
    | some b => exact ⟨D b g, by simp⟩
  choose x hx using this
  have := (Matrix.det_mul_column _ (.of fun s i => E s (f i))).symm.trans ((congrArg _ (Matrix.ext hx)).trans
    (Matrix.det_mul_row (fun i => y ^ a i) ((algebraMap K M).mapMatrix (.of x))))
  rw [← RingHom.map_det, Finset.prod_pow_eq_pow_sum, Fintype.prod_option] at this
  simp only [Option.elim, Finset.prod_const_one, mul_one] at this
  exact ⟨_, by rw [sq, mul_assoc, evalInProof, this, pow_add, pow_one, mul_comm (algebraMap K M _), mul_assoc]⟩
theorem sMemEval (vEqZero : MatrixIsHomogeneousCondition) (natDegreeBound : UpdateSubringCondition) {𝒱 : Set (ValuationSubring M)} (hV : ∀ O ∈ 𝒱, ∀ g, BoundedByJacobianPower E O 1 g 1 → O.valuation g ≤ O.valuation (y ^ 2)⁻¹)
    (hU : ∀ a g, g ∈ R a ↔ ∀ O ∈ 𝒱, algebraMap K M g * y ^ a ∈ O)
    (hc : ∀ w > 0, ∀ g ∈ R w, ∀ O, KillKillData k O → (∃ a, algebraMap K M a ∉ O) → ∀ π, IooCarrierCondition O π → BoundedByJacobianPower E O w (algebraMap K M g * y ^ w * (y ^ 2)⁻¹ ^ w * π ^ (w - w ⌈/⌉ w)) 1)
    (uniformPoints : ∀ (ξ : Option σ → M) Δ, subringInProof_4 (k := k) ξ Δ → ∀ J ≠ (0 : M), ∀ i₀, 2 ≤ Algebra.trdeg (adjoin k (range fun i => ξ i * Δ i J / J)) M →
      ∃ a ≠ (0 : Option σ → ℤ), ∃ c : ℤ, a i₀ = 0 ∧ ∑ i, (a i : M) * (ξ i * Δ i J / J) = c)
    (al : Algebra.IsAlgebraic (adjoin k (Submodule.span k {f | ∃ a ≤ c, ∃ g ∈ R a, f = algebraMap K M g * y ^ a} : Set M)) M) :
    ∃ m ≤ 2 * (1 + (Fintype.card σ + 1) * c), 0 < m ∧ R m ≠ ⊥ ∧ Algebra.IsAlgebraic (adjoin k {a | ∃ g ∈ R m, ∃ g' ∈ R m, a = g / g'}) K := by
  have y0Impl : y ≠ 0 := submoduleZMod.tb.1.ne_zero none
  rw [isAlgebraic_adjoin_iff_top, Algebra.adjoin_span] at al
  obtain ⟨ξ, tb, hξ⟩ : ∃ ξ : Option σ → M, IsTranscendenceBasis k ξ ∧ ∀ i, ∃ a ≤ c, ∃ g ∈ R a, ξ i = algebraMap K M g * y ^ a := by
    obtain ⟨t, s, h⟩ := exists_isTranscendenceBasis_subset (R := k) {f | ∃ a ≤ c, ∃ g ∈ R a, f = algebraMap K M g * y ^ a}
    obtain ⟨e⟩ := Cardinal.eq.1 (submoduleZMod.tb.cardinalMk_eq h)
    exact ⟨_, h.comp_equiv e, fun i => s (e i).2⟩
  choose a ac g matrixGeneralLinearGroup_2 e using hξ
  obtain ⟨⟨Δ, hHasFiniteSupportIdentity, -⟩, ch⟩ := vEqZero k M submoduleZMod.fg _ ξ tb
  obtain ⟨n0, ch⟩ := ch _ E submoduleZMod
  have x0 := tb.1.ne_zero
  have optionEquivLeftInProof_2 : ∀ f : Option σ → M, ∀ O ∈ 𝒱, (∀ i, f i ∈ O) → y ^ 2 * evalInProof E f ∈ O := fun f O m h => (O.valuation_le_one_iff _).1 (by
    rw [map_mul]
    exact (mul_le_mul' le_rfl (hV O m _ ⟨f, h, by simp⟩)).trans_eq (by rw [← map_mul, mul_inv_cancel₀ (pow_ne_zero 2 y0Impl), map_one]))
  have sigInProof : ∀ O ∈ 𝒱, ∀ i, ξ i ∈ O := fun O m i => e i ▸ (hU _ _).1 (matrixGeneralLinearGroup_2 i) O m
  have hSigIdentity_2 := fun O m => optionEquivLeftInProof_2 ξ O m (sigInProof O m)
  have J0Impl := mul_ne_zero (pow_ne_zero 2 y0Impl) n0
  obtain ⟨G, hG⟩ := colIdentity isHomogeneousIdentity submoduleZMod fun i => ⟨g i, e i⟩
  generalize hJImpl : y ^ 2 * evalInProof E ξ = J at hSigIdentity_2 J0Impl hG
  generalize hA : 1 + ∑ i, a i = A at hG
  have idealInProof_4 : algebraMap K M (G * G) * y ^ (2 * A) = J * J := by rw [hG, map_mul]; ring
  have subgroupEquiv : G * G ∈ R (2 * A) := (hU _ _).2 fun O m => idealInProof_4 ▸ mul_mem (hSigIdentity_2 O m) (hSigIdentity_2 O m)
  have EvalEvalCondition := left_ne_zero_of_mul (idealInProof_4.trans_ne (mul_ne_zero J0Impl J0Impl))
  have γ : ∀ i, ξ i * Δ i J / J ∈ algebraMap K M '' {a | ∃ g ∈ R (2 * A), ∃ g' ∈ R (2 * A), a = g / g'} := fun i => by
    have u : y ^ 2 * evalInProof E (Function.update ξ i J) = J * Δ i J := by
      rw [ch Δ hHasFiniteSupportIdentity, ← mul_assoc, hJImpl]
      refine congrArg _ ((congrArg _ (Matrix.ext fun s l => ?_)).trans ((Matrix.cramer_apply 1 (fun s => Δ s J) i).symm.trans (by rw [Matrix.cramer_one]; rfl)))
      rcases eq_or_ne l i with rfl | q
      · simp
      · simp [q, hHasFiniteSupportIdentity.dual, Matrix.one_apply]
    obtain ⟨H, hH⟩ := colIdentity isHomogeneousIdentity submoduleZMod (f := Function.update ξ i J) (a := Function.update a i A) fun l => by
      rcases eq_or_ne l i with rfl | q
      · exact ⟨G, by simp [← hG]⟩
      · exact ⟨g l, by simp [q, ← e]⟩
    have s : a i + (1 + ∑ l, Function.update a i A l) = 2 * A := by
      have := Finset.add_sum_erase _ a (Finset.mem_univ i)
      rw [Finset.sum_update_of_mem (Finset.mem_univ i), Finset.sdiff_singleton_eq_erase]
      omega
    have w : ξ i * (J * Δ i J) = algebraMap K M (g i * H) * y ^ (2 * A) := by rw [← u, hH, e i, map_mul, ← s, pow_add]; ring
    refine ⟨_, ⟨g i * H, (hU _ _).2 fun O m => w ▸ mul_mem (sigInProof O m i) (u ▸ optionEquivLeftInProof_2 _ O m ((Function.forall_update_iff ξ fun _ x => x ∈ O).2 ⟨hSigIdentity_2 O m, fun l _ => sigInProof O m l⟩)), _, subgroupEquiv, rfl⟩, ?_⟩
    rw [map_div₀, div_eq_div_iff EvalEvalCondition J0Impl]
    refine mul_right_cancel₀ (pow_ne_zero (2 * A) y0Impl) ?_
    linear_combination -(ξ i * Δ i J) * idealInProof_4 - J * w
  refine ⟨2 * A, Nat.mul_le_mul_left 2 (hA ▸ Nat.add_le_add_left (by simpa using Finset.sum_le_card_nsmul Finset.univ a c fun i _ => ac i) 1), by omega,
    (Submodule.ne_bot_iff _).2 ⟨_, subgroupEquiv, (map_ne_zero _).1 EvalEvalCondition⟩, by_contra fun sumLeMul => ?_⟩
  obtain ⟨i, algebraicIndependentElim⟩ : ∃ i, a i ≠ 0 := not_forall.1 fun q => n0 (Matrix.det_eq_zero_of_row_eq_zero none fun i => by
    rw [Matrix.of_apply, e i, q i, pow_zero, mul_one, algebraMapIdentity_6 isHomogeneousIdentity submoduleZMod]
    exact map_zero _)
  obtain ⟨b, b0Impl, s, bi, hs⟩ := uniformPoints ξ Δ hHasFiniteSupportIdentity J J0Impl i (starIdentity (idealSpan_4 isHomogeneousIdentity submoduleZMod) sumLeMul (range_subset_iff.2 γ))
  obtain ⟨j, bjImpl⟩ := Function.ne_iff.1 b0Impl
  obtain ⟨θ, hθ⟩ : ∃ θ : Derivation k M M, ∀ f, θ f = ∑ i, b i * ξ i * Δ i f :=
    ⟨∑ i, ((b i : M) * ξ i) • Δ i, fun f => (congrFun (map_sum (Derivation.coeFnAddMonoidHom (R := k) (A := M) (M := M)) _ _) f).trans (Finset.sum_apply _ _ _)⟩
  have t1 : ∀ i, θ (ξ i) / ξ i = b i := fun i => by simp [hθ, hHasFiniteSupportIdentity.dual, x0 i]
  have t2 : θ J / J = s := by simp only [hθ, Finset.sum_div, ← hs, mul_assoc, mul_div_assoc]
  have p0 : ∏ i, ξ i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => x0 i
  have q0 := mul_ne_zero p0 (zpow_ne_zero (-1) J0Impl)
  obtain ⟨O, π, comapInProof, un, hvImpl, hl⟩ := centerInvariant θ vEqZero natDegreeBound submoduleZMod n0 x0 t1 bjImpl (b i + a i * (∑ i, b i - s))
  have one := (hvImpl _ (mul_ne_zero (x0 i) (zpow_ne_zero (a i) q0)) _ (by
    rw [valGt θ (x0 i) (zpow_ne_zero _ q0), mvPolynomialInProof_15 θ q0, valGt θ p0 (zpow_ne_zero _ J0Impl), mvPolynomialPolynomial θ _ x0, mvPolynomialInProof_15 θ J0Impl, t2]
    simp only [t1]
    push_cast
    ring)).2 rfl
  have tendstoGtAtTop := mul_ne_zero (zpow_ne_zero (a i) (x0 j)) (zpow_ne_zero (-a j) (x0 i))
  have oneLtValuation := (hvImpl _ tendstoGtAtTop (a i * b j) (by
    rw [valGt θ (left_ne_zero_of_mul tendstoGtAtTop) (right_ne_zero_of_mul tendstoGtAtTop), mvPolynomialInProof_15 θ (x0 j), mvPolynomialInProof_15 θ (x0 i), t1, t1, bi]
    simp)).1 (mul_ne_zero (Int.natCast_ne_zero.2 algebraicIndependentElim) bjImpl)
  rw [show ξ j ^ (a i : ℤ) * ξ i ^ (-a j : ℤ) = algebraMap K M (g j ^ a i / g i ^ a j) by
    rw [zpow_neg, zpow_natCast, zpow_natCast, e i, e j, mul_pow, mul_pow, ← pow_mul, ← pow_mul', ← div_eq_mul_inv, mul_div_mul_right _ _ (pow_ne_zero _ y0Impl), map_div₀,
      map_pow, map_pow]] at oneLtValuation tendstoGtAtTop
  obtain ⟨u, valuationSubringInProof_7, h⟩ := hc _ (Nat.pos_of_ne_zero algebraicIndependentElim) (g i) (matrixGeneralLinearGroup_2 i) O comapInProof (not_forall.1 fun q => oneLtValuation (((O.valuation_le_one_iff _).2 (q _)).antisymm (by
    rw [← inv_le_one₀ ((Valuation.pos_iff _).2 tendstoGtAtTop), ← map_inv₀, ← map_inv₀]
    exact (O.valuation_le_one_iff _).2 (q _)))) π un
  replace h := h.trans ((one_mul _).trans_le (pow_le_pow_left' (hl u valuationSubringInProof_7) _))
  rw [← e, show a i ⌈/⌉ a i = 1 by simpa using smul_ceilDiv (Nat.pos_of_ne_zero algebraicIndependentElim) (1 : ℕ), show (y ^ 2)⁻¹ = (∏ i, ξ i) * J ^ (-1 : ℤ) * (evalInProof E ξ / ∏ i, ξ i) by
    rw [← hJImpl, zpow_neg_one]; field_simp, mul_pow, ← mul_assoc, map_mul, map_mul, ← zpow_natCast (_ * _), map_pow, map_pow, mul_pow, ← pow_sub_one_mul algebraicIndependentElim (O.valuation π),
    mul_comm, mul_assoc, mul_le_mul_iff_right₀ (pow_pos ((Valuation.pos_iff _).2 un.1) _), mul_le_mul_iff_left₀ (pow_pos ((Valuation.pos_iff _).2 (div_ne_zero n0 p0)) _)] at h
  exact (h.trans_lt un.2.1).not_ge one
end UniformPoints.InvLeOneAdjoinSpanTheory.C
