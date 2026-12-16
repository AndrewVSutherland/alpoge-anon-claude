import P.SpecialClosureComplexity.AuxiliaryModularForms.AckBound

set_option autoImplicit false
noncomputable section
namespace PureShimura.E7
open Matrix Complex PureShimura.L PureShimura.SpecialClosureComplexity PureShimura.E.TraceCompCommExtIffMulVecTheory PureShimura.Top.U Module Filter Topology PureShimura.AdelicGaloisAction MvPolynomial
open PureShimura.E.IsRegularIsAdicCompleteCondition hiding algebraMapIdentity_2 mapMatrixIdentity
open scoped PureShimura.E.IsRegularIsAdicCompleteCondition
open E (snocLast DualCondition subringInProof_13 canonicalHeights_3 subfieldInProof_2)
variable {n : ℕ} {L : LieLattice n}
section
variable {K : Type} [Field K] {𝒮 : Set (FlipCondition n K)} {g g' ε H : FlipCondition n K} {z : K} {b : MatrixMvPolynomialCondition n K}
def ZcImpl (𝒮 : Set (FlipCondition n K)) (g : FlipCondition n K) : Prop := ∀ Q : MvPolynomial (Fin n × Fin n) K,
  (∀ a ∈ 𝒮, eval (fun i => a i.1 i.2) Q = 0) → eval (fun i => g i.1 i.2) Q = 0
theorem evalIdentity_463 (φ : FlipCondition n K →ₗ[K] K) : ∃ Q : MvPolynomial (Fin n × Fin n) K, ∀ a : FlipCondition n K, eval (fun i => a i.1 i.2) Q = φ a :=
  ⟨∑ i, ∑ j, X (i, j) * C (φ (single i j 1)), fun a => by
    conv_rhs => rw [matrix_eq_sum_single a]
    simp only [map_sum, map_mul, eval_X, eval_C]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [← smul_eq_mul, ← map_smul, smul_single, smul_eq_mul, mul_one]⟩
theorem ZcImpl.natDegreeNeEval (h : ZcImpl 𝒮 g) {W : Submodule K (FlipCondition n K)} (e : ∀ a ∈ 𝒮, a ∈ W) : g ∈ W :=
  (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff W g).1 fun φ u => by
    obtain ⟨Q, q⟩ := evalIdentity_463 φ
    exact (q g).symm.trans (h Q fun a m => (q a).trans ((Submodule.mem_dualAnnihilator φ).1 u a (e a m)))
theorem ZcImpl.map (h : ZcImpl 𝒮 g) (f : FlipCondition n K →ₗ[K] FlipCondition n K) (c : FlipCondition n K) {𝒯 : Set (FlipCondition n K)} (e : ∀ a ∈ 𝒮, f a + c ∈ 𝒯) :
    ZcImpl 𝒯 (f g + c) := fun Q u => by
  obtain ⟨Q', q⟩ : ∃ Q' : MvPolynomial (Fin n × Fin n) K, ∀ a : FlipCondition n K,
      eval (fun i => a i.1 i.2) Q' = eval (fun i => (f a + c) i.1 i.2) Q := by
    clear u
    induction Q using MvPolynomial.induction_on with
    | C t => exact ⟨C t, fun _ => by simp only [eval_C]⟩
    | add p q a b => exact a.elim fun p' a => b.elim fun q' b => ⟨p' + q', fun x => by rw [map_add, map_add, a, b]⟩
    | mul_X p i a =>
      obtain ⟨p', a⟩ := a
      obtain ⟨r, b⟩ := evalIdentity_463 (entryLinearMap K K i.1 i.2 ∘ₗ f)
      exact ⟨p' * (r + C (c i.1 i.2)), fun x => by rw [map_mul, map_mul, map_add, a, b, eval_C, eval_X]; rfl⟩
  exact (q g).symm.trans (h Q' fun a m => (q a).trans (u _ (e a m)))
def epImpl (ε g : FlipCondition n K) : FlipCondition n K := ε * g + (1 - ε)
theorem oneIdentity_100 : epImpl ε 1 = 1 := by rw [epImpl, mul_one, add_sub_cancel]
theorem mulIdentity_376 (i : ε * ε = ε) (c : g * ε = ε * g) : epImpl ε (g * g') = epImpl ε g * epImpl ε g' := by
  have h : ε * g * ε = ε * g := by rw [mul_assoc, c, ← mul_assoc, i]
  simp only [epImpl, mul_add, add_mul, mul_sub, sub_mul, ← mul_assoc, h, i, mul_one, one_mul]
  abel
theorem mulIdentity_808 (i : ε * ε = ε) : ε * epImpl ε g = ε * g := by rw [epImpl, mul_add, mul_sub, ← mul_assoc, i, mul_one, sub_self, add_zero]
theorem mulIdentity_470 (i : ε * ε = ε) (c : g * ε = ε * g) : epImpl ε g * ε = ε * g := by
  rw [epImpl, add_mul, sub_mul, mul_assoc, c, ← mul_assoc, i, one_mul, sub_self, add_zero]
theorem mulAssocAddMulVec (e : ε ∈ prodGt L K) (i : ε * ε = ε) (h : MvPolynomialIsHomogeneousCondition L g) : MvPolynomialIsHomogeneousCondition L (epImpl ε g) := fun x => by
  have a : ∀ y, ε * ad L K y * ε = ε * ad L K y := fun y => by rw [mul_assoc, ← mvPolynomialIff_2.1 e, ← mul_assoc, i]
  rw [epImpl, add_mulVec, ← mulVec_mulVec, addIdentity_2, polynomialEqCastHom e, polynomialEqCastHom (sub_mem (one_mem _) e), add_mul, mul_assoc, h]
  simp only [mul_add, add_mul, mul_sub, sub_mul, ← mul_assoc, a, mul_one, one_mul, ← mvPolynomialIff_2.1 e]
  abel
theorem spectrumLeN (g : FlipCondition n K) : (spectrum K g).ncard ≤ n := by
  classical
  refine (Set.ncard_le_ncard (t := g.charpoly.roots.toFinset) (fun a u => ?_) (Finset.finite_toSet _)).trans ?_
  · exact Multiset.mem_toFinset.2 ((Polynomial.mem_roots g.charpoly_monic.ne_zero).2 (mem_spectrum_iff_isRoot_charpoly.1 u))
  · rw [Set.ncard_coe_finset]
    exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans_eq (by simp))
variable [CharZero K]
def evalGtIdentity (H : FlipCondition n K) (z : K) : FlipCondition n K := 1 + (z - 1) • (2 : K)⁻¹ • (H ^ 2 + H) + (z⁻¹ - 1) • (2 : K)⁻¹ • (H ^ 2 - H)
theorem submoduleEqTop_36 (h : H ^ 3 = H) : ⨆ k, submoduleInProof_3 H k = ⊤ := Submodule.eq_top_iff'.2 fun v => by
  have e : ∀ (k : ℤ) (M : FlipCondition n K), H * M = (k : K) • M → M *ᵥ v ∈ ⨆ k, submoduleInProof_3 H k := fun k M e =>
    Submodule.mem_iSup_of_mem k (addLeN.2 (by rw [mulVec_mulVec, e, smul_mulVec]))
  have := add_mem (e 0 (1 - H ^ 2) (by rw [mul_sub, ← pow_succ', h]; simp)) (Submodule.smul_mem _ (2 : K)⁻¹ (add_mem
    (e 1 (H ^ 2 + H) (by rw [mul_add, ← pow_succ', h, ← sq, add_comm]; simp))
    (e (-1) (H ^ 2 - H) (by rw [mul_sub, ← pow_succ', h, ← sq]; simp))))
  rwa [← add_mulVec, ← smul_mulVec, ← add_mulVec, add_add_sub_cancel, ← two_smul K, inv_smul_smul₀ two_ne_zero, sub_add_cancel,
    one_mulVec] at this
theorem powIdentity_460 (h : H ^ 3 = H) (z : K) (k : ℤ) : ∀ w ∈ submoduleInProof_3 H k, evalGtIdentity H z *ᵥ w = z ^ k • w := fun w u => by
  have e := addLeN.1 u
  have e2 : H ^ 2 *ᵥ w = ((k : K) * k) • w := by rw [sq, ← mulVec_mulVec, e, mulVec_smul, e, smul_smul]
  have e3Impl : ((k * (k - 1) * (k + 1) : ℤ) : K) • w = 0 := by
    have := congrArg (· *ᵥ w) h
    simp only [pow_succ' H 2, ← mulVec_mulVec, e2, mulVec_smul, e, smul_smul] at this
    rw [← sub_eq_zero.2 this, ← sub_smul]
    congr 1
    push_cast
    ring
  rcases smul_eq_zero.1 e3Impl with e3Impl | rfl
  · simp only [evalGtIdentity, add_mulVec, sub_mulVec, smul_mulVec, one_mulVec, e, e2]
    rcases mul_eq_zero.1 (Int.cast_eq_zero.1 e3Impl) with e3Impl | e3Impl
    · rcases mul_eq_zero.1 e3Impl with rfl | e3Impl
      · simp
      · rw [sub_eq_zero.1 e3Impl, zpow_one, Int.cast_one]; module
    · rw [eq_neg_of_add_eq_zero_left e3Impl, _root_.zpow_neg_one, Int.cast_neg, Int.cast_one]; module
  · rw [mulVec_zero, smul_zero]
theorem mulEqOne_46 (h : H ^ 3 = H) (z0 : z ≠ 0) : evalGtIdentity H z * evalGtIdentity H z⁻¹ = 1 := bEqC (submoduleEqTop_36 h) fun k w u => by
  rw [← mulVec_mulVec, powIdentity_460 h _ k w u, mulVec_smul, powIdentity_460 h _ k w u, smul_smul, ← _root_.mul_zpow, inv_mul_cancel₀ z0,
    _root_.one_zpow, one_smul, one_mulVec]
theorem powIdentityCharZero (h : ad L K b ^ 3 = ad L K b) (z0 : z ≠ 0) : MvPolynomialIsHomogeneousCondition L (evalGtIdentity (ad L K b) z) := by
  obtain ⟨s, a, e⟩ := submoduleEqPow (submoduleEqTop_36 h) z0
  rwa [bEqC (submoduleEqTop_36 h) fun k w u => (powIdentity_460 h z k w u).trans (e k w u).symm]
omit [CharZero K] in
theorem mulIdentity_469 (c : Commute H g) : evalGtIdentity H z * g = g * evalGtIdentity H z :=
  ((Commute.one_left g).add_left ((((c.pow_left 2).add_left c).smul_left _).smul_left _)).add_left
    ((((c.pow_left 2).sub_left c).smul_left _).smul_left _)
omit [CharZero K] in
theorem mulIdentity_674 (i : ε * ε = ε) (c : ε * H = H * ε) : epImpl ε (evalGtIdentity H z) = evalGtIdentity (ε * H) z := by
  rw [evalGtIdentity, evalGtIdentity, epImpl, Commute.mul_pow c, sq ε, i]
  simp only [mul_add, mul_sub, mul_smul_comm, mul_one]
  abel
omit [CharZero K] in
theorem mulIdentity_1222 (i : g * g' = 1) : g * evalGtIdentity H z * g' = evalGtIdentity (g * H * g') z := by
  rw [evalGtIdentity, evalGtIdentity, powIdentity_30 i (mul_eq_one_comm.1 i)]
  simp only [mul_add, mul_sub, add_mul, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, i]
omit [CharZero K] in
theorem mapMatrixIdentity_16 {K' : Type} [Field K'] (f : K →+* K') : (evalGtIdentity H z).map f = evalGtIdentity (H.map f) (f z) := Matrix.ext fun i j => by
  simp [evalGtIdentity, one_apply, sq, mul_apply, apply_ite f, map_ofNat]
theorem symplecticGroupMembership {s : Set (MatrixMvPolynomialCondition n ℚ)} {V : adjoinFiniteDimensional n K} (e : ∀ v ∈ s, subIffIdeal K v ∈ V) : ∀ v ∈ Submodule.span ℚ s, subIffIdeal K v ∈ V :=
  (Submodule.span_le (p := (V.restrictScalars ℚ).comap ((Algebra.linearMap ℚ K).compLeft _))).2 e
theorem yMemV {V : adjoinFiniteDimensional n K} (e : ∀ v, subIffIdeal K v ∈ V) (y : MatrixMvPolynomialCondition n K) : y ∈ V := by
  rw [pi_eq_sum_univ' y]
  exact sum_mem fun i _ => V.smul_mem _ (singleIdentity_27 (R := K) i ▸ e _)
omit [CharZero K] in
theorem mulMemLinearMap (U : adjoinFiniteDimensional n K) : ∃ A : FlipCondition n K, (∀ a, A *ᵥ a ∈ U) ∧ ∀ a ∈ U, A *ᵥ a = a := by
  obtain ⟨f, e⟩ := U.subtype.exists_leftInverse_of_injective U.ker_subtype
  have q := LinearMap.toMatrix'_mulVec (U.subtype ∘ₗ f)
  exact ⟨_, fun a => q a ▸ (f a).2, fun a u => (q a).trans (congrArg Subtype.val (LinearMap.congr_fun e ⟨a, u⟩))⟩
variable (L) in
def fractionRingAlgebraMap (A : FlipCondition n K) : adjoinFiniteDimensional n K where
  carrier := {v | ∃ f : FlipCondition n K →ₗ[K] MatrixMvPolynomialCondition n K, ∀ g, (∀ X ∈ prodGt L K, g * X = X * g) → f (g * A) = g *ᵥ v}
  add_mem' := fun ⟨f, a⟩ ⟨f', b⟩ => ⟨f + f', fun g c => by rw [LinearMap.add_apply, a g c, b g c, mulVec_add]⟩
  zero_mem' := ⟨0, fun g _ => (mulVec_zero g).symm⟩
  smul_mem' := fun t _ ⟨f, a⟩ => ⟨t • f, fun g c => by rw [LinearMap.smul_apply, a g c, mulVec_smul]⟩
omit [CharZero K] in
theorem mulVecLinMulVecBilinMem {A X : FlipCondition n K} (c : X ∈ prodGt L K) (v : MatrixMvPolynomialCondition n K) : X *ᵥ A *ᵥ v ∈ fractionRingAlgebraMap L A :=
  ⟨X.mulVecLin ∘ₗ (mulVecBilin K K).flip v, fun g e => show X *ᵥ (g * A) *ᵥ v = _ by
    rw [← mulVec_mulVec, mulVec_mulVec, ← e X c, ← mulVec_mulVec]⟩
end
theorem tendstoGtAtTop_53 {K : Type} [NormedField K] [CharZero K] (H : FlipCondition n K) {t : ℕ → K} (z : ∀ j, t j ≠ 0 ∧ 1 + t j ≠ 0)
    (h : Tendsto t atTop (𝓝 0)) : Tendsto (fun j => (t j)⁻¹ • (evalGtIdentity H (1 + t j) - 1)) atTop (𝓝 H) := by
  have := ((((h.const_add 1).inv₀ (by simp)).neg.smul_const ((2 : K)⁻¹ • (H ^ 2 - H))).const_add ((2 : K)⁻¹ • (H ^ 2 + H))).congr
    (f₂ := fun j => (t j)⁻¹ • (evalGtIdentity H (1 + t j) - 1)) fun j => by
      have := (z j).1
      have := (z j).2
      rw [evalGtIdentity]
      match_scalars <;> field_simp <;> ring
  rwa [show (2 : K)⁻¹ • (H ^ 2 + H) + -(1 + 0 : K)⁻¹ • (2 : K)⁻¹ • (H ^ 2 - H) = H by rw [add_zero, inv_one]; module] at this

variable {l : ℕ} [Fact l.Prime] {D : Dt} {y : MatrixMvPolynomialCondition D.n ℝ} {k : snocLast} {S : EvenAevalIdentityValuationData}
theorem continuousAckBound : Continuous (ackBound_6 l) := continuous_algebraMap _ _
theorem tendstoGtCoeff (j : ℕ) : ackBound_6 l (l ^ (j + 1)) ≠ 0 ∧ 1 + ackBound_6 l (l ^ (j + 1)) ≠ 0 :=
  ⟨(map_ne_zero _).2 (pow_ne_zero _ analyticAtInProof), by
    have : ((1 + l ^ (j + 1) : ℕ) : intermediateFieldInProof_12 l) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    simpa using this⟩
theorem tendstoGtAckBound : Tendsto (fun j : ℕ => ackBound_6 l (l ^ (j + 1))) atTop (𝓝 0) :=
  map_zero (ackBound_6 l) ▸ (continuousAckBound.tendsto 0).comp (tendstoGtAtTop_10.comp (tendsto_add_atTop_nat 1))
omit [Fact l.Prime] in
theorem ofFnMemP {s : ℕ} {Z : Fin s → MatrixMvPolynomialCondition D.n ℂ} (h : ∀ i, ad D.L ℂ (Z i) ^ 3 = 0) {P : Submonoid (FlipCondition D.n ℂ)}
    (e : ∀ i, Lie.IsUnitCondition D.L (D.e2 (Z i)) → D.e2 (Z i) ∈ P) : (List.ofFn fun i => D.e2 (Z i)).prod ∈ P :=
  P.list_prod_mem (List.forall_mem_ofFn_iff.2 fun i => e i ⟨.of_mul_eq_one _ (mulEqOne_20 (h i)), powThreeMulVecMulVec (h i)⟩)
def submonoidInProof_14 {K : Type} [Field K] (L : LieLattice n) : Submonoid (FlipCondition n K) :=
  ⟨⟨{g | Lie.IsUnitCondition L g}, fun a b => ⟨a.1.mul b.1, MvPolynomialIsHomogeneousCondition.mul a.2 b.2⟩⟩, isUnit_one, fun x => by rw [one_mul, mul_one, one_mulVec]⟩
theorem mulIdentity_19 (ht : MulFinTwoEtaFinTwoTheory.SubalgebraSubmoduleCondition S) (h : (S.C D).subalgebraInProof k y) (σ : ℂ ≃+* intermediateFieldInProof_12 l) : ∃ (s : ℕ) (Z : Fin s → MatrixMvPolynomialCondition D.n ℂ) (b : MatrixMvPolynomialCondition D.n (intermediateFieldInProof_12 l)),
    (∀ i, Z i ∈ Submodule.span ℂ (comapIdentity '' (submoduleInProof_2 (D.subDep y) : Set (MatrixMvPolynomialCondition D.n ℝ))) ∧ ad D.L ℂ (Z i) ^ 3 = 0) ∧
    b = σ ∘ ((List.ofFn fun i => D.e2 (Z i)).prod *ᵥ (-I • comapIdentity y)) ∧ ad D.L _ b ^ 3 = ad D.L _ b ∧
    ∀ A : FlipCondition D.n ℚ, (∀ a, A *ᵥ a ∈ D.aevalEqPolynomial (D.subDep y)) → ∀ z ≠ 0,
      ZcImpl {X | ∃ g ∈ subfieldOneMem l (S.C D) k y, X = g.map (ackBound_6 l) * mvPolynomialInProof_5 _ A} (evalGtIdentity (ad D.L _ b) z * mvPolynomialInProof_5 _ A) := by
  obtain ⟨φ, f⟩ := E.ContinuousMapMemZmultiplesOfPrimeTheory.normLtOne_2 l
  obtain ⟨s, Z, g, hZImpl, e, H⟩ := ht D y k h l ⟨(NormedField.toAbsoluteValue _).comp (f := σ.toRingHom) σ.injective,
    σ.trans (φ.toRingEquiv.trans σ.symm), fun a b => (congrArg norm (map_add σ a b)).trans_le (IsUltrametricDist.norm_add_le_max _ _),
    ⟨Fact.out, (congrArg norm ((map_natCast σ l).trans (map_natCast (ackBound_6 l) l).symm)).trans ((norm_algebraMap' _ _).trans Padic.norm_p)⟩,
    fun a => ⟨(congrArg norm (σ.apply_symm_apply _)).trans (E.ContinuousMapMemZmultiplesOfPrimeTheory.normIdentity_12 l φ _), fun u => show ‖σ (σ.symm (φ (σ a)) - a ^ l)‖ < 1 by
      rw [map_sub, map_pow, σ.apply_symm_apply]; exact f _ u⟩⟩
  have elimMono : Lie.IsUnitCondition D.L g := e ▸ ofFnMemP (P := submonoidInProof_14 D.L) (fun i => (hZImpl i).2) fun _ a => a
  obtain ⟨i, i', -⟩ := mulEqLie elimMono
  have e1 : ad D.L _ (σ ∘ (g *ᵥ (-I • comapIdentity y))) = (g * (-I • D.ofRealIdentity_2 y) * g⁻¹).map σ := by
    rw [Dt.ofRealIdentity_2, ← matrixMapSmulEq, ← MvPolynomialIsHomogeneousCondition.singleIdentity_3 elimMono.2 i]
    exact (algebraMapIdentity_2 σ.toRingHom _).symm
  have q : ∀ (x : Fin D.n × Fin D.n → ℂ) (Q : MvPolynomial _ (intermediateFieldInProof_12 l)), σ (eval x (map σ.symm.toRingHom Q)) = eval (σ ∘ x) Q :=
    fun x Q => by induction Q using MvPolynomial.induction_on <;> simp_all
  refine ⟨s, Z, _, hZImpl, rfl, ?_, fun A hA z z0 Q hQ => ?_⟩
  · rw [← e, e1]
    refine (map_pow σ.toRingHom.mapMatrix _ 3).symm.trans (congrArg σ.toRingHom.mapMatrix ?_)
    rw [powIdentity_30 i i', smul_pow, Dt.ofRealIdentity_2, comapIdentityIdentity (connectedComponentIn_subset _ _ h.1), neg_pow, I_pow_three]
    simp [show (-1 : ℂ) ^ 3 = -1 by norm_num]
  · have := congrArg σ (H A (map σ.symm.toRingHom Q) hA (fun τ u a m => by
      obtain ⟨g, t⟩ := existsSubfield (l := l) m
      have := (((continuous_eval Q).comp (continuous_pi fun i : Fin D.n × Fin D.n => ((continuous_id.matrix_map continuousAckBound).matrix_mul
        (continuous_const (y := mvPolynomialInProof_5 (intermediateFieldInProof_12 l) A))).matrix_elem i.1 i.2)).norm.tendsto g).comp t
      simp only [Function.comp_apply, id, hQ _ ⟨g, ⟨u, ⟨τ, a, m⟩, t⟩, rfl⟩, norm_zero] at this
      refine this.congr fun j => congrArg norm (Eq.trans ?_ (q _ Q).symm)
      exact congrArg (eval · Q) (funext fun i => by simp [mul_apply, mvPolynomialInProof_5, SubgroupZModCondition.isAlgebraicIff])) (σ.symm z) ((map_ne_zero _).2 z0))
    rw [q, map_zero, show 1 + (σ.symm z - 1) • D.natDegreeNeEval_2 y + ((σ.symm z)⁻¹ - 1) • D.pm y = evalGtIdentity (-I • D.ofRealIdentity_2 y) (σ.symm z) by
      rw [evalGtIdentity, Dt.natDegreeNeEval_2, Dt.pm, smul_pow, neg_sq, I_sq]; module, mulIdentity_1222 i] at this
    rw [← e, e1, ← σ.apply_symm_apply z, ← mvPolynomialIdentity_44 σ.toRingHom, ← show _ = evalGtIdentity (Matrix.map _ σ) (σ _) from mapMatrixIdentity_16 σ.toRingHom,
      ← Matrix.map_mul]
    exact this
end PureShimura.E7
