import P.PadicFrobeniusMethod.WeightSupportedMatrices.IntMulEqOneComm
import P.PadicFrobeniusMethod.WeightSupportedMatrices.SelAddBound

set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicFrobenius
open Matrix Dt
open SubgroupZModCondition (MatrixSubmoduleArithmeticAction subringInProof Eqv isAlgebraicIff MvPolynomialIsHomogeneousCondition_2 natDegreeBound)
variable {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {p : ℕ} [hp : Fact p.Prime] {e : padicAlgCl D C p}
theorem kMembership_2 {k : FlipCondition D.n (expAevalIdentity p)} (h : k ∈ existsSingle D p 3) : k ∈ e.subfieldOneMem := ⟨1, 1, k, h, botLtIdentity, by rw [matrixIdentity_22, Matrix.one_mul],
  fun _ _ _ _ E _ => ⟨1, one_mem _, by rw [matrixInProof_3.idealEqFinrank, Matrix.map_one _ Rat.cast_zero Rat.cast_one, Matrix.mul_one, Matrix.one_mul]⟩⟩
omit hp in
theorem existsSingleNormNonneg {k : FlipCondition D.n (expAevalIdentity p)} (h : k ∈ existsSingle D p 3) (q : primesSubringMonomial p) : PosLinMonLinData q 1 k ∧ PosLinMonLinData q 1 k⁻¹ :=
  ⟨(normIff_2.1 h.2.1 q).subAddCancelMono (normLeHouse q 3) outEqF, by simpa using normIff_2.1 h.2.2 q⟩
theorem matrixInProof_791 {n j : ℕ} {β : FlipCondition n ℚ} (h : ∀ i i', (((p ^ j : ℕ) : ℚ) * β i i').den = 1) (q : primesSubringMonomial p) : PosLinMonLinData q 1 (matrixInProof_10 p β) := fun i i' => by
  have := congrArg (fun x : ℚ => ‖(x : ℚ_[q.1.1])‖) (Rat.coe_int_num_of_den_eq_one (h i i'))
  simp only [Rat.cast_intCast, Rat.cast_mul, Rat.cast_natCast, Nat.cast_pow, Rat.cast_pow, norm_mul, norm_pow, valuationIdentity_7 hp.out q,
    one_pow, one_mul] at this
  exact this.ge.trans (IsUltrametricDist.norm_intCast_le_one _ _)
omit hp in
theorem rightNeZeroOfMulDet {N : ℕ} {θ : FlipCondition D.n ℚ} (h : matrixInProof_3.DenEqvCondition D D N θ) : MvPolynomialIsHomogeneousCondition_2 N θ := by
  obtain ⟨h0, -, β, -, h1, -, h2⟩ := h
  refine ⟨h0, right_ne_zero_of_mul (a := β.det) (by rw [← det_mul, h1, det_one]; exact one_ne_zero),
    .of fun i j => (N * θ i j).num, .of fun i j => (N * β i j).num,
    Matrix.ext fun i j => Rat.coe_int_num_of_den_eq_one (h2 i j).1, ?_⟩
  rw [inv_eq_left_inv h1]
  exact Matrix.ext fun i j => Rat.coe_int_num_of_den_eq_one (h2 j i).2
omit hp in
theorem mulDivisibility {c k : ℕ} (hk : 0 < k) : natDegreeBound c p * k ∣ natDegreeBound (c * k) p := by
  have h : c ≤ c * k := Nat.le_mul_of_pos_right c hk
  unfold natDegreeBound
  rw [mul_right_comm, mul_right_comm c]
  exact mul_dvd_mul (mul_dvd_mul_left _ (pow_dvd_pow p h)) ((Finset.prod_dvd_prod_of_dvd _ _ fun i _ => pow_dvd_pow _ h).trans
    (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.Icc_subset_Icc_right h)))
def unpairPair (e : padicAlgCl D C p) (r₀ c c' : ℕ) : Prop := (∀ x 𝔱 (f : ℕ) u, c ∣ f → DetTopCondition_2 D 𝔱 x → C.SrcTgtCoreConditionToRData (e.v.σ ^ f) x x u →
  ∃ δ, DetTopCondition D 𝔱 δ ∧ IsIntegral ℤ ((p : ℚ) ^ f • δ) ∧ ∀ M, subringInProof p M → Eqv p M δ (isAlgebraicIff (u M))) ∧
  ∀ x 𝔱 δ' (g : FlipCondition D.n (expAevalIdentity p)) (f : ℕ), 0 < f → DetTopCondition_2 D 𝔱 x → DetTopCondition D 𝔱 δ' → Lie.IsUnitCondition D.L g → (∀ a ∈ 𝔱, g *ᵥ isAdicCompleteIdeal_2 p a = isAdicCompleteIdeal_2 p a) →
    g ^ f = matrixInProof_10 p δ' → ∃ δ, DetTopCondition D 𝔱 δ ∧ δ ^ f = δ' ^ c' ∧ ∀ q, q.1.1 ∣ r₀ → (matrixInProof_10 p δ).map (· q) = (g ^ c').map (· q)
def matrixSubmoduleZMod (e : padicAlgCl D C p) : Prop := ∀ a ∈ e.subfieldOneMem, Lie.IsUnitCondition D.L a ∧ a⁻¹ ∈ e.subfieldOneMem ∧ ∀ b ∈ e.subfieldOneMem, a * b ∈ e.subfieldOneMem
theorem matrixSubmoduleZMod.fderivIdentity (G : matrixSubmoduleZMod e) {a} (h : a ∈ e.subfieldOneMem) : a * a⁻¹ = 1 ∧ a⁻¹ * a = 1 :=
  have := (isUnit_iff_isUnit_det a).1 (G a h).1.1
  ⟨mul_nonsing_inv a this, nonsing_inv_mul a this⟩
variable {Y c₀ Λ} {P : Pt e} {b γ ϱ N f h₁ Q Z Δ} {𝔱 : CoeffConstantZeroCondition D.n} {r₀ c c' : ℕ}
theorem ValuationSubringEquivPermToLexData.isIntegralEqPow (R : unpairPair e r₀ c c') (h3 : 3 < p) (psImpl : ValuationSubringEquivPermToLexData Y c₀ Λ P b γ ϱ N f h₁ Q Z Δ) (m : DetTopCondition_2 D 𝔱 Z.y) :
    ∃ δ, DetTopCondition D 𝔱 δ ∧ IsIntegral ℤ ((p : ℚ) ^ (f * c) • δ) ∧ matrixInProof_10 p δ * Z.a = Z.a * γ ^ (f * c) := by
  obtain ⟨u, u', h1, h2, h4⟩ := psImpl.frob.2.2.2 c
  obtain ⟨δ, i, j, k⟩ := R.1 _ 𝔱 _ u (dvd_mul_left c f) m h1
  refine ⟨δ, i, j, ?_⟩
  rw [← h4, aEqB_6 hp.out h3 fun M l => normIff_2.2 fun q =>
    (normIff_2.1 (matrixInProof_124 hp.out (k M l)) q).trans (normIff_2.1 (h2 M l.1 l.2.2) q)]
theorem ValuationSubringEquivPermToLexData.mulEqPow_2 (R : unpairPair e r₀ c c') (G : matrixSubmoduleZMod e) (h3 : 3 < p) (hc : 0 < c) (hγ : γ ∈ existsSingle D p 3)
    (psImpl : ValuationSubringEquivPermToLexData Y c₀ Λ P b γ ϱ N f h₁ Q Z Δ) (m : DetTopCondition_2 D 𝔱 Z.y) (ta : subalgebraExpSym Z.a 𝔱 γ) {x w' E j} (mv : SubgroupEquivSubmoduleCondition (p ^ j) ⟨x, w'⁻¹, E⟩ Z)
    (k : ℕ) : ∃ α β : FlipCondition D.n ℚ, D.Hom D α ∧ D.Hom D β ∧ β * α = 1 ∧ α * β = 1 ∧ MvPolynomialIsHomogeneousCondition_2 (p ^ j) α ∧ Z.a = matrixInProof_10 p α * w'⁻¹ ∧
      w'⁻¹ * w' = 1 ∧ (∀ q, PosLinMonLinData q 1 w'⁻¹) ∧ DetTopCondition_2 D (𝔱.map β.mulVecLin) x ∧
      (∀ g, subalgebraExpSym Z.a 𝔱 g ↔ ∀ z ∈ 𝔱.map β.mulVecLin, g *ᵥ w' *ᵥ isAdicCompleteIdeal_2 p z = w' *ᵥ isAdicCompleteIdeal_2 p z) ∧
      ∃ δ, DetTopCondition D (𝔱.map β.mulVecLin) δ ∧ IsIntegral ℤ ((p : ℚ) ^ (c' * k) • δ) ∧
        w' * matrixInProof_10 p (δ ^ (f * c)) = γ ^ (c' * k * (f * c)) * w' ∧
        ∀ q : primesSubringMonomial p, q.1.1 ∣ r₀ → (w' * matrixInProof_10 p δ).map (· q) = (γ ^ (c' * k) * w').map (· q) := by
  obtain ⟨α, hα, eyImpl, singleIdentity, -⟩ := mv
  have dα := rightNeZeroOfMulDet hα
  obtain ⟨-, a, β, b', e1, e2, den⟩ := hα
  have hz := kMembership_2 (e := e) psImpl.on.1
  obtain ⟨z1Impl, z2Impl⟩ := G.fderivIdentity hz
  have q1Impl : matrixInProof_10 p β * matrixInProof_10 p α = 1 := by rw [← matrixIdentity_17, e1, matrixIdentity_22]
  have e3Impl : w'⁻¹ = matrixInProof_10 p β * Z.a := by rw [singleIdentity, ← Matrix.mul_assoc, q1Impl, Matrix.one_mul]
  have e4 : w'⁻¹ * (Z.a⁻¹ * matrixInProof_10 p α) = 1 := by rw [e3Impl, Matrix.mul_assoc, ← Matrix.mul_assoc Z.a, z1Impl, Matrix.one_mul, q1Impl]
  have e5 : w'⁻¹ * w' = 1 := nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 (isUnit_nonsing_inv_iff.1 (IsUnit.of_mul_eq_one _ e4)))
  have e6 : w' * matrixInProof_10 p β = Z.a⁻¹ := by
    rw [← Matrix.mul_one (w' * _), ← z1Impl, Matrix.mul_assoc, ← Matrix.mul_assoc _ Z.a, ← e3Impl, ← Matrix.mul_assoc,
      mul_eq_one_comm.1 e5, Matrix.one_mul]
  have e7Impl : Z.a⁻¹ * matrixInProof_10 p α = w' := by rw [← e6, Matrix.mul_assoc, q1Impl, Matrix.mul_one]
  have hF : 0 < f * c := Nat.mul_pos psImpl.frob.1 hc
  obtain ⟨δ', i', j', k'⟩ := psImpl.isIntegralEqPow R h3 m
  have hg : ∀ n : ℕ, (Z.a * γ * Z.a⁻¹) ^ n = Z.a * γ ^ n * Z.a⁻¹ := fun n => (map_pow (cjImpl z1Impl z2Impl) γ n).symm
  have hw : ∀ n : ℕ, w' * (matrixInProof_10 p β * (Z.a * γ * Z.a⁻¹) ^ n * matrixInProof_10 p α) = γ ^ n * w' := fun n => by
    rw [hg, ← Matrix.mul_assoc, ← Matrix.mul_assoc, e6, ← Matrix.mul_assoc, ← Matrix.mul_assoc, z2Impl, Matrix.one_mul,
      Matrix.mul_assoc, e7Impl]
  have k2Impl : (Z.a * γ * Z.a⁻¹) ^ (f * c) = matrixInProof_10 p δ' := by rw [hg, ← k', Matrix.mul_assoc, z1Impl, Matrix.mul_one]
  obtain ⟨δ, i, j₁, j₂⟩ := R.2 _ 𝔱 δ' (Z.a * γ * Z.a⁻¹) _ hF m i'
    (G _ ((G _ ((G _ hz).2.2 _ (kMembership_2 hγ))).2.2 _ (G _ hz).2.1)).1 (fun z h => by rw [← mulVec_mulVec]; exact ta z h) k2Impl
  have k3 : (δ ^ k) ^ (f * c) = δ' ^ (c' * k) := by rw [← pow_mul, mul_comm, pow_mul, j₁, pow_mul]
  refine ⟨α, β, a, b', e1, e2, dα, singleIdentity, e5, fun q => e3Impl ▸ (matrixInProof_791 (fun i i' => (den i' i).2) q).valuationIdentity_13 (existsSingleNormNonneg psImpl.on.1 q).1, ?_,
    fun g => ⟨?_, fun h z hz => ?_⟩, β * δ ^ k * α, (i.pow k).map a b' e1 e2, ?_, ?_, fun q hq => ?_⟩
  · have := m.map b' e1 e2
    rwa [eyImpl, ← mulIdentity_6, e1, adjoinIff] at this
  · rintro h _ ⟨z, hz, rfl⟩
    have := congrArg (Z.a⁻¹ *ᵥ ·) (h z hz)
    rw [mulVecLin_apply, ← matrixIdentity_136, mulVec_mulVec _ w', e6]
    simpa only [mulVec_mulVec, ← Matrix.mul_assoc, z2Impl, Matrix.one_mul] using this
  · have := h _ ⟨z, hz, rfl⟩
    rw [mulVecLin_apply, ← matrixIdentity_136, mulVec_mulVec _ w', e6] at this
    rw [← mulVec_mulVec, this, mulVec_mulVec, z1Impl, one_mulVec]
  · have := map_isIntegral_int (cjImpl e1 e2) (isIntegralInProof_84 hF (z := (p : ℚ) ^ (c' * k) • δ ^ k) (by
      rw [smul_pow, k3, ← pow_mul, mul_comm, pow_mul, ← smul_pow]; exact j'.pow _))
    rwa [show cjImpl e1 e2 _ = β * _ * α from rfl, Matrix.mul_smul, Matrix.smul_mul] at this
  · rw [← hw, show (β * δ ^ k * α) ^ (f * c) = β * _ * α from (map_pow (cjImpl e1 e2) _ _).symm, k3, matrixIdentity_17, matrixIdentity_17, matrixIdentity_103, ← k2Impl,
      ← pow_mul, mul_comm (f * c)]
  · let ev := (Pi.evalRingHom (fun q : primesSubringMonomial p => ℚ_[q.1.1]) q).mapMatrix (m := Fin D.n)
    show ev (w' * matrixInProof_10 p (β * δ ^ k * α)) = ev (γ ^ (c' * k) * w')
    rw [← hw, matrixIdentity_17, matrixIdentity_17, matrixIdentity_103, pow_mul]
    simp only [map_mul ev, map_pow ev _ k]
    rw [show ev (matrixInProof_10 p δ) = ev ((Z.a * γ * Z.a⁻¹) ^ c') from j₂ q hq]
omit hp in
theorem isEmptyOrNonemptyZeroDivLe {n l : ℕ} {H : SubgroupZModCondition.SingleSubmoduleSpanCoprimeData n l} {R : Type} [CommRing R] {Λ Λ' : ChevalleyGroups.LtImpl l} {A A' : Subring R} (h : Λ ≤ Λ') (h' : A ≤ A') :
    ChevalleyGroups.G H Λ A ≤ ChevalleyGroups.G H Λ' A' := sup_le_sup (Submonoid.closure_mono fun _ ⟨ν, u, a, b, c⟩ => ⟨ν, u, h' a, h' b, c⟩)
  (Submonoid.closure_mono fun _ ⟨i, a, b, x, c, d⟩ => ⟨i, a, h b, x, h' c, d⟩)
omit hp in
theorem bMemSubalgebra {e : Loc p} {Λ b} (h : ∃ k ∈ ChevalleyGroups.G e.H Λ e.W.toSubring, b = k * e.H.finrankEqSubmodule e.μ e.ϖ) :
    b ∈ ChevalleyGroups.G e.H ⊤ ⊤ ∧ e.Xb Λ e.μ b 1 := by
  obtain ⟨k, hk, rfl⟩ := h
  exact ⟨mul_mem (isEmptyOrNonemptyZeroDivLe le_top le_top hk) ((le_sup_left : ChevalleyGroups.T _ _ ≤ _) (Submonoid.subset_closure ⟨_, _, trivial, trivial, rfl⟩)),
    one_mem _, k, hk, 1, one_mem _, by rw [inv_one, Matrix.one_mul, Matrix.map_one _ (map_zero _) (map_one _)]⟩
theorem existsLinearMapMkContinuous {n : ℕ} (ν : ℂ → ℝ) (ϱ : FlipCondition n ℂ) : ∃ B : ℕ, ∀ i j, ν (ϱ i j) ≤ p ^ B := by
  obtain ⟨M, h⟩ := (Set.finite_range fun i : Fin n × Fin n => ν (ϱ i.1 i.2)).bddAbove
  obtain ⟨B, hB⟩ := pow_unbounded_of_one_lt M (Nat.one_lt_cast.2 hp.out.one_lt : (1 : ℝ) < p)
  exact ⟨B, fun i j => (h ⟨(i, j), rfl⟩).trans hB.le⟩
omit hp in
theorem FlipConditionCondition_3.pow {q η} (h : FlipConditionCondition_3 (p := p) D q η) {m : ℕ} (hm : 0 < m) : FlipConditionCondition_3 D q (η ^ m) := fun k hk => by
  rw [← pow_mul]
  exact h _ (Nat.mul_pos hm hk)
omit hp in
theorem yMemSubmodule {n : ℕ} (y : MatrixMvPolynomialCondition n ℝ) : y ∈ submoduleInProof_2 (⊤ : CoeffConstantZeroCondition n) := by
  rw [pi_eq_sum_univ' y]
  exact sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨Pi.single i 1, trivial, funext fun j => by
    simp only [isAdicCompleteIdeal, Pi.single_apply]; split_ifs <;> simp⟩)
theorem RelativeInequalityAt.surjectiveMvPolynomial {c x h} (a : RelativeInequalityAt P c x h) (u : IsUnit h) : Function.Surjective P.E.mulVec := fun z => by
  obtain ⟨-, -, Q, ⟨d, -, α, ⟨-, -, β, -, -, e2, -⟩, -, -, e3Impl⟩, -, E₀, on, e4⟩ := a
  obtain ⟨z', hz⟩ : h⁻¹ *ᵥ z ∈ LinearMap.range E₀.mulVecLin := by
    rw [Submodule.eq_top_of_finrank_eq ((c.fr _ _ _ on).2.1.1.trans (Module.finrank_fin_fun ℂ).symm)]
    trivial
  refine ⟨matrixInProof_3.idealEqFinrank β *ᵥ z', ?_⟩
  rw [← e3Impl, e4, mulVec_mulVec, Matrix.mul_assoc, show matrixInProof_3.idealEqFinrank α * matrixInProof_3.idealEqFinrank β = matrixInProof_3.idealEqFinrank (α * β) from
    (Matrix.map_mul (f := Rat.castHom ℂ)).symm, e2, matrixInProof_3.idealEqFinrank, Matrix.map_one _ Rat.cast_zero Rat.cast_one, Matrix.mul_one,
    ← mulVec_mulVec, show E₀ *ᵥ z' = _ from hz, mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 u), one_mulVec]
theorem intermediateFieldEqTop_4 (h : BsImpl P b γ) : GeneralPositionImpl D ⊤ 0 P.y ∧ MvPolynomialTotalDegreeCondition_22 ⊤ 0 ⊤ P := by
  obtain ⟨-, ⟨h, -, u, -, -, c, x, a, -⟩, -⟩ := h
  obtain ⟨i, hy, -⟩ := a.2.1.1
  refine ⟨⟨⟨hy, fun _ _ _ _ => trivial, yMemSubmodule _⟩, trivial, fun z _ => by simp [ad, zeroLocusGt], fun _ _ h z _ => h z trivial,
    0, trivial, fun _ _ => trivial⟩, Set.ext fun z => ⟨fun _ _ _ => trivial, fun _ => ?_⟩⟩
  obtain ⟨z', rfl⟩ := a.surjectiveMvPolynomial (u.map e.K.subtype.mapMatrix) z
  refine ⟨z', ⟨by simp [ad], fun x _ => ?_⟩, rfl⟩
  rw [pi_eq_sum_univ' (D.pm x *ᵥ z')]
  exact sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨Pi.single i 1, yMemSubmodule _, funext fun j => by
    simp only [comapIdentity, Pi.single_apply]; split_ifs <;> simp⟩)
omit hp in
theorem mulIdentity_32 {U : CoeffConstantZeroCondition D.n} {t : MatrixMvPolynomialCondition D.n ℚ} {y : MatrixMvPolynomialCondition D.n ℝ} (hy : y ∈ submoduleInProof_2 U) (h : ∀ a ∈ U, ad D.L ℚ a *ᵥ t = 0) :
    ad D.L ℝ y *ᵥ isAdicCompleteIdeal t = 0 := by
  induction hy using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨a, ha, rfl⟩ := hz
    have : ad D.L ℝ (isAdicCompleteIdeal a) = (ad D.L ℚ a).map (Rat.castHom ℝ) := Matrix.ext fun i j => by simp [ad, isAdicCompleteIdeal, Matrix.sum_apply]
    exact funext fun i => this ▸ (RingHom.map_mulVec (Rat.castHom ℝ) _ t i).symm.trans (by rw [h a ha]; simp)
  | zero => simp [ad]
  | add a b _ _ ha hb => rw [show ad D.L ℝ (a + b) = ad D.L ℝ a + ad D.L ℝ b by simp [ad, add_smul, Finset.sum_add_distrib],
      add_mulVec, ha, hb, add_zero]
  | smul r a _ ha => rw [show ad D.L ℝ (r • a) = r • ad D.L ℝ a by simp [ad, Finset.smul_sum, smul_smul], smul_mulVec, ha, smul_zero]
omit hp in
theorem finrankPos {n : ℕ} {θ z : FlipCondition n ℚ} (h : z ∈ Algebra.adjoin ℚ {θ}) : (minpoly ℚ z).natDegree ≤ (minpoly ℚ θ).natDegree := by
  rw [show minpoly ℚ z = minpoly ℚ (⟨z, h⟩ : Algebra.adjoin ℚ {θ}) from
    minpoly.algHom_eq (Algebra.adjoin ℚ {θ}).val Subtype.val_injective ⟨z, h⟩]
  refine (minpoly.natDegree_le _).trans ?_
  rw [← Subalgebra.finrank_toSubmodule, ← Submodule.span_range_natDegree_eq_adjoin (minpoly.monic (Matrix.isIntegral θ))
    (minpoly.aeval ℚ θ)]
  exact (finrank_span_finset_le_card _).trans ((@Finset.card_image_le _ _ _ _ (_)).trans_eq (Finset.card_range _))
omit hp in
theorem existsIsAlgebraic_4 {ζ ζ' : ℂ} (h : IsAlgebraic ℚ ζ) (h' : IsAlgebraic ℚ ζ') :
    ∃ z : ℂ, IsAlgebraic ℚ z ∧ ∀ σ : ℂ ≃+* ℂ, σ z = z → σ ζ = ζ ∧ σ ζ' = ζ' :=
  haveI := IntermediateField.finiteDimensional_adjoin_pair h.isIntegral h'.isIntegral
  let ⟨z, a, b⟩ := coeffEqOne (IntermediateField.adjoin ℚ {ζ, ζ'})
  ⟨z, a, fun σ e => ⟨b σ e _ (IntermediateField.subset_adjoin _ _ (.inl rfl)), b σ e _ (IntermediateField.subset_adjoin _ _ (.inr rfl))⟩⟩

omit hp in
theorem envRec_3 : CoreSubgroupConditionCondition := by
  rintro S ⟨env, rec, root, depGtSubring, grp, -, withLpEqStar, base, rat, selPara, oneBound, tor, pass, mvPolynomialEqAeval_2, theta, vIdentity_7, den, ord, -, -⟩ hb cenImpl D selImpl r₀ hr h2
  obtain ⟨g, c1, ζ, z1Impl, env⟩ := env D selImpl
  obtain ⟨matrixInProof_11, ζ', hR, z2Impl, rec⟩ := rec D selImpl
  obtain ⟨gam_2, hT, root⟩ := root D (3 * r₀) (by omega)
  obtain ⟨z, powMemAddSubmonoid, finCasesExacts⟩ := existsIsAlgebraic_4 z1Impl z2Impl
  obtain ⟨ratFunc_6, hY, depGtSubring⟩ := depGtSubring D _ g selImpl
  obtain ⟨c2, -, grp⟩ := grp D _ g selImpl
  obtain ⟨c3Impl, -, withLpEqStar⟩ := withLpEqStar D _ g selImpl
  obtain ⟨ofNatCond, -, base⟩ := base D _ g selImpl
  obtain ⟨ofNatCond_2, -, rat⟩ := rat D _ g selImpl
  obtain ⟨dvdRflAlg, -, selPara⟩ := selPara D _ g selImpl
  obtain ⟨dvdRflMk, -, oneBound⟩ := oneBound D _ g selImpl
  obtain ⟨htFinrankBound, -, tor⟩ := tor g.tosubmoduleInProof_7
  obtain ⟨countablePolynomial, hP, pass⟩ := pass D _ g selImpl
  obtain ⟨mkHu, -, mvPolynomialEqAeval_2⟩ := mvPolynomialEqAeval_2 D _ g selImpl
  obtain ⟨isAdicCompleteSpan, -, ord⟩ := ord D _ g selImpl
  obtain ⟨arithmeticConstantTuple_3, -, hb⟩ := hb D _ g selImpl
  obtain ⟨_, theta⟩ := theta D
  obtain ⟨continuousGtFderiv, den⟩ := den D
  have h0 : 0 < gam_2 * (countablePolynomial * matrixInProof_11) := by positivity
  obtain ⟨mvPolynomialBound, -, cenImpl⟩ := cenImpl r₀ _ hr.out.pos h0 D _ g selImpl
  refine ⟨_, c1 + matrixInProof_11 + ratFunc_6 + c2 + c3Impl + ofNatCond + ofNatCond_2 + dvdRflAlg + dvdRflMk + htFinrankBound + countablePolynomial + mkHu + isAdicCompleteSpan + arithmeticConstantTuple_3 + mvPolynomialBound + r₀, z, h0, powMemAddSubmonoid,
    fun p v y u cp smImpl cg hc hz good mk => ?_⟩
  haveI := Fact.mk v.hp.1
  obtain ⟨e, rfl, eg⟩ := env p v (by omega) cp (finCasesExacts _ hz).1
  have G : matrixSubmoduleZMod e := fun a h => ⟨((withLpEqStar p e eg (by omega)).2 a ((grp p e eg (by omega)).2.1 h)).1,
    (((grp p e eg (by omega)).1 _ (.inl (.inr rfl))).2 a h).2⟩
  have R : unpairPair e (3 * r₀) matrixInProof_11 gam_2 := ⟨fun x 𝔱 f u => rec p e.v x 𝔱 f u (by omega) (finCasesExacts _ hz).2, root p⟩
  obtain ⟨Y, depGtSubring⟩ := depGtSubring p e eg (by omega)
  obtain ⟨E, b, γ, lieSubalgebraLieSpan, bs⟩ := base p e eg (by omega) y u good mk
  obtain ⟨η, hOneBound_26, hNormEqBy, hMulEqLeMulOfOneLeLeft_3, hLtInProof⟩ := (oneBound p e eg (by omega) ⟨⟨r₀, hr.out⟩, (by omega : r₀ ≠ p)⟩ _ b γ u h2 bs mk lieSubalgebraLieSpan smImpl cg).1
  obtain ⟨j, sj⟩ := (rat p e eg (by omega) _ b γ bs).2.2 η hOneBound_26 hNormEqBy
  obtain ⟨j1Impl, j2Impl, hValuationSubringGtPowerSeries, m, hm, -, pp⟩ := ((rat p e eg (by omega) _ b γ bs).2.1 η j sj).2 hMulEqLeMulOfOneLeLeft_3
  have wn := bs.2.2.2.2.2
  have ssImpl := selPara p e eg (by omega) _ b γ bs
  obtain ⟨ϱ, t1, t2, t3Impl⟩ := tor p e.toLoc (congrArg subgroupInProof_12.tosubmoduleInProof_7 eg) (by omega) b {j ^ m} (bMemSubalgebra wn).1 ssImpl.1 bs.2.2.1 (by
    simp only [Finset.mem_singleton, forall_eq]
    exact ⟨pow_mem j1Impl m, ssImpl.2 _ _ pp, (map_pow e.σ.mapMatrix j m).trans (congrArg (· ^ m) j2Impl), Commute.pow_left hValuationSubringGtPowerSeries m, trivial,
      pp.2.2⟩)
  obtain ⟨B, hB⟩ := existsLinearMapMkContinuous (p := p) e.v.ν ϱ
  obtain ⟨f, h₁, Q, Z, Δ, psImpl⟩ := pass p e eg (by omega) _ Y depGtSubring ⊤ _ b γ ϱ B bs (bMemSubalgebra wn).2 t1 t2 hB
  obtain ⟨c, x, h, a1, a2⟩ := psImpl.unit
  obtain ⟨𝔱, -, -, mt, -, -, -, -, -, -, -, ta, -⟩ := mvPolynomialEqAeval_2 p e eg (by omega) Z c x h _ _ _ a1 a2 pp.1.1 pp.1.2.1
    (psImpl.fix _ _ pp (t3Impl _ (Finset.mem_singleton_self _))) (hLtInProof.pow hm)
  have ta := ta γ (kMembership_2 bs.2.2.2.1) pp.2.1.symm
  obtain ⟨a, ha⟩ := hb p e eg (by omega) (2 * (countablePolynomial * (B + 1)))
  obtain ⟨x, hx, w, w', E', -, lw, mv, st⟩ := ord p e eg (by omega) _ _ Y ⊤ 0 ⊤ _ b γ ϱ _ f h₁ Q Z Δ a hY hP depGtSubring (intermediateFieldEqTop_4 bs).1
    (intermediateFieldEqTop_4 bs).2 bs wn psImpl ha
  obtain ⟨α, β, -, -, -, -, -, -, e5, powBoundInProof_12, mt', hLamEqHa, δ, d1, d2, d3, mulLePow⟩ := psImpl.mulEqPow_2 R G (by omega) hR bs.2.2.2.1 mt ta mv (countablePolynomial * matrixInProof_11)
  obtain ⟨t, ht, sp⟩ := (vIdentity_7 D _ x mt').2
  obtain ⟨θ, N, -, hEMembership_2, -, hStarIdentity⟩ := theta x hx.1 t (∑ i, (t i).natAbs) (fun i => by
    rw [Int.abs_eq_natAbs]; exact_mod_cast Finset.single_le_sum (f := fun i => (t i).natAbs) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)) (mulIdentity_32 mt'.1.2.2 ((mt'.2 _).1 ht))
  have valuationSubringInProof_117 := hStarIdentity 1 one_pos
  rw [pow_one] at valuationSubringInProof_117
  have i0 : DetTopCondition D _ θ := ⟨hEMembership_2.2.1, (rightNeZeroOfMulDet hEMembership_2).2.1, fun z hz => (valuationSubringInProof_117.2 z).2 ((mt'.2 z).1 hz _ ht)⟩
  have hEqInProof_40 := sp.trans (Nat.add_le_add_right (Nat.sub_le_sub_right (finrankPos valuationSubringInProof_117.1) 1) _)
  have totalDegreeIffEval := fun δ N' i => den _ x θ δ N N' mt' i0 i (rightNeZeroOfMulDet hEMembership_2) hEqInProof_40
  have prodEqZero := primeOut_2 (E := (ratFunc_6 * countablePolynomial * (a + 1) * p ^ (countablePolynomial * (B + 1) + 1)) ^ isAdicCompleteSpan + N + (N + 2) ^ continuousGtFderiv * p ^ (gam_2 * (countablePolynomial * matrixInProof_11)) +
      ((N + 2) ^ continuousGtFderiv + (gam_2 * (countablePolynomial * matrixInProof_11) + 1) * (f * matrixInProof_11)))
    ⟨by omega, dvd_mul_right _ _, Nat.Coprime.mul_left ((Nat.coprime_primes Nat.prime_three e.v.hp.1).2 (by omega))
      ((Nat.coprime_primes hr.out e.v.hp.1).2 (by omega))⟩ lieSubalgebraLieSpan lw (G.fderivIdentity (kMembership_2 bs.2.2.2.1)).1
    (fun q => (existsSingleNormNonneg bs.2.2.2.1 q).2) e5 powBoundInProof_12 mt' ((hLamEqHa γ).1 ta) i0 (rightNeZeroOfMulDet hEMembership_2) (totalDegreeIffEval θ 1 i0).2.1 ⟨(totalDegreeIffEval θ 1 i0).1, hEqInProof_40⟩
    (fun δ N' i => (totalDegreeIffEval δ N' i).2.2) d1 d2 (Nat.mul_pos psImpl.frob.1 hR) d3 mulLePow
    (fun M l => ⟨(st M l).1.1, (st M l).2 _ (by omega)⟩) (by omega) (by omega) (by omega)
  have le : p ^ mvPolynomialBound ≤ p ^ (c1 + matrixInProof_11 + ratFunc_6 + c2 + c3Impl + ofNatCond + ofNatCond_2 + dvdRflAlg + dvdRflMk + htFinrankBound + countablePolynomial + mkHu + isAdicCompleteSpan + arithmeticConstantTuple_3 + mvPolynomialBound + r₀) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  obtain ⟨k1Impl, k2Impl⟩ := cenImpl p e eg (by omega) _ b γ u _ _ x w _ θ δ bs mk lieSubalgebraLieSpan prodEqZero
  refine ⟨_, _, x, w, _, θ, δ, prodEqZero, ?_, fun valuationSubringValuation => ?_, fun N g a b c d => (k2Impl N g a b c d).trans (Nat.cast_le.2 le)⟩
  · rw [mul_comm gam_2]
    exact ((mul_dvd_mul_right psImpl.frob.2.2.1 matrixInProof_11).trans (mulDivisibility hR)).trans ((dvd_mul_right _ _).trans (mulDivisibility hT))
  · obtain ⟨η, a, b, c, ⟨N, d, d'⟩, N', f, f'⟩ := k1Impl valuationSubringValuation
    exact ⟨η, a, b, c, ⟨N, d.trans le, d'⟩, N', f.trans le, f'⟩

end PureShimura.PadicFrobenius
