import P.SpecialClosureComplexity.AdicGaloisRepresentations.MapInv
import P.SpecialClosureComplexity.AdicGaloisRepresentations.LeftCommSpectrum
import P.SpecialClosureComplexity.Eigenspaces.AdjoinLeSubmodule
import P.SpecialClosureComplexity.AdicGaloisRepresentations.MinpolySeparable
import P.PureShimuraVarieties.HermitianSymmetricDomains.ReplicateRowSmulMulVec

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura.GaloisRepresentations.subgroupInProof_6
open Matrix PureShimura.L PureShimura.E.IsRegularIsAdicCompleteCondition Module Filter
open SubgroupZModCondition (MatrixSubmoduleArithmeticAction isAlgebraicIff MvPolynomialIsHomogeneousCondition_2 subringInProof)
open E (snocLast canonicalHeights_3 CoreConditionGeneralPosition)
open SpecialClosureComplexity hiding valuationSubringInProof GeneralPositionImpl InjInjectivePadicValNatData
open AdicIndexBounds (valuationSubringInProof subringInProof_5)
open InvariantKernel (matrixInProof_8)
open A (normIff normBoundInProof_3 adjugateMatrixIffNorm adjoinLeSubmodule normalizerIffMul submatrixIdentity_3 addLeMax_4)
variable {n l p : ℕ} [Fact l.Prime] {L : LieLattice n} {κ : ℚ_[l] →+* ℂ} {e g₀ ω : FlipCondition n ℂ} {g g' W : FlipCondition n ℚ_[l]} {U : CoeffConstantZeroCondition n}
  {a b : MatrixMvPolynomialCondition n ℚ_[l]} {𝔰 caInProof caInProof_2 : adjoinFiniteDimensional n ℂ}

theorem matrixInProof_58 (x : MatrixMvPolynomialCondition n ℚ) : κ ∘ submoduleMatrixProjectiveVarieties x = comapIdentity (isAdicCompleteIdeal x) := funext fun i => (map_ratCast κ _).trans (Complex.ofReal_ratCast _).symm
theorem mapMulVecEq (A : FlipCondition n ℚ_[l]) (x : MatrixMvPolynomialCondition n ℚ_[l]) : κ ∘ (A *ᵥ x) = A.map κ *ᵥ (κ ∘ x) := (mapMatrixIdentity κ A x).symm
theorem mapMulKeyHconnEq (c : ℚ_[l]) (x : MatrixMvPolynomialCondition n ℚ_[l]) : κ ∘ (c • x) = κ c • κ ∘ x := funext fun i => map_mul κ _ _
theorem keyHconn (x y : MatrixMvPolynomialCondition n ℚ_[l]) : κ ∘ (x + y) = κ ∘ x + κ ∘ y := funext fun i => map_add κ _ _
theorem piEqSumUnivSumMemEq (x y : MatrixMvPolynomialCondition n ℚ_[l]) : κ ∘ (ad L ℚ_[l] x *ᵥ y) = ad L ℂ (κ ∘ x) *ᵥ (κ ∘ y) := (mapMulVecEq _ _).trans (congrArg (· *ᵥ _) (algebraMapIdentity_2 κ x))
theorem mvPolynomialInProof : κ ∘ a = 0 ↔ a = 0 := funext_iff.trans ((forall_congr' fun _ => map_eq_zero κ).trans funext_iff.symm)
theorem canonicalHeightsIdentity (A : FlipCondition n ℚ) (x : MatrixMvPolynomialCondition n ℚ) : (canonicalHeights_3 A : FlipCondition n ℚ_[l]) *ᵥ submoduleMatrixProjectiveVarieties x = submoduleMatrixProjectiveVarieties (A *ᵥ x) := mapMatrixIdentity (Rat.castHom ℚ_[l]) A x
theorem addGt_7 (x : MatrixMvPolynomialCondition n ℚ) : ad L ℚ_[l] (submoduleMatrixProjectiveVarieties x) = canonicalHeights_3 (ad L ℚ x) := (algebraMapIdentity_2 (Rat.castHom ℚ_[l]) x).symm
theorem sMembership_18 {T : Set (MatrixMvPolynomialCondition n ℚ_[l])} (S : adjoinFiniteDimensional n ℂ) (h : ∀ x ∈ T, κ ∘ x ∈ S) (m : a ∈ Submodule.span ℚ_[l] T) : κ ∘ a ∈ S :=
  Submodule.span_induction h ((mvPolynomialInProof (κ := κ)).2 rfl ▸ zero_mem S) (fun x y _ _ u v => keyHconn (κ := κ) x y ▸ add_mem u v)
    (fun c x _ u => mapMulKeyHconnEq (κ := κ) c x ▸ S.smul_mem _ u) m
theorem integralBoundMembership_7 (m : a ∈ flipCondition l U) : κ ∘ a ∈ integralBound U := sMembership_18 _ (by rintro _ ⟨x, u, rfl⟩; exact Submodule.subset_span ⟨x, u, (matrixInProof_58 x).symm⟩) m
theorem iffSubmoduleSubsetSpan : a ∈ flipCondition l U ↔ ∀ φ : ℚ_[l] →ₗ[ℚ] ℚ, φ ∘ a ∈ U := E7.iffSubmoduleSpan
theorem submoduleSubsetSpanMem_2 {x : MatrixMvPolynomialCondition n ℚ} (m : x ∈ U) : submoduleMatrixProjectiveVarieties x ∈ flipCondition l U := Submodule.subset_span ⟨x, m, rfl⟩
theorem powBoundInProof_125 {S : adjoinFiniteDimensional n ℚ_[l]} (h : ∀ x ∈ U, submoduleMatrixProjectiveVarieties x ∈ S) : flipCondition l U ≤ S := Submodule.span_le.2 (Set.image_subset_iff.2 h)
theorem canonicalHeightsMembership {A : FlipCondition n ℚ} (h : ∀ x ∈ U, A *ᵥ x ∈ U) : canonicalHeights_3 A ∈ adjoinLeSubmodule (flipCondition l U) :=
  powBoundInProof_125 (S := (flipCondition l U).comap (canonicalHeights_3 A).mulVecLin) fun x m => by rw [Submodule.mem_comap, mulVecLin_apply, canonicalHeightsIdentity]; exact submoduleSubsetSpanMem_2 (h x m)
theorem finrankIdentity_23 : finrank ℚ_[l] (flipCondition l U) = finrank ℚ U := by
  have b := finBasis ℚ U
  have i : LinearIndependent ℚ_[l] fun j => algebraMap ℚ ℚ_[l] ∘ (U.subtype ∘ b) j := linearIndependent_algebraMap_comp_iff.2
    (b.linearIndependent.map' U.subtype U.ker_subtype)
  rw [← Fintype.card_fin (finrank ℚ U), ← finrank_span_eq_card i, le_antisymm (powBoundInProof_125 fun x m => ?_)
    (Submodule.span_le.2 (Set.range_subset_iff.2 fun j => show algebraMap ℚ ℚ_[l] ∘ (U.subtype ∘ b) j ∈ flipCondition l U from submoduleSubsetSpanMem_2 (b j).2))]
  refine (Submodule.mem_span_range_iff_exists_fun _).2 ⟨fun j => b.repr ⟨x, m⟩ j, funext fun i => ?_⟩
  have := congrArg (fun y : U => ((y.1 i : ℚ) : ℚ_[l])) (b.sum_repr ⟨x, m⟩)
  simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, Rat.cast_sum, Rat.cast_mul] at this ⊢
  exact this
theorem instMaxInProof_2 (A : FlipCondition n ℤ) : ‖(canonicalHeights_3 (isAlgebraicIff A) : FlipCondition n ℚ_[l])‖ ≤ 1 := (normLeHouse zero_le_one).2 fun i j => by
  simpa [canonicalHeights_3, isAlgebraicIff] using Padic.norm_int_le_one (A i j)
theorem normBoundInProof_102 {N M : ℕ} (h : N ∣ M) : ‖(M : ℚ_[l])‖ ≤ ‖(N : ℚ_[l])‖ := by
  obtain ⟨c, rfl⟩ := h
  rw [Nat.cast_mul, norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one _ c)
theorem normBoundInProof_9 {j M : ℕ} (h : l ^ j ∣ M) : ‖(M : ℚ_[l])‖ ≤ ‖(l : ℚ_[l])‖ ^ j := by simpa using normBoundInProof_102 (l := l) h
theorem normBoundInProof_8 (h : adjugateMatrix L g) : ‖g‖ ≤ 1 ∧ ‖g⁻¹‖ ≤ 1 := ⟨(normIff zero_le_one).1 h.2.1, (normIff zero_le_one).1 h.2.2⟩
theorem existsSingleMembership (h : adjugateMatrix L g) : adjugateMatrix L g⁻¹ := adjugateMatrixIffNorm.2 ⟨MvPolynomialIsHomogeneousCondition.fderivIdentity h.1.2 (lamGt h.1.1).1, (normBoundInProof_8 h).2, g, (lamGt h.1.1).2, (normBoundInProof_8 h).1⟩
theorem mulMemExistsSingle (h : adjugateMatrix L g) (h' : adjugateMatrix L g') : adjugateMatrix L (g * g') := adjugateMatrixIffNorm.2 ⟨MvPolynomialIsHomogeneousCondition.mul h.1.2 h'.1.2, (nlImpl (normBoundInProof_8 h).1 _).trans (normBoundInProof_8 h').1,
  g'⁻¹ * g⁻¹, by rw [mul_assoc, ← mul_assoc g', (lamGt h'.1.1).1, one_mul, (lamGt h.1.1).1], (nlImpl (normBoundInProof_8 h').2 _).trans (normBoundInProof_8 h).2⟩
variable (κ e) in
def subgroupInProof_35 : Subalgebra ℚ_[l] (FlipCondition n ℚ_[l]) where
  carrier := {A | Commute (κ.mapMatrix A) e}
  mul_mem' u v := by show Commute _ e; rw [map_mul]; exact Commute.mul_left u v
  add_mem' u v := by show Commute _ e; rw [map_add]; exact Commute.add_left u v
  algebraMap_mem' c := by
    show Commute _ e
    rw [show κ.mapMatrix (algebraMap _ (FlipCondition n ℚ_[l]) c) = algebraMap _ _ (κ c) from diagonal_map (map_zero κ)]
    exact Algebra.commutes _ _
variable (L κ e) in
def TwoFamGenSymData (g : FlipCondition n ℚ_[l]) : Prop := adjugateMatrix L g ∧ g ∈ subgroupInProof_35 κ e
theorem TwoFamGenSymData.decreasingByInProof (h : TwoFamGenSymData L κ e g) : IsUnitSubmonoidCondition L e (g.map κ) := isUnitOneCommute (h.1.1.1.map κ.mapMatrix) h.2 (mapMatrixInProof_3 κ h.1.1.2)
theorem TwoFamGenSymData.mul (h : TwoFamGenSymData L κ e g) (h' : TwoFamGenSymData L κ e g') : TwoFamGenSymData L κ e (g * g') := ⟨mulMemExistsSingle h.1 h'.1, mul_mem h.2 h'.2⟩
theorem evalIff_3 (h : IsUnit g) : g⁻¹.map κ = (g.map κ)⁻¹ :=
  (inv_eq_right_inv ((map_mul κ.mapMatrix _ _).symm.trans ((congrArg _ (lamGt h).1).trans (map_one _)))).symm
theorem TwoFamGenSymData.fderivIdentity (h : TwoFamGenSymData L κ e g) : TwoFamGenSymData L κ e g⁻¹ := ⟨existsSingleMembership h.1, show Commute (g⁻¹.map κ) e from evalIff_3 (κ := κ) h.1.1.1 ▸ (coeUnitsInvUnits h.decreasingByInProof).2.1⟩
theorem TwoFamGenSymData.withLpEqStar (oneLtValuation : NumberFieldMvPolynomialCondition_2) (h : TwoFamGenSymData L κ e g) (h' : TwoFamGenSymData L κ e g') (d : ‖g - g'‖ ≤ ‖(l : ℚ_[l])‖ ^ 2) : (g * g'⁻¹).map κ ∈ submonoidInProof_4 L e :=
  Submonoid.subset_closure ⟨(h.mul h'.fderivIdentity).decreasingByInProof, (oneLtValuation n).1 l κ _ ((normIff (by positivity)).2 (by
    rw [← (lamGt h'.1.1.1).1, ← sub_mul]; exact (finrankEqProd (normBoundInProof_8 h'.1).2 _).trans d))⟩
theorem addMemSubgroup {V : adjoinFiniteDimensional n ℚ_[l]} (h : ValuationSubringRelativeInequality L V g) (c : ∀ b ∈ V, ad L ℚ_[l] b ∈ subgroupInProof_35 κ e) : TwoFamGenSymData L κ e g :=
  let ⟨v, p, q, r⟩ := A.mulEqNorm_2 h
  ⟨adjugateMatrixIffNorm.2 ⟨h.1, q, v, p, r⟩, by simpa using add_mem (show _ ∈ subgroupInProof_35 κ e from NonUnitalAlgebra.adjoin_le
    (S := (subgroupInProof_35 κ e).toNonUnitalSubalgebra) (Set.image_subset_iff.2 c) h.2.2) (one_mem _)⟩
theorem subringInProof_30 (pp : p.Prime) (p3Impl : 3 < p) {N : ℕ} (h : ¬ p ∣ N) : subringInProof p (3 * N) :=
  ⟨Nat.mul_pos three_pos (Nat.pos_of_ne_zero fun z => h (z ▸ dvd_zero p)), dvd_mul_right _ _,
    Nat.Coprime.mul_left ((Nat.coprime_primes Nat.prime_three pp).2 p3Impl.ne) (pp.coprime_iff_not_dvd.2 h).symm⟩
theorem isFractionRingIsAlgebraicIffMem_3 {w : ℕ → memPts n} (h : expAevalIdentity p w W) (pp : p.Prime) (p3Impl : 3 < p) (ne : l ≠ p) (S : Subalgebra ℚ_[l] (FlipCondition n ℚ_[l]))
    (k : ∀ M, subringInProof p M → canonicalHeights_3 (isAlgebraicIff (w M).1) ∈ S) : W ∈ S :=
  S.toSubmodule.closed_of_finiteDimensional.closure_subset (Metric.mem_closure_iff.2 fun ε e => by
    obtain ⟨j, hj⟩ := (evalEqZero_8 (l := l) 1 e).exists
    have lv := subringInProof_30 pp p3Impl fun d : p ∣ l ^ j => ne ((Nat.prime_dvd_prime_iff_eq pp Fact.out).1 (pp.dvd_of_dvd_pow d)).symm
    exact ⟨_, k _ lv, (dist_eq_norm _ _).trans_lt ((((normIff (norm_nonneg _)).1 (h _ lv)).trans (normBoundInProof_9 (dvd_mul_left _ _))).trans_lt
      (by rwa [mul_one] at hj))⟩)
theorem decreasingByMapMul {v : valuationSubringInProof l} {τ : valuationSubringArithmeticAction} (d : v.commuteInProof τ) (c : TwoNegPosLieSubalgebraData L e 𝔰) (c₂ : TwoNegPosLieSubalgebraData L e caInProof_2) (k : IsUnitSubmonoidCondition L e g₀) (m : MulVecLinMatrixCondition L e 𝔰 caInProof τ ω g₀)
    (h : TwoFamGenSymData L v.κ e g) (le : caInProof_2 ≤ caInProof.map (g.map v.κ).mulVecLin) : MulVecLinMatrixCondition L e 𝔰 caInProof_2 τ ω (g.map v.κ * g₀) :=
  ⟨mulVecLinIdentity_3 c c₂ (mulLeftMulAssoc h.decreasingByInProof k) (by rwa [map_mul', m.1]), fun ν u => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← m.2 ν u]
    exact funext fun i => by simp only [Function.comp, mulVec, dotProduct, map_sum, map_mul, map_apply, show ∀ a, τ (v.κ a) = v.κ a from d]⟩
theorem etaleLamLeS {S : adjoinFiniteDimensional n ℂ} (h : ∀ x ∈ U, e *ᵥ comapIdentity (isAdicCompleteIdeal x) ∈ S) : etaleLam e U ≤ S :=
  Submodule.map_le_iff_le_comap.2 (Submodule.span_le.2 (Set.image_subset_iff.2 h))
theorem valueEqZero_136 (h : submoduleInProof_23 L g a) (f : g *ᵥ b = b) : ad L ℚ_[l] a *ᵥ b = 0 := by
  obtain ⟨m, -, t⟩ := h
  have k : ∀ j : ℕ, g ^ j *ᵥ b = b := fun j => j.rec (by simp) fun j i => by rw [pow_succ, ← mulVec_mulVec, f, i]
  exact tendsto_nhds_unique (((A.expInProof_50 b).tendsto _).comp t) (tendsto_const_nhds.congr fun j => by
    simp only [Function.comp, smul_mulVec, sub_mulVec, k, one_mulVec, sub_self, smul_zero])
variable {D : Dt} {𝔱 V : CoeffConstantZeroCondition D.n} {N d E : ℕ} {z t : MatrixMvPolynomialCondition D.n ℤ} {f : Polynomial ℤ} {C : D.BaseBaseIsAlgebraicYData} {k : snocLast} {y x : MatrixMvPolynomialCondition D.n ℝ}
theorem leAntisymmKerEq (h : EvalPderivCondition D 𝔱 N z f d) : kroneckerMapEqTrace D.L (submoduleMatrixProjectiveVarieties (zeroLocusGt z)) = flipCondition l 𝔱 := le_antisymm (fun b m => iffSubmoduleSubsetSpan.2 fun φ => (h.ker _).1.2
  ((E7.castHomIdentity_2 φ _ b).symm.trans ((congrArg (φ ∘ ·) ((congrArg (· *ᵥ b) (addGt_7 _)).symm.trans m)).trans (funext fun _ => map_zero φ))))
  (powBoundInProof_125 fun x m => A.iffAndCongrLeftMulVecMulVec.2 (by rw [addGt_7, canonicalHeightsIdentity, (h.ker x).1.1 m]; exact funext fun _ => Rat.cast_zero))
variable {v : MatrixSubmoduleArithmeticAction p} {w : ℕ → memPts D.n} {δ₀ : FlipCondition D.n ℚ} {e : FlipCondition D.n ℂ}
theorem tor (ta : subalgebraExpSym) (D : Dt) : ∃ c, ∀ {C : D.BaseBaseIsAlgebraicYData} {y V t p} {v : MatrixSubmoduleArithmeticAction p} {E x w 𝔱 δ₀}, SubAevalIdentityCondition C y V t v E x w 𝔱 δ₀ →
    𝔱 ≤ aevalIdentity_2 D V ⊔ D.cenImpl V ∧ ∃ N z f d, N ≤ (E + 2) ^ c ∧ EvalPderivCondition D 𝔱 N z f d := (ta D).imp fun c h _ _ _ _ _ _ _ _ _ _ _ ⟨_, _, _, _, _, _, _, k, s⟩ =>
  let ⟨N, p, q⟩ := k.reg.2
  let ⟨z, f, d, u⟩ := h _ _ _ N k.tor.1 (Submodule.ext fun b => cenIff.trans (k.tor.2.1 b).symm) k.reg.1 q k.tor.2.2
  ⟨s.2.1.trans (sup_le_sup_left inf_le_left _), _, z, f, d, Nat.pow_le_pow_left (by omega) _, u⟩
theorem detLog (prodEqZero : MatrixPrimeCondition) (st : ValuationConditionLieCondition) (genIdentity : SubfieldSubringCondition) (R : PrimeMatrixLimTopData C k y) {σ : matrixInProof_61 k} (G : subgroupInProof_4 D y V t N) (matrixInProof_6 : CoreConditionGeneralPosition D (aevalIdentity_2 D V)) (F : MatrixOverCondition D V e)
    (s : v.σ = σ) (h : SubAevalIdentityCondition C y V t v E x w 𝔱 δ₀) (ne : l ≠ p) (κ : ℚ_[l] →+* ℂ) : ∃ W, expAevalIdentity p w W ∧ TwoFamGenSymData D.L κ e W ∧
      W ∈ adjoinLeSubmodule (flipCondition l (aevalIdentity_2 D V)) ∧ (∀ a ∈ 𝔱, R.ϱ l σ *ᵥ W *ᵥ submoduleMatrixProjectiveVarieties a = W *ᵥ submoduleMatrixProjectiveVarieties a) ∧ ∀ M, subringInProof p M → TwoFamGenSymData D.L κ e (canonicalHeights_3 (isAlgebraicIff (w M).1)) ∧
        (l ^ 2 ∣ M → ‖W - canonicalHeights_3 (isAlgebraicIff (w M).1)‖ ≤ ‖(l : ℚ_[l])‖ ^ 2) := by
  obtain ⟨p3Impl, r₀, γ, c, e', δ, m, k, u⟩ := h
  obtain ⟨W, w1Impl, w2Impl, -, -, submoduleExpSym⟩ := prodEqZero D C _ y R σ p v r₀ γ c E e' x w 𝔱 δ₀ δ p3Impl (s ▸ m) k l ne
  have hm := fun M q => ((canonicalHeights D 3).2 _ (((canonicalHeights D 3).1 _).1 (k.zModIdentity M q).1).1).2.2.1
  have h1 : ∀ M, subringInProof p M → ∀ a ∈ aevalIdentity_2 D V, isAlgebraicIff (w M).1 *ᵥ a ∈ aevalIdentity_2 D V := fun M q => by
    rw [← ((genIdentity D).choose_spec y V t N G matrixInProof_6).2.2.1]
    refine (Submodule.span_le (p := (D.aevalEqPolynomial _).comap (isAlgebraicIff (w M).1).mulVecLin)).2 ?_
    rintro _ ⟨a, i, b, j, rfl⟩
    exact Submodule.subset_span ⟨_, (u.2.2.1 M q).2 a i, _, (u.2.2.1 M q).2 b j, MvPolynomialIsHomogeneousCondition.colIdentity (hm M q) a b⟩
  have h2 : ∀ M, subringInProof p M → TwoFamGenSymData D.L κ e (canonicalHeights_3 (isAlgebraicIff (w M).1)) := fun M q => ⟨adjugateMatrixIffNorm.2 ⟨mapMatrixInProof_3 (Rat.castHom ℚ_[l]) (hm M q), instMaxInProof_2 _, _,
    (map_mul (idealEqFinrank ℚ_[l]) _ _).symm.trans ((congrArg _ (idealIdentityIdentity (w M)).1).trans (map_one _)), instMaxInProof_2 _⟩, show Commute (Matrix.map _ κ) e by
      rw [B.canonicalHeightsEqMatrix]; exact ((st D V y G.evalInProof_2.1.1).2.2 e F).2.2.2.2.2 _ (k.zModIdentity M q).1 (h1 M q)⟩
  exact ⟨W, w1Impl, ⟨w2Impl, isFractionRingIsAlgebraicIffMem_3 w1Impl v.hp.1 p3Impl ne _ fun M q => (h2 M q).2⟩, isFractionRingIsAlgebraicIffMem_3 w1Impl v.hp.1 p3Impl ne _ fun M q => canonicalHeightsMembership (h1 M q), submoduleExpSym,
    fun M q => ⟨h2 M q, fun d => ((normIff (norm_nonneg _)).1 (w1Impl M q)).trans (normBoundInProof_9 d)⟩⟩
theorem fin (jd : RangeFilterMatrixCondition) {𝔰 topInProof_69 : adjoinFiniteDimensional D.n ℂ} {K : snocLast} {a a' : FlipCondition D.n ℂ} {s : Finset (FlipCondition D.n ℂ)} (smImpl : subringInProof_5 D.L e) (c : TwoNegPosLieSubalgebraData D.L e 𝔰)
    (evalEqFderiv : ∀ ω ∈ rangeFilter D.L e 𝔰, ∃ ω' ∈ s, ∀ b ∈ 𝔰, ω *ᵥ b = ω' *ᵥ b) (h : ∀ ω ∈ s, IsUnitSubmonoidCondition D.L e a ∧ IsUnitSubmonoidCondition D.L e a' ∧ ∃ τ ∈ matrixInProof_61 K, ∃ g ∈ submonoidInProof_4 D.L e,
      MulVecLinMatrixCondition D.L e 𝔰 topInProof_69 τ ω (a' * g * a)) : BaseBaseInjAckData D.L e topInProof_69 K :=
  let ⟨_, m, _⟩ := evalEqFderiv 1 (one_mem (subgroupInProof_63 D.L e 𝔰))
  (jd _).elim fun _ j => j _ e 𝔰 (detNeZero D.mem) smImpl c topInProof_69 K a a' (h _ m).1 (h _ m).2.1 fun ω u =>
    let ⟨ω', p, q⟩ := evalEqFderiv ω u; let ⟨τ, r, g, t, u⟩ := (h ω' p).2.2
    ⟨τ, r, g, t, u.1, fun ν i => (u.2 ν i).trans (by rw [q ν i.1])⟩
end PureShimura.GaloisRepresentations.subgroupInProof_6
