import P.InvariantKernelsAndNorms.TraceFormEmbeddings.TransitionMap

set_option autoImplicit false
noncomputable section
namespace PureShimura.FixedLocusForms.sourceInProof
open Matrix Finset TraceFormEmbeddings PureShimura.L PureShimura.Top.U Polynomial
open NormedSpace (exp)
open W (aevalIff_2 matrixInProof_6 TrdegOverCondition_2 IsStarProjectionCondition PrimeMatrixCondition Pair)
open InvariantKernel (instValuationSubringMax CardSubMembershipCondition)
open E.TraceCompCommExtIffMulVecTheory (prodGt mvPolynomialIff_2 polynomialEqCastHom divEqDivIffNeEq singleIdentity_27)
variable {F : Type} [Field F] [NumberField F] {D₀ D : Dt} {ι : Matrix (Fin D.n) (Fin D₀.n) ℚ} {ω : F →+* FlipCondition D.n ℚ} {ε : FlipCondition D₀.n F}
  {G : Matrix (Fin D₀.n) (Fin D.n) F} {y₀ : MatrixMvPolynomialCondition D₀.n ℝ} {y v : MatrixMvPolynomialCondition D.n ℝ}
variable (ε G y₀) in
def mvPolynomialEqAeval (τ : F →+* ℝ) (y : MatrixMvPolynomialCondition D.n ℝ) : MatrixMvPolynomialCondition D₀.n ℝ := G.map τ *ᵥ y + (1 - ε.map τ) *ᵥ y₀
section
variable (g : subalgebraInProof_8 D₀ D ι ω ε G) (τ : F →+* ℝ)
include g
theorem subalgebraInProof_8.ofRealIdentity_6 : 1 - ε.map τ ∈ prodGt D₀.L ℝ := sub_mem (one_mem _) (mvPolynomialIff_2.2 fun x =>
  (GaloisActionOnPoints.TraceZeroMulVecInjectiveTheory.subalgebraMatrix.map (D := D₀) (fun x => (mvPolynomialIff_2.1 g.c x).symm) τ x).symm)
theorem subalgebraInProof_8.finiteDimensionalAdjoin : (1 - ε.map τ) * G.map τ = 0 := by rw [Matrix.sub_mul, ← Matrix.map_mul, g.g.fix, Matrix.one_mul, sub_self]
theorem subalgebraInProof_8.isUnitEqResidue : mvPolynomialEqAeval ε G y₀ τ (aevalIff_2 ι y₀) = y₀ := by
  rw [mvPolynomialEqAeval, aevalIff_2, mulVec_mulVec, show ι.map _ = _ from (mvPolynomialIdentity_76 τ ι).symm, ← Matrix.map_mul, g.i, ← add_mulVec, add_sub_cancel, one_mulVec]
theorem subalgebraInProof_8.ad : G.map τ * ad D.L ℝ y = ad D₀.L ℝ (mvPolynomialEqAeval ε G y₀ τ y) * G.map τ := by
  rw [mvPolynomialEqAeval, addIdentity_2, polynomialEqCastHom (g.ofRealIdentity_6 τ), mvPolynomialIff_2.1 (g.ofRealIdentity_6 τ), Matrix.add_mul, Matrix.mul_assoc, g.finiteDimensionalAdjoin, Matrix.mul_zero, add_zero, divEqDivIffNeEq τ g.l]
theorem subalgebraInProof_8.pp (h : v ∈ D.pp y) : G.map τ *ᵥ v ∈ D₀.pp (mvPolynomialEqAeval ε G y₀ τ y) := by
  obtain ⟨w, rfl⟩ := h
  exact ⟨G.map τ *ᵥ w, by simp only [mulVecLin_apply, mulVec_mulVec, g.ad (y₀ := y₀)]⟩
theorem subalgebraInProof_8.zModIff (h₀ : y₀ ∈ D₀.X) (h₁ : aevalIff_2 ι y₀ ∈ D.X) (h : y ∈ D.X) : mvPolynomialEqAeval ε G y₀ τ y ∈ D₀.X := by
  obtain ⟨v, -, rfl, -⟩ := InvariantKernel.A.vIdentity_3 h₁ h
  have a := canonicalHeights_13.1 (normedSpaceMemS (canonicalHeights_13.2 (divEqDivIffNeEq τ g.l v) :) :)
  have b := canonicalHeights_13.1 (normedSpaceMemS (canonicalHeights_13.2 (show (1 - ε.map τ) * 0 = PureShimura.ad D₀.L ℝ (G.map τ *ᵥ v) * (1 - ε.map τ) by
    rw [mul_zero, ← mvPolynomialIff_2.1 (g.ofRealIdentity_6 τ), ← polynomialEqCastHom (g.ofRealIdentity_6 τ), mulVec_mulVec, g.finiteDimensionalAdjoin, zero_mulVec, valueEqZero]) :) :)
  rw [NormedSpace.exp_zero, mul_one] at b
  rw [mvPolynomialEqAeval, b, mulVec_mulVec, a, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_add]
  exact expMembership _ ((g.isUnitEqResidue τ).symm ▸ h₀ : mvPolynomialEqAeval ε G y₀ τ _ ∈ _)
omit g in
theorem aevalIffIdentity_24 {t₀ t} (h : (mvPolynomialInProof_5 F t₀, t) ∈ subalgebraInProof_9 G ∧ Commute (mvPolynomialInProof_5 F t₀) ε) (f₀ : aevalIff_2 t₀ y₀ = y₀) (f : aevalIff_2 t y = y) :
    aevalIff_2 t₀ (G.map τ *ᵥ y) = G.map τ *ᵥ y ∧ aevalIff_2 t₀ (mvPolynomialEqAeval ε G y₀ τ y) = mvPolynomialEqAeval ε G y₀ τ y := by
  have a : matrixInProof_6 t₀ *ᵥ G.map τ *ᵥ y = G.map τ *ᵥ y := by
    rw [mulVec_mulVec, show matrixInProof_6 t₀ = _ from (mvPolynomialIdentity_76 τ t₀).symm, ← matrixEqMul_28 τ h.1, ← mulVec_mulVec]; exact congrArg _ f
  have b : Commute (matrixInProof_6 t₀) (1 - ε.map τ) := (Commute.one_right _).sub_right (mvPolynomialIdentity_76 τ t₀ ▸ h.2.map τ.mapMatrix : Commute (mvPolynomialInProof_5 ℝ t₀) _)
  exact ⟨a, (mulVec_add _ _ _).trans (congrArg₂ _ a ((mulVec_mulVec _ _ _).trans
    ((congrArg (· *ᵥ y₀) b).trans ((mulVec_mulVec _ _ _).symm.trans (congrArg _ f₀)))))⟩
end
variable {κ : Type} [Fintype κ] {τ : κ → F →+* ℝ} (hτ : ∀ x, (AddSubmonoidTotalDegreeCondition_2 F x : ℝ) = ∑ i, τ i x)
section
variable {n m : ℕ} {P : Matrix (Fin n) (Fin m) F} {ψ : FlipCondition n ℚ} {X : FlipCondition m ℝ} {Y : κ → FlipCondition n ℝ}
include hτ
theorem matrixIdentity_512 (h : ∀ i, P.map (τ i) * X = Y i * P.map (τ i)) : matrixInProof_6 (isHomogeneousIdentity P ψ) * X = ∑ i, (P.map (τ i))ᵀ * (matrixInProof_6 ψ * Y i) * P.map (τ i) := by
  simp only [matrixIdentity_586 hτ, sum_mul, Matrix.mul_assoc, h]
theorem matrixIdentity_920 (h : ∀ i, P.map (τ i) * X = Y i * P.map (τ i)) (u v) :
    u ⬝ᵥ (matrixInProof_6 (isHomogeneousIdentity P ψ) * X) *ᵥ v = ∑ i, (P.map (τ i) *ᵥ u) ⬝ᵥ (matrixInProof_6 ψ * Y i) *ᵥ P.map (τ i) *ᵥ v := by
  simp only [matrixIdentity_512 hτ h, sum_mulVec, dotProduct_sum, ← mulVec_mulVec, dotProduct_mulVec u _ᵀ, vecMul_transpose]
variable (d : (isHomogeneousIdentity P ψ).det ≠ 0)
include d
theorem injectiveEval {X' : FlipCondition m ℝ} (h : ∀ i, P.map (τ i) * X = P.map (τ i) * X') : X = X' :=
  (((isUnit_iff_isUnit_det _).2 d.isUnit).map matrixInProof_82).mul_left_cancel (by simp only [← matrixIdentity_81, matrixIdentity_586 hτ, sum_mul, Matrix.mul_assoc, h])
theorem primrecGtRange (h : ∀ i, P.map (τ i) * X = Y i * P.map (τ i)) {v : MatrixMvPolynomialCondition m ℝ} (n : v ≠ 0)
    (k : ∀ i, P.map (τ i) *ᵥ v ≠ 0 → 0 < (P.map (τ i) *ᵥ v) ⬝ᵥ (matrixInProof_6 ψ * Y i) *ᵥ P.map (τ i) *ᵥ v) : 0 < v ⬝ᵥ (matrixInProof_6 (isHomogeneousIdentity P ψ) * X) *ᵥ v := by
  rw [matrixIdentity_920 hτ h]
  refine sum_pos' (fun i _ => (em _).elim (fun e => by rw [e, zero_dotProduct]) fun e => (k i e).le) (by_contra fun z => n
    (mulVec_injective_of_isUnit (((isUnit_iff_isUnit_det _).2 d.isUnit).map matrixInProof_82) ?_))
  simp only [← matrixIdentity_81, matrixIdentity_586 hτ, sum_mulVec, ← mulVec_mulVec, fun i => by_contra fun e => z ⟨i, mem_univ i, k i e⟩, mulVec_zero,
    sum_const_zero]
end
include hτ in
theorem subalgebraInProof_8.instValuationSubringMax (g : subalgebraInProof_8 D₀ D ι ω ε G) : v ⬝ᵥ PureShimura.isKillingDistinct D.L ℝ *ᵥ v = ∑ i, (G.map (τ i) *ᵥ v) ⬝ᵥ PureShimura.isKillingDistinct D₀.L ℝ *ᵥ G.map (τ i) *ᵥ v ∧
    instValuationSubringMax D (aevalIff_2 ι y₀) v = ∑ i, instValuationSubringMax D₀ y₀ (G.map (τ i) *ᵥ v) := by
  have k : ∀ D : Dt, PureShimura.isKillingDistinct D.L ℝ = matrixInProof_6 (PureShimura.isKillingDistinct D.L ℚ) := fun D => Matrix.ext fun _ _ => (Rat.cast_intCast _).symm
  refine ⟨by simpa only [mul_one, k, g.isKillingDistinct] using matrixIdentity_920 hτ (X := 1) (Y := fun _ => 1) (by simp) v v, ?_⟩
  simp only [InvariantKernel.instValuationSubringMax, Dt.summableGtExp, ← mul_neg, k, g.isKillingDistinct]
  refine matrixIdentity_920 hτ (fun i => ?_) v v
  have := canonicalHeights_13.2 (g.ad (y := aevalIff_2 ι y₀) (y₀ := y₀) (τ i))
  rw [g.isUnitEqResidue] at this
  exact canonicalHeights_13.1 (sMembership_32 (linearMapAddApply sMembership_12 (rangeMemSubring (powMemS this 2) 2)) :)
variable {m₀ m : ℕ} {ρ₀ : Fin D₀.n → FlipCondition m₀ ℚ} {matrixInProof_953 a₀ : FlipCondition m₀ ℚ} {z₀ : FlipCondition m₀ ℝ} {t₀ : Fin 2 → FlipCondition D₀.n ℚ} {e₀ : Fin 2 → FlipCondition m₀ ℚ}
  {η : FlipCondition m₀ F} {P : Matrix (Fin m₀) (Fin m) F} {s j : F} {ρ : Fin D.n → FlipCondition m ℚ} {a : FlipCondition m ℚ}
variable (ε G ρ₀ a₀ η P s j ρ a) in
structure transLeExpLeExpLe : Prop where
  v : MulNeZeroMapMulCondition η P
  a2 : η ∈ Algebra.adjoin F {mvPolynomialInProof_5 F a₀ * mvPolynomialInProof_5 F a₀}
  h : (ε, η) ∈ mvPowerSeriesDvdDiagonal F ρ₀
  j2Impl : mvPolynomialInProof_5 F a₀ * mvPolynomialInProof_5 F a₀ * η = j • η
  r : ∀ k, (matrixZModEqEval_2 F ρ₀ (Gᵀ k), ρ k) ∈ subalgebraInProof_9 P
  a : (s • mvPolynomialInProof_5 F a₀, a) ∈ subalgebraInProof_9 P
  s : s ≠ 0 ∧ η ≠ 0 ∧ Algebra.adjoin ℚ {s ^ 2 * j} = ⊤
namespace transLeExpLeExpLe
variable (V : transLeExpLeExpLe ε G ρ₀ a₀ η P s j ρ a) {A : FlipCondition m₀ F} {c : FlipCondition m ℚ}
include V
theorem commuteInProof_15 (h : Commute A (mvPolynomialInProof_5 F a₀)) : Commute A η := mulIdentity_34 h (adjugateEqA V.a2)
theorem isAdicCompleteIdeal {b : FlipCondition m₀ ℚ} (h : a₀ * b = b * a₀) : Commute (mvPolynomialInProof_5 F b) η := V.commuteInProof_15 (Commute.map h.symm (subringMonomial F))
theorem r' (x : MatrixMvPolynomialCondition D.n ℚ) : (matrixZModEqEval_2 F ρ₀ (G *ᵥ subIffIdeal F x), ∑ k, x k • ρ k) ∈ subalgebraInProof_9 P := pderivGt.2 (by rw [mvPolynomialIdentity_228]; exact natDegreeNeEval (fun k => pderivGt.1 (V.r k)) _)
theorem elimCardIdentity_5 (τ : F →+* ℝ) (x) : P.map τ * elimCard_3 ρ x = elimCard_3 ρ₀ (G.map τ *ᵥ x) * P.map τ :=
  natDegreeNeEval (R := ℝ) (fun k => (matrixEqMul_28 τ (V.r k)).trans (by rw [matrixMvPolynomialEq]; rfl)) x
theorem depInProof_5 : mvPolynomialInProof_5 F a₀ * mvPolynomialInProof_5 F a₀ * P = j • P := by rw [← V.v.fix, ← Matrix.mul_assoc, V.j2Impl, Matrix.smul_mul]
theorem aaImpl : ((s ^ 2 * j) • 1, a * a) ∈ subalgebraInProof_9 P := pderivGt.2 <| (pderivGt.1 (forallFinTwoSignIdentityMap V.a V.a :)).trans (by
  rw [smul_mul_smul_comm, Matrix.smul_mul, V.depInProof_5, Matrix.smul_mul, Matrix.one_mul, smul_smul, pow_two])
theorem subringIdentity (f : F) : ∃ Ω ∈ Algebra.adjoin ℚ {a}, (f • 1, Ω) ∈ subalgebraInProof_9 P := by
  obtain ⟨Q, rfl⟩ := Algebra.adjoin_mem_exists_aeval _ _ (V.s.2.2.ge (Algebra.mem_top (x := f)))
  have := aevalMemS V.aaImpl Q
  rw [← Algebra.algebraMap_eq_smul_one, aeval_algebraMap_apply, Algebra.algebraMap_eq_smul_one] at this
  exact ⟨_, adjugateEqA (aeval_mem_adjoin_singleton _ _), this⟩
theorem up (h : A ∈ Algebra.adjoin F {mvPolynomialInProof_5 F a₀}) : ∃ B ∈ Algebra.adjoin ℚ {a}, (A, B) ∈ subalgebraInProof_9 P := by
  induction h using Algebra.adjoin_induction with
  | mem x h =>
    obtain ⟨Ω, u, w⟩ := V.subringIdentity s⁻¹
    exact ⟨_, mul_mem u (Algebra.self_mem_adjoin_singleton _ _), pderivGt.2 <| (pderivGt.1 (forallFinTwoSignIdentityMap w V.a :)).trans (by
      rw [smul_mul_assoc, one_mul, inv_smul_smul₀ V.s.1, h])⟩
  | algebraMap r => exact Algebra.algebraMap_eq_smul_one (A := FlipCondition m₀ F) r ▸ V.subringIdentity r
  | add x y _ _ u w => exact let ⟨_, a, b⟩ := u; let ⟨_, c, d⟩ := w; ⟨_, add_mem a c, linearMapAddApply b d⟩
  | mul x y _ _ u w => exact let ⟨_, a, b⟩ := u; let ⟨_, c, d⟩ := w; ⟨_, mul_mem a c, forallFinTwoSignIdentityMap b d⟩
theorem transitionMapImpl (h : c * a = a * c) : ∃ C, (C, c) ∈ subalgebraInProof_9 P ∧ C * mvPolynomialInProof_5 F a₀ = mvPolynomialInProof_5 F a₀ * C ∧
    ∀ b B, (mvPolynomialInProof_5 F b, B) ∈ subalgebraInProof_9 P → a₀ * b = b * a₀ → c * B = B * c → ∀ φ : F →ₗ[ℚ] ℚ, C.map φ * b = b * C.map φ := by
  obtain ⟨C, u, w⟩ := V.v.transitionMapImpl fun f => (V.subringIdentity f).imp fun _ k => ⟨k.2, mulIdentity_34 h k.1⟩
  obtain ⟨a', k, l⟩ := V.up (Algebra.self_mem_adjoin_singleton _ _)
  exact ⟨C, u, V.v.mulIdentity_541 u l w (V.isAdicCompleteIdeal rfl) (mulIdentity_34 h k), fun b B p q r φ => arithmeticGeneratorsConditionEq φ (V.v.mulIdentity_541 u p w (V.isAdicCompleteIdeal q) r)⟩
theorem subgroupEquiv_4 : P ≠ 0 := fun e => V.s.2.1 (by simpa using V.v.addIdentity_21 (A := 1) (B := 0) (by simp [e]))
variable (p : Pair D₀ m₀ ρ₀ matrixInProof_953 a₀ z₀ t₀ e₀)
include p
theorem mulBoundInProof : ηᵀ * mvPolynomialInProof_5 F matrixInProof_953 = mvPolynomialInProof_5 F matrixInProof_953 * η := mulIdentity_573 (mvPolynomialIdentity_67 p.cm.2.2.1) V.a2
theorem det : (isHomogeneousIdentity P matrixInProof_953).det ≠ 0 := V.v.det (V.mulBoundInProof p) p.cm.2.1
theorem mvPolynomialIdentity {σ : F →+* ℝ} (n : σ j < 0) : a ≠ 0 ∧ ∀ c ∈ Algebra.adjoin ℚ {a}, c ≠ 0 → IsUnit c := by
  refine ⟨fun e => smul_ne_zero (mul_ne_zero (pow_ne_zero 2 V.s.1) fun e : j = 0 => n.ne (by rw [e, map_zero])) V.subgroupEquiv_4 (by
    simpa [e, mvPolynomialEqZero_4] using (pderivGt.1 V.aaImpl).symm), fun c h c0 => ?_⟩
  have k : ∀ x y x' y' : F, (x • 1 + y • mvPolynomialInProof_5 F a₀) * (x' • 1 + y' • mvPolynomialInProof_5 F a₀) * P = ((x * x' + y * y' * j) • 1 + (x * y' + y * x') • mvPolynomialInProof_5 F a₀) * P :=
    fun x y x' y' => by
      simp only [mul_add, add_mul, smul_mul_smul_comm, Matrix.add_mul, Matrix.smul_mul, V.depInProof_5, mul_one, one_mul, Matrix.one_mul]; module
  obtain ⟨x, y, h⟩ : ∃ x y : F, (x • 1 + y • mvPolynomialInProof_5 F a₀, c) ∈ subalgebraInProof_9 P := by
    clear c0
    induction h using Algebra.adjoin_induction with
    | mem x h => exact ⟨0, s, by rw [h, zero_smul, zero_add]; exact V.a⟩
    | algebraMap r => exact ⟨algebraMap ℚ F r, 0, by
        rw [zero_smul, add_zero, algebraMap_smul, ← Algebra.algebraMap_eq_smul_one]; exact algebraMap_mem (subalgebraInProof_9 P) r⟩
    | add _ _ _ _ u w => exact let ⟨x, y, b⟩ := u; let ⟨x', y', d⟩ := w; ⟨x + x', y + y', by
        rw [add_smul, add_smul, add_add_add_comm]; exact linearMapAddApply b d⟩
    | mul _ _ _ _ u w => exact let ⟨x, y, b⟩ := u; let ⟨x', y', d⟩ := w; ⟨_, _, pderivGt.2 ((pderivGt.1 (forallFinTwoSignIdentityMap b d :)).trans (k _ _ _ _))⟩
  have d : x ^ 2 - y ^ 2 * j ≠ 0 := fun e => c0 (V.v.submoduleEqM h iffMapZero (by
    have := congrArg σ e
    rw [map_sub, map_mul, map_pow, map_pow, map_zero] at this
    obtain rfl : y = 0 := by_contra fun k => by nlinarith [sq_nonneg (σ x), mul_neg_of_pos_of_neg (sq_pos_of_ne_zero ((map_ne_zero σ).2 k)) n]
    obtain rfl : x = 0 := by simpa using e
    simp))
  obtain ⟨c', -, h'⟩ := V.up (add_mem (Subalgebra.smul_mem _ (one_mem _) (x / (x ^ 2 - y ^ 2 * j))) (Subalgebra.smul_mem _
    (Algebra.self_mem_adjoin_singleton _ _) (-y / (x ^ 2 - y ^ 2 * j))))
  refine .of_mul_eq_one c' (V.v.submoduleEqM (pderivGt.2 ((pderivGt.1 (forallFinTwoSignIdentityMap h h' :)).trans (k _ _ _ _))) sMembership_12 ?_)
  rw [show x * _ + _ = 1 by field_simp; ring, show x * _ + _ = 0 by ring, one_smul, zero_smul, add_zero]
variable (g : subalgebraInProof_8 D₀ D ι ω ε G)
include g
theorem mulIdentity_772 (x) : matrixZModEqEval_2 F ρ₀ (G *ᵥ x) * η = matrixZModEqEval_2 F ρ₀ (G *ᵥ x) := by rw [(V.commuteInProof_15 (commuteMvPolynomial p _)).eq, ← V.h, g.aevalEqU]
theorem relIndexNeZero (u : MatrixMvPolynomialCondition D₀.n ℚ) : (mvPolynomialInProof_5 F (∑ k, u k • ρ₀ k), ∑ k, (ι *ᵥ u) k • ρ k) ∈ subalgebraInProof_9 P := pderivGt.2 <| (pderivGt.1 (V.r' _)).trans (by
  rw [← mvPolynomialIdentity_22, mulVec_mulVec, g.i, V.h, ← (V.commuteInProof_15 (commuteMvPolynomial p _)).eq, Matrix.mul_assoc, V.v.fix, mvPolynomialIdentity_228])
theorem mvPolynomialMemSubalgebra (k) : (mvPolynomialInProof_5 F (ρ₀ k), ∑ i, ι i k • ρ i) ∈ subalgebraInProof_9 P := by simpa [Pi.single_apply] using V.relIndexNeZero p g (Pi.single k 1)
omit g in
theorem J (τ : F →+* ℝ) {z} (h : P.map τ * z = z₀ * P.map τ) : P.map τ * Jy ρ z y = Jy ρ₀ z₀ (mvPolynomialEqAeval ε G y₀ τ y) * P.map τ := by
  have a : matrixZModEqEval_2 ℝ ρ₀ ((1 - ε.map τ) *ᵥ y₀) = (1 - η.map τ) * _ := subMemS sMembership_12 (sumIdentityMulSumMem τ V.h) y₀
  have b : matrixZModEqEval_2 ℝ ρ₀ y₀ * η.map τ = η.map τ * matrixZModEqEval_2 ℝ ρ₀ y₀ := mvPolynomialIdentity_143 ρ₀ y₀ ▸ Commute.sum_left univ _ _ fun k _ => Commute.smul_left
    (mvPolynomialIdentity_76 τ (ρ₀ k) ▸ (V.isAdicCompleteIdeal (p.lie k k).2.2).map τ.mapMatrix : Commute (mvPolynomialInProof_5 ℝ (ρ₀ k)) (η.map τ)) _
  rw [Jy, Jy, Matrix.mul_add, Matrix.add_mul, h, Matrix.mul_smul, Matrix.smul_mul, V.elimCardIdentity_5, mvPolynomialEqAeval, show elimCard_3 ρ₀ (_ + _) = _ from map_add (matrixZModEqEval_2 ℝ ρ₀) _ _,
    a, sub_mul, ← b, Matrix.add_mul, Matrix.sub_mul, Matrix.mul_assoc _ (η.map τ), ← Matrix.map_mul, V.v.fix, one_mul, sub_self, add_zero]
  rfl
include hτ in
theorem trdegEqM {b B} (h : (mvPolynomialInProof_5 F b, B) ∈ subalgebraInProof_9 P) (c : a₀ * b = b * a₀) (v) :
    (elimCard_3 ρ v ^ 2 * matrixInProof_6 B).trace = ∑ i, (elimCard_3 ρ₀ (G.map (τ i) *ᵥ v) ^ 2 * matrixInProof_6 b).trace := by
  have k : ∀ k l, (matrixInProof_6 (ρ k) * matrixInProof_6 (ρ l) * matrixInProof_6 B).trace = ∑ i, (matrixZModEqEval_2 ℝ ρ₀ ((G.map (τ i))ᵀ k) * matrixZModEqEval_2 ℝ ρ₀ ((G.map (τ i))ᵀ l) * matrixInProof_6 b).trace := fun k l => by
    have := V.mulIdentity_772 p g (Pi.single l 1)
    rw [mulVec_single_one] at this
    rw [matrixIdentity_81, matrixIdentity_81, matrixIdentity_81, ← map_mul, ← map_mul, show (matrixInProof_82 _).trace = _ from (AddMonoidHom.map_trace (Rat.castHom ℝ) _).symm,
      V.v.algebraicIndependentEqZero (forallFinTwoSignIdentityMap (forallFinTwoSignIdentityMap (V.r k) (V.r l)) h), mul_assoc, (V.isAdicCompleteIdeal c).eq, ← mul_assoc, mul_assoc _ _ η, show matrixZModEqEval_2 F ρ₀ (Gᵀ l) * η = _ from this]
    refine (hτ _).trans (sum_congr rfl fun i _ => ?_)
    rw [AddMonoidHom.map_trace (τ i), Matrix.map_mul, Matrix.map_mul, matrixMvPolynomialEq, matrixMvPolynomialEq, mvPolynomialIdentity_76]; rfl
  simp only [show ∀ x, elimCard_3 ρ₀ x = matrixZModEqEval_2 ℝ ρ₀ x from fun _ => rfl, sumIdentity_126]
  simp only [elimCard_3, pow_two, sum_mul, mul_sum, smul_mul_assoc, mul_smul_comm, trace_sum,
    trace_smul, k, smul_sum]
  exact (sum_congr rfl fun _ _ => sum_comm).trans sum_comm
variable {t : Fin 2 → FlipCondition D.n ℚ} {e : Fin 2 → FlipCondition m ℚ} (he : ∀ i, (mvPolynomialInProof_5 F (e₀ i), e i) ∈ subalgebraInProof_9 P)
  (ht : ∀ i, (mvPolynomialInProof_5 F (t₀ i), t i) ∈ subalgebraInProof_9 G ∧ Commute (mvPolynomialInProof_5 F (t₀ i)) ε) (f₀ : ∀ i, aevalIff_2 (t₀ i) y₀ = y₀)
include hτ he ht f₀
theorem mvPolynomialIffAeval {q : ℝ} {i} (h : ∀ k, ∀ u ∈ D₀.pp (mvPolynomialEqAeval ε G y₀ (τ k) y), aevalIff_2 (t₀ i) u = u →
    (elimCard_3 ρ₀ u ^ 2 * matrixInProof_6 (e₀ i)).trace = q * (u ⬝ᵥ isKillingDistinct D₀.L ℝ *ᵥ u)) (m : v ∈ D.pp y) (f : aevalIff_2 (t i) v = v) :
    (elimCard_3 ρ v ^ 2 * matrixInProof_6 (e i)).trace = q * (v ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ v) := by
  rw [V.trdegEqM hτ p g (he i) (p.inv i).2.2.2.2.2.1, (g.instValuationSubringMax hτ (y₀ := y₀)).1, mul_sum]
  exact sum_congr rfl fun k _ => h k _ (g.pp _ m) (aevalIffIdentity_24 _ (ht i) (f₀ i) f).1
theorem evalEqZero {σ : F →+* ℝ} (n : σ j < 0) {z} (hz : ∀ i, P.map (τ i) * z = z₀ * P.map (τ i)) (matrixInProof_62 : z ∈ Algebra.adjoin ℝ {matrixInProof_6 a})
    (h₀ : y₀ ∈ D₀.X) (h₁ : aevalIff_2 ι y₀ ∈ D.X) (lieLeNorm : ∀ i, D.subsemiringDep D (t i) ∧ t i * t i = 1 ∧ (∀ w ∈ TrdegOverCondition_2 D, w * t i = t i * w) ∧ aevalIff_2 (t i) (aevalIff_2 ι y₀) = aevalIff_2 ι y₀)
    (fderivEqAdd : ∀ v ∈ D.pp (aevalIff_2 ι y₀), (∀ i, aevalIff_2 (t i) v = -v) → v = 0) (rk : (e 0).trace = (e 1).trace) : Pair D m ρ (isHomogeneousIdentity P matrixInProof_953) a z t e := by
  have sk : ∀ A B, (A, B) ∈ subalgebraInProof_9 P → Aᵀ * mvPolynomialInProof_5 F matrixInProof_953 = -(mvPolynomialInProof_5 F matrixInProof_953 * A) → Bᵀ * isHomogeneousIdentity P matrixInProof_953 + isHomogeneousIdentity P matrixInProof_953 * B = 0 := fun A B h k => by
    rw [countableLeIntermediateField h (sMembership_32 h) (k.trans (mul_neg _ _).symm), mul_neg, neg_add_cancel]
  have eeImpl : ∀ i, e i * e i = e i := fun i => V.v.submoduleEqM (forallFinTwoSignIdentityMap (he i) (he i)) (he i) ((mvPolynomialIdentity_15 _ _).symm.trans (congrArg _ (p.inv i).2.2.2.1))
  have singleIdentity := fun i => (p.inv i).2.2.2.2.2.1
  have hPowIdentity_20 : ∀ i k, P.map (τ k) * matrixInProof_6 (e i) = matrixInProof_6 (e₀ i) * P.map (τ k) := fun i k => (matrixEqMul_28 _ (he i)).trans (by rw [mvPolynomialIdentity_76]; rfl)
  have d := V.det p
  refine ⟨fun i k => ⟨V.v.submoduleEqM (subMemS (forallFinTwoSignIdentityMap (V.r i) (V.r k)) (forallFinTwoSignIdentityMap (V.r k) (V.r i))) (V.r' fun l => D.L.c i l k) ?_,
    sk _ _ (V.r i) (mvPolynomialIdentity_292 p _), V.v.mvPolynomialNeAeval V.a (V.r i) ((commuteMvPolynomial p _).symm.smul_left s)⟩, ⟨?_, d, sk _ _ V.a (by
      rw [transpose_smul, smul_mul_assoc, mvPolynomialIdentity_67 p.cm.2.2.1, mul_smul_comm, smul_neg]), vanishingIdealEqIdeal (V.mvPolynomialIdentity p n).1 (V.mvPolynomialIdentity p n).2, ?_, matrixInProof_62, ω (s ^ 2 * j),
      (g.cenImpl _).2 ⟨_, rfl⟩, fun i => V.v.submoduleEqM (V.r' _) (forallFinTwoSignIdentityMap V.aaImpl (V.r i)) ?_, fun w m => ?_⟩, fun i => ⟨(lieLeNorm i).1, (lieLeNorm i).2.1, (lieLeNorm i).2.2.1,
      eeImpl i, countableLeIntermediateField (he i) (he i) ((mvPolynomialIdentity_15 _ᵀ _).symm.trans ((congrArg _ (p.inv i).2.2.2.2.1).trans (mvPolynomialIdentity_15 _ _))),
      V.v.mvPolynomialNeAeval V.a (he i) ((Commute.map (singleIdentity i) (subringMonomial F)).smul_left s), fun x => ?_⟩, fun i y hy f => ?_,
    p.prop.imp fun q h => ⟨h.1, fun i y hy f v => V.mvPolynomialIffAeval hτ p g he ht f₀ fun k => h.2 i _ (g.zModIff _ h₀ h₁ hy) (aevalIffIdentity_24 _ (ht i) (f₀ i) f).2⟩,
    Nat.cast_injective ((traceEqRank (eeImpl 0)).symm.trans (rk.trans (traceEqRank (eeImpl 1)))), ?_, _, h₁, fun i => (lieLeNorm i).2.2.2, fderivEqAdd⟩
  · rw [show subIffIdeal F _ = ad D.L F (Pi.single i 1) *ᵥ Pi.single k 1 by ext; simp [ad, subIffIdeal, Pi.single_apply], mulVec_mulVec, g.l, ← mulVec_mulVec,
      mulIdentity_849 p, mulVec_single_one, mulVec_single_one]; rfl
  · rw [isHomogeneousIdentity, ← transpose_map, transpose_mul, transpose_mul, transpose_transpose, show (mvPolynomialInProof_5 F matrixInProof_953)ᵀ = -mvPolynomialInProof_5 F matrixInProof_953 from
      (congrArg (mvPolynomialInProof_5 F) p.cm.1).trans (map_neg (subringMonomial F) _), Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
    exact Matrix.map_neg _ (map_neg _) _
  · rw [matrixIdentity_512 hτ hz, matrixIdentity_586 hτ, mul_sum, ← sum_add_distrib]
    exact sum_eq_zero fun i _ => by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← transpose_mul, hz, transpose_mul, Matrix.mul_assoc _ z₀ᵀ, ← Matrix.add_mul, ← Matrix.mul_add,
        p.cm.2.2.2.2.1, Matrix.mul_zero, Matrix.zero_mul]
  · rw [smul_mul_assoc, one_mul, ← map_smul]
    exact congrArg _ (funext fun k => congrFun₂ (g.o _) k i)
  · obtain ⟨f, rfl⟩ := (g.cenImpl w).1 m
    obtain ⟨Q, rfl⟩ := Algebra.adjoin_mem_exists_aeval _ _ (V.s.2.2.ge (Algebra.mem_top (x := f)))
    exact (aeval_algHom_apply ω.toRatAlgHom _ Q ▸ aeval_mem_adjoin_singleton ℚ _ : ω.toRatAlgHom _ ∈ Algebra.adjoin ℚ _)
  · have k : mvPolynomialInProof_5 F (t₀ i) *ᵥ G *ᵥ subIffIdeal F x = G *ᵥ subIffIdeal F (t i *ᵥ x) := by rw [mulVec_mulVec, ← pderivGt.1 (ht i).1, ← mvPolynomialIdentity_22, mulVec_mulVec]
    exact ⟨fun h => V.v.mvPolynomialNeAeval (V.r' x) (he i) ((mvPolynomialIffCommute p i _).1 (by rw [k,        h])), fun h => g.g.xEqY_12 (k.symm.trans ((mvPolynomialIffCommute p i _).2
      (V.v.mulIdentity_541 (V.r' x) (he i) (V.mulIdentity_772 p g _) (V.isAdicCompleteIdeal (singleIdentity i)) h)))⟩
  · have k := fun k => p.two i _ (g.zModIff (τ k) h₀ h₁ hy) (aevalIffIdentity_24 _ (ht i) (f₀ i) f).2
    have J := fun k => V.J (y := y) (y₀ := y₀) p (τ k) (hz k)
    exact ⟨injectiveEval hτ d fun l => (canonicalHeights_13.1 (forallFinTwoSignIdentityMap (powMemS (canonicalHeights_13.2 (J l) :) 2) (canonicalHeights_13.2 (hPowIdentity_20 i l) :) :)).trans
      ((congrArg (· * _) (k l).1).trans (by rw [Matrix.mul_neg, Matrix.neg_mul, hPowIdentity_20])), fun v u n => primrecGtRange hτ d J n fun l =>
      (k l).2 _ (by rw [mulVec_mulVec, ← hPowIdentity_20, ← mulVec_mulVec, u])⟩
  have e0 := (p.inv 0).2.2.2.1
  obtain ⟨w, -, hw⟩ := wBound_6 (fun _ => detIdentity_2 p.cm.2.2.2.1) (W := kroneckerMapEqTrace (e₀ 1) (e₀ 0)) (fun c m v h => by
    rw [iffAndCongrLeftMulVecMulVec e0] at h ⊢
    simp only [mulVec_mulVec, fun i => mulIdentity_34 (singleIdentity i).symm m]
    rw [← mulVec_mulVec, ← mulVec_mulVec, h.1, h.2]; exact ⟨rfl, mulVec_zero _⟩) (by have := rankIdentity_2 (e₀ 1) (e₀ 0); have := p.cross.2.1; omega)
  obtain ⟨x₀, hx⟩ := V.v.gEqInl (subIffIdeal F w)
  refine (rankIdentity_2 (e 1) _).trans_le (Nat.add_le_add_left (finrankLeMinpoly_2 (w := x₀) fun x h => ?_) _)
  rw [iffAndCongrLeftMulVecMulVec (eeImpl 0)] at h
  have k : ∀ A B x, (A, B) ∈ subalgebraInProof_9 P → A *ᵥ P *ᵥ subIffIdeal F x = P *ᵥ subIffIdeal F (B *ᵥ x) := fun A B x h => by
    rw [mulVec_mulVec, ← pderivGt.1 h, ← mvPolynomialIdentity_22, mulVec_mulVec]
  obtain ⟨A, m, u⟩ := valuationBound_5 (W := isHomogeneousMemAlgebraMap (mvPolynomialInProof_5 F a₀) (subIffIdeal F w)) (x := P *ᵥ subIffIdeal F x) fun φ => by
    obtain ⟨c, m, u⟩ := hw ((iffAndCongrLeftMulVecMulVec e0).2 ⟨(mvPolynomialIdentity_274 φ _ _).symm.trans (by rw [k _ _ x (he 0), h.1]), (mvPolynomialIdentity_274 φ _ _).symm.trans (by
      rw [k _ _ x (he 1), h.2]; ext; simp [subIffIdeal, mulVec, dotProduct])⟩)
    exact ⟨_, mvPolynomialMemAdjoin m, (mvPolynomialIdentity_22 _ _).trans (congrArg (subIffIdeal F) u)⟩
  obtain ⟨B, m', h'⟩ := V.up m
  refine ⟨B, m', V.v.xEqY_12 ((k _ _ _ h').symm.trans ?_)⟩
  rw [hx, mulVec_mulVec, (V.commuteInProof_15 (mulIdentity_34 rfl m).symm).eq, ← mulVec_mulVec, show A *ᵥ _ = _ from u, mulVec_mulVec, V.v.fix]
end transLeExpLeExpLe

end PureShimura.FixedLocusForms.sourceInProof
