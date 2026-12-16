import P.SpecialClosureComplexity.AdicRootDecompositions.ToValRat2

set_option autoImplicit false
noncomputable section
namespace PureShimura.AdicIndexBounds.WeilRestrictionEmbeddings
open Matrix Polynomial
open L (MvPolynomialIsHomogeneousCondition)
open E (snocLast)
open InvariantKernel (matrixInProof_8)

theorem mulIdentity_410 {R : Type} [Ring R] {e k d : R} (a : e * k = k * e) (b : e * d = d * e) (c : k * (1 - e) = 1 - e)
    (h : e * (d * k) = e * (k * d) ∨ d * k * e = k * d * e) : d * k = k * d := by
  have p : e * (d * k) = d * k * e := by rw [← mul_assoc, b, mul_assoc, a, mul_assoc]
  have q : e * (k * d) = k * d * e := by rw [← mul_assoc, a, mul_assoc, b, mul_assoc]
  rw [p, q, or_self] at h
  calc d * k = d * (k * (1 - e)) + d * k * e := by noncomm_ring
    _ = k * (1 - e) * d + k * (e * d) := by rw [c, h, b, mul_sub, sub_mul, b, mul_one, one_mul, mul_assoc]
    _ = k * d := by noncomm_ring
theorem injectiveCastRingHom {u : ℂ} {c : ℕ} (u0 : u ≠ 0) (h : ∀ k, 0 < k → k ≤ 2 * c → u ^ k ≠ 1) : Set.InjOn (fun i : ℤ => u ^ i) (Set.Icc (-c) c) := by
  have p : ∀ i ∈ Set.Icc (-c : ℤ) c, ∀ j ∈ Set.Icc (-c : ℤ) c, u ^ i = u ^ j → ¬ i < j := fun i a j b e n =>
    h (j - i).toNat (by omega) (by have := a.1; have := b.2; omega) (by
      rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), zpow_sub₀ u0, e, div_self (zpow_ne_zero _ u0)])
  exact fun i a j b e => le_antisymm (not_lt.1 (p j b i a e.symm)) (not_lt.1 (p i a j b e))
theorem normLeHouse {l : ℕ} [Fact l.Prime] {a : ℤ} {q : ℕ} (h : a ∣ q) (q0 : 0 < q) : 0 < ‖(a : ℚ_[l])‖ ∧ ‖(a : ℚ_[l])‖⁻¹ ≤ ‖(q : ℚ_[l])‖⁻¹ := by
  obtain ⟨k, e⟩ := h
  have p : 0 < ‖(q : ℚ_[l])‖ := norm_pos_iff.2 (Nat.cast_ne_zero.2 q0.ne')
  have : ‖(q : ℚ_[l])‖ ≤ ‖(a : ℚ_[l])‖ := by
    rw [← Int.cast_natCast, e, Int.cast_mul, norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (Padic.norm_int_le_one _)
  exact ⟨p.trans_le this, inv_anti₀ p this⟩

variable {D D₁ : Dt} {F : snocLast} {ε : FlipCondition D.n ℂ} {q : ℕ} (b : Bc D D₁ F ε q) {l : ℕ} [Fact l.Prime] (v : valuationSubringInProof l) {a : Type}
def polynomialMvPolynomial (y : MatrixMvPolynomialCondition D₁.n ℚ_[l]) : MatrixMvPolynomialCondition D.n ℂ := b.J' *ᵥ (v.κ ∘ y)
def subalgebraInProof_9 (A : FlipCondition D₁.n ℚ_[l]) (A₀ : FlipCondition D.n ℂ) : Prop := b.J' * A.map v.κ = A₀ * b.J'
def numberFieldHeight (y : MatrixMvPolynomialCondition D₁.n ℚ_[l]) (y₀ : MatrixMvPolynomialCondition D.n ℂ) (F₀ : snocLast) : Prop :=
  ∀ σ : valuationSubringArithmeticAction, b.J'.map σ *ᵥ (v.κ ∘ y) = 0 ∨ ∃ ρ, v.commuteInProof ρ ∧ ValuationAlgebraMapCondition F₀ σ ρ ∧ b.J'.map σ *ᵥ (v.κ ∘ y) = ρ ∘ y₀
variable {b v} {A B e₁ e : FlipCondition D₁.n ℚ_[l]} {A₀ B₀ e₀ : FlipCondition D.n ℂ} {x y h : MatrixMvPolynomialCondition D₁.n ℚ_[l]} {y₀ : MatrixMvPolynomialCondition D.n ℂ} {F₀ : snocLast}
theorem subalgebraInProof_9.mul (p : subalgebraInProof_9 b v A A₀) (r : subalgebraInProof_9 b v B B₀) : subalgebraInProof_9 b v (A * B) (A₀ * B₀) := by
  unfold subalgebraInProof_9 at *; rw [ofRealIdentity_4, ← Matrix.mul_assoc, p, Matrix.mul_assoc, r, Matrix.mul_assoc]
theorem subalgebraInProof_9.inlIdentity (p : subalgebraInProof_9 b v A A₀) (y : MatrixMvPolynomialCondition D₁.n ℚ_[l]) : polynomialMvPolynomial b v (A *ᵥ y) = A₀ *ᵥ polynomialMvPolynomial b v y := by
  unfold subalgebraInProof_9 polynomialMvPolynomial at *; rw [valuationStrictBound, mulVec_mulVec, p, mulVec_mulVec]
theorem subalgebraInProof_9.aevalIdentity (p : subalgebraInProof_9 b v A A₀) (r : subalgebraInProof_9 b v A B₀) : A₀ * ε = B₀ * ε := by
  rw [← b.jjImpl.1, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← p, ← r]
theorem subalgebraInProof_266 : subalgebraInProof_9 b v 0 0 := by unfold subalgebraInProof_9; rw [matrixEqZero_4, Matrix.mul_zero, Matrix.zero_mul]
theorem subalgebraInProof_105 {g : subalgebraInProof_2 D₁.n} (h : b.mvPolynomialInProof_6 g A₀) : subalgebraInProof_9 b v (existsCastSubmatrix l g).1 A₀ := by unfold subalgebraInProof_9; rw [matrixIdentity_126, h.2]
theorem valueEqZero_423 : polynomialMvPolynomial b v 0 = 0 := by unfold polynomialMvPolynomial; rw [valueEqZero_36, mulVec_zero]
theorem subIdentity_232 : polynomialMvPolynomial b v (x - y) = polynomialMvPolynomial b v x - polynomialMvPolynomial b v y := by unfold polynomialMvPolynomial; rw [valuationSubringInProof_28, mulVec_sub]
theorem numberFieldHeight.mvPolynomialInProof_3 (p : numberFieldHeight b v y y₀ F₀) {r : ℝ} (tendstoGtAtTop : 0 ≤ r) (h : subringInProof v.toVal r y₀) : subringInProof (subIffIdeal l) (l ^ q.factorization l * r) y :=
  subringIff_7.1 <| subringToVal b tendstoGtAtTop fun σ => by
    rcases p σ with e | ⟨ρ, d, -, e⟩ <;> rw [e]
    exacts [fun i => (map_zero _).trans_le tendstoGtAtTop, (subringIff_17 d).2 h]
theorem numberFieldHeight.cardIdentityEqZero (hε : ε ∈ cenImpl D.L ℂ) (p : numberFieldHeight b v y y₀ F₀) {c : ℕ} (h : Zd D.L c y₀) : Zd D₁.L c y :=
  (iffAevalIffSubIff v.κ).1 <| matrixZeroMul_3 b hε fun σ => by
    rcases p σ with e | ⟨ρ, -, -, e⟩ <;> rw [e]
    exacts [topUniqueLeBiSup c, (iffAevalIffSubIff ρ).2 h]
theorem subalgebraInProof_262 (hε : ε ∈ cenImpl D.L ℂ) (y : MatrixMvPolynomialCondition D₁.n ℚ_[l]) : subalgebraInProof_9 b v (ad D₁.L ℚ_[l] y) (ad D.L ℂ (polynomialMvPolynomial b v y)) := by
  unfold subalgebraInProof_9; rw [subIff_2]; exact hom b hε (.refl ℂ) _
theorem reflSubalgebraMem (hε : ε ∈ cenImpl D.L ℂ) {i : ℤ} (m : y ∈ wt D₁.L h i) : polynomialMvPolynomial b v y ∈ wt D.L (polynomialMvPolynomial b v h) i :=
  mulVecMulVecMulVecSmulMem_3 (hom b hε (.refl ℂ) _) ((mulVecMulVecMulVecSmulMem_4 v.κ).2 m)
theorem numberFieldHeight.aevalEqU (p : numberFieldHeight b v y y₀ F₀) (y0Impl : y₀ ≠ 0) (f : ∀ i j, y₀ i * y₀ j ∈ F₀) {δ : subalgebraInProof_2 D₁.n} (u : b.mvPolynomialInProof_6 δ A₀) {P : ℂ[X]}
    (e : aeval A₀ P = ad D.L ℂ y₀) {k : SubsemiringDepSubringCondition D₁.n l} (g : k ∈ G D₁.L ℚ_[l]) (c : (existsCastSubmatrix l δ).1 * k.1 = k.1 * (existsCastSubmatrix l δ).1) : k.1 *ᵥ y = y := by
  have H (K) (g : K ∈ G D₁.L ℂ) (c : K.1 * matrixInProof_8 δ.1 = matrixInProof_8 δ.1 * K.1) : K.1 *ᵥ b.J *ᵥ y₀ = b.J *ᵥ y₀ := by
    refine PureShimura.L.injectiveLieAlgebra D₁.mem (K.isUnit.mul_right_cancel ?_)
    rw [← (iffSubmoduleMemIInf.1 g).1, b.jjImpl.2.2.2.2.2.2, ← e, Matrix.mul_assoc b.J, ← mapDomainEqDegree u.2 P, ← Matrix.mul_assoc b.J, ← mul_assoc,
      ← (iffSubmoduleMemIInf.1 g).2 _ b.jjImpl.2.2.2.2.1, mul_assoc, mapDomainEqDegree c P, mul_assoc]
  have c' : k.1.map v.κ * matrixInProof_8 δ.1 = matrixInProof_8 δ.1 * k.1.map v.κ := by rw [← matrixIdentity_126 (v := v), ← ofRealIdentity_4, ← ofRealIdentity_4, c]
  refine subMemSubmodule_2 v.κ ?_
  rw [valuationStrictBound, submoduleZMod_55 b (v.κ ∘ y), mulVec_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rcases p σ with e | ⟨ρ, -, r, e⟩ <;> rw [e]
  · rw [mulVec_zero, mulVec_zero]
  obtain ⟨j, hj⟩ := Function.ne_iff.1 y0Impl
  have s : ρ ∘ y₀ = (σ (y₀ j) / ρ (y₀ j)) • σ ∘ y₀ := funext fun i => by
    rw [Pi.smul_apply, Function.comp_apply, Function.comp_apply, smul_eq_mul, div_mul_eq_mul_div, ← map_mul, r _ (f j i), map_mul,
      mul_div_cancel_left₀ _ ((_root_.map_ne_zero ρ).2 hj)]
  have : (k.1.map v.κ).map σ.symm *ᵥ b.J *ᵥ y₀ = b.J *ᵥ y₀ := H _ (generalLinearGroupMembership (σ.symm : ℂ →+* ℂ) (generalLinearGroupMembership v.κ g))
    (show (k.1.map v.κ).map σ.symm * _ = _ * (k.1.map v.κ).map σ.symm by rw [← matrixIdentity_80 σ.symm, ← ofRealIdentity_4, ← ofRealIdentity_4, c'])
  rw [s, mulVec_smul, mulVec_smul, ← valuationStrictBound, ← existsPolyLie σ (k.1.map v.κ), ← valuationStrictBound, this]

variable (t : MvPolynomialTotalDegreeCondition b v e₁)
include t
theorem MvPolynomialTotalDegreeCondition.xEqY_86 (p : e₁ *ᵥ x = x) (r : e₁ *ᵥ y = y) (h : polynomialMvPolynomial b v x = polynomialMvPolynomial b v y) : x = y := by rw [← p, ← r]; exact t.mulIdentityMatrixEq h
theorem MvPolynomialTotalDegreeCondition.aEqB_32 (p : e₁ * A = A) (r : e₁ * B = B) (h : subalgebraInProof_9 b v A A₀) (h' : subalgebraInProof_9 b v B B₀) (e : A₀ = B₀) : A = B := by
  rw [← p, ← r]; exact t.mulIdentity_322 (h.trans (e ▸ h'.symm))
theorem MvPolynomialTotalDegreeCondition.cjImpl (p : e₁ *ᵥ y = y) (le : F₀ ≤ F) : numberFieldHeight b v y (polynomialMvPolynomial b v y) F₀ := fun σ =>
  (t.cases p σ).imp_right fun ⟨ρ, a, c, d⟩ => ⟨ρ, a, fun z m => c z (le m), d⟩
theorem MvPolynomialTotalDegreeCondition.valGt (p : e₁ * A = A) {r : ℝ} (tendstoGtAtTop : 0 ≤ r) (h : matrixInProof_25 v.toVal r (b.J' * A.map v.κ)) : matrixInProof_25 (subIffIdeal l) (l ^ q.factorization l * r) A :=
  fun i j => (t.cjImpl (y := fun i => A i j) (funext fun i => congrFun (congrFun p i) j) le_rfl).mvPolynomialInProof_3 tendstoGtAtTop (fun i => h i j) i
variable (hε : ε ∈ cenImpl D.L ℂ)
include hε
theorem MvPolynomialTotalDegreeCondition.isUnitInProof {i : ℤ} (p : e₁ *ᵥ y = y) (m : polynomialMvPolynomial b v y ∈ wt D.L (polynomialMvPolynomial b v h) i) : y ∈ wt D₁.L h i :=
  iffEndMemEigenspaceIff.2 <| t.xEqY_86 (by rw [mulVec_mulVec, t.distBound_5 hε, ← mulVec_mulVec, p]) (by rw [mulVec_smul, p]) <| by
    rw [(subalgebraInProof_262 hε h).inlIdentity, iffEndMemEigenspaceIff.1 m]; unfold polynomialMvPolynomial; rw [mapsEq, mulVec_smul, map_intCast]
theorem MvPolynomialTotalDegreeCondition.aevalEqU {g : SubsemiringDepSubringCondition D₁.n l} (m : g ∈ G D₁.L ℚ_[l]) (r : subalgebraInProof_9 b v g.1 A₀) (p : e₁ *ᵥ y = y) (h : A₀ *ᵥ polynomialMvPolynomial b v y = polynomialMvPolynomial b v y) :
    g.1 *ᵥ y = y := t.xEqY_86 (by rw [mulVec_mulVec, (iffSubmoduleMemIInf.1 m).2 _ (t.distBound_5 hε), ← mulVec_mulVec, p]) p ((r.inlIdentity y).trans h)
theorem MvPolynomialTotalDegreeCondition.mulIdentity_365 {δ : subalgebraInProof_2 D₁.n} (u : b.mvPolynomialInProof_6 δ A₀) {P : ℂ[X]} (e : aeval (ad D.L ℂ (polynomialMvPolynomial b v h)) P = A₀) {k : SubsemiringDepSubringCondition D₁.n l}
    (g : k ∈ G D₁.L ℚ_[l]) (o : k.1 * (1 - e₁) = 1 - e₁) (f : k.1 *ᵥ h = h) : (existsCastSubmatrix l δ).1 * k.1 = k.1 * (existsCastSubmatrix l δ).1 := by
  refine mulIdentity_410 ((iffSubmoduleMemIInf.1 g).2 _ (t.distBound_5 hε)) ((iffSubmoduleMemIInf.1 (generalLinearGroupMembership _ u.1)).2 _ (t.distBound_5 hε)) o (.inl (t.mulIdentity_322 ?_))
  have p : b.J' * matrixInProof_8 δ.1 = b.J' * aeval (ad D₁.L ℂ (v.κ ∘ h)) P := by
    rw [u.2, ← e]; exact (mapDomainEqDegree (hom b hε (.refl ℂ) _) P).symm
  have r : k.1.map v.κ * ad D₁.L ℂ (v.κ ∘ h) = ad D₁.L ℂ (v.κ ∘ h) * k.1.map v.κ := by rw [← subIff_2, ← ofRealIdentity_4, ← ofRealIdentity_4, (iffSubmoduleMemIInf.1 g).1, f]
  obtain ⟨K, s⟩ : ∃ K : FlipCondition D.n ℂ, b.J' * k.1.map v.κ = K * b.J' := ⟨_, aevalIdentity_5 b (.refl ℂ) ((iffSubmoduleMemIInf.1 (generalLinearGroupMembership v.κ g)).2 _ b.jjImpl.2.2.2.2.1)⟩
  rw [ofRealIdentity_4, ofRealIdentity_4, matrixIdentity_126, ← Matrix.mul_assoc, ← Matrix.mul_assoc, p, s, Matrix.mul_assoc, Matrix.mul_assoc, p, ← mapDomainEqDegree r P,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, s]
theorem MvPolynomialTotalDegreeCondition.idealSpan_4 {c c' : ℕ} {E E' : MatrixMvPolynomialCondition D₁.n ℚ_[l]} {P : Prop} (T : PrimrecPrimrecRelCondition D.L c e₀ (polynomialMvPolynomial b v h) (polynomialMvPolynomial b v x) (polynomialMvPolynomial b v E) (polynomialMvPolynomial b v E') P) (le : c ≤ c')
    (r : subalgebraInProof_9 b v e e₀) (eeImpl : ε * e₀ = e₀) (he : e₁ * e = e) (hh : e₁ *ᵥ h = h) (hx : e₁ *ᵥ x = x) (hE : e₁ *ᵥ E = E)
    (hF : e₁ *ᵥ E' = E') : PrimrecPrimrecRelCondition D₁.L c' e h x E E' P := by
  have s1 {y} (h : e *ᵥ y = y) : e₁ *ᵥ y = y := by rw [← h, mulVec_mulVec, he]
  have totalDegreeIffEval {y} (h : e *ᵥ y = y) : e₀ *ᵥ polynomialMvPolynomial b v y = polynomialMvPolynomial b v y := by rw [← r.inlIdentity, h]
  have up {y} (h : e₁ *ᵥ y = y) (p : e₀ *ᵥ polynomialMvPolynomial b v y = polynomialMvPolynomial b v y) : e *ᵥ y = y :=
    t.xEqY_86 (by rw [mulVec_mulVec, he]) h ((r.inlIdentity y).trans p)
  have nz {y} (h : e *ᵥ y = y) (p : polynomialMvPolynomial b v y = 0) : y = 0 := t.xEqY_86 (s1 h) (mulVec_zero _) (p.trans valueEqZero_423.symm)
  have s2 (a) : e₁ * (ad D₁.L ℚ_[l] a * e) = ad D₁.L ℚ_[l] a * e := by rw [← mul_assoc, t.distBound_5 hε, mul_assoc, he]
  have s3Impl (a) : e₁ * (e * a) = e * a := by rw [← mul_assoc, he]
  have e' : e₀ * ε = e₀ := ((isUnit_iff_isUnit_det _).2 (PureShimura.L.detNeZero D.mem).isUnit).mul_left_cancel (by
    rw [← mul_assoc, ← T.powMemIdeal.2.1, mul_assoc, ← mulIdentity_236 hε, ← mul_assoc, ← transpose_mul, eeImpl])
  refine ⟨⟨t.aEqB_32 (s3Impl _) he (r.mul r) r T.powMemIdeal.1, aEqB_10 v.κ ?_, fun a p => ⟨t.aEqB_32 (s2 a) (s3Impl _) ((subalgebraInProof_262 hε a).mul r) (r.mul (subalgebraInProof_262 hε a))
      (T.powMemIdeal.2.2 _ (totalDegreeIffEval p)).1, fun z => nz p ((T.powMemIdeal.2.2 _ (totalDegreeIffEval p)).2 ?_)⟩⟩, ⟨up hh T.mem.1, up hE T.mem.2.1, up hF T.mem.2.2.1,
      t.aEqB_32 (s2 _) (mul_zero _) ((subalgebraInProof_262 hε _).mul r) subalgebraInProof_266 (by rw [subIdentity_232, r.inlIdentity, T.mem.2.2.2.1]),
      fun z => T.mem.2.2.2.2.1 (z ▸ valueEqZero_423), fun z => T.mem.2.2.2.2.2 (z ▸ valueEqZero_423)⟩,
    ⟨(t.cjImpl hh le_rfl).cardIdentityEqZero hε (topUniqueBiSupMono T.cardIdentityEqZero.1 le), (t.cjImpl hx le_rfl).cardIdentityEqZero hε T.cardIdentityEqZero.2.1, t.isUnitInProof hε hx T.cardIdentityEqZero.2.2.1, t.isUnitInProof hε hE T.cardIdentityEqZero.2.2.2.1,
      t.isUnitInProof hε hF T.cardIdentityEqZero.2.2.2.2⟩, fun y i k p m m' n => T.subalgebraGt _ i k (totalDegreeIffEval p) (reflSubalgebraMem hε m) (reflSubalgebraMem hε m') (mt (nz p) n),
    fun n => t.isUnitInProof hε hE (T.one n), fun n => ?_⟩
  · rw [ofRealIdentity_4, ofRealIdentity_4, aevalMatrixEq, transpose_map]
    refine mulIdentity_795 b hε fun σ => ?_
    by_cases n : subringInProof_3 v F σ
    · obtain ⟨ρ, d, g⟩ := n
      exact ⟨e₀.map ρ, by rw [mulIdentity_396 b d g, r, ofRealIdentity_4, matrixReflEq b.rat.2.1 g], by rw [← aevalMatrixEq ρ, ← transpose_map, ← ofRealIdentity_4, ← ofRealIdentity_4, T.powMemIdeal.2.1]⟩
    · exact ⟨0, by rw [t.mulEqZero_17.1 he σ n, Matrix.zero_mul], by simp⟩
  · have := ((subalgebraInProof_262 hε a).mul r).aevalIdentity (z ▸ subalgebraInProof_266)
    rwa [mul_assoc, e', zero_mul] at this
  · obtain ⟨a1, a2, a3, a4Impl, m, ackBound_2⟩ := T.two n
    exact ⟨up hx a1, t.isUnitInProof hε hE a2, t.isUnitInProof hε hF a3, t.xEqY_86 (by rw [mulVec_mulVec, t.distBound_5 hε, ← mulVec_mulVec, hF]) hx
      (((subalgebraInProof_262 hε E).inlIdentity E').trans a4Impl), m, fun y i p w n => ackBound_2 _ i (totalDegreeIffEval p) (reflSubalgebraMem hε w) (mt (nz p) n)⟩
end PureShimura.AdicIndexBounds.WeilRestrictionEmbeddings
