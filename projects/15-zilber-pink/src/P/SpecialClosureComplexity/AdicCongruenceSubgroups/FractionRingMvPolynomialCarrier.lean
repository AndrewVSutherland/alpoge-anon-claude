import P.SpecialClosureComplexity.AdicRootDecompositions.ToValRat2
import P.SpecialClosureComplexity.AdicCongruenceSubgroups.IndexDivisors

set_option autoImplicit false
noncomputable section
namespace PureShimura.AdicIndexBounds.WeilRestrictionEmbeddings
open Matrix Polynomial
open L (MvPolynomialIsHomogeneousCondition)
open E (snocLast)
open InvariantKernel (matrixInProof_8)

theorem metricStrictBound {n l : ℕ} [Fact l.Prime] {x : Fin n → ℚ_[l]} {z : ℚ_[l]} {t : ℝ} {m : ℕ} (ht : t * l ^ m < l)
    (H : ∀ s, 0 ≤ s → (∀ i, ‖x i‖ ≤ s) → ‖z‖ ≤ t * s) {s : ℝ} (s0 : 0 ≤ s) (h : ∀ i, ‖x i‖ ≤ s) : ‖z‖ ≤ ((l : ℝ) ^ m)⁻¹ * s := by
  have analyticAtInProof : (0 : ℝ) < l := Nat.cast_pos.2 (Fact.out : l.Prime).pos
  by_cases e : x = 0
  · exact ((H 0 le_rfl fun i => by simp [e]).trans_eq (mul_zero t)).trans (by positivity)
  obtain ⟨i, hi⟩ := Function.ne_iff.1 e
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ (‖x ·‖) ⟨i, Finset.mem_univ i⟩
  have p : 0 < ‖x j‖ := (norm_pos_iff.2 hi).trans_le (hj i (Finset.mem_univ i))
  have := (Padic.norm_le_pow_iff_norm_lt_pow_add_one (z / x j) (-m)).2 (by
    rw [norm_div, zpow_add_one₀ analyticAtInProof.ne', _root_.zpow_neg, zpow_natCast, ← div_eq_inv_mul]
    exact ((div_le_iff₀ p).2 (H _ p.le fun i => hj i (Finset.mem_univ i))).trans_lt ((lt_div_iff₀ (by positivity)).2 ht))
  rw [norm_div, div_le_iff₀ p, _root_.zpow_neg, zpow_natCast] at this
  exact this.trans (mul_le_mul_of_nonneg_left (h j) (by positivity))

section
variable {n : ℕ} (L : LieLattice n) {K : Type} [Field K] (v : Val K)
def FractionRingMvPolynomialCarrier (h : MatrixMvPolynomialCondition n K) (r : ℝ) (g : FlipCondition n K) : Prop :=
  ∀ i, ∀ x ∈ lo L h i, ∀ s, 0 ≤ s → subringInProof v s x → ∃ y ∈ lo L h i, subringInProof v s y ∧ subringInProof v (|r| * s) (g *ᵥ x - y)
variable {L v} {g : GL (Fin n) K} {h : MatrixMvPolynomialCondition n K} {r : ℝ}
theorem matrixIff_22 : g ∈ intermediateFieldAlgebraicClosure L v h r ↔ (matrixInProof_25 v 1 g.1 ∧ FractionRingMvPolynomialCarrier L v h r g.1) ∧ matrixInProof_25 v 1 g⁻¹.1 ∧ FractionRingMvPolynomialCarrier L v h r g⁻¹.1 := Submonoid.mem_units_iff _ _
theorem mvPolynomialIffMatrix_3 : g ∈ mvPolynomialInProof_23 L v r ↔ g ∈ G L K ∧ (matrixInProof_25 v 1 g.1 ∧ matrixInProof_25 v |r| (g.1 - 1)) ∧ matrixInProof_25 v 1 g⁻¹.1 ∧ matrixInProof_25 v |r| (g⁻¹.1 - 1) :=
  Subgroup.mem_inf.trans (and_congr_right' (Submonoid.mem_units_iff _ _))
theorem subringInProof_103 {a : Type} {x y : a → K} (p : subringInProof v r x) (q : subringInProof v r y) : subringInProof v r (x - y) := by
  rw [sub_eq_add_neg]; exact subringInProof.add p fun i => by simpa using q i
end

variable {D D₁ : Dt} {F : snocLast} {ε : FlipCondition D.n ℂ} {q : ℕ} (b : Bc D D₁ F ε q)
section
variable {K : Type} [Field K] {v : Val K}
theorem matrixInProof_331 {r : ℝ} (tendstoGtAtTop : 0 ≤ r) {A : FlipCondition D.n K} (h : matrixInProof_25 v r A) : matrixInProof_25 v r (b.ext K A) := fun i j => by
  rw [Bc.ext, Matrix.sum_apply]
  refine logBound_12 _ tendstoGtAtTop fun k _ => ?_
  simpa only [one_mul, mul_one] using ((show matrixInProof_25 v 1 (idealEqTop K (b.O k * b.ι)) from fun _ _ => oneBound_126 v _).mul h one_pos.le tendstoGtAtTop).mul
    (show matrixInProof_25 v 1 (idealEqTop K (b.X k)) from fun _ _ => oneBound_126 v _) (by positivity) one_pos.le i j
theorem subIdentity_90 (A : FlipCondition D.n K) : b.ext K A - 1 = b.ext K (A - 1) := by
  have := congrArg (Int.castRingHom K).mapMatrix b.one.1
  rw [map_one, map_sum] at this
  rw [← this, Bc.ext, Bc.ext, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, RingHom.mapMatrix_apply, ofRealIdentity_4]; rfl
end

variable {l : ℕ} [Fact l.Prime] {v : valuationSubringInProof l}
theorem valuationBoundAdjoinSingletonEq (hε : ε ∈ cenImpl D.L ℂ) {k : FlipCondition D.n ℚ_[l]} {k₁ : FlipCondition D₁.n ℚ_[l]}
    (e : ∀ σ : valuationSubringArithmeticAction, b.J'.map σ * k₁.map v.κ = k.map v.κ * b.J'.map σ) (i1Impl : matrixInProof_25 (subIffIdeal l) 1 k₁) {h : MatrixMvPolynomialCondition D₁.n ℚ_[l]} {h₀ : MatrixMvPolynomialCondition D.n ℂ}
    (hc : ∀ σ : valuationSubringArithmeticAction, b.J'.map σ *ᵥ (v.κ ∘ h) = 0 ∨ ∃ ρ, v.commuteInProof ρ ∧ b.J'.map σ *ᵥ (v.κ ∘ h) = ρ ∘ h₀) {r B : ℝ} {c m : ℕ}
    (f : FractionRingMvPolynomialCarrier D.L v.toVal h₀ r (k.map v.κ)) (z : Zd D₁.L c h) (constantZeroImpl : 0 ≤ B)
    (g : ∀ S : Set ℤ, ∃ π ∈ Algebra.adjoin ℚ {ad D₁.L ℂ (v.κ ∘ h)}, matrixInProof_25 v.toVal B π ∧ ∀ i, ∀ y ∈ wt D₁.L (v.κ ∘ h) i,
      (i ∈ S → π *ᵥ y = y) ∧ (i ∉ S → π *ᵥ y = 0))
    (N : B * (l ^ q.factorization l * (|r| * l ^ q.factorization l)) * l ^ m < l) : FractionRingMvPolynomialCarrier D₁.L (subIffIdeal l) h ((l : ℝ) ^ m)⁻¹ k₁ := by
  intro i x valuationBound s s0 lx
  obtain ⟨π, p1, p2, p3Impl⟩ := g {j | ¬ j ≤ i}
  rw [Algebra.adjoin_singleton_eq_range_aeval] at p1
  obtain ⟨p, p1⟩ := p1
  obtain ⟨π, rfl⟩ : ∃ π' : FlipCondition D₁.n ℚ_[l], π'.map v.κ = π := ⟨_, by rw [aevalIdentity_47, subIff_2]; exact p1⟩
  have l1 : (1 : ℝ) ≤ l ^ m := one_le_pow₀ (Nat.one_le_cast.2 (Fact.out : l.Prime).pos)
  have A : subringInProof (subIffIdeal l) (((l : ℝ) ^ m)⁻¹ * s) (π *ᵥ k₁ *ᵥ x) := fun j => metricStrictBound N (fun s s0 lx => by
    have : ∀ σ : valuationSubringArithmeticAction, ∃ y ∈ lo D.L (b.J'.map σ *ᵥ (v.κ ∘ h)) i, subringInProof v.toVal (|r| * (l ^ q.factorization l * s))
        (k.map v.κ *ᵥ b.J'.map σ *ᵥ (v.κ ∘ x) - y) := fun σ => by
      have a1 := mulVecAddAddMemMem (hom b hε σ _) (comapBound_2 v.κ valuationBound)
      have a2 := (matrixToVal v b.toAffinePoint.2.1 b.rat.2.2.2.1 σ).inlIdentity (subringIff_7.2 lx) (by positivity) s0
      generalize b.J'.map σ *ᵥ (v.κ ∘ x) = u at a1 a2
      rcases hc σ with c0 | ⟨ρ, d, c0⟩ <;> rw [c0] at a1 ⊢
      · refine ⟨_, mulVecAddAddMemMem (A := k.map v.κ) (by simp [PureShimura.L.valueEqZero]) a1, fun j => ?_⟩
        rw [sub_self, Pi.zero_apply, map_zero]; positivity
      · obtain ⟨y, y1Impl, -, y2⟩ := f i (ρ.symm ∘ u) (by simpa only [show ρ.symm ∘ ρ ∘ h₀ = h₀ from xIdentity_60 ρ.symm h₀] using comapBound_2 ρ.symm a1) _
          (by positivity) ((subringIff_17 (commuteInProof_17 d)).2 a2)
        exact ⟨_, comapBound_2 ρ y1Impl, by simpa only [valuationSubringInProof_28, valuationStrictBound, matrixCommuteEq d, xIdentity_60] using (subringIff_17 d).2 y2⟩
    choose y y1Impl y2 using this
    have E : v.κ ∘ (π *ᵥ k₁ *ᵥ x) = π.map v.κ *ᵥ ∑ σ ∈ b.s, b.J.map σ *ᵥ (k.map v.κ *ᵥ b.J'.map σ *ᵥ (v.κ ∘ x) - y σ) := by
      rw [valuationStrictBound, valuationStrictBound, submoduleZMod_55 b (k₁.map v.κ *ᵥ _), mulVec_sum, mulVec_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [mulVec_sub, mulVec_sub, submoduleISupInduction_2 (π.map v.κ *ᵥ · = 0) (mulVec_zero _) (fun x y p q => by rw [mulVec_add, p, q, add_zero])
        (fun j a y m => (p3Impl j y m).2 (not_not.2 a)) (mulVecAddAddMemMem (hom' b hε σ _) (y1Impl σ)), sub_zero, mulVec_mulVec _ (b.J'.map σ), e,
        ← mulVec_mulVec]
    have := p2.inlIdentity (x := ∑ σ ∈ b.s, b.J.map σ *ᵥ (k.map v.κ *ᵥ b.J'.map σ *ᵥ (v.κ ∘ x) - y σ)) (fun j => by
      rw [Finset.sum_apply]
      exact logBound_12 _ (by positivity) fun σ _ => (matrixToVal v b.toAffinePoint.2.1 b.rat.2.2.1 σ).inlIdentity (y2 σ) (by positivity) (by positivity) j)
      constantZeroImpl (by positivity : (0 : ℝ) ≤ l ^ q.factorization l * (|r| * (l ^ q.factorization l * s)))
    rw [← E] at this
    exact (subringIff_7.1 this j).trans_eq (by ring)) s0 lx
  refine ⟨k₁ *ᵥ x - π *ᵥ k₁ *ᵥ x, iccISupSubtypeEq z (fun y => y - π *ᵥ y ∈ lo D₁.L h i) (by simp) (fun x y p q => by
      simpa only [mulVec_add, add_sub_add_comm] using add_mem p q) (fun j _ y m => ?_) _,
    subringInProof_103 (one_mul s ▸ i1Impl.inlIdentity lx one_pos.le s0) fun j => (A j).trans (mul_le_of_le_one_left s0 (inv_le_one_of_one_le₀ l1)), ?_⟩
  · have := p3Impl j _ ((mulVecMulVecMulVecSmulMem_4 v.κ).2 m)
    rw [← valuationStrictBound, ← valueEqZero_36 v.κ] at this
    by_cases a : j ≤ i
    · rw [subMemSubmodule_2 _ (this.2 (not_not.2 a)), sub_zero]; exact yMembership_2 a m
    · rw [subMemSubmodule_2 _ (this.1 a), sub_self]; exact zero_mem _
  · rwa [sub_sub_cancel, abs_of_nonneg (by positivity)]

theorem onePoint_9 (hE : PtsMatrixCondition) : MvPolynomialFactorizationCondition := by
  intro c c₁
  obtain ⟨N, hN⟩ := matrixAeval c₁
  refine ⟨N + 2, fun C C' hC => ⟨0, fun D D' i q s τ q₁ κ l m k hk p0 k₁ g₁ e₁ => ?_⟩⟩
  obtain ⟨-, -, ePImpl, -, -, num, prodEqZero⟩ := κ.on l m
  rw [ePImpl]
  generalize κ.d l m = d at prodEqZero
  have hε := s.detBound.1.fa.2.2.1
  obtain ⟨Φ, hΦ⟩ := (hE _ _ _ _ _ κ.b hε).1 ℚ_[l] (τ.v l).κ
  have t : MvPolynomialTotalDegreeCondition κ.b (τ.v l) d.e₁ := ⟨prodEqZero.on.1, fun σ n => (prodEqZero.off σ n).1⟩
  have l1 : (1 : ℝ) ≤ l.1 := Nat.one_le_cast.2 l.2.pos
  have tendstoGtAtTop := (τ.pl l m).2.2.2.1
  have ok : SubringLamCondition κ.D₁.L (τ.v l).toVal c₁ (l.1 ^ q₁.factorization l) := ⟨d.ok.1.1, by
    rw [← aevalMatrixEq (τ.v l).κ, ← RingHom.mapMatrix_apply, ← RingHom.map_det, ← map_natCast (τ.v l).κ, ← map_mul, (τ.v l).nm]
    exact d.ok.1.2⟩
  have e1 {y} (h : d.e *ᵥ y = y) : d.e₁ *ᵥ y = y := by rw [← h, mulVec_mulVec, d.cut.2.2.1]
  have H (k) (hk : k ∈ mvPolynomialInProof_23 D.L (subIffIdeal l) (l.1 ^ (C * q₁.factorization l))⁻¹) (p0 : matrixValuationSubring (τ.v l) k ∈ subgroupEquiv_4 τ l) (k₁) (e : k₁ = (Φ ⟨k, hk.1⟩).1.1) :
      (matrixInProof_25 (subIffIdeal l) 1 k₁ ∧ matrixInProof_25 (subIffIdeal l) |((l.1 : ℝ) ^ (C * q₁.factorization l))⁻¹| (k₁ - 1)) ∧
      ∀ h ∈ [d.h, d.h'], FractionRingMvPolynomialCarrier κ.D₁.L (subIffIdeal l) h ((l.1 : ℝ) ^ (τ.a l + C * q₁.factorization l))⁻¹ k₁ := by
    obtain ⟨a1, -, a2⟩ := hΦ ⟨k, hk.1⟩
    rw [← e] at a1 a2
    have i1Impl : matrixInProof_25 (subIffIdeal l) 1 k₁ := a1 ▸ matrixInProof_331 κ.b one_pos.le (mvPolynomialIffMatrix_3.1 hk).2.1.1
    refine ⟨⟨i1Impl, by rw [a1, subIdentity_90]; exact matrixInProof_331 κ.b (abs_nonneg _) (mvPolynomialIffMatrix_3.1 hk).2.1.2⟩, fun h heightLeExp => ?_⟩
    have z : Zd κ.D₁.L c₁ h := by
      rcases List.mem_pair.1 heightLeExp with rfl | rfl
      exacts [d.ty.1.cardIdentityEqZero.1, d.ty.2]
    refine valuationBoundAdjoinSingletonEq κ.b hε a2 i1Impl (h₀ := τ.h) (fun σ => ?_) (matrixIff_22.1 p0.2).1.2 z (by positivity) (hN _ _ _ _ _ ok _ ((iffAevalIffSubIff _).2 z)
      (subringIff_7.2 (d.valuationLePow.1 h (by rcases List.mem_pair.1 heightLeExp with rfl | rfl <;> simp)))) (lt_of_le_of_lt ?_ num)
    · rcases List.mem_pair.1 heightLeExp with rfl | rfl
      · exact (t.cases (e1 d.ty.1.mem.1) σ).imp_right fun ⟨ρ, a, _, b⟩ => ⟨ρ, a, prodEqZero.on.2.2.1 ▸ b⟩
      · by_cases n : subringInProof_3 (τ.v l) i.F σ
        · exact .inl (by rw [← t.on n, ← mulVec_mulVec, ← valuationStrictBound, d.cut.2.2.2.2, valueEqZero_36, mulVec_zero])
        · exact (prodEqZero.off σ n).2.2.imp_right fun ⟨ρ, a, _, b⟩ => ⟨ρ, a, b⟩
    · generalize q₁.factorization l = β
      rw [abs_of_pos tendstoGtAtTop, show ((l.1 : ℝ) ^ β) ^ N * (l.1 ^ β * (τ.r l * l.1 ^ β)) * l.1 ^ (τ.a l + C * β) =
        τ.r l * l.1 ^ (τ.a l + (C + (N + 2)) * β) by ring]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ l1 (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _)) tendstoGtAtTop.le
  obtain ⟨a1, -, a2⟩ := hΦ ⟨k, hk.1⟩
  have algebraMapIdentity_6 : k₁ = (Φ ⟨k, hk.1⟩).1 := Units.ext (e₁.trans a1.symm)
  obtain ⟨u1, primrecGtUnpair⟩ := H k hk p0 k₁.1 (by rw [algebraMapIdentity_6])
  obtain ⟨w1Impl, w2Impl⟩ := H k⁻¹ (inv_mem hk) (map_inv (matrixValuationSubring (τ.v l)) k ▸ inv_mem p0) k₁⁻¹.1
    (by rw [algebraMapIdentity_6]; exact congrArg (·.1.1) (map_inv Φ ⟨k, hk.1⟩).symm)
  rw [← algebraMapIdentity_6] at a2
  obtain ⟨⟨⟨morMvPolynomialGt, valuationLtOne_3⟩, pt⟩, -⟩ := p0
  replace valuationLtOne_3 := fun σ : valuationSubringArithmeticAction => mulIff_2.1 valuationLtOne_3 _ ⟨σ, rfl⟩
  replace pt := fun a m => aIdentity_7.1 (Subgroup.mem_iInf.1 (Subgroup.mem_iInf.1 pt a) m)
  have a3 : κ.b.J' * k₁.1.map (τ.v l).κ = (matrixValuationSubring (τ.v l) k).1 * κ.b.J' := a2 (.refl ℂ)
  have c1 := (iffSubmoduleMemIInf.1 g₁).2 _ d.cut.1
  refine ⟨⟨⟨⟨mvPolynomialIffMatrix_3.2 ⟨g₁, u1, w1Impl⟩, mulIff_2.2 ?_⟩, aIdentity_7.2 ?_⟩, matrixIff_22.2 ⟨⟨u1.1, primrecGtUnpair _ (by simp)⟩, w1Impl.1, w2Impl _ (by simp)⟩⟩,
    matrixIff_22.2 ⟨⟨u1.1, primrecGtUnpair _ (by simp)⟩, w1Impl.1, w2Impl _ (by simp)⟩⟩
  · rintro _ (rfl | rfl)
    · have := t.mulIdentity_322 (A := d.e * k₁.1) (B := k₁.1 * d.e) (by
        rw [ofRealIdentity_4, ofRealIdentity_4, ← Matrix.mul_assoc, ← Matrix.mul_assoc, prodEqZero.on.2.1, a3, Matrix.mul_assoc, Matrix.mul_assoc, prodEqZero.on.2.1, a3,
          ← Matrix.mul_assoc, ← Matrix.mul_assoc]
        exact congrArg (· * κ.b.J') (valuationLtOne_3 (.refl ℂ)))
      rwa [← mul_assoc, ← mul_assoc, c1, mul_assoc k₁.1, d.cut.2.2.1] at this
    · refine aEqB_10 (τ.v l).κ (aEqB_47 κ.b fun σ => ?_)
      have := mulIff_3.1 ((s.detBound.1.ww.2.2.2.2.2.2.2 _ (generalLinearGroupMembership (σ.symm : ℂ →+* ℂ) morMvPolynomialGt)).1 (mulIff_3.2 (aEqB_10 σ (by
        rw [ofRealIdentity_4, ofRealIdentity_4]; exact (existsPolyLie σ (matrixValuationSubring (τ.v l) k).1).symm ▸ valuationLtOne_3 σ))) fun a m => aIdentity_7.2 (subMemSubmodule_2 σ (by
        rw [valuationStrictBound]; exact (existsPolyLie σ (matrixValuationSubring (τ.v l) k).1).symm ▸ pt _ (integralBoundBound σ m))))
      replace this : s.w.1.map σ * k.1.map (τ.v l).κ = k.1.map (τ.v l).κ * s.w.1.map σ := by
        rw [← existsPolyLie σ (k.1.map _), ← ofRealIdentity_4, ← ofRealIdentity_4]; exact congrArg (Matrix.map · σ) this
      rw [ofRealIdentity_4, ofRealIdentity_4, matrixIdentity_126, ← Matrix.mul_assoc, ← Matrix.mul_assoc, up κ.b κ.mulIdentity_9.2.1, a2, Matrix.mul_assoc, Matrix.mul_assoc,
        up κ.b κ.mulIdentity_9.2.1, a2, ← Matrix.mul_assoc, ← Matrix.mul_assoc, this]
  · have e2 : d.e₁ *ᵥ (d.x - d.e *ᵥ d.x) = d.x - d.e *ᵥ d.x := by rw [mulVec_sub, mulVec_mulVec, d.cut.2.2.1, d.cut.2.2.2.1]
    have e3Impl : κ.b.J' *ᵥ ((τ.v l).κ ∘ (d.x - d.e *ᵥ d.x)) = τ.x - i.e *ᵥ τ.x := by
      rw [valuationSubringInProof_28, valuationStrictBound, mulVec_sub, mulVec_mulVec, prodEqZero.on.2.1, ← mulVec_mulVec, prodEqZero.on.2.2.2]
    have := t.mulIdentityMatrixEq (x := k₁.1 *ᵥ (d.x - d.e *ᵥ d.x)) (y := d.x - d.e *ᵥ d.x) (by
      rw [valuationStrictBound, mulVec_mulVec, a3, ← mulVec_mulVec, e3Impl]
      rcases τ.evalEqSuccAbove.mem.2.2.2.2 with h | h
      · exact pt _ (h ▸ s.detBound.1.mu.2.2.2.2.1)
      · rw [h, sub_self, mulVec_zero])
    rwa [mulVec_mulVec, c1, ← mulVec_mulVec, e2] at this
end PureShimura.AdicIndexBounds.WeilRestrictionEmbeddings
