import P.SpecialClosureComplexity.AdicRootDecompositions.Mono

set_option autoImplicit false
noncomputable section
namespace PureShimura.AdicIndexBounds.IndexIInfLeIndexIInfNeZeroTheory
open Matrix Finset DivisorsPrimePowOneMemDivisorsTheory ProdFilterNotMulProdFilterMemPrimeTheory
open E (snocLast)
open W (aevalIff_2)

section
variable {n : ℕ} {L : LieLattice n} {K : Type} [Field K] {v : Val K} {r r' b : ℝ} {g k : GL (Fin n) K}
theorem matrixInProof_185 {ι κ : Type} {A : Matrix ι κ K} (h : matrixInProof_25 v r A) (l : r ≤ r') : matrixInProof_25 v r' A := fun i j => (h i j).trans l
theorem matrixInProof_212 {ι κ : Type} {A : Matrix ι κ K} (h : matrixInProof_25 v r A) : matrixInProof_25 v r (-A) := fun i j => (v.ν.map_neg _).trans_le (h i j)
theorem matrixInProof_508 {ι κ : Type} (A : Matrix ι κ ℤ) : matrixInProof_25 v 1 (idealEqTop K A) := fun _ _ =>
  v.sumLeMul.apply_intCast_le_one (by simp) v.ν.map_one v.ν.map_neg
theorem mvPolynomialIffMatrix_2 (p : 0 ≤ r) : g ∈ mvPolynomialInProof_23 L v r ↔ g ∈ G L K ∧ Bd v 1 g ∧ matrixInProof_25 v r (g.1 - 1) := by
  refine ⟨fun h => ⟨h.1, ⟨h.2.1.1, h.2.2.1⟩, abs_of_nonneg p ▸ h.2.1.2⟩, fun ⟨a, b, c⟩ => ⟨a, ⟨b.1, (abs_of_nonneg p).symm ▸ c⟩, b.2, ?_⟩⟩
  change matrixInProof_25 v _ (g⁻¹.1 - 1)
  rw [abs_of_nonneg p, show g⁻¹.1 - 1 = -(g⁻¹.1 * (g.1 - 1)) by rw [mul_sub, Units.inv_mul, mul_one, neg_sub]]
  exact matrixInProof_212 (one_mul r ▸ b.2.mul c one_pos.le p)
theorem mvPolynomialBound_7 (p : 0 ≤ r) (l : r ≤ r') : mvPolynomialInProof_23 L v r ≤ mvPolynomialInProof_23 L v r' := fun _ h =>
  let ⟨a, b, c⟩ := (mvPolynomialIffMatrix_2 p).1 h; (mvPolynomialIffMatrix_2 (p.trans l)).2 ⟨a, b, matrixInProof_185 c l⟩
theorem cardInProof_3 (h : Bd v r g) (h' : Bd v r' k) (p : 0 ≤ r) (p' : 0 ≤ r') : Bd v (r * r') (g * k) :=
  ⟨h.1.mul h'.1 p p', by rw [_root_.mul_inv_rev, mul_comm r]; exact h'.2.mul h.2 p' p⟩
theorem mulMemMvPolynomial_2 (hg : g ∈ G L K) (h : Bd v b g) (m : k ∈ mvPolynomialInProof_23 L v r) (b0Impl : 0 ≤ b) (p : 0 ≤ r) (l : b * r * b ≤ 1) :
    g⁻¹ * k * g ∈ mvPolynomialInProof_23 L v (b * r * b) := by
  have f : ∀ k ∈ mvPolynomialInProof_23 L v r, matrixInProof_25 v (b * r * b) ((g⁻¹ * k * g).1 - 1) := fun k m => by
    rw [show (g⁻¹ * k * g).1 - 1 = g⁻¹.1 * (k.1 - 1) * g.1 by
      rw [mul_sub, sub_mul, mul_one, Units.inv_mul, Units.val_mul, Units.val_mul]]
    exact (h.2.mul ((mvPolynomialIffMatrix_2 p).1 m).2.2 b0Impl p).mul h.1 (mul_nonneg b0Impl p) b0Impl
  have f' : ∀ k ∈ mvPolynomialInProof_23 L v r, matrixInProof_25 v 1 (g⁻¹ * k * g).1 := fun k m => by simpa using (matrixInProof_185 (f k m) l).add matrixMatrix_2
  exact (mvPolynomialIffMatrix_2 (by positivity)).2 ⟨mul_mem (mul_mem (inv_mem hg) m.1) hg, ⟨f' k m, by
    simpa only [_root_.mul_inv_rev, inv_inv, mul_assoc] using f' _ (inv_mem m)⟩, f k m⟩
end
theorem logBound_15 {D : Dt} {M : ℕ} {δ w : subalgebraInProof_2 D.n} (g : subgroupInProof_12 D M δ w) (l : PrImpl) {k η : SubsemiringDepSubringCondition D.n l} (hk : k ∈ g.P l)
    (h : η ∈ mvPolynomialInProof_23 D.L (subIffIdeal l) ‖((M ^ 3 : ℕ) : ℚ_[l])‖) : (k * g.t l)⁻¹ * η * (k * g.t l) ∈ g.K' l := by
  obtain ⟨-, a, b, c, d⟩ := (g.lo l).subMembership
  obtain ⟨k1Impl, k2Impl, -⟩ := (mvPolynomialIffMatrix_2 (norm_nonneg _)).1 (a hk)
  have p : (0 : ℝ) < l.1 ^ M.factorization l := pow_pos (one_pos.trans (expLeY l)) _
  have e : 1 * l.1 ^ M.factorization l * ‖((M ^ 3 : ℕ) : ℚ_[l])‖ * (1 * l.1 ^ M.factorization l) =
      ((l.1 : ℝ) ^ M.factorization l)⁻¹ := by
    rw [Nat.cast_pow, norm_pow, idealEqLog l g.pos.2.1]; field_simp
  exact b (e ▸ mulMemMvPolynomial_2 (mul_mem k1Impl c) (cardInProof_3 k2Impl d one_pos.le p.le) h (by positivity) (norm_nonneg _)
    (e ▸ inv_le_one_of_one_le₀ (one_le_pow₀ (expLeY l).le)))
section
variable {D D₁ : Dt} {F : snocLast} {ε : FlipCondition D.n ℂ} {q : ℕ} (b : Bc D D₁ F ε q)
theorem evalIdentityIdentity_2 {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (k : FlipCondition D.n R) : (b.ext R k).map f = b.ext R' (k.map f) := by
  ext; simp [Bc.ext, idealEqTop, Matrix.sum_apply, mul_apply]
theorem matrixInProof_331 {K : Type} [Field K] {v : Val K} {r : ℝ} {k : FlipCondition D.n K} (h : matrixInProof_25 v r k) (p : 0 ≤ r) : matrixInProof_25 v r (b.ext K k) := fun i j => by
  rw [Bc.ext, Matrix.sum_apply]
  exact logBound_12 _ p fun a _ => by simpa using ((matrixInProof_508 _).mul h one_pos.le p).mul (matrixInProof_508 (b.X a)) (by simpa) one_pos.le i j
theorem mvPolynomialMembership_32 {K : Type} [Field K] {v : Val K} {r : ℝ} {Φ : G D.L K →* G D₁.L K} (h : ∀ k, (Φ k).1.1 = b.ext K k.1.1) (p : 0 ≤ r)
    (k : G D.L K) (m : k.1 ∈ mvPolynomialInProof_23 D.L v r) : (Φ k).1 ∈ mvPolynomialInProof_23 D₁.L v r := by
  obtain ⟨-, a, c⟩ := (mvPolynomialIffMatrix_2 p).1 m
  refine (mvPolynomialIffMatrix_2 p).2 ⟨(Φ k).2, ⟨h k ▸ matrixInProof_331 b a.1 one_pos.le, ?_⟩, ?_⟩
  · rw [← InvMemClass.coe_inv, ← map_inv, h]; exact matrixInProof_331 b a.2 one_pos.le
  · have := h 1
    rw [map_one] at this
    rw [h, show (1 : FlipCondition D₁.n K) = b.ext K 1 from this, Bc.ext, Bc.ext, ← sum_sub_distrib]
    simpa only [Bc.ext, Matrix.mul_sub, Matrix.sub_mul] using matrixInProof_331 b c p
theorem mulIdentity_367 (rankOfIsUnitIsUnit : SubsemiringDepAevalIffCondition) (ex : PtsMatrixCondition) (e : ε ∈ cenImpl D.L ℂ) {g : subalgebraInProof_2 D.n} (h : g ∈ Q D) : ∃ g₁ ∈ Q D₁,
    g₁.1 * idealEqTop ℚ b.ι = idealEqTop ℚ b.ι * g.1 ∧ ∀ l : PrImpl, (existsCastSubmatrix l g₁).1 = b.ext _ (existsCastSubmatrix l g).1 ∧ (existsCastSubmatrix l g₁)⁻¹.1 = b.ext _ (existsCastSubmatrix l g)⁻¹.1 := by
  obtain ⟨Φ, hΦ⟩ := (ex _ _ _ _ _ b e).1 ℚ (Rat.castHom ℂ)
  have y0Impl : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  have k : ∀ (l : PrImpl) a, (existsCastSubmatrix l (Φ a).1).1 = b.ext _ (existsCastSubmatrix l a.1).1 := fun l a =>
    (congrArg (·.map (Rat.castHom ℚ_[l])) (hΦ a).1).trans (evalIdentityIdentity_2 b _ _)
  refine ⟨Φ ⟨g, h.1⟩, ((rankOfIsUnitIsUnit D₁).1 _ (Φ _).2).2.2 ⟨_, b.toAffinePoint.2.2.1.2.2.2.1 _ y0Impl, ?_⟩, (hΦ _).2.1, fun l => ⟨k l _, ?_⟩⟩
  · have := b.toAffinePoint.2.2.1.2.2.2.1 _ ((((rankOfIsUnitIsUnit D).1 g h.1).2.1.1 h).2.2.2 _ y0Impl)
    change matrixInProof_4 _ *ᵥ matrixInProof_4 _ *ᵥ _ ∈ _ at this ⊢
    rwa [mulVec_mulVec, ← L.mulIdentity_4, (hΦ _).2.1, L.mulIdentity_4, ← mulVec_mulVec]
  · rw [← map_inv, ← map_inv, ← InvMemClass.coe_inv, ← map_inv]; exact k l _
end
theorem comapDistinct {Γ H : Type} [Group Γ] [Group H] (ϱ : Γ →* H) (S : Subgroup H) (s : Finset H) (h : ∀ g, ∃ a ∈ s, a⁻¹ * ϱ g ∈ S) :
    (S.comap ϱ).index ≠ 0 ∧ (S.comap ϱ).index ≤ s.card := by
  choose a a1 a2 using h
  have f : Function.Injective fun x : Γ ⧸ S.comap ϱ => (⟨a x.out, a1 _⟩ : s) := fun x y e => by
    have := mul_mem (inv_mem (a2 x.out)) ((show a x.out = a y.out from Subtype.ext_iff.1 e) ▸ a2 y.out : (a x.out)⁻¹ * ϱ y.out ∈ S)
    rw [← x.out_eq, ← y.out_eq]
    exact QuotientGroup.eq.2 (by simpa [mul_assoc] using this)
  have := Finite.of_injective _ f
  exact ⟨Subgroup.index_ne_zero_of_finite, (Nat.card_le_card_of_injective _ f).trans_eq (by simp)⟩
variable {D D' : Dt} {i : subalgebraInProof D D'} {c q c₁ C C' q₁ : ℕ} {s : EmbeddingDimAddSubgroupToOverData i c q} {τ : periodPair_4 s}
theorem factorizationBound (κ : SubalgebraSubgroupFactorizationData τ c₁ C C' q₁) {l : PrImpl} (m : l ∉ τ.𝓛) : κ.M.factorization l ≤ C' * q₁.factorization l := by
  have : (l.1 ^ κ.M.factorization l).Coprime (τ.N ^ 2) := Nat.Coprime.pow _ _ (Nat.Coprime.prod_right fun a h =>
    Nat.Coprime.pow_right _ ((Nat.coprime_primes l.2 a.2).2 fun e => m (Subtype.ext e ▸ h)))
  simpa using (l.2.pow_dvd_iff_le_factorization (pow_pos κ.b.toAffinePoint.2.1 _).ne').1
    (this.dvd_of_dvd_mul_right ((Nat.ordProj_dvd _ _).trans κ.num.2.2.2.2))
theorem addBound_6 (κ : SubalgebraSubgroupFactorizationData τ c₁ C C' q₁) : D.n ≤ c₁ :=
  (κ.b.toAffinePoint.2.2.1.2.1.ge.trans (rank_le_height _)).trans ((Nat.le_add_right _ _).trans κ.num.2.1)

theorem onePointReplace (lim : SubringCharZeroCondition_2) (onePoint_9 : MvPolynomialFactorizationCondition) (logLeFinrank : GeneralPositionCountCondition_2) (ex : PtsMatrixCondition) (rankOfIsUnitIsUnit : SubsemiringDepAevalIffCondition) (valuationEqOne_13 : MatrixSubringCondition_7) : InlConditionSubgroupEquivCondition := by
  intro C₃ c c₁
  obtain ⟨C₀, onePoint_9⟩ := onePoint_9 c c₁
  refine ⟨C₀, fun C C' hC => ?_⟩
  obtain ⟨_, onePoint_9⟩ := onePoint_9 C C' hC
  refine ⟨C₃ + (C + 3 * C') * c₁ ^ 2, fun D D' i q s τ q₁ κ => ?_⟩
  replace onePoint_9 := onePoint_9 D D' i q s τ q₁ κ
  have hAevalIdentity_11 := s.detBound.1.fa.2.2.1
  choose Φ hΦ using fun l : PrImpl => (ex _ _ _ _ _ κ.b hAevalIdentity_11).1 _ (τ.v l).κ
  have M0 : 0 < κ.M ^ 3 := pow_pos κ.g.pos.2.1 3
  refine ⟨⟨⟨{X | ∃ A : FlipCondition D.n ℤ, A.map Int.cast = X ∧ ∀ l : PrImpl, ∃ k, Bd (subIffIdeal l) 1 k.1 ∧ (Φ l k).1 ∈ κ.g.P l ∧
    matrixInProof_25 (subIffIdeal l) ‖((κ.M ^ 3 : ℕ) : ℚ_[l])‖ (k.1.1 - idealEqTop _ A)}, ?_⟩, 1, Matrix.map_one _ Int.cast_zero Int.cast_one, fun l =>
      ⟨1, ⟨matrixMatrix_2, matrixMatrix_2⟩, by rw [map_one]; exact one_mem _, fun a b => by simp [idealEqTop]⟩⟩, ?_, ?_⟩
  · rintro _ _ ⟨A, rfl, a⟩ ⟨B, rfl, b⟩
    refine ⟨A * B, Matrix.map_mul (f := Int.castRingHom _), fun l => ?_⟩
    obtain ⟨k, k1Impl, k2Impl, k3⟩ := a l
    obtain ⟨k', k1', matrixIdentity_41, hK1InProof_5⟩ := b l
    refine ⟨k * k', one_mul (1 : ℝ) ▸ cardInProof_3 k1Impl k1' one_pos.le one_pos.le, by rw [map_mul]; exact mul_mem k2Impl matrixIdentity_41, ?_⟩
    rw [show (k * k').1.1 - idealEqTop _ (A * B) = k.1.1 * (k'.1.1 - idealEqTop _ B) + (k.1.1 - idealEqTop _ A) * idealEqTop _ B by
      rw [show idealEqTop ℚ_[l] (A * B) = idealEqTop _ A * idealEqTop _ B from Matrix.map_mul (f := Int.castRingHom _), Subgroup.coe_mul, Units.val_mul]
      noncomm_ring]
    exact matrixInProof_25.add (by simpa only [one_mul] using k1Impl.1.mul hK1InProof_5 one_pos.le (norm_nonneg _))
      (by simpa only [mul_one] using k3.mul (matrixInProof_508 B) (norm_nonneg _) one_pos.le)
  · rintro R r2 zMod_4 γ₀ hγ ⟨A, hA, a⟩ α hα
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hα
    obtain ⟨matrixGeneralLinearGroup_3, dotProductInProof⟩ := (((rankOfIsUnitIsUnit D).2.1 3 _ three_pos).2 dvd_rfl).1 ⟨γ₀, hγ, rfl⟩
    obtain ⟨γ₁, g1, g2, continuousLinearMapInProof⟩ := mulIdentity_367 κ.b rankOfIsUnitIsUnit ex hAevalIdentity_11 matrixGeneralLinearGroup_3
    obtain ⟨y, hy, γ, hγ, e⟩ := zMod_4 (γ₁⁻¹ * x) ⟨mul_mem (inv_mem g1) (r2 hx).1, fun l => by
      obtain ⟨k₀, p₀, p₁⟩ := (r2 hx).2 l
      obtain ⟨k, k1Impl, k2Impl, k3⟩ := a l
      obtain ⟨z1Impl, z2Impl, -⟩ := (mvPolynomialIffMatrix_2 (norm_nonneg _)).1 (dotProductInProof l)
      have powMemAddSubmonoid : matrixInProof_25 (subIffIdeal l) ‖((κ.M ^ 3 : ℕ) : ℚ_[l])‖ (idealEqTop _ A - (existsCastSubmatrix l (existsIsUnitFactorial γ₀)).1) := fun a b => by
        obtain ⟨z, hz⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (congrFun₂ hA a b).symm
        change ‖((A a b : ℤ) : ℚ_[l]) - ((γ₀.1 a b : ℚ) : ℚ_[l])‖ ≤ _
        rw [Rat.cast_intCast, ← Int.cast_sub, hz, Int.cast_mul, norm_mul, Int.cast_natCast]
        exact mul_le_of_le_one_right (norm_nonneg _) (Padic.norm_int_le_one z)
      have := logBound_15 κ.g l (mul_mem (inv_mem k2Impl) p₀) (mvPolynomialMembership_32 κ.b (fun k => (hΦ l k).1) (norm_nonneg _) (⟨_, z1Impl⟩⁻¹ * k)
        ((mvPolynomialIffMatrix_2 (norm_nonneg _)).2 ⟨Subtype.property _, one_mul (1 : ℝ) ▸ cardInProof_3 ⟨z2Impl.2, z2Impl.1⟩ k1Impl one_pos.le one_pos.le, by
          have := z2Impl.2.mul (k3.add powMemAddSubmonoid) one_pos.le (norm_nonneg _)
          rwa [one_mul, sub_add_sub_cancel, mul_sub, Units.inv_mul] at this⟩))
      rw [map_mul, map_inv, Subgroup.coe_mul, InvMemClass.coe_inv,
        show (Φ l ⟨_, z1Impl⟩).1 = existsCastSubmatrix l γ₁ from Units.ext ((hΦ l _).1.trans (continuousLinearMapInProof l).1.symm)] at this
      exact ⟨_, mul_mem (inv_mem k2Impl) p₀, by simpa [mul_assoc] using mul_mem this p₁⟩⟩
    refine ⟨_, mem_image_of_mem _ hy, γ⁻¹, inv_mem hγ, ?_⟩
    change _ * (existsIsUnitFactorial γ₀).1 = (existsIsUnitFactorial γ⁻¹).1 * _
    rw [map_inv, e, Matrix.mul_assoc, ← g2, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Units.val_mul, ← Units.val_mul]
    congr 2
    group
  intro Γ _ ρ residueEqZero h
  choose ϱ li _ using fun l : PrImpl => lim D Γ ρ l (τ.v l) residueEqZero
  have kroneckerMapEqTrace : ∀ (l : PrImpl) j, j ≤ (C + 3 * C') * q₁.factorization l → let H := (mvPolynomialInProof_23 D.L (subIffIdeal l) (l.1 ^ j)⁻¹).comap (ϱ l)
      H.index ≠ 0 ∧ H.index ≤ l.1 ^ ((C + 3 * C') * c₁ ^ 2 * q₁.factorization l) := fun l j hj => by
    obtain ⟨t, t1, t2⟩ := logLeFinrank _ D.L l 0 j
    have := comapDistinct (ϱ l) _ t fun g => t2 _ (li l g).1.1 ((pow_zero (l.1 : ℝ)).symm ▸ ((mvPolynomialIffMatrix_2 (norm_nonneg _)).1 (li l g).1).2.1)
    refine ⟨this.1, this.2.trans (t1.trans (Nat.pow_le_pow_right l.2.pos ?_))⟩
    rw [mul_zero, zero_add, mul_right_comm]
    exact Nat.mul_le_mul hj (Nat.pow_le_pow_left (addBound_6 κ) 2)
  classical
  have key : ∀ l : PrImpl, ∃ H : Subgroup Γ, H.index ≠ 0 ∧ H.index ≤ (if l ∈ τ.𝓛 then C₃ else 1) *
      l.1 ^ ((C + 3 * C') * c₁ ^ 2 * q₁.factorization l) ∧ ∀ g ∈ H, (Φ l ⟨_, (li l g).1.1⟩).1 ∈ κ.g.P l := fun l => by
    split_ifs with m
    · obtain ⟨a, b⟩ := h l m _ (li l)
      obtain ⟨a', b'⟩ := kroneckerMapEqTrace l (C * q₁.factorization l) (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
      exact ⟨_, Subgroup.index_inf_ne_zero a a', Subgroup.index_inf_le.trans (Nat.mul_le_mul b b'), fun g k =>
        onePoint_9 l m _ k.2 k.1 _ (Subtype.property _) (hΦ l _).1⟩
    · obtain ⟨a', b'⟩ := kroneckerMapEqTrace l (3 * κ.M.factorization l) (by nlinarith only [factorizationBound κ m, Nat.zero_le (C * q₁.factorization l)])
      exact ⟨_, a', b'.trans_eq (one_mul _).symm, fun g k => (κ.off l m).2.1 ▸
        mvPolynomialMembership_32 κ.b (fun k => (hΦ l k).1) (by positivity) _ k⟩
  choose H h1 h2 h3 using key
  refine ⟨⨅ l : κ.g.T, H l, Subgroup.index_iInf_ne_zero fun l => h1 l, (Subgroup.index_iInf_le _).trans ?_, fun g m =>
    ⟨_, rfl, fun l => ?_⟩⟩
  · have inlInr_2 : 0 < i.N := s.hy.2.2.2.2.2.2.2.2.1.1
    obtain ⟨_, natDegreeBound⟩ := valuationEqOne_13 0
    rw [prod_coe_sort κ.g.T fun l => (H l).index]
    refine (prod_le_prod' fun l _ => h2 l).trans ?_
    rw [prod_mul_distrib, prod_ite_mem, prod_const, pow_add]
    refine Nat.mul_le_mul ((derivIdealSheafIterate_pow_le (addBound_15 le_rfl C₃) _).trans ?_) ((Nat.le_of_dvd (pow_pos κ.b.toAffinePoint.2.1 _) (prodMemAsIdeal _ _ fun l _ => by
      rw [pow_mul']; exact pow_dvd_pow_of_dvd (Nat.ordProj_dvd _ _) _)).trans (Nat.pow_le_pow_left
        (Nat.le_mul_of_pos_right _ ((pow_pos two_pos _).trans_le (natDegreeBound _ inlInr_2).2)) _))
    rw [pow_mul']
    refine Nat.pow_le_pow_left (((Nat.pow_le_pow_right two_pos (card_le_card_of_injOn Subtype.val (fun l m => ?_)
      Subtype.val_injective.injOn)).trans (natDegreeBound _ inlInr_2).2).trans (Nat.le_mul_of_pos_left _ κ.b.toAffinePoint.2.1)) _
    obtain ⟨-, a, b, -⟩ := τ.pl l (mem_inter.1 m).2
    exact Nat.mem_primeFactors.2 ⟨l.2, (dvd_pow_self _ a.ne').trans b, inlInr_2.ne'⟩
  by_cases t : l ∈ κ.g.T
  · exact ⟨_, ((mvPolynomialIffMatrix_2 (norm_nonneg _)).1 (li l g).1).2.1, h3 l g (Subgroup.mem_iInf.1 m ⟨l, t⟩), (li l g).2 _ M0⟩
  · refine ⟨1, ⟨matrixMatrix_2, matrixMatrix_2⟩, by rw [map_one]; exact one_mem _, ?_⟩
    rw [Nat.cast_pow, norm_pow, idealEqLog l κ.g.pos.2.1, Nat.factorization_eq_zero_of_not_dvd (mt (κ.g.pos.2.2.2 l).2 t), pow_zero,
      inv_one, one_pow, sub_eq_add_neg]
    exact matrixMatrix_2.add (matrixInProof_212 (matrixInProof_508 _))

end PureShimura.AdicIndexBounds.IndexIInfLeIndexIInfNeZeroTheory
