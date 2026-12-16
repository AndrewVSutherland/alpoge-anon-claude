import P.SpecialClosureComplexity.AdicCongruenceSubgroups.DecMulVecMulVec

set_option autoImplicit false
noncomputable section
namespace PureShimura.AdicIndexBounds.genSubgroupEquiv
open Matrix NumberField
open InvariantKernel (matrixInProof_8)

section
variable {n m : ℕ} {L : LieLattice n} {L₁ : LieLattice m}
theorem existsSubringToVal {l : ℕ} [Fact l.Prime] (v : valuationSubringInProof l) {g π : FlipCondition n ℚ_[l]} {h : MatrixMvPolynomialCondition n ℚ_[l]} {c N : ℕ} {ρ s : ℝ} (z : Zd L c h)
    (hπ : matrixInProof_25 (subIffIdeal l) (l ^ N) π) (p : ∀ i, ∀ y ∈ wt L h i, (i ∈ Set.Iic 0 → π *ᵥ y = y) ∧ (i ∉ Set.Iic 0 → π *ᵥ y = 0))
    (a : ∀ y ∈ lo L h 0, subringInProof (subIffIdeal l) 1 y → ∃ y' ∈ lo L h 0, subringInProof (subIffIdeal l) ρ (g *ᵥ y - y')) (ackBound_4 : 0 ≤ ρ) {y : MatrixMvPolynomialCondition n ℂ}
    (hy : y ∈ lo L (v.κ ∘ h) 0) (s0 : 0 ≤ s) (b : subringInProof v.toVal s y) :
    ∃ y' ∈ lo L (v.κ ∘ h) 0, subringInProof v.toVal (l ^ N * ρ * s) (g.map v.κ *ᵥ y - y') := by
  have analyticAtInProof : (0 : ℝ) < l ^ N := pow_pos (Nat.cast_pos.2 (Fact.out : l.Prime).pos) N
  have u0 : (l : ℚ_[l]) ^ N ≠ 0 := pow_ne_zero N (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero)
  have u : ‖(l : ℚ_[l]) ^ N‖ = ((l : ℝ) ^ N)⁻¹ := by rw [norm_pow, Padic.norm_p, inv_pow]
  have r : ∀ y, π *ᵥ y ∈ lo L h 0 := yMemV_2 z ((lo L h 0).comap π.mulVecLin) fun i y e => by
    show π *ᵥ y ∈ lo L h 0
    by_cases w : i ∈ Set.Iic 0
    exacts [((p i y e).1 w).symm ▸ yMembership_2 w e, ((p i y e).2 w).symm ▸ zero_mem _]
  have : ∀ k, ∃ y' ∈ lo L h 0, ∀ i, ‖(g * π) i k - y' i‖ ≤ l ^ N * ρ := fun k => by
    obtain ⟨y', e, w⟩ := a ((l : ℚ_[l]) ^ N • π *ᵥ Pi.single k 1) (Submodule.smul_mem _ _ (r _)) fun i => by
      show ‖(l : ℚ_[l]) ^ N * (π *ᵥ Pi.single k 1) i‖ ≤ 1
      rw [norm_mul, u, mulVec_single_one, inv_mul_le_iff₀ analyticAtInProof, mul_one]; exact hπ i k
    refine ⟨_, Submodule.smul_mem _ ((l : ℚ_[l]) ^ N)⁻¹ e, fun i => ?_⟩
    rw [← inv_mul_le_iff₀ analyticAtInProof, ← u, ← norm_mul]
    refine le_of_eq_of_le (congrArg norm ?_) (w i)
    rw [mulVec_smul, mulVec_mulVec, mulVec_single_one, mul_sub, Pi.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ u0]; rfl
  choose Y hY hb using this
  have f : (1 - π).map v.κ *ᵥ y = 0 := castDiv (LinearMap.ker ((1 - π).map v.κ).mulVecLin) (fun i w y e =>
    sumEqZero_2 (A := ad L ℚ_[l] h - (i : ℚ_[l]) • 1) (C := 1 - π) (y := y) v.κ (fun x q => by
      rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at q
      rw [sub_mulVec, one_mulVec, (p i x (addLeN.2 q)).1 w, sub_self]) (by
      rw [aevalInProof, algebraMapIdentity_2, sub_mulVec, addLeN.1 e, sub_eq_zero, show ((i : ℚ_[l]) • (1 : FlipCondition n ℚ_[l])).map v.κ = (i : ℂ) • 1 from
        Matrix.ext fun a b => by simp [one_apply, apply_ite v.κ], smul_mulVec, one_mulVec])) hy
  rw [aevalInProof, matrixEqOne_19, sub_mulVec, one_mulVec, sub_eq_zero] at f
  refine ⟨(of Y)ᵀ.map v.κ *ᵥ y, ?_, ?_⟩
  · rw [show (of Y)ᵀ.map v.κ *ᵥ y = ∑ k, y k • v.κ ∘ Y k from funext fun i => by simp [mulVec, dotProduct, mul_comm]]
    exact sum_mem fun k _ => Submodule.smul_mem _ _ (submoduleMapAddMem v.κ (hY k))
  · have := (matrixToVal_2 v (A := g * π - (of Y)ᵀ) fun i k => hb k i).inlIdentity b (by positivity) s0
    rwa [aevalInProof, valuationSubringGtMul, sub_mulVec, ← mulVec_mulVec, ← f] at this
theorem small {K : Type} [Field K] {v : Val K} {J : Matrix (Fin m) (Fin n) K} {J' : Matrix (Fin n) (Fin m) K} {g : FlipCondition m K} {π : FlipCondition n K}
    {h hw y : MatrixMvPolynomialCondition n K} {h₁ : MatrixMvPolynomialCondition m K} {B r t : ℝ} (B1Impl : 1 ≤ B) (tendstoGtAtTop : 0 ≤ r) (t0 : 0 ≤ t) (t1 : t ≤ 1)
    (e : J * ad L K h = ad L₁ K h₁ * J) (e' : J' * ad L₁ K h₁ = ad L K h * J')
    (finrankEqProd : CondSuccCondition v r (lo L hw 0) (lo L h 0) ∧ CondSuccCondition v r (lo L h 0) (lo L hw 0))
    (a : ∀ y ∈ lo L₁ h₁ 0, subringInProof v (B * B) y → ∃ y' ∈ lo L₁ h₁ 0, subringInProof v (B * t * (B * B)) (g *ᵥ y - y'))
    (rangeInProof_5 : matrixInProof_25 v B J) (matrixInProof_969 : matrixInProof_25 v B J') (rootsInProof_2 : matrixInProof_25 v B (J' * g)) (matrixInProof_966 : matrixInProof_25 v B π) (k : ∀ y ∈ lo L hw 0, π *ᵥ y = 0)
    (hy : y ∈ lo L hw 0) (b : subringInProof v B y) : subringInProof v (B * (B ^ 4 * max r t)) ((π * J' * g * J) *ᵥ y) := by
  have constantZeroImpl : 0 ≤ B := one_pos.le.trans B1Impl
  have p : B ^ 3 ≤ B ^ 4 := pow_le_pow_right₀ B1Impl (by norm_num)
  obtain ⟨y₁, m₁, b₁, d₁⟩ := finrankEqProd.1 y hy B constantZeroImpl b
  have b₂ := rangeInProof_5.inlIdentity b₁ constantZeroImpl constantZeroImpl
  obtain ⟨y₂, m₂, d₂⟩ := a _ (comapBound_2 e m₁) b₂
  have d₃ := subringInProof_39 (matrixInProof_969.inlIdentity d₂ constantZeroImpl (by positivity)) (show _ ≤ B ^ 4 * t from le_of_eq (by ring))
  obtain ⟨y₃, m₃, -, rationalInProof_4⟩ := finrankEqProd.2 _ (comapBound_2 e' m₂) (B ^ 4) (by positivity) (by
    have := subringInProof_103 (subringInProof_39 (rootsInProof_2.inlIdentity b₂ constantZeroImpl (by positivity)) (le_of_eq_of_le (by ring) p))
      (subringInProof_39 d₃ (mul_le_of_le_one_right (by positivity) t1))
    rwa [mulVec_sub, ← mulVec_mulVec, sub_sub_cancel] at this)
  have := matrixInProof_966.inlIdentity (s := B ^ 4 * max r t) ((subringInProof.add (subringInProof_39 (rootsInProof_2.inlIdentity (rangeInProof_5.inlIdentity d₁ constantZeroImpl (by positivity)) constantZeroImpl (by positivity))
    (le_of_eq_of_le (by ring) (mul_le_mul p (le_max_left r t) tendstoGtAtTop (by positivity))))
    (subringInProof_39 d₃ (by gcongr; exact le_max_right r t))).add (subringInProof_39 rationalInProof_4 (by rw [mul_comm]; gcongr; exact le_max_left r t))) constantZeroImpl (by positivity)
  simp only [mulVec_sub, ← mulVec_mulVec, sub_add_sub_cancel, k y₃ m₃, sub_zero] at this ⊢
  exact this
end

theorem matrixMembership_15 (polynomialIdentityLog : MatrixSubalgebraCondition) (oneLtLog : MvPolynomialSubgroupCondition) (matrixMembership : FinrankValuationConditionCondition) : SubringMatrixCondition_8 := fun c c₁ => by
  obtain ⟨C₀, h₀⟩ := oneLtLog c₁
  obtain ⟨C₃, h₃⟩ := matrixMembership c₁
  refine ⟨C₀, fun C C' hC => ?_⟩
  obtain ⟨C₂, h₂⟩ := h₀ C hC
  refine ⟨(C₂ + C₃ + 1) * 8, fun D D' i q s τ q₁ κ q₂ a a' ta hLamEqHa j hj l hl σ => ?_⟩
  obtain ⟨-, eK, ePImpl, -, -, -, prodEqZero⟩ := κ.on l hl
  obtain ⟨k, hk, w⟩ := (ta.2.2 l).2 hl
  obtain ⟨k', hk', w'⟩ := (hLamEqHa.2.2 l).2 hl
  rw [ePImpl] at hk hk'
  rw [eK] at w w'
  generalize κ.d l hl = d at hk hk' w w' prodEqZero
  have S := (h₂ _ _ _ _ _ _ _ _ _ d k hk).1 k' hk' _ (mul_mem w (inv_mem w'))
  have S' := ((h₂ _ _ _ _ _ _ _ _ _ d k' hk').1 k hk _ (mul_mem w' (inv_mem w))).2.1
  have gp : ∀ k ∈ d.P C, k * κ.g.t l ∈ G κ.D₁.L ℚ_[l] := fun k m => (G _ _).mul_mem m.1.1.1.1.1 d.tt.1.1
  have hG := mul_mem ((G _ _).mul_mem (gp k hk) (mul_mem w (inv_mem w')).1.1) (inv_mem (gp k' hk'))
  obtain ⟨π, -, hπ, hZeroLtIffIdentity_2⟩ := h₃ _ _ _ (subIffIdeal l) _ d.ok.1 d.h' d.ty.2 (d.valuationLePow.1 _ (by simp)) (Set.Iic 0)
  clear h₀ h₂ h₃ gp eK ePImpl
  have eg : ∀ (a a' : subalgebraInProof_2 κ.D₁.n) x x', x * (x⁻¹ * existsCastSubmatrix l a * (x'⁻¹ * existsCastSubmatrix l a')⁻¹) * x'⁻¹ = existsCastSubmatrix l (a * a'⁻¹) := fun a a' x x' => by
    rw [map_mul, map_inv]; group
  simp only [eg] at S S' hG
  rw [show a' * a⁻¹ = (a * a'⁻¹)⁻¹ by group] at S'
  generalize a * a'⁻¹ = g at S S' hG ⊢
  obtain ⟨⟨S₁, S₂⟩, S₃, S₄⟩ := S
  have q0 := κ.b.toAffinePoint.2.1
  have instValuationSubringMax : ((τ.v l).ν q₁)⁻¹ = l.1 ^ q₁.factorization l := by rw [normIdentity_8, idealEqLog l q0, inv_inv]
  have b1Impl : (1 : ℝ) ≤ l.1 ^ q₁.factorization l := one_le_pow₀ (expLeY l)
  have A1 : (1 : ℝ) ≤ l.1 ^ τ.a l := one_le_pow₀ (expLeY l)
  have nm := fun y hy s => existsSubringToVal (τ.v l) (y := y) (s := s) d.ty.2 (pow_mul (l.1 : ℝ) _ C₃ ▸ hπ) hZeroLtIffIdentity_2 S₄ (by positivity) hy
  have idealEqTop := fun {ι μ : Type} {q : ℕ} {A : Matrix ι μ ℂ} (a : MatrixCastCondition q A) (e : q ∣ q₁) => instValuationSubringMax ▸ matrixInProof_180 σ polynomialIdentityLog (τ.v l).toVal a e q0
  have matrixInProof_966 := fun j => idealEqTop (s.rtImpl.2.1.pr j).2.1 κ.num.1
  have rangeInProof_5 := idealEqTop κ.b.rat.2.2.1 dvd_rfl
  have matrixInProof_969 := idealEqTop κ.b.rat.2.2.2.1 dvd_rfl
  have b0Impl := matrixInProof_316 b1Impl matrixInProof_966
  rw [← rootMultiplicityEqD, ← matrixEqOne_19 σ, ← aevalInProof, sumIdentity_173 σ s.rtImpl.2.1] at b0Impl
  have G₁ := matrixToVal_2 (τ.v l) S₁
  have G₂ := matrixToVal_2 (τ.v l) S₂
  have W : ∀ g : subalgebraInProof_2 κ.D₁.n, existsCastSubmatrix l g ∈ G κ.D₁.L ℚ_[l] → ∀ r, 0 ≤ r → matrixInProof_25 (subIffIdeal l) r ((existsCastSubmatrix l g).1 * (1 - d.e₁)) →
      κ.b.J'.map σ * d.e₁.map (τ.v l).κ = 0 → matrixInProof_25 (τ.v l).toVal (l.1 ^ q₁.factorization l * r) (κ.b.J'.map σ * matrixInProof_8 g.1) :=
    fun g m r tendstoGtAtTop b e => by
      have := matrixInProof_969.mul (matrixToVal_2 (τ.v l) b) (by positivity) tendstoGtAtTop
      rwa [mul_sub, mul_one, ← show d.e₁ * (existsCastSubmatrix l g).1 = (existsCastSubmatrix l g).1 * d.e₁ from m.2.1 _ d.cut.1, aevalInProof, valuationSubringGtMul, matrixIdentity_126, Matrix.mul_sub, ← Matrix.mul_assoc, e, Matrix.zero_mul,
        sub_zero] at this
  have W₁ := W g hG _ (by positivity) S₃
  have W₂ := W g⁻¹ (map_inv (existsCastSubmatrix l) g ▸ inv_mem hG) _ (by positivity) S'
  have jp := (integralBound_2 κ.b s.detBound.1.fa.2.2.1).map σ
  rw [← map_inv] at G₂
  simp only [matrixIdentity_126, pow_add, pow_mul', mul_comm (q₁.factorization l)] at G₁ G₂ W₁ W₂ nm
  simp only [map_mul, map_pow, traceIdentity_11, valuationSubringGtMul, matrixIdentity_80, sumIdentity_173 σ s.rtImpl.2.1, inv_eq_iff_eq_inv.1 instValuationSubringMax, pow_mul' _ 8 (τ.a l)]
  generalize (l.1 : ℝ) ^ q₁.factorization l = b at *
  generalize (l.1 : ℝ) ^ τ.a l = A at *
  have up : ∀ e ≤ C₂ + C₃ + 1, b ^ e ≤ b ^ (C₂ + C₃ + 1) := fun e => pow_le_pow_right₀ b1Impl
  have u1 := (pow_one b).ge.trans (up 1 (by omega))
  have primrecGtUnpair := (pow_succ' b C₂).ge.trans (up _ (by omega))
  have wittVector : A ^ 4 * b ^ C₂ ≤ A ^ 4 * b ^ (C₂ + C₃ + 1) := by gcongr; omega
  have u4 : b ^ C₃ * (b ^ C₂ / A) ≤ b ^ (C₂ + C₃ + 1) * A⁻¹ := by
    rw [div_eq_mul_inv, ← mul_assoc, ← pow_add]; exact mul_le_mul_of_nonneg_right (up _ (by omega)) (by positivity)
  rw [inv_pow, pow_mul]
  replace b1Impl := b1Impl.trans u1
  generalize b ^ (C₂ + C₃ + 1) = B at *
  replace matrixInProof_966 := valGtBound (matrixInProof_966 j) u1
  replace rangeInProof_5 := valGtBound rangeInProof_5 u1
  replace matrixInProof_969 := valGtBound matrixInProof_969 u1
  replace b0Impl := valGtBound b0Impl u1
  have constantZeroImpl : 0 < B := one_pos.trans_le b1Impl
  have fin : ∀ {x y t : ℝ} {X : FlipCondition D.n ℂ} {Y : Matrix (Fin D.n) (Fin κ.D₁.n) ℂ} {Y' : FlipCondition κ.D₁.n ℂ}, matrixInProof_25 (τ.v l).toVal x X →
      matrixInProof_25 (τ.v l).toVal y (Y * Y') → 0 ≤ x → 0 ≤ y → x * y * B ≤ t * B ^ 8 →
      (τ.v l).ν (X * Y * Y' * κ.b.J.map σ).trace * (B ^ 8)⁻¹ ≤ t := fun a b p q w => by
    rw [mul_inv_le_iff₀ (by positivity), Matrix.mul_assoc _ _ (_ : FlipCondition κ.D₁.n ℂ)]
    exact (traceLeR ((a.mul b p q).mul rangeInProof_5 (by positivity) constantZeroImpl.le) (by positivity)).trans w
  refine ⟨fin ((((matrixInProof_966.mul matrixInProof_969 constantZeroImpl.le constantZeroImpl.le).mul (valGtBound G₁ wittVector) (by positivity) (by positivity)).mul rangeInProof_5 (by positivity) constantZeroImpl.le).mul b0Impl
    (by positivity) constantZeroImpl.le) (matrixInProof_969.mul (valGtBound G₂ wittVector) constantZeroImpl.le (by positivity)) (by positivity) (by positivity) (le_of_eq (by ring)),
    fun nb => ?_⟩
  obtain ⟨o₁, o₂, -⟩ := prodEqZero.off σ nb
  replace W₁ := valGtBound (W₁ o₁) primrecGtUnpair
  replace W₂ := valGtBound (W₂ o₁) primrecGtUnpair
  have X := matrixInProof_966.mul W₁ constantZeroImpl.le constantZeroImpl.le
  rw [← Matrix.mul_assoc] at X
  refine ⟨fin ((X.mul rangeInProof_5 (by positivity) constantZeroImpl.le).mul b0Impl (by positivity) constantZeroImpl.le) W₂ (by positivity) constantZeroImpl.le
    (le_of_eq_of_le (by ring) ((pow_le_pow_right₀ b1Impl (show 6 ≤ 8 by norm_num)).trans_eq (one_mul _).symm)), fun elimMono => ?_⟩
  have tendstoGtAtTop := (τ.pl l hl).2.2.2.1.le
  replace o₂ := o₂ fun z m => elimMono z (le_sup_left (a := s.L) m)
  rw [aIdentity_26 σ (s.rtImpl.2.1.pr j).2.2.1 fun z m => elimMono z (le_sup_right (a := s.L) m)] at matrixInProof_966 ⊢
  refine fin (x := B * (B ^ 4 * max (τ.r l) A⁻¹)) (fun p k => ?_) W₂ (by positivity) constantZeroImpl.le
    (le_of_eq_of_le (by ring) (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ b1Impl (show 7 ≤ 8 by norm_num)) (by positivity)))
  have hw := τ.evalEqSuccAbove.w.1
  have := small b1Impl tendstoGtAtTop (t := A⁻¹) (by positivity) (inv_le_one_of_one_le₀ A1) (o₂ ▸ jp.mulIdentity_162 _) (o₂ ▸ jp.mulIdentity_250 _)
    ((τ.pl l hl).2.2.2.2.2.2.1 0) (fun y m b => (nm y m _ (by positivity) b).imp fun y' e => ⟨e.1, subringInProof_39 e.2 (by gcongr)⟩) rangeInProof_5 matrixInProof_969 W₁ matrixInProof_966
    (fun y => valueEqZero_386 s.R' j hw hj) (y := fun p => (1 - ∑ j, s.R'.π j) p k) (yMembership_2 le_rfl (addLeN.2 (by
      rw [Int.cast_zero, zero_smul]
      exact (s.R'.mulEqDiagonal_2 _ hw).1 _ (by have := sumMemT s.R' (Pi.single k 1); rwa [mulVec_single_one] at this)))) (fun p => b0Impl p k) p
  exact this
end PureShimura.AdicIndexBounds.genSubgroupEquiv
