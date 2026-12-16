import P.InvariantKernelsAndNorms.RootOfUnityAverages.CmpSqrtLeOne

set_option autoImplicit false
noncomputable section
namespace PureShimura.SupportMonomialCondition_2
open Matrix Complex Metric Filter Topology
open W (subgroupInProof_4 idealEqLog submoduleResidueField subgroupRingAut subringInProof_13 IntermediateFieldLargePosCoeMkData SubmoduleIsSaturatedCondition)
open InvariantKernel (instValuationSubringMax derivLogDeriv mvPolynomialInProof_22 FlipClosedCondition ModelClosedConditionCondition IsHomogeneousAevalCondition PrimrecPrimrecRelCondition_2 ValuationSubringOverCondition_3 SubmoduleCardCondition_2 SubmoduleTransposeCondition submoduleInProof_4)
open AutomorphicForms (StarCastGtCondition cardEqT BasisAevalIdentityCondition)
variable {D : Dt}

theorem selEqSubmatrix {S : Set ℂ} {m w : ℂ} {δ : ℝ} (hn : S.Nonempty) (hm : m ≠ 0) (h : ∀ b ∈ S, ‖b‖ ≤ 2⁻¹ ∧ ‖b * m - w‖ ≤ δ) :
    ‖selImpl S * m - w‖ ≤ 2 * δ := by
  have e : ∀ b, ‖b - w / m‖ * ‖m‖ = ‖b * m - w‖ := fun b => by rw [← norm_mul, sub_mul, div_mul_cancel₀ _ hm]
  have := selLeMul (w := w / m) (δ := δ / ‖m‖) hn fun b hb =>
    ⟨(h b hb).1, (le_div_iff₀ (norm_pos_iff.2 hm)).2 (e b ▸ (h b hb).2)⟩
  rwa [← mul_div_assoc, le_div_iff₀ (norm_pos_iff.2 hm), e] at this

section
variable {G X : Type} [Group G] [TopologicalSpace G] [MulAction G X] {e : ℕ} {d : Fin 2 → ℕ} {S : submoduleAddSubmonoid G X e d}
  {j : G → X → ℂ} {w : X → ℝ} (J : S.LstSubgroupCondition j w)
include J
theorem submoduleAddSubmonoid.LstSubgroupCondition.ackMembership (x : X) : j 1 x = 1 := mul_left_cancel₀ (J.evalIffFilter 1 x) (by simpa using (J.mul 1 1 x).symm)
theorem submoduleAddSubmonoid.LstSubgroupCondition.fderivIdentity (g : G) (x : X) : j g⁻¹ (g • x) = (j g x)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← J.mul, inv_mul_cancel, J.ackMembership])
theorem submoduleAddSubmonoid.LstSubgroupCondition.idealEqLog (g : G) (v : ℂ) (k : ℕ) : ‖v‖ * √(w (g • S.y) ^ k) = ‖v / j g S.y ^ k‖ := by
  have a : w S.y = 1 := le_antisymm (J.finsuppStrictBound _).2.1 (by simpa [S.atTopElim] using (J.finsuppStrictBound S.y).2.2)
  rw [eq_inv_of_mul_eq_one_left ((J.finrankEqProd g S.y).trans a), inv_pow, ← pow_mul, mul_comm 2, pow_mul, Real.sqrt_inv,
    Real.sqrt_sq (by positivity), norm_div, norm_pow, div_eq_mul_inv]
end

theorem existsMatrixTrace {gp : IsHomogeneousAevalCondition} {e : ℕ} {d : Fin 2 → ℕ} {S : submoduleAddSubmonoid (submonoidInProof_9 gp D) D.X e d} (hy : S.y = y0Impl D) (hq : ∀ x z, S.q x z = √(derivLogDeriv D x z))
    (J : S.LstSubgroupCondition (fun g x => mvPolynomialInProof_22 D g x) fun x => cardEqT D x) {ι : Type} (l : ι → FlipCondition D.n ℝ) (f : ι → MatrixMvPolynomialCondition D.n ℝ → ℂ) (k : ℕ) (r : ℝ)
    (B : ℂ) : ∃ Φ : submoduleInProof_4 D.n → ℂ, Measurable Φ ∧ (∀ g, ‖Φ g‖ ≤ 1) ∧ ∀ g : submonoidInProof_9 gp D, Φ g.1 = selImpl {b | ∃ (a : ι) (x : D.X),
      (g • x).1 ∈ subgroupRingAut D (l a) ∧ S.q S.y x < r ∧ f a (g • x).1 / mvPolynomialInProof_22 D g x ^ k / B = b} := by
  let sinInProof : submoduleInProof_4 D.n → Set ℂ := fun g => {b | ∃ p : {p : ι × D.X // p.2.1 ∈ subgroupRingAut D (l p.1)},
    g ∈ {g : submoduleInProof_4 D.n | √(derivLogDeriv D D.y₀ (of g *ᵥ p.1.2.1)) < r} ∧ f p.1.1 p.1.2 * mvPolynomialInProof_22 D (of g) p.1.2 ^ k / B = b}
  have co : Continuous (of : submoduleInProof_4 D.n → FlipCondition D.n ℝ) := continuous_id
  refine ⟨fun g => selImpl (sinInProof fun i j => (of g)⁻¹ i j), (measurableGtSel (fun p => by
      have := (co.matrix_mulVec (continuous_const (y := p.1.2.1))).sub (continuous_const (y := D.y₀))
      exact isOpen_lt (this.dotProduct (continuous_const.matrix_mulVec this)).sqrt continuous_const) fun p =>
      (continuous_const.mul (((((continuous_const.matrix_mul (co.matrix_map continuous_ofReal)).matrix_mul
        continuous_const).matrix_mul continuous_const).add continuous_const).matrix_det.pow k)).div_const B).comp instInvMatrix,
    fun _ => selLeOne _, fun g => ?_⟩
  have subIdentity_4 : (fun i j => (of g.1)⁻¹ i j : submoduleInProof_4 D.n) = (g⁻¹).1 := rfl
  refine (congrArg (fun m => selImpl (sinInProof m)) subIdentity_4).trans (congrArg selImpl (Set.ext fun b => ?_))
  have e1 : ∀ x : D.X, √(derivLogDeriv D D.y₀ (of (g⁻¹).1 *ᵥ (g • x).1)) = S.q S.y x := fun x => by
    rw [hq, hy]; exact congrArg (fun z : D.X => √(derivLogDeriv D D.y₀ z)) (inv_smul_smul g x)
  have e2 : ∀ a (x : D.X), f a (g • x).1 * mvPolynomialInProof_22 D (of (g⁻¹).1) (g • x).1 ^ k = f a (g • x).1 / mvPolynomialInProof_22 D g x ^ k := fun a x => by
    rw [div_eq_mul_inv, ← inv_pow]; exact congrArg (_ * · ^ k) (J.fderivIdentity g x)
  refine ⟨fun ⟨⟨⟨a, x⟩, hx⟩, p, q⟩ => ?_, fun ⟨a, x, hx, p, q⟩ =>
    ⟨⟨(a, g • x), hx⟩, (e1 x).trans_lt p, (congrArg (· / B) (e2 a x)).trans q⟩⟩
  obtain ⟨x, rfl⟩ : ∃ z, x = g • z := ⟨g⁻¹ • x, by simp⟩
  exact ⟨a, x, hx, (e1 x).symm.trans_lt p, (congrArg (· / B) (e2 a x)).symm.trans q⟩

theorem polynomialIdentity_2 (cn : BasisAevalIdentityCondition) (tr : FlipClosedCondition) (topEquivFin : ModelClosedConditionCondition) (gp : IsHomogeneousAevalCondition) (nu : PrimrecPrimrecRelCondition_2) (cl : ValuationSubringOverCondition_3) (ap : SubmoduleCardCondition_2) (pr : SubmoduleTransposeCondition) : SubmoduleIsSaturatedCondition :=
    fun D t η h1 h2 hη => by
  obtain ⟨e, d, S, μ, hy, hq, hN, hΛ, hA, hl, J, -⟩ :=
    aevalIdentity_2 tr topEquivFin gp nu cl (t := t) ⟨fun i => ⟨(h1 i).1, (h1 i).2.1, (h1 i).2.2, (y0Impl D).2⟩, h2⟩
  replace J := J cn
  obtain ⟨C, hC⟩ := pr D
  obtain ⟨B, hB⟩ : ∃ B : ℂ, ‖B‖ = 2 * Real.exp S.c := ⟨(2 * Real.exp S.c : ℝ), Complex.norm_of_nonneg (by positivity)⟩
  have B2Impl : 2 ≤ ‖B‖ := by linarith [Real.one_le_exp S.coeffEqF.le]
  have constantZeroImpl : 0 < ‖B‖ := by linarith
  have B1Impl := norm_pos_iff.1 constantZeroImpl
  obtain ⟨R, c₁, hR⟩ := hC (1 / 8 / ‖B‖) (by positivity)
  obtain ⟨δ, δ0, hδ⟩ := J.fin ap hη (R := |R| + 1) (by positivity) (ε := 1 / 12) (by norm_num)
  obtain ⟨c₂, h₂⟩ := mvPolynomialEqAlgebraMap_8 hδ
  refine ⟨max (max c₁ c₂) ⌈C * ‖B‖⌉₊, fun k hk Γ Ω ι _ s l K f W hΓ _ hγ hf hK => ?_⟩
  rw [max_le_iff, max_le_iff] at hk
  obtain ⟨τ, t0, hτ, k1Impl, k2Impl⟩ := h₂ k hk.1.2
  rw [k2Impl] at W
  have matrixInProof_43 : ∀ g : submonoidInProof_9 gp D, (g • S.y).1 = g.1 *ᵥ D.y₀ := fun g => by rw [hy]; rfl
  have H := hτ k k1Impl {x | x.1 ∈ Ω} ι s (fun a => {x | x.1 ∈ subgroupRingAut D (l a)}) (fun a g => l a * g.1 = g.1 * t (s a)) (fun a x => f a x)
    ⟨fun a g hg x => (rangeIdentity_2 g hg x).trans (hΛ _ _).symm,
      fun a x hx => let ⟨h, m, e, c⟩ := W.cls a x hx; ⟨⟨h, m⟩, Subtype.ext ((matrixInProof_43 _).trans e), c⟩,
      fun h hh i => by
        obtain ⟨a, rfl, u, m, n, c⟩ := W.den h.1 h.2 (matrixInProof_43 h ▸ hh) i
        exact ⟨a, rfl, ⟨u, m⟩, (hN _ _).2 n, c⟩,
      fun h hh a b mulBoundInProof constantCoeffEqAdd u hu v hvImpl fa fb x hx q => by
        rw [hq, matrixInProof_43] at q
        obtain ⟨z, z1Impl, z2Impl, powMemAddSubmonoid⟩ := W.evalGtAddBound h.1 h.2 (matrixInProof_43 h ▸ hh) a b mulBoundInProof constantCoeffEqAdd ⟨u, u.2, (hN _ _).1 hu, by rw [← mulBoundInProof]; exact fa⟩
          ⟨v, v.2, (hN _ _).1 hvImpl, by rw [← constantCoeffEqAdd]; exact fb⟩ x.1 hx ⟨x.2, (Real.sqrt_le_iff.1 q).2⟩
        exact ⟨⟨z, z2Impl⟩, W.sub a b z1Impl, by rw [hq]; exact Real.sqrt_le_iff.2 ⟨sq_nonneg τ, powMemAddSubmonoid⟩, hK a b z z1Impl⟩,
      fun a => hl _ (hf a).1⟩ fun a x hx => by
      have := pow_le_one₀ (n := 2) (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)) ((hf a).2 x hx)
      rwa [mul_pow, Real.sq_sqrt (pow_nonneg (J.finsuppStrictBound x).1.le k)] at this
  obtain ⟨Φ, m1, prodEqMul, sumLeIsNonarchimedean⟩ := existsMatrixTrace hy hq J l f k (δ * τ) B
  obtain ⟨u, ⟨u0, u1, ofRealInv_2⟩, primrecGtUnpair⟩ := hR k hk.1.1 Φ m1 prodEqMul
  refine ⟨fun y => u y * B, ⟨_, u1.mul_const B, fun y m => congrArg (· * B) (ofRealInv_2 y m)⟩, fun y m => ⟨?_, fun γ n => ?_⟩,
    fun a y m mvPowerSeriesPderiv => ?_⟩
  · obtain ⟨g, e⟩ := S.tr ⟨y, m⟩
    have := mul_le_mul_of_nonneg_right (primrecGtUnpair g.1 g.2).1 constantZeroImpl.le
    rw [← matrixInProof_43, e] at this
    refine le_trans (le_of_eq ?_) (this.trans ((Nat.le_ceil _).trans (Nat.cast_le.2 (le_max_right _ _))))
    simp only [idealEqLog, norm_mul]; ring
  · let γ' : submonoidInProof_9 gp D := ⟨γ.1, (hΓ γ n).1⟩
    have key : ∀ a (g : submonoidInProof_9 gp D) (x : D.X), (((γ' * g) • x).1 ∈ subgroupRingAut D (l ((⟨γ, n⟩ : Γ) • a)) ↔ (g • x).1 ∈ subgroupRingAut D (l a)) ∧
        ((g • x).1 ∈ subgroupRingAut D (l a) → f ((⟨γ, n⟩ : Γ) • a) ((γ' * g) • x).1 / mvPolynomialInProof_22 D (γ' * g).1 x ^ k =
          f a (g • x).1 / mvPolynomialInProof_22 D g x ^ k) := fun a g x => by
      obtain ⟨-, p, q⟩ := hγ ⟨γ, n⟩ a
      rw [mul_smul, show mvPolynomialInProof_22 D (γ' * g).1 x = _ from J.mul γ' g x, mul_pow]
      exact ⟨rangeIdentity_2 γ' p _, fun h => (congrArg (· / _) (q _ h)).trans (mul_div_mul_left _ _ (pow_ne_zero k (J.evalIffFilter γ' (g • x))))⟩
    have := (primrecGtUnpair γ.1 γ'.2).2.1 (fun g lamBinEntropy => (sumLeIsNonarchimedean (γ' * ⟨g, lamBinEntropy⟩)).trans ((sumLeIsNonarchimedean ⟨g, lamBinEntropy⟩).trans (congrArg selImpl ?_)).symm) y m
    · exact (congrArg (· * B) this).trans (mul_assoc _ _ _)
    · refine Set.ext fun b => ⟨fun ⟨a, x, p, q, r⟩ => ⟨_, x, (key a _ x).1.2 p, q, by rw [(key a _ x).2 p, r]⟩,
        fun ⟨a, x, p, q, r⟩ => ?_⟩
      obtain ⟨a, rfl⟩ : ∃ a', a = (⟨γ, n⟩ : Γ) • a' := ⟨(⟨γ, n⟩ : Γ)⁻¹ • a, by simp⟩
      have p' := (key a _ x).1.1 p
      exact ⟨a, x, p', q, by rw [← (key a _ x).2 p', r]⟩
  · obtain ⟨g, e⟩ := S.tr ⟨y, m.1⟩
    obtain rfl : (g • S.y).1 = y := congrArg Subtype.val e
    obtain ⟨φ, p1, p2⟩ := H g fun x hx => mvPowerSeriesPderiv x ⟨x.2, (Real.sqrt_le_iff.1 (hq _ _ ▸ hx)).2⟩
    have lt : ∀ x : D.X, k * derivLogDeriv D D.y₀ x < R → S.q S.y x < (|R| + 1) * τ := fun x h => by
      rw [hq, hy]
      refine (Real.sqrt_lt' (by positivity)).2 (show derivLogDeriv D D.y₀ x < _ from ?_)
      have a1 := mul_lt_mul_of_pos_right h (pow_pos t0 2)
      rw [mul_right_comm, k1Impl, one_mul] at a1
      rw [mul_pow]
      exact a1.trans_le (mul_le_mul_of_nonneg_right (by nlinarith [le_abs_self R, abs_nonneg R]) (sq_nonneg τ))
    have b1Impl := (primrecGtUnpair g.1 g.2).2.2 (fun x => φ (μ (D.co D.y₀ x)) / B) (2 * (1 / 12 / ‖B‖)) ⟨fun ξ => φ (μ ξ) * B⁻¹,
      (p1.comp μ.differentiableOn (by
        rintro _ ⟨x, ⟨a1, a2⟩, rfl⟩; exact ⟨⟨x, a1⟩, lt _ a2, hA _⟩)).mul_const _, fun _ _ => div_eq_mul_inv _ _⟩ fun g' m' h' => by
      obtain ⟨⟨a, x, q1Impl, q2Impl⟩, q3Impl⟩ := p2 ⟨g', m'⟩ (lt _ (by rwa [matrixInProof_43]))
      rw [show Φ (g.1 * g' : FlipCondition D.n ℝ) = _ from sumLeIsNonarchimedean (g * ⟨g', m'⟩)]
      refine selEqSubmatrix ⟨_, a, x, q1Impl, q2Impl, rfl⟩ (pow_ne_zero k (J.evalIffFilter ⟨g', m'⟩ (y0Impl D))) ?_
      rintro _ ⟨a, x, q1Impl, q2Impl, rfl⟩
      obtain ⟨q4Impl, q5⟩ := q3Impl a x q1Impl q2Impl
      rw [hA, matrixInProof_43, hy] at q5
      refine ⟨by rw [norm_div, div_le_iff₀ constantZeroImpl]; linarith, ?_⟩
      rw [div_mul_eq_mul_div, ← sub_div, norm_div]
      exact div_le_div_of_nonneg_right q5 constantZeroImpl.le
    have b2Impl := ((p2 1 (by rw [one_smul, S.atTopElim]; positivity)).2 a S.y (by rwa [mul_one]) (by rw [S.atTopElim]; positivity)).2
    have b3Impl := (J.idealEqLog g (f a (g • S.y).1) k).symm.trans_le ((hf a).2 _ m)
    refine (J.idealEqLog g _ k).trans_le ?_
    rw [show mvPolynomialInProof_22 D (1 : submonoidInProof_9 gp D).1 S.y = 1 from J.ackMembership _, one_pow, mul_one, mul_one, one_smul, hA] at b2Impl
    rw [← matrixInProof_43, show D.y₀ = S.y.1 from (congrArg Subtype.val hy).symm] at b1Impl
    rw [show D.y₀ = S.y.1 from (congrArg Subtype.val hy).symm] at b2Impl
    simp only [Pi.sub_apply]
    generalize φ _ = P, mvPolynomialInProof_22 D g.1 S.y.1 ^ k = m, f a _ = F, u _ = U at *
    have b4Impl : ‖P / B‖ ≤ 1 := by
      rw [norm_div, div_le_one constantZeroImpl]
      linarith [norm_sub_norm_le P (F / m), norm_sub_rev P (F / m)]
    have pointSubmoduleLePow : ‖U / m - P / B‖ ≤ 5 / 12 / ‖B‖ := b1Impl.trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl b4Impl) (by positivity))).trans (le_of_eq (by ring)))
    rw [le_div_iff₀ constantZeroImpl, ← norm_mul, sub_mul, div_mul_cancel₀ _ B1Impl, div_mul_eq_mul_div] at pointSubmoduleLePow
    rw [sub_div]
    linarith [norm_sub_le_norm_sub_add_norm_sub (U * B / m) P (F / m), norm_sub_rev P (F / m)]
end PureShimura.SupportMonomialCondition_2
