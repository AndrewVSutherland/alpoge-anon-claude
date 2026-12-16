import P.PureShimuraVarieties.RootsAndWeights.Step

set_option autoImplicit false
noncomputable section
namespace PureShimura.LT.A
open Matrix PureShimura.L PureShimura.Lie Complex
variable {n r : ℕ} {L : LieLattice n} {E : IntermediateField ℚ ℂ} {A : Matrix (Fin r) (Fin r) ℤ} {J : MatrixMvPolynomialCondition n ℝ}

theorem fullIdentity {e f : Fin r → MatrixMvPolynomialCondition n ℂ} {c : Fin r → ℂ} (t : ConstVarSaturationData L E A e f c) (cm : FiniteDimensionalStarCondition E) (aevalIff_3 : TwoNegPosLieSubalgebraData A ∧ 0 < r) (F : BaseBaseInjAckData L E e f) {J : MatrixMvPolynomialCondition n ℝ} {μ : valuationSubringArithmeticAction → Fin r → ℤ}
    (h : ∀ σ i, B L (comapIdentity J) (S σ (e i)) = (I * μ σ i) • S σ (e i))
    (g : ∀ W, Lie.Sub L W → (∀ σ, ∀ x ∈ submoduleInProof_24 L e f, S σ x ∈ W) → ⊤ ≤ W) : ∃ P : IntermediateFieldMatrixSubmoduleData L J E A ⊤, P.FullImpl ∧ P.μ = μ ∧ P.e = e ∧ P.f = f := by
  have evalEqSuccAbove : ∀ x, x ∈ integralBound (⊤ : CoeffConstantZeroCondition n) := fun x => toCMemIntegralBound.2 fun _ => trivial
  refine ⟨⟨e, f, c, μ, aevalIff_3, fun i => ⟨t.e0 i, fun k => ⟨t.toSubmoduleInProof_2 i k, t.memSupportIffCoeffSum i k⟩, t.starIdentity_2 i⟩, fun i j =>
    ⟨(t.he i j).trans (Int.cast_smul_eq_zsmul ℂ _ _), t.efImpl i j⟩, h, fun σ i j => ?_, ⟨⟨fun _ _ _ _ => evalEqSuccAbove _, fun _ _ => evalEqSuccAbove _⟩,
    fun W w => le_top.trans (g W w.1 fun σ x a => wMembership_8 w.1 (fun i => ⟨w.2 σ i, by
      rw [t.SubringMonoCondition]; exact W.smul_mem _ (w.2 _ i)⟩) a)⟩, fun W w1Impl w2Impl σ i j => (F σ).elim
    (fun p => powBoundInProof_71 w1Impl w2Impl (submoduleMembership_11 (t.submoduleMembership_20 cm p (submoduleMembership_5 i)) (submoduleMembership_5 j))) fun p => Set.mem_of_eq_of_mem (p i j).1 W.zero_mem⟩, F, rfl, rfl, rfl⟩
  show B L (S σ (B L (e i) (f i))) (B L (e j) (f j)) = 0
  by_cases p : valuationSubringInProof E σ (.refl ℂ)
  · rcases valuationSubringInProof.starIdentity cm p.symm with k | k
    · rw [((t.toSubmoduleInProof_2 i).colIdentity (t.memSupportIffCoeffSum i)).congr k]; exact t.prodMemF i j
    · rw [((t.toSubmoduleInProof_2 i).colIdentity (t.memSupportIffCoeffSum i)).conj k, show S cjImpl (S (.refl ℂ) (B L (e i) (f i))) = _ from t.mvPolynomialPolynomial_2 i, map_neg, LinearMap.neg_apply, t.prodMemF, neg_zero]
  · exact t.mvPolynomialNeAeval F p (submoduleMembership_11 (submoduleMembership_5 i) (submoduleMembership_9 i)) (submoduleMembership_11 (submoduleMembership_5 j) (submoduleMembership_9 j))
theorem existsSubmodule_50 {e f : Fin r → MatrixMvPolynomialCondition n ℂ} {c : Fin r → ℂ} (t : ConstVarSaturationData L E A e f c) (cm : FiniteDimensionalStarCondition E) {i : Fin r} (Ne : idealInProof_8 L (e i))
    (Nf : idealInProof_8 L (f i)) {x l : ℂ} (x1 : x ∈ E) (x2Impl : star x = x) (l1 : l ∈ E) (l2Impl : star l = l) (hl : l * (1 - c i * x ^ 2) = 1) :
    ∃ (g : MatrixMvPolynomialCondition n ℂ →ₗ[ℂ] MatrixMvPolynomialCondition n ℂ) (c' : Fin r → ℂ), (∀ v, g v = X L ((c i * x) • f i) (X L ((x * l) • e i) v)) ∧
      ConstVarSaturationData L E A (g ∘ e) (g ∘ f) c' ∧ (∀ u v, g (B L u v) = B L (g u) (g v)) ∧
      (∀ v ∈ submoduleInProof_24 L e f, g v ∈ submoduleInProof_24 L e f) ∧ submoduleInProof_24 L e f ≤ submoduleInProof_24 L (g ∘ e) (g ∘ f) ∧
      g (B L (e i) (f i)) = (2 * l - 1) • B L (e i) (f i) - (2 * (x * l)) • (e i - c i • f i) ∧
      ∀ (σ : valuationSubringArithmeticAction) z v (a : ℂ), B L z (S σ (e i)) = 0 → B L z (S σ (f i)) = 0 → B L z (S σ v) = a • S σ v →
        B L z (S σ (g v)) = a • S σ (g v) := by
  have hf : B L (B L (e i) (f i)) (f i) = -(2 : ℂ) • f i := by rw [t.relIndexIdentity, t.two]; simp
  obtain ⟨g, hg⟩ : ∃ g : MatrixMvPolynomialCondition n ℂ →ₗ[ℂ] MatrixMvPolynomialCondition n ℂ, ∀ v, g v = X L ((c i * x) • f i) (X L ((x * l) • e i) v) :=
    ⟨X L _ ∘ₗ X L _, fun _ => rfl⟩
  have gBImpl : ∀ u v, g (B L u v) = B L (g u) (g v) := fun u v => by rw [hg, hg, hg, evalUnfoldEq (Ne.smul _), evalUnfoldEq (Nf.smul _)]
  have infinitePlaceInProof_43 : ∀ v, subalgebraInProof E v → subalgebraInProof E (g v) := fun v a =>
    by rw [hg]; exact subalgebraInProof_111 ((t.memSupportIffCoeffSum i).smul (mul_mem (t.subalgebraMatrixOfReal i cm) x1)) (subalgebraInProof_111 ((t.toSubmoduleInProof_2 i).smul (mul_mem x1 l1)) a)
  have inj : ∀ w v, idealInProof_8 L w → X L w v = 0 → v = 0 := fun w v N z => by
    have := vIdentity_16 (N.smul (-1)) v
    rwa [neg_one_smul, neg_neg, z, map_zero, eq_comm] at this
  have : ∀ j, ∃ s : ℂ, S cjImpl (g (e j)) = s • g (f j) := fun j => by
    obtain ⟨s, hs⟩ : ∃ s : ℂ, X L (x • e i) (X L ((x * l * c i) • f i) (f j)) = s • g (f j) := by
      rw [hg]
      obtain rfl | d := eq_or_ne i j
      exacts [⟨_, (key2Impl rfl hf hl (t.evalIdentity_22 i)).1⟩, key1Impl rfl hf hl Nf (t.efImpl i j d) (t.relIndexIdentity j i)]
    refine ⟨c j * s, ?_⟩
    rw [hg (e j), mulIdentityEqMul, mulIdentityEqMul, mapMulMulVecEq, mapMulMulVecEq, t.starIdentity_2, t.starIdentity_2, t.sf, polynomialMemIdeal, polynomialMemIdeal, star_mul', star_mul', x2Impl, l2Impl, t.fderivEqZero, smul_smul, smul_smul,
      mul_right_comm, mul_inv_cancel₀ (t.coeffEqF i), one_mul, map_smul, map_smul, hs, smul_smul]
  choose c' hc using this
  have toSubmoduleInProof_2 := fun a : ℂ => (submoduleInProof_24 L e f).smul_mem a (submoduleMembership_5 i)
  have memSupportIffCoeffSum := fun a : ℂ => (submoduleInProof_24 L e f).smul_mem a (submoduleMembership_9 i)
  refine ⟨g, c', hg, ⟨t.two, fun j z => t.e0 j (inj _ _ (Ne.smul _) (inj _ _ (Nf.smul _) ((hg _).symm.trans z))), fun j => infinitePlaceInProof_43 _ (t.toSubmoduleInProof_2 j),
    fun j => infinitePlaceInProof_43 _ (t.memSupportIffCoeffSum j), hc, fun a b => ?_, fun a b d => ?_⟩, gBImpl, fun v a => Set.mem_of_eq_of_mem (hg v) (idealMembership_3 lieSub_3 (memSupportIffCoeffSum _) (idealMembership_3 lieSub_3 (toSubmoduleInProof_2 _) a)),
    fun v a => ?_, (hg _).trans (key2Impl rfl hf hl (t.evalIdentity_22 i)).2, fun σ z v a z1Impl z2Impl powMemAddSubmonoid => ?_⟩
  · simp only [Function.comp, ← gBImpl, t.he, map_smul]
  · simp only [Function.comp, ← gBImpl, t.efImpl a b d, map_zero]
  · have : g _ ∈ submoduleInProof_24 L (g ∘ e) (g ∘ f) := powBoundInProof_71 (lieSub_6 gBImpl lieSub_3) (fun j => ⟨submoduleMembership_5 j, submoduleMembership_9 j⟩)
      (idealMembership_3 lieSub_3 (neg_mem (toSubmoduleInProof_2 (x * l))) (idealMembership_3 lieSub_3 (neg_mem (memSupportIffCoeffSum (c i * x))) a))
    rwa [hg, vIdentity_16 (Ne.smul _), vIdentity_16 (Nf.smul _)] at this
  · rw [hg, mulIdentityEqMul, mulIdentityEqMul, evalMapAddEq (by rw [mapMulMulVecEq, map_smul, z2Impl, smul_zero]), evalMapAddEq (by rw [mapMulMulVecEq, map_smul, z1Impl, smul_zero]), powMemAddSubmonoid,
      map_smul (X L _), map_smul (X L _)]
open Classical in
theorem powEqOne_63 (cm : FiniteDimensionalStarCondition E) (σ : valuationSubringArithmeticAction) {c x : ℂ} (subalgebraMatrixOfReal : c ∈ E) (cr : star c = c) (x1 : x ∈ E) (x2Impl : star x = x) (powBoundInProof_2 : 1 < (σ c).re * (σ x).re ^ 2)
    (powBoundInProof_8 : ∀ ρ, ¬ valuationSubringInProof E ρ σ → |(ρ c).re * (ρ x).re ^ 2| < 1) (T : Finset valuationSubringArithmeticAction) : ∃ l ∈ E, star l = l ∧
    l * (1 - c * x ^ 2) = 1 ∧ ∀ ρ ∈ T, ∀ ε : ℝ, (ε = if valuationSubringInProof E ρ σ then -1 else 1) → 0 < ε * (2 * (ρ l).re - 1) ∧
      (ε * (2 * (ρ l).re - 1)) ^ 2 - 4 * (ρ c).re * (ε * ((ρ x).re * (ρ l).re)) ^ 2 = 1 := by
  have rc := fun σ => starRingEndIdentity_3 cm σ subalgebraMatrixOfReal cr
  have submatrixInProof := fun σ => starRingEndIdentity_3 cm σ x1 x2Impl
  obtain ⟨l, l1, l2Impl, hl⟩ : ∃ l ∈ E, star l = l ∧ l * (1 - c * x ^ 2) = 1 := ⟨_, inv_mem (sub_mem (one_mem E)
    (mul_mem subalgebraMatrixOfReal (pow_mem x1 2))), by rw [star_inv₀, star_sub, star_one, star_mul', star_pow, x2Impl, cr], inv_mul_cancel₀ fun z =>
      powBoundInProof_2.ne (ofReal_injective (by push_cast; rw [rc, submatrixInProof, ← map_pow, ← map_mul, ← sub_eq_zero.1 z, map_one]))⟩
  refine ⟨l, l1, l2Impl, hl, fun ρ _ ε e => ?_⟩
  have k : (ρ l).re * (1 - (ρ c).re * (ρ x).re ^ 2) = 1 := ofReal_injective (by
    push_cast; rw [rc, submatrixInProof, starRingEndIdentity_3 cm ρ l1 l2Impl]; simpa using congrArg ρ hl)
  rw [e]
  split_ifs with p
  · rw [← p _ subalgebraMatrixOfReal cr, ← p _ x1 x2Impl] at powBoundInProof_2
    exact ⟨by by_contra! h; nlinarith, by linear_combination 4 * (ρ l).re * k⟩
  · obtain ⟨u, v⟩ := abs_lt.1 (powBoundInProof_8 ρ p)
    exact ⟨by by_contra! h; nlinarith, by linear_combination 4 * (ρ l).re * k⟩
theorem existsFullValuationSubring (cm : FiniteDimensionalStarCondition E) (hJImpl : J ∈ pts L) (P : IntermediateFieldMatrixSubmoduleData L J E A ⊤) (F : P.FullImpl) (σ₀ : valuationSubringArithmeticAction) (i : Fin r) {x : ℂ} (x1 : x ∈ E)
    (x2Impl : star x = x) (powBoundInProof_2 : 0 < (σ₀ (P.c i)).re → 1 < (σ₀ (P.c i)).re * (σ₀ x).re ^ 2)
    (powBoundInProof_8 : ∀ ρ, ¬ valuationSubringInProof E ρ σ₀ → |(ρ (P.c i)).re * (ρ x).re ^ 2| < 1) {Q Q' : MatrixMvPolynomialCondition n ℂ → Prop} (q0 : ∀ j, Q (P.e j) ∧ Q (P.f j))
    (q1Impl : ∀ v, Q v → Q' v ∧ Q' (X L ((P.c i * x) • P.f i) (X L ((x * (1 - P.c i * x ^ 2)⁻¹) • P.e i) v))) :
    ∃ J' ∈ hermitianDomain L J, ∃ P' : IntermediateFieldMatrixSubmoduleData L J' E A ⊤, P'.FullImpl ∧ (∀ j, Q' (P'.e j) ∧ Q' (P'.f j)) ∧ (∀ j, P'.μ σ₀ j = P.μ σ₀ j - A j i * P.μ σ₀ i) ∧
      ∀ σ, ¬ valuationSubringInProof E σ σ₀ → P'.μ σ = P.μ σ := by
  by_cases m0 : P.μ σ₀ i = 0
  · exact ⟨J, mem_connectedComponentIn hJImpl, P, F, fun j => ⟨(q1Impl _ (q0 j).1).1, (q1Impl _ (q0 j).2).1⟩, by simp [m0], fun _ _ => rfl⟩
  classical
  obtain ⟨θ, hEMembership_2, -, hStarIdentity, valuationSubringInProof_117, T, T1, T2Impl⟩ := mvPolynomialIffValuation cm
  have t := triImpl P
  replace F : BaseBaseInjAckData L E P.e P.f := F
  have rc := fun σ => starRingEndIdentity_3 cm σ (t.subalgebraMatrixOfReal i cm) (t.fderivEqZero i)
  obtain ⟨m1, c1, -⟩ := step2Impl cm P σ₀ i hJImpl (fun _ _ => rfl) m0
  obtain ⟨Ne, Nf⟩ := canonicalHeights_28 cm P σ₀ i hJImpl m1
  obtain ⟨l, l1, l2Impl, hl, xl⟩ := powEqOne_63 cm σ₀ (t.subalgebraMatrixOfReal i cm) (t.fderivEqZero i) x1 x2Impl (powBoundInProof_2 c1) powBoundInProof_8 T
  rw [← eq_inv_of_mul_eq_one_left hl] at q1Impl
  have submatrixInProof := fun σ => starRingEndIdentity_3 cm σ x1 x2Impl
  have pderivGt := fun σ => starRingEndIdentity_3 cm σ l1 l2Impl
  obtain ⟨g, c', hg, t', gBImpl, subalgebraEqTop, subgroupNormSq, submoduleInProof_71, existsIsUnitFactorial⟩ := existsSubmodule_50 t cm Ne Nf x1 x2Impl l1 l2Impl hl
  obtain ⟨ε, hε⟩ : ∃ ε : valuationSubringArithmeticAction → ℝ, ∀ σ, ε σ = if valuationSubringInProof E σ σ₀ then -1 else 1 := ⟨_, fun _ => rfl⟩
  obtain ⟨Δ, hΔ⟩ : ∃ Δ : valuationSubringArithmeticAction → MatrixMvPolynomialCondition n ℂ, ∀ σ, Δ σ = (P.μ σ i * I / 2) •
    ((ε σ : ℂ) • S σ (g (B L (P.e i) (P.f i))) - S σ (B L (P.e i) (P.f i))) := ⟨_, fun _ => rfl⟩
  have hW := submoduleMembership_11 (L := L) (submoduleMembership_5 (e := P.e) (f := P.f) i) (submoduleMembership_9 i)
  have off : ∀ σ ∈ T, ∀ T' ⊆ T, σ ∉ T' → ∀ z ∈ submoduleInProof_24 L P.e P.f, B L (comapIdentity J + ∑ ρ ∈ T', Δ ρ) (S σ z) = B L (comapIdentity J) (S σ z) :=
    fun σ m T' s d z w => by
      rw [map_add, LinearMap.add_apply, map_sum, LinearMap.sum_apply, Finset.sum_eq_zero, add_zero]
      intro ρ k
      have p : ¬ valuationSubringInProof E ρ σ := fun p => d (T2Impl ρ (s k) σ m (p θ hEMembership_2 hStarIdentity) ▸ k)
      simp only [hΔ, map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply, t.mvPolynomialNeAeval F p hW w, t.mvPolynomialNeAeval F p (subalgebraEqTop _ hW) w,
        smul_zero, sub_zero]
  have ind : ∀ T' ⊆ T, ∃ y ∈ hermitianDomain L J, comapIdentity y = comapIdentity J + ∑ σ ∈ T', Δ σ := fun T' => by
    induction T' using Finset.induction_on with
    | empty => exact fun _ => ⟨J, mem_connectedComponentIn hJImpl, by simp⟩
    | insert σ T' d ih =>
      intro s
      obtain ⟨m, s⟩ := Finset.insert_subset_iff.1 s
      obtain ⟨y, y1Impl, y2⟩ := ih s
      rw [Finset.sum_insert d, add_left_comm, ← y2, hΔ, add_comm]
      by_cases z : P.μ σ i = 0
      · exact ⟨y, y1Impl, by simp [z]⟩
      obtain ⟨y', a, b⟩ := (step2Impl cm P σ i (connectedComponentIn_subset _ _ y1Impl) (by rw [y2]; exact off σ m T' s d) z).2.2 _ _
        (xl σ m _ (hε σ)).1 (xl σ m _ (hε σ)).2
      refine ⟨y', zMembership_12 y1Impl a, b.trans ?_⟩
      push_cast
      simp only [submoduleInProof_71, map_sub, mapMulMulVecEq, map_mul, map_one, map_ofNat, rc, submatrixInProof, pderivGt]
      module
  obtain ⟨y, y1Impl, y2⟩ := ind T subset_rfl
  have hd : ∀ σ ∈ T, ∀ j, B L (comapIdentity y) (S σ (g (P.e j))) =
      (I * (P.μ σ j - if valuationSubringInProof E σ σ₀ then A j i * P.μ σ i else 0 : ℤ)) • S σ (g (P.e j)) := fun σ m j => by
    have a := existsIsUnitFactorial σ (comapIdentity J - (P.μ σ i * I / 2) • S σ (B L (P.e i) (P.f i))) (P.e j) (I * P.μ σ j - P.μ σ i * I / 2 * A j i) ?_ ?_ ?_
    · have b := congrArg (fun v => S σ (g v)) (t.he j i)
      beta_reduce at b
      rw [gBImpl, mulVecDotProductEq_2, map_smul, mapMulMulVecEq, map_intCast] at b
      rw [y2, ← Finset.add_sum_erase T _ m, add_left_comm, map_add, LinearMap.add_apply,
        off σ m _ (T.erase_subset σ) (T.notMem_erase σ) _ (subalgebraEqTop _ (submoduleMembership_5 j)), hΔ, hε]
      simp only [map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply, b] at a ⊢
      split_ifs <;> push_cast <;> linear_combination (norm := module) a
    all_goals
      simp only [map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply, triMapIntCastEq, hfSImpl, torsionPoints, hdfImpl P cm, t.two]
      push_cast; module
  have F' : ∀ σ, ¬ valuationSubringInProof E σ (.refl ℂ) → ∀ u ∈ submoduleInProof_24 L P.e P.f, ∀ v ∈ submoduleInProof_24 L P.e P.f, B L (S σ (g u)) (g v) = 0 := fun σ p u a v b =>
    (t.mvPolynomialNeAeval F p (subalgebraEqTop u a) (subalgebraEqTop v b) :)
  have k := fullIdentity t' cm P.aevalIff_3 (fun σ => (em _).imp_right fun p a b => ⟨F' σ p _ (submoduleMembership_5 a) _ (submoduleMembership_5 b),
    F' σ p _ (submoduleMembership_5 a) _ (submoduleMembership_9 b)⟩) (J := y) (μ := fun σ j => P.μ σ j - if valuationSubringInProof E σ σ₀ then A j i * P.μ σ i else 0)
    (fun ρ j => ?_) fun W s h x _ => gen P s (fun σ j => h σ _ (subgroupNormSq (submoduleMembership_5 j))) (toCMemIntegralBound.2 fun _ => trivial)
  · obtain ⟨P', a, b, e1, e2⟩ := k
    exact ⟨y, y1Impl, P', a, fun j => by rw [e1, e2, Function.comp, Function.comp, hg, hg]; exact ⟨(q1Impl _ (q0 j).1).2, (q1Impl _ (q0 j).2).2⟩, fun j => by rw [b]; exact congrArg _ (if_pos fun _ _ _ => rfl), fun σ p => by
      rw [b]; exact funext fun j => by simp only [if_neg p, sub_zero]⟩
  obtain ⟨σ, m, p⟩ := T1 ρ
  replace p := valuationSubringInProof_117 _ _ p
  have q : valuationSubringInProof E ρ σ₀ ↔ valuationSubringInProof E σ σ₀ := forall₃_congr fun u v w => by rw [p u v w]
  simp only [q]
  rcases p.starIdentity cm with k | k
  · rw [(t'.toSubmoduleInProof_2 j).congr k, finsuppIdentity_13 P k]; exact hd σ m j
  · rw [(t'.toSubmoduleInProof_2 j).conj k, endIdentityTorsionPointsEq P k]
    refine (comapIdentityEqMul_2 (hd σ m j)).trans (congrArg (fun a : ℤ => (I * a) • _) ?_)
    simp only [Pi.neg_apply]
    split_ifs <;> ring
end PureShimura.LT.A
