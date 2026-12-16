module
public import P.EllipticGaloisImages.WithoutComplexMultiplication.Chart

@[expose] public section

open Corollaries UpperHalfPlane Matrix Real Filter Topology Polynomial Asymptotics
open scoped MatrixGroups Classical

namespace LargeGaloisImage.A
noncomputable section

theorem iccBound {p : ℕ} [Fact p.Prime] (M : matrixZMod_2 p) (h : ∀ a, a ≠ 0 → M *ᵥ a = a ∨ M *ᵥ a = -a) : M = 1 ∨ M = -1 := by
  have a := h ![1, 0] (by simp)
  have b := h ![0, 1] (by simp)
  have c := h ![1, 1] (by simp)
  simp only [← Matrix.ext_iff, funext_iff, Fin.forall_fin_two, mulVec, dotProduct, Fin.sum_univ_two] at a b c ⊢
  simp at a b c ⊢
  grind

theorem detLog : Loc := by
  intro O p A _ f _ h6Impl hf P s m δ μ ρ ModelSpecCondition Ps cm inj hs lim
  have : Fact (1 < p) := ⟨(Fact.out : p.Prime).one_lt⟩
  obtain ⟨i2Impl, i3Impl, -⟩ := matrixMulMemMem h6Impl
  have finrankEqProd : ∀ Q ∈ insert P s, CondSuccCondition O p Q P := Finset.forall_mem_insert .. |>.2
    ⟨⟨by simp, by simp, by simp⟩, fun Q q => (hs Q q).1⟩
  have gLePow : ∀ Q ∈ insert P s, Q.c₄ ∈ O := fun Q q => matrixInProof_8 ModelSpecCondition (finrankEqProd Q q).1
  have v6 : ∀ Q ∈ insert P s, Q.c₆ ∈ O := fun Q q => oMembership_19 (θ := 0) frameMembership_3 (gLePow Q q) (zero_mem _)
  have PT := Finset.mem_insert_self P s
  obtain ⟨u, u0, hu⟩ := specIdentity (O := O) (κ := {a : Fin 2 → ZMod p // a ≠ 0})
    (ι := {e : (Fin 2 → ZMod p) → Fin 2 → ZMod p // (∀ a, a ≠ 0 → e a ≠ 0) ∧ ∃ a, a ≠ 0 ∧ e a ≠ a ∧ e a ≠ -a})
    (fun e a => P.x p (e.1 a) - P.x p a) (fun e a => sub_mem (mvPolynomialInr h6Impl ModelSpecCondition (e.2.1 a a.2)) (mvPolynomialInr h6Impl ModelSpecCondition a.2))
    fun e => let ⟨a, h, k⟩ := e.2.2; ⟨⟨a, h⟩, subNotMemNonunits h6Impl ModelSpecCondition (e.2.1 a h) h k.1 k.2⟩
  let Φ : SL(2, ℤ) → (frameInProof → ℂ) × (frameInProof → ℂ) := fun g => (fun R => ∑ a, u a * R.x p (zMod_92 g a.1), fun R => f (g • R.τ))
  have hΦ : ∀ g g', zMod_92 (N := p) g = zMod_92 g' → Φ g = Φ g' := fun g g' e => by
    refine Prod.ext (by simp only [Φ, e]) (funext fun R => ?_)
    have := (hf (g' * g⁻¹)⁻¹).1 (Matrix.ext_iff_mulVec.2 fun a => by
      rw [one_mulVec]
      exact (zModIdentity_76 g' g⁻¹ a).trans (by rw [← e, ← zModIdentity_76, mul_inv_cancel, zModEqA])) (g' • R.τ)
    simpa [smul_smul, Φ] using this
  have ac : ∀ g k, (Φ g).map (· ∘ arithmeticActionImpl k) (· ∘ arithmeticActionImpl k) = Φ (g * k) := fun g k =>
    Prod.ext (funext fun R => by simp only [Φ, Prod.map, Function.comp, arithmeticActionEqZMod, zModIdentity_76])
      (funext fun R => congrArg f (smul_smul g k R.τ))
  obtain ⟨S, s1, s2⟩ := existsSubmoduleAnalyticAt Φ hΦ (fun k x => x.map (· ∘ arithmeticActionImpl k) (· ∘ arithmeticActionImpl k)) ac
  have neg : Φ (-1) = Φ 1 := by
    have : arithmeticActionImpl (-1) = id := funext fun R => by
      cases R
      simp only [arithmeticActionImpl, ModularGroup.SL_neg_smul, one_smul]
      simp [GenElimCondition.corollariesInProof_15]
    simpa [this] using (ac 1 (-1)).symm
  have hom : ∀ g, Hom O p 1 (Φ g).1 := fun g => by
    convert Hom.mprInProof (s := Finset.univ) fun a _ =>
      Hom.mul (k := 0) ⟨_, frameMemSubring (u0 a), (mul_one _).symm⟩ (matrixPowerSeries_2 h6Impl (zModNeZero_16 g a.2)) using 1
    funext R; simp [Φ]
  obtain ⟨⟨n, R, r1, r2⟩, pr⟩ := finitePresentationInProof (O := O) (N := p) s2 Prod.fst
    (fun x h => let ⟨g, e⟩ := (s1 x).1 h; e ▸ hom g) (fun _ _ _ => rfl) ((s1 _).2 ⟨1, rfl⟩)
  obtain ⟨F, f1, f2⟩ := pr Prod.snd (fun x h => by
    obtain ⟨g, rfl⟩ := (s1 x).1 h
    obtain ⟨β, a, b⟩ := (hf g).2
    exact frameMemSubring_3 b a) fun _ _ _ => rfl
  obtain ⟨D, d1, d2⟩ := pr (fun _ => 1) (fun _ _ => one_mem _) fun _ _ _ => rfl
  have valuationLtOne_9 : ∀ Q ∈ insert P s, ∀ g, (Φ g).1 Q ∈ O := fun Q q g =>
    sum_mem fun a _ => mul_mem (u0 a) (mvPolynomialInr h6Impl (gLePow Q q) (zModNeZero_16 g a.2))
  have un : ∀ Q ∈ insert P s, ∏ x ∈ S.erase (Φ 1), (-(Φ 1).1 P + x.1 Q) ∉ O.nonunits := fun Q q => by
    refine Finset.prod_induction _ (· ∉ O.nonunits) (fun _ _ => mulNotMemNonunits) primrecGtUnpair_3 fun x h => ?_
    obtain ⟨ne, h⟩ := Finset.mem_erase.1 h
    obtain ⟨g, rfl⟩ := (s1 x).1 h
    refine submoduleInProof_54 (hu ⟨zMod_92 g, fun a => zModNeZero_16 g, not_not.1 fun k => ne ?_⟩) ?_
    · rcases iccBound (polynomialIdentity p (g⁻¹).1) fun a h => not_not.1 fun e => k ⟨a, h, not_or.1 e⟩ with e | e
      · exact hΦ _ _ (funext fun a => by rw [zModEqA, zMod_92, e, one_mulVec])
      · refine (hΦ _ _ (funext fun a => ?_)).trans neg
        rw [zMod_92, zMod_92, e]; congr 1; ext i j; fin_cases i <;> fin_cases j <;> simp [polynomialIdentity]
    · convert sum_mem fun a (_ : a ∈ Finset.univ) => dNotMemAdjoin (u0 a) ((finrankEqProd Q q).2.2 _ (zModNeZero_16 g a.2)) using 1
      simp only [Φ, zModEqA, mul_sub, Finset.sum_sub_distrib]; ring
  have addBound_2 := fun F h Q => tendstoDistinct_3 (F := F) (hom 1) h Q
  have wittVector_6 := fun Q q => valuationLtOne_9 Q q 1
  have mvPolynomialLam : ∀ R, TwoFamGenSymData R → F R = f R.τ * D R := fun R r => by rw [f2 R r, d2 R r]; simp [Φ]
  have valuationLtOne := fun Q q => exceptionalInl (cm Q q)
  have AddSubgroupCondition : D P ∉ O.nonunits := by rw [d2 P (valuationLtOne P PT), Pi.one_apply, one_mul]; exact un P PT
  set θ := (Φ 1).1
  let k4 : frameInProof → frameInProof → ℂ := fun Q => frameInProof.c₄ ^ 2 + frameInProof.c₄ * (fun _ => Q.c₄) + fun _ => Q.c₄ ^ 2
  let k6 : frameInProof → frameInProof → ℂ := fun Q => frameInProof.c₆ + fun _ => Q.c₆
  have modelInProof : ∀ Q ∈ insert P s, k4 Q ∈ subringPadicAlgCl O θ := fun Q q =>
    add_mem (add_mem (pow_mem frameMembership_2 2) (mul_mem frameMembership_2 (subringSubsetClosureMem_2 (gLePow Q q)))) (subringSubsetClosureMem_2 (pow_mem (gLePow Q q) 2))
  have modelInProof_3 : ∀ Q ∈ insert P s, k6 Q ∈ subringPadicAlgCl O θ := fun Q q => add_mem frameMembership_3 (subringSubsetClosureMem_2 (v6 Q q))
  have e4 : ∀ Q R : frameInProof, modularFormDiscriminant R.τ - modularFormDiscriminant Q.τ = (R.c₄ - Q.c₄) * k4 Q R := fun Q R => by simp [powIdentity_7, k4]; ring
  have e6 : ∀ Q R : frameInProof, modularFormDiscriminant R.τ - modularFormDiscriminant Q.τ = (R.c₆ - Q.c₆) * k6 Q R := fun Q R => by
    simp only [k6, Pi.add_apply]; linear_combination subEqPow R - subEqPow Q
  have primrecGtUnpair : (2 : ℂ) ∉ O.nonunits := by simp [O.mem_nonunits_iff_or, i2Impl]
  have wittVector : (3 : ℂ) ∉ O.nonunits := by simp [O.mem_nonunits_iff_or, i3Impl]
  obtain ⟨c, κ, ν, c1, c2, c3Impl, ofNatCond, ofNatCond_2, dvdRflAlg, dvdRflMk, htFinrankBound⟩ : ∃ (c : frameInProof → ℂ) (κ : frameInProof → frameInProof → ℂ) (ν : ℂ), c ∈ subringPadicAlgCl O θ ∧
      (∀ Q ∈ insert P s, κ Q ∈ subringPadicAlgCl O θ) ∧ (∀ Q R : frameInProof, modularFormDiscriminant R.τ - modularFormDiscriminant Q.τ = (c R - c Q) * κ Q R) ∧
      (∀ Q ∈ insert P s, (Dv O θ c P Q fun R => R.c₄ - Q.c₄) ∧ Dv O θ c P Q fun R => R.c₆ - Q.c₆) ∧
      Set.InjOn c (insert P s : Finset frameInProof) ∧ ν ∈ O ∧ modularFormDiscriminant P.τ * (modularFormDiscriminant P.τ - 1728) = κ P P * ν ∧
      ∀ Q ∈ s, (c Q - c P) / δ Q ∈ O := by
    by_cases h : P.c₄ ∈ O.nonunits
    · have b : P.c₆ ∉ O.nonunits := fun b => mulNotMemNonunits (mulNotMemNonunits (mulNotMemNonunits primrecGtUnpair primrecGtUnpair) wittVector) (mulNotMemNonunits (mulNotMemNonunits (mulNotMemNonunits primrecGtUnpair primrecGtUnpair) wittVector) (mulNotMemNonunits (mulNotMemNonunits primrecGtUnpair primrecGtUnpair) wittVector)) (by
        convert sub_mem (dNotMemAdjoin (pow_mem ModelSpecCondition 2) h) (dNotMemAdjoin (v6 P PT) b) using 1
        linear_combination powIdentity_7 P - subEqPow P)
      have k : ∀ Q ∈ insert P s, ∀ R ∈ insert P s, k6 Q R ∉ O.nonunits := fun Q q R r => submoduleInProof_54 (mulNotMemNonunits primrecGtUnpair b) (by
        convert add_mem (finrankEqProd Q q).2.1 (finrankEqProd R r).2.1 using 1; simp only [k6, Pi.add_apply]; ring)
      refine ⟨_, k4, P.c₄ * P.c₆ ^ 2 * 3⁻¹, frameMembership_2, modelInProof, e4, fun Q q => ⟨⟨1, one_mem _, 1, one_mem _, primrecGtUnpair_3, by simp⟩,
        _, modelInProof_3 Q q, _, modelInProof Q q, k Q q P PT, fun R _ => by rw [← e4, e6, mul_comm]⟩, fun Q q R r e => inj q r (Prod.ext e ?_),
        mul_mem (mul_mem ModelSpecCondition (pow_mem (v6 P PT) 2)) i3Impl, by rw [subEqPow, powIdentity_7]; simp [k4]; ring, fun Q q => (hs Q q).2.2.2.1⟩
      have := (e6 R Q).symm.trans (e4 R Q)
      rw [e, sub_self, zero_mul] at this
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right (lamGt (k R r Q q)).1)
    · have k : ∀ Q ∈ insert P s, ∀ R ∈ insert P s, k4 Q R ∉ O.nonunits := fun Q q R r => submoduleInProof_54 (mulNotMemNonunits wittVector (mulNotMemNonunits h h)) (by
        convert add_mem (dNotMemAdjoin (add_mem (add_mem (gLePow Q q) (gLePow R r)) ModelSpecCondition) (finrankEqProd Q q).1)
          (dNotMemAdjoin (add_mem (add_mem (gLePow R r) ModelSpecCondition) ModelSpecCondition) (finrankEqProd R r).1) using 1
        simp only [k4, Pi.add_apply, Pi.mul_apply, Pi.pow_apply]; ring)
      refine ⟨_, k6, P.c₄ ^ 3 * P.c₆ * 2⁻¹, frameMembership_3, modelInProof_3, e6, fun Q q => ⟨⟨_, modelInProof Q q, _, modelInProof_3 Q q, k Q q P PT,
        fun R _ => by rw [← e6, e4, mul_comm]⟩, 1, one_mem _, 1, one_mem _, primrecGtUnpair_3, by simp⟩,
        fun Q q R r e => inj q r (Prod.ext ?_ e), mul_mem (mul_mem (pow_mem ModelSpecCondition 3) (v6 P PT)) i2Impl,
        by rw [subEqPow, powIdentity_7]; simp [k6]; ring, fun Q q => (hs Q q).2.2.2.2⟩
      have := (e4 R Q).symm.trans (e6 R Q)
      rw [e, sub_self, zero_mul] at this
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right (lamGt (k R r Q q)).1)
  have isHomogeneousIdentity := (hf 1).2.choose_spec.2.1
  simp only [one_smul] at isHomogeneousIdentity
  have ev : ∀ Q ∈ insert P s, ∀ᶠ R in map (chartImpl Q) (𝓝[≠] Q.τ), TwoFamGenSymData R ∧ modularFormDiscriminant R.τ ≠ modularFormDiscriminant Q.τ := fun Q q =>
    (((addBound_2 _ frameMembership_2 Q).eventually_ne (valuationLtOne Q q).1).and ((addBound_2 _ frameMembership_3 Q).eventually_ne (valuationLtOne Q q).2)).and (fEqPow_3 isHomogeneousIdentity (valuationLtOne Q q)).1
  have nb : ∀ Q : frameInProof, (map (chartImpl Q) (𝓝[≠] Q.τ)).NeBot := fun Q => inferInstance
  replace lim : Tendsto (fun R : frameInProof => f R.τ / (modularFormDiscriminant R.τ - modularFormDiscriminant P.τ) ^ μ) (map (chartImpl P) (𝓝[≠] P.τ)) (𝓝 ρ) := lim
  obtain ⟨G, g1, H, g2, continuousLinearMapInProof, subgroupInProof_2⟩ := mvPolynomialEqTotalDegree (P := P) (insert P s) _ nb c1 addBound_2
    (fun Q q => (ev Q q).mono fun R r => ⟨r.1, fun e => r.2 (sub_eq_zero.1 (by rw [c3Impl, e, sub_self, zero_mul]))⟩) ofNatCond_2
    (fun Q q F => subGt_31 le_rfl (gLePow Q q) (wittVector_6 Q q) (ofNatCond Q q).1 (ofNatCond Q q).2 (by
      have a : ∀ n, Dv O θ c P Q fun Z => ∑ i ∈ Finset.range n, (R i Z - R i Q) * (-θ Z) ^ i := fun n => by
        induction n with
        | zero => exact valueEqZero_133 (by simp)
        | succ n ih =>
          exact ih.gramEqDet (subGt_31 toSubringBound (gLePow Q q) (wittVector_6 Q q) (ofNatCond Q q).1 (ofNatCond Q q).2 (valueEqZero_133 (by simp)) (r1 n))
            (one_mem _) (pow_mem (neg_mem subringSubsetClosureMem_3) n) (one_mem _) primrecGtUnpair_3 fun Z _ => by simp [Finset.sum_range_succ, mul_comm]
      refine (a n).gramEqDet (a n) (one_mem _) (zero_mem _) (G := ∏ x ∈ S.erase (Φ 1), (-θ + fun _ => x.1 Q))
        (prod_mem fun x h => add_mem (neg_mem subringSubsetClosureMem_3) (subringSubsetClosureMem_2 (by
          obtain ⟨g, rfl⟩ := (s1 x).1 (Finset.mem_of_mem_erase h); exact valuationLtOne_9 Q q g)))
        (by simpa using un Q q) fun Z z => ?_
      have b1Impl := r2 Z z (-θ Z)
      have b2Impl := r2 Q (valuationLtOne Q q) (-θ Z)
      rw [← Finset.mul_prod_erase _ _ ((s1 _).2 ⟨1, rfl⟩)] at b1Impl b2Impl
      simp only [sub_mul, Finset.sum_sub_distrib, ← b1Impl, ← b2Impl, Finset.prod_apply, Pi.add_apply, Pi.neg_apply,
        Pi.one_apply, Pi.zero_apply]
      ring)) _ (fun Q => if Q = P then μ else m Q) rfl F f1 fun Q q => by
      have a : (fun R : frameInProof => f R.τ) =O[map (chartImpl Q) (𝓝[≠] Q.τ)]
          fun R => (modularFormDiscriminant R.τ - modularFormDiscriminant Q.τ) ^ (if Q = P then μ else m Q) := by
        split_ifs with e
        · subst e
          refine ((lim.isBigO_one ℂ).mul (isBigO_refl (fun R : frameInProof => (modularFormDiscriminant R.τ - modularFormDiscriminant Q.τ) ^ μ) _)).congr'
            ((ev Q q).mono fun R r => div_mul_cancel₀ _ (pow_ne_zero _ (sub_ne_zero.2 r.2))) (by simp)
        · exact isBigO_map.2 ((fEqPow_3 isHomogeneousIdentity (valuationLtOne Q q)).2 _ (hs Q ((Finset.mem_insert.1 q).resolve_left e)).2.1)
      simp only [c3Impl Q] at a
      refine ((a.trans (((isBigO_refl _ _).mul ((addBound_2 _ (c2 Q q) Q).isBigO_one ℂ)).pow _)).mul
        ((addBound_2 _ d1 Q).isBigO_one ℂ)).congr' ((ev Q q).mono fun R r => (mvPolynomialLam R r.1).symm) (by simp)
  have smImpl : ∀ Q ∈ s, (if Q = P then μ else m Q) = m Q := fun Q q => if_neg fun e : Q = P => Ps (e ▸ q)
  have fin : G P * D P * κ P P ^ μ * ρ = (∏ Q ∈ s, (c P - c Q) ^ m Q) * H P := by
    refine tendsto_nhds_unique ((((addBound_2 _ g1 P).mul (addBound_2 _ d1 P)).mul ((addBound_2 _ (c2 P PT) P).pow μ)).mul lim)
      (((tendsto_finsetProd s fun Q _ => ((addBound_2 _ c1 P).sub_const (c Q)).pow (m Q)).mul (addBound_2 _ g2 P)).congr' ?_)
    filter_upwards [ev P PT] with R r
    have a := subgroupInProof_2 R r.1
    rw [Finset.prod_insert Ps, if_pos rfl, Finset.prod_congr rfl fun Q q => by rw [smImpl Q q], mvPolynomialLam R r.1] at a
    rw [← mul_div_assoc, eq_div_iff (pow_ne_zero _ (sub_ne_zero.2 r.2)), c3Impl, mul_pow]
    linear_combination -κ P R ^ μ * a
  obtain ⟨n0, i0⟩ := lamGt (mulNotMemNonunits continuousLinearMapInProof AddSubgroupCondition)
  convert mul_mem (mul_mem (mul_mem (pow_mem dvdRflAlg μ) (oMembership_19 g2 ModelSpecCondition (wittVector_6 P PT))) i0)
    (prod_mem fun Q q => pow_mem (neg_mem (htFinrankBound Q q)) (m Q)) using 1
  simp only [← neg_div, neg_sub, div_pow, Finset.prod_div_distrib, dvdRflMk, mul_pow, ← mul_div_assoc]
  congr 1
  refine mul_left_cancel₀ n0 ?_
  linear_combination ν ^ μ * fin - ν ^ μ * H P * (∏ Q ∈ s, (c P - c Q) ^ m Q) * mul_inv_cancel₀ n0
end
end LargeGaloisImage.A
