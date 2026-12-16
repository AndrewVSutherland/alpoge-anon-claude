import P.EffectiveAbelianVarieties.ComplexTori.Loc
import P.EffectiveAbelianVarieties.ComplexTori.SymEvenTwo
import P.EffectiveAbelianVarieties.ComplexTori.SuccNsmulTwoStepInduction
import P.EffectiveAbelianVarieties.ComplexTori.IsOpenIsConnectedCondition

namespace subgroupInProof_3.J

open Matrix AlgebraicNumberSetting ComplexTori ComplexTori.T ChartsAndUniformization ThetaCharacteristics.K Filter Topology
open scoped ComplexOrder
variable {g : ℕ} {Ω H : Matrix (Fin g) (Fin g) ℂ} {Λ : AddSubgroup (Fin g → ℂ)} {σ : RingAut ℂ} {M : snocLast}
  {e : AlgebraicNumbers →+* ℂ} {A : Type} [AddCommGroup A] {K : AddSubgroup (V (Fin g))}
  {G : AddSubgroup ((Fin g → ℂ) × V (Fin g))}

open StarDotProductStarTwoStepInductionTheory in
theorem expSym.distBound_4 (h : expSym Ω σ Λ K G) : ∃ (H : Matrix (Fin g) (Fin g) ℂ) (ϑ : _), AddSubgroupMatrixWIdentityData Λ H ϑ ∧
    (∀ l ∈ Λ, ∀ z, ϑ (z + l) = Complex.exp (Real.pi * (relIndexIdentity H z l + relIndexIdentity H l l / 2)) • ϑ z) ∧
    (∀ z a, (z, a) ∈ G → ∃ c : ℂ, (fun b => σ (inlIdentity 4 Ω a b)) = c • ϑ z) ∧
    ∀ n : ℕ, n ≠ 0 → ∃ (U : V (Fin g) →ₗ[ℝ] Fin g → ℂ) (d : ℂ), ∀ a, n • a ∈ K → (U a, a) ∈ G ∧
      (fun b => σ (inlIdentity 4 Ω a b)) = (d * Complex.exp (-(Real.pi / 2) * relIndexIdentity H (U a) (U a))) • ϑ (U a) ∧
      ∀ b, n • b ∈ K → σ (ex (16 * sym a b)) = ex (relIndexIdentity H (U a) (U b)).im := by
  classical
  obtain ⟨P, -⟩ := h.sg.algebraMapEqAeval
  let P' : V (Fin g) →+ Fin g → ℂ := P.toLinearEquiv.toLinearMap.toAddMonoidHom
  let Γ : AddSubgroup (V (Fin g) × V (Fin g)) :=
    G.comap ((P'.comp (AddMonoidHom.snd _ _)).prod (AddMonoidHom.fst _ _))
  let L := Λ.comap P'
  have aevalEqZero : ∀ {a a'}, (P a', a) ∈ G ↔ (a, a') ∈ Γ := Iff.rfl
  have oneMemPow : ∀ a, ∃ a', (a, a') ∈ Γ := fun a => by
    obtain ⟨z, hz⟩ := h.right a
    obtain ⟨a', rfl⟩ := P.surjective z
    exact ⟨a', hz⟩
  have powBoundInProof : ∀ a', ∃ γ : Γ, γ.1.2 = a' := fun a => (h.left (P a)).elim fun b k => ⟨⟨(b, a), k⟩, rfl⟩
  have kroneckerMapEqTrace : ∀ γ : Γ, γ.1.1 ∈ K ↔ γ.1.2 ∈ L := fun γ => by
    have k : (P γ.1.2, γ.1.1) ∈ G := γ.2
    exact ⟨fun e => (h.fst (P γ.1.2)).1 (by simpa using sub_mem k ((h.snd _).2 e)),
      fun e => (h.snd _).1 (by simpa using sub_mem k ((h.fst (P γ.1.2)).2 e))⟩
  have z2Impl : ∀ l, l ∈ L → ((0, l) : _ × _) ∈ Γ := fun l hl => (h.fst _).2 hl
  have lt := h.weierstrassPIdentity
  have x0 : ∀ a, (fun b => σ (inlIdentity 4 Ω a b)) ≠ 0 := fun a e =>
    (inlIdentity_11 h.sg).ne a (funext fun b => by simpa using congrFun e b)
  let R : Set (Fin g → ℂ) → ((Fin g → ℂ) → toLexInProof (Fin g) 4 → ℂ) → Prop := fun W q =>
    IsOpen W ∧ DifferentiableOn ℂ q W ∧ ∀ γ : Γ, P γ.1.2 ∈ W →
      ∃ c : ℂ, (fun b => σ (inlIdentity 4 Ω γ.1.1 b)) = c • q (P γ.1.2)
  have tendstoGtAtTop : ∀ W q, R W q → ∀ z ∈ W, q z ≠ 0 := fun W q k z hz e => by
    obtain ⟨a, rfl⟩ := P.surjective z
    obtain ⟨γ, rfl⟩ := powBoundInProof a
    obtain ⟨c, hc⟩ := k.2.2 γ hz
    exact x0 _ (by rw [hc, e, smul_zero])
  have addBound_2 : AddSubgroupIsOpenDifferentiableOn Λ R := by
    refine ⟨fun x => ?_, fun W q k => ⟨k.1, k.2.1, fun z hz => Eventually.frequently
      (mem_of_superset (k.1.mem_nhds hz) (tendstoGtAtTop W q k))⟩, fun W q W' q' k k' => ?_, ?_⟩
    · obtain ⟨q, hq⟩ := h.differentiableAtGtTop x
      obtain ⟨W, w1Impl, w2Impl, submoduleExpSym⟩ := eventually_nhds_iff.1 hq
      exact ⟨W, q, submoduleExpSym, w2Impl, fun z hz => (w1Impl z hz).1.differentiableWithinAt, fun γ hz =>
        (w1Impl _ hz).2 _ (aevalEqZero.2 γ.2)⟩
    · have : ∀ z ∈ W ∩ W', ∃ c : ℂ, q' z = c • q z := fun z hz => by
        obtain ⟨a, rfl⟩ := P.surjective z
        obtain ⟨γ, rfl⟩ := powBoundInProof a
        obtain ⟨c, hc⟩ := k.2.2 γ hz.1
        obtain ⟨c', hc'⟩ := k'.2.2 γ hz.2
        have n : c' ≠ 0 := fun e => x0 _ (by rw [hc', e, zero_smul])
        exact ⟨c'⁻¹ * c, by rw [mul_smul, ← hc, hc', inv_smul_smul₀ n]⟩
      choose! c hc using this
      exact ⟨c, matrixIdentity_3 (differentiableOn_pi.1 (k'.2.1.mono Set.inter_subset_right))
        (differentiableOn_pi.1 (k.2.1.mono Set.inter_subset_left))
        (fun z hz => tendstoGtAtTop W q k z hz.1) hc, hc⟩
    · intro l hl W q k
      obtain ⟨l, rfl⟩ := P.surjective l
      refine ⟨k.1.preimage (by fun_prop), k.2.1.comp (by fun_prop) fun _ hz => hz, fun γ hz => ?_⟩
      have e : P (γ + ⟨_, z2Impl l hl⟩ : Γ).1.2 = P γ.1.2 + P l := map_add P _ _
      obtain ⟨c, hc⟩ := k.2.2 (γ + ⟨_, z2Impl l hl⟩) (e ▸ hz)
      rw [e] at hc
      exact ⟨c, by simpa using hc⟩
  obtain ⟨H, ϑ, aevalMemSubmodule_2, hValuePos_4⟩ := addBound_2.aevalIdentity_4 lt
  let η : V (Fin g) → ℂ := fun a => Complex.exp (-(Real.pi / 2) * relIndexIdentity H (P a) (P a))
  have : ∀ γ : Γ, ∃ c : ℂ, (fun b => σ (inlIdentity 4 Ω γ.1.1 b)) = c • η γ.1.2 • ϑ (P γ.1.2) := fun γ => by
    obtain ⟨W, q, w1Impl, w2Impl⟩ := addBound_2.ex (P γ.1.2)
    obtain ⟨c, hc⟩ := w2Impl.2.2 γ w1Impl
    obtain ⟨d, d0, hd⟩ := hValuePos_4 W q w2Impl _ w1Impl
    exact ⟨c * d⁻¹ * (η _)⁻¹, by
      rw [hc, hd, mul_smul, mul_smul, inv_smul_smul₀ (Complex.exp_ne_zero _), inv_smul_smul₀ d0]⟩
  choose c hc using this
  have c0 : ∀ γ, c γ ≠ 0 := fun γ e => x0 _ (by rw [hc, e, zero_smul])
  have t0 : ∀ z, ϑ z ≠ 0 := fun z e => by
    obtain ⟨a, rfl⟩ := P.surjective z
    obtain ⟨γ, rfl⟩ := powBoundInProof a
    exact x0 _ (by rw [hc, e, smul_zero, smul_zero])
  have y0Impl : ∀ a, η a • ϑ (P a) ≠ 0 := fun a => smul_ne_zero (Complex.exp_ne_zero _) (t0 _)
  let A : LinearMap.BilinForm ℝ (V (Fin g)) := LinearMap.mk₂ ℝ (fun a b => (relIndexIdentity H (P a) (P b)).im)
    (fun _ _ _ => by simp [relIndexIdentity, mulVec_add]) (fun _ _ _ => by simp [relIndexIdentity, mulVec_smul])
    (fun _ _ _ => by simp [relIndexIdentity]) fun _ _ _ => by simp [relIndexIdentity]
  have a1 : ∀ a b, A a b = -A b a := fun a b => by
    change (relIndexIdentity H _ _).im = -(relIndexIdentity H _ _).im
    rw [starRingEndIdentity aevalMemSubmodule_2.wIdentity_2, Complex.conj_im]
  have a2 : ∀ a, A a a = 0 := fun a => by linarith [a1 a a]
  have valuationLtOne_3 : ∀ l, l ∈ L → ∃ χ : ℂ, (‖χ‖ = 1 ∧ ∀ z, ϑ (z + P l) =
      (χ * Complex.exp (Real.pi * (relIndexIdentity H z (P l) + relIndexIdentity H (P l) (P l) / 2))) • ϑ z) ∧ ∀ a,
      η (a + l) • ϑ (P (a + l)) = (χ * ex (A a l)) • η a • ϑ (P a) := fun l hl => by
    obtain ⟨χ, h1, h2⟩ := aevalMemSubmodule_2.mapsToIdentity (P l) hl
    refine ⟨χ, ⟨h1, h2⟩, fun a => ?_⟩
    simp only [η, map_add, h2, smul_smul, ex]
    congr 1
    rw [mul_left_comm, mul_assoc, ← Complex.exp_add, ← Complex.exp_add, addIdentity_80,
      starRingEndIdentity aevalMemSubmodule_2.wIdentity_2 (P a) (P l)]
    congr 2
    have := Complex.sub_conj (relIndexIdentity H (P a) (P l))
    push_cast at this
    change _ = _ * ((relIndexIdentity H (P a) (P l)).im : ℂ) + _
    linear_combination (Real.pi / 2 : ℂ) * this
  have cp : ∀ γ l : Γ, l.1.2 ∈ L → ∀ χ : ℂ, (∀ a, η (a + l.1.2) • ϑ (P (a + l.1.2)) =
      (χ * ex (A a l.1.2)) • η a • ϑ (P a)) →
      c (γ + l) * (χ * ex (A γ.1.2 l.1.2)) = σ (ex (16 * sym γ.1.1 l.1.1)) * c γ :=
    fun γ l hl χ k => by
      obtain ⟨n, hn⟩ := addSubgroupIff_2 (h.le.1 ((kroneckerMapEqTrace l).2 hl))
      have e := hc (γ + l)
      simp only [AddSubgroup.coe_add, Prod.fst_add, Prod.snd_add] at e
      rw [k, hn, h.sg.inlIdentityEqSym (by decide), ← hn] at e
      refine smul_left_injective ℂ (y0Impl γ.1.2) ?_
      funext b
      have e1 := congrFun e b
      have e2 := congrFun (hc γ) b
      simp only [Pi.smul_apply, smul_eq_mul, map_mul] at e1 e2 ⊢
      rw [e2, show ((4 : ℕ) : ℂ) ^ 2 = 16 by norm_num] at e1
      linear_combination -e1
  have notBallCountable : ∀ (γ : Γ) l (hl : l ∈ L), ‖c (γ + ⟨_, z2Impl l hl⟩)‖ = ‖c γ‖ := fun γ l hl => by
    obtain ⟨χ, ⟨h1, -⟩, h2⟩ := valuationLtOne_3 l hl
    have := congrArg norm (cp γ ⟨_, z2Impl l hl⟩ hl χ h2)
    simpa [h1, sym, ex, Complex.norm_exp] using this
  choose Q q1Impl q2Impl using fun i : toLexInProof (Fin g) 4 × toLexInProof (Fin g) 4 => (inlIdentity_11 h.sg).law i.1 i.2 default
  let p : (Fin g → ℂ) × (Fin g → ℂ) → _ → ℂ := fun z i =>
    (Q i).eval₂ (σ : ℂ →+* ℂ) (Sum.elim (ϑ z.1) (ϑ z.2))
  let q : (Fin g → ℂ) × (Fin g → ℂ) → toLexInProof (Fin g) 4 × toLexInProof (Fin g) 4 → ℂ := fun z i =>
    ϑ (z.1 + z.2) i.1 * ϑ (z.1 - z.2) i.2
  have q0 : ∀ z, q z ≠ 0 := fun z e => by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 (t0 (z.1 + z.2))
    obtain ⟨i', hi'⟩ := Function.ne_iff.1 (t0 (z.1 - z.2))
    exact mul_ne_zero hi hi' (congrFun e (i, i'))
  have law : ∀ γ δ : Γ, p (P γ.1.2, P δ.1.2) =
      (c (γ + δ) * c (γ - δ) / (c γ ^ 2 * c δ ^ 2)) • q (P γ.1.2, P δ.1.2) := fun γ δ => by
    funext i
    have e := congrArg σ ((q2Impl i γ.1.1 δ.1.1).trans
      ((congrArg (_ * ·) (Fin.prod_univ_zero _)).trans (mul_one _)))
    have e1 := congrFun (hc (γ + δ)) i.1
    have e2 := congrFun (hc (γ - δ)) i.2
    have e3Impl : η (γ.1.2 + δ.1.2) * η (γ.1.2 - δ.1.2) = η γ.1.2 ^ 2 * η δ.1.2 ^ 2 := by
      simp only [η, pow_two, ← Complex.exp_add, map_add, sub_eq_add_neg, map_neg, addIdentity_80]
      congr 1
      simp only [relIndexIdentity, star_neg, mulVec_neg, neg_dotProduct, dotProduct_neg]
      ring
    simp only [AddSubgroup.coe_add, AddSubgroup.coe_sub, Prod.fst_add, Prod.snd_add, Prod.fst_sub,
      Prod.snd_sub, Pi.smul_apply, smul_eq_mul, map_add P, map_sub P] at e1 e2
    rw [map_mul, e1, e2,
      ← MvPolynomial.eval₂_id, ← RingHom.coe_coe, MvPolynomial.eval₂_comp_left, RingHom.comp_id,
      Sum.comp_elim,
      show (σ : ℂ →+* ℂ) ∘ inlIdentity 4 Ω γ.1.1 = _ from hc γ, show (σ : ℂ →+* ℂ) ∘ inlIdentity 4 Ω δ.1.1 = _ from hc δ,
      evalIdentity_268 (q1Impl i), evalIdentity_268 (q1Impl i)] at e
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div,
      eq_div_iff (mul_ne_zero (pow_ne_zero 2 (c0 γ)) (pow_ne_zero 2 (c0 δ)))]
    refine mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 (Complex.exp_ne_zero _))
      (pow_ne_zero 2 (Complex.exp_ne_zero _)) : η γ.1.2 ^ 2 * η δ.1.2 ^ 2 ≠ 0) ?_
    simp only [p, q]
    linear_combination e + c (γ + δ) * c (γ - δ) * ϑ (P γ.1.2 + P δ.1.2) i.1 *
      ϑ (P γ.1.2 - P δ.1.2) i.2 * e3Impl
  have : ∀ z, ∃ ν : ℂ, p z = ν • q z := fun ⟨z, z'⟩ => by
    obtain ⟨a, rfl⟩ := P.surjective z
    obtain ⟨b, rfl⟩ := P.surjective z'
    obtain ⟨γ, rfl⟩ := powBoundInProof a
    obtain ⟨δ, rfl⟩ := powBoundInProof b
    exact ⟨_, law γ δ⟩
  choose ν hν using this
  have n1 : ∀ γ δ : Γ, ν (P γ.1.2, P δ.1.2) = c (γ + δ) * c (γ - δ) / (c γ ^ 2 * c δ ^ 2) :=
    fun γ δ => smul_left_injective ℂ (q0 _) ((hν _).symm.trans (law γ δ))
  have aevalLeMul := differentiable_pi.1 aevalMemSubmodule_2.diff
  have n2Impl : Differentiable ℂ ν := differentiableOn_univ.1 (matrixIdentity_3 (p := p) (q := q)
    (fun i => (differentiableGtEval _ (fun k => by
      rcases k with k | k
      exacts [(aevalLeMul k).comp differentiable_fst, (aevalLeMul k).comp differentiable_snd]) _).differentiableOn)
    (fun i => (((aevalLeMul i.1).comp (differentiable_fst.add differentiable_snd)).mul
      ((aevalLeMul i.2).comp (differentiable_fst.sub differentiable_snd))).differentiableOn)
    (fun z _ => q0 z) fun z _ => hν z)
  have toNNRealSubmodule : Bornology.IsBounded (Set.range ν) := by
    obtain ⟨m, hm⟩ := existsMetricClosedBall lt
    obtain ⟨C, hC⟩ := (((isCompact_closedBall (0 : Fin g → ℂ) m).prod
      (isCompact_closedBall (0 : Fin g → ℂ) m)).image n2Impl.continuous).isBounded.exists_norm_le
    have red : ∀ a : V (Fin g), ∃ (γ : Γ) (l : _) (_ : l ∈ L),
        P γ.1.2 ∈ Metric.closedBall 0 m ∧ a = γ.1.2 + l := fun a => by
      obtain ⟨l, h1, h2⟩ := hm (P a)
      obtain ⟨l, rfl⟩ := P.surjective l
      obtain ⟨γ, hγ⟩ := powBoundInProof (a + l)
      exact ⟨γ, -l, neg_mem (show l ∈ L from h1), by rwa [hγ, map_add],
        by rw [hγ, add_neg_cancel_right]⟩
    refine isBounded_iff_forall_norm_le.2 ⟨C, ?_⟩
    rintro _ ⟨⟨z, z'⟩, rfl⟩
    obtain ⟨a, rfl⟩ := P.surjective z
    obtain ⟨b, rfl⟩ := P.surjective z'
    obtain ⟨γ, l, hl, g1, rfl⟩ := red a
    obtain ⟨δ, l', hl', g2, rfl⟩ := red b
    refine le_of_eq_of_le ?_ (hC _ ⟨(P γ.1.2, P δ.1.2), ⟨g1, g2⟩, rfl⟩)
    refine (congrArg norm (n1 (γ + ⟨_, z2Impl l hl⟩) (δ + ⟨_, z2Impl l' hl'⟩))).trans
      (Eq.trans ?_ (congrArg norm (n1 γ δ)).symm)
    have s1 := notBallCountable (γ + δ) (l + l') (add_mem hl hl')
    have s2 := notBallCountable (γ - δ) (l - l') (sub_mem hl hl')
    rw [add_add_add_comm, add_sub_add_comm, norm_div, norm_div, norm_mul, norm_mul, norm_mul,
      norm_mul, norm_pow, norm_pow, norm_pow, norm_pow, notBallCountable γ l hl, notBallCountable δ l' hl', ← s1, ← s2]
    refine congrArg₂ (fun x y : Γ => ‖c (γ + δ + x)‖ * ‖c (γ - δ + y)‖ / _) ?_ ?_ <;>
      exact Subtype.ext (Prod.ext (by simp) rfl)
  have par : ∀ γ δ, c (γ + δ) * c (γ - δ) * c 0 ^ 2 = c γ ^ 2 * c δ ^ 2 := fun γ δ => by
    have e := (n1 γ δ).symm.trans ((n2Impl.apply_eq_apply_of_bounded toNNRealSubmodule _ _).trans (n1 0 0))
    rw [add_zero, sub_zero, div_eq_div_iff (mul_ne_zero (pow_ne_zero 2 (c0 _)) (pow_ne_zero 2 (c0 _)))
      (mul_ne_zero (pow_ne_zero 2 (c0 _)) (pow_ne_zero 2 (c0 _)))] at e
    exact mul_right_cancel₀ (pow_ne_zero 2 (c0 0)) (by linear_combination e)
  have pe' : ∀ l, l ∈ L → (∀ z, ϑ (z + P l) =
      Complex.exp (Real.pi * (relIndexIdentity H z (P l) + relIndexIdentity H (P l) (P l) / 2)) • ϑ z) ∧
      ∀ a, η (a + l) • ϑ (P (a + l)) = ex (A a l) • η a • ϑ (P a) :=
    fun l hl => by
      obtain ⟨χ, ⟨-, h1⟩, h2⟩ := valuationLtOne_3 l hl
      obtain ⟨γ, hγ⟩ := powBoundInProof ((2⁻¹ : ℝ) • l)
      obtain rfl : l = (γ + γ).1.2 := by
        change l = γ.1.2 + γ.1.2
        rw [hγ]
        module
      have e := cp (-γ) (γ + γ) hl χ h2
      rw [neg_add_cancel_left, evenRank c0 par] at e
      simp only [AddSubgroup.coe_add, AddSubgroup.coe_neg, Prod.fst_add, Prod.snd_add, Prod.fst_neg,
        Prod.snd_neg, map_add, map_neg, LinearMap.neg_apply, a2, SpanBoundArithmeticActionCondition.symIdentity_7, SpanBoundArithmeticActionCondition.symIdentity_10,
        SpanBoundArithmeticActionCondition.symEqZero_2, neg_zero, add_zero, Complex.ofReal_zero, mul_zero, SpanBoundArithmeticActionCondition.oneIdentity, map_one,
        mul_one, one_mul, mul_eq_left₀ (c0 γ)] at e
      exact ⟨fun z => by rw [h1, e, one_mul], fun a => by rw [h2, e, one_mul]⟩
  refine ⟨H, ϑ, aevalMemSubmodule_2, fun l hl => ?_, fun z a k => ?_, fun n n0 => ?_⟩
  · obtain ⟨l, rfl⟩ := P.surjective l
    exact (pe' l hl).1
  · obtain ⟨a', rfl⟩ := P.surjective z
    exact ⟨_, (hc ⟨_, aevalEqZero.1 k⟩).trans (smul_smul _ _ _)⟩
  · obtain ⟨U, hU⟩ := existsAddSubgroup_4 oneMemPow (K := n * (4 * n)) (by positivity)
    have powBoundInProof_3 : ((4 * n : ℕ) : ℝ) ≠ 0 := by positivity
    have natDegreeBound : ∀ a, n • a ∈ K → ∃ γ : Γ, ((n * (4 * n)) • γ).1.2 ∈ L ∧
        ((4 * n) • γ).1 = (a, U a) := fun a ha => by
      have e : ∀ x : V (Fin g), (4 * n) • ((4 * n : ℕ) : ℝ)⁻¹ • x = x := fun x => by
        rw [← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ powBoundInProof_3]
      have e' : (n * (4 * n)) • ((4 * n : ℕ) : ℝ)⁻¹ • a ∈ K := by rwa [mul_smul, e]
      exact ⟨⟨_, hU _ (h.le.1 e')⟩, (kroneckerMapEqTrace _).1 e',
        Prod.ext (e a) ((map_nsmul U _ _).symm.trans (congrArg U (e a)))⟩
    have co := fun {γ δ : Γ} => sMemEval c0 par (n := n) (a := γ) (b := δ)
      (ρ := fun γ δ => σ (ex (16 * sym γ.1.1 δ.1.1)) / ex (A γ.1.2 δ.1.2))
      (L := L.comap ((AddMonoidHom.snd _ _).comp Γ.subtype))
      (fun _ _ _ => by
        simp only [AddSubgroup.coe_add, Prod.fst_add, Prod.snd_add, SpanBoundArithmeticActionCondition.symIdentity_8, map_add,
          LinearMap.add_apply, Complex.ofReal_add, mul_add, SpanBoundArithmeticActionCondition.addEqMul, map_mul]
        ring)
      (fun γ δ => by
        rw [div_mul_div_comm, ← map_mul, ← SpanBoundArithmeticActionCondition.addEqMul, ← SpanBoundArithmeticActionCondition.addEqMul, SpanBoundArithmeticActionCondition.symIdentity_4 γ.1.1, a1 γ.1.2]
        simp [SpanBoundArithmeticActionCondition.oneIdentity])
      (fun γ => by simp [a2, SpanBoundArithmeticActionCondition.symEqZero_2, SpanBoundArithmeticActionCondition.oneIdentity])
      fun γ l hl => by
        have := cp γ l hl 1 fun a => by rw [one_mul, (pe' l.1.2 hl).2]
        rw [one_mul] at this
        rw [div_mul_eq_mul_div, ← this, mul_div_cancel_right₀ _ (SpanBoundArithmeticActionCondition.valueNeZero _)]
    refine ⟨P.toLinearEquiv.toLinearMap ∘ₗ U, c 0, fun a ha => ?_⟩
    obtain ⟨γ, g1, g2⟩ := natDegreeBound a ha
    refine ⟨aevalEqZero.2 (g2 ▸ ((4 * n) • γ).2), ?_, fun b hb => ?_⟩
    · have e := hc ((4 * n) • γ)
      rw [(co g1 g1).1, g2] at e
      exact e.trans (smul_smul _ _ _)
    · obtain ⟨δ, d1, d2⟩ := natDegreeBound b hb
      have e := (co g1 d1).2
      simp only [g2, d2] at e
      exact (div_eq_one_iff_eq (SpanBoundArithmeticActionCondition.valueNeZero _)).1 e

end subgroupInProof_3.J
