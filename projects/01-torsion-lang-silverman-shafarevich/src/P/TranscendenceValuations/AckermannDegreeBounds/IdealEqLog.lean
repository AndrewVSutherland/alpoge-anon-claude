import P.TranscendenceValuations.AckermannDegreeBounds.ConstrLeSSup
import P.TranscendenceValuations.AckermannDegreeBounds.IsHomogeneousXAevalX
set_option autoImplicit false

namespace SmallPointsDescent.HomogeneousSubmoduleOneEqSpanTheory
open MvPolynomial IntermediateField ValuationHeightToolkit ValuationHeightToolkit.SubSubmoduleCondition FunctionFieldHeights UniformBoundedness UniformBoundedness.LamMatrixCondition EffectiveElimination
attribute [local irreducible] EffectiveElimination.iteratedTower

theorem idealEqLog (idealPos : IsHomogeneousAdjoinCondition) (cut : SubringContainsSpecialLinear) : PtsTailGtCondition := fun M κ δ D k G ok G' hG => by
  obtain ⟨L, _, _, x, hx, h⟩ : ∃ (L : Type) (_ : Field L) (_ : Algebra AlgebraicClosureCarrier L) (x : Fin (M + 1) → L),
      colLeSpan AlgebraicClosureCarrier x = D.I ∧ Top AlgebraicClosureCarrier x := by
    obtain ⟨L, _, _, x, hx, -⟩ := ncardEqAlgebraMap D.I D.prime
    exact ⟨_, _, _, _, idealAevalIffEq.trans hx, topInProof_17⟩
  obtain ⟨e, he, Δ, hAevalGt, hΔ, cn⟩ := idealPos M κ δ D k G ok
  replace cn : ∀ a ∈ B AlgebraicClosureCarrier x 1, ∃ A : subringInProof_4 M AlgebraicClosureCarrier, A.IsHomogeneous (e + 1) ∧ aeval x Δ * a = aeval x A := fun a ha =>
    cn L x a hx ((topIffIdeal.1 h).ge mem_top) fun O hO => (ha O hO).trans_eq (pow_one _)
  have two := D.two
  have le := ok.le
  have n1 : k + k ≤ G := le_trans (cMFieldProperties 1 0 ((Le.subInProof_2 (cardLeMinpoly 0)).add (Le.subInProof_2 (cardLeMinpoly 0)))) hG
  have n2Impl : ∀ d ≤ G', e + (e + 1) * (d + 1) ≤ G := fun d l => le_trans (cMFieldProperties 3 20 ((Le.subInProof_2 (boxInProof he)).add
    (((Le.subInProof_2 (boxInProof he)).add Le.ackBound).mul ((Le.subInProof_2 (cardLeMinpoly 20)).add Le.ackBound)))) hG
  have n0 := n2Impl 0 G'.zero_le
  have hh : Hom (colLeSpan AlgebraicClosureCarrier x) := hx ▸ D.hom
  have hY : ∀ p ∈ D.P G, colLeSpan AlgebraicClosureCarrier x ≤ colLeSpan AlgebraicClosureCarrier p := fun p hp => hx.le.trans hp.2.1
  have fx : ∀ p {l}, p ∈ D.P l → ∀ (τ : AlgebraicClosureCarrier ≃+* AlgebraicClosureCarrier) i, τ.toRingHom (p i) = p i := fun p _ hp τ i => rangeIff_3.1 (hp.2.2.1 i) τ
  have d0 : aeval x Δ ≠ 0 := fun a => hAevalGt (hx.le a)
  have pt : ∀ (b : L) (d n : ℕ) (A : subringInProof_4 M AlgebraicClosureCarrier), b ≠ 0 → A.IsHomogeneous n → e + n ≤ G → aeval x Δ ^ d * b = aeval x A →
      ∃ p ∈ {p ∈ D.P G | aeval p Δ ≠ 0}, ∀ c, (b, c) ∈ subringInProof_10 x p → c ≠ 0 := fun b d n A b0Impl hA l q => by
    obtain ⟨p, hp, a⟩ := ok.dense (Δ * A) ⟨fun m => (D.prime.mem_or_mem m).elim hAevalGt fun m =>
      mul_ne_zero (pow_ne_zero d d0) b0Impl (q.trans (hx.ge m)), _, l, hΔ.mul hA⟩
    rw [map_mul, mul_ne_zero_iff] at a
    refine ⟨p, ⟨hp, a.1⟩, fun c hc c0 => a.2 ?_⟩
    have : (aeval x Δ ^ d * b, aeval p Δ ^ d * c) ∈ subringInProof_10 x p := mul_mem (pow_mem (mvPolynomialIdentity_35 castInProof_7 Δ) d) hc
    rw [q, c0, mul_zero] at this
    exact cIdentity_14 (hY p hp) (mvPolynomialIdentity_35 castInProof_7 A) this
  have val : ∀ p ∈ {p ∈ D.P G | aeval p Δ ≠ 0}, ∀ b ∈ B AlgebraicClosureCarrier x 1, ∃ c, (b, c) ∈ subringInProof_10 x p := fun p hp b hb =>
    let ⟨A, _, a⟩ := cn b hb; ⟨aeval p A / aeval p Δ, A, Δ, hp.2, a, mul_div_cancel₀ _ hp.2⟩
  obtain ⟨l, hl⟩ : ∃ l, x l ≠ 0 := by
    obtain ⟨p, hp, -⟩ := ok.dense Δ ⟨hAevalGt, e, by omega, hΔ⟩
    obtain ⟨l, hl⟩ := Function.ne_iff.1 hp.1
    exact ⟨l, fun h => hl ((aeval_X p l).symm.trans (hY p hp ((aeval_X _ l).trans h)))⟩
  have x0 : x ≠ 0 := Function.ne_iff.2 ⟨l, hl⟩
  have nd : ∀ v : SubmoduleSubringCarrier M, colLeSpan AlgebraicClosureCarrier x ≤ colLeSpan AlgebraicClosureCarrier v → eNNRealIdentity D.F v = 0 → v = 0 := fun v a => D.nd v (hx.ge.trans a)
  have dim : Algebra.trdeg AlgebraicClosureCarrier (subringInProof_4 M AlgebraicClosureCarrier ⧸ colLeSpan AlgebraicClosureCarrier x) = (κ + 1 : ℕ) := by rw [hx]; exact D.dim
  have evalIdentity_4 := valuationEqOne_2 hh x0 D.isHomogeneousInProof nd
  obtain ⟨φ, hφ⟩ := h.existsLiftAeval (y := eNNRealIdentity D.F x) (vEqLinearMap (fun i => IsIntegral.of_pow (by omega) (isIntegralAdjoin_16 (evalIdentity_4 i)))
    (fun P hP => (aeval_bind₁ x D.F P).symm.trans (hx.ge (D.maps P (hx.le hP)))) dim)
  obtain ⟨V, v1, v2, v3⟩ := factorialBound (B AlgebraicClosureCarrier x 1) φ.toLinearMap δ
  have st : ∀ n (u : Fin n → L), (∀ j, u j ∈ B AlgebraicClosureCarrier x 1) → (∀ j, φ (u j) ∈ Submodule.span AlgebraicClosureCarrier (Set.range u) ^ δ) → ∀ j, u j ∈ V :=
    fun n u a b j => v3 _ (Submodule.span_le.2 (Set.range_subset_iff.2 a)) ((Submodule.map_span_le _ _ _).2 (Set.forall_mem_range.2 b))
      (Submodule.subset_span ⟨j, rfl⟩)
  have xV := st _ x (fun i => submoduleBound_22 (Submodule.subset_span ⟨i, rfl⟩)) fun i => submoduleIffMvPolynomial_3.2 ⟨_, D.isHomogeneousInProof i, (hφ i).symm⟩
  obtain ⟨r, hr⟩ := h.gen hh hl
  haveI : Module.Finite AlgebraicClosureCarrier (B AlgebraicClosureCarrier x 1) := Module.Finite.iff_fg.2 (hr _).1
  haveI := Submodule.finiteDimensional_of_le v1
  obtain ⟨N, β, q, hq⟩ := fieldIdentity V (fun p hp b hb => val p hp b (v1 hb)) fun b hb b0Impl =>
    let ⟨A, a, c⟩ := cn b (v1 hb); pt b 1 _ A b0Impl a (by omega) (by rw [pow_one, c])
  haveI : Nontrivial V := ⟨⟨⟨_, xV l⟩, 0, fun e => hl (congrArg Subtype.val e)⟩⟩
  obtain ⟨N, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Fin.pos_iff_nonempty.2 β.index_nonempty).ne'
  obtain ⟨w, vAddRingChar⟩ : ∃ w : Fin (N + 1) → L, w = fun j => (β j : L) := ⟨_, rfl⟩
  have hComapSubmoduleIdentity : ∀ j, w j ∈ V := fun j => vAddRingChar ▸ (β j).2
  have hw : ∀ j, w j ∈ B AlgebraicClosureCarrier x 1 := fun j => v1 (hComapSubmoduleIdentity j)
  have sp : V ≤ Submodule.span AlgebraicClosureCarrier (Set.range w) := by
    rw [vAddRingChar, show (Set.range fun j => (β j : L)) = V.subtype '' Set.range β from Set.range_comp _ _,
      ← Submodule.map_span, β.span_eq, Submodule.map_subtype_top]
  have li : LinearIndependent AlgebraicClosureCarrier w := vAddRingChar ▸ β.linearIndependent.map' V.subtype (Submodule.ker_subtype _)
  choose g hg eg using fun j => submoduleIffMvPolynomial_3.1 (pow_le_pow_left' sp δ (v2 ⟨w j, hComapSubmoduleIdentity j, rfl⟩))
  replace eg : ∀ j, φ (w j) = eNNRealIdentity g w j := fun j => (eg j).symm
  choose A hA eA using fun j => cn _ (hw j)
  have i1Impl : ∀ i, IsIntegral (Algebra.adjoin AlgebraicClosureCarrier (Set.range w)) (x i) := fun i => isIntegralInProof_32 (Algebra.span_le_adjoin AlgebraicClosureCarrier _ (sp (xV i)))
  have step : ∀ (v : SubmoduleSubringCarrier M) z, colLeSpan AlgebraicClosureCarrier (Sum.elim x w) ≤ colLeSpan AlgebraicClosureCarrier (Sum.elim v z) →
      colLeSpan AlgebraicClosureCarrier (Sum.elim x w) ≤ colLeSpan AlgebraicClosureCarrier (Sum.elim (eNNRealIdentity D.F v) (eNNRealIdentity g z)) := fun v z hvImpl => by
    convert specEqMapRingHom hvImpl φ (Sum.elim (fun i => rename Sum.inl (D.F i)) fun j => rename Sum.inr (g j)) (by
      rintro (i | j) <;> simp [aeval_rename, eNNRealIdentity, hφ, eg]) using 2
    ext (i | j) <;> simp only [Sum.elim_inl, Sum.elim_inr, aeval_rename, eNNRealIdentity, Sum.elim_comp_inl, Sum.elim_comp_inr]
  have scale : ∀ (v : SubmoduleSubringCarrier M) z (c : AlgebraicClosureCarrier), c ≠ 0 → colLeSpan AlgebraicClosureCarrier (Sum.elim x w) ≤ colLeSpan AlgebraicClosureCarrier (Sum.elim v z) →
      colLeSpan AlgebraicClosureCarrier (Sum.elim x w) ≤ colLeSpan AlgebraicClosureCarrier (Sum.elim (c • v) (c ^ 1 • z)) := fun v z c hc hvImpl => by
    obtain ⟨s, s1⟩ := h.evalIff hh hc
    have s2 := fun j => h.powIdentity_70 hh hl s ((map_ne_zero _).2 hc) s1 (hw j)
    convert specEqMapRingHom hvImpl s (fun i => C c * X i) (by rintro (i | j) <;> simp [s1, s2]) using 2
    ext (i | j) <;> simp
  have fin := detLogIff fun j => isIntegralAdjoin_16 (hw j)
  have hψ : ∀ τ : AlgebraicClosureCarrier ≃+* AlgebraicClosureCarrier, ∃ ψ : L →+* L, (∀ P, ψ (aeval x P) = aeval x (MvPolynomial.map τ.toRingHom P)) ∧ (∀ j, ψ (w j) = w j) ∧
      ∃ u : AlgebraicClosureCarrier, ∀ j, g j - u • MvPolynomial.map τ.toRingHom (g j) ∈ colLeSpan AlgebraicClosureCarrier w := fun τ => by
    obtain ⟨ψ, b1Impl⟩ := h.lift ((aeval x : subringInProof_4 M AlgebraicClosureCarrier →ₐ[AlgebraicClosureCarrier] L).toRingHom.comp (MvPolynomial.map τ.toRingHom)) fun P =>
      ⟨fun a => hx.ge (by
        have := overSpec ok (by omega) τ.symm (P := MvPolynomial.map τ.toRingHom P) (hx.le a)
        rwa [MvPolynomial.map_map, show τ.symm.toRingHom.comp τ.toRingHom = RingHom.id _ from RingHom.ext τ.symm_apply_apply,
          MvPolynomial.map_id] at this), fun a => hx.ge (overSpec ok (by omega) τ (hx.le a))⟩
    replace b1Impl : ∀ P, ψ (aeval x P) = aeval x (MvPolynomial.map τ.toRingHom P) := b1Impl
    have b3Impl : ∀ c, ψ (algebraMap AlgebraicClosureCarrier L c) = algebraMap AlgebraicClosureCarrier L (τ.toRingHom c) := fun c => by simpa using b1Impl (C c)
    have b4Impl : ∀ i, ψ (x i) = x i := fun i => by simpa using b1Impl (X i)
    obtain ⟨u, hu⟩ := residualByPow h hh hl φ _ ψ b3Impl b4Impl (fun i O hO => by rw [hφ]; exact valuationLeValueGroup_2 O hO x (D.isHomogeneousInProof i))
      (by rw [funext hφ]; exact evalIdentity_4) fun i i' => by
        have c2 := hx.ge (den ok ((((D.isHomogeneousInProof i).map τ.toRingHom).mul (D.isHomogeneousInProof i')).sub (((D.isHomogeneousInProof i').map τ.toRingHom).mul (D.isHomogeneousInProof i)))
          (by omega) fun p hp => by
            obtain ⟨c, hc⟩ := ok.adjoinLeSubmodule p (D.normLeSingle G.zero_le hp)
            refine mul_left_cancel₀ ((map_ne_zero τ.toRingHom).2 (left_ne_zero_of_smul hc.1)) ?_
            have mulLePow := fx _ hc τ i
            have valuationIdentity_8 := fx _ hc τ i'
            simp only [map_sub, map_mul, ← heightConjectureIffRoot τ.toRingHom τ.toRingHom (fun _ => rfl) (fx p hp τ), eNNRealIdentity, Pi.smul_apply,
              smul_eq_mul] at mulLePow valuationIdentity_8 ⊢
            linear_combination aeval p (D.F i') * mulLePow - aeval p (D.F i) * valuationIdentity_8)
        rw [aevalIff_15, map_sub, map_mul, map_mul, ← b1Impl, ← b1Impl, sub_eq_zero] at c2
        rw [hφ, hφ]
        exact c2
    have a2 := st _ (fun j => ψ (w j)) (fun j => by
      have := valuationBoundComapMem ψ (fun c => ⟨_, b3Impl c⟩) x0 (hw j)
      rwa [funext b4Impl] at this) fun j => by
        rw [hu _ (hw j), eg]
        exact Submodule.smul_mem _ _ (submoduleIffMvPolynomial_3.2 ⟨_, (hg j).map _, (heightConjectureIffRoot _ ψ b3Impl (fun _ => rfl) _).symm⟩)
    have b2Impl : ∀ j, ψ (w j) = w j := fun j => by
      subst vAddRingChar
      refine congrArg Subtype.val (β.ext_elem (x := ⟨_, a2 j⟩) (y := β j) fun i => ?_)
      refine (cIdentity_14 (hY _ (hq i).1.1) ((hq i).2 ⟨_, a2 j⟩) (aevalIdentity_11 _ ψ b1Impl (fx _ (hq i).1.1 τ) ((hq i).2 (β j)))).trans ?_
      rw [β.repr_self, Finsupp.single_apply]
      split_ifs <;> simp
    refine ⟨ψ, b1Impl, b2Impl, u, fun j => ?_⟩
    have := hu _ (hw j)
    rw [b2Impl, eg] at this
    rw [aevalIff_15, map_sub, map_smul, ← heightConjectureIffRoot _ ψ b3Impl b2Impl, sub_eq_zero]
    exact this
  have hw' := isAlgClosedExistsPowNatEq_2 h hh hl (r := 0) hw
  have mp : ∀ P ∈ colLeSpan AlgebraicClosureCarrier w, bind₁ g P ∈ colLeSpan AlgebraicClosureCarrier w := fun P hP => by
    rw [aevalIff_15, aeval_bind₁, show (fun i => aeval w (g i)) = fun i => φ (w i) from (funext eg).symm, ← comp_aeval_apply,
      aevalIff_15.1 hP, map_zero]
  have aEqZero_2 : ∀ z : SubmoduleSubringCarrier N, colLeSpan AlgebraicClosureCarrier w ≤ colLeSpan AlgebraicClosureCarrier z → eNNRealIdentity g z = 0 → z = 0 := fun z hz h0 => by
    obtain ⟨u, u1, rfl⟩ := vIdentity_19 (Sum.elim x w) Sum.inr (by
      rintro (i | j)
      exacts [i1Impl i, isIntegralInProof_32 (Algebra.subset_adjoin ⟨j, rfl⟩)]) z hz
    rw [← Sum.elim_comp_inl_inr u] at u1
    have a1 := step _ _ u1
    have a2 : u ∘ Sum.inl = 0 := nd _ (fun P hP => by
      have := aevalIff_15.1 (u1 (x := rename Sum.inl P) (aevalIff_15.2 (by rw [aeval_rename]; exact hP)))
      rwa [aeval_rename] at this) (funext fun i => by
        obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun AlgebraicClosureCarrier).1 (sp (xV i))
        have := aevalIff_15.1 (a1 (x := ∑ j, c j • X (.inr j) - X (.inl i)) (aevalIff_15.2 (by
          simp [-Fintype.sum_sum_type, hc])))
        simpa [-Fintype.sum_sum_type, h0] using this)
    by_contra a3
    refine ((Set.finite_singleton (0 : AlgebraicClosureCarrier)).infinite_compl.image (smul_left_injective AlgebraicClosureCarrier a3).injOn) ((fin 0).subset ?_)
    rintro _ ⟨c, hc, rfl⟩
    have := scale _ _ c hc u1
    rwa [a2, smul_zero, pow_one] at this
  have toNNRealSubmodule : N + 1 ≤ T 23 k := by
    have := finrankLeNcard (x := x) hA (by
      rw [← funext eA]
      exact li.map' (LinearMap.mulLeft AlgebraicClosureCarrier _) (LinearMap.ker_eq_bot.2 (mul_right_injective₀ d0)))
    rw [Fintype.card_fin, Fintype.card_fin] at this
    exact this.trans (cMFieldProperties 3 20 ((Le.subInProof_2 (cardLeMinpoly 20)).pow ((Le.subInProof_2 he).add Le.ackBound)))
  refine ⟨N, ⟨two, D.pos, colLeSpan AlgebraicClosureCarrier w, RingHom.ker_isPrime _, hw', (le_antisymm (trdegBound_2 fun j => isIntegralAdjoin_16 (hw j)) (trdegBound_2 i1Impl)).trans dim,
    g, hg, mp, aEqZero_2⟩, ⟨cMFieldProperties 1 23 ((Le.subInProof_2 (Nat.le_of_succ_le toNNRealSubmodule)).add (Le.subInProof_2 (cardLeMinpoly 23))), fun z hz => ?_, fun z hz => ?_,
    fun H ⟨H0, d, ld, hH⟩ => ?_⟩, fun P hP h1 => ?_, fun L' _ _ y φ' W hy ty hφ' w1Impl w2Impl a ha => ?_⟩
  · obtain ⟨I, f⟩ := fkImpl (R := T 23 k) (cardLeMinpoly 23) (fun _ m => m.2.trans (xBound_2 _ _)) (top ok hx) (fun j => (hA j).totalDegree_le.trans
      (cMFieldProperties 1 20 ((Le.subInProof_2 he).add Le.ackBound))) ((Fintype.card_fin _).trans_le (cardLeMinpoly 23)) ((Fintype.card_fin _).trans_le toNNRealSubmodule)
    have u1 := aevalIdentity_33 hw' (fun _ _ h _ => h) (aeval x Δ)
    have primrecGtUnpair := aevalIdentity_33 (isAlgClosedExistsPowNatEq_2 h hh hl (w := fun j => aeval x (A j)) fun j O hO => valuationLeValueGroup_2 O hO x (hA j))
      (fun _ _ h _ => h) (aeval x Δ)⁻¹
    rw [funext eA] at u1
    rw [show (fun i => (aeval x Δ)⁻¹ * aeval x (A i)) = w from funext fun j => by rw [← eA, inv_mul_cancel_left₀ d0]] at primrecGtUnpair
    exact u1.trans (cut AlgebraicClosureCarrier L _ _ _ _ _ f AlgebraicClosureCarrier z fun P m d => hz P (primrecGtUnpair m) (d.trans (boxInProof (addBound_16 (addBound_16 le_rfl)))))
  · have a0 : eNNRealIdentity g z ≠ 0 := fun h => hz.1 (aEqZero_2 z hz.2.1 h)
    obtain ⟨i, hi⟩ := Function.ne_iff.1 a0
    replace hi : aeval z (g i) ≠ 0 := hi
    refine ⟨_, smul_ne_zero (inv_ne_zero hi) a0, aevalIdentity_33 hw' (fun _ P m _ => (aeval_bind₁ z g P).symm.trans (hz.2.1 (mp P m))) _,
      fun j => rangeIff_3.2 fun τ => ?_, submoduleInProof_25.aevalIff⟩
    obtain ⟨-, -, -, u, t⟩ := hψ τ
    replace t : ∀ j, aeval z (g j) = u * τ.toRingHom (aeval z (g j)) := fun j => by
      have := aevalIff_15.1 (hz.2.1 (t j))
      rwa [map_sub, map_smul, ← heightConjectureIffRoot τ.toRingHom τ.toRingHom (fun _ => rfl) fun i => rangeIff_3.1 (hz.2.2.1 i) τ, sub_eq_zero] at this
    show τ.toRingHom ((aeval z (g i))⁻¹ * aeval z (g j)) = (aeval z (g i))⁻¹ * aeval z (g j)
    rw [inv_mul_eq_div, map_div₀, div_eq_div_iff ((map_ne_zero _).2 hi) hi]
    linear_combination τ.toRingHom (aeval z (g j)) * t i - τ.toRingHom (aeval z (g i)) * t j
  · have hX := hH.mul (isHomogeneous_X AlgebraicClosureCarrier 0)
    obtain ⟨τ, _, c, -, fb⟩ := ProjectivizationRepTheory.ringHomBound (colLeSpan AlgebraicClosureCarrier (Sum.elim x w)) one_ne_zero scale (fin 0)
    obtain ⟨C, hC⟩ := SmallPointsDescent.G.hlowImpl (isAlgClosedExistsPowNatEq_2 h hh hl (r := 0) (w := Sum.elim x w) (Sum.rec (fun i O _ => (mvPolynomialMatrix.valuationBound_41 O x i).trans_eq
      (pow_one _).symm) hw)) Sum.inl fun u m z => by
        rw [← Sum.elim_comp_inl_inr u] at m
        refine funext (Sum.rec (congrFun z) fun j => (map_eq_zero (⊤ : ValuationSubring AlgebraicClosureCarrier).valuation).1 (le_zero_iff.1
          ((fb _ _ m ⊤ j).trans ((pow_one _).trans_le (Finset.sup_le fun p _ => ?_)))))
        rw [z, Pi.zero_apply, mul_zero, map_zero]
    obtain ⟨p, hp, a2⟩ := pt (aeval w (H * X 0)) (d + 1) _ (bind₁ A (H * X 0))
      (by rw [map_mul, aeval_X]; exact mul_ne_zero H0 (li.ne_zero 0)) (hX.aeval A hA) (n2Impl d ld)
      (by rw [aeval_bind₁, ← funext eA, mvPolynomialIdentity_19 hX])
    choose z a1 using fun j => val p hp _ (hw j)
    have a4Impl := a2 _ (mvPolynomialIdentity_35 a1 _)
    rw [map_mul, aeval_X, mul_ne_zero_iff] at a4Impl
    refine ⟨z, ⟨Function.ne_iff.2 ⟨0, a4Impl.2⟩, aevalNeZero_15 (hY p hp.1) a1, fun j => rangeIff_3.2 fun τ => ?_, (hp.1.2.2.2.mono ((cardLeMinpoly 60).trans hG)).map step
      (fun v z m => (ModelEmbZetaZetaData.affineHeightBound (Sum.elim v z) Sum.inr).trans (hC _ m)) (aevalNeZero_15 (hY p hp.1) (by rintro (i | j); exacts [castInProof_7 i, a1 j]))⟩, a4Impl.1⟩
    obtain ⟨ψ, b1Impl, b2Impl, -⟩ := hψ τ
    exact cIdentity_14 (hY p hp.1) (b2Impl j ▸ aevalIdentity_11 _ ψ b1Impl (fx p hp.1 τ) (a1 j)) (a1 j)
  · obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun AlgebraicClosureCarrier).1 (homogeneousSubmodule_one_eq_span_X.le h1)
    have := Fintype.linearIndependent_iff.1 li c (by simpa [aevalIff_15] using hP)
    simp [this]
  · obtain ⟨ρ, hρ⟩ := (topIffIdeal.2 ty).existsLiftAeval (y := w) hy.symm
    have y0Impl : y ≠ 0 := fun e => li.ne_zero 0 (by rw [← hρ, e]; exact map_zero ρ)
    have cm : ∀ b, ρ (φ' b) = φ (ρ b) := fun b => by
      obtain ⟨P, Q, -, rfl⟩ := topIffIdeal.2 ty b
      have : ∀ i, ρ (φ' (y i)) = φ (ρ (y i)) := fun i => by
        rw [hρ, eg, show φ' (y i) = aeval y (g i) from congrFun hφ' i, comp_aeval_apply, funext hρ]
        rfl
      simp only [map_div₀, comp_aeval_apply, this]
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun AlgebraicClosureCarrier).1 (sp (v3 (W.map ρ.toLinearMap) (by
      rintro _ ⟨b, hb, rfl⟩
      have := valuationBoundComapMem ρ.toRingHom (fun c => ⟨c, ρ.commutes c⟩) y0Impl (s := b) (j := 1) fun O h => (w1Impl b hb O h).trans_eq (pow_one _).symm
      rw [show (fun i => ρ.toRingHom (y i)) = w from funext hρ] at this
      exact mulBoundInProof_91 hw this) (by
      rintro _ ⟨_, ⟨b, hb, rfl⟩, rfl⟩
      rw [← Submodule.map_pow]
      exact ⟨φ' b, w2Impl ⟨b, hb, rfl⟩, cm b⟩) ⟨a, ha, rfl⟩))
    exact (Submodule.mem_span_range_iff_exists_fun AlgebraicClosureCarrier).2 ⟨c, ρ.toRingHom.injective (by
      show ρ _ = ρ a
      simpa [hρ] using hc)⟩
end SmallPointsDescent.HomogeneousSubmoduleOneEqSpanTheory
