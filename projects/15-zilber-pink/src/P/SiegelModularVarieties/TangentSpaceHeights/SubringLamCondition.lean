import P.SiegelModularVarieties.AnalyticZeroLoci.Bound

set_option autoImplicit false
noncomputable section
namespace PureShimura.Z.IsPrimeMvPolynomialCondition
open Matrix MvPolynomial Function Filter Topology
open SiegelModularVarieties.F (AlgebraicNumbersImpl idealMvPolynomial_5)
variable {K : Type} [Field K] [CharZero K] {s : ℕ} {δ : Fin s → Derivation ℚ K K} {L L₀ : Set K} {w : Fin s → K} {n : ℕ}

lemma totalDegreeEqAeval_2 {q : K} (h : AlgebraicIndependent ℚ w) (d : ¬ AlgebraicIndependent ℚ fun o : Option (Fin s) => o.elim q w) :
    ∃ Q : MvPolynomial (Option (Fin s)) ℚ, aeval (fun o : Option _ => o.elim q w) Q = 0 ∧
      aeval (fun o : Option _ => o.elim q w) (pderiv none Q) ≠ 0 := by
  have e : ∀ i : (Finset.univ.erase none : Finset (Option (Fin s))), ∃ a, i.1 = some a := fun i =>
    Option.ne_none_iff_exists'.1 (Finset.ne_of_mem_erase i.2)
  choose g hg using e
  obtain ⟨G, -, b⟩ := OptimalSubvarieties.K.varsEqAeval (k := ℚ) (x := fun o : Option (Fin s) => o.elim q w) (I := Finset.univ.erase none) (j := none)
    (by convert h.comp g fun a b c => Subtype.ext (by rw [hg, hg, c]) using 2 with i; rw [hg]; rfl) (by simp)
    fun c => d (c.comp (fun o => ⟨o, by simp⟩) fun a b c => congrArg Subtype.val c)
  exact ⟨G, b⟩
lemma monicEqZero_22 {σ : Type} {a : σ → K} {z : K} (h : IsIntegral (Algebra.adjoin ℚ (Set.range a)) z) :
    ∃ Q : Polynomial (MvPolynomial σ ℚ), Q.Monic ∧ Q.eval₂ (aeval a : _ →ₐ[ℚ] K) z = 0 := by
  rw [Algebra.adjoin_range_eq_range_aeval] at h
  obtain ⟨P, m, e⟩ := h
  obtain ⟨Q, rfl, -, m'⟩ := Polynomial.lifts_and_natDegree_eq_and_monic (f := ((aeval a).rangeRestrict : _ →ₐ[ℚ] _).toRingHom)
    (Polynomial.map_surjective _ (aeval a).rangeRestrict_surjective P) m
  rw [Polynomial.eval₂_map] at e
  exact ⟨Q, m', e⟩
variable (δ L₀ n) in
structure SubringLamCondition (R : Set K) (x x₁ : Fin s → K) : Prop where
  sg : ∀ q ∈ Ls δ L₀ n, q ∉ R → q⁻¹ ∈ R
  m : ∀ a, x a ∈ Ls δ L₀ n ∧ x₁ a ∈ L₀ ∧ x₁ a ∈ R
  valuationBound : ∀ x' : Fin s → K, (∀ a, x' a ∈ Ls δ L₀ n ∧ x' a ∈ R) → rangeNatDegree_2 δ x' / rangeNatDegree_2 δ x ∈ R
lemma polynomialEqEval (j : K →+* ℂ) {y : L → ℂ} (h : y ∈ Yv fun a : L => j a) : Pt y := fun P e =>
  aevalEqZero_21 h P ((OptimalSubvarieties.ThetaGaloisOrbits.polynomialIdentity_3 j.toRatAlgHom _ P).trans (by rw [e, map_zero]))
lemma polynomialIdentityToRatAlgHomGt (j : K →+* ℂ) {a : K} (m : a ∈ subringPadicAlgCl L) : ev (fun a : L => j a) a = j a :=
  (OptimalSubvarieties.ThetaGaloisOrbits.polynomialIdentity_3 j.toRatAlgHom _ _).trans (congrArg j (aevalEqA_2 m))
lemma aevalIdentity_11 (y : L → ℂ) (a : K) : eval y (MvPolynomial.map (algebraMap ℚ ℂ) (mNePolynomial L a)) = ev y a := eval_map _ _ _

variable [Fintype L] {κ ι : Type} [Fintype κ] [Fintype ι] (j : K →+* ℂ) (π : κ → L) {I : Fin s → κ} {J : ι → κ}
lemma morGtBound (sec : ValuationConditionSubCondition) (S : mvPolynomialInProof_2 δ L₀ fun a => π (I a)) {m i e k : ℕ} (hL : Ls δ L₀ (k * i + 1) ⊆ L) (p0 : ∀ c, (π c).1 ∈ L₀)
    (bas : MvPolynomialMemEvalIsPrimeData (fun a : L => j a) (π ∘ I)) {h : MvPolynomial κ ℂ} {Ξ : (CsImpl s → κ → ℂ) → CsImpl s → ℂ} {C : ℝ} {η : κ → ℂ}
    (hη : η = (fun a : L => j a) ∘ π) (h0 : eval η h ≠ 0)
    (H : ∀ β w, mvPowerSeries_2 η I β w → eval (β w) h ≠ 0 → (∀ β', β =ᶠ[𝓝 w] β' → Ξ β' w = Ξ β w) ∧ AnalyticAt ℂ (Ξ β) w ∧
      ∀ A (x : ℝ), AnalyticAt ℂ A w → 1 ≤ x → (∀ j, ‖β w j‖ ≤ 1 → FrameValuationCondition A i (fun w => β w j) w x) →
        ∀ c, ‖(of (A w)).det ^ m * Ξ β w * β w (J c)‖ ≤ C * x ^ e)
    (H0 : ∀ β, mvPowerSeries_2 η I β (η ∘ I) → β (η ∘ I) = η → Ξ β (η ∘ I) ≠ 0) :
    ∃ (g : MvPolynomial L ℂ) (f : (L → ℂ) → ℂ), eval (fun a : L => j a) g ≠ 0 ∧
      (∀ b ∉ idealMvPolynomial_5 AlgebraicNumbersImpl fun a : L => j a, ∃ y ∈ Yv fun a : L => j a, eval y b ≠ 0 ∧ f y ≠ 0) ∧
      ∀ y ∈ Yv fun a : L => j a, eval y g ≠ 0 → (∃ F, AnalyticAt ℂ F y ∧ ∀ᶠ y' in 𝓝 y, y' ∈ Yv (fun a : L => j a) → f y' = F y') ∧
        ∃ x, Top δ L₀ (morGt y) (k * i) x ∧ ∀ c (x₁ : Fin s → K) (B : ℝ), 1 ≤ B → (∀ a, x₁ a ∈ L₀ ∧ morGt y (x₁ a) ≤ B) →
          ‖f y‖ * morGt y (π (J c)) ^ k * morGt y (rangeNatDegree_2 δ x₁) ^ (3 ^ i * e) ≤
            |C| ^ k * B ^ (2 * s * (3 ^ i * e)) * morGt y (rangeNatDegree_2 δ x) ^ (m * k + 3 ^ i * e) := by
  subst hη
  obtain ⟨g, g0Impl, hg⟩ := sec s L _ _ bas
  choose! β b1Impl b2Impl b3Impl using hg
  have b0Impl : ∀ y ∈ Yv fun a : L => j a, eval y g ≠ 0 → β y (y ∘ π ∘ I) = y := fun y a b => ((b2Impl y a b).self_of_nhds a).symm
  have sp : ∀ q : L, ∃ Q : MvPolynomial (Option (Fin s)) ℚ, aeval (fun o : Option _ => o.elim q.1 fun a => (π (I a)).1) Q = 0 ∧
      aeval (fun o : Option _ => o.elim q.1 fun a => (π (I a)).1) (pderiv none Q) ≠ 0 := fun q =>
    totalDegreeEqAeval_2 (bas.1.of_comp j.toRatAlgHom) fun c => (AlgebraicIndependent.option_iff.1 (by
      convert c.map' (f := j.toRatAlgHom) j.injective using 2 with o; cases o <;> rfl)).2 (bas.2 q)
  choose Q q1Impl q2Impl using sp
  have q3Impl := fun q : L => aevalMembership_13 (L := L) (u := fun o : Option _ => o.elim q.1 fun a => (π (I a)).1)
    (Option.rec (rangeIffCoeff q.2) fun a => rangeIffCoeff (π (I a)).2) (pderiv none (Q q))
  have spanBoundSubmodule : ∀ y : L → ℂ, AnalyticAt ℂ (fun y : L → ℂ => y ∘ π ∘ I) y := fun y =>
    analyticAt_pi_iff.2 fun a => analyticAt_pi_iff.1 analyticAt_id _
  have ce : ∀ (P : MvPolynomial L ℂ) y, eval y P ≠ 0 → ∀ᶠ y' in 𝓝 y, eval y' P ≠ 0 := fun P y =>
    (continuous_eval P).continuousAt.eventually_ne
  have loc : ∀ y ∈ Yv fun a : L => j a, eval y g ≠ 0 → eval y (rename π h) ≠ 0 → ∀ᶠ y' in 𝓝 y, y' ∈ Yv (fun a : L => j a) →
      Ξ (fun z => β y' z ∘ π) (y' ∘ π ∘ I) = Ξ (fun z => β y z ∘ π) (y' ∘ π ∘ I) := fun y a b c => by
    filter_upwards [ce _ y b, ce _ y c, b2Impl y a b, (spanBoundSubmodule y).continuousAt.eventually (b1Impl y a b).ev] with y' b' c' d1 d2 a'
    rw [eval_rename] at c'
    exact (H _ _ (d2.comp π) (by rwa [← d1 a'])).1 _ ((d2.toPIdentity (by rw [← d1 a']; exact b2Impl y' a' b')).fun_comp (· ∘ π))
  refine ⟨g * rename π h * ∏ q, MvPolynomial.map (algebraMap ℚ ℂ) (mNePolynomial L (aeval (fun o : Option _ => o.elim q.1 fun a => (π (I a)).1)
    (pderiv none (Q q)))), fun y => Ξ (fun z => β y z ∘ π) (y ∘ π ∘ I) ^ k, ?_, fun b hb => ?_, fun y hy g1 => ?_⟩
  · simp only [map_mul, map_prod, aevalIdentity_11, eval_rename, polynomialIdentityToRatAlgHomGt j (q3Impl _)]
    exact mul_ne_zero (mul_ne_zero g0Impl h0) (Finset.prod_ne_zero_iff.2 fun q _ => (map_ne_zero j).2 (q2Impl q))
  · have s1 := b1Impl _ artinLSeriesLocalResolutionDataEq g0Impl
    have e0 := b0Impl _ artinLSeriesLocalResolutionDataEq g0Impl
    have t := s1.1.continuousAt.tendsto
    rw [e0] at t
    obtain ⟨z, z1Impl, z2Impl, powMemAddSubmonoid, finCasesExacts⟩ := ((not_eventually.1 fun c => hb (b3Impl _ artinLSeriesLocalResolutionDataEq g0Impl b c)).and_eventually (s1.2.and
      ((t.eventually (loc _ artinLSeriesLocalResolutionDataEq g0Impl (by rwa [eval_rename]))).and ((H _ _ (s1.comp π) (by rwa [e0])).2.1.continuousAt.eventually_ne
        (H0 _ (s1.comp π) (congrArg (· ∘ π) e0)))))).exists
    refine ⟨_, z2Impl.1, z1Impl, pow_ne_zero _ ?_⟩
    rwa [powMemAddSubmonoid z2Impl.1, z2Impl.2]
  simp only [map_mul, map_prod, aevalIdentity_11, mul_ne_zero_iff, Finset.prod_ne_zero_iff] at g1
  obtain ⟨⟨g1, g2⟩, continuousLinearMapInProof⟩ := g1
  have s1 := b1Impl y hy g1
  have e0 := b0Impl y hy g1
  obtain ⟨-, analyticAtGtPolynomial, valuationLePow⟩ := H _ _ (s1.comp π) (by rwa [e0, ← eval_rename])
  refine ⟨⟨fun y' => Ξ (fun z => β y z ∘ π) (y' ∘ π ∘ I) ^ k, (analyticAtGtPolynomial.comp_of_eq (spanBoundSubmodule y) rfl).pow k,
    (loc y hy g1 g2).mono fun y' a b => congrArg (· ^ k) (a b)⟩, ?_⟩
  have G : TwoFamGenSymData δ L₀ (β y) (y ∘ π ∘ I) (k * i) := by
    have subgroupInProof_2 : ∀ a, ev y a ≠ 0 → ∀ᶠ z in 𝓝 (y ∘ π ∘ I), ev (β y z) a ≠ 0 := fun a n =>
      (analyticAtGtEval s1.1 a).continuousAt.eventually_ne (show ev (β y (y ∘ π ∘ I)) a ≠ 0 by rw [e0]; exact n)
    filter_upwards [s1.ev, eventually_all.2 fun q => subgroupInProof_2 _ (continuousLinearMapInProof q (Finset.mem_univ q))] with z a b
    exact ⟨a.1, polynomialEqEval j a.2.self_of_nhds.1, fun q hq => S.aevalEqPolynomial hL a.1 (a.2.mono fun z c => ⟨polynomialEqEval j c.1, fun a =>
      ((polynomialEqEval j c.1).val (π (I a))).trans (congrFun c.2 a)⟩) hq (q1Impl ⟨q, hL (.inl hq)⟩) (b ⟨q, hL (.inl hq)⟩)⟩
  have V := (polynomialEqEval j hy).polynomialMvPolynomial_3 (NormedField.toAbsoluteValue ℂ)
  obtain ⟨x, t⟩ := S.top V fun a c => rangeIffCoeff (hL c)
  obtain ⟨x₀, t₀⟩ := S.top V (n := 0) fun a c => rangeIffCoeff (hL (mono (by omega) c))
  refine ⟨x, t, fun c x₁ B B1Impl hB => ?_⟩
  have b := S.bound hL G (T := ‖Ξ (fun z => β y z ∘ π) (y ∘ π ∘ I)‖ * morGt y (π (J c))) (m := m) (i := i) (e := e)
    (mul_nonneg (norm_nonneg _) (V.nn _)) (abs_nonneg C) (fun A x a x1 finValuation => by
      have := valuationLePow A x a x1 (fun c c1 => (finValuation _ (p0 c) ((congrArg norm (G.self_of_nhds.2.1.val (π c))).trans_le c1)).congr
        (G.mono fun z d => d.2.1.val _)) c
      rw [norm_mul, norm_mul, norm_pow, mul_assoc, e0, Function.comp_apply, ← (polynomialEqEval j hy).val] at this
      exact this.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))) (x₀ := x₀) (x' := x) (by rw [e0]; exact t₀)
    (by rw [e0]; exact t) k le_rfl x (by rw [e0]; exact t)
  rw [e0] at b
  have d := pow_le_pow_left₀ (V.nn _) ((t₀.2 x₁ fun a => (hB a).1).trans (mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀
    (g := fun _ => B ^ 2) (fun a _ => by positivity) fun a _ => pow_le_pow_left₀ (by positivity) (max_le B1Impl (hB a).2) 2) (V.nn _))) (3 ^ i * e)
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow, ← pow_mul, ← pow_mul, ← mul_assoc] at d
  rw [norm_pow, ← mul_pow]
  refine (mul_le_mul_of_nonneg_left d (pow_nonneg (mul_nonneg (norm_nonneg _) (V.nn _)) k)).trans ?_
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right b (by positivity)).trans_eq (by ring)

lemma evalEqZero_7 (p1 : SiegelModularVarieties.F.colIdentityMemValuationSubring) (aevalMemSubmodule : IdealMvPolynomialCondition_28) (ib : IdealMvPolynomialCondition_7) (morSubalgebraEndGt : IntermediateFieldIsAlgClosed) (S : mvPolynomialInProof_2 δ L₀ w) (hL : Ls δ L₀ (n + 1) ⊆ L) (u : ι → L) {c₀ : ι}
    (u0 : (u c₀).1 = 1) {g : MvPolynomial L ℂ} {f : (L → ℂ) → ℂ} {C : ℝ} {k e e' a : ℕ} (C0 : 0 ≤ C) (g0Impl : eval (fun a : L => j a) g ≠ 0)
    (nz : ∀ b ∉ idealMvPolynomial_5 AlgebraicNumbersImpl fun a : L => j a, ∃ y ∈ Yv fun a : L => j a, eval y b ≠ 0 ∧ f y ≠ 0)
    (H : ∀ y ∈ Yv fun a : L => j a, eval y g ≠ 0 → (∃ F, AnalyticAt ℂ F y ∧ ∀ᶠ y' in 𝓝 y, y' ∈ Yv (fun a : L => j a) → f y' = F y') ∧
      ∃ x, Top δ L₀ (morGt y) n x ∧ ∀ c (x₁ : Fin s → K) (B : ℝ), 1 ≤ B → (∀ a, x₁ a ∈ L₀ ∧ morGt y (x₁ a) ≤ B) →
        ‖f y‖ * morGt y (u c) ^ k * morGt y (rangeNatDegree_2 δ x₁) ^ e ≤ C * B ^ e' * morGt y (rangeNatDegree_2 δ x) ^ a) :
    ∃ (z : K) (r : ℕ), z ≠ 0 ∧ 0 < r ∧ ∀ (R : Set L) (x x₁ : Fin s → L) c, SubringLamCondition δ L₀ n (Subtype.val '' R) (x ·) (x₁ ·) →
      ∃ Q : Polynomial (MvPolynomial R ℚ), Q.Monic ∧ Q.eval₂ (aeval fun r : R => r.1.1 : _ →ₐ[ℚ] K)
        (z * (u c ^ k * rangeNatDegree_2 δ (x₁ ·) ^ e * (rangeNatDegree_2 δ (x ·))⁻¹ ^ a) ^ r) = 0 := by
  classical
  have pr := (p1 L AlgebraicNumbersImpl fun a => j a).1 (IsAlgClosure.isAlgClosed ℚ (K := algebraicClosure ℚ ℂ))
  have r1 : ∀ q ∈ Ls δ L₀ (n + 1), q ∈ subringPadicAlgCl L := fun q c => rangeIffCoeff (hL c)
  have le : ∀ y ∈ Yv fun a : L => j a, ∀ q ∈ L, morGt y q ≤ 1 + ‖y‖ := fun y hy q hq =>
    (congrArg norm ((polynomialEqEval j hy).val ⟨q, hq⟩)).trans_le ((norm_le_pi_norm y _).trans (le_add_of_nonneg_left zero_le_one))
  obtain ⟨A, b, b0Impl, hb⟩ := aevalMemSubmodule L _ g f (e' + a) C pr (pNotMemAlgebraicNumbers artinLSeriesLocalResolutionDataEq g0Impl) fun y hy g1 => ⟨by
    obtain ⟨x, t, valuationLePow⟩ := (H y hy g1).2
    have V := (polynomialEqEval j hy).polynomialMvPolynomial_3 (NormedField.toAbsoluteValue ℂ)
    have := valuationLePow c₀ w _ (le_add_of_nonneg_right (norm_nonneg y)) fun a => ⟨S.mem a, le y hy _ (hL (S.mem' _ a))⟩
    rw [u0, S.ackMembership, show morGt y 1 = 1 from V.one, one_pow, one_pow, mul_one, mul_one] at this
    rw [pow_add, ← mul_assoc]
    exact this.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (V.nn _) (le y hy _ (hL (S.supportedMembership_3 fun a => (t.1 a).1))) a)
      (by positivity)), (H y hy g1).1⟩
  let τ := {t : Set L × (Fin s → L) × (Fin s → L) × ι // SubringLamCondition δ L₀ n (Subtype.val '' t.1) (t.2.1 ·) (t.2.2.1 ·)}
  let G : τ → K := fun t => u t.1.2.2.2 ^ k * rangeNatDegree_2 δ (t.1.2.2.1 ·) ^ e * (rangeNatDegree_2 δ (t.1.2.1 ·))⁻¹ ^ a
  have m1 := fun t : τ => r1 _ (S.supportedMembership_3 fun a => mono n.zero_le (t.2.m a).2.1)
  have prodEqMul := fun t : τ => S.supportedMembership_3 fun a => (t.2.m a).1
  have maxLeMaxRightMap := fun t : τ => r1 _ (S.inv' _ _ (prodEqMul t))
  have modelInProof := fun t : τ => mul_mem (pow_mem (rangeIffCoeff (u t.1.2.2.2).2) k) (pow_mem (m1 t) e)
  obtain ⟨z, z1Impl, z0, r, tendstoGtAtTop, hz⟩ := morSubalgebraEndGt L τ (fun a => j a) A b (fun t => mNePolynomial L (G t)) (fun t => t.1.1) (by
    obtain ⟨y, hy, b1Impl, f1⟩ := nz b b0Impl
    exact pNotMemAlgebraicNumbers hy fun c => f1 (by rw [(hb y hy b1Impl).2, c, zero_div])) b0Impl fun t => by
      obtain ⟨Q, q1Impl, q2Impl⟩ := ib L _ (A * MvPolynomial.map (algebraMap ℚ ℂ) (mNePolynomial L (G t))) b t.1.1 pr b0Impl fun B =>
        ⟨C * max 1 B ^ e' * max 1 B ^ a, fun y hy b1Impl hB => by
          obtain ⟨x, matrixAddBoundGt, valuationLePow⟩ := (H y hy (hb y hy b1Impl).1).2
          have V := (polynomialEqEval j hy).polynomialMvPolynomial_3 (NormedField.toAbsoluteValue ℂ)
          have hB' : ∀ q ∈ Subtype.val '' t.1.1, morGt y q ≤ max 1 B := by
            rintro _ ⟨q, hq, rfl⟩
            exact (congrArg norm ((polynomialEqEval j hy).val q)).trans_le ((hB q hq).trans (le_max_right _ _))
          obtain ⟨f1, f2⟩ := S.prodIdentity_23 V r1 (fun a => x a ∉ Subtype.val '' t.1.1) fun a => (matrixAddBoundGt.1 a).1
          have f3Impl := hB' _ (t.2.valuationBound _ fun a => ⟨f1 a, by split_ifs with c; exacts [c, t.2.sg _ (matrixAddBoundGt.1 a).1 c]⟩)
          rw [div_eq_mul_inv, show morGt y _ = _ from V.mul _ (r1 _ (S.supportedMembership_3 f1)) _ (maxLeMaxRightMap t)] at f3Impl
          have f4 := (mul_le_mul_of_nonneg_right (f2.trans_le (mul_le_of_le_one_left (V.nn _) (Finset.prod_le_one₀
            (fun a _ => by split_ifs <;> positivity) fun a _ => by
              split_ifs; exacts [le_rfl, pow_le_one₀ (V.nn _) (matrixAddBoundGt.1 a).2]))) (V.nn _)).trans f3Impl
          rw [map_mul, aevalIdentity_11, mul_div_right_comm, ← (hb y hy b1Impl).2, norm_mul, show ‖ev y (G t)‖ = _ from
            V.mul _ (modelInProof t) _ (pow_mem (maxLeMaxRightMap t) a), V.mul _ (pow_mem (rangeIffCoeff (u _).2) k) _ (pow_mem (m1 t) e), V.pow (rangeIffCoeff (u _).2),
            V.pow (m1 t), V.pow (maxLeMaxRightMap t), ← mul_assoc, ← mul_assoc]
          refine (mul_le_mul_of_nonneg_right (valuationLePow _ _ _ (le_max_left 1 B) fun a => ⟨(t.2.m a).2.1, hB' _ (t.2.m a).2.2⟩)
            (pow_nonneg (V.nn _) a)).trans ?_
          rw [mul_assoc, ← mul_pow]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg (V.nn _) (V.nn _)) f4 a) (by positivity)⟩
      exact ⟨Q, q1Impl, fun y hy b1Impl => by have := q2Impl y hy b1Impl; rwa [map_mul, aevalIdentity_11] at this⟩
  obtain ⟨z, rfl⟩ : z ∈ j.fieldRange := (Subfield.closure_le.2 (by rintro _ ⟨a, rfl⟩; exact ⟨_, rfl⟩)) z1Impl
  refine ⟨z, r, fun c => z0 (by rw [c, map_zero]), tendstoGtAtTop, fun R x x₁ c o => ?_⟩
  have := hz ⟨(R, x, x₁, c), o⟩
  rw [Set.image_eq_range] at this
  obtain ⟨Q, q1Impl, q2Impl⟩ := monicEqZero_22 this
  refine ⟨Q, q1Impl, j.injective ?_⟩
  rw [Polynomial.hom_eval₂, map_zero, map_mul, map_pow, ← q2Impl]
  congr 1
  exacts [RingHom.ext fun P => (OptimalSubvarieties.ThetaGaloisOrbits.polynomialIdentity_3 j.toRatAlgHom _ P).symm,
    congrArg (j z * · ^ r) (polynomialIdentityToRatAlgHomGt j (mul_mem (modelInProof ⟨(R, x, x₁, c), o⟩) (pow_mem (maxLeMaxRightMap ⟨(R, x, x₁, c), o⟩) a))).symm]

end PureShimura.Z.IsPrimeMvPolynomialCondition
