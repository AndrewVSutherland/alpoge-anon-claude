import P.IntegralShimuraModels.AutomorphicGradedModel.SubtypeApplyValuationLeOneIff
import P.IntegralShimuraModels.AutomorphicGradedModel.MatRelIndex

set_option autoImplicit false
noncomputable section
namespace PureShimura.MBImpl
open PureShimura.distLeAdd.T PureShimura.GradedRingModels PureShimura.GradedRingModels.subgroupInProof PureShimura.GradedRingModels.subgroupInProof.AlgebraicNumbersMatrixIntermediate PureShimura.IntegralExpansions MvPolynomial

theorem matrixMembership : FinrankValuationConditionCondition := fun T => ⟨fun _ => gEqZero_2, evalIdentity_198 T, fun s g h => by
  have k : ∀ s : ℂˣ, s.1 ∈ AlgebraicNumbersImpl → ∃ Φ : T.R →ₐ[AlgebraicNumbersImpl] T.R, ∀ x f, T.ev x (Φ f) = T.ev (s • x) f := fun s h =>
    ⟨((Polynomial.aeval (algebraMap AlgebraicNumbersImpl T.R ⟨s, h⟩)).restrictScalars AlgebraicNumbersImpl).comp T.gam, fun x f => by
      simpa [gamIdentity_3] using (Polynomial.eval₂_at_apply (p := T.gam f) (T.ev x : T.R →+* ℂ) (algebraMap AlgebraicNumbersImpl T.R ⟨s, h⟩)).symm⟩
  obtain ⟨Φ, a⟩ := k s h
  obtain ⟨Ψ, b⟩ := k s⁻¹ (by simpa using h)
  exact ⟨(AlgEquiv.ofAlgHom Φ Ψ (AlgHom.ext fun f => fIdentity_2 fun x => by simp [a, b]) (AlgHom.ext fun f => fIdentity_2 fun x => by
    simp [a, b])).trans (T.ρ g⁻¹), fun x f => (smulInvSmulMulIdentityEq _ _ _).trans (by rw [inv_inv]; exact a _ _)⟩⟩
theorem normedFieldEqNorm : cardOnePoint := fun T m V p ⟨hp, K, π, s, _, h⟩ => ⟨h.algebraicIndependentIdentity, fun f => ⟨h.den hp f, h.normedFieldEqNorm, fun i => by
  classical
  by_cases pairIdentity : f = 0
  · exact ⟨1, fun w _ _ => by simp [pairIdentity]⟩
  obtain ⟨P, a, b, c⟩ := m.existsMvPolynomialAeval_2 f
  have isAdicCompleteIdeal_2 := fun n => h.fderivIdentity (c n).1 ((c n).2 (integralClosure (m.A V ⊤) T.R).toSubring fun g r => m.isIntegralInProof_41 r i)
  have top : (⟨_, isAdicCompleteIdeal_2 P.natDegree⟩ : m.A V ⊤) ∉ m.aevalIdentity_2 V ⊤ := fun z => (Ideal.ne_top_iff_one _).1 h.adjoinMembership_2.ne_top
    ((Subtype.ext a.coeff_natDegree : (⟨_, isAdicCompleteIdeal_2 P.natDegree⟩ : m.A V ⊤) = 1) ▸ z)
  have ex : ∃ n, (⟨_, isAdicCompleteIdeal_2 n⟩ : m.A V ⊤) ∉ m.aevalIdentity_2 V ⊤ := ⟨_, top⟩
  obtain ⟨j, j1Impl, j2Impl⟩ : ∃ j, (⟨_, isAdicCompleteIdeal_2 j⟩ : m.A V ⊤) ∉ m.aevalIdentity_2 V ⊤ ∧ ∀ n < j, (⟨_, isAdicCompleteIdeal_2 n⟩ : m.A V ⊤) ∈ m.aevalIdentity_2 V ⊤ :=
    ⟨_, Nat.find_spec ex, fun _ l => not_not.1 (Nat.find_min ex l)⟩
  obtain ⟨k, e⟩ := Nat.exists_eq_add_of_le (not_lt.1 (mt (j2Impl _) top))
  rw [Polynomial.eval_eq_sum_range, e, add_assoc, Finset.sum_range_add, add_eq_zero_iff_eq_neg] at b
  choose N hN using fun n : Fin j => show (⟨_, isAdicCompleteIdeal_2 n⟩ : m.A V ⊤) ∈ (Ideal.span {(p : m.A V ⊤)}).radical by
    rw [Ideal.radical_eq_sInf]
    exact Ideal.mem_sInf.2 fun {q} ⟨l, _⟩ => h.submoduleLeW hp q (l (Ideal.subset_span rfl)) (j2Impl n n.2)
  refine ⟨j * ∑ n, N n, fun w u l => ?_⟩
  have z : 0 < w.valuation (T.ι f) := by simpa [zero_lt_iff] using pairIdentity
  have le := fun a => (w.valuation_le_one_iff _).2 (u a).1
  have u1 : w.valuation (T.ι (P.coeff (j + 0) * f ^ (j + 0))) = w.valuation (T.ι f) ^ j := by
    rw [add_zero, map_mul, map_mul, u.mvPolynomialIdentity j1Impl, one_mul, map_pow, map_pow]
  have e2 := congrArg (fun y => w.valuation (T.ι y)) b
  simp only [map_neg, Valuation.map_neg, map_sum] at e2
  rw [Valuation.map_sum_eq_of_lt _ (Finset.mem_range.2 k.succ_pos) fun n r => by
    rw [u1, map_mul, map_mul, map_pow, map_pow]
    exact (mul_le_of_le_one_left' (le ⟨_, isAdicCompleteIdeal_2 _⟩)).trans_lt (pow_lt_pow_right_of_lt_one₀ z l (by simp at r; omega)), u1] at e2
  by_contra! q
  refine (Valuation.map_sum_lt _ (pow_pos z j).ne' fun n r => lt_of_pow_lt_pow_left₀ (∑ n, N n) zero_le ?_).ne e2
  obtain ⟨d, t⟩ := Ideal.mem_span_singleton.1 (hN ⟨n, Finset.mem_range.1 r⟩)
  replace t : P.coeff n ^ _ = p * d.1 := congrArg Subtype.val t
  rw [← pow_mul, map_mul, map_mul, map_pow, map_pow]
  refine ((pow_le_pow_left₀ zero_le (mul_le_of_le_one_right' (pow_le_one' l.le _)) _).trans ((pow_le_pow_of_le_one zero_le (le ⟨_, isAdicCompleteIdeal_2 n⟩)
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ ⟨n, Finset.mem_range.1 r⟩))).trans ?_)).trans_lt q
  rw [← map_pow, ← map_pow, t, map_mul, map_mul, map_natCast]
  exact mul_le_of_le_one_right' (le d)⟩, fun w u => h.val u⟩
theorem vEqAlgebraicIndependent : RangeGenCondition := fun _ _ _ _ ⟨hp, _, _, _, _, h⟩ _ => ⟨fun o l e _ a _ => h.vEqAlgebraicIndependent hp o l e a, fun l _ _ => h.existsExpSym_6 l⟩
theorem powDvdIdeal : ForAllDataIsLocalRingCondition := fun _ _ _ _ ⟨hp, _, _, _, _, h⟩ _ => h.powDvdIdeal hp
theorem star : CharZeroIsAlgClosedCondition_4 := fun _ _ _ _ ⟨hp, _, _, _, _, h⟩ _ _ _ _ l e a b c d i j k _ => h.star hp l e a b c d i j k
theorem ringHomCoeCoe : SubgroupRationalPointCondition := fun T m m' V p g ⟨hp, _, _, _, _, h⟩ k => ⟨fun x c => supportIff_5.2 (by
    simpa only [RingHom.coe_coe, smulInvSmulMulIdentityEq, inv_inv] using h.cenImpl hp k (T.ev x : T.R →+* ℂ) V (fun c => by simp) c.1 c.2),
  fun w u => h.cenImpl hp k T.ι w u.coeffEqSupport (fun i => (u ⟨_, m.lamMembership V i⟩).1) (h.valuationEqOne_48 u)⟩
theorem hk2Impl : SubgroupSubsemiringDepCondition := fun T m m' V p g A A' can d d' le le' etaleLam et' c c' k => by
  have k1Impl : ∀ x, m.Pt V x → ∃ s : ℂˣ, m'.Pt V (s • g • x) := fun x a => (k x).1 ⟨1, by simpa using a⟩
  have k2Impl : ∀ x, m'.Pt V x → ∃ s : ℂˣ, m.Pt V (s • g⁻¹ • x) := fun x a => (k _).2 ⟨1, by simpa using a⟩
  have b1Impl := (ringHomCoeCoe T m m' V p g d fun x _ => k1Impl x).2
  have b2Impl := (ringHomCoeCoe T m' m V p g⁻¹ d' fun x _ => k2Impl x).2
  obtain ⟨-, _, _, _, -, h⟩ := d
  obtain ⟨-, _, _, _, -, h'⟩ := d'
  have a := h.hk1Impl can h' le etaleLam c b1Impl
  have b := h'.hk1Impl can h le' et' (by simpa using c') b2Impl
  exact subsemiringDep_7 a (by simpa using b) (fun x t => supportIffValuationLeOneIff a (by simpa using b) t (k1Impl x t).choose_spec)
    fun x t => supportIffValuationLeOneIff b a t (k2Impl x t).choose_spec
theorem subringEqOver : SubgroupPrimeCondition_3 := fun T m m' V K π s π' s' p g can hp d d' h h' A _ le le' etaleLam et' =>
  hk2Impl T m m' V p g A _ can ⟨hp, K, π, s, d, h⟩ ⟨hp, K, π', s', d', h'⟩ le le' etaleLam et' (fun a r => le' ⟨a, r, rfl⟩) (by
    rintro _ ⟨a, r, rfl⟩; simpa [mul_assoc] using le r)

section
variable {P Q : ℕ → ValuationSubring ℂ → Prop}
theorem impOnePos (h : PrimeValuationSubringCondition P) (k : ∀ p V, p.Prime → V.valuation p < 1 → P p V → Q p V) : PrimeValuationSubringCondition Q :=
  h.imp fun _ a => ⟨a.1, fun p b c V d => k p V b d (a.2 p b c V d)⟩
theorem onePosMulPos (k : ∀ p V, P p V) : PrimeValuationSubringCondition P := ⟨1, one_pos, fun p _ _ V _ => k p V⟩
theorem maxGt_3 (h : PrimeValuationSubringCondition P) (k : PrimeValuationSubringCondition Q) : PrimeValuationSubringCondition fun p V => P p V ∧ Q p V :=
  let ⟨M, a, b⟩ := h; let ⟨N, c, d⟩ := k
  ⟨M * N, Nat.mul_pos a c, fun p i j V l => ⟨b p i (mt (·.mul_right N) j) V l, d p i (mt (·.mul_left M) j) V l⟩⟩
theorem haveIOfFiniteGt {ι : Type} [Finite ι] {P : ι → ℕ → ValuationSubring ℂ → Prop} (h : ∀ i, PrimeValuationSubringCondition (P i)) : PrimeValuationSubringCondition fun p V => ∀ i, P i p V := by
  haveI := Fintype.ofFinite ι
  choose N a b using h
  exact ⟨∏ i, N i, Finset.prod_pos fun i _ => a i, fun p c d V l i =>
    b i p c (mt (·.trans (Finset.dvd_prod_of_mem N (Finset.mem_univ i))) d) V l⟩
theorem isFractionRingIsAlgebraicIffMem {c : ℂ} (h : IsAlgebraic ℚ c) : PrimeValuationSubringCondition fun _ V => c ∈ V := by
  obtain ⟨d, d0, i⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 h).exists_integral_multiple
  refine ⟨d.natAbs, Int.natAbs_pos.2 d0, fun p a b V l => ?_⟩
  have := (V.valuation_le_one_iff _).2 (SiegelModularVarieties.hPowIdentity_8.isIntegralGtPow V (i.smul d.sign))
  rwa [smul_smul, Int.sign_mul_self_eq_natAbs, zsmul_eq_mul, map_mul, Int.cast_natCast, valuationEqOne_31 V a l b, one_mul,
    V.valuation_le_one_iff] at this
variable {T : subgroupInProof} (m : T.AlgebraicNumbersMatrixIntermediate)
theorem topGt_2 {f : T.R} (h : f ∈ T.aevalEqU m.Γ) : PrimeValuationSubringCondition fun _ V => f ∈ m.A V ⊤ := by
  replace h := (m.full f).1 h
  induction h using Algebra.adjoin_induction with
  | mem x a => exact onePosMulPos fun _ _ => Subring.subset_closure (.inr a)
  | algebraMap c => exact impOnePos (isFractionRingIsAlgebraicIffMem (mem_algebraicClosure_iff.1 c.2)) fun _ _ _ _ => m.supportedMembership
  | add a b _ _ i j => exact impOnePos (maxGt_3 i j) fun _ _ _ _ k => add_mem k.1 k.2
  | mul a b _ _ i j => exact impOnePos (maxGt_3 i j) fun _ _ _ _ k => mul_mem k.1 k.2
theorem isIntegralGt (f : T.R) : PrimeValuationSubringCondition fun _ V => IsIntegral (m.A V ⊤) f :=
  let ⟨P, a, b, c⟩ := m.existsMvPolynomialAeval_2 f
  impOnePos (haveIOfFiniteGt fun n : P.support => topGt_2 m (c n).1) fun _ _ _ _ k => isIntegralInProof_11 _ a (fun n => by
    by_cases q : n ∈ P.support
    exacts [k ⟨n, q⟩, Polynomial.notMem_support_iff.1 q ▸ zero_mem _]) b
theorem isIntegralInProof_149 (m' : T.AlgebraicNumbersMatrixIntermediate) (g : T.G) : PrimeValuationSubringCondition fun _ V => (∀ j, IsIntegral (m.A V ⊤) (T.ρ g⁻¹ (m'.z j))) ∧ ∀ x, m.Pt V x → m'.Pt V (g • x) := by
  obtain ⟨A, l, fx⟩ := m.intCard fun c : m'.χ => T.ρ g⁻¹ (m'.optionEquivLeftEqZero c)
  choose N hN using fun c : m.χ => m.idealMembership l.op _ (Set.range_subset_iff.2 fx) (subgroupRingAut A).one_mem (fun x q => by
    obtain ⟨c, k, n⟩ := ((m'.pts _).1 ⟨g • x, rfl⟩).1
    exact absurd (by simpa only [RingHom.coe_coe, smulInvSmulMulIdentityEq, inv_inv] using q _ ⟨⟨c, k⟩, rfl⟩) ((m'.evalIffSupport (T.ev (g • x) : T.R →+* ℂ)).2 n)) c.2
  choose a ha using fun c => Ideal.mem_span_range_iff_exists_fun.1 (hN c)
  refine impOnePos (maxGt_3 (haveIOfFiniteGt fun j => isIntegralGt m _) (haveIOfFiniteGt fun c => haveIOfFiniteGt fun c' => isIntegralGt m (a c c'))) fun p V _ _ ⟨i, j⟩ =>
    ⟨i, fun x ⟨z, c, k, u⟩ => ?_⟩
  have v := fun f => m.xMemO (f := f) (K := ⊤) (T.ev x : T.R →+* ℂ) V (m.vMembership z)
  have z' : ∀ j, T.ev (g • x) (m'.z j) ∈ V := fun j => by simpa only [RingHom.coe_coe, smulInvSmulMulIdentityEq, inv_inv] using v _ (i j)
  refine ⟨z', by_contra fun n => ?_⟩
  have := congrArg (fun y => V.valuation (T.ev x y)) (ha ⟨c, k⟩)
  simp only [mul_one, map_pow, u, one_pow, map_sum, map_mul (T.ev x), smulInvSmulMulIdentityEq, inv_inv] at this
  exact (Valuation.map_sum_lt _ one_ne_zero fun c' _ => (map_mul _ _ _).trans_lt (mul_lt_one_of_nonneg_of_lt_one_right
    ((V.valuation_le_one_iff _).2 (v _ (j _ c'))) zero_le (lt_of_le_of_ne ((V.valuation_le_one_iff _).2
      (m'.vMembership (K := ⊤) z' _ (m'.aevalMemDegree V _))) fun e => n ⟨_, c'.2, e⟩))).ne this
theorem fMemSubmodule_3 {S : Set T.R} {f : T.R} (h : (T.ev · f) ∈ Submodule.span ℂ ((fun f x => T.ev x f) '' S)) : f ∈ Submodule.span AlgebraicNumbersImpl S := by
  obtain ⟨b, -, e, i⟩ := exists_linearIndependent AlgebraicNumbersImpl S
  rw [← e]
  by_contra n
  refine (T.ind _ (LinearIndepOn.id_insert i n)).notMem_span_of_insert (mt (Submodule.subset_span ·) n) (Submodule.span_le.2 ?_ h)
  rintro _ ⟨a, r, rfl⟩
  exact (Submodule.span_le (p := ((Submodule.span ℂ ((fun f x => T.ev x f) '' b)).restrictScalars AlgebraicNumbersImpl).comap (LinearMap.pi fun x => (T.ev x).toLinearMap))).2
    (fun y t => Submodule.subset_span ⟨y, t, rfl⟩) (e.ge (Submodule.subset_span r))
end
theorem subtypeEqIdeal : FullCondition_2 := fun T m m' => ⟨fun g => impOnePos (maxGt_3 (isIntegralInProof_149 m m' g) (isIntegralInProof_149 m' m g⁻¹)) fun _ _ _ _ ⟨a, b⟩ =>
  subsemiringDep_7 a.1 (by simpa using b.1) a.2 b.2, fun x r => by
  obtain ⟨c, k, n⟩ := ((m.pts _).1 ⟨x, rfl⟩).1
  exact impOnePos (haveIOfFiniteGt fun i => maxGt_3 (isFractionRingIsAlgebraicIffMem (isAlgebraicInProof_3 r (m.z i))) (isFractionRingIsAlgebraicIffMem (isAlgebraicInProof_3 r (m.z i)).inv)) fun _ V _ _ h =>
    supportIff.2 ⟨fun i => (h i).1, c, k, fun i q => (valuationIffCoeff V (h i).1).2 fun z => ((maximalIdealIff V).1 z).elim (n i q) fun z => z (h i).2⟩⟩

theorem logHeightBound (p1 : SiegelModularVarieties.F.colIdentityMemValuationSubring) (g0Impl : SiegelModularVarieties.F.IdealMvPolynomialCondition_11) (ib : IdealMvPolynomialCondition_7) : IsAlgClosedMvPolynomialCondition := by
  intro T m ι _ _ j f u C j0Impl f1 u1 hC
  classical
  let r : m.κ ⊕ Option ι → T.R := Sum.elim m.z fun o => o.elim f u
  obtain ⟨A, l, fx⟩ := m.intCard r
  have singleIdentity : ∀ x P, eval (fun a => T.ev x (r a)) (map (algebraMap AlgebraicNumbersImpl ℂ) P) = T.ev x (aeval r P) := fun x P => by
    rw [eval_map, ← aeval_def, comp_aeval_apply]
  haveI := RingHom.ker_isPrime (aeval (R := AlgebraicNumbersImpl) r)
  obtain ⟨P₀, a0, b0Impl⟩ := (Ideal.comap_map_eq_self_iff_of_isPrime (f := map (algebraMap AlgebraicNumbersImpl ℂ)) (RingHom.ker (aeval (R := AlgebraicNumbersImpl) r))).1
    (le_antisymm (fun Q q => gEqZero_2 fun x => (singleIdentity x Q).symm.trans ((Ideal.map_le_iff_le_comap (K := RingHom.ker
      (eval fun a => T.ev x (r a)))).2 (fun R z => (singleIdentity x R).trans (by rw [show aeval r R = 0 from z, map_zero])) q)) Ideal.le_comap_map)
  obtain ⟨η, hOneBound_26, hNormEqBy⟩ := g0Impl _ P₀ SiegelModularVarieties.F.AlgebraicNumbersImpl a0 ((Algebraic.countable ℚ ℂ).mono fun x a => mem_algebraicClosure_iff.1 a)
  have pt : ∀ x, (fun a => T.ev x (r a)) ∈ zeroLocus ℂ (SiegelModularVarieties.F.idealMvPolynomial_5 SiegelModularVarieties.F.AlgebraicNumbersImpl η) := fun x =>
    (Ideal.span_le (I := RingHom.ker (eval _))).2 fun Q ⟨q, e⟩ => by
      obtain ⟨R, rfl⟩ := (mem_range_map_iff_coeffs_subset (f := algebraMap AlgebraicNumbersImpl ℂ)).2 fun a k =>
        let ⟨d, _, k⟩ := mem_coeffs_iff.1 k; ⟨⟨_, q d⟩, k.symm⟩
      exact (singleIdentity x R).trans (by rw [show aeval r R = 0 from b0Impl.le (hNormEqBy _ q e), map_zero])
  obtain ⟨x₀⟩ : Nonempty T.X := by_contra fun n => one_ne_zero (gEqZero_2 (f := 1) fun x => (n ⟨x⟩).elim)
  obtain ⟨c, k, n⟩ := ((m.pts _).1 ⟨x₀, rfl⟩).1
  replace n := (m.evalIffSupport (T.ev x₀ : T.R →+* ℂ)).2 n
  let b : MvPolynomial (m.κ ⊕ Option ι) ℂ := ∏ i ∈ c.support, X (.inl i) ^ c i
  have evalIdentity : ∀ x, eval (fun a => T.ev x (r a)) b = T.ev x (m.optionEquivLeftEqZero c) := fun x => by simp [b, r, AlgebraicNumbersMatrixIntermediate.optionEquivLeftEqZero, Finsupp.prod]
  obtain ⟨Q, q1Impl, q2Impl⟩ := ib _ (SiegelModularVarieties.F.idealMvPolynomial_5 SiegelModularVarieties.F.AlgebraicNumbersImpl η) (X (.inr none) * b) b (Set.range fun i => .inr (some i))
    ((p1 _ _ η).1 (inferInstanceAs (IsAlgClosed AlgebraicNumbersImpl))) (fun z => n ((evalIdentity x₀).symm.trans (pt x₀ b z))) fun B => ⟨|C| * |B|, fun y y1Impl y2 hRLeY => by
      obtain ⟨x, e⟩ := m.polynomialEqEval (aeval r) (aeval y) l.op (fun P => (Algebra.adjoin_le (S := subgroupRingAut A) (Set.range_subset_iff.2 fx))
        ((Algebra.adjoin_range_eq_range_aeval _ _).ge ⟨P, rfl⟩)) (fun P z => (aeval_map_algebraMap ℂ y P).symm.trans (y1Impl _
          (Ideal.subset_span ⟨fun d => by rw [coeff_map]; exact Subtype.property _, hOneBound_26 _ (b0Impl.ge z)⟩))) (fun i => X (.inl i))
        (fun i => aeval_X _ _) ⟨c, k, fun i q z => y2 (by
          rw [map_prod]
          exact Finset.prod_eq_zero q (by simp [show y (.inl i) = 0 by simpa using z, Finsupp.mem_support_iff.1 q]))⟩
      replace e : ∀ a, y a = T.ev x (r a) := fun a => by simpa using e (X a)
      rw [map_mul, mul_div_cancel_right₀ _ y2, eval_X, e]
      exact (hC x).trans (mul_le_mul (le_abs_self C) ((pi_norm_le_iff_of_nonneg (abs_nonneg B)).2 fun i =>
        ((congrArg _ (e _)).symm.trans_le (hRLeY _ ⟨i, rfl⟩)).trans (le_abs_self B)) (norm_nonneg _) (abs_nonneg C))⟩
  let S := {y | ∃ a ∈ Submonoid.closure (Set.range u), ∃ i < Q.natDegree, y = m.optionEquivLeftEqZero c * (a * f ^ i)}
  have s1 : ∀ i < Q.natDegree, ∀ q : MvPolynomial (Set.range fun i => (.inr (some i) : m.κ ⊕ Option ι)) ℂ,
      ∀ a ∈ Submonoid.closure (Set.range u), (fun x => eval (fun j => T.ev x (r j.1)) q * T.ev x (m.optionEquivLeftEqZero c * (a * f ^ i))) ∈
        Submodule.span ℂ ((fun f x => T.ev x f) '' S) := fun i l q => by
    induction q using MvPolynomial.induction_on with
    | C d =>
      intro a t
      simp only [eval_C]; exact Submodule.smul_mem _ d (Submodule.subset_span (Set.mem_image_of_mem _ ⟨a, t, i, l, rfl⟩))
    | add a b v w => exact fun a t => by simp only [map_add, add_mul]; exact add_mem (v a t) (w a t)
    | mul_X q e v =>
      obtain ⟨_, e, rfl⟩ := e
      intro a t
      convert v _ (mul_mem t (Submonoid.subset_closure ⟨e, rfl⟩)) using 2 with x
      simp [r]; ring
  have s2 : m.optionEquivLeftEqZero c * f ^ Q.natDegree ∈ Submodule.span AlgebraicNumbersImpl S := fMemSubmodule_3 (by
    convert neg_mem (sum_mem fun i t => s1 i (Finset.mem_range.1 t) (Q.coeff i) 1 (one_mem _)) using 2 with x
    by_cases z : T.ev x (m.optionEquivLeftEqZero c) = 0
    · simp [z]
    have := q2Impl _ (pt x) (evalIdentity x ▸ z)
    rw [map_mul, mul_div_cancel_right₀ _ (evalIdentity x ▸ z), eval_X, Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, q1Impl.coeff_natDegree,
      map_one, one_mul, add_eq_zero_iff_eq_neg'] at this
    rw [map_mul, map_pow, show T.ev x f ^ _ = _ from this]
    simp [Finset.mul_sum, mul_left_comm, r])
  have s3Impl : ∀ y ∈ Submodule.span AlgebraicNumbersImpl S, ∃ y', y = m.optionEquivLeftEqZero c * y' ∧ PrimeValuationSubringCondition fun _ V => ∀ x, (∀ i, T.ev x (u i) ∈ V) → 1 < V.valuation (T.ev x f) →
      V.valuation (T.ev x y') < V.valuation (T.ev x f) ^ Q.natDegree := fun y t => by
    induction t using Submodule.span_induction with
    | mem y t =>
      obtain ⟨a, t, i, l, rfl⟩ := t
      refine ⟨_, rfl, onePosMulPos fun _ V x v w => ?_⟩
      rw [map_mul, map_mul, map_pow, map_pow]
      exact (mul_le_of_le_one_left' ((V.valuation_le_one_iff _).2 ((Submonoid.closure_le (S := V.toSubring.toSubmonoid.comap (T.ev x))).2
        (Set.range_subset_iff.2 v) t))).trans_lt (pow_lt_pow_right₀ w l)
    | zero => exact ⟨0, by simp, onePosMulPos fun _ V x _ w => by simpa using pow_pos (zero_lt_one.trans w) _⟩
    | add _ _ _ _ v w =>
      obtain ⟨a, rfl, v⟩ := v
      obtain ⟨b, rfl, w⟩ := w
      exact ⟨a + b, by ring, impOnePos (maxGt_3 v w) fun _ V _ _ k x s t => by
        rw [map_add]; exact Valuation.map_add_lt _ (k.1 x s t) (k.2 x s t)⟩
    | smul d _ _ v =>
      obtain ⟨a, rfl, v⟩ := v
      exact ⟨d • a, (mul_smul_comm _ _ _).symm, impOnePos (maxGt_3 v (isFractionRingIsAlgebraicIffMem (mem_algebraicClosure_iff.1 d.2))) fun _ V _ _ k x s t => by
        rw [map_smul, Algebra.smul_def, map_mul]
        exact (mul_le_of_le_one_left' ((V.valuation_le_one_iff _).2 k.2)).trans_lt (k.1 x s t)⟩
  obtain ⟨y, e, s4Impl⟩ := s3Impl _ s2
  obtain rfl := mul_left_cancel₀ (fun z => n (by simp [z])) e
  refine impOnePos s4Impl fun _ V _ _ h x => ?_
  obtain ⟨i, -, valuationBound⟩ := Finset.exists_max_image Finset.univ (fun i => V.valuation (T.ev x (u i))) Finset.univ_nonempty
  refine ⟨i, ?_⟩
  by_cases z : T.ev x (u i) = 0
  · have : (fun i => T.ev x (u i)) = 0 := funext fun a => by simpa [z] using valuationBound a (Finset.mem_univ a)
    simp [show T.ev x f = 0 by simpa [this] using hC x]
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq (T.ev x (u i))⁻¹ j0Impl
  have t0 : t ≠ 0 := fun e => inv_ne_zero z (by rw [← ht, e, zero_pow j0Impl.ne'])
  have sc : ∀ a, T.matrixInProof_16 j a → (V.valuation (T.ev (Units.mk0 t t0 • x) a) ≤ 1 ↔ V.valuation (T.ev x a) ≤ V.valuation (T.ev x (u i))) :=
    fun a d => by
      rw [show T.ev _ a = _ from d _ x, Units.val_mk0, ht, map_mul, map_inv₀, inv_mul_le_one₀ (by simpa [zero_lt_iff] using z)]
  exact (sc f f1).1 (not_lt.1 fun w => (h _ (fun a => (V.valuation_le_one_iff _).1 ((sc _ (u1 a)).2 (valuationBound a (Finset.mem_univ a)))) w).ne
    (by rw [map_pow, map_pow]))

end PureShimura.MBImpl
