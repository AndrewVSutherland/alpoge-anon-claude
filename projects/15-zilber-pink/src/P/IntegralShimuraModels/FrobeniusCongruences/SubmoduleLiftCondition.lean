import P.IntegralShimuraModels.FrobeniusCongruences.CanInfLeLeft

set_option autoImplicit false
noncomputable section
namespace PureShimura.FrobeniusCongruences
open MvPowerSeries IsLocalRing PureShimura.GradedRingModels PureShimura.IntegralExpansions PureShimura.IntegralExpansions.P PureShimura.HeckeFrobenius
open PureShimura.GradedRingModels.subgroupInProof hiding X ext
variable {T : subgroupInProof} {m : T.AlgebraicNumbersMatrixIntermediate} {V : ValuationSubring ℂ} {p j : ℕ} {e f : T.R} {w : ValuationSubring T.Ω} {A : Subgroup T.G} {g γ : T.G}
  {s : ℂˣ} {Φ : valuationSubringArithmeticAction T} {x y : T.X} {I : toLexInProof m} {τ : matrixInProof_7 T}

theorem constantCoeffEqF {σ : Type} [Finite σ] {E F : MvPowerSeries σ ℂ} (h : subringInProof_21 V E) (u : V.valuation (constantCoeff E) = 1) (k : subringInProof_21 V (E * F)) :
    subringInProof_21 V F := residueEqZero_2 (yMemO u (map_mul constantCoeff E F ▸ k 0)) fun G a _ => ⟨E, by
  rw [sub_mul, mul_comm F]; exact subringInProof_93 (subringInProof_79 a h) k, u⟩
theorem coeffPderivCoeffSubstMem {σ σ' : Type} {a : σ → MvPowerSeries σ' ℂ} (s : HasSubst a) (h : ∀ i, a i ∈ subringMvPowerSeries V σ') {F : MvPowerSeries σ ℂ}
    (k : subringInProof_21 V F) : subst a F ∈ subringMvPowerSeries V σ' := ⟨(subringInProof_204 s fun i => (h i).1).1 k, fun i d => by
  rw [coeff_pderiv, coeff_subst s]
  refine finsum_induction (fun z => V.valuation (z * (d i + 1)) < 1) (by simp)
    (fun _ _ u v => by rw [add_mul]; exact V.valuation.map_add_lt u v) fun n => ?_
  rw [smul_eq_mul, mul_assoc, ← coeff_pderiv]
  exact qNeAeval (k n) ((prod_mem (S := subringMvPowerSeries V σ') fun l _ => pow_mem (h l) _).2 i d)⟩
theorem injectiveGt {R L : Type} [CommRing R] [Field L] (f : R →+* L) (O : ValuationSubring L) (h : ∀ a, f a ∈ O) :
    ∃ (k : Type) (_ : Field k) (ρ : R →+* k), ∀ a, ρ a = 0 ↔ O.valuation (f a) < 1 :=
  ⟨_, _, (residue O).comp (f.codRestrict O h), fun _ => valuationEqOne_14 _⟩
theorem existsCodRestrictSubfield {R L : Type} [CommRing R] [Field L] (f : R →+* L) : ∃ (k : Type) (_ : Field k) (r : R →+* k) (i : k →+* L),
    i.comp r = f ∧ ∀ b, ∃ a a', b = r a / r a' :=
  ⟨_, _, f.codRestrict (Subfield.closure (f.range : Set L)) fun a => Subfield.subset_closure (f.mem_range_self a), Subfield.subtype _, rfl,
    fun b => by
      obtain ⟨_, u, _, v, z⟩ := Subfield.mem_closure_iff.1 b.2
      rw [Subring.closure_eq] at u v
      exact u.imp fun _ u => v.imp fun _ v => Subtype.ext (z.symm.trans (congrArg₂ _ u.symm v.symm))⟩
theorem fMemTop (G : TwoFamGenSymData m V p) (h : f ∈ m.B V ⊥) (a : f ∈ T.aevalEqU m.Γ) : f ∈ m.A V ⊤ := G.2.elim fun _ ⟨_, _, k⟩ => k.2.fderivIdentity a (submoduleMembership_18.1 h)
theorem isIntegralInProof_122 (G : TwoFamGenSymData m V p) (u : m.valuationInProof V w) (h : ∀ γ ∈ m.Γ, T.ι (T.ρ γ f) ∈ w) : IsIntegral (m.A V ⊤) f := by
  obtain ⟨-, _, _, _, -, G⟩ := G
  obtain ⟨P, a, b, c⟩ := m.existsMvPolynomialAeval_2 f
  exact distLeAdd.T.isIntegralInProof_11 _ a (fun n => G.zModIff u (c n).1 ((c n).2 (w.toSubring.comap T.ι) h)) b
theorem outNotMemA {q : PosLinMonLinData m.Γ A} (n : q ≠ (1 : m.Γ)) : (q.out : T.G) ∉ A := fun h =>
  n (q.out_eq.symm.trans (QuotientGroup.eq.2 (by simpa [Subgroup.mem_subgroupOf] using h)))
variable (m V A w e) in
structure SubmoduleLiftCondition : Prop where
  valuationLtIsAlgebraic : m.valuationInProof V w
  lv : A ∈ T.Op ∧ A ≤ m.Γ
  mem : e ∈ m.B V A
  dg : ∃ k, T.matrixInProof_16 k e
  one : w.valuation (T.ι e) = 1
  off : ∀ γ ∈ m.Γ, γ ∉ A → w.valuation (T.ι (T.ρ γ e)) < 1
theorem ProjectiveVarietiesCondition_5.totalDegreeEqAeval_2 (d : ProjectiveVarietiesCondition_5 m V w A) (u : m.valuationInProof V w) (o : A ∈ T.Op) (le : A ≤ m.Γ) : ∃ e, SubmoduleLiftCondition m V e w A := by
  classical
  have := haveISubgroupOf_2 (m := m) le_rfl o
  have := Fintype.ofFinite (PosLinMonLinData m.Γ A)
  choose k θ a b c l using fun q : PosLinMonLinData m.Γ A => show ∃ k, ∃ θ ∈ m.B V A, T.matrixInProof_16 k θ ∧ w.valuation (T.ι θ) = 1 ∧
      ((q.out : T.G) ∉ A → w.valuation (T.ι (T.ρ q.out θ)) < 1) from by_contra fun n => n ⟨0, 1, one_mem _, by simpa using matrixAlgebraMap 1, by simp,
    fun z => (z (d _ q.out.2 fun j f a b c => valuationLtOne_10 (wMembership_2 u a) fun t => n ⟨j, f, a, b, t, fun _ => c⟩)).elim⟩
  refine ⟨∏ q, θ q, u, ⟨o, le⟩, prod_mem fun q _ => a q, ⟨_, matrixMembership_11 _ fun q _ => b q⟩, by simp [c], fun γ r n => ?_⟩
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ ((⟨γ, r⟩ : m.Γ) : PosLinMonLinData m.Γ A)), map_mul, map_mul]
  refine small (outIdentity_4 (m.valuationBound_12.1 (a _)).1 (⟨γ, r⟩ : m.Γ) ▸ l _ fun z => n ?_) (wMembership_2 u (mvPowerSeries_11 r (prod_mem fun q _ => a q)))
  obtain ⟨t, e⟩ := QuotientGroup.mk_out_eq_mul (A.subgroupOf m.Γ) ⟨γ, r⟩
  exact (A.mul_mem_cancel_right (x := t.1.1) t.2).1 (by simpa [e] using z)
namespace SubmoduleLiftCondition
variable (S : SubmoduleLiftCondition m V e w A) (G : TwoFamGenSymData m V p)
include S G
theorem finrankEqSubmodule (normedFieldEqNorm : cardOnePoint) (a : f ∈ T.aevalEqU A) (h : T.ι f ∈ w) : ∃ N : ℕ, e ^ N * f ∈ m.B V A := by
  obtain ⟨N, k⟩ := ((normedFieldEqNorm T m V p G).2.1 e).2.2 (m.valuationBound_12.1 S.mem).2
  obtain ⟨n, r⟩ := ((normedFieldEqNorm T m V p G).2.1 f).1
  have b : e ^ (N * n) * f ∈ T.aevalEqU A := (subgroupRingAut A).mul_mem ((subgroupRingAut A).pow_mem (m.valuationBound_12.1 S.mem).1 _) a
  refine ⟨N * n, m.valuationBound_12.2 ⟨b, isIntegralInProof_122 G S.valuationLtIsAlgebraic fun γ l => ?_⟩⟩
  by_cases c : γ ∈ A
  · rw [b γ c, map_mul, map_pow]; exact mul_mem (pow_mem (oMembership_3 S.one) _) h
  have : (p : T.Ω) ≠ 0 := Nat.cast_ne_zero.2 G.1.ne_zero
  refine iffIffValuation.1 ?_
  convert mul_mem (pow_mem (natDegreeBound ((map_pow (bkImpl (T.ρ γ) w).valuation (T.ι e) N).trans_le (k _ (valuationInProof_23 S.valuationLtIsAlgebraic l) (valuationIff_17.2 (S.off γ l c))))) n) ((valuationInProof_23 S.valuationLtIsAlgebraic l).int r) using 1
  simp only [map_mul, map_pow, map_natCast, div_pow, pow_mul]; field_simp
theorem mvPolynomialEqAeval (k : m.Pt V y) (u : V.valuation (T.ev y e) = 1) (l : γ ∈ m.Γ) (n : γ ∉ A) : V.valuation (T.ev y (T.ρ γ e)) < 1 := by
  rw [← valuationIdentity_26 u, ← map_mul]
  refine aevalEqZero_2 G S.valuationLtIsAlgebraic (mul_mem (constantZeroImpl S.mem) (mvPowerSeries_11 l S.mem)) (fun a b => ?_) k
  rw [map_mul, map_mul, ← mulIdentity_26]
  by_cases c : a ∈ A
  exacts [qNeAeval (wMembership_2 S.valuationLtIsAlgebraic (mvPowerSeries_11 b S.mem)) (S.off _ (mul_mem b l) fun z => n ((A.mul_mem_cancel_left c).1 z)),
    small (S.off a b c) (wMembership_2 S.valuationLtIsAlgebraic (mvPowerSeries_11 (mul_mem b l) S.mem))]
theorem integrableGt (normedFieldEqNorm : cardOnePoint) (ijImpl : ValuationSubringAevalCondition) (c : OverValuationCondition m V y I τ) (u : V.valuation (T.ev y e) = 1) (a : f ∈ T.aevalEqU A) (h : T.ι f ∈ w) :
    subringInProof_21 V (τ f) ∧ (w.valuation (T.ι f) < 1 → subringInProof_5 V (τ f)) := by
  classical
  have := haveISubgroupOf_2 (m := m) le_rfl S.lv.1
  have := Fintype.ofFinite (PosLinMonLinData m.Γ A)
  have t := c.2.2.1
  have h1 : ∀ f ∈ m.B V A, V.valuation (T.ev y f) = 1 → subringInProof_21 V (τ (e * f)) := fun f a v => by
    have b := neg_mem (mul_mem S.mem a)
    have v : V.valuation (T.ev y (e * f)) = 1 := by simp [u, v]
    refine residueEqZero_2 (t _ ▸ oMembership_3 v) fun F k l => ⟨∏ q ∈ Finset.univ.erase ((1 : m.Γ) : PosLinMonLinData m.Γ A), (F + τ (T.ρ q.out (-(e * f)))), ?_, ?_⟩
    · rw [sub_eq_add_neg, ← map_neg, ← outEqF (H := m.Γ) (m.valuationBound_12.1 b).1, outEqF (H := m.Γ) (m.valuationBound_12.1 b).1]
      have := Polynomial.eval₂_finset_prod (τ : T.R →+* matrixInProof_9 T ℂ) Finset.univ
        (fun q : PosLinMonLinData m.Γ A => Polynomial.X + Polynomial.C (T.ρ q.out (-(e * f)))) F
      simp only [Polynomial.eval₂_add, Polynomial.eval₂_X, Polynomial.eval₂_C, RingHom.coe_coe] at this
      rw [← Finset.mul_prod_erase _ (fun q : PosLinMonLinData m.Γ A => F + τ _) (Finset.mem_univ ((1 : m.Γ) : PosLinMonLinData m.Γ A)), outEqF (m.valuationBound_12.1 b).1] at this
      rw [← this, Polynomial.eval₂_eq_sum_range]
      refine subringIffSubtype.2 (sum_mem fun n _ => mul_mem (subringIffSubtype.1 ((ijImpl T m V p G y).2 I τ c ⟨_, fMemTop G ?_ (outMembership (m.valuationBound_12.1 b).1 n)⟩).1)
        (pow_mem (subringIffSubtype.1 k) n))
      rw [show (∏ q : PosLinMonLinData m.Γ A, _) = (∏ q : PosLinMonLinData m.Γ A, (Polynomial.X + Polynomial.C (⟨_, mvPowerSeries_11 q.out.2 b⟩ : m.B V ⊥))).map (m.B V ⊥).subtype by
        simp [Polynomial.map_prod], Polynomial.coeff_map]
      exact Subtype.property _
    · rw [map_prod, map_prod]
      refine Finset.prod_eq_one fun q n => isOpenMemTarget v ?_
      rw [map_add, l, t, t, add_sub_cancel_left, map_neg, map_neg, Valuation.map_neg, map_mul, map_mul]
      exact small (S.mvPolynomialEqAeval G c.1 u q.out.2 (outNotMemA (Finset.ne_of_mem_erase n))) (AlgebraicNumbersMatrixIntermediate.vMembership_2 c.1.1 (mvPowerSeries_11 q.out.2 a))
  have h0 : subringInProof_21 V (τ e) := mul_one e ▸ h1 1 (one_mem _) (by simp)
  have h2 : ∀ (N : ℕ) f, subringInProof_21 V (τ (e ^ N * f)) → subringInProof_21 V (τ f) := fun N f k => constantCoeffEqF (E := τ e ^ N) (subringIffSubtype.2 (pow_mem (subringIffSubtype.1 h0) N))
    (by simp [t, u]) (by simpa using k)
  have h3 : ∀ f ∈ T.aevalEqU A, T.ι f ∈ w → subringInProof_21 V (τ f) := fun f a h => by
    obtain ⟨N, k⟩ := S.finrankEqSubmodule G normedFieldEqNorm a h
    refine h2 N f (h2 1 _ ?_)
    rw [pow_one]
    by_cases v : V.valuation (T.ev y (e ^ N * f)) = 1
    · exact h1 _ k v
    · have := subringInProof_93 (h1 _ (add_mem k (one_mem _)) (isOpenMemTarget (a := 1) (map_one _) (by
        rw [map_add, map_one, add_sub_cancel_right]; exact valuationLtOne_10 (AlgebraicNumbersMatrixIntermediate.vMembership_2 c.1.1 k) v))) h0
      rwa [← map_sub, mul_add, mul_one, add_sub_cancel_right] at this
  refine ⟨h3 f a h, fun l => ?_⟩
  obtain ⟨b, b1Impl, b2Impl, b3Impl⟩ := valuationEqAlgebraMap_3 G S.valuationLtIsAlgebraic l
  rw [b3Impl, map_mul, AlgHom.commutes]
  exact mulMemNonunits (subringMvPowerSeries_10 b1Impl) (h3 _ ((subgroupRingAut A).mul_mem ((subgroupRingAut A).algebraMap_mem _) a) b2Impl)
theorem algebraicIndependentEqZero (a : f ∈ m.B V A) : ∃ b ∈ m.A V ⊤, w.valuation (T.ι b - T.ι (e * f)) < 1 := by
  classical
  have := haveISubgroupOf_2 (m := m) le_rfl S.lv.1
  have := Fintype.ofFinite (PosLinMonLinData m.Γ A)
  have b := mul_mem S.mem a
  refine ⟨_, fMemTop G (sum_mem fun q _ => mvPowerSeries_11 q.out.2 b) (matIdentity (m.valuationBound_12.1 b).1), ?_⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ((1 : m.Γ) : PosLinMonLinData m.Γ A)), outEqF (m.valuationBound_12.1 b).1, map_add, add_sub_cancel_left, map_sum]
  refine w.valuation.map_sum_lt one_ne_zero fun q n => ?_
  rw [map_mul, map_mul]
  exact small (S.off _ q.out.2 (outNotMemA (Finset.ne_of_mem_erase n))) (wMembership_2 S.valuationLtIsAlgebraic (mvPowerSeries_11 q.out.2 a))
theorem aevalDistinct_2 (finrankEqProd : PtsTailGtCondition) (c : OverValuationCondition m V x I τ) (a : f ∈ m.B V A) (d : T.matrixInProof_16 j f) : ∃ k, ∃ h ∈ m.A V ⊤, ∃ b ∈ m.A V ⊤, T.matrixInProof_16 k h ∧
    V.valuation (T.ev x b) = 1 ∧ w.valuation (T.ι (b * f - h)) < 1 := by
  obtain ⟨L, _, ρ, realInProof_37⟩ := injectiveGt (T.ι.comp (m.B V A).subtype) w fun a => wMembership_2 S.valuationLtIsAlgebraic a.2
  have ackBound_4 : ∀ a b, ρ a = ρ b ↔ w.valuation (T.ι a.1 - T.ι b.1) < 1 := fun a b => by
    rw [← sub_eq_zero, ← map_sub, realInProof_37, map_sub]; rfl
  obtain ⟨κ, _, r, i, e1, e2⟩ := existsCodRestrictSubfield (ρ.comp (Subring.inclusion (m.topBound S.lv.2)))
  have e3Impl : ∀ a, i (r a) = ρ ⟨a.1, m.topBound S.lv.2 a.2⟩ := RingHom.congr_fun e1
  have R : mvPowerSeries r := ⟨fun a => by rw [← map_eq_zero i, e3Impl, realInProof_37]; exact (S.valuationLtIsAlgebraic a).2, e2⟩
  obtain ⟨u, u1, primrecGtUnpair⟩ := S.algebraicIndependentEqZero G a
  obtain ⟨v, v1, v2⟩ := S.algebraicIndependentEqZero G (one_mem _)
  have z : i (r ⟨u, u1⟩ / r ⟨v, v1⟩) = ρ ⟨f, a⟩ := by
    rw [map_div₀, e3Impl, e3Impl, (ackBound_4 ⟨v, _⟩ (⟨e, S.mem⟩ * 1)).2 v2, (ackBound_4 ⟨u, _⟩ (⟨e, S.mem⟩ * ⟨f, a⟩)).2 primrecGtUnpair, mul_one, map_mul,
      mul_div_cancel_left₀ _ fun z => ((realInProof_37 ⟨e, S.mem⟩).1 z).ne S.one]
  obtain ⟨l, l1, l2Impl⟩ := c.2.1
  obtain ⟨N, h, k⟩ := finrankEqProd T m m V p _ _ r r G G R R l l1 I ⟨_, arithmeticMemR G l I⟩ rfl (r ⟨u, u1⟩ / r ⟨v, v1⟩) fun O o _ _ => by
    letI := r.toAlgebra
    obtain ⟨P, colIdentityMemValuationSubring, BinaryPolynomialImpl⟩ := (m.valuationBound_12.1 a).2
    refine distLeAdd.T.fMemO (R := m.A V ⊤) ⟨P, colIdentityMemValuationSubring, (map_eq_zero i).1 ((Polynomial.hom_eval₂ P r i _).trans ?_)⟩ O o
    rw [z, e1, ← Polynomial.hom_eval₂, realInProof_37, RingHom.comp_apply, Polynomial.hom_eval₂]
    exact (congrArg (fun y => w.valuation (T.ι y)) BinaryPolynomialImpl).trans_lt (by simp)
  have b := pow_mem (arithmeticMemR G l I) (N + 1)
  obtain ⟨n, t⟩ := valuationEqOne_100 (T.ev x : T.R →+* ℂ) (fun n => m.vMembership c.1.1 _ (m.gamMemTop b n)) (by simp [l2Impl])
  refine ⟨_, _, m.gamMemTop h.2 (n + j), _, m.gamMemTop b n, matrixGam _ _, t, ?_⟩
  have := grw S.valuationLtIsAlgebraic (sub_mem (mul_mem (m.topBound S.lv.2 b) a) (m.topBound S.lv.2 h.2)) (by
    rw [map_sub]
    exact (ackBound_4 (⟨_, m.topBound S.lv.2 (arithmeticMemR G l I)⟩ ^ (N + 1) * ⟨f, a⟩) ⟨_, m.topBound S.lv.2 h.2⟩).1 (by
      rw [map_mul, map_pow, ← z, ← e3Impl h, ← k, map_mul, map_pow, e3Impl])) (n + j)
  rwa [co, map_sub T.gam, Polynomial.coeff_sub, show (T.gam _).coeff _ = _ from coeffEqConstantCoeff_3 d _ n] at this
end SubmoduleLiftCondition
theorem valuationEqOne_67 (h : m.Pt V x) : ∃ i, V.valuation (T.ev x (m.z i)) = 1 := let ⟨_, k, e⟩ := (AlgebraicNumbersMatrixIntermediate.supportIff.1 h).2; (AlgebraicNumbersMatrixIntermediate.valueEqZero_7 k).imp e
theorem valuationIdentity_115 {L : Type} [Field L] {O : ValuationSubring L} {a b a' b' : L} (p0 : p ≠ 0) (h : O.valuation (a * b ^ p - a' * b' ^ p) < 1)
    (u : a ∈ O) (v : b ∈ O) (u' : O.valuation a' = 1) (v' : O.valuation b' = 1) : O.valuation a = 1 ∧ O.valuation b = 1 :=
  (valuationIdentity_14 u (pow_mem v p) (isOpenMemTarget (by simp [u', v']) h)).imp_right fun z => detNeAlgebraMap v fun n => ((map_pow O.valuation b p).trans_lt (pow_lt_one₀ zero_le n p0)).ne z
theorem mvPolynomialIffValuation (G : TwoFamGenSymData m V p) (b : PbImpl s g Φ) (Y : Set T.X) (h : ∀ y ∈ Y, m.Pt V y ∧ m.Pt V (s • g • y) ∧
    ∀ i l : m.κ, V.valuation (T.ev y (continuousAtGt p Φ i l)) < 1) (d : ∀ a : m.A V ⊤, (∀ y ∈ Y, V.valuation (T.ev y a.1) < 1) → a ∈ m.aevalIdentity_2 V ⊤) :
    ∃ w, ValuationSubringValuationMemMvData m V p Φ w ∧ ∀ f ∈ m.B V ⊥, w.valuation (T.ι f) = 1 → ∃ y ∈ Y, V.valuation (T.ev y f) = 1 := by
  let C : Subring T.R := ⨅ y : Y, V.toSubring.comap (T.ev y.1 : T.R →+* ℂ)
  have c : ∀ {f}, f ∈ C ↔ ∀ y ∈ Y, T.ev y f ∈ V := Subring.mem_iInf.trans Subtype.forall
  let J : Ideal C :=
    { carrier := {f | ∀ y ∈ Y, V.valuation (T.ev y f.1) < 1}
      zero_mem' := fun y _ => by simp
      add_mem' := fun a b y k => by simpa using V.valuation.map_add_lt (a y k) (b y k)
      smul_mem' := fun a _ r y k => by simpa using qNeAeval (c.1 a.2 y k) (r y k) }
  have ⟨_, _, _, _, K⟩ := G.2
  have v := fun (a : m.A V ⊤) y k => m.vMembership (h y k).1.1 a.1 a.2
  let S : Submonoid C :=
    { carrier := {f | ∃ a ∉ m.aevalIdentity_2 V ⊤, ∀ y ∈ Y, V.valuation (T.ev y a.1) = 1 → V.valuation (T.ev y f.1) = 1}
      one_mem' := ⟨1, (Ideal.ne_top_iff_one _).1 K.adjoinMembership_2.ne_top, fun _ _ => id⟩
      mul_mem' := fun ⟨a, a1, a2⟩ ⟨b, b1Impl, b2Impl⟩ => ⟨a * b, K.adjoinMembership_2.mul_notMem a1 b1Impl, fun y k u => by
        have := valuationIdentity_14 (v a y k) (v b y k) (map_mul (T.ev y) _ _ ▸ u)
        simp [a2 y k this.1, b2Impl y k this.2]⟩ }
  obtain ⟨q, _, q1Impl, q2Impl⟩ := J.exists_le_prime_disjoint S (Set.disjoint_left.2 fun f k ⟨a, a1, a2⟩ =>
    a1 (d a fun y l => valuationLtOne_10 (v a y l) fun z => (k y l).ne (a2 y l z)))
  obtain ⟨w, k⟩ := distLeAdd.T.surjectiveIffValuation (f := T.ι.comp C.subtype) (injectiveInProof_4.comp Subtype.val_injective) q
  have u : m.valuationInProof V w := fun a => (k ⟨a, c.2 (v a)⟩).imp_right fun e => e.trans ⟨fun z => by_contra fun n =>
    Set.disjoint_left.1 q2Impl z ⟨a, n, fun _ _ => id⟩, fun z => q1Impl fun y l => AlgebraicNumbersMatrixIntermediate.aevalIdentityEqMvPolynomial (h y l).1.1 z⟩
  have φ : ∀ i, Φ (m.z i) ∈ C := fun i => c.2 fun y l => (b y _).symm ▸ (h y l).2.1.1 i
  obtain ⟨i, z⟩ := valuationEqOne_41 G u
  refine ⟨w, ⟨u, fun i => (k ⟨_, φ i⟩).1, ⟨i, detNeAlgebraMap (k ⟨_, φ i⟩).1 fun n => Set.disjoint_left.1 q2Impl ((k ⟨_, φ i⟩).2.1 n)
    ⟨onePointSubfield m V i, fun t => ((u _).2.2 t).ne z, fun y l t => ?_⟩⟩, fun i l => (k ⟨_, c.2 fun y t => constantCoeffIff ((h y t).2.2 i l)⟩).2.2
      (q1Impl fun y t => (h y t).2.2 i l)⟩, fun f a t => by_contra fun n => ((k ⟨f, c.2 fun y l => AlgebraicNumbersMatrixIntermediate.vMembership_2 (h y l).1.1 a⟩).2.2
        (q1Impl fun y l => valuationLtOne_10 (AlgebraicNumbersMatrixIntermediate.vMembership_2 (h y l).1.1 a) fun z => n ⟨y, l, z⟩)).ne t⟩
  obtain ⟨n, o⟩ := valuationEqOne_67 (h y l).2.1
  have := (h y l).2.2 i n
  simp only [map_sub, map_mul (T.ev y), map_pow (T.ev y)] at this
  exact (valuationIdentity_115 G.1.ne_zero this (c.1 (φ i) y l) ((h y l).1.1 n) ((b y _).symm ▸ o) t).1
theorem valuationInProof_38 (G : TwoFamGenSymData m V p) (i : m.subsemiringDep V m g) (u : m.valuationInProof V w) : m.valuationInProof V (bkImpl (T.ρ g) w) := fun a => by
  have ⟨_, _, _, _, K⟩ := G.2
  have b : ∀ a : m.A V ⊤, T.ι a.1 ∈ bkImpl (T.ρ g) w := fun a => iffIffValuation.2 (wMembership_2 u ((i.1 _).2 (m.topBound bot_le a.2)))
  refine ⟨b a, fun l => by_contra fun n => ?_, fun l => ?_⟩
  · obtain ⟨c, c1, c2, c3Impl⟩ := valuationEqAlgebraMap_3 G u (valuationIff_17.1 l)
    obtain ⟨e, e1, e2, e3Impl⟩ := algebraMapMemJ G bot_le u fMemBot c2
    have c0 : c ≠ 0 := fun z => n (by rw [show a = 0 from Subtype.ext ((T.ρ g).injective (by simpa [z] using c3Impl))]; exact zero_mem _)
    have := wMembership_2 u ((i.1 _).2 (submoduleMembership_18.2 (K.normedFieldEqNorm (f := T.ρ g⁻¹ (algebraMap AlgebraicNumbersImpl T.R c⁻¹ * e)) fun v t => yMemO (t.mvPolynomialIdentity n)
      (map_mul T.ι _ _ ▸ wMembership_2 t ((i.1 _).1 (by rw [map_mul, fIdentity_3]; convert e3Impl using 1; ring))))))
    have := small ((u.valuationIff_11 c).2 c1) this
    rw [fIdentity_3, ← map_mul, ← mul_assoc, ← map_mul, mul_inv_cancel₀ c0, map_one, one_mul] at this
    exact this.ne e2
  · obtain ⟨q, -, k⟩ := distLeAdd.T.valuationLtOne_4 (T.ι.comp (m.A V ⊤).subtype) _ b
    refine (k a).1 ((Ideal.span_le.2 ?_ : m.aevalIdentity_2 V ⊤ ≤ q) l)
    rintro a ⟨c, l, r⟩
    exact (k a).2 (valuationIff_17.2 (by rw [show (m.A V ⊤).subtype a = _ from r, AlgEquiv.commutes]; exact (u.valuationIff_11 c).2 l))
theorem evalIdentity_44 (a : f ∈ T.aevalEqU A) (l : γ ∈ A) (x : T.X) : T.ev (γ • x) f = T.ev x f := (congrArg _ (a γ l).symm).trans (T.algebraicNumbersIdentity γ f x)
theorem psiLeEq (G : TwoFamGenSymData m V p) (c : OverValuationCondition m V x I τ) (l : γ ∈ m.Γ) : OverValuationCondition m V (γ • x) I (τ.comp (T.ρ γ⁻¹)) :=
  ⟨c.1.smul l, c.2.1.imp fun a k => ⟨k.1, (evalIdentity_44 (m.fMembership_3 (arithmeticMemR G a I)) l x).symm ▸ k.2⟩,
    fun f => (c.2.2.1 _).trans (by simpa using smulInvSmulMulIdentityEq γ⁻¹ x f), fun b =>
      (congrArg τ (m.fMembership_2 _ _ (inv_mem l))).trans ((evalIdentity_44 (m.fMembership_2 (I b)) l x).symm ▸ c.2.2.2 b)⟩

end PureShimura.FrobeniusCongruences
