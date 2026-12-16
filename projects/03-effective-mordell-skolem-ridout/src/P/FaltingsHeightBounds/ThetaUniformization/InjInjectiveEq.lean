import P.EffectiveAbelianVarieties.QExpansionSystems.MorSubgroupEq
import P.EffectiveAbelianVarieties.RationalPeriodLattices.ValuationIdentityNeForm
import P.EffectiveAbelianVarieties.ThetaValueIntegrality.IdealMvPolynomialCutMoveDataTor
import P.EffectiveAbelianVarieties.RiemannForms.Factorial

namespace ExplicitAbelianVarieties

open ThetaCharacteristics.K AlgebraicNumberSetting AllData ComplexTori.T ChartsAndUniformization subgroupInProof_3 ThetaConstants ThetaConstants.repEqZero Matrix Filter Topology

variable {g m : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {σ : RingAut ℂ}

theorem smulApplySmulEqMul_5 (s : subringMvPolynomial Ω) {a a'} {d : ℂ} (h : ∀ b, σ (inlIdentity m Ω a b) = d * inlIdentity m Ω a' b) :
    RingAutCondition (periodPair m Ω) σ (mapsToIdentity Ω a) (mapsToIdentity Ω a') := by
  simp only [s.inlIdentityEqPow, Pi.smul_apply, smul_eq_mul, map_mul] at h
  exact ⟨_, funext fun b => ((eq_inv_mul_iff_mul_eq₀ ((map_ne_zero σ).2 (SpanBoundArithmeticActionCondition.valueNeZero _))).2 (h b)).trans (by
    rw [← mul_assoc d, ← mul_assoc]
    rfl)⟩

theorem botLt {k : ℕ} (k₀ : k ≠ 0) {z w} (h : RingAutCondition (periodPair (4 * k) Ω) σ z w) :
    RingAutCondition (periodPair 4 Ω) σ (k • z) (k • w) := by
  have lt (a : Fin 4) : k * a < 4 * k := by nlinarith [a.2, k₀.bot_lt]
  have sub (b : toLexInProof (Fin g) 4) : ∃ b', ∀ z, periodPair 4 Ω (k • z) b = periodPair (4 * k) Ω z b' := by
    refine ⟨(fun i => ⟨_, lt (b.1 i)⟩, fun i => ⟨_, lt (b.2 i)⟩), fun z => ?_⟩
    rw [periodPair, periodPair, show mvPolynomialEqAeval (m := 4 * k) _ = mvPolynomialEqAeval b by ext <;> simp only [mvPolynomialEqAeval] <;> push_cast <;> field_simp,
      ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, smul_smul, Nat.cast_mul, mul_assoc]
  refine h.imp fun c hc => funext fun b => ?_
  obtain ⟨b', e⟩ := sub b
  rw [Pi.smul_apply, e, e]
  exact congrFun hc b'

theorem keySubmoduleEq {E : ℚ → AlgebraicNumbers} {θ : ZmultiplesCarrier (Fin g) → AlgebraicNumbers} (h : EvenSubmoduleCardZmultiplesData 2 E θ) {U : ZmultiplesCarrier (Fin g) →ₗ[ℚ] ZmultiplesCarrier (Fin g)} (m₀ : m ≠ 0)
    (hU : ∀ a, (2 * m ^ 2) • a ∈ ChartsAndUniformization.submoduleInProof_19 _ → U a - a ∈ ChartsAndUniformization.submoduleInProof_19 _) {a b} (ha : m • a ∈ ChartsAndUniformization.submoduleInProof_19 _) (hb : m • b ∈ ChartsAndUniformization.submoduleInProof_19 _) :
    E (subIsSymm (U a) (U b)) = E (subIsSymm a b) := by
  have key {a} (ha : m • a ∈ ChartsAndUniformization.submoduleInProof_19 (Fin g)) : ∃ y ∈ ChartsAndUniformization.submoduleInProof_19 _, U a = a + (2 * m) • y := by
    obtain ⟨b, rfl⟩ := aIdentity_19 (m := 2 * m) (by positivity) a
    exact ⟨_, hU b (by rwa [smul_smul, show m * (2 * m) = 2 * m ^ 2 by ring] at ha),
      by rw [smul_sub, add_sub_cancel, map_nsmul]⟩
  obtain ⟨x, hx, p⟩ := key ha
  obtain ⟨y, hy, q⟩ := key hb
  obtain ⟨r, -, e₁, -⟩ := PadicAlgClRingAutTheory.existsDotProduct ha hy
  obtain ⟨s, -, e₂, -⟩ := PadicAlgClRingAutTheory.existsDotProduct hx hb
  obtain ⟨t, -, e₃, -⟩ := PadicAlgClRingAutTheory.existsDotProduct hx hy
  rw [p, q, ← mul_one (E (subIsSymm a b)), ← mulEqOne_87 h (r + s + 2 * m ^ 2 * t), ← h.add]
  congr 1
  simp only [AddSubAssocZsmulOneTheory.smulSndEq, map_add, map_nsmul, LinearMap.smul_apply, LinearMap.add_apply] at e₁ e₂ e₃ ⊢
  simp only [nsmul_eq_mul] at e₁ e₂ ⊢
  push_cast
  linear_combination 2 * e₁ + 2 * e₂ + 4 * m ^ 2 * e₃

variable {K : snocLast} {A : OverSpecGrpGaloisData K} {e : AlgebraicNumbers →+* ℂ} {j : V (Fin g) →+ EncArrTopEncData A e} {hσ : ∀ z ∈ K, σ (e z) = e z}

open CategoryTheory in
theorem existsSymmApplyEqMapNsmul (t : subringInProof_7 A Ω j) {n : ℕ} {a'} (h : j (n • a') = 0) : ∃ a, j (n • a) = 0 ∧ cjImpl A hσ (j a) = j a' := by
  obtain ⟨a, ha⟩ := t.gEqInl (cjImpl A (σ := σ.symm) (fun z m => σ.symm_apply_eq.2 (hσ z m).symm) (j a'))
  refine ⟨a, by rw [map_nsmul, ha, ← map_nsmul, ← map_nsmul, h, map_zero], ?_⟩
  rw [ha]
  refine AllData.Pt.ext ?_
  change AllData.specMapImpl (σ : ℂ →+* ℂ) ≫ AllData.specMapImpl (σ.symm : ℂ →+* ℂ) ≫ (j a').xIdentity_2 = _
  rw [← Category.assoc, ← AlgebraicGeometry.Spec.map_comp, ← CommRingCat.ofHom_comp]
  simp

theorem idealKey (t : subringInProof_7 A Ω j) (h : ∀ (n : ℕ) a a', n ≠ 0 → j (n • a) = 0 → cjImpl A hσ (j a) = j a' →
    RingAutCondition (periodPair 4 Ω) σ (mapsToIdentity Ω a) (mapsToIdentity Ω a')) {a a'} (p : cjImpl A hσ (j a) = j a') :
    RingAutCondition (periodPair 4 Ω) σ (mapsToIdentity Ω a) (mapsToIdentity Ω a') := by
  have s := t.sg
  obtain ⟨Λ, -, idealInProof_2⟩ := addSubgroupIff_3 s
  obtain ⟨P, hP⟩ := s.algebraMapEqAeval
  obtain ⟨q, hq⟩ := t.FinrankIdentityCondition_2 hσ (P a')
  have key : ∀ i l, q (P a') i * periodPair 4 Ω (P a') l = q (P a') l * periodPair 4 Ω (P a') i := fun i l => by
    have c1 := fun i l => ((continuousAt_pi.1 hq.self_of_nhds.1.continuousAt i).mul
      (continuousAt_pi.1 (idealInProof_2.diff (P a')).continuousAt l)).comp P.continuous.continuousAt
    refine tendsto_nhds_unique_of_frequently_eq (c1 i l) (c1 l i)
      (((mem_closure_iff_frequently.1 (denseIsRat a')).and_eventually
        (P.continuous.continuousAt.eventually hq)).mono fun b ⟨⟨n, v, n₀, r⟩, _, w⟩ => ?_)
    obtain ⟨k, k₀, hk⟩ := t.ker.2
    obtain ⟨b₀, z, y⟩ := existsSymmApplyEqMapNsmul (hσ := hσ) t (n := k * n) (a' := b) (by
      rw [mul_smul, ← Nat.cast_smul_eq_nsmul ℝ n, r, hk _ (addSubgroupIff.2 ⟨v, rfl⟩)])
    obtain ⟨d, hd⟩ := w _ _ y (by rw [hP])
    obtain ⟨c, hc⟩ := h _ _ _ (mul_ne_zero k₀ n₀) z y
    have d0 : d ≠ 0 := fun z => (lawMvPolynomialGt (inlIdentity_11 s) σ).ne b₀ (by rw [hd, z, zero_smul])
    have e1 := fun i => congrFun hd i
    have e2 := fun i => congrFun hc i
    simp only [s.inlIdentityEqPow, map_mul, e2, Pi.smul_apply, smul_eq_mul] at e1
    refine mul_left_cancel₀ d0 ?_
    simp only [Function.comp, Pi.mul_apply]
    rw [← mul_assoc, ← mul_assoc, ← e1, ← e1, hP]
    ring
  obtain ⟨d, hd⟩ := hq.self_of_nhds.2 a a' p (by rw [hP])
  obtain ⟨l, hl⟩ := Function.ne_iff.1 (s.valueNeZero_10 (m := 4) (by decide) four_ne_zero a')
  refine smulApplySmulEqMul_5 s (d := d * q (P a') l / inlIdentity 4 Ω a' l) fun i => ?_
  rw [congrFun hd i, div_mul_eq_mul_div, eq_div_iff hl, s.inlIdentityEqPow, ← hP]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [mul_assoc, mul_left_comm (q _ i), key, mul_left_comm _ (q _ l), ← mul_assoc]

theorem injInjectiveEq_2 [NumberField K] (t : subringInProof_7 A Ω j) (principal : ∀ l, j (weierstrassPIdentity l) = 0) {M : ℕ} (M₀ : M ≠ 0) (h8Impl : 8 ∣ M)
    (root : σ (ex (1 / 8)) = ex (1 / 8)) (fixed : ∀ P, (4 * M ^ 2) • P = 0 → cjImpl A hσ P = P) :
    (∀ b : toLexInProof (Fin g) M, σ (phaseInProof_2 b) = phaseInProof_2 b) ∧
      ∀ a a', cjImpl A hσ (j a) = j a' → RingAutCondition (periodPair M Ω) σ (mapsToIdentity Ω a) (mapsToIdentity Ω a') := by
  have s := t.sg
  obtain ⟨P, hP⟩ := s.algebraMapEqAeval
  obtain ⟨ε, hε⟩ := ThetaConstants.K.algebraicNumbersIdentity_2 e
  obtain ⟨_, _, X, π, factorialBoundIdentity, rfl, hπ⟩ := existsNumberField_3 t hε
  obtain ⟨γ, hγ⟩ := existsIsAlgClosureAlgebraicNumbers e hσ
  have inj := AllData.injectiveInProof_3 A (i := algebraMap K AlgebraicNumbers) e rfl
  have ker (a) : j a = 0 ↔ a ∈ addSubgroupInProof g := ⟨fun h => t.ker.1 h, fun h => (addSubgroupIff.1 h).elim fun l q => q ▸ principal l⟩
  have act (Q : AllData.MatrixMvPolynomialMatrixZeroLocus A) : cjImpl A hσ (AllData.Pt.map A e rfl Q) = AllData.Pt.map A e rfl (γ • Q) :=
    (subgroupRingAut.hIdentity_2 rfl _ _ (algebraMapIdentity_24 hσ) Q).trans (subgroupRingAut.hIdentity_2 (RingHom.ext fun z => (hγ z).symm) _ _ _ Q).symm
  have fix {n : ℕ} (d : n ∣ 4 * M ^ 2) (Q : AllData.MatrixMvPolynomialMatrixZeroLocus A) (h : n • Q = 0) : γ • Q = Q := inj ((act Q).symm.trans
    (fixed _ (d.elim fun c q => by rw [← map_nsmul, q, mul_nsmul, h, nsmul_zero, map_zero])))
  have zero (a) (h : a ∈ ChartsAndUniformization.submoduleInProof_19 _) : π (1 • a) = 0 := inj (by rw [one_smul, hπ, map_zero, ker, addSubgroupIffSubmodule]; exact h)
  obtain ⟨c, θ, minpolyIdentity, law⟩ := (factorialBoundIdentity.detNeAlgebraMap one_ne_zero zero).castGtNeSec
  replace law := law γ (factorialBoundIdentity.natDegreeEqQ one_ne_zero zero (e.injective (by rw [← hγ, hε]; simpa using root))
    (fix ((h8Impl.trans (dvd_pow_self M two_ne_zero)).mul_left 4)))
  have matrixInProof_21 := X.avImpl.matrixInProof_21 2 le_rfl
  have up {m n : ℕ} {a : ZmultiplesCarrier (Fin g)} (d : m ∣ n) (h : m • a ∈ ChartsAndUniformization.submoduleInProof_19 _) : n • a ∈ ChartsAndUniformization.submoduleInProof_19 _ :=
    d.elim fun c q => by rw [q, mul_nsmul]; exact nsmul_mem h c
  have one {N : ℕ} {U : ZmultiplesCarrier (Fin g) →ₗ[ℚ] ZmultiplesCarrier (Fin g)} (u : ∀ a, (4 * M ^ 2 * N) • a ∈ ChartsAndUniformization.submoduleInProof_19 _ → Unit →
      γ • π a = π (U a)) (a) (h : (4 * M ^ 2) • a ∈ ChartsAndUniformization.submoduleInProof_19 _) : U a - a ∈ ChartsAndUniformization.submoduleInProof_19 _ := factorialBoundIdentity.ker.1 (by
    rw [AddMonoidHom.mem_ker, map_sub, ← u a (up (dvd_mul_right _ _) h) (),
      fix dvd_rfl _ (by rw [← map_nsmul, ← zero _ h, one_smul]), sub_self])
  have c₀ : c ≠ 0 := (algebraicNumbersNeZero minpolyIdentity 0).elim fun _ => left_ne_zero_of_mul
  have mem (a) : mapsToIdentity X.Ω a ∈ addSubgroupInProof_3 X.Ω ↔ j a = 0 := by
    rw [ker, addSubgroupIff]
    exact ⟨fun ⟨l, q⟩ => ⟨_, P.injective (by rw [hP, ← q]; exact (inlEqFromCols _ l).symm)⟩,
      fun ⟨l, q⟩ => ⟨Sum.elim l.1 l.2, q ▸ (inlEqFromCols _ _).symm⟩⟩
  have rat {n : ℕ} (n₀ : n ≠ 0) {a} (h : j (n • a) = 0) : ∃ b, existsEncArr b = a := PadicAlgClRingAutTheory.xIdentity_7
    ((addSubgroupIff.1 ((ker _).1 h)).elim fun l q => ⟨n, l, n₀, (Nat.cast_smul_eq_nsmul ℝ n a).trans q⟩)
  have val (m a b) : inlIdentity m X.Ω (existsEncArr a) b = c * e (subIffIdeal m ε θ a b) := by
    rw [← RingAutSumUpdateOfMemTheory.intermediateFieldEqInlIdentity, ChartsAndUniformization.subIffIdeal, ChartsAndUniformization.subIffIdeal, map_mul, minpolyIdentity.ex, minpolyIdentity.polynomialMvPolynomial, mul_left_comm]
  have tor {m : ℕ} (h : Even m) (m₀ : m ≠ 0) : DimFinrankCondition e (addSubgroupInProof_3 X.Ω) (periodPair m X.Ω) :=
    have k := addSubgroupInProof_9 s h m₀
    ⟨k.1, k.2, k.4, k.3, k.5, fun z n n₀ q => by
      obtain ⟨a, rfl⟩ := P.surjective z
      rw [← map_nsmul, hP, mem] at q
      obtain ⟨a, rfl⟩ := rat n₀ q
      exact ⟨_ * c, subIffIdeal m ε θ a, hP ▸ ((eq_inv_smul_iff₀ (SpanBoundArithmeticActionCondition.valueNeZero _)).2 (s.inlIdentityEqPow m (existsEncArr a)).symm).trans
        (funext fun b => by rw [Pi.smul_apply, val]; exact (mul_assoc _ _ _).symm)⟩⟩
  have fin {m : ℕ} (h : Even m) (d : m ∣ M) (n : ℕ) (a a') (n₀ : n ≠ 0) (q : j (n • a) = 0)
      (p : cjImpl A hσ (j a) = j a') : RingAutCondition (periodPair m X.Ω) σ (mapsToIdentity X.Ω a) (mapsToIdentity X.Ω a') := by
    have m₀ := ne_zero_of_dvd_ne_zero M₀ d
    obtain ⟨a, rfl⟩ := rat n₀ q
    replace q := up (dvd_mul_left n (4 * M ^ 2)) (addSubgroupIffSubmodule_2.1 ((ker _).1 q))
    obtain ⟨U, ⟨-, u₁⟩, lamSubmodule⟩ := law (4 * M ^ 2 * n) (by positivity)
    refine (subIff_19 (tor h m₀) (smulApplySmulEqMul_5 s (a' := existsEncArr (U a)) (d := σ c / c) fun b => ?_)).2 (by
      rw [← hP, ← map_sub, hP, mem, map_sub, ← p, ← hπ, ← hπ, act]
      exact sub_eq_zero.2 (congrArg _ (lamSubmodule a q ()).symm))
    obtain ⟨y, y₁, y₂, y₃⟩ := addIdentity_110 matrixInProof_21 m₀ (fun x k => one lamSubmodule x
      (up (mul_dvd_mul (by decide) (pow_dvd_pow_of_dvd d 2)) k)) (NatCastPosMemZmultiplesIffTheory.castNeZeroFieldSimpMem m₀ b)
    have rNeEval := up ((d.trans (dvd_pow_self M two_ne_zero)).mul_left 4 |>.mul_right n) (NatCastPosMemZmultiplesIffTheory.castNeZeroFieldSimpMem m₀ b)
    have matrixInProof_10 : (4 * M ^ 2 * n) • m • a ∈ ChartsAndUniformization.submoduleInProof_19 _ := by rw [smul_comm]; exact nsmul_mem q m
    have valuationLtOne_3 := (intermediateFieldGt_2 s one_ne_zero).mapsToIdentity (m • U a + natDegreeEqEval b) y y₁
    beta_reduce at valuationLtOne_3
    rw [minpolyIdentity.polynomialMvPolynomial, minpolyIdentity.polynomialMvPolynomial, mul_left_comm, mul_right_inj' c₀, ← hε, ← map_mul, e.injective.eq_iff] at valuationLtOne_3
    rw [val, val, map_mul, hγ, div_mul_eq_mul_div, mul_div_assoc, mul_div_cancel_left₀ _ c₀, subIffIdeal, subIffIdeal, map_mul γ.1,
      (u₁ _ rNeEval).2 _ matrixInProof_10, (u₁ _ (by rw [smul_add]; exact add_mem matrixInProof_10 rNeEval)).1, map_add, map_nsmul, y₂, ← add_assoc, valuationLtOne_3,
      ← mul_assoc, ← matrixInProof_21.add, ← mul_one (ε (subIsSymm (natDegreeEqEval b) _)), ← y₃, ← matrixInProof_21.add]
    congr 4
    simp only [subIsSymm, Prod.fst_add, Prod.snd_add, add_dotProduct, dotProduct_comm (m • U a).1,
      dotProduct_comm (m • U a).2]
    ring
  have ev : Even M := even_iff_two_dvd.2 (.trans (by decide) h8Impl)
  refine ⟨fun b => ?_, fun a a' p => ?_⟩
  · have := NeZero.mk M₀
    obtain ⟨U, ⟨-, u₁⟩, lamSubmodule⟩ := law (4 * M ^ 2 * 1) (by positivity)
    have d : M ∣ 4 * M ^ 2 * 1 := ⟨4 * M, by ring⟩
    rw [show phaseInProof_2 b = e (ε (subIsSymm (natDegreeEqEval (b.1, 0)) (natDegreeEqEval (0, b.2)))) by
      simp [hε, phaseInProof_2, subIsSymm, natDegreeEqEval, mvPolynomialEqAeval, ofRealIdentity, dotProduct], hγ, (u₁ _ (up d (NatCastPosMemZmultiplesIffTheory.castNeZeroFieldSimpMem M₀ _))).2 _
      (up d (NatCastPosMemZmultiplesIffTheory.castNeZeroFieldSimpMem M₀ _)), keySubmoduleEq matrixInProof_21 M₀ (fun x k => one lamSubmodule x (up ⟨2, by ring⟩ k)) (NatCastPosMemZmultiplesIffTheory.castNeZeroFieldSimpMem M₀ _)
      (NatCastPosMemZmultiplesIffTheory.castNeZeroFieldSimpMem M₀ _)]
  obtain ⟨φ, hφ⟩ : ∃ φ, AddSubgroupCondition_3 (Λ := addSubgroupInProof_3 X.Ω) (periodPair M X.Ω) σ φ := by
    refine lab_2.existsZeroSmulEval (tor ev M₀) hγ (fun z n n₀ q => ?_) fun w w' n n₀ q q' => ?_
    · obtain ⟨a, rfl⟩ := P.surjective z
      obtain ⟨a', ha⟩ := t.gEqInl (cjImpl A hσ (j a))
      rw [← map_nsmul, hP, mem] at q
      exact ⟨_, hP ▸ fin ev dvd_rfl n _ _ n₀ q ha.symm⟩
    obtain ⟨a', rfl⟩ := P.surjective w
    obtain ⟨b', rfl⟩ := P.surjective w'
    rw [← map_nsmul, hP, mem] at q q'
    obtain ⟨a, ha, ha'⟩ := existsSymmApplyEqMapNsmul (hσ := hσ) t q
    obtain ⟨b, hb, hb'⟩ := existsSymmApplyEqMapNsmul (hσ := hσ) t q'
    refine ⟨P a, P b, ?_⟩
    rw [← map_add, ← map_add, hP]
    exact ⟨fin ev dvd_rfl n _ _ n₀ ha ha', fin ev dvd_rfl n _ _ n₀ hb hb', fin ev dvd_rfl n _ _ n₀
      (by rw [smul_add, map_add, ha, hb, add_zero]) (by rw [map_add, map_add, ha', hb', map_add])⟩
  have four := idealKey t (fin (by decide) (.trans (by decide) h8Impl)) p
  obtain ⟨k, rfl⟩ := (show 4 ∣ 8 by decide).trans h8Impl
  have k₀ := right_ne_zero_of_mul M₀
  obtain ⟨z, hz⟩ : ∃ z, k • z = mapsToIdentity X.Ω a :=
    ⟨(k : ℂ)⁻¹ • _, by rw [← Nat.cast_smul_eq_nsmul ℂ, smul_inv_smul₀ (Nat.cast_ne_zero.2 k₀)]⟩
  obtain ⟨w, hw⟩ := QuotientAddGroup.mk_surjective (φ z)
  rw [← hz] at four ⊢
  refine hφ _ _ ?_
  rw [QuotientAddGroup.mk_nsmul, map_nsmul, ← hw, ← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_iff_sub_mem]
  exact (subIff_19 (tor (by decide) four_ne_zero) (botLt k₀ (hφ _ _ hw.symm))).1 four

end ExplicitAbelianVarieties
