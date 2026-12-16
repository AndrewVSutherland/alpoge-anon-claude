import P.IntegralShimuraModels.FrobeniusCongruences.Trans

set_option autoImplicit false
noncomputable section
namespace PureShimura.FrobeniusCongruences
open MvPowerSeries IsLocalRing PureShimura.GradedRingModels PureShimura.IntegralExpansions PureShimura.IntegralExpansions.P PureShimura.HeckeFrobenius
open PureShimura.GradedRingModels.subgroupInProof hiding X ext
open LieSubmoduleSubmoduleCondition_2 (valuationSubringTotalDegree modularFormInProof)
variable {T : subgroupInProof} {m : T.AlgebraicNumbersMatrixIntermediate} {V : ValuationSubring ℂ} {p j N : ℕ} {e f : T.R} {w w' : ValuationSubring T.Ω} {A H : Subgroup T.G}
  {g β γ : T.G} {s s' : ℂˣ} {Φ Φ' : valuationSubringArithmeticAction T} {x y : T.X} {I : toLexInProof m} {τ : matrixInProof_7 T} {𝓗 : Set T.G}

theorem subringValuation (G : TwoFamGenSymData m V p) (b : endInProof m V p s g Φ x I τ) (W : submoduleInProof_3 m V τ w) : ValuationSubringValuationMemMvData m V p Φ w :=
  ⟨W.1, fun i => (W.2 _ (b.fr i).1).1, ⟨I 0, valuationEqOne_84 W (b.fr _).1 (by rw [b.isMaximalIffAlgebraMap.1.2.2.1, b.pb.1, b.pb.2]; exact evalEqZero_11 G b.isMaximalIffAlgebraMap.1)⟩,
    fun i l => (W.2 _ (subringInProof_111 ((b.fr i).2 l))).2.2 ((b.fr i).2 l)⟩
theorem idealEqLog (grImpl : FinrankValuationConditionCondition) (G : TwoFamGenSymData m V p) (u : m.valuationInProof V w) (β : T.G) : ∃ s Φ, PbImpl s β Φ ∧ (∀ i, T.ι (Φ (m.z i)) ∈ w) ∧
    ∃ i, w.valuation (T.ι (Φ (m.z i))) = 1 := by
  obtain ⟨i, z⟩ := valuationEqOne_41 G u
  obtain ⟨-, _, _, _, -, G⟩ := G
  obtain ⟨l, analyticAtInProof, l1⟩ := evalIff w (fun i => T.ι (T.ρ β⁻¹ (m.z i))) ⟨i, by simpa using (valuationIffCoeff.1 z).1⟩
  obtain ⟨c, e⟩ := G.val u (T.ι (T.ρ β⁻¹ (m.z l)))⁻¹
  have c0 : (c : ℂ) ≠ 0 := fun t => analyticAtInProof (by simpa [show c = 0 from Subtype.ext t] using e)
  obtain ⟨Φ, b⟩ := (grImpl T).2.2 (.mk0 _ c0) β c.2
  have k : ∀ i, w.valuation (T.ι (Φ (m.z i))) = w.valuation (T.ι (T.ρ β⁻¹ (m.z i)) / T.ι (T.ρ β⁻¹ (m.z l))) := fun i => by
    rw [show Φ (m.z i) = T.ρ β⁻¹ (m.z i) * algebraMap AlgebraicNumbersImpl T.R c from fIdentity_2 fun x => by
      rw [b, AlgebraicNumbersMatrixIntermediate.renameEqAeval, map_mul, smulInvSmulMulIdentityEq, inv_inv, AlgHom.commutes, mul_comm]; rfl, map_mul, map_mul, ← e, ← map_mul, div_eq_mul_inv]
  exact ⟨_, Φ, b, fun i => (w.valuation_le_one_iff _).1 (k i ▸ le1Impl (l1 i)), l, by rw [k, div_self analyticAtInProof, map_one]⟩
theorem submoduleZModEqAlg (B : valuationSubringTotalDegree m.Γ 𝓗 N) : ∃ R : Finset T.G, ∀ β ∈ 𝓗, ∃ r ∈ R, r * β⁻¹ ∈ m.Γ := by
  obtain ⟨-, S, -, k⟩ := B
  have := fun t => haveISubgroupOf_2 (m := m) le_rfl (mulAssocSubgroupMem m.op.1 t)
  refine ⟨(S.finite_toSet.biUnion fun t _ => Set.finite_range fun q : PosLinMonLinData m.Γ (cjImpl t m.Γ) => t * (q.out : T.G)⁻¹).toFinset, fun β b => ?_⟩
  obtain ⟨t, t1, t2⟩ := k β b
  obtain ⟨a, e⟩ := QuotientGroup.mk_out_eq_mul ((cjImpl t m.Γ).subgroupOf m.Γ) ⟨_, inv_mem t2⟩
  refine ⟨_, (Set.Finite.mem_toFinset _).2 (Set.mem_biUnion t1 ⟨(⟨_, inv_mem t2⟩ : m.Γ), rfl⟩), ?_⟩
  beta_reduce
  rw [e]
  simpa [mul_assoc] using inv_mem (show t * a.1.1 * t⁻¹ ∈ m.Γ from a.2)
theorem modularFormInProof_18 {y' : T.X} (h : modularFormInProof m V p y y') (a : γ ∈ m.Γ) (b : β ∈ m.Γ) : modularFormInProof m V p (γ • y) (β • y') :=
  ⟨h.1.smul a, h.2.imp fun _ k i => by rw [evalIdentity_44 (m.fMembership_2 i) a, evalIdentity_44 (m.fMembership_2 i) b]; exact k i⟩

theorem mvPolynomialLeValuationSubring (grImpl : FinrankValuationConditionCondition) (normedFieldEqNorm : cardOnePoint) (ge : SubfieldSubringCondition) (ijImpl : ValuationSubringAevalCondition) : UniformBoundsImpl := by
  classical
  intro T m V p G 𝓗 δ s Φ x I τ B a b
  obtain ⟨w, W, -⟩ := valuationIffSubring ijImpl G b.isMaximalIffAlgebraMap.1
  have F := subringValuation G b W
  replace b := b.pb.1
  have J := F.isIntegralAdjoin ge ijImpl G b
  have D := F.mulEqSubring G (logLeFinrank B a).1 b J
  obtain ⟨e, S⟩ := D.totalDegreeEqAeval_2 W.1 (subringMembership_14 δ) inf_le_left
  obtain ⟨R, hR⟩ := submoduleZModEqAlg B
  choose d f f1 f2 f3Impl f4 using fun r : T.G => show ∃ d, ∃ f ∈ m.B V ⊥, T.matrixInProof_16 d f ∧ w.valuation (T.ι f) = 1 ∧ ∀ y,
      V.valuation (T.ev y f) = 1 → r ∈ 𝓗 → modularFormInProof m V p y (r • y) → r * δ⁻¹ ∈ m.Γ by
    obtain ⟨s', Φ', b', o, u⟩ := idealEqLog grImpl G W.1 r
    by_cases n : ∀ i l : m.κ, w.valuation (T.ι (continuousAtGt p Φ' i l)) < 1
    · refine ⟨0, 1, one_mem _, by simpa using matrixAlgebraMap 1, by simp, fun _ _ k _ => ?_⟩
      obtain ⟨γ, l, q, y⟩ := toPIdentity G B a k b b' J (ValuationSubringValuationMemMvData.isIntegralAdjoin ge ijImpl G b' ⟨W.1, o, u, n⟩)
      simpa [mul_assoc] using mul_mem q (inv_mem (show δ * γ * δ⁻¹ ∈ m.Γ from
        (D γ l fun j f r d => y j f (m.valuationBound_12.1 r).1 d (wMembership_2 W.1 r)).2))
    obtain ⟨i, l, n⟩ : ∃ i l : m.κ, ¬ w.valuation (T.ι (continuousAtGt p Φ' i l)) < 1 := by simpa only [not_forall] using n
    choose k t t1 t2 t3Impl univPiFinset using fun i => evalLePow_2 G bot_le W.1 fMemBot (o i) ((matrixInProof_237 b').2 (m.z1Impl i))
    have q : ∀ i, (∏ i, t i) * Φ' (m.z i) ∈ m.B V ⊥ := fun i => by
      rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), mul_assoc]; exact mul_mem (prod_mem fun i _ => t1 i) (univPiFinset i)
    have z := fun i => pow_mem (m.topBound (V := V) bot_le (m.lamMembership V i)) p
    have v : (∏ i, t i) * continuousAtGt p Φ' i l ∈ m.B V ⊥ := by
      rw [mul_sub, ← mul_assoc, ← mul_assoc]; exact sub_mem (mul_mem (q i) (z l)) (mul_mem (q l) (z i))
    exact ⟨_, _, v, totalDegreeLeC (matrixMembership_11 _ fun i _ => t2 i) (matrixMembership_20 b' i l).1, detNeAlgebraMap (wMembership_2 W.1 v) (by rwa [map_mul, valuationIdentity_26 (by simp [t3Impl])]),
      fun y u _ h => ((valuationLtOne_62 G.1.ne_zero b' h (fun i => AlgebraicNumbersMatrixIntermediate.vMembership_2 h.1.1 (q i)) i l).ne u).elim⟩
  obtain ⟨N, matrixInProof_52⟩ := S.primrecGtEncode G normedFieldEqNorm b F
  obtain ⟨i, u⟩ := F.one
  obtain ⟨j, argInProof⟩ := S.dg
  have P := prod_mem (t := R) fun r _ => f1 r
  obtain ⟨h, h1, h2, h3, h4⟩ := transitionMapImpl le_rfl (mul_mem (mul_mem (constantZeroImpl S.mem) (matrixInProof_52 i)) P) T.ι (fun _ => wMembership_2 W.1) (by simp [S.one, u, f3Impl])
  obtain ⟨k, h3⟩ := h3 _ (totalDegreeLeC (totalDegreeLeC argInProof (totalDegreeLeC (diagonalIdentity argInProof N) ((matrixInProof_237 b).2 (m.z1Impl i)))) (matrixMembership_11 R fun r _ => f2 r))
  refine ⟨k, ⟨h, fMemTop G (constantZeroImpl h1) (m.valuationBound_12.1 h1).1⟩, h3, fun t => ((W.1 _).2.2 t).ne h2, fun y o v => ?_⟩
  obtain ⟨γ, l, v⟩ : ∃ γ ∈ m.Γ, V.valuation (T.ev (γ • y) (e * (e ^ N * Φ (m.z i)) * ∏ r ∈ R, f r)) = 1 := by_contra fun n =>
    (show V.valuation _ < 1 from h4 (addSubmonoidInProof_10 (T.ev y : T.R →+* ℂ) V) fun γ l t r => show V.valuation (T.ev y _) < 1 by
      rw [map_mul, smulInvSmulMulIdentityEq]
      exact small (valuationLtOne_10 (AlgebraicNumbersMatrixIntermediate.vMembership_2 (o.smul (inv_mem l)).1 (mul_mem (mul_mem (constantZeroImpl S.mem) (matrixInProof_52 i)) P)) fun z => n ⟨_, inv_mem l, z⟩)
        (AlgebraicNumbersMatrixIntermediate.vMembership_2 o.1 r)).ne v
  replace o := o.smul l
  have t := fun f (r : f ∈ m.B V ⊥) => AlgebraicNumbersMatrixIntermediate.vMembership_2 o.1 r
  rw [map_mul (T.ev _), map_mul (T.ev _)] at v
  obtain ⟨v1, v3⟩ := valuationIdentity_14 (mul_mem (t _ (constantZeroImpl S.mem)) (t _ (matrixInProof_52 i))) (t _ P) v
  obtain ⟨v1, v2⟩ := valuationIdentity_14 (t _ (constantZeroImpl S.mem)) (t _ (matrixInProof_52 i)) v1
  refine ⟨γ, l, ?_, fun β k y1Impl => ?_⟩
  · obtain ⟨I', τ', c⟩ := (ijImpl T m V p G _).1 o
    replace v2 : V.valuation (T.ev (γ • y) (Φ (m.z i))) = 1 := by simpa [v1] using v2
    have := modularFormInProof_18 (y' := δ • γ • y) ⟨o, s * T.ev (γ • y) (m.z i) ^ p / T.ev (γ • y) (Φ (m.z i)), fun n => by
      have := (valuationIffCoeff.1 v2).1
      rw [← valuationIdentity_26 v2]
      convert (S.integrableGt G normedFieldEqNorm ijImpl c v1 (matrixMembership_20 b n i).2 (constantCoeffIff (F.fr n i))).2 (F.fr n i) 0 using 2
      rw [coeff_zero_eq_constantCoeff, c.2.2.1, map_sub, map_mul, map_mul, map_pow, map_pow, b _ (m.z n), AlgebraicNumbersMatrixIntermediate.renameEqAeval]
      field_simp⟩ (inv_mem l) (one_mem _)
    simpa [mul_smul] using this
  have k := (B.1 β k _ (inv_mem l)).2
  obtain ⟨r, r1, r2⟩ := hR _ k
  rw [← Finset.mul_prod_erase R f r1, map_mul (T.ev _)] at v3
  have := f4 r _ (valuationIdentity_14 (t _ (f1 r)) (t _ (prod_mem fun r _ => f1 r)) v3).1 (by simpa [mul_assoc] using (B.1 _ k _ r2).1)
    (by simpa [mul_smul] using modularFormInProof_18 y1Impl l r2)
  simpa [mul_assoc] using mul_mem (inv_mem r2) this

theorem mulIdentity_1127 (b : PbImpl s g Φ) (b' : PbImpl s' g Φ') (i l : m.κ) : Φ (m.z i) * Φ' (m.z l) = Φ (m.z l) * Φ' (m.z i) := fIdentity_2 fun x => by
  simp only [map_mul, b _ _, b' _ _, AlgebraicNumbersMatrixIntermediate.renameEqAeval]; ring
theorem valuationIdentity_10 (G : TwoFamGenSymData m V p) (l : m.subringInProof A) (le : H ≤ m.Γ) (u : m.valuationInProof V w) (u' : m.valuationInProof V w')
    (h : ∀ f ∈ m.B V H, w'.valuation (T.ι f) < 1 → w.valuation (T.ι f) < 1) : ∃ γ ∈ H, ∀ f ∈ T.aevalEqU A,
      (w.valuation (T.ι f) < 1 → w'.valuation (T.ι (T.ρ γ⁻¹ f)) < 1) ∧ (w.valuation (T.ι f) = 1 → w'.valuation (T.ι (T.ρ γ⁻¹ f)) = 1) := by
  classical
  have := haveISubgroupOf_2 le l.op
  have := Fintype.ofFinite (PosLinMonLinData H A)
  choose P colIdentityMemValuationSubring BinaryPolynomialImpl using fun q : PosLinMonLinData H A => distLeAdd.T.valuationLtOne_4 ((T.ι.comp (T.ρ q.out : T.R →+* T.R)).comp (m.B V A).subtype) w
    fun b => wMembership_2 u (mvPowerSeries_11 (le q.out.2) b.2)
  obtain ⟨Q, -, valuationSubringInProof_4⟩ := distLeAdd.T.valuationLtOne_4 (T.ι.comp (m.B V A).subtype) w' fun b => wMembership_2 u' b.2
  obtain ⟨q, -, k⟩ := (Ideal.subset_union_prime_finite (Set.finite_univ (α := PosLinMonLinData H A)) (f := P) (1 : H) (1 : H) (fun i _ _ _ => colIdentityMemValuationSubring i)
      (I := Q)).1 fun b r => by_contra fun n => by
    have a := (m.valuationBound_12.1 b.2).1
    have t := fun q : PosLinMonLinData H A => mvPowerSeries_11 (le q.out.2) b.2
    refine (h (∏ q : PosLinMonLinData H A, T.ρ q.out b.1) (m.valuationBound_12.2 ⟨by simpa [Polynomial.coeff_zero_prod] using outMembership a 0,
      submoduleMembership_18.1 (prod_mem fun q _ => t q)⟩) ?_).ne ?_
    · rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ ((1 : H) : PosLinMonLinData H A)), outEqF a, map_mul]
      exact small ((valuationSubringInProof_4 b).1 r) (wMembership_2 u' (prod_mem fun q _ => t q))
    · rw [map_prod, map_prod]
      exact Finset.prod_eq_one fun q _ => detNeAlgebraMap (wMembership_2 u (t q)) fun z => n (Set.mem_biUnion trivial ((BinaryPolynomialImpl q b).2 z))
  have a := inv_mem (le q.out.2)
  have k1Impl : ∀ f ∈ m.B V A, w.valuation (T.ι f) = 1 → w'.valuation (T.ι (T.ρ (q.out : T.G)⁻¹ f)) = 1 := fun f b t => detNeAlgebraMap (wMembership_2 u' (mvPowerSeries_11 a b))
    fun z => ((BinaryPolynomialImpl q _).1 (k ((valuationSubringInProof_4 ⟨_, l.adjoinLeSubmodule V a b⟩).2 z))).ne ((congrArg (fun y => w.valuation (T.ι y)) (fIdentity_3 _ f)).trans t)
  refine ⟨q.out, q.out.2, fun f b => ⟨fun t => ?_, fun t => ?_⟩⟩
  · obtain ⟨c, c1, c2, c3Impl⟩ := valuationEqAlgebraMap_3 G u t
    obtain ⟨e, e1, e2, e3Impl⟩ := algebraMapMemJ G l.le u ((subgroupRingAut A).mul_mem ((subgroupRingAut A).algebraMap_mem _) b) c2
    rw [c3Impl, map_mul, map_mul, AlgEquiv.commutes]
    exact small ((u'.valuationIff_11 c).2 c1) (yMemO (k1Impl e e1 e2) (by rw [← map_mul, ← map_mul]; exact wMembership_2 u' (mvPowerSeries_11 a e3Impl)))
  · obtain ⟨e, e1, e2, e3Impl⟩ := algebraMapMemJ G l.le u b (oMembership_3 t)
    rw [← valuationIdentity_26 (k1Impl e e1 e2), ← map_mul T.ι, ← map_mul]; exact k1Impl _ e3Impl (by simp [e2, t])

theorem colIdentitySubringValuation (grImpl : FinrankValuationConditionCondition) (ge : SubfieldSubringCondition) (ijImpl : ValuationSubringAevalCondition) (etaleLam : SubringIsDomainCondition) (cn : MatrixSubringCondition_6) : MatrixIsUnitCondition_2 := by
  rintro T m V p G 𝓗 δ s Φ x I τ s' Φ' y I' τ' B a colIdentity b' c ⟨u, -, -, -, h⟩ σ Ψ A algebraMapIdentity_5 mvPolynomialBound_2 lv eA
  obtain ⟨w, W, -⟩ := valuationIffSubring ijImpl G colIdentity.isMaximalIffAlgebraMap.1
  obtain ⟨w', W', k⟩ := valuationIffSubring ijImpl G c
  have F := subringValuation G colIdentity W
  have b := colIdentity.pb.1
  have t := c.2.2.1
  have z := evalEqZero_11 G c
  set i := I' 0
  have zp := fun l => (powMembership_20 (valuationLtOne_28 G) ((ijImpl T m V p G y).2 I' τ' c (onePointSubfield m V l)).1).1
  have n : τ' (Φ (m.z i)) * (τ' (Φ (m.z i)))⁻¹ = 1 := MvPowerSeries.mul_inv_cancel _ fun e => (h i 0).ne (by
    rw [t, b, AlgebraicNumbersMatrixIntermediate.renameEqAeval, mul_eq_zero_iff_left s.ne_zero] at e
    simp [t, b' _ _, AlgebraicNumbersMatrixIntermediate.renameEqAeval, e, z])
  obtain ⟨u, h⟩ : ∃ u, ∀ l, subringInProof_5 V (u * τ' (Φ (m.z l)) - τ' (m.z l) ^ p) := ⟨u * τ' (Φ' (m.z i)) * (τ' (Φ (m.z i)))⁻¹, fun l => by
    have := congrArg τ' (mulIdentity_1127 b b' i l)
    simp only [map_mul] at this
    convert h l using 2
    linear_combination u * τ' (Φ' (m.z l)) * n - u * (τ' (Φ (m.z i)))⁻¹ * this⟩
  have h1 : ∀ l, subringInProof_21 V (u * τ' (Φ (m.z l))) := fun l => sub_add_cancel (u * _) _ ▸ fun a => add_mem (subringInProof_111 (h l) a) (zp l a)
  have h0 : ∀ l, V.valuation (constantCoeff u * T.ev y (Φ (m.z l)) - T.ev y (m.z l) ^ p) < 1 := fun l => by simpa [t] using h l 0
  have h2 : V.valuation (constantCoeff u * T.ev y (Φ (m.z i))) = 1 := isOpenMemTarget (by simp [z]) (h0 i)
  have i0 : T.ι (Φ (m.z i)) ≠ 0 := fun e => by simp [show Φ (m.z i) = 0 from injectiveInProof_4 (e.trans (map_zero _).symm)] at h2
  obtain ⟨s₁, Φ₁, b₁, o, v⟩ := idealEqLog grImpl G W'.1 δ
  have F₁ : ValuationSubringValuationMemMvData m V p Φ₁ w' := ⟨W'.1, o, v, fun l n => by
    have : subringInProof_5 V (u * τ' (continuousAtGt p Φ l n)) := by
      convert subringInProof_67 (mulMemNonunits (h l) (zp n)) (mulMemNonunits (h n) (zp l)) using 1
      simp only [map_sub, map_mul, map_pow, onePointSubfield]; ring
    convert qNeAeval (o i) ((k _ _ u (subringInProof_111 this) (h1 i) (iffAevalIffNsmulMem (by simpa [t] using h2))).2 this) using 2
    rw [← mul_div_assoc, eq_div_iff i0, ← map_mul, ← map_mul]
    exact congrArg _ (by linear_combination m.z n ^ p * mulIdentity_1127 b b₁ i l - m.z l ^ p * mulIdentity_1127 b b₁ i n)⟩
  obtain ⟨N, le, l⟩ := m.subringInProof_39 ((T.up A lv.1).2.1 _ (mulAssocSubgroupMem lv.1 δ))
  obtain ⟨γ, g1, g2⟩ := valuationIdentity_10 G l (H := m.Γ ⊓ cjImpl δ m.Γ) inf_le_left W.1 W'.1 fun f r q => valuationLtOne_43 T.ι fun j => starIdentity G (logLeFinrank B a).1 b b₁
    (F.isIntegralAdjoin ge ijImpl G b) (F₁.isIntegralAdjoin ge ijImpl G b₁) (m.valuationBound_12.1 (AlgebraicNumbersMatrixIntermediate.gamMembership r j)).1 (matrixGam f j) (wMembership_2 W.1 (AlgebraicNumbersMatrixIntermediate.gamMembership r j)) (grw W'.1 r q j)
  obtain ⟨valuationEqOne_22, existsMulAutConj⟩ := cn T m V p G 1 s δ Φ x I τ σ Ψ A (by rwa [pow_one]) (by rwa [pow_one]) mvPolynomialBound_2 lv eA
  replace etaleLam := (etaleLam T m V p G A lv.1 lv.2.1 eA).1
  have c₁ := psiLeEq G c g1.1
  have φ : ∀ l, T.ρ γ⁻¹ (Φ (m.z l)) = Φ (m.z l) := fun l => subEqZeroMatrixMembershipEq b (m.fMembership_2 l) _ (inv_mem g1)
  let r : ℂˣ := .mk0 _ (left_ne_zero_of_mul (valuationIffCoeff.1 h2).1)
  have e : ∀ l, T.ev (r • s • δ • γ • y) (m.z l) = constantCoeff u * T.ev y (Φ (m.z l)) := fun l => by
    rw [AlgebraicNumbersMatrixIntermediate.renameEqAeval, ← b, evalIdentity_44 (subEqZeroMatrixMembershipEq b (m.fMembership_2 l)) g1]; rfl
  have pt : ∀ y', (∀ l, V.valuation (T.ev y' (m.z l) - T.ev y (m.z l) ^ p) < 1) → m.Pt V y' := fun y' q => AlgebraicNumbersMatrixIntermediate.supportIff.2
    ⟨fun l => sub_add_cancel (T.ev y' _) _ ▸ add_mem (constantCoeffIff (q l)) (pow_mem (c.1.1 l) p),
      (AlgebraicNumbersMatrixIntermediate.supportIff.1 c.1).2.imp fun _ d => ⟨d.1, fun l v => isOpenMemTarget (by simp [d.2 l v]) (q l)⟩⟩
  have o := pt _ fun l => (e l).symm ▸ h0 l
  obtain ⟨I₂, τ₂, c₂⟩ := (ijImpl T m V p G _).1 o
  refine ⟨γ, g1, fun y' mv q => ⟨r * s, ?_⟩⟩
  rw [mul_smul]
  refine ⟨o, pt _ fun l => ?_, fun f d => ?_⟩
  · have := q _ (m.topBound lv.2.1 (m.lamMembership V l))
    rwa [← mv _ (wMemSubmodule lv.2.1 (m.fMembership_2 l)), mvPolynomialBound_2.2.1, evalIdentity_44 (m.fMembership_2 l) g1.1] at this
  obtain ⟨f, rfl⟩ := Ψ.surjective f
  rw [fEqRange f, map_sum, map_sum, map_sum, ← Finset.sum_sub_distrib]
  refine V.valuation.map_sum_lt one_ne_zero fun j _ => ?_
  have d : co f j ∈ m.B V A := AlgebraicNumbersMatrixIntermediate.gamMembership ((valuationEqOne_22 f).1 d) j
  have disjointCen : T.matrixInProof_16 j (co f j) := matrixGam f j
  generalize co f j = f at d disjointCen ⊢
  have d' := (valuationEqOne_22 f).2 d
  have hDisjointCenIdentity_2 := mvPolynomialBound_2.1.2.1 j f disjointCen
  have valuationSubringValuation := fun l => wMemSubmodule (le.trans (inf_le_inf lv.2.1 (Subgroup.comap_mono lv.2.1))) (subEqZeroMatrixMembershipEq (H := m.Γ) b (m.fMembership_2 l))
  have D := (existsMulAutConj j f d disjointCen).2 i
  rw [pow_one] at D
  have D := (g2 _ ((subgroupRingAut N).sub_mem ((subgroupRingAut N).mul_mem ((subgroupRingAut N).pow_mem (wMemSubmodule l.le (m.fMembership_2 i)) _) (wMemSubmodule le (subEqZeroMatrixMembershipEq b (m.valuationBound_12.1 d').1)))
    ((subgroupRingAut N).mul_mem ((subgroupRingAut N).pow_mem (valuationSubringValuation i) j) ((subgroupRingAut N).pow_mem (wMemSubmodule (le.trans inf_le_left) (m.valuationBound_12.1 d).1) p)))).1
    ((W.2 _ (subringInProof_111 D)).2.2 D)
  have U := (g2 _ (valuationSubringValuation i)).2 (F.valuationEqOne_12 (W.1.mvPolynomialIdentity (a := onePointSubfield m V i) fun v => (AlgebraicNumbersMatrixIntermediate.aevalIdentityEqMvPolynomial c.1.1 v).ne z))
  rw [φ] at U
  have finrankEqSubmodule := fun {F : matrixInProof_9 T ℂ} (h : subringInProof_21 V F) n => subringIffSubtype.2 (pow_mem (subringIffSubtype.1 h) n)
  have := (k (T.ρ γ⁻¹ (m.z i ^ (p * j) * Φ (Ψ f) - Φ (m.z i) ^ j * f ^ p)) (Φ (m.z i) ^ j) (u ^ j) (by
    convert subringInProof_93 (subringInProof_79 (finrankEqSubmodule (zp i) j) ((subgroupBound G b c₁.2.2.1 (t := r) (μ := u) rfl c₂ hDisjointCenIdentity_2 (etaleLam _ _ _ c₂ _ d')).1 fun l => by
      simpa [φ, mul_comm, -map_inv] using h1 l)) (subringInProof_79 (finrankEqSubmodule (h1 i) j) (finrankEqSubmodule (etaleLam _ _ _ c₁ f d) p)) using 1
    simp only [map_sub, map_mul, map_pow, onePointSubfield, φ, m.fMembership_2 i _ (inv_mem g1.1), show ∀ a, τ'.comp (T.ρ γ⁻¹) a = τ' (T.ρ γ⁻¹ a) from fun _ => rfl]; ring)
    (by simpa [mul_pow] using finrankEqSubmodule (h1 i) j) (iffAevalIffNsmulMem (by rw [map_pow, ← mul_pow, map_pow, map_pow, map_mul, t, h2, one_pow]))).1
    (by rw [map_div₀, map_pow, map_pow, U, one_pow, div_one]; exact D) 0
  obtain ⟨ν, hν⟩ := sub_dvd_pow_sub_pow (⟨_, oMembership_3 h2⟩ : V) (⟨_, c.1.1 i⟩ ^ p) j
  have z : V.valuation (T.ev y (m.z i) ^ (p * j)) = 1 := by simp [z]
  rw [mv f (m.valuationBound_12.1 d).1, ← valuationIdentity_26 z]
  convert V.valuation.map_sub_lt (V.valuation.map_add_lt this (small (small (h0 i) ν.2) (pow_mem (AlgebraicNumbersMatrixIntermediate.vMembership_2 c₁.1.1 d) p)))
    (qNeAeval (oMembership_3 z) (q f d)) using 2
  replace hν := congrArg Subtype.val hν
  simp only [coeff_zero_eq_constantCoeff, map_sub, map_mul, map_pow, t, φ, m.fMembership_2 i _ (inv_mem g1.1), smulInvSmulMulIdentityEq, inv_inv, b _ (Ψ f),
    show T.ev (r • _) _ = _ from hDisjointCenIdentity_2 r _, AddSubgroupClass.coe_sub, MulMemClass.coe_mul, SubmonoidClass.coe_pow, r, Units.val_mk0] at hν ⊢
  linear_combination T.ev (γ • y) f ^ p * hν

end PureShimura.FrobeniusCongruences
