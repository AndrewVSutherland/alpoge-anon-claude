import P.IntegralShimuraModels.IntegralExpansions.QuotientGroupMvPowerSeries

set_option autoImplicit false
noncomputable section
namespace PureShimura.NumberFieldValuationCondition_2
open PureShimura.GradedRingModels PureShimura.GradedRingModels.subgroupInProof PureShimura.IntegralExpansions PureShimura.IntegralExpansions.P PureShimura.HeckeFrobenius MvPowerSeries IsLocalRing Matrix
open scoped Classical
variable {T : subgroupInProof} {m : T.AlgebraicNumbersMatrixIntermediate} {V : ValuationSubring ℂ} {y y' : T.X} {p : ℕ}

theorem valueEqZero_1150 {F κ : Type} [Field F] [Field κ] (φ : F →+* κ) (q : p.Prime) [CharP κ p] {y : κ} (a : y ^ p ∈ φ.range) (n : y ∉ φ.range)
    (c : Fin p → F) (e : ∑ i, φ (c i) * y ^ i.1 = 0) (i : Fin p) : c i = 0 := by
  let _ := φ.toAlgebra
  have := Fact.mk q
  obtain ⟨b, a⟩ := a
  have d := minpoly.eq_of_irreducible_of_monic (x := y) (X_pow_sub_C_irreducible_of_prime q (a := b) fun z o => n ⟨z, frobenius_inj κ p
    ((map_pow φ z p).symm.trans ((congrArg φ o).trans a))⟩) (by
      rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, sub_eq_zero]; exact a.symm) (Polynomial.monic_X_pow_sub_C b q.ne_zero)
  have l := linearIndependent_pow (K := F) y
  rw [← d, Polynomial.natDegree_X_pow_sub_C] at l
  exact Fintype.linearIndependent_iff.1 l c e i
theorem subringMembership_112 (ijImpl : ValuationSubringAevalCondition) (G : TwoFamGenSymData m V p) (h : m.Pt V y) (h' : m.Pt V y') (e : ∀ a ∈ m.A V ⊤, V.valuation (T.ev y a - T.ev y' a) < 1) :
    ∃ I τ τ', OverValuationCondition m V y I τ ∧ OverValuationCondition m V y' I τ' ∧ ∀ a ∈ m.A V ⊤, subringInProof_5 V (τ a - τ' a) := by
  obtain ⟨I, τ, addBound_2⟩ := (ijImpl T m V p G y).1 h
  obtain ⟨c, d, u⟩ := addBound_2.2.1
  have u' := (V.valuation.map_eq_of_sub_lt (((Valuation.map_sub_swap _ _ _).trans_lt (e _ (arithmeticMemR G c I))).trans_eq u.symm)).trans u
  obtain ⟨Θ, t⟩ := polynomialMvPolynomial T m V p G c d I (hNeInProof u).2
  obtain ⟨τ', k, k'⟩ := t.ev y' (hNeInProof u').1
  have hIns : OverValuationCondition m V y' I τ' := ⟨h', ⟨c, d, u'⟩, k⟩
  refine ⟨I, τ, τ', addBound_2, hIns, fun a q μ => ?_⟩
  obtain ⟨N, g, r, s⟩ := t.reg a μ
  have := V.valuation.map_sub_lt (e g (s q)) (valuationLtOne_16 (e _ (pow_mem (arithmeticMemR G c I) N)) (((ijImpl T m V p G y').2 I τ' hIns ⟨a, q⟩).1 μ))
  rwa [← coeffIdentity_91 G d (hNeInProof u).1 t addBound_2.2.2 a μ _ g r, ← k' a μ _ g r, sub_mul, sub_sub_sub_cancel_right, ← mul_sub, map_mul, map_pow, map_pow,
    u, one_pow, one_mul, ← map_sub] at this
theorem mulDistinct_16 {κ ι : Type} [Field κ] [Fintype ι] {r : m.A V ⊤ →+* κ} (h : mvPowerSeries r) (b : ι → κ) :
    ∃ d, r d ≠ 0 ∧ ∀ i, ∃ a, b i * r d = r a := by
  choose a d z e using fun i => mvPolynomialEqEval h (b i)
  exact ⟨∏ i, d i, (map_prod r _ _).trans_ne (Finset.prod_ne_zero_iff.2 fun i _ => z i), fun i =>
    (Finset.dvd_prod_of_mem d (Finset.mem_univ i)).elim fun c q => ⟨a i * c, by rw [q, map_mul, ← mul_assoc, e, map_mul]⟩⟩
theorem contDiffAtGtSum {σ ι : Type} {s : Finset ι} {F : ι → MvPowerSeries σ ℂ} (h : ∀ i ∈ s, subringInProof_5 V (F i)) : subringInProof_5 V (∑ i ∈ s, F i) := fun μ => by
  rw [map_sum]; exact V.valuation.map_sum_lt one_ne_zero fun i q => h i q μ

theorem derivMemW (ijImpl : ValuationSubringAevalCondition) (etaleLam : SubringIsDomainCondition) (gp : SubmoduleValuationCondition) (cn : ClosureIsPreconnectedCondition) : SupportMonomialCondition_2 := by
  intro T m _ V p κ _ _ _ r _ G _ R _ cp s g Φ φ A y y' pf ixImpl l e finrankEqProd r1 _ cg h1 h2
  have differentiableOnIdentity := m.topBound (V := V) l.2.1
  have l' : m.subringInProof A := ⟨l.1, l.2.1, l.2.2⟩
  obtain ⟨I, τ, τ', c1, c2, u⟩ := subringMembership_112 ijImpl G cg.1 cg.2.1 fun a q => cg.2.2 a (differentiableOnIdentity q)
  obtain ⟨e1, e2⟩ := etaleLam T m V p G A l.1 l.2.1 e
  have m1 := valuationEqOne_29 pf c1 h1
  have prodEqMul := valuationEqOne_29 pf c2 h2
  have i1Impl := (ijImpl T m V p G y).2 I τ c1
  have hSubalgebraEqDen : ∀ {y τ}, OverValuationCondition m V y I τ → m.Pt V (s • g • y) → ∀ f ∈ m.B V A, subringInProof_21 V (τ (Φ f)) := fun {y τ} c h f q =>
    ((ijImpl T m V p G _).1 h).elim fun I' ⟨τ', c'⟩ => (differentialEqAevalAeval G pf.pb c.2.2.1 c' (fun j => (valuationEqOne_29 pf c h (onePointSubfield m V j)).1) f).1 (e1 _ _ _ c' f q)
  have hComapEqHB : ∀ f ∈ m.B V A, subringInProof_5 V (τ f - τ' f) := fun f q => by
    let a := fun y τ (c : OverValuationCondition m V y I τ) => ((τ : T.R →+* matrixInProof_9 T ℂ).comp (m.B V A).subtype).codRestrict (subringMvPowerSeries_4 V _)
      fun f => subringIffSubtype.1 (e1 y I τ c f.1 f.2)
    have k : ∀ F : subringMvPowerSeries_4 V (Fin (T.n + 1)), IsUnit (mvPowerSeriesResidueField V F) ↔ ¬ V.valuation (constantCoeff F.1) < 1 := by
      rintro ⟨_, F, rfl⟩
      rw [subtypeEqResidue, isUnit_iff_constantCoeff, isUnit_iff_ne_zero]
      exact ((residue_eq_zero_iff _).trans (V.valuation_lt_one_iff _)).not
    have := e2 _ (maximalIdeal _) ((mvPowerSeriesResidueField V).comp (a y τ c1)) ((mvPowerSeriesResidueField V).comp (a y' τ' c2)) (maximalIdeal.isMaximal _).ne_top
      (fun f q => sub_eq_zero.1 ((map_sub (mvPowerSeriesResidueField V) (a y τ c1 f) (a y' τ' c2 f)).symm.trans
        ((sMODIffPow (a y τ c1 f - a y' τ' c2 f)).1 (u f.1 q)))) (cg.1.2.imp fun c o => ⟨o.1, fun f z =>
        (k (a y τ c1 f)).2 ((congrArg V.valuation ((c1.2.2.1 f.1).trans (congrArg (T.ev y) z))).trans o.2).not_lt⟩) fun f o => (k (a y τ c1 f - a y' τ' c2 f)).1
          ((congrArg IsUnit (map_sub (mvPowerSeriesResidueField V) _ _)).mpr o) ((congrArg V.valuation ((map_sub constantCoeff (τ f.1) (τ' f.1)).trans
            (congrArg₂ (· - ·) (c1.2.2.1 _) (c2.2.2.1 _)))).trans_lt (cg.2.2 _ f.2))
    exact (sMODIffPow (a y τ c1 ⟨f, q⟩ - a y' τ' c2 ⟨f, q⟩)).2 ((map_sub _ _ _).trans (sub_eq_zero.2 (DFunLike.congr_fun this _)))
  have hSubringIdentity_64 : ∀ c : m.A V ⊤, subringInProof_5 V (τ (Φ c.1) - τ' (Φ c.1)) := fun c => by
    obtain ⟨a, b, z, q⟩ := mvPolynomialEqEval R (φ (r c))
    refine ((subringIff_15 (subringInProof_93 (m1 c).1 (prodEqMul c).1) (i1Impl b).1).1 ?_).resolve_right fun o => z ((R.1 b).2 ((i1Impl b).2.1 o))
    convert subringInProof_67 (addIdentity_37 (subringInProof_67 ((m1 c).2 a b q) ((prodEqMul c).2 a b q)) (u _ a.2)) (mulMemNonunits (u _ b.2) (prodEqMul c).1) using 1
    simp only [map_sub, map_mul]
    ring
  obtain ⟨K, π, t, differentiableOnGtEval, valuationLtOne⟩ := G.2
  obtain ⟨w, w1Impl, w2Impl⟩ := gp T m V p G y I τ c1
  have st : ∀ f ∈ m.B V A, subringInProof_5 V (τ f) → ∀ γ ∈ m.Γ, subringInProof_5 V (τ (T.ρ γ f)) := fun f q o γ a => (w2Impl _ (e1 _ _ _ c1 _ (l'.adjoinLeSubmodule V a q))).2.1
    (isFractionRingRingEquivOfRingEquivEq (T.ρ γ).toRingEquiv f ▸ (distLeAdd.T.comapIffValuation_8 w _ _).1 (cn T m V K π t p G.1 differentiableOnGtEval valuationLtOne cp A l.1 l.2.1 e w _ w1Impl (w1Impl.comapSubmodule a) f q
      ((w2Impl f (e1 _ _ _ c1 f q)).2.2 o)))
  have := m.haveISubgroupOf l.1
  have := Fintype.ofFinite (m.SubringAlgebraMapCondition A)
  have := (CharP.charP_iff_prime_eq_zero G.1).2 ((map_natCast r p).symm.trans ((R.1 _).2 valuationLtOne.topMemAevalIdentity))
  obtain ⟨ε, s1, s2, s3Impl⟩ := valuationLtOne_51 G l e cg.1 r1
  obtain ⟨a₀, n⟩ : ∃ a, r a ∉ φ.range := not_forall.1 fun o => pf.ins.2 fun b => (R.2 b).elim fun a ⟨a', q⟩ =>
    q ▸ φ.fieldRange.div_mem (o a) (o a')
  obtain ⟨x, hx⟩ : ∃ x : m.SubringAlgebraMapCondition A × Fin p → T.R, ∀ j, x j = a₀.1 ^ j.2.1 * T.ρ j.1.out.1 ε := ⟨_, fun _ => rfl⟩
  have aevalSubalgebraCoe : ∀ j, x j ∈ m.B V A := fun j => hx j ▸ mul_mem (pow_mem (differentiableOnIdentity a₀.2) _) (l'.adjoinLeSubmodule V j.1.out.2 s1)
  have ind : ∀ c : m.SubringAlgebraMapCondition A × Fin p → m.A V ⊤, subringInProof_5 V (τ (∑ j, Φ (c j).1 * x j)) → ∀ j, c j ∈ m.aevalIdentity_2 V ⊤ := fun c o j => by
    obtain ⟨b, z, q⟩ := mulDistinct_16 R fun j => φ (r (c j))
    choose a q using q
    have o : subringInProof_5 V (τ (∑ j, (a j).1 * x j)) := by
      convert subringInProof_67 (mulMemNonunits o (i1Impl b).1) (contDiffAtGtSum fun j (_ : j ∈ Finset.univ) => mulMemNonunits ((m1 _).2 _ b (q j)) (e1 _ _ _ c1 _ (aevalSubalgebraCoe j))) using 1
      simp only [map_sum, map_mul, map_sub, Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    let M : Matrix (m.SubringAlgebraMapCondition A) (m.SubringAlgebraMapCondition A) (subringMvPowerSeries_4 V _) := fun i j => ⟨_, subringIffSubtype.1 (e1 _ _ _ c1 _ (l'.adjoinLeSubmodule V (i.out⁻¹ * j.out).2 s1))⟩
    let d : m.SubringAlgebraMapCondition A → subringMvPowerSeries_4 V _ := fun j => ⟨_, subringIffSubtype.1 (i1Impl (∑ i, a (j, i) * a₀ ^ i.1)).1⟩
    have k : ∀ F : subringMvPowerSeries_4 V (Fin (T.n + 1)), constantCoeff (mvPowerSeriesResidueField V F) = 0 ↔ V.valuation (constantCoeff F.1) < 1 := by
      rintro ⟨_, F, rfl⟩
      rw [subtypeEqResidue]
      exact (residue_eq_zero_iff _).trans (V.valuation_lt_one_iff _)
    have := congrFun (eq_zero_of_mulVec_eq_zero (M := M.map (mvPowerSeriesResidueField V)) (v := mvPowerSeriesResidueField V ∘ d) (fun z => by
      have := congrArg constantCoeff z
      rw [RingHom.map_det, ← IsDiag.diagonal_diag (A := RingHom.mapMatrix _ _) fun i j n => (k (M i j)).2 (c1.2.2.1 _ ▸ s3Impl _
        (i.out⁻¹ * j.out).2 fun o => n (Quotient.out_equiv_out.1 (QuotientGroup.leftRel_apply.2 o))), det_diagonal, map_zero] at this
      obtain ⟨i, -, o⟩ := Finset.prod_eq_zero_iff.1 this
      exact ((k (M i i)).1 o).ne (by simpa [M, c1.2.2.1] using s2)) (funext fun i => ((mvPowerSeriesResidueField V).map_mulVec M d i).symm.trans ((sMODIffPow _).1 (by
        convert st _ (sum_mem fun j _ => mul_mem (differentiableOnIdentity (a j).2) (aevalSubalgebraCoe j)) o _ i.out⁻¹.2 using 1
        simp only [mulVec, dotProduct, M, d, AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul, SubmonoidClass.coe_pow, Fintype.sum_prod_type,
          map_sum, map_mul, map_pow, hx, m.fMembership_3 (a _).2 _ i.out⁻¹.2, m.fMembership_3 a₀.2 _ i.out⁻¹.2, Finset.mul_sum, AlgEquiv.mul_apply]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j _ => by ring)))) j.1
    have := (R.1 _).2 ((i1Impl _).2.1 ((sMODIffPow (d j.1)).2 this))
    simp only [map_sum, map_mul, map_pow, ← q, mul_right_comm _ (r b), ← Finset.sum_mul] at this
    exact (R.1 _).1 (valueEqZero_1150 φ G.1 (pf.ins.1 _) n (fun i => r (c (j.1, i))) ((mul_eq_zero.1 this).resolve_right z) j.2)
  refine ⟨h1, h2, fun f q => by_contra fun ne => ?_⟩
  have fx : ∀ j, Φ.symm (x j) ∈ T.aevalEqU (m.Γ ⊓ cjImpl g⁻¹ A) := fun j a o => Φ.injective (by
    rw [mulIdentity_114 pf.pb, Φ.apply_symm_apply, (m.valuationBound_12.1 (aevalSubalgebraCoe j)).1 _ (by simpa using o.2)])
  have n0 := m.op.2 A l.1
  obtain ⟨c, z, j, o⟩ := canonicalHeightsCardCondition G ((T.up _ m.op.1).2.1 _ ((T.up _ ((T.up _ l.1).2.2 g)).1 (cjImpl g⁻¹ A) (by
    rintro _ ⟨a, o, rfl⟩; simpa [mul_assoc] using o))) (Sum.elim (fun j => Φ.symm (x j)) fun j => Φ.symm (x j) * f)
    (Sum.rec fx fun j => (subgroupRingAut _).mul_mem (fx j) fun a o => (m.valuationBound_12.1 q).1 a (by
      simpa [mul_assoc] using finrankEqProd _ o.2 (by simpa [mul_assoc] using o.1))) (by
    have k : (cjImpl g⁻¹ A).relIndex (cjImpl g⁻¹ m.Γ) = A.relIndex m.Γ := by
      rw [Subgroup.relIndex_comap, Subgroup.map_comap_eq_self_of_surjective (MulEquiv.surjective _)]
    rw [Subgroup.inf_relIndex_left, ← inf_of_le_left (show cjImpl g⁻¹ A ≤ cjImpl g⁻¹ m.Γ from Subgroup.comap_mono l.2.1), ← Subgroup.relIndex_inf_mul_relIndex,
      Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, ← Nat.card_eq_fintype_card, ← mul_add]
    exact (Nat.mul_le_mul ((Subgroup.relIndex_le_of_le_right inf_le_left (k.trans_ne n0)).trans k.le) ixImpl).trans_lt
      (Nat.mul_lt_mul_of_pos_left (Nat.add_lt_add_left G.1.one_lt p) (Nat.pos_of_ne_zero n0)))
  have z := congrArg Φ z
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, map_add, map_sum, map_mul, Φ.apply_symm_apply, map_zero, ← mul_assoc,
    ← Finset.sum_mul] at z
  have k : ∀ c : m.SubringAlgebraMapCondition A × Fin p → m.A V ⊤, subringInProof_21 V (τ (∑ j, Φ (c j).1 * x j)) ∧ subringInProof_5 V (τ (∑ j, Φ (c j).1 * x j) - τ' (∑ j, Φ (c j).1 * x j)) :=
    fun c => by
      simp only [map_sum, map_mul, ← Finset.sum_sub_distrib]
      exact ⟨subringIffSubtype.2 (sum_mem fun j _ => subringIffSubtype.1 (subringInProof_79 (m1 _).1 (e1 _ _ _ c1 _ (aevalSubalgebraCoe j)))), contDiffAtGtSum fun j _ => by
        convert addIdentity_37 (mulMemNonunits (hSubringIdentity_64 (c j)) (e1 _ _ _ c1 _ (aevalSubalgebraCoe j))) (mulMemNonunits (hComapEqHB _ (aevalSubalgebraCoe j)) (prodEqMul (c j)).1) using 1
        ring⟩
  obtain ⟨-, k1Impl⟩ := k fun j => c (.inl j)
  obtain ⟨k2Impl, k3⟩ := k fun j => c (.inr j)
  have i2Impl := ind fun j => c (.inl j)
  have i3Impl := ind fun j => c (.inr j)
  rw [eq_neg_of_add_eq_zero_left z, ← mul_neg, ← map_neg] at k1Impl i2Impl
  generalize ∑ j, Φ (c (.inr j)).1 * x j = Q at k1Impl k2Impl k3 i2Impl i3Impl
  have := ((subringIff_15 k2Impl (subringInProof_93 (hSubalgebraEqDen c2 h2 f q) (hSubalgebraEqDen c1 h1 f q))).1 (by
    convert addIdentity_37 k1Impl (mulMemNonunits k3 (hSubalgebraEqDen c2 h2 f q)) using 1
    simp only [map_mul, map_neg]
    ring)).resolve_right fun o => ne (by
      rw [Valuation.map_sub_swap, ← pf.pb, ← pf.pb, ← c1.2.2.1, ← c2.2.2.1]; exact o 0)
  exact o (Sum.rec (i2Impl ((map_mul τ _ _).symm ▸ mulMemNonunits this (hSubalgebraEqDen c1 h1 _ (neg_mem q)))) (i3Impl this) j)

end PureShimura.NumberFieldValuationCondition_2
