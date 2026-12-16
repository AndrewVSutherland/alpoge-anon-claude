import P.IntegralShimuraModels.FrobeniusCongruences.SubmoduleLiftCondition

set_option autoImplicit false
noncomputable section
namespace PureShimura.FrobeniusCongruences
open MvPowerSeries IsLocalRing PureShimura.GradedRingModels PureShimura.IntegralExpansions PureShimura.IntegralExpansions.P PureShimura.HeckeFrobenius
open PureShimura.GradedRingModels.subgroupInProof hiding X ext
open LieSubmoduleSubmoduleCondition_2 (valuationSubringTotalDegree modularFormInProof)
variable {T : subgroupInProof} {m : T.AlgebraicNumbersMatrixIntermediate} {V : ValuationSubring ℂ} {p j : ℕ} {e f : T.R} {w : ValuationSubring T.Ω} {A : Subgroup T.G}
  {g β γ η η' : T.G} {s t : ℂˣ} {Φ Φ' : valuationSubringArithmeticAction T} {x y : T.X} {I I' : toLexInProof m} {τ τ' : matrixInProof_7 T}

theorem iffAevalIffNsmulMem {σ : Type} {F : MvPowerSeries σ ℂ} (h : V.valuation (constantCoeff F) = 1) : ¬ subringInProof_5 V F := fun k => (k 0).ne h
theorem valuationEqOne_84 (W : submoduleInProof_3 m V τ w) (h : subringInProof_21 V (τ f)) (u : V.valuation (constantCoeff (τ f)) = 1) : w.valuation (T.ι f) = 1 :=
  detNeAlgebraMap (W.2 f h).1 fun k => iffAevalIffNsmulMem u ((W.2 f h).2.1 k)
theorem subringInProof_116 (Ψ : T.R →ₐ[AlgebraicNumbersImpl] matrixInProof_9 T ℂ) (h : ∀ i, subringInProof_21 V (Ψ (m.z i))) (a : f ∈ m.A V ⊤) : subringInProof_21 V (Ψ f) := subringIffSubtype.2 (m.powBoundInProof_5
  (S := (subringMvPowerSeries_4 V _).comap (Ψ : T.R →+* matrixInProof_9 T ℂ)) (fun c k => show Ψ _ ∈ subringMvPowerSeries_4 V _ by rw [AlgHom.commutes]; exact subringIffSubtype.1 (subringMvPowerSeries_7 k))
    (fun i => subringIffSubtype.1 (h i)) a)
theorem valuationIffSubring (ijImpl : ValuationSubringAevalCondition) (G : TwoFamGenSymData m V p) (c : OverValuationCondition m V x I τ) : ∃ w, submoduleInProof_3 m V τ w ∧ ∀ f f' u, subringInProof_21 V (u * τ f) → subringInProof_21 V (u * τ f') →
    ¬ subringInProof_5 V (u * τ f') → (w.valuation (T.ι f / T.ι f') < 1 ↔ subringInProof_5 V (u * τ f)) := by
  replace ijImpl := (ijImpl T m V p G x).2 I τ c
  have ⟨_, _, _, _, K⟩ := G.2
  have := NoZeroDivisors.to_isDomain (matrixInProof_9 T (ResidueField V))
  have := NoZeroDivisors.to_isDomain (matrixInProof_9 T ℂ)
  have : Algebra.IsIntegral (m.A ⊤ ⊤) T.R := ⟨m.isIntegralInProof_2⟩
  have i : Function.Injective τ := (RingHom.injective_iff_ker_eq_bot (τ : T.R →+* matrixInProof_9 T ℂ)).2
    (Ideal.eq_bot_of_comap_eq_bot (R := m.A ⊤ ⊤) (eq_bot_iff.2 fun a h => by
      obtain ⟨b, d, k, l⟩ := K.mvPolynomialEqSubtype (m.fMembership_3 a.2)
      have : τ (b • d.1) = 0 := l ▸ h
      rw [map_smul, smul_eq_zero] at this
      exact Subtype.ext (l.trans (by rw [this.resolve_right fun z => k ((ijImpl d).2.1 (z ▸ subringMvPowerSeries_3)), zero_smul]; rfl))))
  let a := algebraMap (matrixInProof_9 T ℂ) (FractionRing (matrixInProof_9 T ℂ))
  have i' : Function.Injective a := IsFractionRing.injective _ _
  have := RingHom.ker_isPrime (mvPowerSeriesResidueField (σ := Fin (T.n + 1)) V)
  obtain ⟨W, k⟩ := distLeAdd.T.surjectiveIffValuation (f := a.comp (subringMvPowerSeries_4 V _).subtype) (i'.comp Subtype.val_injective) (RingHom.ker (mvPowerSeriesResidueField V))
  replace k : ∀ F, subringInProof_21 V F → a F ∈ W ∧ (W.valuation (a F) < 1 ↔ subringInProof_5 V F) := fun F h =>
    (k ⟨F, subringIffSubtype.1 h⟩).imp_right fun e => e.trans (sMODIffPow _).symm
  let l : T.Ω →+* _ := IsFractionRing.lift (g := a.comp (τ : T.R →+* matrixInProof_9 T ℂ)) (i'.comp i)
  have e : ∀ f, l (T.ι f) = a (τ f) := IsFractionRing.lift_algebraMap _
  have r : ∀ f, subringInProof_21 V (τ f) → T.ι f ∈ W.comap l ∧ ((W.comap l).valuation (T.ι f) < 1 ↔ subringInProof_5 V (τ f)) := fun f h => by
    rw [distLeAdd.T.comapIffValuation_8, ValuationSubring.mem_comap, e]; exact k _ h
  refine ⟨W.comap l, ⟨fun b => (r _ (ijImpl b).1).imp_right fun e => e.trans (ijImpl b).2, r⟩, fun f f' u h h' n => ?_⟩
  rw [distLeAdd.T.comapIffValuation_8, map_div₀, e, e, ← mul_div_mul_left _ _ ((map_ne_zero_iff a i').2 fun z : u = 0 => n (by simpa [z] using subringMvPowerSeries_3)),
    ← map_mul, ← map_mul, map_div₀, detNeAlgebraMap (k _ h').1 (mt (k _ h').2.1 n), div_one]
  exact (k _ h).2
theorem subgroupBound (G : TwoFamGenSymData m V p) (b : PbImpl s g Φ) (k : ∀ f, constantCoeff (τ f) = T.ev x f) {μ : matrixInProof_9 T ℂ} (u : constantCoeff μ = t)
    (c : OverValuationCondition m V (t • s • g • x) I' τ') (d : T.matrixInProof_16 j f) (h : subringInProof_21 V (τ' f)) : ((∀ i, subringInProof_21 V (τ (Φ (m.z i)) * μ)) → subringInProof_21 V (τ (Φ f) * μ ^ j)) ∧
      ((∀ i, τ (Φ (m.z i)) * μ ∈ subringMvPowerSeries V _) → τ (Φ f) * μ ^ j ∈ subringMvPowerSeries V _) := by
  let ψ : T.R →+* matrixInProof_9 T ℂ := τ.comp (Φ : T.R →ₐ[AlgebraicNumbersImpl] T.R)
  let σ : T.R →ₐ[AlgebraicNumbersImpl] matrixInProof_9 T ℂ := { mapDomainEqDegree ψ μ with commutes' := fun a => (powIdentity_112 ψ μ (matrixAlgebraMap a)).trans (by simp [ψ]) }
  have e : ∀ f, constantCoeff (σ f) = T.ev (t • s • g • x) f := fun f => (Polynomial.hom_eval₂ _ ψ constantCoeff μ).trans (by
    rw [u, show constantCoeff.comp ψ = (T.ev (s • g • x) : T.R →+* ℂ) from RingHom.ext fun f => (k _).trans (b x f)]; exact gamIdentity_3 f _ t)
  obtain ⟨k, ⟨a, l, v⟩, r⟩ := c
  have z : ∀ i, σ (m.z i) = τ (Φ (m.z i)) * μ := fun i => (powIdentity_112 ψ μ (m.z1Impl i)).trans (by rw [pow_one]; rfl)
  rw [show τ (Φ f) * μ ^ j = _ from (powIdentity_112 ψ μ d).symm.trans (intermediateFieldGt T m V p G a l _ I' τ' (hNeInProof v).1 r _ σ e f)]
  have q := hasSubst_of_constantCoeff_zero (a := fun b => σ (m.z (I' b)) - C (T.ev (t • s • g • x) (m.z (I' b)))) fun b => by simp [e]
  exact ⟨fun y => (subringInProof_204 q fun i => subringInProof_93 (z _ ▸ y _) (subringMvPowerSeries_7 (k.1 _))).1 h,
    fun y => coeffPderivCoeffSubstMem q (fun i => sub_mem (z _ ▸ y _) (mvPowerSeriesSubringMem (k.1 _))) h⟩
theorem aevalIffMonoEq (b : PbImpl s g Φ) (b' : PbImpl s β Φ') (l : β * γ * g⁻¹ ∈ m.Γ) (i : m.κ) : T.ρ γ (Φ (m.z i)) = Φ' (m.z i) := fIdentity_2 fun x => by
  rw [smulInvSmulMulIdentityEq, b, b', ← evalIdentity_44 (m.fMembership_2 i) l]; simp only [T.mvPolynomialNeAeval, mul_smul, inv_smul_smul, smul_inv_smul]
theorem trans (ge : SubfieldSubringCondition) (ijImpl : ValuationSubringAevalCondition) (G : TwoFamGenSymData m V p) (b : PbImpl s g Φ) (b' : PbImpl s β Φ') (q : β * η = η' * g) (k : intermediateFieldAlgebraicClosure m V (.zpowers η))
    (k' : intermediateFieldAlgebraicClosure m V (.zpowers η')) (c : OverValuationCondition m V x I τ) (c' : OverValuationCondition m V (η • x) I' τ') (o : m.Pt V (s • g • x)) (W : submoduleInProof_3 m V τ w)
    (h : ∀ i, subringInProof_21 V (τ' (Φ' (m.z i))) ∧ ∀ l, subringInProof_5 V (τ' (continuousAtGt p Φ' i l))) :
    (∀ i, subringInProof_21 V (τ (Φ (m.z i)))) ∧ RingExpCharProveClosedDistance m V p Φ w ∧ ValuationSubringValuationMemMvData m V p Φ' (bkImpl (T.ρ η⁻¹) w) := by
  replace k := k _ (inv_mem (Subgroup.mem_zpowers η))
  replace k' := k' _ (Subgroup.mem_zpowers η')
  have a := differentialEqAevalAeval G (reflInProof_2 η) c.2.2.1 ((one_smul ℂˣ (η • x)).symm ▸ c') (k.2 x I τ c)
  let Θ := Φ'.trans (T.ρ η⁻¹)
  have hΘ : ∀ f, T.ρ η⁻¹ (Φ' f) = Θ f := fun _ => rfl
  have θ : PbImpl s (η' * g) Θ := fun y f => by rw [← q, AlgEquiv.trans_apply, smulInvSmulMulIdentityEq, b', inv_inv, mul_smul]
  have e : ∀ f, Θ (T.ρ η' f) = Φ f := fun f => fIdentity_2 fun y => by rw [θ, b, mul_smul, ← T.mvPolynomialNeAeval, T.algebraicNumbersIdentity]
  have o : m.Pt V (s • (η' * g) • x) := by rw [mul_smul, ← T.mvPolynomialNeAeval]; exact (k'.1.2 _).2 o
  have a1 : ∀ i, subringInProof_21 V (τ (Θ (m.z i))) := fun i => (a _).1 (h i).1
  have a2 := fun i l => (a _).2 ((h i).2 l)
  have t1 : ∀ f, constantCoeff (τ (Θ f)) = _ := fun f => (c.2.2.1 _).trans (θ x f)
  have t2 : ∀ f, constantCoeff (τ (T.ρ η⁻¹ f)) = T.ev (η • x) f := fun f => (c.2.2.1 _).trans (by rw [smulInvSmulMulIdentityEq, inv_inv])
  obtain ⟨i, u⟩ := valuationEqOne_67 o
  have F : ValuationSubringValuationMemMvData m V p Φ' (bkImpl (T.ρ η⁻¹) w) := ⟨valuationInProof_38 G k.1 W.1, fun i => iffIffValuation.2 (W.2 _ (a1 i)).1, ⟨i, detNeAlgebraMap (iffIffValuation.2 (W.2 _ (a1 i)).1) fun z =>
    (valuationIff_17.1 z).ne (valuationEqOne_84 W (a1 i) (t1 _ ▸ u))⟩, fun i l => valuationIff_17.2 ((W.2 _ (subringInProof_111 (a2 i l))).2.2 (a2 i l))⟩
  have gb : m.valuationInProof V (bkImpl Φ w) := fun r => by
    simpa only [iffIffValuation, valuationIff_17, hΘ, e] using valuationInProof_38 G k'.1 (F.isIntegralAdjoin ge ijImpl G b').2.1 r
  simp only [map_sub, map_mul, map_pow, hΘ] at a2
  have v : V.valuation (T.ev (η • x) (m.z i)) = 1 := by
    obtain ⟨l, v⟩ := valuationEqOne_67 c'.1
    have := a2 l i 0
    simp only [coeff_zero_eq_constantCoeff, map_sub, map_mul constantCoeff, map_pow constantCoeff, t2 (m.z _)] at this
    exact (valuationIdentity_115 G.1.ne_zero this (a1 l 0) (c'.1.1 i) (t1 _ ▸ u) v).2
  have n : τ (Θ (m.z i)) * (τ (Θ (m.z i)))⁻¹ = 1 := MvPowerSeries.mul_inv_cancel _ (t1 _ ▸ (valuationIffCoeff.1 u).1)
  have n1 : subringInProof_21 V (τ (Θ (m.z i)))⁻¹ := constantCoeffEqF (a1 i) (t1 _ ▸ u) (n ▸ subringIffSubtype.2 (one_mem _))
  let μ := τ (T.ρ η⁻¹ (m.z i)) ^ p * (τ (Θ (m.z i)))⁻¹
  have μ1 : subringInProof_21 V μ := subringInProof_79 (powMembership_20 (valuationLtOne_28 G) (k.2 x I τ c i)).1 n1
  have valueNeZero_2 : V.valuation (constantCoeff μ) = 1 := by simp [μ, t1, t2, u, v, -map_inv]
  obtain ⟨J, σ, c2⟩ := (ijImpl T m V p G _).1 (o.mvPolynomialIdentity (t := .mk0 _ (valuationIffCoeff.1 valueNeZero_2).1) valueNeZero_2)
  have d : ∀ j, ∀ f ∈ m.A V ⊤, T.matrixInProof_16 j f → τ (Φ f) * μ ^ j ∈ subringMvPowerSeries V _ := fun j f r d => e f ▸ (subgroupBound G θ c.2.2.1 rfl c2 (matrixInProof_130 d)
    (subringInProof_116 (σ.comp (T.ρ η')) (k'.2 _ J σ c2) r)).2 fun l => by
      convert add_mem (fMembership_26 (mulMemNonunits (a2 l i) n1)) (powMembership_20 (valuationLtOne_28 G) (k.2 x I τ c l)) using 1
      linear_combination (τ (T.ρ η⁻¹ (m.z l)) ^ p) * n
  have z : ∀ i, subringInProof_21 V (τ (Φ (m.z i))) := fun i => constantCoeffEqF μ1 valueNeZero_2 (by simpa [mul_comm] using (d 1 _ (m.lamMembership V i) (m.z1Impl i)).1)
  have onePointSubfield : ∀ r : m.A V ⊤, subringInProof_21 V (τ (Φ r.1)) := fun r => subringInProof_116 (τ.comp (Φ : T.R →ₐ[AlgebraicNumbersImpl] T.R)) z r.2
  refine ⟨z, ⟨W.1, gb, _, aevalEqZero I, matrixMembership_32, fun j r l y n => (gb _).2.1 (valuationIff_17.2 ((W.2 _ (onePointSubfield _)).2.2 ?_))⟩, F⟩
  have μ2 := subringIffSubtype.2 (pow_mem (subringIffSubtype.1 μ1) j)
  refine ((subringIff_15 (onePointSubfield _) μ2).1 (subringInProof_239 G c _ (fun n => d j _ (r n).2 (l n)) ?_ n)).resolve_right (iffAevalIffNsmulMem (by simp [valueNeZero_2]))
  convert mulMemNonunits ((W.2 _ ?_).2.1 y) μ2 using 1
  · simp only [map_sum, map_mul, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
  · rw [map_sum]
    exact subringIffSubtype.2 (sum_mem fun n _ => map_mul τ _ _ ▸ subringIffSubtype.1 (subringInProof_79 (onePointSubfield _) ((ijImpl T m V p G x).2 I τ c ⟨_, (matrixMembership_32 n).1⟩).1))
theorem subringInProof_404 (ijImpl : ValuationSubringAevalCondition) (evalEqOne : ValuationSubringMvPowerSeries) (existsSubalgebraIsAlgebraic : RationalPointAlgebraicNumbers) (G : TwoFamGenSymData m V p) (n : ixImpl m m g⁻¹ < 2 * p ^ T.n) (b : PbImpl s g Φ) (c : OverValuationCondition m V x I τ)
    (r : m.RationalPointInProof AlgebraicNumbersImpl x) (z : ∀ i, subringInProof_21 V (τ (Φ (m.z i)))) (W : submoduleInProof_3 m V τ w) (h : RingExpCharProveClosedDistance m V p Φ w) (a : f ∈ m.B V (m.Γ ⊓ cjImpl g m.Γ))
    (d : T.matrixInProof_16 j f) : subringInProof_21 V (τ f) := by
  replace ijImpl := fun a h => subringIffSubtype.1 ((ijImpl T m V p G x).2 I τ c ⟨a, h⟩).1
  obtain ⟨u, v, _, μ, l, h⟩ := h
  obtain ⟨i, o⟩ := valuationEqOne_41 G u
  obtain ⟨e, k, k', d1, d2, q, y⟩ := totalDegreeEqZero_2 G n l l (m.valuationBound_12.1 a).1 ((subgroupRingAut _).pow_mem (wMemSubmodule inf_le_left (m.fMembership_2 i)) j) d (matrixInProof_301 i j) rfl
  replace y := y s Φ b
  have smImpl : ∀ k : _ → m.A V ⊤, τ (∑ a, Φ (k a).1 * μ a) ∈ subringMvPowerSeries_4 V _ := fun k => map_sum τ _ _ ▸ sum_mem fun a _ => map_mul τ _ _ ▸
    mul_mem (subringIffSubtype.1 (subringInProof_116 (τ.comp (Φ : T.R →ₐ[AlgebraicNumbersImpl] T.R)) z (k a).2)) (ijImpl _ (l a).1)
  set D := ∑ a, Φ (k a).1 * μ a
  have D0Impl : τ D ≠ 0 := fun t => have t := (W.2 D (subringIffSubtype.2 (smImpl k))).2.2 (t ▸ subringMvPowerSeries_3); q (h e k d1 t) (h e k' d2 (by
    simpa only [y, Valuation.map_neg, map_mul w.valuation, map_pow, o, one_pow, one_mul] using qNeAeval (wMembership_2 u a) t))
  have D1 : τ f * τ D ∈ subringMvPowerSeries_4 V _ := by
    rw [← map_mul, ← map_mul, ← map_neg] at y
    rw [← map_mul, injectiveInProof_4 y, map_neg, map_mul]; exact neg_mem (mul_mem (ijImpl _ (pow_mem (m.lamMembership V i) j)) (smImpl k'))
  obtain ⟨P, colIdentityMemValuationSubring, BinaryPolynomialImpl⟩ := (m.valuationBound_12.1 a).2
  have := NoZeroDivisors.to_isDomain (matrixInProof_9 T ℂ)
  refine evalEqOne V _ _ (τ (D ^ P.natDegree)) (by simp [D0Impl]) (fun a => ⟨(existsSubalgebraIsAlgebraic T m V p G x I τ c).1 r _ a, (existsSubalgebraIsAlgebraic T m V p G x I τ c).1 r _ a⟩) fun N => ?_
  rw [← map_pow, ← Polynomial.aeval_X_pow (R := m.A V ⊤) f, ← Polynomial.aeval_modByMonic_eq_self_of_root (q := P) BinaryPolynomialImpl,
    Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le (Polynomial.natDegree_modByMonic_le _ colIdentityMemValuationSubring)), map_sum, Finset.mul_sum]
  refine subringIffSubtype.2 (sum_mem fun a t => ?_)
  obtain ⟨a', t⟩ := Nat.exists_eq_add_of_le (Finset.mem_range_succ_iff.1 t)
  convert mul_mem (mul_mem (ijImpl _ ((Polynomial.X ^ N %ₘ P).coeff a).2) (pow_mem D1 a)) (pow_mem (smImpl k) a') using 1
  rw [t, Subring.smul_def, smul_eq_mul]; simp only [map_mul, map_pow]; ring
theorem valuationLtOne_62 (p0 : p ≠ 0) (b : PbImpl s g Φ) (h : modularFormInProof m V p x (g • x)) (k : ∀ i, T.ev x (e * Φ (m.z i)) ∈ V) (i l : m.κ) :
    V.valuation (T.ev x (e * continuousAtGt p Φ i l)) < 1 := by
  obtain ⟨-, u, h⟩ := h
  convert V.valuation.map_sub_lt (qNeAeval (k l) (h i)) (qNeAeval (k i) (h l)) using 2
  simp only [map_mul, map_sub, map_pow, b _ _, AlgebraicNumbersMatrixIntermediate.renameEqAeval]; ring
theorem SubmoduleLiftCondition.primrecGtEncode (S : SubmoduleLiftCondition m V e w (m.Γ ⊓ cjImpl g m.Γ)) (G : TwoFamGenSymData m V p) (normedFieldEqNorm : cardOnePoint) (b : PbImpl s g Φ) (F : ValuationSubringValuationMemMvData m V p Φ w) :
    ∃ N : ℕ, ∀ i, e ^ N * Φ (m.z i) ∈ m.B V ⊥ := by
  choose N k using fun i => S.finrankEqSubmodule G normedFieldEqNorm (subEqZeroMatrixMembershipEq b (m.fMembership_2 i)) (F.mem i)
  refine ⟨∑ i, N i, fun i => ?_⟩
  obtain ⟨a, t⟩ := Nat.exists_eq_add_of_le' (Finset.single_le_sum (f := N) (fun _ _ => zero_le) (Finset.mem_univ i))
  rw [t, pow_add, mul_assoc]; exact constantZeroImpl (mul_mem (pow_mem S.mem a) (k i))
theorem valuationIdentity_187 (d : T.matrixInProof_16 j f) (u : V.valuation t.1 = 1) : V.valuation (T.ev (t • x) f) = V.valuation (T.ev x f) := by
  rw [show T.ev (t • x) f = _ from d t x]; simp [u]

theorem matrixEqN (normedFieldEqNorm : cardOnePoint) (ge : SubfieldSubringCondition) (ijImpl : ValuationSubringAevalCondition) (finrankEqProd : PtsTailGtCondition) (evalEqOne : ValuationSubringMvPowerSeries) (existsSubalgebraIsAlgebraic : RationalPointAlgebraicNumbers) : submoduleMatrix := by
  classical
  intro T m V p G 𝓗 δ s Φ x I τ Δ B a b fx c r totalDegreeIffEval h
  have ⟨_, _, _, _, K⟩ := G.2
  obtain ⟨S, -, hS⟩ := B.2
  let Y : T.G → Set T.X := fun t => {y | ∃ η η' γ, ∃ u : ℂˣ, intermediateFieldAlgebraicClosure m V (.zpowers η) ∧ intermediateFieldAlgebraicClosure m V (.zpowers η') ∧ t * γ ∈ 𝓗 ∧
    modularFormInProof m V p (η • x) (η' • x) ∧ γ ∈ m.Γ ∧ t * γ * η = η' * δ ∧ V.valuation u.1 = 1 ∧ y = u • γ • η • x}
  have epsilonEpsilonSpec : ∀ t, ∀ y ∈ Y t, m.Pt V y := by
    rintro t _ ⟨η, η', γ, u, -, -, -, f, l, -, v, rfl⟩
    exact (f.1.smul l).mvPolynomialIdentity v
  obtain ⟨t, d⟩ : ∃ t, ∀ a : m.A V ⊤, (∀ y ∈ Y t, V.valuation (T.ev y a.1) < 1) → a ∈ m.aevalIdentity_2 V ⊤ := by_contra fun n => by
    choose f f1 f2 using fun t => show ∃ a : m.A V ⊤, (∀ y ∈ Y t, V.valuation (T.ev y a.1) < 1) ∧ a ∉ m.aevalIdentity_2 V ⊤ from
      by_contra fun z => n ⟨t, fun a k => by_contra fun l => z ⟨a, k, l⟩⟩
    have := K.adjoinMembership_2
    obtain ⟨t, -, k⟩ := Ideal.IsPrime.prod_mem_iff.1 (totalDegreeIffEval (∏ t ∈ S, f t) fun η l u v => by
      obtain ⟨η', k, k', q, z⟩ := h η l
      obtain ⟨t, t1, t2⟩ := hS _ q
      have y : _ ∈ Y t := ⟨η, η', _, u, k, k', by simpa using q, z, t2, by group, v, rfl⟩
      rw [← evalIdentity_44 (m.fMembership_3 (∏ t ∈ S, f t).2) t2, T.mvPolynomialNeAeval, ← Finset.mul_prod_erase S f t1, MulMemClass.coe_mul, map_mul (T.ev _)]
      exact small (f1 t _ y) (m.vMembership (epsilonEpsilonSpec t _ y).1 _ (Subtype.property _)))
    exact f2 t k
  have prodEvalIdentity := algEquivTransApply b t
  set addIdentity_521 := Φ.trans (T.ρ (t⁻¹ * δ))
  have mv : ∀ {η η' γ : T.G}, t * γ * η = η' * δ → s • t • γ • η • x = η' • x := fun q => by
    rw [← mul_smul t, ← mul_smul (t * _), q, mul_smul, ← T.mvPolynomialNeAeval, fx]
  obtain ⟨w₀, F₀, k₀⟩ := mvPolynomialIffValuation G prodEvalIdentity (Y t) (fun y k => ⟨epsilonEpsilonSpec t y k, by
    obtain ⟨η, η', γ, u, -, k', -, f, l, q, v, rfl⟩ := k
    have o := ((k' _ (Subgroup.mem_zpowers η')).1.2 x).2 c.1
    refine ⟨by rw [T.mvPolynomialNeAeval, smul_comm s u, mv q]; exact o.mvPolynomialIdentity v, fun i n => ?_⟩
    rw [valuationIdentity_187 (matrixMembership_20 prodEvalIdentity i n).1 v, ← one_mul (continuousAtGt p addIdentity_521 i n)]
    obtain ⟨f, u, z⟩ := f
    refine valuationLtOne_62 G.1.ne_zero prodEvalIdentity ⟨f.smul l, u * s, fun i => ?_⟩ (fun i => by rw [one_mul, prodEvalIdentity, mv q]; exact o.1 i) i n
    rw [mul_assoc, ← AlgebraicNumbersMatrixIntermediate.renameEqAeval, mv q, evalIdentity_44 (m.fMembership_2 i) l]; exact z i⟩) d
  have logInProof_18 : t ∈ 𝓗 := by
    obtain ⟨_, ⟨_, _, γ, _, -, -, q, -, l, -⟩, -⟩ := k₀ 1 (one_mem _) (by simp)
    simpa using (B.1 _ q _ (inv_mem l)).2
  obtain ⟨e, S₀⟩ := (F₀.mulEqSubring G (logLeFinrank B logInProof_18).1 prodEvalIdentity (F₀.isIntegralAdjoin ge ijImpl G prodEvalIdentity)).totalDegreeEqAeval_2 F₀.valuationLtIsAlgebraic (subringMembership_14 t) inf_le_left
  obtain ⟨_, ⟨η, η', γ, u, k, k', hConstantZeroMem, f, l, q, v, rfl⟩, e1⟩ := k₀ e (constantZeroImpl S₀.mem) S₀.one
  obtain ⟨j, argInProof⟩ := S₀.dg
  rw [valuationIdentity_187 argInProof v] at e1
  obtain ⟨I', τ', c'⟩ := (ijImpl T m V p G _).1 f.1
  let Φ' := addIdentity_521.trans (T.ρ γ⁻¹)
  have b' : PbImpl s (t * γ) Φ' := fun y f => by rw [AlgEquiv.trans_apply, smulInvSmulMulIdentityEq, prodEvalIdentity, inv_inv, mul_smul]
  have key : ∀ w, submoduleInProof_3 m V τ w → (∀ i, subringInProof_21 V (τ (Φ (m.z i)))) ∧ RingExpCharProveClosedDistance m V p Φ w ∧ ValuationSubringValuationMemMvData m V p Φ w := fun w W => by
    obtain ⟨z, J, F⟩ := trans ge ijImpl G b b' q k k' c c' (fx.symm ▸ c.1) W fun i => ⟨(S₀.integrableGt G normedFieldEqNorm ijImpl (psiLeEq G c' l) e1
      (subEqZeroMatrixMembershipEq prodEvalIdentity (m.fMembership_2 i)) (F₀.mem i)).1, fun n => by
        simpa [Φ', m.fMembership_2 _ _ (inv_mem l), -map_inv] using (S₀.integrableGt G normedFieldEqNorm ijImpl (psiLeEq G c' l) e1 (matrixMembership_20 prodEvalIdentity i n).2 (constantCoeffIff (F₀.fr i n))).2 (F₀.fr i n)⟩
    have o := fun i => (W.2 _ (z i)).1
    obtain ⟨γ', l', q', y⟩ := toPIdentity G B a hConstantZeroMem b b' J (F.isIntegralAdjoin ge ijImpl G b')
    refine ⟨z, J, W.1, o, ⟨I 0, valuationEqOne_84 W (z _) (by rw [c.2.2.1, b, fx]; exact evalEqZero_11 G c)⟩, fun i n => y _ _ (matrixMembership_20 b i n).2 (matrixMembership_20 b i n).1 ?_ ?_⟩
    · simp only [map_sub, map_mul, map_pow]
      exact sub_mem (mul_mem (o i) (pow_mem (inrEqPow W.1 n) p)) (mul_mem (o n) (pow_mem (inrEqPow W.1 i) p))
    · simpa only [map_sub (T.ρ γ'), map_mul (T.ρ γ'), map_pow (T.ρ γ'), aevalIffMonoEq b b' q', m.fMembership_2 _ _ l'] using F.fr i n
  have iA := fun a h => ((ijImpl T m V p G x).2 I τ c ⟨a, h⟩).1
  obtain ⟨w, W, -⟩ := valuationIffSubring ijImpl G c
  refine ⟨⟨⟨c, r⟩, ⟨b, fx⟩, fun i => ⟨(key w W).1 i, fun n => (W.2 _ ?_).2.1 ((key w W).2.2.fr i n)⟩⟩, fun w W => ?_⟩
  · rw [map_sub, map_mul, map_mul]
    exact subringInProof_93 (subringInProof_79 ((key w W).1 i) (iA _ (pow_mem (m.lamMembership V n) p))) (subringInProof_79 ((key w W).1 n) (iA _ (pow_mem (m.lamMembership V i) p)))
  obtain ⟨z, J, F⟩ := key w W
  obtain ⟨N, matrixInProof_52⟩ := S₀.primrecGtEncode G normedFieldEqNorm prodEvalIdentity F₀
  have H : ∀ f ∈ m.B V ⊥, T.ρ η⁻¹ (T.ρ γ⁻¹ f) ∈ m.B V ⊥ := fun f y =>
    ((k _ (inv_mem (Subgroup.mem_zpowers η))).1.1 _).2 (mvPowerSeries_11 (inv_mem l) y)
  set e₁ := T.ρ η⁻¹ (T.ρ γ⁻¹ (e ^ N)) with he
  have e2 : ∀ i, e₁ * Φ (m.z i) ∈ m.B V ⊥ := fun i => by
    let Θ : T.R →+* T.R := Φ'.trans (T.ρ η⁻¹)
    have := m.isIntegralElemInProof (m' := m) (mapDomainEqDegree Θ e₁) (fun a y => submoduleMembership_18.1 (m.powBoundInProof_5 (S := (m.B V ⊥).comap (mapDomainEqDegree Θ e₁)) (fun a y => by
      rw [Subring.mem_comap, powIdentity_112 _ _ (matrixAlgebraMap a)]; simpa [Θ] using m.topBound bot_le (m.supportedMembership y)) (fun i => by
      rw [Subring.mem_comap, powIdentity_112 _ _ (m.z1Impl i), pow_one, mul_comm]; simpa [he, Θ, Φ'] using H _ (matrixInProof_52 i)) y))
      (submoduleMembership_18.1 (((k' _ (Subgroup.mem_zpowers η')).1.1 _).2 (m.topBound bot_le (m.lamMembership V i))))
    rw [powIdentity_112 _ _ (matrixInProof_130 (m.z1Impl i)), pow_one, mul_comm] at this
    convert submoduleMembership_18.2 this using 2
    exact fIdentity_2 fun y => ((smulInvSmulMulIdentityEq _ _ (Φ' _)).trans (by rw [b', b, inv_inv, ← mul_smul (t * γ), q, mul_smul, ← T.mvPolynomialNeAeval, T.algebraicNumbersIdentity])).symm
  obtain ⟨e₂, g1, g2, continuousLinearMapInProof, subgroupInProof_2⟩ := transitionMapImpl (H := m.Γ ⊓ cjImpl δ m.Γ) inf_le_left (H _ (constantZeroImpl (pow_mem S₀.mem N))) (T.ev x : T.R →+* ℂ)
    (fun _ => AlgebraicNumbersMatrixIntermediate.vMembership_2 c.1.1) (by simp [smulInvSmulMulIdentityEq, e1, -map_inv])
  obtain ⟨j₂, continuousLinearMapInProof⟩ := continuousLinearMapInProof _ (matrixInProof_130 (matrixInProof_130 (diagonalIdentity argInProof N)))
  have decayLog : ∀ i, e₂ * Φ (m.z i) ∈ m.B V (m.Γ ⊓ cjImpl δ m.Γ) := fun i => m.valuationBound_12.2 ⟨(subgroupRingAut _).mul_mem (m.valuationBound_12.1 g1).1 (subEqZeroMatrixMembershipEq b (m.fMembership_2 i)),
    submoduleMembership_18.1 (subgroupInProof_2 ((m.B V ⊥).toAddSubmonoid.comap (AddMonoidHom.mulRight (Φ (m.z i)))) fun γ l a y => show _ * a * _ ∈ m.B V ⊥ by
      rw [mul_right_comm, ← subEqZeroMatrixMembershipEq b (m.fMembership_2 i) γ l, ← map_mul]; exact mul_mem (mvPowerSeries_11 l.1 (e2 i)) y)⟩
  obtain ⟨χ, hAevalEqRingHom, hMetricIdentity_3⟩ := (AlgebraicNumbersMatrixIntermediate.supportIff.1 c.1).2
  have E1Impl := mul_mem g1 (prod_mem (t := χ.support) fun i _ => decayLog i)
  have E2 := totalDegreeLeC continuousLinearMapInProof (matrixMembership_11 χ.support fun i _ => totalDegreeLeC continuousLinearMapInProof ((matrixInProof_237 b).2 (m.z1Impl i)))
  obtain ⟨e₃, S₃⟩ := (F.mulEqSubring G (logLeFinrank B a).1 b J).totalDegreeEqAeval_2 W.1 (subringMembership_14 δ) inf_le_left
  obtain ⟨n, h, h1, u, u1, h2, primrecGtUnpair, h3⟩ := S₃.aevalDistinct_2 G finrankEqProd c E1Impl E2
  have hB := sub_mem (mul_mem (m.topBound inf_le_left u1) E1Impl) (m.topBound inf_le_left h1)
  refine ⟨n, h, h1, h2, ?_, fun y v o => ?_⟩
  · have := (W.2 _ (by
      rw [map_sub, map_mul]; exact subringInProof_93 (subringInProof_79 (iA _ u1) (subringInProof_404 ijImpl evalEqOne existsSubalgebraIsAlgebraic G (logLeFinrank B a).1 b c r z W J E1Impl E2)) (iA _ h1))).2.1 h3 0
    rw [coeff_zero_eq_constantCoeff, c.2.2.1, map_sub, Valuation.map_sub_swap] at this
    refine isOpenMemTarget ?_ this
    replace g2 : V.valuation (T.ev x e₂) = 1 := g2
    simp only [map_mul, map_prod, primrecGtUnpair, g2, b _ _, fx, one_mul]
    exact Finset.prod_eq_one hMetricIdentity_3
  have t := fun i => AlgebraicNumbersMatrixIntermediate.vMembership_2 o.1.1 (decayLog i)
  have := isOpenMemTarget v (map_sub (T.ev y) _ _ ▸ o.2 _ hB h3)
  simp only [map_mul (T.ev y) u, map_mul (T.ev y) e₂ (∏ _ ∈ _, _), map_prod (T.ev y)] at this
  have P := prod_mem (t := χ.support) fun i _ => t i
  obtain ⟨v1, v2⟩ := valuationIdentity_14 (AlgebraicNumbersMatrixIntermediate.vMembership_2 o.1.1 g1) P (valuationIdentity_14 (m.vMembership o.1.1 _ u1) (mul_mem (AlgebraicNumbersMatrixIntermediate.vMembership_2 o.1.1 g1) P) this).2
  simp only [map_mul (T.ev y), b _ _] at t v2
  refine ⟨AlgebraicNumbersMatrixIntermediate.supportIff.2 ⟨fun i => yMemO v1 (t i), χ, hAevalEqRingHom, fun i y => valuationIdentity_26 v1 ▸ ?_⟩, e₂, g1, v1, decayLog⟩
  rw [← Finset.mul_prod_erase _ _ y] at v2
  exact (valuationIdentity_14 (t i) (prod_mem fun i _ => t i) v2).1

end PureShimura.FrobeniusCongruences
