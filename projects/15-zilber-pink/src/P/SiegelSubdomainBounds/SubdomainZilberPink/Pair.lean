import P.SiegelSubdomainBounds.SubdomainZilberPink.DomTop
import P.SiegelSubdomainBounds.SubdomainZilberPink.AevalNeIdeal
import P.SiegelSubdomainBounds.SubdomainZilberPink.Nonnegative
import P.SiegelSubdomainBounds.SubdomainZeroEstimates.InlMemCone
import P.SiegelSubdomainBounds.SubdomainZilberPink.Filter
set_option autoImplicit false
namespace SubdomainZilberPink.DiffContDiffOnDifferentiableOnData
open Matrix Complex Set SubdomainZilberPink.ColIdentityBallData SubdomainZilberPink.IsDomainHenselianLocalRingCondition SubdomainZilberPink.PtsTailGtCondition SubdomainZilberPink.BijectiveFderivCondition SubdomainZilberPink.submoduleInProof_10
open SiegelModularVarieties (Pt matrixSymplecticGroup submoduleAddSubmonoid Lie toLexInProof existsSurjectiveMapRingHom pNeEval arithmeticActionImpl den adjoinLeSubmodule spanBound aevalIdentity_3 submoduleSubmodule SubSubmoduleCondition MatrixZModCondition SpanBoundBddAevalIdentityData IdealMvPolynomialCondition_4 coneImpl)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g w k M : ℕ} {𝔥 : Lie g} {G : Type} [Group G] {a : G → Pt g → Pt g} {j : G → Pt g → ℂ} {Λ G₀ : Subgroup G}
  {Δ : Subgroup (submoduleAddSubmonoid g)} {f : Pt g → ℂ} {𝒯 : Finset (Finset (toLexInProof g M))}

theorem denIdentity (δ γ : submoduleAddSubmonoid g) {τ : Pt g} (h : τ ∈ pNeEval g) :
    (den (δ * γ).1 τ).det = (den δ.1 (arithmeticActionImpl γ.1 τ)).det * (den γ.1 τ).det :=
  (congrArg det ((((SiegelModularVarieties.zmultiplesInProof g).2.1 γ).2 τ h).2 δ)).trans (det_mul _ _)
theorem denNeZero (γ : submoduleAddSubmonoid g) {τ : Pt g} (h : τ ∈ pNeEval g) : (den γ.1 τ).det ≠ 0 := (((SiegelModularVarieties.zmultiplesInProof g).2.1 γ).2 τ h).1
theorem idealInProof_19 (d : BaseRedAlgebraMapOnFunData 𝔥 a j w) (δ γ : G) {τ : Pt g} (h : τ ∈ existsSurjectiveMapRingHom 𝔥) : j (δ * γ) τ = j δ (a γ τ) * j γ τ :=
  (((d.mul τ h).2 γ).2 δ).2
theorem powEqDen (d : BaseRedAlgebraMapOnFunData 𝔥 a j w) {τ : Pt g} (h : τ ∈ existsSurjectiveMapRingHom 𝔥) : j 1 τ ^ 2 = (den (1 : submoduleAddSubmonoid g).1 τ).det ^ (2 * w) := by
  have e1 := idealInProof_19 d 1 1 h
  have e2 := denIdentity 1 1 h.1
  rw [mul_one, (d.mul τ h).1] at e1
  rw [mul_one, arithmeticActionEqEval] at e2
  rw [(mul_eq_right₀ (cardConditionCardNe d 1 h)).1 e1.symm, (mul_eq_right₀ (denNeZero 1 h.1)).1 e2.symm, one_pow, one_pow]
def subgroupInProof_118 (d : BaseRedAlgebraMapOnFunData 𝔥 a j w) : Subgroup (G × submoduleAddSubmonoid g) where
  carrier := {p | ∀ σ ∈ existsSurjectiveMapRingHom 𝔥, a p.1 σ = arithmeticActionImpl p.2.1 σ ∧ j p.1 σ ^ 2 = (den p.2.1 σ).det ^ (2 * w)}
  mul_mem' := fun {p q} hp hq σ t => by
    obtain ⟨b1Impl, b2Impl⟩ := hp _ (invMulCancelMulInvCancMem d q.1 t)
    rw [Prod.fst_mul, Prod.snd_mul, endMulApply d _ _ t, idealInProof_19 d _ _ t, arithmeticActionIdentity _ _ t.1, denIdentity _ _ t.1, mul_pow, mul_pow,
      b1Impl, b2Impl, (hq σ t).2, (hq σ t).1]
    exact ⟨rfl, rfl⟩
  one_mem' := fun σ t => ⟨(d.mul σ t).1.trans arithmeticActionEqEval.symm, powEqDen d t⟩
  inv_mem' := fun {p} hp σ t => by
    have m := invMulCancelMulInvCancMem d p.1⁻¹ t
    obtain ⟨b1Impl, b2Impl⟩ := hp _ m
    have e : a p.1⁻¹ σ = arithmeticActionImpl (p.2⁻¹).1 σ := by rw [← BijectiveFderivCondition.invMemInvMulCancelEq p.2 m.1, ← b1Impl, mulInvCancelSubgroupEq d _ t]
    have e1 := powEqDen d t
    rw [← mul_inv_cancel p.1, ← mul_inv_cancel p.2, idealInProof_19 d _ _ t, denIdentity _ _ t.1, mul_pow, mul_pow, b2Impl, ← e] at e1
    exact ⟨e, mul_left_cancel₀ (pow_ne_zero _ (denNeZero _ m.1)) e1⟩
theorem comapDistinct {K A : Type} [Group K] [Group A] (p : K →* A) (L : Subgroup K) (h : L.FiniteIndex) :
    (L.map p).relIndex p.range ≠ 0 :=
  Subgroup.index_comap _ p ▸ (Subgroup.finiteIndex_of_le (Subgroup.le_comap_map p L)).index_ne_zero
theorem comapFiniteIndex {K A : Type} [Group K] [Group A] (p : K →* A) (L : Subgroup A) (h : L.FiniteIndex) :
    (L.comap p).FiniteIndex := ⟨(Subgroup.index_comap L p).symm ▸ Subgroup.FiniteIndex.index_ne_zero⟩
structure Pair (d : BaseRedAlgebraMapOnFunData 𝔥 a j w) (M : ℕ) (Λ : Subgroup G) (Δ : Subgroup (submoduleAddSubmonoid g)) : Prop where
  inlEqMvPolynomial : Λ.Normal
  fin : Λ.FiniteIndex
  le : Δ ≤ adjoinLeSubmodule g M
  up : ∀ γ ∈ Λ, ∃ δ ∈ Δ, (γ, δ) ∈ subgroupInProof_118 d
  totalDegreeIffEval : ∀ δ ∈ Δ, ∃ γ ∈ Λ, (γ, δ) ∈ subgroupInProof_118 d
  cof : ∀ W ⊆ existsSurjectiveMapRingHom 𝔥, W.Nonempty → AtTopCondition_4 M W (Δ ⊓ mvPolynomialIffMatrix W)
theorem comapEqValuation (S : mvPolynomialInProof_2 𝔥 a j w G₀ M 𝒯) (singleMembership : Λ.FiniteIndex) : ∃ Λ₀ ≤ Λ, ∃ Δ, Pair S.existsMvPolynomialIdeal M Λ₀ Δ := by
  let p := (MonoidHom.fst G (submoduleAddSubmonoid g)).comp (subgroupInProof_118 S.existsMvPolynomialIdeal).subtype
  let q := (MonoidHom.snd G (submoduleAddSubmonoid g)).comp (subgroupInProof_118 S.existsMvPolynomialIdeal).subtype
  have s := comapFiniteIndex q _ (SiegelModularVarieties.submoduleMatrix_24 g M 𝒯 S.maxIdentity).2.2.1
  have := S.fin
  have r : p.range.FiniteIndex := Subgroup.finiteIndex_of_le (H := G₀) fun γ u => (S.rep γ u).elim fun δ v =>
    ⟨⟨(γ, δ), fun σ t => ⟨(v σ t).1, by rw [(v σ t).2, ← pow_mul, mul_comm]⟩⟩, rfl⟩
  have f1 : (((adjoinLeSubmodule g M).comap q).map p).FiniteIndex := ⟨by
    rw [← Subgroup.relIndex_top_right]
    exact Subgroup.relIndex_ne_zero_trans (comapDistinct p _ s) ((Subgroup.relIndex_top_right p.range).trans_ne r.index_ne_zero)⟩
  have f2 : (Λ ⊓ ((adjoinLeSubmodule g M).comap q).map p).normalCore.FiniteIndex := inferInstance
  have le := (Λ ⊓ ((adjoinLeSubmodule g M).comap q).map p).normalCore_le
  have := comapFiniteIndex p _ f2
  have le2Impl : (((Λ ⊓ ((adjoinLeSubmodule g M).comap q).map p).normalCore.comap p ⊓ (adjoinLeSubmodule g M).comap q).map q) ≤ adjoinLeSubmodule g M :=
    fun _ ⟨_, u, e⟩ => e ▸ u.2
  refine ⟨_, le.trans inf_le_left, _, inferInstance, f2, le2Impl, fun γ u => ?_, fun _ ⟨x, u, e⟩ => ⟨_, u.1, e ▸ x.2⟩,
    fun W hW ⟨τ, t⟩ => ⟨inf_le_left.trans le2Impl, inf_le_right, ⟨?_⟩⟩⟩
  · obtain ⟨x, v, rfl⟩ := (le u).2
    exact ⟨_, ⟨x, ⟨u, v⟩, rfl⟩, x.2⟩
  · rw [Subgroup.inf_subgroupOf_right]
    exact Subgroup.relIndex_ne_zero_trans (comapDistinct q _ inferInstance) fun z => (submoduleMatrixInfLeLeft S.maxIdentity W).fin.index_ne_zero
      (Subgroup.relIndex_eq_zero_of_le_left (K := q.range) (fun δ u => (S.sep δ u.1 τ (hW t) (hW ((u.2 τ (hW t).1).2 t))).elim
        fun γ v => ⟨⟨(γ, δ), v.2⟩, rfl⟩) z)

theorem filterSpanBound (H : subringConditionYPairCondition_2.filterInProof_5) : DenDetCondition g := fun γ _ h => (subringConditionYPairCondition_2.arithmeticActionEqMatrix_2 H.ac γ h).2.2
theorem pNeNatDegree (H : subringConditionYPairCondition_2.filterInProof_5) (l : MatrixZModCondition g M 𝒯) : ∃ e : ℕ, 0 < e ∧ ∀ δ ∈ adjoinLeSubmodule g M, ∀ τ ∈ pNeEval g, ∀ s : ℂ,
    spanBound M (arithmeticActionImpl δ.1 τ) = s • spanBound M τ → s ^ (2 * e) = (den δ.1 τ).det ^ e := by
  obtain ⟨e, e0, -, st⟩ := H.st g M 𝒯 l
  refine ⟨e, e0, fun δ m τ t s hs => ?_⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.1 ((H.a2 g M 𝒯 l).2.2.2.1 τ t)
  have e1 := (st 1 _ (MvPolynomial.isHomogeneous_X ℂ i)).inv δ m τ t
  simp only [MvPolynomial.eval_X, hs, Pi.smul_apply, smul_eq_mul, mul_pow, mul_one] at e1
  exact mul_right_cancel₀ (pow_ne_zero _ hi) e1
theorem low (H : subringConditionYPairCondition_2.filterInProof_5) (l : MatrixZModCondition g M 𝒯) : ∃ B : ℝ, ∀ τ ∈ pNeEval g, 1 ≤ B * ‖spanBound M τ‖ ^ 2 * nonnegativeInProof τ := by
  obtain ⟨-, -, c₁, c, η, hc, cc, -, red, -, bs⟩ := id l
  obtain ⟨B, constantZeroImpl, hB⟩ := subringConditionYPairCondition_2.detNonneg (g := g) H.s4Impl hc
  obtain ⟨D, δ, δ0, hD⟩ := bs.decay
  refine ⟨(1 + B) / δ ^ 2, fun τ t => ?_⟩
  obtain ⟨γ, r⟩ := red τ t
  replace r := (H.valuationSubringMembership g).2.1 c₁ c _ hc cc r
  obtain ⟨i, hi⟩ := (hD _ r).1
  have b1Impl := pow_le_pow_left₀ δ0.le (hi.trans (norm_le_pi_norm _ i)) 2
  have b2Impl : nonnegativeInProof (arithmeticActionImpl γ.1 τ) * ‖(den γ.1 τ).det‖ = nonnegativeInProof τ := (cardEqLinearMap (filterSpanBound H) ⊤).matrixCons ⟨γ, trivial⟩ ⟨τ, t⟩
  obtain ⟨b3Impl, b4Impl⟩ := nonnegativeEqDet r.1
  have pointSubmoduleLePow := (hB _ r).2.2.1.trans (mul_le_mul_of_nonneg_left ((le_mul_of_one_le_left r.1.2.det_pos.le
    (one_le_pow₀ (n := g) one_le_two)).trans_eq b4Impl.symm) constantZeroImpl.le)
  have phiInProof : 1 ≤ (1 + B) * nonnegativeInProof (arithmeticActionImpl γ.1 τ) := by
    by_contra z
    have := mul_pos constantZeroImpl b3Impl
    nlinarith
  rw [(H.a2 g M 𝒯 l).2.2.2.2.2.2.1 γ τ t] at b1Impl
  rw [← b2Impl, div_mul_eq_mul_div, div_mul_eq_mul_div, one_le_div (by positivity)]
  exact (one_mul _).ge.trans ((mul_le_mul phiInProof b1Impl (by positivity) (by positivity)).trans_eq (by ring))
theorem powPos_28 (H : subringConditionYPairCondition_2.filterInProof_5) (l : MatrixZModCondition g M 𝒯) (le : Δ ≤ adjoinLeSubmodule g M) (h : SubgroupArithmeticActionDenToCData Δ k f) :
    ∃ e b : ℕ, 0 < e ∧ SubgroupArithmeticActionSpanBound (pNeEval g) Δ M b fun τ => f τ ^ e := by
  obtain ⟨e, e0, he⟩ := pNeNatDegree H l
  obtain ⟨B, hB⟩ := low H l
  obtain ⟨C, hC⟩ := (h.pow e).bdd
  refine ⟨e, 2 * (k * e), e0, (h.pow e).differentiableAtGtTop, ?_, C * B ^ (k * e), fun τ t => ?_⟩
  · rintro τ t _ - s ⟨⟨δ, u, rfl⟩, v⟩
    rw [(h.pow e).inv δ u τ t, mul_comm k, ← mul_assoc, pow_mul s, he δ (le u) τ t s v, pow_mul]
  · have p := (nonnegativeEqDet t).1
    have q := pos_of_mul_pos_left (one_pos.trans_le (hB τ t)) p.le
    refine (le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ (n := k * e) (hB τ t))).trans ?_
    rw [mul_pow, mul_left_comm, mul_assoc, pow_mul _ 2, ← mul_pow B, mul_comm C]
    exact mul_le_mul_of_nonneg_left (hC τ t) (by positivity)
theorem isEmptyOrNonemptyZeroDivLe {W W' : Set (Pt g)} {Δ' : Subgroup (submoduleAddSubmonoid g)} (h : SubgroupArithmeticActionSpanBound W Δ M k f) (s : W' ⊆ W) (le : Δ' ≤ Δ) :
    SubgroupArithmeticActionSpanBound W' Δ' M k f :=
  ⟨h.differentiableAtGtTop.mono fun _ u => s u, fun τ t τ' t' c ⟨⟨δ, u, e⟩, v⟩ => h.inv τ (s t) τ' (s t') c ⟨⟨δ, le u, e⟩, v⟩,
    h.bdd.imp fun _ u τ t => u τ (s t)⟩
theorem aevalIdentityPos_3 (H : subringConditionYPairCondition_2.filterInProof_5) (S : mvPolynomialInProof_2 𝔥 a j w G₀ M 𝒯) (P : Pair S.existsMvPolynomialIdeal M Λ Δ) (h : SubgroupArithmeticActionSpanBound (pNeEval g) Δ M k f)
    {T : Finset (toLexInProof g M)} (hT : T ∈ 𝒯) : ∃ n, 0 < n ∧ (fun τ => (aevalIdentity_3 M T τ * f τ) ^ n) ∈ formsImpl 𝔥 a j w Λ := by
  obtain ⟨e, e0, he⟩ := pNeNatDegree H S.maxIdentity
  obtain ⟨st, -, -, -, -, -, -, afImpl⟩ := H.a2 g M 𝒯 S.maxIdentity
  have ch : SpanBoundBddAevalIdentityData M (4 ^ g) (aevalIdentity_3 M T) := by
    convert afImpl _ _ (subringConditionYPairCondition_2.prodMemMvPolynomial S.maxIdentity hT) using 1
    funext τ
    simp [aevalIdentity_3]
  have v := addGtMul_5 (monoBdd subset_rfl ch) h
  obtain ⟨C, δ, n, C0, δ0, hs⟩ := subringConditionYPairCondition_2.sqrtBound H S (fderivGt_3 1)
  obtain ⟨K, hK⟩ := subringConditionYPairCondition_2.expLeK δ0 (g * (4 ^ g + k))
  obtain ⟨C', hC'⟩ := h.bdd
  have finsuppStrictBound := S.existsMvPolynomialIdeal.pos
  simp only [norm_one] at hs
  generalize 4 ^ g = N at v hs hK
  refine ⟨4 * (e * w), by positivity, 2 * (e * (N + k)), (v.differentiableAtGtTop.mono fun _ u => u.1).pow _, fun γ u τ t => ?_,
    ((C * C') ^ 4 * C ^ (N + k) * K) ^ (2 * (e * w)), 0, fun τ t _ _ => ?_⟩
  · obtain ⟨d, d1, d2⟩ := P.up γ u
    obtain ⟨s, -, hs⟩ := (st d).1 (P.le d1) τ t.1
    have e1 : a γ τ = arithmeticActionImpl d.1 τ := (d2 τ t).1
    have e2 : j γ τ ^ 2 = (den d.1 τ).det ^ (2 * w) := (d2 τ t).2
    have e3Impl : (s ^ (N + k)) ^ (4 * (e * w)) = j γ τ ^ (2 * (e * (N + k))) :=
      calc _ = (s ^ (2 * e)) ^ (2 * w * (N + k)) := by ring
        _ = _ := by rw [he d (P.le d1) τ t.1 s hs, pow_mul (j γ τ), e2]; ring
    rw [e1, v.inv τ t.1 _ (BijectiveFderivCondition.arithmeticActionMembership d t.1) s ⟨⟨d, d1, rfl⟩, hs⟩, mul_pow, e3Impl]
  · obtain ⟨x, x0, -, h2, h3⟩ := hs τ t
    have p := detPos t
    have b1Impl := pow_le_pow_left₀ (by positivity) (mul_le_mul (h2 T hT) (hC' τ t.1) (norm_nonneg _) (by positivity)) 4
    have b2Impl := pow_le_pow_left₀ (by positivity) h3 (N + k)
    have b3Impl : Real.exp (-(δ * x)) ^ 4 ≤ Real.exp (-(δ * x)) :=
      pow_le_of_le_one (by positivity) (Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))) (by norm_num)
    have b4Impl : ‖aevalIdentity_3 M T τ * f τ‖ ^ 4 * (τ.map im).det ^ (N + k) ≤ (C * C') ^ 4 * C ^ (N + k) * K :=
      calc _ ≤ _ := norm_mul (aevalIdentity_3 M T τ) (f τ) ▸ mul_le_mul_of_nonneg_right b1Impl (pow_pos p (N + k)).le
        _ = (C * C') ^ 4 * (Real.exp (-(δ * x)) ^ 4 * (‖spanBound M τ‖ ^ 4 * (τ.map im).det) ^ (N + k)) := by ring
        _ ≤ (C * C') ^ 4 * (Real.exp (-(δ * x)) * (C * (1 + x) ^ g) ^ (N + k)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul b3Impl b2Impl (by positivity) (by positivity)) (by positivity)
        _ = (C * C') ^ 4 * C ^ (N + k) * (Real.exp (-(δ * x)) * (1 + x) ^ (g * (N + k))) := by
          rw [mul_pow C (_ ^ g), ← pow_mul]
          generalize (1 + x) ^ _ = z
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hK x x0) (by positivity)
    rw [pow_zero, mul_one, norm_pow]
    refine le_of_eq_of_le ?_ (pow_le_pow_left₀ (by positivity) b4Impl _)
    generalize ‖aevalIdentity_3 M T τ * f τ‖ = z
    ring

theorem mvPolynomialEqAeval_2 (hF : IdealMvPolynomialCondition_4) (H : subringConditionYPairCondition_2.filterInProof_5) (S : mvPolynomialInProof_2 𝔥 a j w G₀ M 𝒯) (P : Pair S.existsMvPolynomialIdeal M Λ Δ) {𝔩 : Lie g} {τ₀ : Pt g}
    (hN : SubSubmoduleCondition 𝔩 τ₀) (hW : submoduleSubmodule 𝔩 τ₀ ⊆ existsSurjectiveMapRingHom 𝔥) : Subvariety (existsSurjectiveMapRingHom 𝔥) (formsImpl 𝔥 a j w Λ) (inrBound a Λ (submoduleSubmodule 𝔩 τ₀)) := by
  have d := S.existsMvPolynomialIdeal
  have t₀ : τ₀ ∈ submoduleSubmodule 𝔩 τ₀ := (SiegelModularVarieties.hselfUnfold g 𝔩 τ₀ hN).1
  have ssImpl := wInclusion (valuationIdentityNormal d Λ) hW
  refine ⟨isClosedIffTop.2 ⟨inrBoundSubsetX (valuationIdentityNormal d Λ) hW, fun q hq n => by_contra fun z => n ?_⟩, ⟨_, ssImpl t₀⟩,
    fun Y Z y z u => ?_⟩
  · have := P.fin
    obtain ⟨-, -, _, _, _, -, -, -, -, -, bs⟩ := id S.maxIdentity
    obtain ⟨T, hT, hq'⟩ := bs.aevalIdentity_3 q hq.1
    obtain ⟨k, f, f1, f2, f3Impl⟩ := totalDegreeEqAeval_2 (filterSpanBound H) Δ hq.1 ((finite_range fun c : G ⧸ Λ => a c.out⁻¹ q).inter_of_left
      {t | ∀ δ ∈ Δ, arithmeticActionImpl δ.1 q ≠ t}) fun _ ⟨⟨c, e⟩, v⟩ => ⟨e ▸ (invMulCancelMulInvCancMem d _ hq).1, v⟩
    obtain ⟨e, b, e0, u⟩ := powPos_28 H S.maxIdentity P.le f1
    obtain ⟨s, s0, σ, hσ, hx⟩ := inlMemCone hF S.maxIdentity hN (P.cof _ hW ⟨_, t₀⟩) (fun _ : Unit => b) (fun _ τ => f τ ^ e)
      (fun _ => isEmptyOrNonemptyZeroDivLe u (fun _ v => v.1) inf_le_left) (Sum.elim (spanBound M q) fun _ => f q ^ e) (fun R hR => by
        set B : toLexInProof g M ⊕ Unit → ℕ := Sum.elim (fun _ => 1) fun _ => b
        set U : toLexInProof g M ⊕ Unit → Pt g → ℂ := Sum.elim (fun i τ => spanBound M τ i) fun _ τ => f τ ^ e
        have hU : ∀ i, SubgroupArithmeticActionSpanBound (pNeEval g) Δ M (B i) (U i) := by
          rintro (i | i)
          exacts [monoBdd subset_rfl (by
            simpa [B, U] using (H.a2 g M 𝒯 S.maxIdentity).2.2.2.2.2.2.2 1 _ (MvPolynomial.isHomogeneous_X ℂ i)), u]
        have analyticAtInProof : ∀ τ ∈ submoduleSubmodule 𝔩 τ₀, aevalNeIdeal B U τ R = 0 := fun τ t => Polynomial.eq_zero_of_infinite_isRoot _
          ((finite_singleton (0 : ℂ)).infinite_compl.mono fun s hs =>
            (evalIdentity_122 B U τ R s).trans (hR _ ⟨s, hs, τ, t, fun _ => rfl⟩))
        have l1 : aevalNeIdeal B U q R = 0 := Polynomial.ext fun n => by_contra fun ne => by
          obtain ⟨m, m0, k', F⟩ := aevalIdentityPos_3 H S P (coeffGt_2 hU R n) hT
          refine z ⟨_, ⟨k', F⟩, pow_ne_zero _ (mul_ne_zero hq' ne), ?_⟩
          rintro _ ⟨γ, v, τ, t, rfl⟩
          refine (F.inv γ v τ (hW t)).trans ?_
          rw [analyticAtInProof τ t, Polynomial.coeff_zero, mul_zero, zero_pow m0.ne', mul_zero]
        have l2Impl := evalIdentity_122 B U q R 1
        rw [l1, Polynomial.eval_zero, show (fun i => 1 ^ B i * U i q) = Sum.elim (spanBound M q) fun _ => f q ^ e from
          funext (by rintro (i | i) <;> simp [U])] at l2Impl
        exact l2Impl.symm) ⟨T, hT, hq'⟩
    have m := hW hσ
    have f4 : f σ ≠ 0 := fun v => pow_ne_zero e f2 ((hx (.inr ())).trans (by simp [v, e0.ne']))
    obtain ⟨δ, naturalInProof_38, derivationInProof_10⟩ := bs.sep σ hσ.1 q hq.1 ⟨s, s0, funext fun i => by simpa using hx (.inl i)⟩
    obtain ⟨γ, -, gcdInProof_3⟩ := S.sep δ naturalInProof_38 σ m (derivationInProof_10 ▸ hq)
    obtain ⟨r, hr⟩ := QuotientGroup.mk_out_eq_mul Λ γ
    have e1 : a (γ : G ⧸ Λ).out⁻¹ q = a r.1⁻¹ σ := by
      rw [hr, derivationInProof_10, ← (gcdInProof_3 σ m).1, ← endMulApply d _ _ m, _root_.mul_inv_rev, inv_mul_cancel_right]
    obtain ⟨β, hAevalEqDFunLike, hCardEqPolynomialIdentity⟩ := P.up _ (inv_mem r.2)
    by_contra n
    refine mul_ne_zero (pow_ne_zero k (denNeZero β hσ.1)) f4 ((f1.inv β hAevalEqDFunLike σ hσ.1).symm.trans
      (f3Impl _ ⟨⟨γ, e1.trans (hCardEqPolynomialIdentity σ m).1⟩, fun δ' v e' => n ?_⟩))
    obtain ⟨γ', v1, v2⟩ := P.totalDegreeIffEval δ' v
    exact ⟨γ'⁻¹ * r.1⁻¹, mul_mem (inv_mem v1) (inv_mem r.2), σ, hσ, by
      rw [endMulApply d _ _ m, ((hCardEqPolynomialIdentity σ m).1.trans e'.symm).trans (v2 q hq).1.symm, isUnitNonsingInvDetIsUnit d _ hq]⟩
  · have k : ∀ Y, Closed (existsSurjectiveMapRingHom 𝔥) (formsImpl 𝔥 a j w Λ) Y → ¬ inrBound a Λ (submoduleSubmodule 𝔩 τ₀) ⊆ Y → ∃ f, OpensDifferentiableAtToMulData (existsSurjectiveMapRingHom 𝔥) f ∧
        (∃ x ∈ submoduleSubmodule 𝔩 τ₀, f x ≠ 0) ∧ ∀ x ∈ Y, f x = 0 := fun Y y n => by
      obtain ⟨_, ⟨γ, v, x, t, rfl⟩, n⟩ := not_subset.1 n
      obtain ⟨f, ⟨_, f1⟩, f2, f3Impl⟩ := (isClosedIffTop.1 y).2 x (hW t) fun c => n (mulEqOne_60 d y γ v x c)
      exact ⟨f, f1.holo, ⟨x, t, f2⟩, f3Impl⟩
    by_contra n
    obtain ⟨f, f1, ⟨x, t, f2⟩, f3Impl⟩ := k Y y fun c => n (.inl c)
    obtain ⟨f', hLogEqLogNatCastNonneg_3, ⟨x', t', hLogEqLogNatCastNonneg_2⟩, hLogEqLogNatCastNonneg_8⟩ := k Z z fun c => n (.inr c)
    obtain ⟨D, Φ, c⟩ := SiegelModularVarieties.submoduleMemInf g 𝔩 τ₀ hN
    obtain ⟨p, hp, rfl⟩ := c.evalDistinct.ge t
    obtain ⟨p', hp', rfl⟩ := c.evalDistinct.ge t'
    exact ((SiegelModularVarieties.hwHf _ D _ c.op c.conv (differentiableOnGt c (u := f) (f1.mono fun _ v => hW v))).2 _
      (differentiableOnGt c (u := f') (hLogEqLogNatCastNonneg_3.mono fun _ v => hW v)) fun x v => mul_eq_zero.2
        ((u (ssImpl (c.evalDistinct.le ⟨x, v, rfl⟩))).imp (f3Impl _) (hLogEqLogNatCastNonneg_8 _))).elim (fun v => f2 (v p hp)) fun v => hLogEqLogNatCastNonneg_2 (v p' hp')

end SubdomainZilberPink.DiffContDiffOnDifferentiableOnData
