import P.SpecialClosureComplexity.AdicCongruenceSubgroups.RelIndexSubgroupOf
import P.SpecialClosureComplexity.AdicRootDecompositions.FullCondition

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open PureShimuraBounds.X
set_option autoImplicit false
namespace PureShimura.AdicIndexBounds
open Matrix
open L (MvPolynomialIsHomogeneousCondition)
section relIndexSubgroupOf_13
variable {Γ : Type} [Group Γ]
end relIndexSubgroupOf_13
section relIndexSubgroupOf_14
open Matrix
variable {n : ℕ} {L : LieLattice n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : SubsemiringDepSubringCondition n l}
end relIndexSubgroupOf_14
section relIndexSubgroupOf_17
open Matrix
variable {n : ℕ} {L : LieLattice n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : SubsemiringDepSubringCondition n l}
end relIndexSubgroupOf_17
section relIndexSubgroupOf_10
open Matrix
theorem matrixSubring_37 [PureShimuraBounds.T.Sc] (secInProof_7 : PureShimura.AdicIndexBounds.T.FinrankValuationConditionCondition) (c : ℕ) : PureShimuraBounds.T.matrixInProof_7 (PureShimuraBounds.T.subringInProof_5 c) (PureShimuraBounds.T.mvPolynomialInProof_3 1) PureShimuraBounds.T.subringInProof_5 fun RangeStepCondition_2 : ℕ => ∀ (n : ℕ) (L : LieLattice n) (l : ℕ) [Fact l.Prime] (a β : ℕ) (B : Prop)
    (δ w t : SubsemiringDepSubringCondition n l) (d : subInProof_13 L l c a β B δ w t), B → Bd (subIffIdeal l) ((l : ℝ) ^ (2 * a + RangeStepCondition_2 * β)) t := by
  obtain ⟨RangeStepCondition_2, hG⟩ := secInProof_7 c
  refine ⟨RangeStepCondition_2, fun n L l _ a β B δ w t d hB => ?_⟩
  have hAlgebraMapNeZero : (0 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).pos
  have hl1Impl : (1 : ℝ) ≤ l := by exact_mod_cast (Fact.out : l.Prime).one_lt.le
  have hlq : (l : ℚ_[l]) ≠ 0 := by exact_mod_cast (Fact.out : l.Prime).ne_zero
  have hc2Impl : 2 ≤ c := by have := d.ok.1.1; omega
  have hAdjoinMembership_4 := hG n L ℚ_[l] (subIffIdeal l) ((l : ℝ) ^ β) d.ok.1
  have hx2 : Zd L 2 d.x := d.ty.1.cardIdentityEqZero.2.1
  have hxc : Zd L c d.x := by
    have h2 : (⨆ i ∈ Set.Icc (-((2 : ℕ) : ℤ)) ((2 : ℕ) : ℤ), wt L d.x i) = ⊤ := hx2
    show (⨆ i ∈ Set.Icc (-(c : ℤ)) (c : ℤ), wt L d.x i) = ⊤
    refine eq_top_iff.2 (h2.symm.le.trans (biSup_mono fun i hi => ?_))
    simp only [Set.mem_Icc] at hi ⊢
    push_cast at hi
    omega
  have hxb : subringInProof (subIffIdeal l) ((l : ℝ) ^ β) d.x := d.valuationLePow.1 d.x (by simp)
  choose π _ matrixInProof_956 hπ using fun i : ℤ => hAdjoinMembership_4 d.x hxc hxb {i}
  have hB0 : (0 : ℝ) ≤ ((l : ℝ) ^ β) ^ RangeStepCondition_2 := by positivity
  have hR0Impl : (0 : ℝ) ≤ (l : ℝ) ^ (2 * a) := by positivity
  have e2 : ((l : ℝ) ^ (2 * a + RangeStepCondition_2 * β)) = (l : ℝ) ^ (2 * a) * ((l : ℝ) ^ β) ^ RangeStepCondition_2 := by
    rw [← pow_mul, ← pow_add, mul_comm β RangeStepCondition_2]
  rw [d.tt.2.1 hB, e2]
  refine ⟨matrixInProof_533 L d.x hx2 d.t₀.1 (fun i => (l : ℚ_[l]) ^ ((a : ℤ) * i)) d.tt.2.2 π hπ _ _ ?_ matrixInProof_956 hR0Impl hB0,
    matrixInProof_533 L d.x hx2 (d.t₀⁻¹).1 (fun i => ((l : ℚ_[l]) ^ ((a : ℤ) * i))⁻¹) ?_ π hπ _ _ ?_ matrixInProof_956 hR0Impl hB0⟩
  · intro i h1 _
    rw [Padic.norm_p_zpow, ← _root_.zpow_natCast]
    exact zpow_le_zpow_right₀ hl1Impl (by push_cast; nlinarith)
  · intro i y hy
    exact lamIdentity_42 (zpow_ne_zero _ hlq) (d.tt.2.2 i y hy)
  · intro i _ h2
    rw [norm_inv, Padic.norm_p_zpow, ← _root_.zpow_neg, neg_neg, ← _root_.zpow_natCast]
    exact zpow_le_zpow_right₀ hl1Impl (by push_cast; nlinarith)
end relIndexSubgroupOf_10
section relIndexSubgroupOf_9
open Matrix
end relIndexSubgroupOf_9
section relIndexSubgroupOf_11
variable {Γ : Type} [Group Γ]
end relIndexSubgroupOf_11
section relIndexSubgroupOf_8
variable {Γ : Type} [Group Γ]
end relIndexSubgroupOf_8
section relIndexSubgroupOf_15
open Matrix
variable {n : ℕ} {l : ℕ} [Fact l.Prime]
end relIndexSubgroupOf_15
section relIndexSubgroupOf_16
open Matrix
theorem sublatticeSubEtaleCoordinates [PureShimuraBounds.T.Sc] (relIndexSubgroupOf_7 : PureShimura.AdicIndexBounds.T.MatrixLieCondition) (relIndexSubgroupOf_4 : PureShimura.AdicIndexBounds.T.MvPolynomialSubgroupCondition_23) (relIndexSubgroupOf_5 : PureShimura.AdicIndexBounds.T.MvPolynomialSubgroupCondition_34) (conjInProof_16 : PureShimura.AdicIndexBounds.T.AddSubgroupRowCondition) (relIndexSubgroupOf_2 : SubgroupRelIndexCondition) (relIndexSubgroupOf_6 : GeneralPositionCountCondition_2)
    (relIndexSubgroupOf_3 : PureShimura.AdicIndexBounds.T.MvPolynomialSubgroupCondition_2) (secInProof_7 : PureShimura.AdicIndexBounds.T.FinrankValuationConditionCondition) : PureShimura.AdicIndexBounds.T.MvPolynomialCondition_6 := by
  intro c
  obtain ⟨InlPolynomialCondition, hD⟩ := relIndexSubgroupOf_7 c
  obtain ⟨TorsionValuationSubringCondition, hT⟩ := relIndexSubgroupOf_4 c
  obtain ⟨FiniteDimensionalStarCondition, hM⟩ := relIndexSubgroupOf_5 c
  obtain ⟨sublatticeSub, hS⟩ := conjInProof_16 c
  obtain ⟨etaleCoordinates, hE⟩ := relIndexSubgroupOf_3 c
  obtain ⟨RangeStepCondition_2, hG⟩ := matrixSubring_37 secInProof_7 c
  refine ⟨max (max InlPolynomialCondition TorsionValuationSubringCondition) (max (max FiniteDimensionalStarCondition sublatticeSub) 1), fun C hC => ?_⟩
  simp only [max_le_iff] at hC
  obtain ⟨⟨hCD, evalEvalInProof_14⟩, ⟨hValueNonneg_31, hCS⟩, hcomapImpl⟩ := hC
  obtain ⟨CD', hD'⟩ := hD C hCD
  obtain ⟨hHTInProof_4, hT'⟩ := hT C evalEvalInProof_14
  obtain ⟨hHMInProof_2, hM'⟩ := hM C hValueNonneg_31
  obtain ⟨hHS_2, hS'⟩ := hS C hCS
  refine ⟨RangeStepCondition_2 + hHS_2 + (2 * hHS_2 + 1) * c ^ 2 + C * c ^ 2 + (2 * hHMInProof_2 + 1) * c ^ 2, ?_⟩
  intro n L l _ a β B δ w t d hB
  classical
  have hlpImpl : l.Prime := Fact.out
  have hLogEqMulPos : 0 < l := hlpImpl.pos
  have hl1Impl : (1 : ℝ) ≤ l := by exact_mod_cast hlpImpl.one_lt.le
  have hβ := valuePos_102 L d.ok.1
  have hnc : n ≤ c := by have := d.ok.1.1; omega
  have hn2 : n ^ 2 ≤ c ^ 2 := Nat.pow_le_pow_left hnc 2
  set subgroupSubgroup_2 := subgroupInProof_7 L l ⊓ comapIffValuation_2 {δ.1, w.1} with subgroupInProof_129
  set ZsImpl := G L ℚ_[l] ⊓ comapIffValuation_2 {δ.1, w.1} with relIndexSubgroupOf_12
  have hTMembership_3 : t ∈ ZsImpl := d.tt.1
  have realInProof_49 : t ∈ G L ℚ_[l] := (Subgroup.mem_inf.1 hTMembership_3).1
  obtain ⟨hSubgroupEqBy, s, hsZ, hst⟩ := hT' n L l a β B δ w t d hB
  have hE2Impl := (hE n L ℚ_[l] (subIffIdeal l) ((l : ℝ) ^ β) d.ok.1).2.1
  have htbImpl := hG n L l a β B δ w t d hB
  have hLe_135 : subgroupSubgroup_2 ≤ ZsImpl := fun g hg =>
    Subgroup.mem_inf.2 ⟨(gMemMatrix_2 L (Subgroup.mem_inf.1 hg).1).1, (Subgroup.mem_inf.1 hg).2⟩
  have hSubgroupEqInfLeLeft_2 : subgroupSubgroup_2 ≤ subgroupInProof_7 L l := inf_le_left
  have hGMembership : ∀ g ∈ subgroupInProof_7 L l, g ∈ ZsImpl → g ∈ subgroupSubgroup_2 := fun g h1 h2 => Subgroup.mem_inf.2 ⟨h1, (Subgroup.mem_inf.1 h2).2⟩
  have hHcomapIdentity := valuePosOutLe d C hcomapImpl
  have hSubgroupEqInfLeLeft : d.P C ≤ subgroupInProof_7 L l := hHcomapIdentity.trans inf_le_left
  have hPG : ∀ k ∈ d.P C, k ∈ G L ℚ_[l] := fun k hk => (gMemMatrix_2 L (hSubgroupEqInfLeLeft hk)).1
  have hPe : ∀ k ∈ d.P C, k ∈ comapIffValuation_2 {d.e} := fun k hk => by
    obtain ⟨h1, _⟩ := Subgroup.mem_inf.1 hk
    obtain ⟨h2, _⟩ := Subgroup.mem_inf.1 h1
    obtain ⟨h3, _⟩ := Subgroup.mem_inf.1 h2
    obtain ⟨_, h5⟩ := Subgroup.mem_inf.1 h3
    exact gMembership_18 (by simp) h5
  have hMulIdentity_205 : ∀ x y z : SubsemiringDepSubringCondition n l, x ∈ G L ℚ_[l] → y ∈ G L ℚ_[l] → z ∈ G L ℚ_[l] → x * y * z ∈ G L ℚ_[l] :=
    fun x y z hx hy hz => (G L ℚ_[l]).mul_mem ((G L ℚ_[l]).mul_mem hx hy) hz
  have hcomm : ∀ z ∈ ZsImpl, subgroupSubgroup_2.relIndex (subgroupSubgroup_2.map (MulAut.conj z).toMonoidHom) ≠ 0 := by
    intro z hz
    obtain ⟨N, hN⟩ := existsOutPrime_4 z
    obtain ⟨s', _, hs'⟩ := mulMemSubgroup_4 relIndexSubgroupOf_6 L (2 * N) β hβ
    refine (relIndexDistinct subgroupSubgroup_2 (subgroupInProof_7 L l) _ s' ?_ ?_).1
    · intro g hg
      obtain ⟨k, hk, rfl⟩ := Subgroup.mem_map.1 hg
      obtain ⟨hKMembership_2, i1Impl, i2Impl⟩ := gMemMatrix_2 L (hSubgroupEqInfLeLeft_2 hk)
      have hzG : z ∈ G L ℚ_[l] := (Subgroup.mem_inf.1 hz).1
      have e : (MulAut.conj z).toMonoidHom k = z * k * z⁻¹ := by simp [MulAut.conj_apply]
      rw [e]
      exact hs' _ (hMulIdentity_205 _ _ _ hzG hKMembership_2 ((G L ℚ_[l]).inv_mem hzG)) (unitsValMul hN i1Impl i2Impl)
    · intro g hg g' hg' h3
      have hle := mulAutBound ZsImpl subgroupSubgroup_2 hLe_135 hz
      exact hGMembership _ h3 (ZsImpl.mul_mem (ZsImpl.inv_mem (hle hg)) (hle hg'))
  have hkeyImpl := mulMembership_22 d hB C hcomapImpl
  obtain ⟨sY, _, hsY⟩ := mulMemSubgroup_4 relIndexSubgroupOf_6 L (2 * (2 * a + RangeStepCondition_2 * β)) β hβ
  have hLogBound_71 : {y : SubsemiringDepSubringCondition n l ⧸ d.K' | ∃ k ∈ d.P C, ((k * t : SubsemiringDepSubringCondition n l) : SubsemiringDepSubringCondition n l ⧸ d.K') = y}.Finite := by
    refine (ncardLeCard_4 _ sY (fun a' => if h : ∃ k ∈ d.P C, a'⁻¹ * (t⁻¹ * k * t) ∈ subgroupInProof_7 L l then
      ((h.choose * t : SubsemiringDepSubringCondition n l) : SubsemiringDepSubringCondition n l ⧸ d.K') else ((1 : SubsemiringDepSubringCondition n l) : SubsemiringDepSubringCondition n l ⧸ d.K')) ?_).1
    rintro _ ⟨k, hk, rfl⟩
    obtain ⟨hKMembership_2, i1Impl, i2Impl⟩ := gMemMatrix_2 L (hSubgroupEqInfLeLeft hk)
    have hb : Bd (subIffIdeal l) ((l : ℝ) ^ (2 * (2 * a + RangeStepCondition_2 * β))) (t⁻¹ * k * t) := by
      have := unitsValMul (invInv_2 htbImpl) i1Impl i2Impl
      rwa [inv_inv] at this
    obtain ⟨a', ha', h3⟩ := hsY _ (hMulIdentity_205 _ _ _ ((G L ℚ_[l]).inv_mem realInProof_49) hKMembership_2 realInProof_49) hb
    have hex : ∃ k ∈ d.P C, a'⁻¹ * (t⁻¹ * k * t) ∈ subgroupInProof_7 L l := ⟨k, hk, h3⟩
    refine ⟨a', ha', ?_⟩
    simp only [dif_pos hex]
    obtain ⟨hk0Impl, hPowBound_74⟩ := hex.choose_spec
    apply QuotientGroup.eq.2
    have e : (hex.choose * t)⁻¹ * (k * t) = t⁻¹ * (hex.choose⁻¹ * k) * t := by group
    rw [e]
    refine hkeyImpl _ ((d.P C).mul_mem ((d.P C).inv_mem hk0Impl) hk) ?_
    have e2 : t⁻¹ * (hex.choose⁻¹ * k) * t =
        (a'⁻¹ * (t⁻¹ * hex.choose * t))⁻¹ * (a'⁻¹ * (t⁻¹ * k * t)) := by group
    rw [e2]
    exact (subgroupInProof_7 L l).mul_mem ((subgroupInProof_7 L l).inv_mem hPowBound_74) h3
  obtain ⟨s0, hConstantCoeffIdentity, hs0⟩ := relIndexSubgroupOf_6 n L l 0 (C * β)
  let f4 : SubsemiringDepSubringCondition n l → SubsemiringDepSubringCondition n l := fun a' =>
    if h : ∃ m ∈ subgroupSubgroup_2, a'⁻¹ * m ∈ mvPolynomialInProof_23 L (subIffIdeal l) ((l : ℝ) ^ (C * β))⁻¹ then h.choose else 1
  let s4Impl := (s0.filter (fun a' => ∃ m ∈ subgroupSubgroup_2, a'⁻¹ * m ∈ mvPolynomialInProof_23 L (subIffIdeal l) ((l : ℝ) ^ (C * β))⁻¹)).image f4
  have hCardBound_20 : s4Impl.card ≤ l ^ ((2 * 0 + C * β) * n ^ 2) :=
    (Finset.card_image_le.trans (Finset.card_filter_le _ _)).trans hConstantCoeffIdentity
  have hSBound_4 : ∀ a' ∈ s4Impl, a' ∈ subgroupSubgroup_2 := by
    intro a' ha'
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 ha'
    have hb' := (Finset.mem_filter.1 hb).2
    simp only [f4, dif_pos hb']
    exact hb'.choose_spec.1
  have hMulMembership_4 : ∀ m ∈ subgroupSubgroup_2, ∃ a' ∈ s4Impl, a'⁻¹ * m ∈ d.P C := by
    intro m hm
    obtain ⟨realInProof_59, i1Impl, i2Impl⟩ := gMemMatrix_2 L (hSubgroupEqInfLeLeft_2 hm)
    obtain ⟨b, hb, hbmImpl⟩ := hs0 m realInProof_59 ⟨by simpa using i1Impl, by simpa using i2Impl⟩
    have hex : ∃ m ∈ subgroupSubgroup_2, b⁻¹ * m ∈ mvPolynomialInProof_23 L (subIffIdeal l) ((l : ℝ) ^ (C * β))⁻¹ := ⟨m, hm, hbmImpl⟩
    refine ⟨f4 b, Finset.mem_image.2 ⟨b, Finset.mem_filter.2 ⟨hb, hex⟩, rfl⟩, ?_⟩
    simp only [f4, dif_pos hex]
    obtain ⟨hm0, hRelIndexSubgroupOf_3⟩ := hex.choose_spec
    have hmem : hex.choose⁻¹ * m ∈ subgroupSubgroup_2 := subgroupSubgroup_2.mul_mem (subgroupSubgroup_2.inv_mem hm0) hm
    have hMulNonneg : hex.choose⁻¹ * m ∈ mvPolynomialInProof_23 L (subIffIdeal l) ((l : ℝ) ^ (C * β))⁻¹ := by
      have e : hex.choose⁻¹ * m = (b⁻¹ * hex.choose)⁻¹ * (b⁻¹ * m) := by group
      rw [e]
      exact (mvPolynomialInProof_23 L (subIffIdeal l) _).mul_mem ((mvPolynomialInProof_23 L (subIffIdeal l) _).inv_mem hRelIndexSubgroupOf_3) hbmImpl
    exact kMembership_14 d hB C _ (hSubgroupEqInfLeLeft_2 hmem) (Subgroup.mem_inf.1 hmem).2 hMulNonneg
  have hN1 : ∀ k' ∈ d.P C, ∃ T : Finset (SubsemiringDepSubringCondition n l ⧸ d.K'), T.card ≤ l ^ ((2 * (hHMInProof_2 * β) + β) * n ^ 2) ∧
      ∀ k ∈ d.P C, (∃ g ∈ G L ℚ_[l], g.1 * d.e = d.e ∧ (k' * t)⁻¹ * g * (k * t) ∈ subgroupInProof_7 L l) →
        ((k * t : SubsemiringDepSubringCondition n l) : SubsemiringDepSubringCondition n l ⧸ d.K') ∈ T := by
    intro k' hk'
    obtain ⟨s1, hRelIndexSubgroupOf_5, hs1⟩ := mulMemSubgroup_4 relIndexSubgroupOf_6 L (hHMInProof_2 * β) β hβ
    let F : SubsemiringDepSubringCondition n l → SubsemiringDepSubringCondition n l ⧸ d.K' := fun a' =>
      if h : ∃ k ∈ d.P C, a'⁻¹ * (t⁻¹ * (k'⁻¹ * k) * t) ∈ subgroupInProof_7 L l then
        ((h.choose * t : SubsemiringDepSubringCondition n l) : SubsemiringDepSubringCondition n l ⧸ d.K') else ((1 : SubsemiringDepSubringCondition n l) : SubsemiringDepSubringCondition n l ⧸ d.K')
    refine ⟨s1.image F, Finset.card_image_le.trans hRelIndexSubgroupOf_5, ?_⟩
    rintro k hk ⟨g, hg, hgeImpl, h3⟩
    have hq : k'⁻¹ * k ∈ d.P C := (d.P C).mul_mem ((d.P C).inv_mem hk') hk
    have hHkIdentity_4 := hPG k' hk'
    have hg' : k'⁻¹ * g * k' ∈ G L ℚ_[l] := hMulIdentity_205 _ _ _ ((G L ℚ_[l]).inv_mem hHkIdentity_4) hg hHkIdentity_4
    have hAlgebraMapEqNotLt : (k'⁻¹ * g * k').1 * d.e = d.e := by
      obtain ⟨c1, c2⟩ := (Submonoid.mem_units_iff _ _).1 (hPe k' hk')
      rw [Submonoid.mem_centralizer_iff] at c1 c2
      have e1 := c1 d.e (Set.mem_singleton _)
      have e2 := c2 d.e (Set.mem_singleton _)
      rw [Units.val_mul, Units.val_mul, mul_assoc, ← e1, ← mul_assoc, mul_assoc ((k'⁻¹ : SubsemiringDepSubringCondition n l) : FlipCondition n ℚ_[l]), hgeImpl,
        ← e2, mul_assoc, Units.inv_mul, mul_one]
    have h3Impl : t⁻¹ * (k'⁻¹ * g * k') * (k'⁻¹ * k) * t ∈ subgroupInProof_7 L l := by
      have e : t⁻¹ * (k'⁻¹ * g * k') * (k'⁻¹ * k) * t = (k' * t)⁻¹ * g * (k * t) := by group
      rw [e]
      exact h3
    have hbdImpl := hM' n L l a β B δ w t d hB (k'⁻¹ * k) hq _ hg' hAlgebraMapEqNotLt h3Impl
    have resInProof_17 : t⁻¹ * (k'⁻¹ * k) * t ∈ G L ℚ_[l] := hMulIdentity_205 _ _ _ ((G L ℚ_[l]).inv_mem realInProof_49) (hPG _ hq) realInProof_49
    obtain ⟨a', ha', h4⟩ := hs1 _ resInProof_17 hbdImpl
    have hex : ∃ k ∈ d.P C, a'⁻¹ * (t⁻¹ * (k'⁻¹ * k) * t) ∈ subgroupInProof_7 L l := ⟨k, hk, h4⟩
    refine Finset.mem_image.2 ⟨a', ha', ?_⟩
    simp only [F, dif_pos hex]
    obtain ⟨hk0Impl, hOrderBound⟩ := hex.choose_spec
    apply QuotientGroup.eq.2
    have e : (hex.choose * t)⁻¹ * (k * t) = t⁻¹ * (hex.choose⁻¹ * k) * t := by group
    rw [e]
    refine hkeyImpl _ ((d.P C).mul_mem ((d.P C).inv_mem hk0Impl) hk) ?_
    have e2 : t⁻¹ * (hex.choose⁻¹ * k) * t =
        (a'⁻¹ * (t⁻¹ * (k'⁻¹ * hex.choose) * t))⁻¹ * (a'⁻¹ * (t⁻¹ * (k'⁻¹ * k) * t)) := by group
    rw [e2]
    exact (subgroupInProof_7 L l).mul_mem ((subgroupInProof_7 L l).inv_mem hOrderBound) h4
  have valuationCondition_99 : ∀ u, subfieldInProof_2 L (subIffIdeal l) c (LinearMap.range d.e.mulVecLin) (-d.h) ((l : ℝ) ^ (C / 2 * β))⁻¹ u →
      l ^ a ≤ l ^ (hHS_2 * β) * (subgroupInProof_7 L l).relIndex (ZsImpl ⊓ MulAction.stabilizer (SubsemiringDepSubringCondition n l) ((u * t : SubsemiringDepSubringCondition n l) : SubsemiringDepSubringCondition n l ⧸ d.K')) ∧
      (subgroupSubgroup_2.map (MulAut.conj t).toMonoidHom).relIndex
        (ZsImpl ⊓ MulAction.stabilizer (SubsemiringDepSubringCondition n l) ((u * t : SubsemiringDepSubringCondition n l) : SubsemiringDepSubringCondition n l ⧸ d.K')) ≤ l ^ ((2 * (hHS_2 * β) + β) * n ^ 2) := by
    intro u hu
    obtain ⟨intermediateFieldEqSubmodule, leSupLeftLeRflMem⟩ := hS' n L l a β B δ w t d hB u hu
    refine ⟨intermediateFieldEqSubmodule, ?_⟩
    obtain ⟨s2, hRelIndexSubgroupOf_4, hs2Impl⟩ := mulMemSubgroup_4 relIndexSubgroupOf_6 L (hHS_2 * β) β hβ
    refine ((relIndexDistinct (subgroupSubgroup_2.map (MulAut.conj t).toMonoidHom) ((subgroupInProof_7 L l).map (MulAut.conj t).toMonoidHom)
      (ZsImpl ⊓ MulAction.stabilizer (SubsemiringDepSubringCondition n l) ((u * t : SubsemiringDepSubringCondition n l) : SubsemiringDepSubringCondition n l ⧸ d.K')) (s2.image fun a' => t * a' * t⁻¹)
      ?_ ?_).2).trans (Finset.card_image_le.trans hRelIndexSubgroupOf_4)
    · intro g hg
      have hValueEqZero_21 : g ∈ ZsImpl := (Subgroup.mem_inf.1 hg).1
      have hDerivativeIdentity_2 : g ∈ G L ℚ_[l] := (Subgroup.mem_inf.1 hValueEqZero_21).1
      obtain ⟨a', ha', h4⟩ := hs2Impl _ (hMulIdentity_205 _ _ _ ((G L ℚ_[l]).inv_mem realInProof_49) hDerivativeIdentity_2 realInProof_49) (leSupLeftLeRflMem g hg)
      refine ⟨t * a' * t⁻¹, Finset.mem_image.2 ⟨a', ha', rfl⟩, Subgroup.mem_map.2 ⟨a'⁻¹ * (t⁻¹ * g * t), h4, ?_⟩⟩
      simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
      group
    · intro g hg g' hg' h3
      obtain ⟨k, hk, hKLeG⟩ := Subgroup.mem_map.1 h3
      simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at hKLeG
      have hk' : k = t⁻¹ * (g⁻¹ * g') * t := by rw [← hKLeG]; group
      have hRingHomIdentity_3 : k ∈ ZsImpl := by
        rw [hk']
        exact ZsImpl.mul_mem (ZsImpl.mul_mem (ZsImpl.inv_mem hTMembership_3)
          (ZsImpl.mul_mem (ZsImpl.inv_mem (Subgroup.mem_inf.1 hg).1) (Subgroup.mem_inf.1 hg').1)) hTMembership_3
      refine Subgroup.mem_map.2 ⟨k, hGMembership k hk hRingHomIdentity_3, ?_⟩
      simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
      exact hKLeG
  have hspImpl : ∀ k ∈ d.P C, ∃ g ∈ subgroupInProof_27 L ℚ_[l], t⁻¹ * g * k * t ∈ d.K' := by
    intro k hk
    refine ⟨t * (k * t⁻¹ * k⁻¹), (subgroupInProof_27 L ℚ_[l]).mul_mem hSubgroupEqBy
      (mulMemSubgroup_2 L hE2Impl k (submonoidMemUnitsIff_2 L (hPG k hk)) _ ((subgroupInProof_27 L ℚ_[l]).inv_mem hSubgroupEqBy)), ?_⟩
    have e : t⁻¹ * (t * (k * t⁻¹ * k⁻¹)) * k * t = k := by group
    rw [e]
    exact hHcomapIdentity hk
  have hrefl : ∀ k ∈ d.P C, ∃ g ∈ G L ℚ_[l], g.1 * d.e = d.e ∧ (k * t)⁻¹ * g * (k * t) ∈ subgroupInProof_7 L l :=
    fun k _ => ⟨1, (G L ℚ_[l]).one_mem, by simp, by simp⟩
  have hsymm : ∀ k ∈ d.P C, ∀ k' ∈ d.P C, (∃ g ∈ G L ℚ_[l], g.1 * d.e = d.e ∧ (k' * t)⁻¹ * g * (k * t) ∈ subgroupInProof_7 L l) →
      ∃ g ∈ G L ℚ_[l], g.1 * d.e = d.e ∧ (k * t)⁻¹ * g * (k' * t) ∈ subgroupInProof_7 L l := by
    rintro k _ k' _ ⟨g, hg, hgeImpl, h3⟩
    refine ⟨g⁻¹, (G L ℚ_[l]).inv_mem hg, ?_, ?_⟩
    · calc (g⁻¹).1 * d.e = (g⁻¹).1 * (g.1 * d.e) := by rw [hgeImpl]
        _ = d.e := by rw [← mul_assoc, Units.inv_mul, one_mul]
    · have e : (k * t)⁻¹ * g⁻¹ * (k' * t) = ((k' * t)⁻¹ * g * (k * t))⁻¹ := by group
      rw [e]
      exact (subgroupInProof_7 L l).inv_mem h3
  have hsep : ∀ k ∈ d.P C, ∀ k' ∈ d.P C, ((k * t : SubsemiringDepSubringCondition n l) : SubsemiringDepSubringCondition n l ⧸ d.K') = ((k' * t : SubsemiringDepSubringCondition n l) : SubsemiringDepSubringCondition n l ⧸ d.K') →
      ∃ g ∈ G L ℚ_[l], g.1 * d.e = d.e ∧ (k' * t)⁻¹ * g * (k * t) ∈ subgroupInProof_7 L l := by
    intro k _ k' _ h
    refine ⟨1, (G L ℚ_[l]).one_mem, by simp, ?_⟩
    rw [mul_one]
    exact (Subgroup.mem_inf.1 (QuotientGroup.eq.1 h.symm)).1
  obtain ⟨V, S, hV1, hV2, extInProof_4, hcnt⟩ := kEqCard d.K' (subgroupInProof_7 L l) ZsImpl subgroupSubgroup_2 (d.P C) (subgroupInProof_27 L ℚ_[l]) t
    (fun u => subfieldInProof_2 L (subIffIdeal l) c (LinearMap.range d.e.mulVecLin) (-d.h) ((l : ℝ) ^ (C / 2 * β))⁻¹ u)
    (fun k k' => ∃ g ∈ G L ℚ_[l], g.1 * d.e = d.e ∧ (k' * t)⁻¹ * g * (k * t) ∈ subgroupInProof_7 L l)
    (l ^ a) (l ^ (hHS_2 * β)) (l ^ ((2 * (hHS_2 * β) + β) * n ^ 2)) (l ^ ((2 * 0 + C * β) * n ^ 2))
    (l ^ ((2 * (hHMInProof_2 * β) + β) * n ^ 2))
    (pow_pos hLogEqMulPos a) inf_le_left hHcomapIdentity hTMembership_3 hSubgroupEqInfLeLeft_2 hLe_135 hGMembership
    (hD' n L l a β B δ w t d)
    (fun u hu => uMemSubgroup L (subIffIdeal l) hu)
    (fun m hm g hg => mulMemSubgroup_2 L hE2Impl m (submonoidMemUnitsIff_2 L (gMemMatrix_2 L (hSubgroupEqInfLeLeft_2 hm)).1) g hg)
    valuationCondition_99
    (fun S' hcommInProof_3 h1 h2 => relIndexDistinct_2 relIndexSubgroupOf_2 ZsImpl subgroupSubgroup_2 S' t s hTMembership_3 hsZ hst hLe_135 hcommInProof_3 hcomm h1 h2)
    hLogBound_71.toFinset (fun y => hLogBound_71.mem_toFinset)
    s4Impl hCardBound_20 hSBound_4 hMulMembership_4
    hrefl hsymm hsep hN1 hspImpl
  have inclInProof_2 : RangeStepCondition_2 ≤ RangeStepCondition_2 + hHS_2 + (2 * hHS_2 + 1) * c ^ 2 + C * c ^ 2 + (2 * hHMInProof_2 + 1) * c ^ 2 := by
    simp only [add_assoc]; exact Nat.le_add_right _ _
  refine ⟨V.card, S.card, ⟨⟨inf_le_left, hSubgroupEqInfLeLeft, mvPolynomialBound_21 d _ (by omega), realInProof_49,
    matrixInProof_590 htbImpl (pow_le_pow_right₀ hl1Impl (Nat.add_le_add_left (Nat.mul_le_mul inclInProof_2 le_rfl) _))⟩,
    ⟨V, le_rfl, hV1, hV2⟩,
    ⟨S, rfl, fun k hk => ⟨(extInProof_4 k hk).1, (extInProof_4 k hk).2.1,
      fun k' hk' g hg hgeImpl h3 => (extInProof_4 k hk).2.2 k' hk' ⟨g, hg, hgeImpl, h3⟩⟩⟩⟩, ?_⟩
  have h1 : (2 * (hHS_2 * β) + β) * n ^ 2 ≤ (2 * hHS_2 + 1) * c ^ 2 * β := by
    calc (2 * (hHS_2 * β) + β) * n ^ 2 = ((2 * hHS_2 + 1) * β) * n ^ 2 := by ring
      _ ≤ ((2 * hHS_2 + 1) * β) * c ^ 2 := Nat.mul_le_mul le_rfl hn2
      _ = (2 * hHS_2 + 1) * c ^ 2 * β := by ring
  have h2 : (2 * 0 + C * β) * n ^ 2 ≤ C * c ^ 2 * β := by
    calc (2 * 0 + C * β) * n ^ 2 = (C * β) * n ^ 2 := by ring
      _ ≤ (C * β) * c ^ 2 := Nat.mul_le_mul le_rfl hn2
      _ = C * c ^ 2 * β := by ring
  have h3 : (2 * (hHMInProof_2 * β) + β) * n ^ 2 ≤ (2 * hHMInProof_2 + 1) * c ^ 2 * β := by
    calc (2 * (hHMInProof_2 * β) + β) * n ^ 2 = ((2 * hHMInProof_2 + 1) * β) * n ^ 2 := by ring
      _ ≤ ((2 * hHMInProof_2 + 1) * β) * c ^ 2 := Nat.mul_le_mul le_rfl hn2
      _ = (2 * hHMInProof_2 + 1) * c ^ 2 * β := by ring
  have hexpImpl : hHS_2 * β + (2 * (hHS_2 * β) + β) * n ^ 2 + (2 * 0 + C * β) * n ^ 2 + (2 * (hHMInProof_2 * β) + β) * n ^ 2 ≤
      (RangeStepCondition_2 + hHS_2 + (2 * hHS_2 + 1) * c ^ 2 + C * c ^ 2 + (2 * hHMInProof_2 + 1) * c ^ 2) * β := by
    have e : (RangeStepCondition_2 + hHS_2 + (2 * hHS_2 + 1) * c ^ 2 + C * c ^ 2 + (2 * hHMInProof_2 + 1) * c ^ 2) * β =
        RangeStepCondition_2 * β + (hHS_2 * β + (2 * hHS_2 + 1) * c ^ 2 * β + C * c ^ 2 * β + (2 * hHMInProof_2 + 1) * c ^ 2 * β) := by ring
    rw [e]
    refine le_trans ?_ (Nat.le_add_left _ _)
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add le_rfl h1) h2) h3
  have hpowImpl : l ^ (hHS_2 * β) * l ^ ((2 * (hHS_2 * β) + β) * n ^ 2) * l ^ ((2 * 0 + C * β) * n ^ 2) *
      l ^ ((2 * (hHMInProof_2 * β) + β) * n ^ 2) ≤
      l ^ ((RangeStepCondition_2 + hHS_2 + (2 * hHS_2 + 1) * c ^ 2 + C * c ^ 2 + (2 * hHMInProof_2 + 1) * c ^ 2) * β) := by
    rw [← pow_add, ← pow_add, ← pow_add]
    exact Nat.pow_le_pow_right hLogEqMulPos hexpImpl
  calc V.card * l ^ a ≤ l ^ (hHS_2 * β) * l ^ ((2 * (hHS_2 * β) + β) * n ^ 2) * l ^ ((2 * 0 + C * β) * n ^ 2) *
        l ^ ((2 * (hHMInProof_2 * β) + β) * n ^ 2) * S.card := hcnt
    _ ≤ _ := Nat.mul_le_mul_right _ hpowImpl
end relIndexSubgroupOf_16
end PureShimura.AdicIndexBounds
