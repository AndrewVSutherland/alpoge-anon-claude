module
public import P.EffectiveFaltingsCosets.GenericPointSpecialisation.NNeAddSubgroup
public import P.EffectiveFaltingsCosets.FiniteRankCosets.MvPolynomialHomogeneousCondition
public import P.EffectiveFaltingsCosets.FiniteRankCosets.IsAlgClosedIsLocalRing
public import P.EffectiveFaltingsCosets.FiniteRankCosets.MvPolynomialIffAddSubgroupOf2

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
namespace PolynomialConditionCondition
open Polynomial

theorem mvPolynomialIdentity_18 {M N : Type} [AddCommGroup M] [AddCommGroup N] (g : M →+ N) (A : Module.End ℤ M)
    (B : Module.End ℤ N) (h : ∀ m, g (A m) = B (g m)) (P : ℤ[X]) (m : M) :
    g (aeval A P m) = aeval B P (g m) := by
  have hpowImpl : ∀ (k : ℕ) (m : M), g ((A ^ k) m) = (B ^ k) (g m) := by
    intro k
    induction k with
    | zero => intro m; rfl
    | succ k ih =>
      intro m
      rw [pow_succ, Module.End.mul_apply, ih, h, ← Module.End.mul_apply, ← pow_succ]
  induction P using Polynomial.induction_on' generalizing m with
  | add P Q hP hQ => simp only [map_add, LinearMap.add_apply, hP, hQ]
  | monomial k a =>
    simp only [aeval_monomial, Module.End.mul_apply, Module.algebraMap_end_apply, map_zsmul, hpowImpl]

theorem lawHaveI : PolynomialConditionCondition := by
  intro eReal_10 hCE isOfFinAddOrderInProof_5 absoluteValueInProof_13 S O hO isOfFinAddOrderInProof_6 q σ hq hσ
  obtain ⟨H, H₁, hH, hH₁, hHH⟩ := isOfFinAddOrderInProof_5 S O hO
  obtain ⟨law, c, hc⟩ := mvPolynomialIffAddSubgroupOf S O hO H H₁ hH hHH
  haveI := isAlgClosedIsLocalRing_2 O
  have hValuationLeOneIffIdentity : ∀ a, a ∈ O → σ a ∈ O := fun a => (hσ.1 a).1
  have hValuationIdentity_46 : ∀ a, O.valuation a = 1 → O.valuation (σ a) = 1 := fun a ha => by
    have haO : a ∈ O := (O.valuation_le_one_iff a).1 ha.le
    have h2 : O.valuation (a ^ q) = 1 := by rw [map_pow, ha, one_pow]
    refine le_antisymm ((O.valuation_le_one_iff _).2 (hValuationLeOneIffIdentity a haO)) (not_lt.1 fun hlt => ?_)
    have h3 : O.valuation (-(σ a - a ^ q)) < 1 := by rw [Valuation.map_neg]; exact hσ.2 a haO
    have := Valuation.map_add_lt O.valuation hlt h3
    rw [show σ a + -(σ a - a ^ q) = a ^ q by ring, h2] at this
    exact lt_irrefl _ this
  have finsuppSingle_53 : ∀ d, O.valuation d < 1 → O.valuation (σ d) < 1 := fun d hd => by
    have aevalDerivative_7 : d ∈ O := (O.valuation_le_one_iff d).1 hd.le
    have h2 : O.valuation (d ^ q) < 1 := by rw [map_pow]; exact pow_lt_one₀ zero_le' hd (by omega)
    have := Valuation.map_add_lt O.valuation (hσ.2 d aevalDerivative_7) h2
    rwa [sub_add_cancel] at this
  have hred : ∀ a, a ∈ O → reduce O (σ a) = reduce O a ^ q := fun a ha => by
    rw [← reduceIdentity_3 O ha, reduceIffValuation O (hValuationLeOneIffIdentity a ha) (pow_mem ha q)]
    exact hσ.2 a ha
  have coeToRingHomInProof_2 : ∀ y, S.FamIsAlgebraicCondition O y → S.FamIsAlgebraicCondition O fun l => σ (y l) := fun y hy =>
    ⟨fun l => hValuationLeOneIffIdentity _ (hy.1 l), hy.2.choose, hy.2.choose_spec.1, hValuationIdentity_46 _ hy.2.choose_spec.2⟩
  have quotientAddGroup : ∀ p ∈ H, S.arithmeticActionImpl σ p ∈ H := fun p hp => by
    obtain ⟨y, hy, hyp⟩ := (hH p).1 hp
    exact (hH _).2 ⟨_, S.G.pointGtHIdentityGt S.homogeneous (σ : S.E →ₐ[S.k] S.E) hy, coeToRingHomInProof_2 y hyp⟩
  have hArithmeticActionIdentity_6 : ∀ p ∈ H₁, S.arithmeticActionImpl σ p ∈ H₁ := fun p hp => by
    obtain ⟨x, y, hx, hy, hxp, hxy⟩ := (hH₁ p).1 hp
    refine (hH₁ _).2 ⟨_, fun l => σ (y l), S.G.pointGtHIdentityGt S.homogeneous (σ : S.E →ₐ[S.k] S.E) hx, ?_, coeToRingHomInProof_2 x hxp,
      fun l => ?_⟩
    · have := S.G.pointGtHIdentityGt S.homogeneous (σ : S.E →ₐ[S.k] S.E) hy
      rwa [map_zero] at this
    · show O.valuation (σ (x l) - σ (y l)) < 1
      rw [← map_sub]
      exact finsuppSingle_53 _ (hxy l)
  let addMonoidEndInProof_10 : H →+ H := ((S.arithmeticActionImpl σ).toAddMonoidHom.comp H.subtype).codRestrict H fun p => quotientAddGroup p p.2
  let Hσ : Module.End ℤ H := addMonoidEndInProof_10.toIntLinearMap
  have hle : H₁.addSubgroupOf H ≤ (H₁.addSubgroupOf H).comap addMonoidEndInProof_10 := fun p hp => by
    rw [AddSubgroup.mem_comap, AddSubgroup.mem_addSubgroupOf] at *
    exact hArithmeticActionIdentity_6 _ hp
  let π : Module.End ℤ (H ⧸ H₁.addSubgroupOf H) := (QuotientAddGroup.map _ _ addMonoidEndInProof_10 hle).toIntLinearMap
  have hπ : ∀ v x, c.Has v x → c.Has (π v) fun l => x l ^ q := by
    intro v x hvImpl
    obtain ⟨p, rfl, y, hy, hyp, rfl⟩ := (hc v x).1 hvImpl
    refine (hc _ _).2 ⟨Hσ p, rfl, fun l => σ (y l), S.G.pointGtHIdentityGt S.homogeneous (σ : S.E →ₐ[S.k] S.E) hy,
      coeToRingHomInProof_2 y hyp, ?_⟩
    funext l
    exact (hred (y l) (hyp.1 l)).symm
  obtain ⟨H₀, hcomp⟩ := hCE S ⊤ fun _ _ => AddSubgroup.mem_top _
  obtain ⟨n, hn0Impl, hn⟩ := UltrafilterTendstoTendstoCharZero.AddSubgroupOfFiniteIndexCondition.nNeAddSubgroup S hcomp
  have hdivImpl : NumberFieldCondition H₀ := hcomp.2.2.1
  let W : AddSubgroup (S.G.Point S.E) := (AddCommGroup.torsion (S.G.Point S.E)).map (nsmulAddMonoidHom n)
  have hWmem : ∀ w, w ∈ W ↔ ∃ u, IsOfFinAddOrder u ∧ n • u = w := fun w => by
    simp [W, AddSubgroup.mem_map, AddCommGroup.mem_torsion]
  have hIsOfFinAddOrderIdentity_2 : ∀ w ∈ W, IsOfFinAddOrder w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := (hWmem w).1 hw
    exact hu.nsmul
  have argumentInProof_12 : W ≤ H := fun w hw => (hH w).2 (isOfFinAddOrderInProof_6 w (hIsOfFinAddOrderIdentity_2 w hw))
  have hLocGt_2 : ∀ w ∈ W, S.arithmeticActionImpl σ w ∈ W := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := (hWmem w).1 hw
    obtain ⟨N, hN, hNu⟩ := (isOfFinAddOrder_iff_nsmul_eq_zero).1 hu
    refine (hWmem _).2 ⟨S.arithmeticActionImpl σ u, (isOfFinAddOrder_iff_nsmul_eq_zero).2 ⟨N, hN, ?_⟩, (map_nsmul _ _ _).symm⟩
    rw [← map_nsmul, hNu, map_zero]
  let s : Module.End ℤ W :=
    (((S.arithmeticActionImpl σ).toAddMonoidHom.comp W.subtype).codRestrict W fun w => hLocGt_2 w w.2).toIntLinearMap
  let f : W →+ (H ⧸ H₁.addSubgroupOf H) := (QuotientAddGroup.mk' _).comp (AddSubgroup.inclusion argumentInProof_12)
  have hfsImpl : ∀ w, f (s w) = π (f w) := fun w => rfl
  have hAddSubgroupEqBy_2 : NumberFieldCondition (⊤ : AddSubgroup W) := by
    intro m hm w _
    obtain ⟨u, hu, hw⟩ := (hWmem w).1 w.2
    obtain ⟨t, -, hmt⟩ := hdivImpl (m * n) (mul_ne_zero hm hn0Impl) (n • u) (hn u (AddSubgroup.mem_top u))
    have httImpl : IsOfFinAddOrder t := by
      obtain ⟨N, hN, hNu⟩ := (isOfFinAddOrder_iff_nsmul_eq_zero).1 hu
      refine (isOfFinAddOrder_iff_nsmul_eq_zero).2 ⟨N * (m * n), Nat.mul_pos hN
        (Nat.mul_pos (Nat.pos_of_ne_zero hm) (Nat.pos_of_ne_zero hn0Impl)), ?_⟩
      calc (N * (m * n)) • t = N • ((m * n) • t) := (smul_smul _ _ _).symm
        _ = N • (n • u) := by rw [hmt]
        _ = n • (N • u) := smul_comm _ _ _
        _ = 0 := by rw [hNu, smul_zero]
    refine ⟨⟨n • t, (hWmem _).2 ⟨t, httImpl, rfl⟩⟩, AddSubgroup.mem_top _, Subtype.ext ?_⟩
    change m • n • t = (w : S.G.Point S.E)
    rw [smul_smul, hmt, hw]
  have hIsOfFinAddOrderIdentity : ∀ w : W, IsOfFinAddOrder w := fun w => by
    obtain ⟨N, hN, complexInProof_7⟩ := (isOfFinAddOrder_iff_nsmul_eq_zero).1 (hIsOfFinAddOrderIdentity_2 w w.2)
    exact (isOfFinAddOrder_iff_nsmul_eq_zero).2 ⟨N, hN, Subtype.ext complexInProof_7⟩
  have hFinrankIdentity_20 : ∀ m : ℕ, m ≠ 0 → {w : W | m • w = 0}.Finite := fun m hm =>
    ((eReal_10 S m hm).preimage Subtype.val_injective.injOn).subset fun w hw => congrArg Subtype.val hw
  obtain ⟨F₀, hF₀, hIsLocalRingResidueField_2⟩ := absoluteValueInProof_13 (IsLocalRing.ResidueField O) S.r S.G.n law (H ⧸ H₁.addSubgroupOf H) c q π hq hπ
    W s f hfsImpl hAddSubgroupEqBy_2 hIsOfFinAddOrderIdentity hFinrankIdentity_20
  refine ⟨C (n : ℤ) * F₀, fun j hj => ?_, fun u hu => ?_⟩
  · obtain ⟨a, b, R, hR, hab⟩ := hF₀ j hj
    refine ⟨a, C (n : ℤ) * b, n * R, mul_ne_zero (by exact_mod_cast hn0Impl) hR, ?_⟩
    rw [C_mul, ← hab]
    ring
  · have hw : n • u ∈ W := (hWmem _).2 ⟨u, hu, rfl⟩
    let P : H := ⟨n • u, argumentInProof_12 hw⟩
    have hsub := mvPolynomialIdentity_18 H.subtype Hσ (S.arithmeticActionImpl σ) (fun _ => rfl) F₀ P
    have hmkImpl := mvPolynomialIdentity_18 (QuotientAddGroup.mk' (H₁.addSubgroupOf H)) Hσ π (fun _ => rfl) F₀ P
    have h0 : QuotientAddGroup.mk' (H₁.addSubgroupOf H) (aeval Hσ F₀ P) = 0 := by
      rw [hmkImpl]
      exact hIsLocalRingResidueField_2 ⟨n • u, hw⟩
    rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf] at h0
    have key : aeval (S.arithmeticActionImpl σ) (C (n : ℤ) * F₀) u = aeval (S.arithmeticActionImpl σ) F₀ (n • u) := by
      rw [map_mul, aeval_C, Module.End.mul_apply, Module.algebraMap_end_apply, map_nsmul, natCast_zsmul]
    rw [key]
    have := (hH₁ _).1 h0
    rw [AddSubgroup.coe_subtype] at hsub
    rw [hsub] at this
    exact this

end PolynomialConditionCondition
end Corollaries.LogCotangent
