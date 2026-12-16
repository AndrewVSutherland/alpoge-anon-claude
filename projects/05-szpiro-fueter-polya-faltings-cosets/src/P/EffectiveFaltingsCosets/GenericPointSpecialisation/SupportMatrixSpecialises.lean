module
public import P.EffectiveFaltingsCosets.GenericPointSpecialisation.PointAevalConditionCondition
public import P.EffectiveFaltingsCosets.GenericPointSpecialisation.BindElim
public import P.EffectiveFaltingsCosets.GenericPointSpecialisation.HaveIIsDomain

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.AddSubgroupPointCondition
open MvPolynomial LogForms
variable (S : UltrafilterTendstoTendstoCharZero)

section
variable {K L : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]
  [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]

private theorem aevalIff_19 {M : Type} [Field M] [Algebra S.k M] [Algebra S.E M] {P : S.G.Point M}
    {x y : Fin (S.r + 1) → M} (hx : P.SrcCompatAevalIffTgtData x) (hy : P.SrcCompatAevalIffTgtData y) {q : MvPolynomial (Fin (S.r + 1)) S.E} {e : ℕ}
    (hq : q.IsHomogeneous e) : aeval x q = 0 ↔ aeval y q = 0 := by
  obtain ⟨u, hu, rfl⟩ := hx.existsAlgebraMapRange hy
  rw [CharZeroMvPolynomialCondition.aevalEqAlgebraMap_2 hq, mul_eq_zero, or_iff_right (pow_ne_zero _ hu)]

private theorem smulApplySmulEqMulGt {A : Type} [CommRing A] [Algebra S.E A] (i : A →ₐ[S.E] K)
    (hi : Function.Injective i) (φ : A →ₐ[S.E] L) {J : AddSubgroup (S.G.Point K × S.G.Point L)}
    (hJImpl : ∀ P p, (P, p) ∈ J ↔ ∃ z : Fin (S.r + 1) → A, P.SrcCompatAevalIffTgtData (fun l => i (z l)) ∧ p.SrcCompatAevalIffTgtData fun l => φ (z l))
    {P : S.G.Point K} {p : S.G.Point L} (h : (P, p) ∈ J) {x : Fin (S.r + 1) → A} {o : Fin (S.r + 1)} (hxo : x o = 1)
    (hP : P.SrcCompatAevalIffTgtData fun l => i (x l)) : p.SrcCompatAevalIffTgtData fun l => φ (x l) := by
  obtain ⟨z, hPz, hpz⟩ := (hJImpl P p).1 h
  obtain ⟨u, -, hz⟩ := hP.existsAlgebraMapRange hPz
  have hzo : ∀ l, z l = z o * x l := by
    intro l
    apply hi
    have h1 := congrFun hz l
    have h2 := congrFun hz o
    simp only [Pi.smul_apply, smul_eq_mul, hxo, map_one, mul_one] at h1 h2
    rw [map_mul, h1, h2]
  have hByIdentity_345 : p.SrcCompatAevalIffTgtData (φ (z o) • fun l => φ (x l)) := by
    convert hpz using 1
    funext l
    rw [hzo l, map_mul]
    rfl
  have hc : φ (z o) ≠ 0 := by
    intro h0
    obtain ⟨hNeInProof, -⟩ := hByIdentity_345
    exact hNeInProof (by rw [h0, zero_smul])
  have := hByIdentity_345.smul (inv_ne_zero hc)
  rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this

private theorem existsPoint_2 {A : Type} [CommRing A] [Algebra S.E A] (i : A →ₐ[S.E] K)
    (hi : Function.Injective i) (φ : A →ₐ[S.E] L) {x : Fin (S.r + 1) → A} {o : Fin (S.r + 1)}
    (ho : S.ω.AevalCondition o fun l => i (x l)) : ∃ p : S.G.Point L, p.SrcCompatAevalIffTgtData fun l => φ (x l) := by
  refine Point.existsPoint S.homogeneous (fun j => ?_) ⟨o, ho.1, ?_⟩
  · have h1 : aeval (fun l => i (x l)) (map (algebraMap S.k S.E) (S.ρ j)) = 0 := by
      rw [aeval_map_algebraMap]
      exact ho.2.2 j
    rw [CharZeroMvPolynomialCondition.aevalIdentity_21] at h1
    have h2 : aeval x (map (algebraMap S.k S.E) (S.ρ j)) = 0 := hi (h1.trans (map_zero i).symm)
    have h3 := CharZeroMvPolynomialCondition.aevalIdentity_21 φ x (map (algebraMap S.k S.E) (S.ρ j))
    rwa [h2, map_zero, aeval_map_algebraMap] at h3
  · have hxo : x o = 1 := hi (by rw [map_one]; exact ho.2.1)
    show φ (x o) ≠ 0
    rw [hxo, map_one]
    exact one_ne_zero

private theorem adjoinInProof_7 {s : Set K} (hs : s.Finite) : (Algebra.adjoin S.E s).FG :=
  ⟨hs.toFinset, by rw [Set.Finite.coe_toFinset]⟩

private theorem haveIIsAlgClosedMap (T : Subalgebra S.E K) (hT : T.FG) : Nonempty (T →ₐ[S.E] S.E) := by
  haveI : IsAlgClosed S.E := IsAlgClosure.isAlgClosed S.k
  haveI : Algebra.FiniteType S.E T := (Subalgebra.fg_iff_finiteType T).1 hT
  obtain ⟨f, rEqZero, fIdentity⟩ := haveIIsDomain S.E T (algebraMap S.E T).injective
  obtain ⟨ψ, hψ, -⟩ := fIdentity S.E (RingHom.id S.E) rEqZero
  exact ⟨{ ψ with commutes' := fun e => RingHom.congr_fun hψ e }⟩

private theorem specialisesInProof_15 {Z : S.G.Point K} {H₀ : AddSubgroup (S.G.Point S.E)} (hZImpl : S.supportMatrix Z = H₀)
    (m : ℕ) : Z.Specialises S.E (m • Z) := by
  have h1 : S.MvPolynomialIsHomogeneousCondition_8 (S.supportMatrix Z) Z := (UltrafilterTendstoTendstoCharZero.OfSubEqualizerTheory.supportMatrixIffSpecialises S Z Z).2 fun _ _ _ h => h
  have h2 := CorollariesLogCotangentCondition_18.pointHomogeneous_2 S h1 (m : ℤ)
  rw [natCast_zsmul] at h2
  refine (UltrafilterTendstoTendstoCharZero.OfSubEqualizerTheory.supportMatrixIffSpecialises S Z (m • Z)).1 fun q e hq hvan => h2 q e hq ?_
  rintro _ ⟨p, hp, rfl⟩
  apply hvan
  rw [hZImpl] at hp ⊢
  exact H₀.zsmul_mem hp m

private theorem specialisesInProof_10 {Z : S.G.Point K} (hZImpl : S.GeneratesInProof Z) {m : ℕ} (hm : m ≠ 0)
    (h : Z.Specialises S.E (m • Z)) : (m • Z).Specialises S.E Z := by
  haveI : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap S.E K).injective
  obtain ⟨o, x, ho, hx⟩ := Point.existsPointSmul S.homogeneous (m • Z)
  obtain ⟨b, y, -, hy⟩ := Point.existsPointSmul S.homogeneous Z
  have hyo : y o ≠ 0 := h.lamNeZero hy hx (by rw [ho.2.1]; exact one_ne_zero)
  have hξ : Z.SrcCompatAevalIffTgtData ((y o)⁻¹ • y) := hy.smul (inv_ne_zero hyo)
  have applyNonneg_2 : ((y o)⁻¹ • y) o = 1 := by simp [hyo]
  have hRepIdentity : S.ω.AevalCondition o ((y o)⁻¹ • y) := ⟨ho.1, applyNonneg_2, fun i => hξ.aevalIffEval S.homogeneous i⟩
  have htop := UltrafilterTendstoTendstoCharZero.OfSubEqualizerTheory.GeneratesInProof.intermediateFieldEqTop S hZImpl hξ
  set K' := IntermediateField.adjoin S.E (Set.range x)
  haveI : CharZero K' := charZero_of_injective_algebraMap (algebraMap S.E K').injective
  have hD : ∀ (D : Derivation K' K K) t, D t = 0 := by
    intro D t
    set D₁ : Derivation S.E K K := D.restrictScalars S.E
    have hElimGtIdentity : ∀ a, S.G.natDegreeIdentity S.homogeneous a (D₁.restrictScalars S.k) Z = 0 := by
      intro a
      have h1 : S.G.natDegreeIdentity S.homogeneous a (D₁.restrictScalars S.k) (m • Z) = 0 := by
        rw [LogForms.GroupLaw.evalIdentity_11 S.G S.homogeneous a _ hx ho]
        refine Finset.sum_eq_zero fun l _ => ?_
        have hxl : D (x l) = 0 :=
          D.map_algebraMap (⟨x l, IntermediateField.subset_adjoin _ _ ⟨l, rfl⟩⟩ : K')
        simp [D₁, hxl]
      rw [map_nsmul, nsmul_eq_mul] at h1
      exact (mul_eq_zero.1 h1).resolve_left (Nat.cast_ne_zero.2 hm)
    have hspImpl := S.spanning K o _ hRepIdentity (D₁.restrictScalars S.k) fun a => by
      rw [← LogForms.GroupLaw.evalIdentity_11 S.G S.homogeneous a _ hξ hRepIdentity]
      exact hElimGtIdentity a
    have ht : t ∈ IntermediateField.adjoin S.E (Set.range ((y o)⁻¹ • y)) := htop ▸ IntermediateField.mem_top
    exact FiniteOfAlgebraicIndependentOreTheory.valueEqZero_34 D₁ (S := Set.range ((y o)⁻¹ • y))
      (by rintro _ ⟨l, rfl⟩; exact hspImpl l)
      (isAlgebraic_algebraMap (⟨t, ht⟩ : IntermediateField.adjoin S.E (Set.range ((y o)⁻¹ • y))))
  haveI : Algebra.IsAlgebraic K' K :=
    ⟨fun t => FiniteOfAlgebraicIndependentOreTheory.isAlgebraicInProof_4 (E := K') fun D => hD D t⟩
  have htrImpl : Algebra.trdeg S.E K = Algebra.trdeg S.E K' := by
    rw [← trdeg_add_eq (R := S.E) (S := K') (A := K), trdeg_eq_zero (R := K') (A := K), add_zero]
  refine h.specialisesInProof_2 hξ hx applyNonneg_2 ho.2.1 (le_of_eq ?_)
  rw [htop, IntermediateField.topEquiv.trdeg_eq, htrImpl]

private theorem isHomogeneousIffClosure {Z : S.G.Point K} {m : ℕ} (h : (m • Z).Specialises S.E Z) :
    ∃ (G : MvPolynomial (Fin (S.r + 1)) S.E) (e : ℕ), G.IsHomogeneous e ∧ aeval (m • Z).1.rep G ≠ 0 ∧
      ∀ p ∈ S.supportMatrix (m • Z), aeval p.1.rep G ≠ 0 → ∃ a ∈ S.supportMatrix Z, m • a = p := by
  classical
  haveI : IsAlgClosed S.E := IsAlgClosure.isAlgClosed S.k
  obtain ⟨o, y, ho, hy⟩ := Point.existsPointSmul S.homogeneous Z
  have hwo : (m • Z).1.rep o ≠ 0 := h.lamNeZero (Point.repInProof _) hy (by rw [ho.2.1]; exact one_ne_zero)
  set y' : Fin (S.r + 1) → K := ((m • Z).1.rep o)⁻¹ • (m • Z).1.rep
  have hy' : (m • Z).SrcCompatAevalIffTgtData y' := (Point.repInProof _).smul (inv_ne_zero hwo)
  have hHomogeneous_4 : y' o = 1 := by simp [y', hwo]
  set R := (aeval y' : MvPolynomial (Fin (S.r + 1)) S.E →ₐ[S.E] K).range
  set T := Algebra.adjoin S.E (Set.range y ∪ Set.range y')
  have hRT : R ≤ T := by
    have hR : R = Algebra.adjoin S.E (Set.range y') := (Algebra.adjoin_range_eq_range_aeval S.E y').symm
    rw [hR]
    exact Algebra.adjoin_mono Set.subset_union_right
  letI : Algebra R T := (Subalgebra.inclusion hRT).toRingHom.toAlgebra
  haveI : IsScalarTower S.E R T := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : Algebra.FiniteType S.E T := (Subalgebra.fg_iff_finiteType T).1
    (adjoinInProof_7 S ((Set.finite_range y).union (Set.finite_range y')))
  haveI : Algebra.FiniteType R T := Algebra.FiniteType.of_restrictScalars_finiteType S.E R T
  obtain ⟨f, rEqZero, fIdentity⟩ := haveIIsDomain R T (Subalgebra.inclusion_injective hRT)
  obtain ⟨F, hF⟩ := (AlgHom.mem_range _).1 f.2
  obtain ⟨naturalInProof_55, isHomogeneousInProof_97, logHeightLeFinrank⟩ := aevalIdentity_35 F o F.totalDegree le_rfl
  have hG := (isHomogeneous_X S.E o).mul isHomogeneousInProof_97
  refine ⟨X o * naturalInProof_55, 1 + F.totalDegree, hG, ?_, ?_⟩
  · have hf : (f : K) ≠ 0 := fun h0 => rEqZero (Subtype.ext h0)
    rw [Ne, aevalIff_19 S (Point.repInProof _) hy' hG, map_mul, aeval_X, hHomogeneous_4, one_mul, logHeightLeFinrank K y' hHomogeneous_4, hF]
    exact hf
  intro p hp inlInProof_58
  have hpo : p.1.rep o ≠ 0 := fun h0 => inlInProof_58 (by simp [h0])
  set x := (p.1.rep o)⁻¹ • p.1.rep
  have hx : p.SrcCompatAevalIffTgtData x := (Point.repInProof p).smul (inv_ne_zero hpo)
  have hxo : x o = 1 := by simp [x, hpo]
  obtain ⟨φ, hφ⟩ := CharZeroMvPolynomialCondition.aevalXIdentity (E := S.E) y' x
    ((Point.aevalEqZero_5 hy' hx hHomogeneous_4 hxo).1 hp)
  have mvPolynomialInProof_1026 : φ.comp (aeval y').rangeRestrict = aeval x := MvPolynomial.algHom_ext fun l => by
    rw [AlgHom.comp_apply, aeval_X, ← hφ l]
    congr 1
    exact Subtype.ext (aeval_X y' l)
  have hValueNeZero_30 : φ f ≠ 0 := by
    have hfq : f = (aeval y').rangeRestrict F := Subtype.ext hF.symm
    rw [hfq, ← AlgHom.comp_apply, mvPolynomialInProof_1026, ← logHeightLeFinrank S.E x hxo]
    intro h0
    apply inlInProof_58
    rw [aevalIff_19 S (Point.repInProof p) hx hG, map_mul, h0, mul_zero]
  obtain ⟨ψ, hψ, -⟩ := fIdentity S.E φ.toRingHom hValueNeZero_30
  have hSubalgebraEqRingHom : ∀ r : R, ψ (algebraMap R T r) = φ r := fun r => RingHom.congr_fun hψ r
  have hcomm : ∀ e : S.E, ψ (algebraMap S.E T e) = e := fun e => by
    have := hSubalgebraEqRingHom (algebraMap S.E R e)
    rw [← IsScalarTower.algebraMap_apply, AlgHom.commutes] at this
    exact this
  let χ : T →ₐ[S.E] S.E := { ψ with commutes' := hcomm }
  let sqrtInProof_4 : Fin (S.r + 1) → T := fun l => ⟨y l, Algebra.subset_adjoin (Or.inl ⟨l, rfl⟩)⟩
  let aevalX_4 : Fin (S.r + 1) → R := fun l => ⟨y' l, X l, aeval_X y' l⟩
  obtain ⟨J, hJImpl, -⟩ := UltrafilterTendstoTendstoCharZero.OfSubEqualizerTheory.realEqCell S T.val Subtype.val_injective χ
  obtain ⟨v', hv'⟩ := existsPoint_2 S T.val Subtype.val_injective χ (x := sqrtInProof_4) ho
  have dependsOnInProof_16 : (Z, v') ∈ J := (hJImpl Z v').2 ⟨sqrtInProof_4, hy, hv'⟩
  have hIsLocalRingEqIdeal : (m • Z, m • v') ∈ J := J.nsmul_mem dependsOnInProof_16 m
  have algebraMapInProof_147 := smulApplySmulEqMulGt S T.val Subtype.val_injective χ hJImpl hIsLocalRingEqIdeal (x := fun l => algebraMap R T (aevalX_4 l))
    (o := o) (Subtype.ext hHomogeneous_4) hy'
  have hcoord : (fun l => χ (algebraMap R T (aevalX_4 l))) = x := funext fun l => (hSubalgebraEqRingHom _).trans (hφ l)
  rw [hcoord] at algebraMapInProof_147
  exact ⟨v', Point.specialisesInProof T.val Subtype.val_injective χ sqrtInProof_4 hy hv', Point.SrcCompatAevalIffTgtData.ext algebraMapInProof_147 hx⟩

private theorem aevalDistinct_30 {W : S.G.Point K} {H₀ : AddSubgroup (S.G.Point S.E)} (hW : S.supportMatrix W = H₀)
    {G : MvPolynomial (Fin (S.r + 1)) S.E} {e : ℕ} (hG : G.IsHomogeneous e) (hAevalNeZero_5 : aeval W.1.rep G ≠ 0)
    {v : S.G.Point S.E} (hvImpl : v ∈ H₀) : ∃ u ∈ H₀, aeval u.1.rep G ≠ 0 ∧ aeval (u + v).1.rep G ≠ 0 := by
  classical
  have hmapImpl : ∀ t : S.G.Point S.E, S.const S.E t = t := fun t => S.G.toAlgHomEqT S.homogeneous t
  have hsub : S.supportMatrix W ⊆ S.supportMatrix (W + S.const K v) := by
    intro p hp
    have hpvImpl : p - v ∈ S.supportMatrix W := by
      rw [hW] at hp ⊢
      exact H₀.sub_mem hp hvImpl
    have := UltrafilterTendstoTendstoCharZero.OfSubEqualizerTheory.constSpecialises S hpvImpl v
    rwa [hmapImpl, sub_add_cancel] at this
  have hConstIdentity_4 : (W + S.const K v).Specialises S.E W :=
    (UltrafilterTendstoTendstoCharZero.OfSubEqualizerTheory.supportMatrixIffSpecialises S _ W).1 fun q e hq h0 =>
      (UltrafilterTendstoTendstoCharZero.OfSubEqualizerTheory.supportMatrixIffSpecialises S W W).2 (fun _ _ _ h => h) q e hq fun p hp => h0 p (hsub hp)
  have hAevalDistinct_30 : aeval (W + S.const K v).1.rep G ≠ 0 := fun h0 => hAevalNeZero_5 (hConstIdentity_4 G e hG h0)
  obtain ⟨o, w, ho, hw⟩ := Point.existsPointSmul S.homogeneous W
  obtain ⟨o', w', ho', hw'⟩ := Point.existsPointSmul S.homogeneous (W + S.const K v)
  have hg : aeval w G ≠ 0 := by rwa [Ne, ← aevalIff_19 S (Point.repInProof W) hw hG]
  have hg' : aeval w' G ≠ 0 := by rwa [Ne, ← aevalIff_19 S (Point.repInProof _) hw' hG]
  set T := Algebra.adjoin S.E (Set.range w ∪ Set.range w' ∪ {(aeval w G * aeval w' G)⁻¹})
  obtain ⟨χ⟩ := haveIIsAlgClosedMap S T (adjoinInProof_7 S
    (((Set.finite_range w).union (Set.finite_range w')).union (Set.finite_singleton _)))
  let hTMembership_2 : Fin (S.r + 1) → T := fun l => ⟨w l, Algebra.subset_adjoin (Or.inl (Or.inl ⟨l, rfl⟩))⟩
  let subsetAdjoinInl : Fin (S.r + 1) → T := fun l => ⟨w' l, Algebra.subset_adjoin (Or.inl (Or.inr ⟨l, rfl⟩))⟩
  let hOneMulVecIdentity : T := ⟨_, Algebra.subset_adjoin (Or.inr rfl)⟩
  have e1 : ((aeval hTMembership_2 G : T) : K) = aeval w G := (CharZeroMvPolynomialCondition.aevalIdentity_21 T.val hTMembership_2 G).symm
  have e2 : ((aeval subsetAdjoinInl G : T) : K) = aeval w' G := (CharZeroMvPolynomialCondition.aevalIdentity_21 T.val subsetAdjoinInl G).symm
  have hunit : aeval hTMembership_2 G * aeval subsetAdjoinInl G * hOneMulVecIdentity = 1 := Subtype.ext (by
    rw [Subalgebra.coe_mul, Subalgebra.coe_mul, e1, e2, Subalgebra.coe_one]
    exact mul_inv_cancel₀ (mul_ne_zero hg hg'))
  have hχ := congrArg χ hunit
  rw [map_mul, map_mul, map_one] at hχ
  have hc1 : χ (aeval hTMembership_2 G) ≠ 0 := fun h0 => by
    rw [h0, zero_mul, zero_mul] at hχ
    exact zero_ne_one hχ
  have hc2Impl : χ (aeval subsetAdjoinInl G) ≠ 0 := fun h0 => by
    rw [h0, mul_zero, zero_mul] at hχ
    exact zero_ne_one hχ
  obtain ⟨J, hJImpl, hc⟩ := UltrafilterTendstoTendstoCharZero.OfSubEqualizerTheory.realEqCell S T.val Subtype.val_injective χ
  obtain ⟨u, hu⟩ := existsPoint_2 S T.val Subtype.val_injective χ (x := hTMembership_2) ho
  have hIsUnitEqBy : (W, u) ∈ J := (hJImpl W u).2 ⟨hTMembership_2, hw, hu⟩
  have hConstEqBy_2 : (W + S.const K v, u + v) ∈ J := by
    have := J.add_mem hIsUnitEqBy (hc v)
    rwa [Prod.mk_add_mk, hmapImpl] at this
  have huv := smulApplySmulEqMulGt S T.val Subtype.val_injective χ hJImpl hConstEqBy_2 (x := subsetAdjoinInl) (o := o') (Subtype.ext ho'.2.1) hw'
  refine ⟨u, ?_, ?_, ?_⟩
  · have hu' : u ∈ S.supportMatrix W := Point.specialisesInProof T.val Subtype.val_injective χ hTMembership_2 hw hu
    rwa [hW] at hu'
  · rw [Ne, aevalIff_19 S (Point.repInProof u) hu hG, CharZeroMvPolynomialCondition.aevalIdentity_21]
    exact hc1
  · rw [Ne, aevalIff_19 S (Point.repInProof _) huv hG, CharZeroMvPolynomialCondition.aevalIdentity_21]
    exact hc2Impl

end

theorem supportMatrixSpecialises (H : AddSubgroup (S.G.Point S.E))
    (hH : ∀ p : S.G.Point S.E, S.MvPolynomialIsHomogeneousCondition_8 (H : Set (S.G.Point S.E)) p → p ∈ H) {d : ℕ}
    (hd : PointAevalConditionCondition S (H : Set (S.G.Point S.E)) d) {K : Type} [Field K] [Algebra S.k K] [Algebra S.E K]
    [IsScalarTower S.k S.E K] {Z : S.G.Point K}
    (hZImpl : S.MvPolynomialIsHomogeneousCondition_8 (H : Set (S.G.Point S.E)) Z) {b : Fin (S.r + 1)} {y : Fin (S.r + 1) → K}
    (hy : Z.SrcCompatAevalIffTgtData y) (hb : S.ω.AevalCondition b y) (cardinalInProof_2 : (d : Cardinal) ≤ Algebra.trdeg S.E (IntermediateField.adjoin S.E (Set.range y)))
    (H₀ : AddSubgroup (S.G.Point S.E)) (memSpanPair : S.supportMatrix Z = H₀) : NumberFieldCondition H₀ := by
  intro m hm v hvImpl
  obtain ⟨K₀, Z₀, hgen, hmapImpl⟩ := UltrafilterTendstoTendstoCharZero.OfSubEqualizerTheory.generatesEqP S Z
  have hloc : S.supportMatrix Z₀ = H₀ := by rw [← memSpanPair, ← hmapImpl, UltrafilterTendstoTendstoCharZero.OfSubEqualizerTheory.supportMatrixIdentity]
  have h1 := specialisesInProof_15 S hloc m
  have h2 := specialisesInProof_10 S hgen hm h1
  have hSupportMatrixIdentity_3 : S.supportMatrix (m • Z₀) = H₀ := by
    rw [← hloc]
    ext p
    exact ⟨fun hp => h1.trans hp, fun hp => h2.trans hp⟩
  obtain ⟨G, e, hG, hAevalNeZero_5, fIdentity⟩ := isHomogeneousIffClosure S h2
  obtain ⟨u, hu, hIdealIdentityNotMem, hAevalDistinct_63⟩ := aevalDistinct_30 S hSupportMatrixIdentity_3 hG hAevalNeZero_5 hvImpl
  obtain ⟨a, ha, hau⟩ := fIdentity u (hSupportMatrixIdentity_3 ▸ hu) hIdealIdentityNotMem
  obtain ⟨c, hc, hcu⟩ := fIdentity (u + v) (hSupportMatrixIdentity_3 ▸ H₀.add_mem hu hvImpl) hAevalDistinct_63
  rw [hloc] at ha hc
  exact ⟨c - a, H₀.sub_mem hc ha, by rw [nsmul_sub, hcu, hau, add_sub_cancel_left]⟩

end Corollaries.LogCotangent.AddSubgroupPointCondition
