module
public import P.EffectiveFaltingsCosets.EffectiveCosetList.GPointConditionCondition
public import P.EffectiveFaltingsCosets.GenericPointSpecialisation.DerivationGtPoint
public import P.EffectiveFaltingsCosets.GenericPointSpecialisation.SubsetAdjoinIdentity

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.GConditionCondition_2
open MvPolynomial Arithmetic.V.EffectiveForm

private theorem mvPolynomialLeTotalDegree_6 {R S σ τ : Type} [CommSemiring R] [CommSemiring S] [Algebra R S]
    {D : ℕ} (f : σ → MvPolynomial τ S) (hf : ∀ i, (f i).totalDegree ≤ D) (p : MvPolynomial σ R) :
    (aeval f p).totalDegree ≤ p.totalDegree * D := by
  classical
  conv_lhs => rw [p.as_sum, map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun d hd => ?_)
  rw [aeval_monomial]
  refine (totalDegree_mul _ _).trans ?_
  have hprodImpl : (d.prod fun i k => f i ^ k).totalDegree ≤ (∑ i ∈ d.support, d i) * D :=
    (totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum fun i _ =>
      (totalDegree_pow _ _).trans (Nat.mul_le_mul_left (d i) (hf i))).trans (Finset.sum_mul _ _ _).symm.le)
  have := le_totalDegree hd
  simp only [MvPolynomial.algebraMap_apply, totalDegree_C, zero_add]
  exact hprodImpl.trans (Nat.mul_le_mul_right D this)

private theorem aevalIdentity_891 {k E T : Type} [Field k] [Field E] [Algebra k E] [CommRing T] [Algebra k T]
    [Algebra E T] [IsScalarTower k E T] {r : ℕ} (c : Fin (r + 1) → E) (t : Fin (r + 1) → T)
    (p : MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k) :
    aeval t (aeval (Sum.elim X fun m => C (c m)) p : MvPolynomial (Fin (r + 1)) E) =
      aeval (Sum.elim t fun m => algebraMap E T (c m)) p := by
  have := CharZeroMvPolynomialCondition.aevalIdentity_21 ((aeval t).restrictScalars k : MvPolynomial (Fin (r + 1)) E →ₐ[k] T)
    (Sum.elim X fun m => C (c m)) p
  have hfunImpl : (fun l => ((aeval t).restrictScalars k : MvPolynomial (Fin (r + 1)) E →ₐ[k] T)
      (Sum.elim X (fun m => C (c m)) l)) = Sum.elim t fun m => algebraMap E T (c m) := by
    funext s
    cases s <;> simp
  rw [hfunImpl, AlgHom.restrictScalars_apply] at this
  exact this.symm

private theorem aevalDistinct_34 (S : UltrafilterTendstoTendstoCharZero) {L : Type} [Field L] [Algebra S.k L] [Algebra S.E L]
    [IsScalarTower S.k S.E L] {b : Fin (S.r + 1)} {v : Fin (S.r + 1) → L} (hvImpl : S.ω.AevalCondition b v)
    (R : MvPolynomial (Fin (S.r + 1)) S.E) (hR : aeval v R ≠ 0) :
    ∃ c : Fin (S.r + 1) → S.E, S.ω.AevalCondition b c ∧ aeval c R ≠ 0 ∧ MvPolynomialAevalCondition_3 S.E v c := by
  haveI : IsAlgClosed S.E := IsAlgClosure.isAlgClosed S.k
  let A := (aeval v : MvPolynomial (Fin (S.r + 1)) S.E →ₐ[S.E] L).range
  let vA : Fin (S.r + 1) → A := fun l => ⟨v l, X l, aeval_X v l⟩
  have hAevalIdentity_66 : ∀ p : MvPolynomial (Fin (S.r + 1)) S.E, ((aeval vA p : A) : L) = aeval v p := fun p =>
    (CharZeroMvPolynomialCondition.aevalIdentity_21 A.val vA p).symm
  haveI : Algebra.FiniteType S.E A := Algebra.FiniteType.of_surjective
    (aeval v : MvPolynomial (Fin (S.r + 1)) S.E →ₐ[S.E] L).rangeRestrict (AlgHom.rangeRestrict_surjective _)
  have hRA : aeval vA R ≠ 0 := fun h0 => hR (by rw [← hAevalIdentity_66, h0]; rfl)
  obtain ⟨φ, hφ⟩ := CharZeroMvPolynomialCondition_12.valueNeZero_145 (E := S.E) hRA
  have hspImpl : MvPolynomialAevalCondition_3 S.E v fun l => φ (vA l) := by
    intro p hp
    have h1 : aeval vA p = 0 := Subtype.val_injective (by rw [hAevalIdentity_66, hp]; rfl)
    rw [CharZeroMvPolynomialCondition.aevalIdentity_21 φ vA p, h1, map_zero]
  refine ⟨fun l => φ (vA l), ⟨hvImpl.1, ?_, fun i => ?_⟩, by rwa [CharZeroMvPolynomialCondition.aevalIdentity_21], hspImpl⟩
  · have : vA b = 1 := Subtype.ext hvImpl.2.1
    simp [this]
  · have h := hspImpl (map (algebraMap S.k S.E) (S.ρ i)) (by rw [aeval_map_algebraMap]; exact hvImpl.2.2 i)
    rwa [aeval_map_algebraMap] at h

private theorem specialisesInProof_3 (S : UltrafilterTendstoTendstoCharZero) {K₀ : Type} [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀]
    [IsScalarTower S.k S.E K₀] {Z : S.G.Point K₀} (hloc : S.supportMatrix Z = Set.univ) {L : Type} [Field L]
    [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L] (δ : S.G.Point L) : Z.Specialises S.E δ := by
  intro Q e hQ h0
  by_contra hNeInProof
  obtain ⟨b, v, hvImpl, hOneLeMul_7⟩ := LogForms.Point.existsPointSmul S.homogeneous δ
  obtain ⟨c, hc, hBoundedDegreeIdentity_3, -⟩ := aevalDistinct_34 S hvImpl Q
    (CharZeroMvPolynomialCondition_12.aevalNeZero_24 (LogForms.Point.repInProof δ) hOneLeMul_7 hQ hNeInProof)
  obtain ⟨p, hp⟩ := LogForms.Point.existsPoint (ω := S.ω) S.homogeneous hc.2.2
    ⟨b, hc.1, by rw [hc.2.1]; exact one_ne_zero⟩
  have hZp : Z.Specialises S.E p := by
    have : p ∈ S.supportMatrix Z := hloc ▸ Set.mem_univ p
    exact this
  exact CharZeroMvPolynomialCondition_12.aevalNeZero_24 hp (LogForms.Point.repInProof p) hQ hBoundedDegreeIdentity_3 (hZp Q e hQ h0)

theorem aevalNeConst (S : UltrafilterTendstoTendstoCharZero) {g : ℕ} {θ : S.k} (hS : S.GenCardCondition g θ) {K₀ : Type} [Field K₀]
    [Algebra S.k K₀] [Algebra S.E K₀] [IsScalarTower S.k S.E K₀] {Z : S.G.Point K₀} {finiteIndexInProof_14 : Fin (S.r + 1)}
    {ζ : Fin (S.r + 1) → K₀} (hζ : S.ω.AevalCondition finiteIndexInProof_14 ζ) (homogeneousInProof_4 : Z.SrcCompatAevalIffTgtData ζ) (hloc : S.supportMatrix Z = Set.univ)
    {q : MvPolynomial (Fin (S.r + 1)) ℤ} (hq : Bounded g q) (hAevalNeZero_7 : aeval ζ q ≠ 0) {M : Type} [Field M]
    [Algebra S.k M] [Algebra S.E M] [IsScalarTower S.k S.E M] (Y : S.G.Point M) :
    ∃ P : MvPolynomial (Fin (S.r + 1)) S.E, P.totalDegree ≤ (g + 1) * (g + 1) ∧ aeval ζ P ≠ 0 ∧
      ∀ (s : S.G.Point S.E) (y : Fin (S.r + 1) → S.E), s.SrcCompatAevalIffTgtData y → y finiteIndexInProof_14 = 1 → aeval y P ≠ 0 →
        ∃ x, (Y - S.const M s).SrcCompatAevalIffTgtData x ∧ x finiteIndexInProof_14 = 1 ∧ aeval x q ≠ 0 := by
  classical
  obtain ⟨_, -, hframesInProof⟩ := hS
  set rangeNatDegree_23 : MvPolynomial (Fin (S.r + 1)) S.E := map (algebraMap ℤ S.E) q with hCoeffEqPolynomial
  have hAevalIdentity_134 : ∀ {R : Type} [CommRing R] [Algebra S.E R] (y : Fin (S.r + 1) → R), aeval y rangeNatDegree_23 = aeval y q :=
    fun y => aeval_map_algebraMap _ _ _
  have hPolynomialIntegral : rangeNatDegree_23.totalDegree ≤ g := (Finset.sup_mono (support_map_subset _ q)).trans hq.1
  obtain ⟨subringMonomial, coeffInProof_59, hSubringMonomialAevalIdentity⟩ := aevalIdentity_35 rangeNatDegree_23 finiteIndexInProof_14 rangeNatDegree_23.totalDegree le_rfl
  set Q : MvPolynomial (Fin (S.r + 1)) S.E := X finiteIndexInProof_14 * subringMonomial with hQEqAdd
  have hQ : Q.IsHomogeneous (1 + rangeNatDegree_23.totalDegree) := (isHomogeneous_X S.E finiteIndexInProof_14).mul coeffInProof_59
  have hQ1Impl : ∀ {R : Type} [Field R] [Algebra S.E R] (y : Fin (S.r + 1) → R), y finiteIndexInProof_14 = 1 → aeval y Q = aeval y q := by
    intro R _ _ y hy
    rw [hQEqAdd, map_mul, aeval_X, hy, one_mul, hSubringMonomialAevalIdentity R y hy, hAevalIdentity_134]
  have hAevalGtElim : ∀ {R : Type} [Field R] [Algebra S.E R] (y : Fin (S.r + 1) → R), y finiteIndexInProof_14 = 0 → aeval y Q = 0 := by
    intro R _ _ y hy
    rw [hQEqAdd, map_mul, aeval_X, hy, zero_mul]
  have hQs : ∀ {R : Type} [Field R] [Algebra S.E R] (y : Fin (S.r + 1) → R), y finiteIndexInProof_14 ≠ 0 →
      aeval y Q = y finiteIndexInProof_14 ^ (1 + rangeNatDegree_23.totalDegree) * aeval ((y finiteIndexInProof_14)⁻¹ • y) q := by
    intro R _ _ y hy
    rw [← hQ1Impl _ (by simp [hy]), CharZeroMvPolynomialCondition.aevalEqAlgebraMap_2 hQ, ← mul_assoc, ← mul_pow,
      mul_inv_cancel₀ hy, one_pow, one_mul]
  obtain ⟨o, x, hxc, hXIdentity_6⟩ := LogForms.Point.existsPointSmul S.homogeneous Y
  obtain ⟨x₀, hContinuousIdentity_3, -, hxx₀⟩ := aevalDistinct_34 S hxc 1 (by simp)
  obtain ⟨X₀, hValuationIdentity_3⟩ := LogForms.Point.existsPoint (ω := S.ω) S.homogeneous hContinuousIdentity_3.2.2
    ⟨o, hContinuousIdentity_3.1, by rw [hContinuousIdentity_3.2.1]; exact one_ne_zero⟩
  set W : S.G.Point K₀ := S.const K₀ X₀ - Z with hW
  have hZW : Z.Specialises S.E W := specialisesInProof_3 S hloc W
  obtain ⟨b, v, hvc, hAlgebraMapCoeff⟩ := LogForms.Point.existsPointSmul S.homogeneous W
  have hValueNeZero_28 : ζ b ≠ 0 := hZW.lamNeZero homogeneousInProof_4 hAlgebraMapCoeff (by rw [hvc.2.1]; exact one_ne_zero)
  have hSmulIdentity_10 : Z.SrcCompatAevalIffTgtData ((ζ b)⁻¹ • ζ) := homogeneousInProof_4.smul (inv_ne_zero hValueNeZero_28)
  have hHomogeneous_8 : ((ζ b)⁻¹ • ζ) b = 1 := by simp [hValueNeZero_28]
  have hsub : (S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k S.E K₀) X₀ - W).SrcCompatAevalIffTgtData ((ζ b)⁻¹ • ζ) := by
    change (S.const K₀ X₀ - (S.const K₀ X₀ - Z)).SrcCompatAevalIffTgtData _
    rw [sub_sub_cancel]
    exact hSmulIdentity_10
  have conjInProof_6 : W.Specialises S.E Z := hZW.specialisesInProof_2 hSmulIdentity_10 hAlgebraMapCoeff hHomogeneous_8 hvc.2.1
    (CharZeroMvPolynomialCondition_12.trdegBound_5 S.G S.homogeneous hAlgebraMapCoeff X₀ hsub hHomogeneous_8)
  have hAevalNePoint : aeval Z.1.rep Q ≠ 0 := CharZeroMvPolynomialCondition_12.aevalNeZero_24 homogeneousInProof_4 (LogForms.Point.repInProof Z) hQ
    (by rw [hQ1Impl ζ hζ.2.1]; exact hAevalNeZero_7)
  have hQW : aeval W.1.rep Q ≠ 0 := fun h0 => hAevalNePoint (conjInProof_6 Q _ hQ h0)
  have hConstIdentity_8 : (S.const K₀ X₀).SrcCompatAevalIffTgtData fun l => algebraMap S.E K₀ (x₀ l) :=
    S.G.pointGtHIdentityGt S.homogeneous (IsScalarTower.toAlgHom S.k S.E K₀) hValuationIdentity_3
  obtain ⟨j, analyticAtInProof, hjl⟩ := S.G.complete K₀ (S.const K₀ X₀) Z _ _ hConstIdentity_8 homogeneousInProof_4
  have hsdImpl := S.G.sound K₀ (S.const K₀ X₀) Z _ _ hConstIdentity_8 homogeneousInProof_4 j analyticAtInProof hjl
  have hT : aeval (fun l => aeval (Sum.elim (fun m => algebraMap S.E K₀ (x₀ m)) ζ) (S.G.law j l)) Q ≠ 0 :=
    CharZeroMvPolynomialCondition_12.aevalNeZero_24 (LogForms.Point.repInProof W) hsdImpl hQ hQW
  let submoduleInProof_26 : MvPolynomial (Fin (S.r + 1)) S.E :=
    bind₁ (fun l => (aeval (Sum.elim (fun m => C (x₀ m)) X) (S.G.law j l) : MvPolynomial (Fin (S.r + 1)) S.E)) Q
  have hTT : ∀ {R : Type} [CommRing R] [Algebra S.k R] [Algebra S.E R] [IsScalarTower S.k S.E R]
      (t : Fin (S.r + 1) → R),
      aeval t submoduleInProof_26 = aeval (fun l => aeval (Sum.elim (fun m => algebraMap S.E R (x₀ m)) t) (S.G.law j l)) Q := by
    intro R _ _ _ _ t
    simp only [submoduleInProof_26, aeval_bind₁, CharZeroMvPolynomialCondition_12.aevalIdentity_368]
  obtain ⟨y₀, hCoeffIdentity_37, hSupportEqBy_8, hAevalDistinctSubmodule⟩ := aevalDistinct_34 S hζ submoduleInProof_26 (by rw [hTT]; exact hT)
  rw [hTT] at hSupportEqBy_8
  simp only [Algebra.algebraMap_self, RingHom.id_apply] at hSupportEqBy_8
  let dEqAdd : MvPolynomial (Fin (S.r + 1)) S.E :=
    bind₁ (fun l => (aeval (Sum.elim X fun m => C (y₀ m)) (S.G.law j l) : MvPolynomial (Fin (S.r + 1)) S.E)) Q
  have hCardLeR : ∀ {R : Type} [CommRing R] [Algebra S.k R] [Algebra S.E R] [IsScalarTower S.k S.E R]
      (t : Fin (S.r + 1) → R),
      aeval t dEqAdd = aeval (fun l => aeval (Sum.elim t fun m => algebraMap S.E R (y₀ m)) (S.G.law j l)) Q := by
    intro R _ _ _ _ t
    simp only [dEqAdd, aeval_bind₁, aevalIdentity_891]
  have hAevalDistinct_54 : aeval x dEqAdd ≠ 0 := by
    intro h0
    have h1 := hxx₀ dEqAdd h0
    rw [hCardLeR] at h1
    simp only [Algebra.algebraMap_self, RingHom.id_apply] at h1
    exact hSupportEqBy_8 h1
  let f : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) M := fun l =>
    aeval (Sum.elim (fun m => C (x m)) X) (S.G.law j l)
  let F : MvPolynomial (Fin (S.r + 1)) M := aeval f Q
  have hF : ∀ t : Fin (S.r + 1) → M, aeval t F = aeval (fun l => aeval (Sum.elim x t) (S.G.law j l)) Q := by
    intro t
    have h1 := congrArg (fun φ => φ Q) (comp_aeval (R := S.E) (f := f)
      ((aeval t : MvPolynomial (Fin (S.r + 1)) M →ₐ[M] M).restrictScalars S.E))
    simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply] at h1
    rw [h1]
    congr 2
    funext l
    simp only [f, CharZeroMvPolynomialCondition_12.aevalIdentity_368, Algebra.algebraMap_self, RingHom.id_apply]
  have hAevalDistinct_44 : aeval (fun l => algebraMap S.E M (y₀ l)) F ≠ 0 := by
    rw [hF]; rw [hCardLeR] at hAevalDistinct_54; exact hAevalDistinct_54
  obtain ⟨lam, hlam⟩ : ∃ lam : Module.Dual S.E M, lam (aeval (fun l => algebraMap S.E M (y₀ l)) F) ≠ 0 := by
    by_contra! h
    exact hAevalDistinct_44 ((Module.forall_dual_apply_eq_zero_iff S.E _).1 h)
  let P : MvPolynomial (Fin (S.r + 1)) S.E := ∑ d ∈ F.support, monomial d (lam (F.coeff d))
  have hP : ∀ y : Fin (S.r + 1) → S.E, aeval y P = lam (aeval (fun l => algebraMap S.E M (y l)) F) := by
    intro y
    conv_rhs => rw [F.as_sum]
    simp only [P, map_sum, aeval_monomial, Algebra.algebraMap_self, RingHom.id_apply]
    refine Finset.sum_congr rfl fun d _ => ?_
    have hprodImpl : (d.prod fun i k => algebraMap S.E M (y i) ^ k) = algebraMap S.E M (d.prod fun i k => y i ^ k) := by
      simp only [Finsupp.prod, map_prod, map_pow]
    rw [hprodImpl, ← Algebra.commutes, ← Algebra.smul_def, map_smul, smul_eq_mul]
    exact mul_comm _ _
  have hPdeg : P.totalDegree ≤ F.totalDegree := by
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun d hd => ?_)
    exact (totalDegree_monomial_le _ _).trans (le_totalDegree hd)
  have wittVectorLaw : ∀ l, (S.G.law j l).totalDegree ≤ g := by
    intro l
    obtain ⟨ql, algebraMapInProof_162, hHomogeneous_27⟩ := hframesInProof j l
    rw [← hHomogeneous_27]
    refine (mvPolynomialLeTotalDegree_6 (D := 1) _ (fun o => ?_) ql).trans (by simpa using algebraMapInProof_162.1)
    rcases o with _ | i
    · simp
    · simp [totalDegree_X]
  have hfdegImpl : ∀ l, (f l).totalDegree ≤ g := by
    intro l
    refine (mvPolynomialLeTotalDegree_6 (D := 1) _ (fun i => ?_) _).trans (by simpa using wittVectorLaw l)
    rcases i with i | i
    · simp
    · simp [totalDegree_X]
  have coreInProof_96 : F.totalDegree ≤ (g + 1) * (g + 1) := by
    refine (mvPolynomialLeTotalDegree_6 f hfdegImpl Q).trans ?_
    have hNatDegreeLeN_2 := hQ.totalDegree_le
    exact Nat.mul_le_mul (by omega) (by omega)
  refine ⟨P, hPdeg.trans coreInProof_96, fun h0 => hlam (by rw [← hP]; exact hAevalDistinctSubmodule P h0), ?_⟩
  intro s y hs hy1 hAlgebraicNumbersDivisibility
  rw [hP, hF] at hAlgebraicNumbersDivisibility
  set morGt : Fin (S.r + 1) → M := fun l => aeval (Sum.elim x fun m => algebraMap S.E M (y m)) (S.G.law j l) with hvv
  have comapAlgebraMap_11 : aeval morGt Q ≠ 0 := fun h0 => hAlgebraicNumbersDivisibility (by rw [h0, map_zero])
  have hv0Impl : morGt finiteIndexInProof_14 ≠ 0 := fun h0 => comapAlgebraMap_11 (hAevalGtElim morGt h0)
  have hOneLeSM : (S.const M s).SrcCompatAevalIffTgtData fun l => algebraMap S.E M (y l) :=
    S.G.pointGtHIdentityGt S.homogeneous (IsScalarTower.toAlgHom S.k S.E M) hs
  have hXs : (Y - S.const M s).SrcCompatAevalIffTgtData morGt := S.G.sound M Y (S.const M s) _ _ hXIdentity_6 hOneLeSM j finiteIndexInProof_14 hv0Impl
  refine ⟨(morGt finiteIndexInProof_14)⁻¹ • morGt, hXs.smul (inv_ne_zero hv0Impl), by simp [hv0Impl], ?_⟩
  rw [hQs morGt hv0Impl] at comapAlgebraMap_11
  exact right_ne_zero_of_mul comapAlgebraMap_11

end Corollaries.LogCotangent.GConditionCondition_2
