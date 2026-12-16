module
public import P.EffectiveFaltingsCosets.TorsionFrobeniusBounds.MvPolynomialIsHomogeneousCondition6Mono
public import P.EffectiveFaltingsCosets.TorsionFrobeniusBounds.AlgOfSizeGtAlgebraMap4
public import P.EffectiveFaltingsCosets.TorsionFrobeniusBounds.ExistsMvPolynomialBoundedDegree
public import P.EffectiveFaltingsCosets.GenericPointSpecialisation.PointConst

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.PointConditionCondition
open MvPolynomial Arithmetic.V.EffectiveForm

private theorem pointMembership_2 {S : UltrafilterTendstoTendstoCharZero} {M : Type} [Field M] [Algebra S.k M] [Algebra S.E M]
    [IsScalarTower S.k S.E M] {H : AddSubgroup (S.G.Point S.E)} {ι : Type} (s : Finset ι) (f : ι → S.G.Point M)
    {a₀ : S.G.Point M} (h₀ : S.MvPolynomialIsHomogeneousCondition_8 (H : Set (S.G.Point S.E)) a₀)
    (hf : ∀ i ∈ s, S.MvPolynomialIsHomogeneousCondition_8 (H : Set (S.G.Point S.E)) (f i)) :
    S.MvPolynomialIsHomogeneousCondition_8 (H : Set (S.G.Point S.E)) (∑ i ∈ s, f i) := by
  have h0 : S.MvPolynomialIsHomogeneousCondition_8 (H : Set (S.G.Point S.E)) (0 : S.G.Point M) := by
    simpa using GCondition.OfIdApplyChooseBasisIndexTheory.pointInProof_2 S H h₀ h₀
  refine Finset.sum_induction f (fun a => S.MvPolynomialIsHomogeneousCondition_8 (H : Set (S.G.Point S.E)) a) (fun a b ha hb => ?_) h0 hf
  simpa using GCondition.OfIdApplyChooseBasisIndexTheory.pointInProof_2 S H ha
    (GCondition.OfIdApplyChooseBasisIndexTheory.pointInProof_2 S H h0 hb)

theorem cardEqValue {G : ℕ → ℕ} (hG : ValuationCondition G) (hT : BallEtaleSizedIteratesData G) (hSW : PointSupportMatrixCondition_3 G) (S : UltrafilterTendstoTendstoCharZero) {g : ℕ} {θ : S.k}
    (hS : S.GenCardCondition g θ) {K₀ : Type} [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀] [IsScalarTower S.k S.E K₀]
    {Z : S.G.Point K₀} {finiteIndexInProof_14 : Fin (S.r + 1)} {ζ : Fin (S.r + 1) → K₀} {T₀ : Finset (Fin (S.r + 1))}
    (hZImpl : S.AlgebraicIndependentAlgOfSize_2 g Z finiteIndexInProof_14 ζ T₀) (hZu : S.supportMatrix Z = Set.univ) {L : Type} [Field L] [Algebra S.k L]
    [Algebra S.E L] [IsScalarTower S.k S.E L] {δ : S.G.Point L} {o : Fin (S.r + 1)} {b : Fin (S.r + 1) → L}
    {T : Finset (Fin (S.r + 1))} (hδ : S.AlgebraicIndependentAlgOfSize_2 g δ o b T) {H : AddSubgroup (S.G.Point S.E)}
    (hH : S.supportMatrix δ = H) (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra S.k Ω] [Algebra S.E Ω]
    [IsScalarTower S.k S.E Ω] [Algebra K₀ Ω] [IsScalarTower S.E K₀ Ω] [IsScalarTower S.k K₀ Ω] :
    ∃ (n : ℕ) (Ψ : S.G.Point Ω) (o' : Fin (S.r + 1)) (y : Fin (S.r + 1) → Ω), 0 < n ∧ n ≤ G^[5] g ∧
      S.MvPolynomialIsHomogeneousCondition_8 (H : Set (S.G.Point S.E))
        (n • S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k K₀ Ω) Z - Ψ) ∧
      (∀ (σ : Ω ≃ₐ[S.E] Ω) (s : S.G.Point S.E), s ∈ H →
        S.G.map S.homogeneous ((σ : Ω →ₐ[S.E] Ω).restrictScalars S.k)
            (S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k K₀ Ω) Z) =
          S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k K₀ Ω) Z + S.const Ω s →
        S.G.map S.homogeneous ((σ : Ω →ₐ[S.E] Ω).restrictScalars S.k) Ψ = Ψ) ∧
      S.ω.AevalCondition o' y ∧ Ψ.SrcCompatAevalIffTgtData y ∧ ∀ l, AlgOfSize (G^[3 * n + 10] g) (fun t : T₀ => algebraMap K₀ Ω (ζ t)) (y l) := by
  classical
  obtain ⟨_, hD, -⟩ := id hS
  have hrgImpl : S.r + 1 ≤ g := hD.2.2.2.1
  have toSInProof : SizeCalculus.AlgOfSizeQuotOfSizeCondition G := hT.1.2.1
  have valuationCondition_92 : SizeCalculus.MvPolynomialAlgOfSizeCondition G := hT.1.2.2.2.2.2.2.2.2.1
  set homogeneousToAlgHom := S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k K₀ Ω) Z
  set x : Fin (S.r + 1) → Ω := fun l => algebraMap K₀ Ω (ζ l) with hxdef
  have hx : homogeneousToAlgHom.SrcCompatAevalIffTgtData x := S.G.pointGtHIdentityGt S.homogeneous (IsScalarTower.toAlgHom S.k K₀ Ω) hZImpl.2.1
  have hxo : x finiteIndexInProof_14 = 1 := by simp [hxdef, hZImpl.1.2.1]
  have logHeightLeFinrank : ∀ p : MvPolynomial (Fin (S.r + 1)) ℤ, aeval x p = algebraMap K₀ Ω (aeval ζ p) := fun p =>
    (GCondition.aevalEqEval_3 (algebraMap K₀ Ω) ζ p).symm
  obtain ⟨R, K₁, _, _, _, κ, hR, hslImpl⟩ := hSW S g θ hS K₀ Z finiteIndexInProof_14 ζ T₀ hZImpl hZu L δ o b T hδ
  have hlc : ∀ l, aeval x (R l).leadingCoeff ≠ 0 := fun l => by
    rw [logHeightLeFinrank]
    exact (map_ne_zero _).2 (hR l).2
  obtain ⟨oneLeExpExp, hex⟩ := hslImpl Ω homogeneousToAlgHom x hx hxo
  have hMinpolyNePolynomial : ∀ l, (R l).map (aeval x).toRingHom ≠ 0 := fun l h0 => by
    have hlm := Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero (aeval x).toRingHom (hlc l)
    rw [h0, Polynomial.leadingCoeff_zero] at hlm
    exact hlc l hlm.symm
  set A : Set (S.G.Point Ω) :=
    {η | κ.Specialises S.E η ∧ δ.Specialises S.E (homogeneousToAlgHom - η) ∧ ∃ y, η.SrcCompatAevalIffTgtData y ∧ y finiteIndexInProof_14 = 1}
  set U : Finset (Fin (S.r + 1) → Ω) :=
    Fintype.piFinset fun l => ((R l).map (aeval x).toRingHom).roots.toFinset with hU
  have hyU : ∀ η ∈ A, ∀ y, η.SrcCompatAevalIffTgtData y → y finiteIndexInProof_14 = 1 → y ∈ U := by
    rintro η ⟨hκη, specialisesInProof_16, -⟩ y hy hyo
    rw [Fintype.mem_piFinset]
    intro l
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (hMinpolyNePolynomial l), Polynomial.IsRoot, Polynomial.eval_map]
    exact oneLeExpExp η y hκη specialisesInProof_16 hy hyo l
  have hcoImpl : ∀ η ∈ A, ∃ y, η.SrcCompatAevalIffTgtData y ∧ y finiteIndexInProof_14 = 1 := fun η hη => hη.2.2
  choose! subIffAsIdeal hcyImpl homogeneousInProof_7 using hcoImpl
  have hmaps : Set.MapsTo subIffAsIdeal A U := fun η hη => hyU η hη _ (hcyImpl η hη) (homogeneousInProof_7 η hη)
  have hinj : Set.InjOn subIffAsIdeal A := fun η hη η' existsCongr e =>
    LogForms.Point.SrcCompatAevalIffTgtData.ext (hcyImpl η hη) (e ▸ hcyImpl η' existsCongr)
  have argInProof_12 : A.Finite := Set.Finite.of_injOn hmaps hinj U.finite_toSet
  set Af := argInProof_12.toFinset
  set Ψ := ∑ η ∈ Af, η
  have hCardIdentity_31 : Af.card ≤ (G g) ^ (S.r + 1) := by
    calc Af.card = A.ncard := (Set.ncard_eq_toFinset_card A argInProof_12).symm
      _ ≤ (U : Set (Fin (S.r + 1) → Ω)).ncard := Set.ncard_le_ncard_of_injOn subIffAsIdeal hmaps hinj U.finite_toSet
      _ = U.card := Set.ncard_coe_finset U
      _ ≤ (G g) ^ (S.r + 1) := by
        rw [hU, Fintype.card_piFinset]
        refine (Finset.prod_le_pow_card _ _ _ fun l _ =>
          (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans
            (Polynomial.natDegree_map_le.trans (hR l).1.1))).trans ?_
        simp
  have hpowImpl : (G g) ^ (S.r + 1) ≤ G^[5] g := by
    have h1 : g ≤ G g := (hG.valuationStrictBound_2 g).le
    calc (G g) ^ (S.r + 1) ≤ (G g + 2) ^ (G g + 2) :=
          (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
      _ ≤ G (G g) := hG.2 _
      _ = G^[2] g := rfl
      _ ≤ G^[5] g := hG.powLeSize (by norm_num) le_rfl
  obtain ⟨specCommRingCat_9, y₀, hValueNonneg_22, hValueNonneg, hy0, hHo_2⟩ := hex inferInstance hlc
  have hValueNonneg_4 : specCommRingCat_9 ∈ Af := argInProof_12.mem_toFinset.2 ⟨hValueNonneg_22, hValueNonneg, y₀, hy0, hHo_2⟩
  have hn : 0 < Af.card := Finset.card_pos.2 ⟨specCommRingCat_9, hValueNonneg_4⟩
  have hclA : ∀ η ∈ Af, S.MvPolynomialIsHomogeneousCondition_8 (H : Set (S.G.Point S.E)) (homogeneousToAlgHom - η) := fun η hη => by
    have h1 := (S.supportMatrixIffSpecialises δ (homogeneousToAlgHom - η)).2 (argInProof_12.mem_toFinset.1 hη).2.1
    rwa [hH] at h1
  have hclImpl : S.MvPolynomialIsHomogeneousCondition_8 (H : Set (S.G.Point S.E)) (Af.card • homogeneousToAlgHom - Ψ) := by
    have e : Af.card • homogeneousToAlgHom - Ψ = ∑ η ∈ Af, (homogeneousToAlgHom - η) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const]
    rw [e]
    exact pointMembership_2 Af _ (hclA specCommRingCat_9 hValueNonneg_4) hclA
  have hinv : ∀ (σ : Ω ≃ₐ[S.E] Ω) (s : S.G.Point S.E), s ∈ H →
      S.G.map S.homogeneous ((σ : Ω →ₐ[S.E] Ω).restrictScalars S.k) homogeneousToAlgHom = homogeneousToAlgHom + S.const Ω s →
      S.G.map S.homogeneous ((σ : Ω →ₐ[S.E] Ω).restrictScalars S.k) Ψ = Ψ := by
    intro σ s hs hLocEqZ
    set φ : Ω →ₐ[S.k] Ω := (σ : Ω →ₐ[S.E] Ω).restrictScalars S.k
    have hspec : ∀ P : S.G.Point Ω, P.Specialises S.E (S.G.map S.homogeneous φ P) := fun P =>
      LogForms.Point.specialisesInProof (AlgHom.id S.E Ω) Function.injective_id (σ : Ω →ₐ[S.E] Ω) P.1.rep
        (LogForms.Point.repInProof P) (S.G.pointGtHIdentityGt S.homogeneous φ (LogForms.Point.repInProof P))
    have hφA : ∀ η ∈ Af, S.G.map S.homogeneous φ η ∈ Af := by
      intro η hη
      obtain ⟨hκη, specialisesInProof_16, y, hy, hyo⟩ := argInProof_12.mem_toFinset.1 hη
      rw [argInProof_12.mem_toFinset]
      have hcl1 : S.MvPolynomialIsHomogeneousCondition_8 (H : Set (S.G.Point S.E)) (S.G.map S.homogeneous φ (homogeneousToAlgHom - η)) := by
        have h1 := (S.supportMatrixIffSpecialises δ _).2 (specialisesInProof_16.trans (hspec (homogeneousToAlgHom - η)))
        rwa [hH] at h1
      have hcl2 := AddSubgroupPointCondition.pointConst S H hcl1 (H.neg_mem hs)
      have e : S.G.map S.homogeneous φ (homogeneousToAlgHom - η) + S.const Ω (-s) = homogeneousToAlgHom - S.G.map S.homogeneous φ η := by
        rw [map_sub, hLocEqZ, map_neg]
        abel
      rw [e] at hcl2
      refine ⟨hκη.trans (hspec η), (S.supportMatrixIffSpecialises δ _).1 (by rw [hH]; exact hcl2),
        fun l => φ (y l), S.G.pointGtHIdentityGt S.homogeneous φ hy, by simp [hyo]⟩
    have himgImpl : Af.image (S.G.map S.homogeneous φ) = Af :=
      Finset.eq_of_subset_of_card_le (fun a ha => by
          obtain ⟨η, hη, rfl⟩ := Finset.mem_image.1 ha
          exact hφA η hη)
        (by rw [Finset.card_image_of_injective _ (S.G.injectiveRingHom S.homogeneous φ)])
    calc S.G.map S.homogeneous φ Ψ = ∑ η ∈ Af, S.G.map S.homogeneous φ η := map_sum _ _ _
      _ = ∑ η ∈ Af.image (S.G.map S.homogeneous φ), η :=
          (Finset.sum_image (f := fun a => a) fun a _ a' _ e => S.G.injectiveRingHom S.homogeneous φ e).symm
      _ = Ψ := by rw [himgImpl]
  set sqrtInProof_4 : T₀ → Ω := fun t => algebraMap K₀ Ω (ζ t)
  have hind : AlgebraicIndependent ℚ sqrtInProof_4 := by
    have h1 : AlgebraicIndependent S.E sqrtInProof_4 :=
      hZImpl.2.2.1.map' (f := IsScalarTower.toAlgHom S.E K₀ Ω) (IsScalarTower.toAlgHom S.E K₀ Ω).toRingHom.injective
    exact (UltrafilterTendstoTendstoCharZero.algebraicIndependentIff S sqrtInProof_4).1 h1
  let MatrixMulApplyCondition : FieldCharZeroCharZeroQuotData := { K := Ω, τ := T₀, y := sqrtInProof_4, indep := hind }
  have hxs : ∀ l, AlgOfSize g sqrtInProof_4 (x l) := fun l => by
    obtain ⟨P, hP0, hPb, hPz⟩ := hZImpl.2.2.2 l
    refine ⟨P, hP0, hPb, ?_⟩
    have e : (fun o : Option T₀ => o.elim (x l) sqrtInProof_4) =
        fun o => algebraMap K₀ Ω (o.elim (ζ l) fun t : T₀ => ζ t) := by
      funext o
      cases o <;> rfl
    change aeval (fun o : Option T₀ => o.elim (x l) sqrtInProof_4) P = 0
    rw [e]
    exact (GCondition.aevalEqEval_3 (algebraMap K₀ Ω) _ P).symm.trans (by rw [hPz, map_zero])
  have hb1 : Bounded (G g) (1 : MvPolynomial (Fin (S.r + 1)) ℤ) := by
    have := (boundedDegree_2 (Fin (S.r + 1)) (Fin (S.r + 1)) (G g) (G g) 0 0).2.2.2.1 1
      (by simp [Nat.one_le_two_pow])
    simpa using this
  have hcoefImpl : ∀ l i, AlgOfSize (G (G g)) sqrtInProof_4 (((R l).map (aeval x).toRingHom).coeff i) := fun l i => by
    rw [Polynomial.coeff_map]
    exact (toSInProof MatrixMulApplyCondition (G g) (Fin (S.r + 1))).1 x _ (fun j => (hxs j).mono (hG.valuationStrictBound_2 g).le)
      ⟨(R l).coeff i, 1, (hR l).1.2 i, hb1, by simp, by simp⟩
  have hIsSomeIffNeNone : ∀ η ∈ Af, ∀ l, AlgOfSize (G^[4] g) sqrtInProof_4 (subIffAsIdeal η l) := fun η hη l => by
    have existsCongr := argInProof_12.mem_toFinset.1 hη
    have hr : ((R l).map (aeval x).toRingHom).eval (subIffAsIdeal η l) = 0 := by
      rw [Polynomial.eval_map]
      exact oneLeExpExp η _ existsCongr.1 existsCongr.2.1 (hcyImpl η existsCongr) (homogeneousInProof_7 η existsCongr) l
    have hdegImpl : ((R l).map (aeval x).toRingHom).natDegree ≤ G (G g) :=
      Polynomial.natDegree_map_le.trans ((hR l).1.1.trans (hG.valuationStrictBound_2 (G g)).le)
    have h1 := algOfSizeGtAlgebraMap_2 valuationCondition_92 MatrixMulApplyCondition (hMinpolyNePolynomial l) hdegImpl (hcoefImpl l) hr
    refine h1.mono ?_
    have hm : 2 * G (G g) + 2 ≤ G (G (G g)) :=
      le_trans (by nlinarith) ((Nat.pow_le_pow_right (by omega) (by omega : 2 ≤ G (G g) + 2)).trans (hG.2 _))
    exact hG.1 hm
  have mvPolynomialInProof_11 : S.GenCardCondition (G^[4] g) θ := hS.mono (hG.bLePow 4 g)
  obtain ⟨o', z, hz, hEvalEqPolynomial, hzs⟩ := UltrafilterTendstoTendstoCharZero.existsAevalConditionAlgOfSize S toSInProof hG mvPolynomialInProof_11 hind hn
    (fun i => (Af.equivFin.symm i : S.G.Point Ω)) (fun i => subIffAsIdeal (Af.equivFin.symm i))
    (fun i => hcyImpl _ (argInProof_12.mem_toFinset.1 (Af.equivFin.symm i).2))
    (fun i l => hIsSomeIffNeNone _ (Af.equivFin.symm i).2 l)
  have hsumeq : ∑ i, (Af.equivFin.symm i : S.G.Point Ω) = Ψ := by
    rw [Equiv.sum_comp Af.equivFin.symm (fun a : Af => (a : S.G.Point Ω))]
    exact Finset.sum_coe_sort Af id
  rw [hsumeq] at hEvalEqPolynomial
  refine ⟨Af.card, Ψ, o', z, hn, hCardIdentity_31.trans hpowImpl, hclImpl, hinv, hz, hEvalEqPolynomial, fun l => (hzs l).mono ?_⟩
  rw [← Function.iterate_add_apply]
  exact hG.powLeSize (by omega) le_rfl

end Corollaries.LogCotangent.PointConditionCondition
