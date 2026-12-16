module
public import P.EffectiveFunctionFields.DivisorialForms.FamMemIsIntegral
public import P.EffectiveFunctionFields.DivisorialForms.IsIntegralEqRange
public import P.EffectiveFunctionFields.DivisorialForms.AlgOfSizeIdentity
public import P.EffectiveFunctionFields.DivisorialForms.PolynomialMvPolynomial3
public import P.EffectiveFunctionFields.DivisorialForms.AlgOfSizeGt
public import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply
public import P.EffectiveFunctionFields.DivisorialForms.BoundedDegree

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.SizedThetaPresentations
open MvPolynomial Arithmetic.V.EffectiveForm Arithmetic.EffectiveAlgebra Arithmetic.CharZeroOpensCondition Fintype
open scoped Nat

variable {g M : ℕ}

private theorem algOfSize {τ K : Type} [CommRing K] {y : τ → K} {x : K} {a b : ℕ} (h : AlgOfSize a y x)
    (hab : a ≤ b) : AlgOfSize b y x :=
  h.imp fun _ hH => ⟨hH.1, (boundedDegree_2 _ Unit a b _ 0).1 hab hH.2.1, hH.2.2⟩

private theorem famInProof_5 {E : FieldCharZeroCharZeroQuotData} {a b : ℕ} {ι : Type} [Fintype ι] {w : ι → E.K} (h : E.FamImpl a w) (hab : a ≤ b) :
    E.FamImpl b w :=
  ⟨h.1.trans hab, h.2.1.trans hab, fun l => algOfSize (h.2.2 l) hab⟩

private theorem boundedDegree_7 {σ : Type} {a b : ℕ} {q : Polynomial (MvPolynomial σ ℤ)} (h : NatDegreeBoundedDegreeCondition a q)
    (hab : a ≤ b) : NatDegreeBoundedDegreeCondition b q :=
  ⟨h.1.trans hab, fun k => (boundedDegree_2 _ Unit a b _ 0).1 hab (h.2 k)⟩

private theorem algOfSize_2 {τ K : Type} [CommRing K] (y : τ → K) {b : ℕ} (hb : 1 ≤ b) : AlgOfSize b y 0 := by
  refine ⟨X none, X_ne_zero _, (boundedDegree_2 _ Unit 1 b _ 0).1 hb ((boundedDegree_2 _ Unit 1 1 0 0).2.2.1 none), ?_⟩
  simp

private theorem algOfSize_60 {G : ℕ → ℕ} (hG : ValuationCondition G) (phiInProof_4 : SizeCalculus.AlgOfSizeNatAbsCondition G) (E : FieldCharZeroCharZeroQuotData) {b n : ℕ} {x : E.K}
    (hx : AlgOfSize b E.y x) (hn : n ≤ b) : AlgOfSize (G^[2] b) E.y ((n : E.K) * x) := by
  have hn' : AlgOfSize (G b) E.y ((n : ℤ) : E.K) :=
    (phiInProof_4 E b x x hx hx).2.2.2.2.2 n (by simpa using hn.trans Nat.lt_two_pow_self.le)
  rw [Int.cast_natCast] at hn'
  exact (phiInProof_4 E (G b) _ _ hn' (algOfSize hx (hG.valuationStrictBound_2 b).le)).2.1

private theorem monicEqZero_19 {x : FractionRingSubalgebraOpensCarrier g} {b c k : ℕ} (hk0Impl : 0 < k) (hk : k ^ b ≤ 2 ^ c)
    {q : Polynomial (MvPolynomial (CharZeroDerivationRankGermData g M) ℤ)} (hqm : q.Monic) (hqb : NatDegreeBoundedDegreeCondition b q)
    (hq : q.eval₂ (eval₂Hom (Int.castRingHom (FractionRingSubalgebraOpensCarrier g)) (algebraMapExp M)) x = 0) :
    ∃ q' : Polynomial (MvPolynomial (CharZeroDerivationRankGermData g M) ℤ), q'.Monic ∧ NatDegreeBoundedDegreeCondition (b + c) q' ∧
      q'.eval₂ (eval₂Hom (Int.castRingHom (FractionRingSubalgebraOpensCarrier g)) (algebraMapExp M)) ((k : FractionRingSubalgebraOpensCarrier g) * x) = 0 := by
  refine ⟨q.scaleRoots (k : MvPolynomial (CharZeroDerivationRankGermData g M) ℤ), (Polynomial.monic_scaleRoots_iff _).mpr hqm,
    ⟨?_, fun i => ?_⟩, ?_⟩
  · rw [Polynomial.natDegree_scaleRoots]
    exact hqb.1.trans (Nat.le_add_right _ _)
  · rw [Polynomial.coeff_scaleRoots, ← map_natCast (C : ℤ →+* MvPolynomial (CharZeroDerivationRankGermData g M) ℤ), ← map_pow]
    refine (boundedDegree_2 _ Unit b c _ _).2.2.2.2.2.2.1 (hqb.2 i) ((boundedDegree_2 _ Unit c c 0 0).2.2.2.1 _ ?_)
    rw [Int.natAbs_pow, Int.natAbs_natCast]
    exact (Nat.pow_le_pow_right hk0Impl ((Nat.sub_le _ _).trans hqb.1)).trans hk
  · simpa using Polynomial.scaleRoots_eval₂_eq_zero (eval₂Hom (Int.castRingHom (FractionRingSubalgebraOpensCarrier g)) (algebraMapExp M))
      (s := (k : MvPolynomial (CharZeroDerivationRankGermData g M) ℤ)) hq

private theorem rangeIdentity_125 {α : Type} [AddCommMonoid α] (f : ℕ → α) (a b : ℕ) :
    ∑ d ∈ Finset.range a, (if d < b then f d else 0) = ∑ d ∈ Finset.range (min a b), f d := by
  rw [← Finset.sum_filter]
  congr 1
  ext d
  simp [lt_min_iff]

private theorem isIntegralInProof_5 {L : Type} [Field L] [Algebra ℚ L] {R S : Subalgebra ℚ L}
    (h : ∀ a ∈ S, IsIntegral R a) {x : L} (hx : IsIntegral S x) : IsIntegral R x := by
  let f : S →+* integralClosure R L := (algebraMap S L).codRestrict (integralClosure R L) fun a => h a a.2
  obtain ⟨p, hpmImpl, hp⟩ := hx
  exact isIntegral_trans x ⟨p.map f, hpmImpl.map _, by rwa [Polynomial.eval₂_map]⟩

private theorem isIntegralInProof_3 {L : Type} [Field L] [Algebra ℚ L] {R : Subalgebra ℚ L} {x : L} (hx : x ∈ R) :
    IsIntegral R x :=
  isIntegral_algebraMap (x := (⟨x, hx⟩ : R))

private theorem xMemS_4 {S : Subalgebra ℚ (FractionRingSubalgebraOpensCarrier g)} {x : FractionRingSubalgebraOpensCarrier g} {n : ℕ}
    (hn : 0 < n) (h : (n : FractionRingSubalgebraOpensCarrier g) * x ∈ S) : x ∈ S := by
  have hn' : (n : FractionRingSubalgebraOpensCarrier g) ≠ 0 := by
    rw [← map_natCast (algebraMap ℚ (FractionRingSubalgebraOpensCarrier g))]
    exact (map_ne_zero _).mpr (Nat.cast_ne_zero.mpr hn.ne')
  have h' := S.smul_mem h ((n : ℚ)⁻¹)
  rwa [Algebra.smul_def, map_inv₀, map_natCast, inv_mul_cancel_left₀ hn'] at h'

private theorem adjoinRange_13 :
    Algebra.adjoin ℚ (Set.range (algebraMapExp (g := g) M)) ≤ subalgebraInProof_38 g M :=
  Algebra.adjoin_le (by
    rintro _ ⟨a, rfl⟩
    exact Subalgebra.mem_map.mpr ⟨expInProof_5 M a, expMembership_3 M a, rfl⟩)

private theorem algebraMapAdjoin_3 {r : subalgebraOpens g}
    (hr : r ∈ Algebra.adjoin ℚ (Set.range (expInProof_5 (g := g) M))) :
    algebraMap (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g) r ∈ Algebra.adjoin ℚ (Set.range (algebraMapExp (g := g) M)) := by
  set f := IsScalarTower.toAlgHom ℚ (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g)
  have h : f r ∈ (Algebra.adjoin ℚ (Set.range (expInProof_5 (g := g) M))).map f :=
    Subalgebra.mem_map.mpr ⟨r, hr, rfl⟩
  rw [AlgHom.map_adjoin] at h
  refine Algebra.adjoin_mono ?_ h
  rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
  exact ⟨a, rfl⟩

private theorem submoduleAdjoin {s : Finset (subalgebraOpens g)}
    (hs : (subalgebraSubalgebraOpens g M : Set (subalgebraOpens g)) =
      Submodule.span (Algebra.adjoin ℚ (Set.range (expInProof_5 (g := g) M))) (s : Set (subalgebraOpens g)))
    (N : Submodule (Algebra.adjoin ℚ (Set.range (algebraMapExp (g := g) M))) (FractionRingSubalgebraOpensCarrier g))
    (hN : ∀ F ∈ s, algebraMap (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g) F ∈ N) {y : FractionRingSubalgebraOpensCarrier g}
    (hy : y ∈ subalgebraInProof_38 g M) : y ∈ N := by
  obtain ⟨F, hF, rfl⟩ := Subalgebra.mem_map.mp hy
  have hF' : F ∈ Submodule.span (Algebra.adjoin ℚ (Set.range (expInProof_5 (g := g) M))) (s : Set _) := by
    rw [← SetLike.mem_coe, ← hs]; exact hF
  clear hF hy
  induction hF' using Submodule.span_induction with
  | mem x hx => exact hN x hx
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact N.add_mem hx hy
  | smul a x _ hx =>
    rw [Subalgebra.smul_def, smul_eq_mul, map_mul]
    exact N.smul_mem (⟨_, algebraMapAdjoin_3 a.2⟩ : Algebra.adjoin ℚ _) hx

private theorem isIntegralAdjoin_24 (hfin : SubalgebraOpensSubmoduleCondition g M) {x : FractionRingSubalgebraOpensCarrier g}
    (hx : x ∈ subalgebraInProof_38 g M) : IsIntegral (Algebra.adjoin ℚ (Set.range (algebraMapExp (g := g) M))) x := by
  classical
  obtain ⟨s, hs⟩ := hfin
  set adjoinRange_35 := Algebra.adjoin ℚ (Set.range (algebraMapExp (g := g) M))
  set f := IsScalarTower.toAlgHom ℚ (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g)
  set N : Submodule adjoinRange_35 (FractionRingSubalgebraOpensCarrier g) := Submodule.span adjoinRange_35 (f '' (s : Set (subalgebraOpens g)))
  have hsub₁ : ∀ y ∈ subalgebraInProof_38 g M, y ∈ N := fun y hy =>
    submoduleAdjoin hs N (fun F hF => Submodule.subset_span ⟨F, hF, rfl⟩) hy
  have hTotalDegreeEqBy_3 : ∀ y ∈ N, y ∈ subalgebraInProof_38 g M := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨F, hFs, rfl⟩ := hx
      exact Subalgebra.mem_map.mpr ⟨F, by rw [← SetLike.mem_coe, hs]; exact Submodule.subset_span hFs, rfl⟩
    | zero => exact zero_mem _
    | add x y _ _ hx hy => exact add_mem hx hy
    | smul a x _ hx =>
      rw [Subalgebra.smul_def]
      exact mul_mem (adjoinRange_13 a.2) hx
  refine isIntegral_of_smul_mem_submodule N ?_ ⟨s.image f, by rw [Finset.coe_image]⟩ x
    fun n hn => hsub₁ _ (mul_mem hx (hTotalDegreeEqBy_3 n hn))
  exact fun h => one_ne_zero ((Submodule.mem_bot _).mp (h ▸ hsub₁ 1 (one_mem _)))

private theorem subalgebraMemMapMem (o : Option (CharZeroDerivationRankGermData g M ⊕ Frame g M ⊕ (Fin g → CharZeroDerivationRankGermData g M))) :
    frameInProof_32 g M o ∈ subalgebraInProof_38 g M := by
  rcases o with _ | a | f | E
  · exact Subalgebra.mem_map.mpr ⟨_, algebraMapMembership_5 M, rfl⟩
  · exact Subalgebra.mem_map.mpr ⟨_, expMembership_3 M a, rfl⟩
  · exact Subalgebra.mem_map.mpr ⟨_, subalgebraOpensMembership M f, rfl⟩
  · exact Subalgebra.mem_map.mpr ⟨_, subalgebraOpensMembership_2 M E, rfl⟩

private theorem aevalEqEval_22 (P : GenRootAlgebraMapWeightedData g M) (q : Polynomial (MvPolynomial (CharZeroDerivationRankGermData g M) ℤ))
    (y : P.η) : aeval P.cardCarrier (q.eval₂ (rename Sum.inl).toRingHom (X (.inr y) : MvPolynomial P.CardCarrier ℤ)) =
      q.eval₂ (eval₂Hom (Int.castRingHom (FractionRingSubalgebraOpensCarrier g)) (algebraMapExp M)) (P.gen y) := by
  have hφ : ((aeval P.cardCarrier : MvPolynomial P.CardCarrier ℤ →ₐ[ℤ] FractionRingSubalgebraOpensCarrier g) : MvPolynomial P.CardCarrier ℤ →+* FractionRingSubalgebraOpensCarrier g).comp
      (rename Sum.inl).toRingHom = eval₂Hom (Int.castRingHom (FractionRingSubalgebraOpensCarrier g)) (algebraMapExp M) :=
    MvPolynomial.ringHom_ext (fun c => by simp) (fun a => by simp [GenRootAlgebraMapWeightedData.cardCarrier])
  rw [← AlgHom.coe_toRingHom, Polynomial.hom_eval₂, hφ, AlgHom.coe_toRingHom, aeval_X]
  rfl

theorem aevalIdentity_60 {G : ℕ → ℕ} (hG : ValuationCondition G) (hT : ArithmeticAbelianHeightsCondition_8 G) (hF : SubfieldClosureCondition) (hgood : ArithmeticAbelianHeightsCondition_13 g M)
    {s : ℕ} (hs : g + M ≤ s) (hw : AlgebraicIndependentFamCondition s (submoduleField_2 g M)) : ∃ P : GenRootAlgebraMapWeightedData g M, LevelSizedElimConeData P (G^[12] s) := by
  classical
  obtain ⟨τ, hτ, y, hy, hCardinalEqCard, cardInProof_137, hsize⟩ := hw
  let E : FieldCharZeroCharZeroQuotData := FieldCharZeroCharZeroQuotData.mk (SubalgebraOpensCarrier g) τ y hy
  let ψ : FractionRingSubalgebraOpensCarrier g →+* E.K := fractionRingSubalgebraOpens g
  have hAlgOfSizeIdentity_52 : ∀ o, AlgOfSize s E.y (ψ (frameInProof_32 g M o)) := fun o => by
    rw [show ψ (frameInProof_32 g M o) = submoduleField_2 g M (.inl o) from inlIdentity_46 o]
    exact hsize _
  have phiInProof_4 : SizeCalculus.AlgOfSizeNatAbsCondition G := hT.1.1.1
  have hle : ∀ {i j : ℕ}, i ≤ j → G^[i] s ≤ G^[j] s := fun h => hG.powLeSize h le_rfl
  have hsG : ∀ i, s ≤ G^[i] s := fun i => hG.bLePow i s
  have hfin : SubalgebraOpensSubmoduleCondition g M := hgood.2.2.2.1
  have hCardFrame : card (Option (CharZeroDerivationRankGermData g M ⊕ Frame g M ⊕ (Fin g → CharZeroDerivationRankGermData g M))) ≤ s :=
    (Fintype.card_le_of_injective _ Sum.inl_injective).trans cardInProof_137
  have hUnivIdentity_19 : card (CharZeroDerivationRankGermData g M) ≤ s :=
    (Fintype.card_le_of_injective (fun a => (some (Sum.inl a) : Option (CharZeroDerivationRankGermData g M ⊕ Frame g M ⊕
      (Fin g → CharZeroDerivationRankGermData g M)))) fun a b h => by simpa using h).trans hCardFrame
  have hUnivEqBy : card (Frame g M ⊕ (Fin g → CharZeroDerivationRankGermData g M)) ≤ s :=
    (Fintype.card_le_of_injective (fun o => (some (Sum.inr o) : Option (CharZeroDerivationRankGermData g M ⊕ Frame g M ⊕
      (Fin g → CharZeroDerivationRankGermData g M)))) fun a b h => by simpa using h).trans hCardFrame
  have hw0 : E.FamImpl s fun o => ψ (frameInProof_32 g M o) := ⟨hCardinalEqCard, hCardFrame, hAlgOfSizeIdentity_52⟩
  have hθ : ∀ b, s ≤ b → E.FamImpl b fun a => ψ (algebraMapExp M a) := fun b hb =>
    famInProof_5 ⟨hCardinalEqCard, hUnivIdentity_19, fun a => hAlgOfSizeIdentity_52 (some (.inl a))⟩ hb
  have hPowBound_113 : Algebra.adjoin ℚ (Set.range (algebraMapExp (g := g) M)) ≤ subalgebraInProof_65 g M :=
    Algebra.adjoin_le (by rintro _ ⟨a, rfl⟩; exact Algebra.subset_adjoin ⟨some (.inl a), rfl⟩)
  have hClosedBallEqClosedBallSubsetBall : subalgebraInProof_65 g M ≤ subalgebraInProof_38 g M :=
    Algebra.adjoin_le (Set.range_subset_iff.mpr subalgebraMemMapMem)
  have hRangeEqBy_11 : ∀ x, IsIntegral (subalgebraInProof_65 g M) x →
      IsIntegral (Algebra.adjoin ℚ (Set.range (algebraMapExp (g := g) M))) x := fun x hx =>
    isIntegralInProof_5 (fun a ha => isIntegralAdjoin_24 hfin (hClosedBallEqClosedBallSubsetBall ha)) hx
  obtain ⟨z, hHzmemHspan, hzmemImpl, hspanImpl⟩ := famMemIsIntegral hT.2.2.2.2.2.2.2 E ψ hw0
  choose D xs hxs hsum using fun i => isIntegralEqRange (hzmemImpl i).1 (hzmemImpl i).2
  have hcs0 := fun i => algOfSizeIdentity_2 hT.1 hG E ψ (hs.trans (hG.valuationStrictBound_2 s).le) (famInProof_5 hw0 (hG.valuationStrictBound_2 s).le)
    (hzmemImpl i).1 (hHzmemHspan.2.2 i) (fun d => ⟨(hxs i d).1, (hxs i d).2.1⟩) (hsum i)
  let K := G^[4] (G s)
  have hcs1 : ∀ i, ∀ d < D i, K ≤ d → xs i d = 0 := fun i => (hcs0 i).1
  have hcs2 : ∀ i, ∀ d < D i, AlgOfSize K E.y (ψ (xs i d)) := fun i => (hcs0 i).2
  have hK : K ≤ G^[5] s := le_rfl
  have hsK : s ≤ K := hsG 5
  let fr : Fin (G s) → Fin K → FractionRingSubalgebraOpensCarrier g := fun i d => if (d : ℕ) < D i then xs i d else 0
  have hPhi : ∀ i (d : Fin K), SubalgebraOpensAlgebraMapCondition d (fr i d) := fun i d => by
    simp only [fr]
    split_ifs
    · exact (hxs i d).1
    · simpa using (hxs i d).1.subalgebraOpens_17 0
  have hSubfieldIdentity_36 : ∀ i d, fr i d ∈ subfieldInProof_36 g M := fun i d => by
    simp only [fr]
    split_ifs
    exacts [(hxs i d).2.1, zero_mem _]
  have hIsIntegralIdentity_44 : ∀ i d, IsIntegral (subalgebraInProof_65 g M) (fr i d) := fun i d => by
    simp only [fr]
    split_ifs
    exacts [(hxs i d).2.2, isIntegral_zero]
  have hAlgOfSizeIdentity_62 : ∀ i d, AlgOfSize K E.y (ψ (fr i d)) := fun i d => by
    simp only [fr]
    split_ifs with h
    · exact hcs2 i d h
    · rw [map_zero]
      exact algOfSize_2 _ (le_trans (by omega : 1 ≤ s + 2) ((hG.addBound_4 s).trans (hG.bLePow 4 (G s))))
  have hSumIdentity_79 : ∀ i, z i = ∑ d : Fin K, fr i d := fun i => by
    have h1 : ∑ d : Fin K, fr i d = ∑ d ∈ Finset.range K, (if d < D i then xs i d else 0) :=
      Fin.sum_univ_eq_sum_range (fun d => if d < D i then xs i d else 0) K
    rw [h1, rangeIdentity_125, min_comm, ← rangeIdentity_125, hsum i]
    refine Finset.sum_congr rfl fun d hd => ?_
    split_ifs with h
    · rfl
    · exact hcs1 i d (Finset.mem_range.mp hd) (not_lt.mp h)
  choose m hm0 hmle q hqm hqb hRootSet using fun i d =>
    polynomialMvPolynomial_51 hT.1 hG E ψ (hθ K hsK) (hAlgOfSizeIdentity_62 i d) (hRangeEqBy_11 _ (hIsIntegralIdentity_44 i d))
  let frameInr : Frame g M ⊕ (Fin g → CharZeroDerivationRankGermData g M) → FractionRingSubalgebraOpensCarrier g := fun o => frameInProof_32 g M (some (.inr o))
  choose hLamEqLamSubmodule hValueNonneg_88 phiInProof_7 hQMemF phiInProof_10 phiInProof_9 phiInProof_8 using fun o =>
    polynomialMvPolynomial_51 hT.1 hG E ψ (hθ s le_rfl) (hAlgOfSizeIdentity_52 (some (.inr o)))
      (isIntegralAdjoin_24 hfin (subalgebraMemMapMem (some (.inr o))))
  let n := ∏ o, hLamEqLamSubmodule o
  have hn0Impl : 0 < n := Finset.prod_pos fun o _ => hValueNonneg_88 o
  have hnle : n ≤ G^[4] s :=
    (Finset.prod_le_pow_card _ _ _ fun o _ => phiInProof_7 o).trans
      ((Nat.pow_le_pow_right ((hG.valuationStrictBound_2 _).trans_le' (Nat.zero_le _)) (by rw [Finset.card_univ]; exact hUnivEqBy)).trans
        (hG.derivIdealSheafIterate_pow_le (i := 3) (b := s) le_rfl (hsG 3)))
  have hPolynomialMvPolynomial_3 : ∀ o, ∃ q' : Polynomial (MvPolynomial (CharZeroDerivationRankGermData g M) ℤ), q'.Monic ∧
      NatDegreeBoundedDegreeCondition (G^[12] s) q' ∧
      q'.eval₂ (eval₂Hom (Int.castRingHom (FractionRingSubalgebraOpensCarrier g)) (algebraMapExp M)) ((n : FractionRingSubalgebraOpensCarrier g) * frameInr o) = 0 := by
    intro o
    obtain ⟨k, hk⟩ : hLamEqLamSubmodule o ∣ n := Finset.dvd_prod_of_mem hLamEqLamSubmodule (Finset.mem_univ o)
    have hk0Impl : 0 < k := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hk; omega
    have hkle : k ≤ n := by rw [hk]; exact Nat.le_mul_of_pos_left k (hValueNonneg_88 o)
    have hAlgebraMapIdentity_136 : k ^ G^[3] s ≤ 2 ^ G^[5] s :=
      (Nat.pow_le_pow_left (hkle.trans hnle) _).trans ((Nat.pow_le_pow_right (by omega) (hle (by norm_num))).trans
        ((hG.derivIdealSheafIterate_pow_le le_rfl le_rfl).trans Nat.lt_two_pow_self.le))
    obtain ⟨q', h1, h2, h3⟩ := monicEqZero_19 hk0Impl hAlgebraMapIdentity_136 (phiInProof_10 o) (phiInProof_9 o) (phiInProof_8 o)
    refine ⟨q', h1, boundedDegree_7 h2 ((hG.add_memInProof (hle (by norm_num)) le_rfl).trans (hle (by norm_num))), ?_⟩
    rw [show (n : FractionRingSubalgebraOpensCarrier g) * frameInr o = (k : FractionRingSubalgebraOpensCarrier g) * ((hLamEqLamSubmodule o : FractionRingSubalgebraOpensCarrier g) * frameInr o) by
      rw [hk]; push_cast; ring]
    exact h3
  have oneLeExpExp : algebraMap ℂ (FractionRingSubalgebraOpensCarrier g) (expInProof_7 M) = frameInProof_32 g M none :=
    IsScalarTower.algebraMap_apply ℂ (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g) _
  let gen : Unit ⊕ ((Frame g M ⊕ (Fin g → CharZeroDerivationRankGermData g M)) ⊕ (Fin (G s) × Fin K)) → FractionRingSubalgebraOpensCarrier g :=
    Sum.elim (fun _ => algebraMap ℂ (FractionRingSubalgebraOpensCarrier g) (expInProof_7 M))
      (Sum.elim (fun o => (n : FractionRingSubalgebraOpensCarrier g) * frameInr o) fun p => (m p.1 p.2 : FractionRingSubalgebraOpensCarrier g) * fr p.1 p.2)
  let wt : Unit ⊕ ((Frame g M ⊕ (Fin g → CharZeroDerivationRankGermData g M)) ⊕ (Fin (G s) × Fin K)) → ℕ :=
    Sum.elim (fun _ => 0) (Sum.elim (Sum.elim (fun _ => arithmeticAbelianHeights_2 g) fun _ => g + 2) fun p => (p.2 : ℕ))
  have hPolynomialMvPolynomial_4 : ∀ l, ∃ q : Polynomial (MvPolynomial (CharZeroDerivationRankGermData g M) ℤ), q.Monic ∧ NatDegreeBoundedDegreeCondition (G^[12] s) q ∧
      q.eval₂ (eval₂Hom (Int.castRingHom (FractionRingSubalgebraOpensCarrier g)) (algebraMapExp M)) (gen l) = 0 := by
    rintro (_ | o | ⟨i, d⟩)
    · have hM : 0 < M := hgood.2.1
      have hN : 8 * M ^ 2 ≠ 0 := by positivity
      refine ⟨Polynomial.X ^ (8 * M ^ 2) - Polynomial.C 1, Polynomial.monic_X_pow_sub_C 1 hN, ⟨?_, fun k => ?_⟩, ?_⟩
      · rw [Polynomial.natDegree_X_pow_sub_C]
        have hMs : M ≤ G^[1] s := (by omega : M ≤ s).trans (hsG 1)
        have h8Impl : 8 ≤ G^[2] s := (by norm_num : 8 ≤ 1000).trans (hG.powBoundInProof_7 s)
        have hMulEqOne_2 : M * M ≤ G^[2] s := hG.mulLeMax hMs hMs
        rw [sq]
        exact (hG.mulLeMax h8Impl hMulEqOne_2).trans (hle (by norm_num))
      · rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C]
        have hC : ∀ c : ℤ, c.natAbs ≤ 1 → Bounded (G^[12] s) (C c : MvPolynomial (CharZeroDerivationRankGermData g M) ℤ) :=
          fun c hc => (boundedDegree_2 _ Unit (G^[12] s) 0 0 0).2.2.2.1 c (hc.trans Nat.one_le_two_pow)
        split_ifs
        · simpa using hC 0 (by norm_num)
        · simpa using hC 1 (by norm_num)
        · simpa using hC (-1) (by norm_num)
        · simpa using hC 0 (by norm_num)
      · have h := (Complex.isPrimitiveRoot_exp (8 * M ^ 2) hN).pow_eq_one
        push_cast at h
        simp [gen, expInProof_7, ← map_pow, h]
    · exact hPolynomialMvPolynomial_3 o
    · exact ⟨q i d, hqm i d, boundedDegree_7 (hqb i d)
        ((hG.powBoundInProof_32 3 hK).trans (hle (by norm_num))), hRootSet i d⟩
  have hGenEqBy_7 : ∀ l, SubalgebraOpensAlgebraMapCondition (wt l) (gen l) := by
    rintro (_ | (f | E') | ⟨i, d⟩)
    · change SubalgebraOpensAlgebraMapCondition 0 (algebraMap ℂ (FractionRingSubalgebraOpensCarrier g) (expInProof_7 M))
      rw [IsScalarTower.algebraMap_apply ℂ (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g)]
      exact algebraMapSubalgebraOpens_3 (algebraMapSubalgebraOpens_2 _)
    · have h := (algebraMapSubalgebraOpens_3 (subalgebraOpens_18 M f)).subalgebraOpens_17 (n : ℤ)
      rw [Int.cast_natCast] at h
      exact h
    · have h := (algebraMapSubalgebraOpens_3 (subalgebraOpens_16 M E')).subalgebraOpens_17 (n : ℤ)
      rw [Int.cast_natCast] at h
      exact h
    · have h := (hPhi i d).subalgebraOpens_17 (m i d : ℤ)
      rw [Int.cast_natCast] at h
      exact h
  have hGenEqBy_5 : ∀ l, gen l ∈ subfieldInProof_36 g M := by
    rintro (_ | o | ⟨i, d⟩)
    · change algebraMap ℂ (FractionRingSubalgebraOpensCarrier g) (expInProof_7 M) ∈ _
      rw [oneLeExpExp]
      exact Subfield.subset_closure ⟨none, rfl⟩
    · exact mul_mem (natCast_mem _ n) (Subfield.subset_closure ⟨some (.inr o), rfl⟩)
    · exact mul_mem (natCast_mem _ _) (hSubfieldIdentity_36 i d)
  have hSubfieldIdentity_31 : ∀ x ∈ subfieldInProof_36 g M, x ∈ subfieldInProof_29 g M := fun x hx =>
    (Subfield.closure_le.mpr (Set.range_subset_iff.mpr fun o =>
      subalgebraSubsetSubfield g M (subalgebraMemMapMem o))) hx
  set A := Algebra.adjoin ℚ (Set.range (Sum.elim (algebraMapExp M) gen))
  have hAevalEqBy_9 : ∀ o, frameInProof_32 g M o ∈ A := by
    rintro (_ | a | o)
    · rw [← oneLeExpExp]
      exact Algebra.subset_adjoin ⟨.inr (.inl ()), rfl⟩
    · exact Algebra.subset_adjoin ⟨.inl a, rfl⟩
    · exact xMemS_4 hn0Impl (Algebra.subset_adjoin ⟨.inr (.inr (.inl o)), rfl⟩)
  have hRA : subalgebraInProof_65 g M ≤ A := Algebra.adjoin_le (Set.range_subset_iff.mpr hAevalEqBy_9)
  have hzAImpl : ∀ i, z i ∈ A := fun i => by
    rw [hSumIdentity_79 i]
    exact Subalgebra.sum_mem _ fun d _ =>
      xMemS_4 (hm0 i d) (Algebra.subset_adjoin ⟨.inr (.inr (.inr (i, d))), rfl⟩)
  have hclosedA : ∀ x ∈ subfieldInProof_36 g M, IsIntegral (subalgebraInProof_65 g M) x → x ∈ A := by
    intro x hx hi
    have h := hspanImpl x hx hi
    clear hx hi
    induction h using Submodule.span_induction with
    | mem x hx' =>
      obtain ⟨i, rfl⟩ := hx'
      exact hzAImpl i
    | zero => exact zero_mem _
    | add _ _ _ _ h1 h2 => exact add_mem h1 h2
    | smul a _ _ h =>
      rw [Subalgebra.smul_def]
      exact mul_mem (hRA a.2) h
  have hSubalgebraEqBy_23 : subalgebraInProof_38 g M ≤ A := by
    intro x hx
    have h := hF g M hgood x (subalgebraSubsetSubfield g M hx)
    have hr : (Set.range fun o => submoduleField_2 g M (.inl o)) = (fractionRingSubalgebraOpens g) '' Set.range (frameInProof_32 g M) := by
      ext t
      constructor
      · rintro ⟨o, rfl⟩
        exact ⟨_, ⟨o, rfl⟩, inlIdentity_46 o⟩
      · rintro ⟨_, ⟨o, rfl⟩, rfl⟩
        exact ⟨o, (inlIdentity_46 o).symm⟩
    rw [hr, ← RingHom.map_field_closure] at h
    obtain ⟨x', hx', hxx⟩ := Subfield.mem_map.mp h
    rw [(fractionRingSubalgebraOpens g).injective hxx] at hx'
    exact hclosedA x hx' (isIntegralInProof_5 (fun a ha => isIntegralInProof_3 (hPowBound_113 ha))
      (isIntegralAdjoin_24 hfin hx))
  have hIsIntegralEqBy_25 : ∀ l, IsIntegral (subalgebraInProof_65 g M) (gen l) := by
    rintro (_ | o | ⟨i, d⟩)
    · change IsIntegral _ (algebraMap ℂ (FractionRingSubalgebraOpensCarrier g) (expInProof_7 M))
      rw [oneLeExpExp]
      exact isIntegralInProof_3 (Algebra.subset_adjoin ⟨none, rfl⟩)
    · exact isIntegralInProof_3 (mul_mem (natCast_mem _ n) (Algebra.subset_adjoin ⟨some (.inr o), rfl⟩))
    · exact (isIntegralInProof_3 (natCast_mem _ _)).mul (hIsIntegralIdentity_44 i d)
  have hAF : ∀ a ∈ A, a ∈ subfieldInProof_36 g M := by
    intro a ha
    induction ha using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨l, rfl⟩ := hx
      rcases l with a | l
      exacts [Subfield.subset_closure ⟨some (.inl a), rfl⟩, hGenEqBy_5 l]
    | algebraMap r =>
      rw [eq_ratCast]
      exact SubfieldClass.ratCast_mem _ r
    | add _ _ _ _ h1 h2 => exact add_mem h1 h2
    | mul _ _ _ _ h1 h2 => exact mul_mem h1 h2
  have hAI : ∀ a ∈ A, IsIntegral (subalgebraInProof_65 g M) a := by
    intro a ha
    induction ha using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨l, rfl⟩ := hx
      rcases l with a | l
      exacts [isIntegralInProof_3 (Algebra.subset_adjoin ⟨some (.inl a), rfl⟩), hIsIntegralEqBy_25 l]
    | algebraMap r => exact isIntegralInProof_3 (Subalgebra.algebraMap_mem _ r)
    | add _ _ _ _ h1 h2 => exact h1.add h2
    | mul _ _ _ _ h1 h2 => exact h1.mul h2
  have hnormal : IsIntegrallyClosed A := by
    rw [isIntegrallyClosed_iff (FractionRing A)]
    intro x hx
    let phi : FractionRing A →+* FractionRingSubalgebraOpensCarrier g :=
      IsFractionRing.lift (g := algebraMap A (FractionRingSubalgebraOpensCarrier g)) Subtype.val_injective
    have hφ : ∀ a : A, phi (algebraMap A (FractionRing A) a) = a := fun a => IsFractionRing.lift_algebraMap _ _
    have hcomp : phi.comp (algebraMap A (FractionRing A)) = algebraMap A (FractionRingSubalgebraOpensCarrier g) := RingHom.ext hφ
    have hxA : IsIntegral A (phi x) := by
      obtain ⟨p, hpmImpl, hp⟩ := hx
      refine ⟨p, hpmImpl, ?_⟩
      have h := congrArg phi hp
      rwa [Polynomial.hom_eval₂, hcomp, map_zero] at h
    have hxF : phi x ∈ subfieldInProof_36 g M := by
      obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := A) x
      rw [map_div₀, hφ, hφ]
      exact div_mem (hAF _ a.2) (hAF _ b.2)
    refine ⟨⟨phi x, hclosedA _ hxF (isIntegralInProof_5 hAI hxA)⟩, phi.injective ?_⟩
    rw [hφ]
  refine ⟨{
    η := Unit ⊕ ((Frame g M ⊕ (Fin g → CharZeroDerivationRankGermData g M)) ⊕ (Fin (G s) × Fin K))
    hSubringIdentity_5 := inferInstance
    hPowBoundIdentity := inferInstance
    wt := wt
    gen := gen
    root := .inl ()
    generalPosition := rfl
    hRootEqZero := rfl
    genInProof_5 := hGenEqBy_7
    hGenMembership := fun l => hSubfieldIdentity_31 _ (hGenEqBy_5 l)
    integral := fun l => (hPolynomialMvPolynomial_4 l).imp fun _ h => ⟨h.1, h.2.2⟩
    hAdjoinBound := hSubalgebraEqBy_23
    normal := hnormal }, ?_⟩
  refine ⟨hs.trans (hsG 12), ⟨τ, hτ, y, hy, hCardinalEqCard.trans (hsG 12), ?_, ?_⟩, ?_, ?_, ?_⟩
  ·
    have hX : 1000 ≤ G^[6] s := (hG.powBoundInProof_7 s).trans (hle (by norm_num))
    have hGK : G s * K ≤ G^[6] s := hG.mulLeMax (i := 5) (hle (i := 1) (j := 5) (by norm_num)) hK
    have h5 : s ≤ G^[6] s := hsG 6
    have ecInProof_2 : G^[6] s * G^[6] s ≤ G^[12] s := (hG.mulLeMax le_rfl le_rfl).trans (hle (by norm_num))
    have hPowEqMulLeMulRight : 5 * G^[6] s ≤ G^[6] s * G^[6] s := Nat.mul_le_mul_right _ (by omega)
    simp only [GenRootAlgebraMapWeightedData.CardCarrier, card_sum, card_prod, card_fin, card_unit] at hUnivEqBy hUnivIdentity_19 cardInProof_137 ⊢
    linarith
  · rintro ((a | (_ | o | ⟨i, d⟩)) | l)
    · exact algOfSize (hAlgOfSizeIdentity_52 (some (.inl a))) (hsG 12)
    · change AlgOfSize _ E.y (ψ (algebraMap ℂ (FractionRingSubalgebraOpensCarrier g) (expInProof_7 M)))
      rw [oneLeExpExp]
      exact algOfSize (hAlgOfSizeIdentity_52 none) (hsG 12)
    · change AlgOfSize _ E.y (ψ ((n : FractionRingSubalgebraOpensCarrier g) * frameInr o))
      rw [map_mul, map_natCast]
      exact algOfSize (algOfSize_60 hG phiInProof_4 E (algOfSize (hAlgOfSizeIdentity_52 (some (.inr o))) (hsG 4)) hnle)
        ((hG.powBoundInProof_32 2 le_rfl).trans (hle (by norm_num)))
    · change AlgOfSize _ E.y (ψ ((m i d : FractionRingSubalgebraOpensCarrier g) * fr i d))
      rw [map_mul, map_natCast]
      exact algOfSize (algOfSize_60 hG phiInProof_4 E (algOfSize (hAlgOfSizeIdentity_62 i d) (hG.bLePow 3 K))
        (hmle i d)) (((hG.powBoundInProof_32 2 (le_refl (G^[3] K))).trans (hG.powBoundInProof_32 5 hK)).trans
          (hle (by norm_num)))
    · exact algOfSize (hsize l) (hsG 12)
  · rintro (_ | (f | E') | ⟨i, d⟩)
    · exact Nat.zero_le _
    · change arithmeticAbelianHeights_2 g ≤ _
      have hg : g ≤ s := by omega
      have h1 : arithmeticAbelianHeights_2 g ≤ (s + 2) * (s + 2) := by
        have := Nat.div_le_self (g * (g + 1)) 2
        simp only [arithmeticAbelianHeights_2]
        nlinarith
      exact h1.trans ((hG.mulLeMax (i := 1) (hG.addBound_4 s) (hG.addBound_4 s)).trans (hle (by norm_num)))
    · change g + 2 ≤ _
      exact (by omega : g + 2 ≤ s + 2).trans ((hG.addBound_4 s).trans (hle (by norm_num : 1 ≤ 12)))
    · exact d.2.le.trans (hK.trans (hle (by norm_num)))
  · intro l
    obtain ⟨q', h1, h2, h3⟩ := hPolynomialMvPolynomial_4 l
    refine ⟨q', h1, h2, RingHom.mem_ker.2 ?_⟩
    rw [aevalEqEval_22]
    exact h3
  · exact ⟨n, hn0Impl, hnle.trans (hle (by norm_num)), fun f => ⟨.inr (.inl (.inl f)), rfl⟩,
      fun E' => ⟨.inr (.inl (.inr E')), rfl⟩⟩

end Arithmetic.AbelianHeights.SizedThetaPresentations
