module
public import P.EffectiveFaltingsCosets.TorsionFrobeniusBounds.MvPolynomialIsHomogeneousCondition6Mono
public import P.EffectiveFaltingsCosets.GenericPointSpecialisation.IsAlgebraic
public import P.EffectiveFaltingsCosets.TorsionFrobeniusBounds.AlgebraicIndependentIff
public import P.EffectiveFaltingsCosets.EffectiveCosetList.AevalNeZero2
public import P.EffectiveFaltingsCosets.GeneratedCotangentCharts.LogBound
public import P.EffectiveFaltingsCosets.TorsionFrobeniusBounds.GPointConditionCondition6Box

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open MvPolynomial Arithmetic.V.EffectiveForm LogForms

namespace GPointConditionCondition_6

private theorem algOfSizeEmptyElim {τ K : Type} [CommRing K] {e : ℕ} {x : K} (y : τ → K)
    (h : Exceptional e fun _ : Unit => x) : AlgOfSize e y x := by
  obtain ⟨p, hp, hb, hz⟩ := h
  refine ⟨rename (fun _ : Unit => (none : Option τ)) p, fun h0 => hp ?_, hb.rename _, ?_⟩
  · exact rename_injective _ (fun a b _ => Subsingleton.elim a b) (by rw [h0, map_zero])
  · rw [aeval_rename]
    exact hz

private theorem exceptionalGtC {τ Ω : Type} [Field Ω] [CharZero Ω] {y : τ → Ω}
    (hy : AlgebraicIndependent ℚ y) {e : ℕ} {x : Ω} (hx : AlgOfSize e y x) (halg : IsAlgebraic ℚ x)
        :
    Exceptional e fun _ : Unit => x := by
  obtain ⟨p, hp, hb, hz⟩ := GeneratedCotangent.EffectiveFormImpl.OptionEquivRightApplyOptionEquivTheory.pNeBoundedDegree hy hx halg
  exact ⟨p, hp, hb, hz⟩

private theorem isAlgebraicAlgebraMap_5 (S : UltrafilterTendstoTendstoCharZero) {Ω : Type} [Field Ω] [CharZero Ω] [Algebra S.E
    Ω] (e : S.E) :
    IsAlgebraic ℚ (algebraMap S.E Ω e) := by
  have : Algebra.IsAlgebraic ℚ S.E := Algebra.IsAlgebraic.trans ℚ S.k S.E
  exact (Algebra.IsAlgebraic.isAlgebraic e).algebraMap
theorem exceptionalGt {G G' : ℕ → ℕ} (hG : ValuationCondition G) (hT : BallEtaleSizedIteratesData G) (logMax_19 : CharZeroCardCondition_2
    G G')
    (submoduleFrame_2 : PointCardCondition G) (hLogBound_47 : PointCondition_3 G) (S : UltrafilterTendstoTendstoCharZero) {g : ℕ} {θ : S.k} (hA : S.PointSupportMatrixCondition_2 g θ)
        {n : ℕ}
    {u : S.G.Point S.E} {y : Fin (S.r + 1) → S.E} {b : Fin (S.r + 1)} (hn : n ≠ 0) (hng : n ≤ g)
        (hnuImpl : n • u = 0)
    (huy : u.SrcCompatAevalIffTgtData y) (hyb : y b = 1) (l : Fin (S.r + 1)) : Exceptional (G' g) fun _ : Unit => y l :=
        by
  classical
  have hS := hA.1
  have hR : SizeCalculus.AlgOfSizeQuotOfSizeCondition G := hT.1.2.1
  have : IsAlgClosed S.E := IsAlgClosure.isAlgClosed S.k
  have : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  have hrgImpl : S.r + 1 ≤ g := by obtain ⟨_, hD, -⟩ := hS; exact hD.2.2.2.1
  have hx : S.ω.AevalCondition b y := ⟨hA.2.1 b, hyb, fun i => huy.aevalIffEval S.homogeneous i⟩
  obtain ⟨m, Ω, _, _, _, _, _, ξ, T, hgm, realInProof_59, hξ, -, hbasis, hsize, hspec, hAevalNeZero_3⟩ :=
    GPointConditionCondition_2.aevalNeZero_6 hG logMax_19 S hS
      (σ := (Empty.elim : Empty → MvPolynomial (Fin (S.r + 1)) S.k))
      (fun i => i.elim) hx (fun i => i.elim) le_rfl
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap S.E Ω).injective
  have hS' : S.GenCardCondition m θ := hS.mono hgm
  have hy : AlgebraicIndependent ℚ fun t : T => ξ t := (S.algebraicIndependentIff _).1 hbasis.1
  have hHbasis_13 : m ≤ G m := (hG.valuationStrictBound_2 m).le
  obtain ⟨P, hP⟩ : ∃ P : S.G.Point Ω, P.SrcCompatAevalIffTgtData ξ :=
    Point.existsPoint (ω := S.ω) S.homogeneous hξ.2.2 ⟨b, hξ.1, by rw [hξ.2.1]; exact one_ne_zero⟩
  have hcardTImpl : T.card ≤ m := (T.card_le_univ.trans (by simp)).trans (hrgImpl.trans hgm)
  obtain ⟨o₁, z, -, hSubmoduleFrameHS, hzs⟩ := submoduleFrame_2 S m θ hS' Ω T (fun t : T => ξ t) 0 (fun _ => P) (fun _ => ξ)
    (fun _ => (n : ℤ)) (by simpa using hcardTImpl)
    hbasis.1 (fun _ => ⟨hP, by simp only [Int.natAbs_natCast]; omega, hsize⟩)
  rw [Fin.sum_univ_one, natCast_zsmul] at hSubmoduleFrameHS
  obtain ⟨o₂, c, hc, hc0, hcs⟩ := S.existsAevalConditionAlgOfSize_3 hR hS' hy hP hP hsize hsize
  rw [sub_self] at hc0
  obtain ⟨e, he⟩ := algebraMapIdentity_190 S hc0 hc.2.1
  have : IsEmpty (∅ : Finset (Fin (S.r + 1))) := ⟨fun t => Finset.notMem_empty _ t.2⟩
  have hAevalIdentity_14 : S.AlgebraicIndependentAlgOfSize_2 (G m) (0 : S.G.Point Ω) o₂ c ∅ := by
    refine ⟨hc, hc0, algebraicIndependent_empty_type, fun l => algOfSizeEmptyElim _ ?_⟩
    refine exceptionalGtC hy (hcs l) ?_
    rw [← he l]
    exact isAlgebraicAlgebraMap_5 S (e l)
  have hLamEqZeroLe : G (G m) ≤ G^[50] m := hG.powLeSize (i := 2) (by norm_num) le_rfl
  have hgen : CharZeroIntermediateFieldCondition (G (G m)) ξ T y := by
    refine renameSubtype hspec hbasis.1 fun H hH hNeInProof => ?_
    have h := hAevalNeZero_3 (rename some H) ((hH.rename _).mono hLamEqZeroLe) (by rw [aeval_rename]; exact hNeInProof)
    rwa [aeval_rename] at h
  obtain ⟨q, hq, hq'⟩ := mvPolynomialGtAeval_2 S hspec (a := X) (P := P) (p := u) (by simpa using hP)
    (by simpa using huy) n
  have hloc : n • u ∈ S.supportMatrix (0 : S.G.Point Ω) := by rw [hnuImpl]; exact pointMemSupportMatrix S
  have hcard : Fintype.card (Fin (S.r + 1)) ≤ G m := by simp only [Fintype.card_fin]; omega
  have h0 := hLogBound_47 S (G m) Ω Ω (0 : S.G.Point Ω) o₂ c ∅ (by omega) hAevalIdentity_14 (Fin (S.r + 1)) ξ T y hcard
    hbasis.1
    hgen (n • P) (n • u) q z hq hq' hSubmoduleFrameHS hzs hloc
  have hnPImpl : n • P = 0 := valueEqZero_211 S h0
  have halg := isAlgebraicInProof_7 S hP hξ hn hnPImpl l
  obtain ⟨t, ht⟩ : ∃ t, algebraMap S.E Ω t = ξ l :=
    RingHom.mem_range.1 (minpoly.mem_range_of_degree_eq_one S.E (ξ l)
    (IsAlgClosed.degree_eq_one_of_irreducible S.E (minpoly.irreducible halg.isIntegral)))
  have hytImpl : y l = t := by
    have h := hspec (X l - C t) (by rw [map_sub, aeval_X, aeval_C, ht, sub_self])
    rwa [map_sub, aeval_X, aeval_C, sub_eq_zero, Algebra.algebraMap_self, RingHom.id_apply] at h
  obtain ⟨p, hp, hpb, hpz⟩ :=
    exceptionalGtC hy (hsize l) (by rw [← ht]; exact isAlgebraicAlgebraMap_5 S t)
  refine ⟨p, hp, hpb.mono ((hG.bLePow 50 m).trans realInProof_59), ?_⟩
  rw [hytImpl]
  apply (algebraMap S.E Ω).injective
  rw [map_zero, ← hpz, ← ht, ← aeval_algebraMap_apply]
  rfl

end GPointConditionCondition_6

open GPointConditionCondition_6 in
theorem gHJ_4 : GPointConditionCondition_6 := by
  intro G G' G'' hJImpl hJ' hT logMax_19 submoduleFrame_2 hLogBound_47 S g θ hA
  have hG' : ValuationCondition G' := hJ'.1
  have : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  obtain ⟨V, hVc, hV⟩ := cardIffExceptional hG' (G' g) S.E
  have h3 : G'^[3] g ≤ G'' g := by
    have h1 : 3 ≤ G'^[99] g :=
      le_trans (by norm_num) ((hG'.powBoundInProof_7 g).trans (hG'.powLeSize (by norm_num) le_rfl))
    exact (hG'.powLeJump_2 h1).trans (by simpa using hJ'.2 g)
  have h1 : G' g ≤ G'' g := (hG'.powLeSize (i := 1) (by norm_num) le_rfl).trans h3
  refine ⟨V, ⟨hVc.trans h3, fun t ht => ((hV t).1 ht).mono h1⟩, ?_⟩
  intro n u y b hn hng hnuImpl huy hyb l
  exact (hV _).2 (exceptionalGt hJImpl.1 hT logMax_19 submoduleFrame_2 hLogBound_47 S hA hn hng hnuImpl huy hyb l)

end Corollaries.LogCotangent
