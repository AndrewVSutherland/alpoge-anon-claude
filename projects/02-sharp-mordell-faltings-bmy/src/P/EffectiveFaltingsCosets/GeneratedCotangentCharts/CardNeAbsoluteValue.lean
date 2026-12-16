module
public import P.EffectiveFaltingsCosets.GeneratedCotangentCharts.EffectiveForm
public import P.EffectiveFaltingsCosets.GeneratedCotangentCharts.IsIntegralGtDet
public import P.EffectiveFaltingsCosets.GeneratedCotangentCharts.AevalIdentity
public import P.EffectiveFaltingsCosets.GeneratedCotangentCharts.AevalSpecialise
public import P.EffectiveFaltingsCosets.GeneratedCotangentHeights.AevalNeZero
import P.EffectiveFaltingsCosets.GeneratedCotangentCharts.MatrixLePow
import P.EffectiveFaltingsCosets.EffectiveSpecialisation.LogNonneg
import P.EffectiveFaltingsCosets.GeneratedCotangentCharts.ModelConditionNorm

@[expose] public section

noncomputable section
namespace Corollaries.GeneratedCotangent
open NumberField Height Module MvPolynomial

namespace EffectiveFormImpl
open Arithmetic.V.EffectiveForm OptionEquivRightApplyOptionEquivTheory

variable {r : ℕ} {B : Finset (Fin (r + 1))}

open Classical in
theorem cardNeAbsoluteValue {G : ℕ → ℕ} (hG : ValuationCondition G) (hframesInProof : SizeCalculus.ModelCondition G) {g : ℕ} {k : Type}
    [Field k] [NumberField k] {θ : k} {ι : Type} [Fintype ι] {ρ : ι → MvPolynomial (Fin (r + 1)) k}
    {deg : ι → ℕ} (hρ : ∀ i, (ρ i).IsHomogeneous (deg i)) (ω : MvPolynomialHomogeneousIsData_2 ρ)
    (hdata : IntermediateFieldAdjoinCondition_2 g θ ρ ω) {qs : MvPolynomial (Option (Fin (r + 1))) ℤ} {e : ℕ}
    (hs : (specialise θ qs).IsHomogeneous e) {F : Type} [Field F] [Algebra k F]
    {z : Fin (r + 1) → F} (heightLeFinrank : aeval z (specialise θ qs) ≠ 0) {o : Fin (r + 1)}
    (hB : ∀ b, b ∈ B ↔ z b ≠ 0)
    {μ : MvPolynomial Unit ℤ} {m₀ : ℕ} (hm₀ : G g ≤ m₀) (IsDomainHenselianLocalRingCondition : NumberFieldMvPolynomialRelationsData G θ ρ μ qs e z o B m₀)
    (oneLeExpExp : Field.FamAlgOfSizeCondition G) :
    ∃ (N : ℕ) (𝒢 : Finset IsDomainHenselianLocalRingCondition.Z.K) (S : Finset k) (R : ℕ), 0 < N ∧ N ≤ G^[8] IsDomainHenselianLocalRingCondition.m ∧
      R ≤ G^[11] IsDomainHenselianLocalRingCondition.m ∧ S.card ≤ G^[11] IsDomainHenselianLocalRingCondition.m ∧
      (∀ c ∈ S, ∃ p : MvPolynomial Unit ℤ,
        p ≠ 0 ∧ Bounded (G^[11] IsDomainHenselianLocalRingCondition.m) p ∧ aeval (fun _ => c) p = 0) ∧
      Field.FormsNcardCondition (G^[11] IsDomainHenselianLocalRingCondition.m) (fun t : IsDomainHenselianLocalRingCondition.T => IsDomainHenselianLocalRingCondition.w t) 𝒢 ∧
      ∀ φ : Arithmetic.V.PointImpl IsDomainHenselianLocalRingCondition.Z.K F, IsDomainHenselianLocalRingCondition.Z.PrimeDepCondition_6 𝒢 z φ →
      (∀ i, IsDomainHenselianLocalRingCondition.w i ∈ φ.A ∧ φ.val (IsDomainHenselianLocalRingCondition.w i) = algebraMapAeval θ qs e z o i) →
        (fun I => φ.val (IsDomainHenselianLocalRingCondition.Z.adjugateEqPerm (effectiveForm_5 IsDomainHenselianLocalRingCondition.Z ω) I)) ≠ 0 ∧
        ∀ (v : AbsoluteValue F ℝ) (b : Fin (r + 1)), (∀ b', v (z b') ≤ v (z b)) →
          (e : ℝ) * Real.log (⨆ l, v (z l / z o)) +
              N * Real.log (⨆ I, v (φ.val (IsDomainHenselianLocalRingCondition.Z.adjugateEqPerm (effectiveForm_5 IsDomainHenselianLocalRingCondition.Z ω) I))) -
              Real.log (v (aeval (fun l => z l / z o) (specialise θ qs))) ≤
            N * Real.log (univImageEffectiveForm IsDomainHenselianLocalRingCondition.Z ω (aeval IsDomainHenselianLocalRingCondition.Z.ξ (specialise θ qs)) e φ v b) +
              Real.log ((if IsNonarchimedean v then 1 else (R : ℝ)) *
                max 1 (⨆ c : S, v (algebraMap k F c))) := by
  have hgm : g < IsDomainHenselianLocalRingCondition.m := (hG.valuationStrictBound_2 g).trans_le (hm₀.trans IsDomainHenselianLocalRingCondition.powBoundInProof_64)
  have hr : r + 1 ≤ IsDomainHenselianLocalRingCondition.m := hdata.addLeG.trans hgm.le
  have hLe_66 : ω.g ≤ IsDomainHenselianLocalRingCondition.m := hdata.gBound.trans hgm.le
  have hθ := hdata.intermediateFieldEqTop
  have hc := hdata.arithmeticIdentity
  have hg : g ≤ G IsDomainHenselianLocalRingCondition.m := hgm.le.trans (hG.valuationStrictBound_2 _).le
  set t := aeval IsDomainHenselianLocalRingCondition.Z.ξ (specialise θ qs) with ht
  set W := effectiveForm_5 IsDomainHenselianLocalRingCondition.Z ω with hW
  set N := G^[6] IsDomainHenselianLocalRingCondition.m with hN
  obtain ⟨I₀, hI₀⟩ : ∃ I, IsDomainHenselianLocalRingCondition.Z.adjugateEqPerm W I ≠ 0 :=
    aevalNeZero_2 W (degAeval k r ι ρ deg hρ ω IsDomainHenselianLocalRingCondition.Z IsDomainHenselianLocalRingCondition.eqns).2.1
  have hMatrixGt : ∀ (b : Fin (r + 1)) I, IsDomainHenselianLocalRingCondition.Z.adjugateEqPerm W I ∈ IsDomainHenselianLocalRingCondition.Z.univImage_3 W t e b := fun b I =>
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ I))
  let quot : B → IsDomainHenselianLocalRingCondition.Z.K → (Fin IsDomainHenselianLocalRingCondition.Z.n → Fin ω.g) → IsDomainHenselianLocalRingCondition.Z.K := fun b f₀ I =>
    (IsDomainHenselianLocalRingCondition.Z.adjugateEqPerm W I / f₀) ^ N / IsDomainHenselianLocalRingCondition.w (EffectiveFormCarrier.isClosedImmersionEqRange b)
  have hquot : ∀ (b : B) (f₀ : IsDomainHenselianLocalRingCondition.Z.univImage_3 W t e b) (I : Fin IsDomainHenselianLocalRingCondition.Z.n → Fin ω.g),
      ∃ S : Finset IsDomainHenselianLocalRingCondition.Z.K, f₀.1 ≠ 0 →
      Field.FormsNcardCondition (G^[8] IsDomainHenselianLocalRingCondition.m) IsDomainHenselianLocalRingCondition.indepInProof_4.y S ∧ (∀ a ∈ S, a ∈ gen IsDomainHenselianLocalRingCondition.mvPolynomialInProof_320) ∧
      ∀ (F' : Type) [Field F'] (p : Arithmetic.V.PointImpl IsDomainHenselianLocalRingCondition.Z.K F'), (∀ a ∈ S, a ∈ p.A) →
        (∀ i, IsDomainHenselianLocalRingCondition.aevalSpecialise ω b f₀.1 i ∈ p.A) → quot b f₀.1 I ∈ p.A →
        ∀ (w : AbsoluteValue F' ℝ) (μ' : ℝ), 1 ≤ μ' → (∀ a ∈ S, w (p.val a) ≤ μ') →
        (∀ i, w (p.val (IsDomainHenselianLocalRingCondition.aevalSpecialise ω b f₀.1 i)) ≤ 1) →
        w (p.val (quot b f₀.1 I)) ≤ G^[8] IsDomainHenselianLocalRingCondition.m * μ' ∧
          (IsNonarchimedean w → w (p.val (quot b f₀.1 I)) ≤ μ') := by
    intro b f₀ I
    by_cases h0 : f₀.1 = 0
    · exact ⟨∅, fun h => absurd h0 h⟩
    · have hAlgebraMapEqMulLeMul : G^[5] IsDomainHenselianLocalRingCondition.m ≤ G^[7] IsDomainHenselianLocalRingCondition.m := hG.powLeSize (by norm_num) le_rfl
      obtain ⟨S, hS⟩ := oneLeExpExp IsDomainHenselianLocalRingCondition.indepInProof_4 (G^[7] IsDomainHenselianLocalRingCondition.m) Unit _ IsDomainHenselianLocalRingCondition.mvPolynomialInProof_320 (IsDomainHenselianLocalRingCondition.aevalSpecialise ω b f₀.1)
        (quot b f₀.1 I) (famInProof_29 hAlgebraMapEqMulLeMul (IsDomainHenselianLocalRingCondition.indepFam hG hr))
        (famInProof_29 hAlgebraMapEqMulLeMul (IsDomainHenselianLocalRingCondition.indepLePow hG hframesInProof hr hg hLe_66 hc hs heightLeFinrank hB b f₀.2 h0).1)
        (IsDomainHenselianLocalRingCondition.algOfSizeIndep_2 hG hframesInProof hr hg hc hs heightLeFinrank hB b f₀.2 h0 I)
        (IsDomainHenselianLocalRingCondition.isIntegralAdjoin_32 hG hframesInProof hr hθ hρ hg hLe_66 hc hs heightLeFinrank hB b f₀.2 h0 I)
      exact ⟨S, fun _ => hS⟩
  choose valueEqZero_23 hquotInProof_4 using hquot
  have hpullImpl : ∀ a : IsDomainHenselianLocalRingCondition.Z.K, ∃ c : k, a ∈ gen IsDomainHenselianLocalRingCondition.mvPolynomialInProof_320 → algebraMap k IsDomainHenselianLocalRingCondition.Z.K c = a :=
    fun a => by
      by_cases ha : a ∈ gen IsDomainHenselianLocalRingCondition.mvPolynomialInProof_320
      · obtain ⟨c, hc⟩ := IsDomainHenselianLocalRingCondition.algebraMapIdentity_19 ha
        exact ⟨c, fun _ => hc⟩
      · exact ⟨0, fun h => absurd h ha⟩
  choose pull hpullImpl using hpullImpl
  let nonzero : ∀ b : B, Finset (IsDomainHenselianLocalRingCondition.Z.univImage_3 W t e b) := fun b =>
    Finset.univ.filter fun f₀ => f₀.1 ≠ 0
  let S : Finset k := Finset.univ.biUnion fun b : B => (nonzero b).biUnion fun f₀ =>
    Finset.univ.biUnion fun I => (valueEqZero_23 b f₀ I).image pull
  let 𝒢 : Finset IsDomainHenselianLocalRingCondition.Z.K := insert (IsDomainHenselianLocalRingCondition.Z.adjugateEqPerm W I₀)⁻¹ (Finset.univ.biUnion fun b : B =>
    IsDomainHenselianLocalRingCondition.Z.univImage_3 W t e b ∪ (nonzero b).biUnion fun f₀ =>
      (IsDomainHenselianLocalRingCondition.Z.univImage_3 W t e b).image (· / f₀.1) ∪ Finset.univ.image fun I => quot b f₀.1 I)
  have hMemInsertSelfIdentity_6 : (IsDomainHenselianLocalRingCondition.Z.adjugateEqPerm W I₀)⁻¹ ∈ 𝒢 := Finset.mem_insert_self _ _
  have hUnivImage : ∀ (b : B) {f}, f ∈ IsDomainHenselianLocalRingCondition.Z.univImage_3 W t e b → f ∈ 𝒢 := fun b f hf =>
    Finset.mem_insert_of_mem
      (Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ _, Finset.mem_union_left _ hf⟩)
  have hUnivImage_2 : ∀ (b : B) (f₀ : IsDomainHenselianLocalRingCondition.Z.univImage_3 W t e b) {f}, f₀.1 ≠ 0 →
      f ∈ IsDomainHenselianLocalRingCondition.Z.univImage_3 W t e b → f / f₀.1 ∈ 𝒢 :=
    fun b f₀ f h0 hf => Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ _,
      Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨f₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩,
          Finset.mem_union_left _ (Finset.mem_image_of_mem _ hf)⟩)⟩)
  have hQuotIdentity_4 : ∀ (b : B) (f₀ : IsDomainHenselianLocalRingCondition.Z.univImage_3 W t e b) (I), f₀.1 ≠ 0 → quot b f₀.1 I ∈ 𝒢 :=
    fun b f₀ I h0 => Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ _,
      Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨f₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩,
          Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ I))⟩)⟩)
  have hI : Fintype.card (Fin IsDomainHenselianLocalRingCondition.Z.n → Fin ω.g) ≤ G IsDomainHenselianLocalRingCondition.m := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    exact hG.derivIdealSheafIterate_pow_le (i := 0) hLe_66 ((Nat.le_succ_of_le IsDomainHenselianLocalRingCondition.addBound_6).trans hr)
  have hCardIdentity_181 : ∀ b : B, (nonzero b).card ≤ G^[3] IsDomainHenselianLocalRingCondition.m := fun b =>
    (Finset.card_filter_le _ _).trans (by
      rw [Finset.card_univ, Fintype.card_coe]
      exact IsDomainHenselianLocalRingCondition.cardLePow_56 hG hr hLe_66 t b)
  have hMatrixBound_2 : (Finset.univ : Finset B).card ≤ IsDomainHenselianLocalRingCondition.m := by
    rw [Finset.card_univ, Fintype.card_coe]
    exact (Finset.card_le_univ B).trans (by simpa using hr)
  refine ⟨N, 𝒢, S, G^[8] IsDomainHenselianLocalRingCondition.m, lt_of_lt_of_le (by omega) (hG.bLePow 6 _),
    hG.powLeSize (by norm_num) le_rfl, hG.powLeSize (by norm_num) le_rfl, ?_, ?_, ?_, ?_⟩
  · have hCardIdentity_168 : ∀ b f₀ I, f₀ ∈ nonzero b → (valueEqZero_23 b f₀ I).card ≤ G^[8] IsDomainHenselianLocalRingCondition.m :=
      fun b f₀ I h => (hquotInProof_4 b f₀ I (Finset.mem_filter.mp h).2).1.1
    have h9Impl : G IsDomainHenselianLocalRingCondition.m * G^[8] IsDomainHenselianLocalRingCondition.m ≤ G^[9] IsDomainHenselianLocalRingCondition.m :=
      hG.mulLeMax (hG.powLeSize (i := 1) (by norm_num) le_rfl) le_rfl
    have h10Impl : G^[3] IsDomainHenselianLocalRingCondition.m * (G IsDomainHenselianLocalRingCondition.m * G^[8] IsDomainHenselianLocalRingCondition.m) ≤ G^[10] IsDomainHenselianLocalRingCondition.m :=
      hG.mulLeMax (hG.powLeSize (by norm_num) le_rfl) h9Impl
    have h11Impl : IsDomainHenselianLocalRingCondition.m * (G^[3] IsDomainHenselianLocalRingCondition.m * (G IsDomainHenselianLocalRingCondition.m * G^[8] IsDomainHenselianLocalRingCondition.m)) ≤ G^[11] IsDomainHenselianLocalRingCondition.m :=
      hG.mulLeMax (hG.bLePow 10 _) h10Impl
    refine (Finset.card_biUnion_le_card_mul _ _ _ fun b _ => ?_).trans
      ((Nat.mul_le_mul hMatrixBound_2 le_rfl).trans h11Impl)
    refine (Finset.card_biUnion_le_card_mul _ _ _ fun f₀ hf₀ => ?_).trans
      (Nat.mul_le_mul (hCardIdentity_181 b) le_rfl)
    refine (Finset.card_biUnion_le_card_mul _ _ _ fun I _ =>
      Finset.card_image_le.trans (hCardIdentity_168 b f₀ I hf₀)).trans (Nat.mul_le_mul ?_ le_rfl)
    simpa using hI
  · intro c hc'
    simp only [S, nonzero, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_filter] at hc'
    obtain ⟨b, f₀, hf₀, I, a, ha, rfl⟩ := hc'
    obtain ⟨valuationCondition_94, hgen, -⟩ := hquotInProof_4 b f₀ I hf₀
    have hac := hpullImpl a (hgen a ha)
    have halg : IsAlgebraic ℚ a :=
      hac ▸ (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (pull a)).algebraMap
    obtain ⟨p, hp0, hpb, hpa⟩ := pNeBoundedDegree IsDomainHenselianLocalRingCondition.indep (valuationCondition_94.2 a ha) halg
    refine ⟨p, hp0, Bounded.mono (hG.powLeSize (by norm_num) le_rfl) hpb,
      (algebraMap k IsDomainHenselianLocalRingCondition.Z.K).injective ?_⟩
    rw [map_zero, ← hpa]
    conv_rhs => rw [← hac]
    rw [← MvPolynomial.aeval_algebraMap_apply]
    rfl
  · have hsize := fun (b : B) {f} (hf : f ∈ IsDomainHenselianLocalRingCondition.Z.univImage_3 W t e b) =>
      IsDomainHenselianLocalRingCondition.algOfSizeIndep hG hframesInProof hr hg hc hs heightLeFinrank hB b hf
    have depCondition_6 : 1 ≤ G^[4] IsDomainHenselianLocalRingCondition.m := le_trans (by omega) (hr.trans (hG.bLePow 4 _))
    refine ⟨?_, fun y hy => ?_⟩
    · have h4 : G^[3] IsDomainHenselianLocalRingCondition.m + G IsDomainHenselianLocalRingCondition.m ≤ G^[4] IsDomainHenselianLocalRingCondition.m :=
        hG.add_memInProof le_rfl (hG.powLeSize (i := 1) (by norm_num) le_rfl)
      have h5 : G^[3] IsDomainHenselianLocalRingCondition.m * G^[4] IsDomainHenselianLocalRingCondition.m ≤ G^[5] IsDomainHenselianLocalRingCondition.m :=
        hG.mulLeMax (hG.powLeSize (by norm_num) le_rfl) le_rfl
      have h6Impl : G^[3] IsDomainHenselianLocalRingCondition.m + G^[3] IsDomainHenselianLocalRingCondition.m * G^[4] IsDomainHenselianLocalRingCondition.m ≤ G^[6] IsDomainHenselianLocalRingCondition.m :=
        hG.add_memInProof (hG.powLeSize (by norm_num) le_rfl) h5
      have h7 : IsDomainHenselianLocalRingCondition.m * G^[6] IsDomainHenselianLocalRingCondition.m ≤ G^[7] IsDomainHenselianLocalRingCondition.m := hG.mulLeMax (hG.bLePow 6 _) le_rfl
      have h8Impl : G^[7] IsDomainHenselianLocalRingCondition.m + 1 ≤ G^[11] IsDomainHenselianLocalRingCondition.m :=
        (Nat.add_le_add_right (hG.powLeSize (i := 7) (j := 10) (by norm_num) le_rfl) 1).trans
          ((hG.valuationStrictBound_2 _).trans_le (by rw [← Function.iterate_succ_apply' G 10 IsDomainHenselianLocalRingCondition.m]))
      refine (Finset.card_insert_le _ _).trans (le_trans (Nat.add_le_add_right ?_ 1) h8Impl)
      refine (Finset.card_biUnion_le_card_mul _ _ _ fun b _ => ?_).trans
        ((Nat.mul_le_mul hMatrixBound_2 le_rfl).trans h7)
      refine (Finset.card_union_le _ _).trans
        (le_trans (Nat.add_le_add (IsDomainHenselianLocalRingCondition.cardLePow_56 hG hr hLe_66 t b) ?_) h6Impl)
      refine (Finset.card_biUnion_le_card_mul _ _ _ fun f₀ _ => ?_).trans
        (Nat.mul_le_mul (hCardIdentity_181 b) le_rfl)
      refine (Finset.card_union_le _ _).trans (le_trans (Nat.add_le_add
        (Finset.card_image_le.trans (IsDomainHenselianLocalRingCondition.cardLePow_56 hG hr hLe_66 t b))
        (Finset.card_image_le.trans ?_)) h4)
      simpa using hI
    · simp only [𝒢, nonzero, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_union,
        Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter] at hy
      rcases hy with rfl | ⟨b, hy | ⟨f₀, rEqZero, ⟨f, hf, rfl⟩ | ⟨I, rfl⟩⟩⟩
      · have h := hsize ⟨o, (hB o).mpr IsDomainHenselianLocalRingCondition.valueNeZero_209⟩ (hMatrixGt o I₀)
        exact AlgOfSize.mono (hG.powLeSize (i := 5) (by norm_num) le_rfl)
          (hframesInProof.algOfSizeNatAbs.fderivIdentity h)
      · exact AlgOfSize.mono (hG.powLeSize (by norm_num) le_rfl) (hsize b hy)
      · exact AlgOfSize.mono (hG.powLeSize (i := 5) (by norm_num) le_rfl)
          (algOfSizeAeval_2 hframesInProof _ depCondition_6 (hsize b hf) (hsize b f₀.2) rEqZero)
      · exact AlgOfSize.mono (hG.powLeSize (by norm_num) le_rfl)
          (IsDomainHenselianLocalRingCondition.algOfSizeIndep_2 hG hframesInProof hr hg hc hs heightLeFinrank hB b f₀.2 rEqZero I)
  · intro φ isIntegralInProof_181 hPowIdentity_44
    have hQuot_13 := IsAlgClosedCharZeroCondition_2.PrimeDepCondition_6.eqOrNeInvZeroEq _ isIntegralInProof_181
      (hUnivImage ⟨o, (hB o).mpr IsDomainHenselianLocalRingCondition.valueNeZero_209⟩ (hMatrixGt o I₀)) hMemInsertSelfIdentity_6 hI₀
    refine ⟨fun h => hQuot_13.1 (congrFun h I₀), fun v b hb => ?_⟩
    have hPosIdentity_16 : 0 < v (z o) := v.pos IsDomainHenselianLocalRingCondition.valueNeZero_209
    have hzb : z b ≠ 0 := fun h => by
      have h1 := hb o
      rw [h, map_zero] at h1
      exact absurd h1 (not_le.mpr hPosIdentity_16)
    let addBound_13 : B := ⟨b, (hB b).mpr hzb⟩
    obtain ⟨f₀, hf₀, hmax⟩ :=
      Finset.exists_max_image (IsDomainHenselianLocalRingCondition.Z.univImage_3 W t e b) (fun f => v (φ.val f)) ⟨_, hMatrixGt b I₀⟩
    obtain ⟨I₁, -, hIsMaximalEqIdeal_2⟩ := Finset.exists_max_image Finset.univ
      (fun I => v (φ.val (IsDomainHenselianLocalRingCondition.Z.adjugateEqPerm W I))) ⟨I₀, Finset.mem_univ _⟩
    have hPosDefEqSelfOfNhds : 0 < v (φ.val (IsDomainHenselianLocalRingCondition.Z.adjugateEqPerm W I₀)) := v.pos hQuot_13.1
    have hY : 0 < v (φ.val f₀) := hPosDefEqSelfOfNhds.trans_le (hmax _ (hMatrixGt b I₀))
    have hX : 0 < v (φ.val (IsDomainHenselianLocalRingCondition.Z.adjugateEqPerm W I₁)) := hPosDefEqSelfOfNhds.trans_le (hIsMaximalEqIdeal_2 _ (Finset.mem_univ _))
    have rEqZero : f₀ ≠ 0 := fun h => by
      rw [h, Arithmetic.V.PointImpl.valueEqZero_2, map_zero] at hY
      exact lt_irrefl _ hY
    obtain ⟨-, hgen, hbound⟩ := hquotInProof_4 addBound_13 ⟨f₀, hf₀⟩ I₁ rEqZero
    have hSA : ∀ a ∈ valueEqZero_23 addBound_13 ⟨f₀, hf₀⟩ I₁, a ∈ φ.A ∧ φ.val a = algebraMap k F (pull a) :=
      fun a ha => by
        have h := isIntegralInProof_181.2.2.2 (pull a)
        rw [hpullImpl a (hgen a ha)] at h
        exact h
    have hmemS : ∀ a ∈ valueEqZero_23 addBound_13 ⟨f₀, hf₀⟩ I₁, pull a ∈ S := fun a ha =>
      Finset.mem_biUnion.mpr ⟨addBound_13, Finset.mem_univ _, Finset.mem_biUnion.mpr ⟨⟨f₀, hf₀⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rEqZero⟩,
        Finset.mem_biUnion.mpr ⟨I₁, Finset.mem_univ _, Finset.mem_image_of_mem _ ha⟩⟩⟩
    have hζ : ∀ l, v (z l / z o) ≤ v (z b / z o) := fun l => by
      rw [map_div₀, map_div₀]
      exact div_le_div_of_nonneg_right (hb l) hPosIdentity_16.le
    have hValueNonneg_2 : 0 < v (z b / z o) := v.pos (div_ne_zero hzb IsDomainHenselianLocalRingCondition.valueNeZero_209)
    have hbdImpl := hbound F φ (fun a ha => (hSA a ha).1) (fun i => ?_)
      (isIntegralInProof_181.2.1 _ (hQuotIdentity_4 addBound_13 ⟨f₀, hf₀⟩ I₁ rEqZero)) v (max 1 (⨆ c : S, v (algebraMap k F c)))
      (le_max_left _ _) (fun a ha => ?_) (fun i => ?_)
    rotate_left
    · rcases i with l | ⟨f, hf⟩
      · exact (hPowIdentity_44 _).1
      · exact isIntegralInProof_181.2.1 _ (hUnivImage_2 addBound_13 ⟨f₀, hf₀⟩ rEqZero hf)
    · rw [(hSA a ha).2]
      exact le_max_of_le_right (le_ciSup (f := fun c : S => v (algebraMap k F c))
        (Finite.bddAbove_range _) (⟨pull a, hmemS a ha⟩ : S))
    · rcases i with l | ⟨f, hf⟩
      · change v (φ.val (IsDomainHenselianLocalRingCondition.w (EffectiveFormCarrier.adjoinRootMaximalIdeal l addBound_13))) ≤ 1
        rw [(hPowIdentity_44 _).2]
        change v ((z l / z o) / (z b / z o)) ≤ 1
        rw [map_div₀]
        exact div_le_one_of_le₀ (hζ l) hValueNonneg_2.le
      · change v (φ.val (f / f₀)) ≤ 1
        have h1 : φ.val (f / f₀ * f₀) = φ.val (f / f₀) * φ.val f₀ :=
          φ.algebraMapInProof_2 (isIntegralInProof_181.2.1 _ (hUnivImage_2 addBound_13 ⟨f₀, hf₀⟩ rEqZero hf)) (isIntegralInProof_181.2.1 _ (hUnivImage addBound_13 hf₀))
        rw [div_mul_cancel₀ _ rEqZero] at h1
        have h2 : v (φ.val f) ≤ v (φ.val f₀) := hmax f hf
        rw [h1, map_mul] at h2
        exact (mul_le_iff_le_one_left hY).mp h2
    have hQuot_2 : ⨆ l, v (z l / z o) = v (z b / z o) :=
      le_antisymm (ciSup_le hζ)
        (le_ciSup (f := fun l => v (z l / z o)) (Finite.bddAbove_range _) b)
    have : Nonempty (Fin IsDomainHenselianLocalRingCondition.Z.n → Fin ω.g) := ⟨I₀⟩
    have hQuot_12 : ⨆ I, v (φ.val (IsDomainHenselianLocalRingCondition.Z.adjugateEqPerm W I)) = v (φ.val (IsDomainHenselianLocalRingCondition.Z.adjugateEqPerm W I₁)) :=
      le_antisymm (ciSup_le fun I => hIsMaximalEqIdeal_2 I (Finset.mem_univ _))
        (le_ciSup (f := fun I => v (φ.val (IsDomainHenselianLocalRingCondition.Z.adjugateEqPerm W I))) (Finite.bddAbove_range _) I₁)
    have hSphereMembership : univImageEffectiveForm IsDomainHenselianLocalRingCondition.Z ω t e φ v b = v (φ.val f₀) := by
      have : Nonempty (IsDomainHenselianLocalRingCondition.Z.univImage_3 W t e b) := ⟨⟨f₀, hf₀⟩⟩
      exact le_antisymm (ciSup_le fun f => hmax f f.2)
        (le_ciSup (f := fun f : IsDomainHenselianLocalRingCondition.Z.univImage_3 W t e b => v (φ.val f)) (Finite.bddAbove_range _)
          ⟨f₀, hf₀⟩)
    have hs0 := IsDomainHenselianLocalRingCondition.valueNeZero_184 hs heightLeFinrank hB addBound_13
    have hσ : 0 < v (aeval (fun l => z l / z o) (specialise θ qs)) :=
      v.pos (IsDomainHenselianLocalRingCondition.aevalNeZero_29 hs heightLeFinrank)
    have hxK : quot addBound_13 f₀ I₁ * IsDomainHenselianLocalRingCondition.w (EffectiveFormCarrier.isClosedImmersionEqRange addBound_13) * f₀ ^ N = IsDomainHenselianLocalRingCondition.Z.adjugateEqPerm W I₁ ^ N := by
      simp only [quot]
      field_simp
      rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero _ rEqZero)]
    have hmxImpl := isIntegralInProof_181.2.1 _ (hQuotIdentity_4 addBound_13 ⟨f₀, hf₀⟩ I₁ rEqZero)
    have hAddBoundIdentity_10 := isIntegralInProof_181.2.1 _ (hUnivImage addBound_13 hf₀)
    have hmI := isIntegralInProof_181.2.1 _ (hUnivImage addBound_13 (hMatrixGt b I₁))
    have hsvImpl := hPowIdentity_44 (EffectiveFormCarrier.isClosedImmersionEqRange addBound_13)
    have hRangeIdentity_7 : φ.val (quot addBound_13 f₀ I₁) * φ.val (IsDomainHenselianLocalRingCondition.w (EffectiveFormCarrier.isClosedImmersionEqRange addBound_13)) * φ.val f₀ ^ N =
        φ.val (IsDomainHenselianLocalRingCondition.Z.adjugateEqPerm W I₁) ^ N := by
      rw [← φ.valuationEqUnder hAddBoundIdentity_10, ← φ.algebraMapInProof_2 hmxImpl hsvImpl.1,
        ← φ.algebraMapInProof_2 (φ.A.mul_mem hmxImpl hsvImpl.1) (pow_mem hAddBoundIdentity_10 N), hxK, φ.valuationEqUnder hmI]
    have hZetaDistinct : algebraMapAeval (B := B) θ qs e z o (EffectiveFormCarrier.isClosedImmersionEqRange addBound_13) =
        aeval (fun l => z l / z o) (specialise θ qs) / (z b / z o) ^ e := rfl
    rw [hsvImpl.2, hZetaDistinct] at hRangeIdentity_7
    have hrel := congrArg v hRangeIdentity_7
    simp only [map_mul] at hrel
    rw [map_div₀ v (aeval (fun l => z l / z o) (specialise θ qs)) ((z b / z o) ^ e)] at hrel
    simp only [map_pow] at hrel
    have hQ : v (φ.val (quot addBound_13 f₀ I₁)) ≤ (if IsNonarchimedean v then 1 else (G^[8] IsDomainHenselianLocalRingCondition.m : ℝ)) *
        max 1 (⨆ c : S, v (algebraMap k F c)) := by
      split_ifs with hna
      · rw [one_mul]
        exact hbdImpl.2 hna
      · exact hbdImpl.1
    rw [hQuot_2, hQuot_12, hSphereMembership]
    exact logBound_361 hX hY hσ hValueNonneg_2 hrel hQ

end EffectiveFormImpl

end Corollaries.GeneratedCotangent
