module
public import P.DiophantineApplications.LocalHeightEstimates.ArithmeticFrameCondition
public import P.DiophantineApplications.LocalHeightEstimates.LiftConditionCondition
import P.DiophantineApplications.LocalHeightEstimates.Hcover
import P.DiophantineApplications.LocalHeightEstimates.MinLeMaxHcases
import P.DiophantineApplications.LocalHeightEstimates.CorollariesCurves

@[expose] public section

noncomputable section
namespace Corollaries.Curves
open NumberField Module Polynomial IntermediateField Arithmetic.V Arithmetic.V.EffectiveForm AbcStatement Corollaries.ModelValuationSubringFieldAdjoinData Finset
  Corollaries.Curves.EncardOneLeTwoPowTheory

private theorem addLeSubmodule_4 {T₀ T a coreInProof_2 C Hc ℓ κ H₀ H E submoduleInProof_23 SubmoduleParSubalgebraMatrixBindData kkImpl : ℝ}
    (hT₀ : 1 ≤ T₀) (hTT : T₀ ≤ T) (ha : a ≤ T₀) (hCoreNonneg : 0 ≤ coreInProof_2) (hMc : coreInProof_2 ≤ T₀) (hC0Impl : 0 ≤ C)
    (hC : C ≤ 2 * T₀ ^ 2) (hHcNonneg : 0 ≤ Hc) (hHc : Hc ≤ 4 * T₀ ^ 2 * (1 + H)) (hValueNonneg_25 : 0 ≤ ℓ) (hℓ : ℓ ≤ T)
    (hκ : κ ≤ 8 * T₀ ^ 4) (memSpanPair : 0 ≤ H₀) (hH : 0 ≤ H) (hE : 0 ≤ E) (hk : 1 ≤ kkImpl)
    (hAddLeL : 1000 * T₀ ^ 10 ≤ submoduleInProof_23) (hPowBound_81 : 1000 * T ^ 10 ≤ SubmoduleParSubalgebraMatrixBindData) :
    a * (1 + H₀ + (E + coreInProof_2 * (C * Hc / kkImpl + 2 * ℓ))) ≤ submoduleInProof_23 * (1 + H₀ + E + H / kkImpl) + SubmoduleParSubalgebraMatrixBindData ∧
      κ * (E + (C * Hc / kkImpl + 2 * ℓ)) ≤ submoduleInProof_23 * (E + H / kkImpl) + SubmoduleParSubalgebraMatrixBindData := by
  have hk0Impl : 0 < kkImpl := by linarith
  have hh' : 0 ≤ H / kkImpl := div_nonneg hH hk0Impl.le
  have hPowEqOneLePow_4 : 1 / kkImpl ≤ 1 := by rw [div_le_one hk0Impl]; exact hk
  have hMemUnionLeft_5 : 0 ≤ 1 / kkImpl := by positivity
  have hT0Impl : 0 ≤ T₀ := by linarith
  have hCLeH_2 : C * Hc ≤ 8 * T₀ ^ 4 * (1 + H) := by
    calc C * Hc ≤ (2 * T₀ ^ 2) * (4 * T₀ ^ 2 * (1 + H)) := mul_le_mul hC hHc hHcNonneg (by positivity)
      _ = 8 * T₀ ^ 4 * (1 + H) := by ring
  have hClosedBallMembership : 0 ≤ C * Hc / kkImpl := by positivity
  have hX : C * Hc / kkImpl ≤ 8 * T₀ ^ 4 * (1 + H / kkImpl) := by
    calc C * Hc / kkImpl ≤ 8 * T₀ ^ 4 * (1 + H) / kkImpl := div_le_div_of_nonneg_right hCLeH_2 hk0Impl.le
      _ = 8 * T₀ ^ 4 * (1 / kkImpl + H / kkImpl) := by ring
      _ ≤ 8 * T₀ ^ 4 * (1 + H / kkImpl) := by gcongr
  have hcoordEach_2 : T₀ ^ 4 ≤ T₀ ^ 10 := pow_le_pow_right₀ hT₀ (by norm_num)
  have subgroupInProof_18 : T₀ ^ 6 ≤ T₀ ^ 10 := pow_le_pow_right₀ hT₀ (by norm_num)
  have hderivPowAt : T₀ ^ 8 ≤ T₀ ^ 10 := pow_le_pow_right₀ hT₀ (by norm_num)
  have coefficientNormInProof : T₀ ≤ T₀ ^ 10 := by simpa using pow_le_pow_right₀ hT₀ (show 1 ≤ 10 by norm_num)
  have hLogEqLeTrans_5 : 1 ≤ T := hT₀.trans hTT
  have hPowEqPolynomial : T ^ 5 ≤ T ^ 10 := pow_le_pow_right₀ hLogEqLeTrans_5 (by norm_num)
  have hPowEqBy_632 : T₀ ^ 4 * T ≤ T ^ 5 := by
    calc T₀ ^ 4 * T ≤ T ^ 4 * T := by gcongr
      _ = T ^ 5 := by ring
  have hPowEqBy_726 : T₀ ^ 2 * T ≤ T ^ 5 := by
    calc T₀ ^ 2 * T ≤ T ^ 2 * T := by gcongr
      _ = T ^ 3 := by ring
      _ ≤ T ^ 5 := pow_le_pow_right₀ hLogEqLeTrans_5 (by norm_num)
  have hExpBound_10 : 0 ≤ T ^ 10 := by positivity
  constructor
  · have hQ : 0 ≤ 1 + H₀ + E + H / kkImpl := by positivity
    have hinner : 1 + H₀ + (E + coreInProof_2 * (C * Hc / kkImpl + 2 * ℓ)) ≤
        (1 + H₀ + E) + T₀ * (8 * T₀ ^ 4 * (1      + H / kkImpl)) + 2 * T₀ * T := by
      have : coreInProof_2 * (C * Hc / kkImpl + 2 * ℓ) ≤ T₀ * (8 * T₀ ^ 4 * (1 + H / kkImpl) + 2 * T) :=
        mul_le_mul hMc (by linarith) (by positivity) hT0Impl
      linarith
    have hLogEqAddNonneg : 0 ≤ 1 + H₀ + (E + coreInProof_2 * (C * Hc / kkImpl + 2 * ℓ)) := by positivity
    calc a * (1 + H₀ + (E + coreInProof_2 * (C * Hc / kkImpl + 2 * ℓ)))
        ≤ T₀ * ((1 + H₀ + E) + T₀ * (8 * T₀ ^     4 * (1 + H / kkImpl)) + 2 * T₀ * T) :=
          mul_le_mul ha hinner hLogEqAddNonneg hT0Impl
      _ = T₀ * (1 + H₀ + E) + 8 * T₀ ^ 6 * (1     + H / kkImpl) + 2 * (T₀ ^ 2 * T) := by ring
      _ ≤ 9 * T₀ ^ 10 * (1 + H₀ + E + H / kkImpl) + 2 * T ^ 5 := by
          have e1 : T₀ * (1 + H₀ + E) ≤ T₀ ^      10 * (1 + H₀ + E + H / kkImpl) :=
            mul_le_mul coefficientNormInProof (by linarith) (by  positivity) (by positivity)
          have e2 : 8 * T₀ ^ 6 * (1 + H / kkImpl) ≤ 8 * T₀ ^ 10 * (1 + H₀ + E + H / kkImpl) := by
            have : 1 + H / kkImpl ≤ 1 + H₀ + E + H / kkImpl := by linarith
            have := mul_le_mul subgroupInProof_18 this (by positivity) (by positivity)
            linarith
          linarith
      _ ≤ submoduleInProof_23 * (1 + H₀ + E + H / kkImpl) + SubmoduleParSubalgebraMatrixBindData := by
          have : 9 * T₀ ^ 10 ≤ submoduleInProof_23 := by linarith [pow_nonneg hT0Impl 10]
          have := mul_le_mul_of_nonneg_right      this hQ
          linarith
  · have hinner : E + (C * Hc / kkImpl + 2 * ℓ) ≤ E + 8 * T₀ ^ 4 * (1 + H / kkImpl) + 2 * T := by linarith
    have hLogEqAddNonneg : 0 ≤ E + (C * Hc / kkImpl + 2 * ℓ) := by positivity
    calc κ * (E + (C * Hc / kkImpl + 2 * ℓ)) ≤ 8 * T₀ ^ 4 * (E + 8 * T₀ ^ 4 * (1 + H / kkImpl) + 2 * T) :=
          mul_le_mul hκ hinner hLogEqAddNonneg (by positivity)
      _ = 8 * T₀ ^ 4 * E + 64 * T₀ ^ 8 * (H / kkImpl) + (64 * T₀ ^ 8 + 16 * (T₀ ^ 4 * T)) := by     ring
      _ ≤ submoduleInProof_23 * (E + H / kkImpl) + SubmoduleParSubalgebraMatrixBindData := by
          have e1 : 8 * T₀ ^ 4 * E ≤ submoduleInProof_23 * E := by
            apply mul_le_mul_of_nonneg_right _ hE; linarith [pow_nonneg hT0Impl 10]
          have e2 : 64 * T₀ ^ 8 * (H / kkImpl) ≤ submoduleInProof_23 * (H / kkImpl) := by
            apply mul_le_mul_of_nonneg_right _ hh'; linarith [pow_nonneg hT0Impl 10]
          have e3Impl : 64 * T₀ ^ 8 + 16 * (T₀ ^ 4 * T) ≤ SubmoduleParSubalgebraMatrixBindData := by
            have : T₀ ^ 8 ≤ T ^ 10 := hderivPowAt.trans (pow_le_pow_left₀ hT0Impl hTT 10)
            linarith
          linarith

private theorem powBoundInProof_1684 (coreInProof_2 I : ℕ) : coreInProof_37 coreInProof_2 I ≤ 10 ^ 6 * (1 + I * 2 ^ I) * (coreInProof_2 + 1) ^ 2 := by
  unfold coreInProof_37
  have h1 : (0 : ℝ) ≤ 1 + I * 2 ^ I := by positivity
  have h2 : (1 : ℝ) ≤ coreInProof_2 + 1 := by linarith [(Nat.cast_nonneg coreInProof_2 : (0 : ℝ) ≤ coreInProof_2)]
  have h3 : (coreInProof_2 + 1 : ℝ) ≤ (coreInProof_2 + 1) ^ 2 := by nlinarith
  calc (100 : ℝ) * (1 + I * 2 ^ I) * (coreInProof_2 + 1) ≤ 10 ^ 6 * (1 + I * 2 ^ I) * (coreInProof_2 + 1) := by gcongr; norm_num
    _ ≤ 10 ^ 6 * (1 + I * 2 ^ I) * (coreInProof_2 + 1) ^ 2 := by gcongr

private theorem valueNonneg_406 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (by positivity)

private theorem heightNonneg_9 {F : Type} [Field F] [NumberField F] (G : F[X][X]) : 0 ≤ height G :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => valueNonneg_406 _

set_option maxHeartbeats 4000000 in
theorem hfactHgauge : ArithmeticFrameCondition_3 := by
  intro hpf hfactImpl infinitePlaceInProof_41 equationInProof hfactHgauge_2 hIsUltrametricDistEqBy hToPair_2 hfactHgauge_6 hgauge hfactHgauge_5 hfactHgauge_3 hfactHgauge_4
    hbl hvl hpe hee htlImpl hfsImpl hgd hgvImpl hgs hgcImpl cardUnionLe G G' hJImpl hrep hcov hnfImpl hfh hContDiffOnIdentity hOneIdentity_13
  classical
  have liftInProof_39 : Lift G G^[99] := ⟨hJImpl.1, fun _ => le_rfl⟩
  have hdata := hfactHgauge_5 hbl cardUnionLe hvl hgd hgvImpl G G^[99] liftInProof_39 hrep
  have hHgaugeIdentity := hfactHgauge_3 hgauge hfactImpl hbl hpe hee htlImpl hfsImpl hgd hgs hgcImpl G G^[99] liftInProof_39 hrep hcov hnfImpl hfh hContDiffOnIdentity hOneIdentity_13
  have hlowImpl := hfactHgauge_4 hbl hvl hfsImpl G G^[99] liftInProof_39 hrep hcov
  intro F K _ _ _ _ 𝓑 P₀ y g k H₀ H q M _ _ P j o a₀ a₁ heightLeFinrank hHH hq hRangeBoundEqOnePoint hM ho ha
  have hI2 : 2 ≤ Fintype.card 𝓑.CardCarrier := Fintype.one_lt_card_iff.2 ⟨a₀, a₁, ha⟩
  have hgen : 2 ≤ functionFieldGenus F K := by rw [(hfsImpl F K 𝓑).2.2.2.1 heightLeFinrank.smooth]; exact hI2
  have hg2 : 2 ≤ g := hI2.trans heightLeFinrank.card_le
  have memSpanPair : 0 ≤ H₀ := (heightNonneg_9 P₀).trans heightLeFinrank.height_le
  have hH : 0 ≤ H := memSpanPair.trans hHH
  have hDerivativeIdentity_2 : g ≤ G^[99] g := ((hbl G hJImpl.1).2.2.2.1 0 99 g g (by norm_num) le_rfl)
  obtain ⟨n₁, Φ₁, finiteSet_8, B₁, hn₁, hΦ₁, hUNeQuotOfSize_2, hB₁, hCoeffInProof_9⟩ :=
    hdata F K 𝓑 P₀ y g H₀ H q M P j o a₀ a₁ heightLeFinrank hHH hq hRangeBoundEqOnePoint hM ho ha
  obtain ⟨n₂, Φ₂, Λ, finiteSet_7, Sc, finiteSet_6, h, r, N, B₂, hn₂, hΦ₂, hCardLePow_2, hΛ, hUNeQuotOfSize, hCardLePow_4, hHcBound, strictInProof_7, hh,
    hr, inlInr, hN, hB₂, hch⟩ := hHgaugeIdentity F K 𝓑 P₀ y g k H₀ H q M P j heightLeFinrank hHH hq hRangeBoundEqOnePoint ⟨a₀⟩ hM
  obtain ⟨finiteSet_2, S₀, B₃, hCardLePow_5, hInlConditionDistinct, hCardIdentity_4, hEncardLePow, hlo⟩ := hlowImpl F K 𝓑 P₀ y g H₀ heightLeFinrank hgen
  obtain ⟨finiteSet_11, submoduleInProof_32, hCardBound_16, minLeMax_2, hCNeAdd, hcvImpl⟩ := hcov F K 𝓑 P₀ y g H₀ heightLeFinrank
  have hPointsLePow : ∀ f ∈ Λ, ∃ FInProof : Set (pointsImpl F K), FInProof.encard ≤ G (G^[99] g) ∧ ∀ O ∉ FInProof,
      ht (valueImpl O f) ≤ G (G^[99] g) * (1 + G^[99] g * (1 + H) + ht (valueImpl O 𝓑.t) + ht (valueImpl O y)) :=
    fun f hf => (inlConditionLeValue hrep heightLeFinrank hDerivativeIdentity_2 (by
      have h1 : (1 : ℝ) ≤ (G^[99] g : ℝ) := by exact_mod_cast (show 1 ≤ G^[99] g by omega)
      nlinarith) (hΛ f hf).2).2
  choose! pointsInProof_18 hMem_39 memUnionLeft_5 using hPointsLePow
  set fixInProof_5 : Finset K := insert 𝓑.t finiteSet_11 with hStrict_2
  set toAffinePoint_50 : Finset K := (finiteSet_2 ∪ fixInProof_5) ∪ (finiteSet_2 ∪ fixInProof_5).image 𝓑.D with hMulLeLam
  set Ψ : Finset K := (Finset.univ.image 𝓑.s ∪ Finset.univ.image fun a => 𝓑.D (𝓑.s a)) ∪ toAffinePoint_50 with hΨ
  set Φ : Fin (n₁ + n₂ + Ψ.card) → K :=
    Fin.append (Fin.append Φ₁ Φ₂) fun i => (Ψ.equivFin.symm i : K) with hΦ
  have castAddCard : ∀ f, Φ (Fin.castAdd Ψ.card (Fin.castAdd n₂ f)) = Φ₁ f := fun f => by simp [hΦ]
  have castAddCard_2 : ∀ f, Φ (Fin.castAdd Ψ.card (Fin.natAdd n₁ f)) = Φ₂ f := fun f => by simp [hΦ]
  have hMem_55 : ∀ f (hf : f ∈ Ψ), Φ (Fin.natAdd (n₁ + n₂) (Ψ.equivFin ⟨f, hf⟩)) = f := fun f hf => by simp [hΦ]
  have hInsertDistinct : ∀ i, ∀ u ∈ finiteSet_6 i, u ∈ P.intermediateFieldGt (insert (.inr i) (Set.range Sum.inl)) ∧ P.pd (.inr i) u ≠ 0 :=
    fun i u hu => ⟨IntermediateField.adjoin.mono _ _ _ (Set.biUnion_subset_biUnion_left (by simp))
      (strictInProof_7 i u hu).2.2, (hUNeQuotOfSize _ (strictInProof_7 i u hu).2.1).1⟩
  have hCardUnionLe : ∀ u ∈ fixInProof_5, 𝓑.D u ≠ 0 := fun u hu => by
    rcases Finset.mem_insert.1 hu with rfl | hu
    · rw [𝓑.hOneIdentity]; exact one_ne_zero
    · exact (minLeMax_2 u hu).1
  obtain ⟨Ξ, hyInProof_2, hT, hT', hsub, hdiff, logHeightLeNum, hQIdentity⟩ := hfactHgauge_6 hgvImpl F K heightLeFinrank.aevalEqAlgebraMap 𝓑 heightLeFinrank.smooth M P j o a₀ a₁ ho
    ha finiteSet_6 finiteSet_2 fixInProof_5 hInsertDistinct (fun u hu => (hInlConditionDistinct u hu).1) hCardUnionLe
  set dt : P.L := (Matrix.of fun b c => inlIdentity P (.inr (j c)) b).det with hdt
  set U : Finset P.L :=
    ((Finset.univ ×ˢ toAffinePoint_50).image fun p : M × K => P.x (.inr p.1) p.2) ∪
    ((Finset.univ.filter fun p : M × M => p.1 ≠ p.2).image fun p =>
      P.x (.inr p.1) 𝓑.t - P.x (.inr p.2) 𝓑.t) ∪ {1, dt} ∪
    ((Finset.univ.filter fun i => i ∉ insert o (Set.range j)).image fun i => matrixIdentity_3 P j o a₀ a₁ i) ∪
    ((Finset.univ.filter fun i => i ∉ insert o (Set.range j)).image fun i =>
      P.pd (.inr i) (matrixIdentity_3 P j o a₀ a₁ i)) ∪
    ((Finset.univ.filter fun i => i ∉ insert o (Set.range j)).image fun i => valuationIdentity_5 P j o a₀ a₁ i) ∪
    ((Finset.univ ×ˢ Finset.univ.filter fun i => i ∉ Set.range j).image fun p : 𝓑.CardCarrier × M =>
      subalgebraOpensDualNumber P j p.1 p.2) with hU
  set 𝒰 : Finset P.L := finiteSet_8 ∪ finiteSet_7 ∪ U with h𝒰
  set S : Finset F := Sc ∪ submoduleInProof_32 ∪ S₀ ∪ {(N : F)} with hS
  set B : Set (pointsImpl F K) := B₁ ∪ B₂ ∪ B₃ ∪ ⋃ f ∈ Λ, pointsInProof_18 f with hB
  have hSuppLogBound : ∀ i, ∀ f ∈ toAffinePoint_50, P.x (.inr i) f ∈ U := fun i f hf => by
    rw [hU]; simp only [Finset.mem_union]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Finset.mem_image.2
      ⟨(i, f), Finset.mem_product.2 ⟨Finset.mem_univ _, hf⟩, rfl⟩))))))
  have hPolynomialIdentity_2 : ∀ i l, i ≠ l → P.x (.inr i) 𝓑.t - P.x (.inr l) 𝓑.t ∈ U := fun i l hilImpl => by
    rw [hU]; simp only [Finset.mem_union]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Finset.mem_image.2
      ⟨(i, l), Finset.mem_filter.2 ⟨Finset.mem_univ _, hilImpl⟩, rfl⟩))))))
  have extInProof : (1 : P.L) ∈ U := by
    rw [hU]; simp only [Finset.mem_union]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (by simp)))))
  have hUInclusion : ∀ i ∉ insert o (Set.range j), matrixIdentity_3 P j o a₀ a₁ i ∈ U ∧ P.pd (.inr i) (matrixIdentity_3 P j o a₀ a₁ i) ∈ U :=
    fun i hi => by
    rw [hU]; simp only [Finset.mem_union]
    exact ⟨Or.inl (Or.inl (Or.inl (Or.inr (Finset.mem_image.2
      ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩, rfl⟩)))), Or.inl (Or.inl (Or.inr (Finset.mem_image.2
      ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩, rfl⟩)))⟩
  have hMemUnionRightIdentity_7 : ∀ u ∈ U, u ∈ 𝒰 := fun u hu => by rw [h𝒰]; exact Finset.mem_union_right _ hu
  have hMemUnionLeft_3 : ∀ u ∈ finiteSet_7, u ∈ 𝒰 := fun u hu => by
    rw [h𝒰]; exact Finset.mem_union_left _ (Finset.mem_union_right _ hu)
  have hInrEqBy_7 : ∀ i, ∀ u, u ∈ Ξ i ∨ u ∈ hyInProof_2 i → u ∈ 𝒰 ∧ P.pd (.inr i) u ∈ 𝒰 := by
    intro i u hu
    rcases hQIdentity i u (Finset.mem_union.2 hu) with hc | ⟨f, hf, rfl⟩ | ⟨l, hl, rfl⟩ | ⟨hi, rfl⟩
    · exact ⟨hMemUnionLeft_3 _ (strictInProof_7 i u hc).1, hMemUnionLeft_3 _ (strictInProof_7 i u hc).2.1⟩
    · refine ⟨hMemUnionRightIdentity_7 _ (hSuppLogBound i f (Finset.mem_union_left _ hf)), ?_⟩
      have hpd : P.pd (.inr i) (P.x (.inr i) f) = P.x (.inr i) (𝓑.D f) := by simp [P.hEqInProof]
      rw [hpd]
      exact hMemUnionRightIdentity_7 _ (hSuppLogBound i _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hf)))
    · refine ⟨hMemUnionRightIdentity_7 _ (hPolynomialIdentity_2 i l (Ne.symm hl)), ?_⟩
      have hpd : P.pd (.inr i) (P.x (.inr i) 𝓑.t - P.x (.inr l) 𝓑.t) = 1 := by
        simp [P.hEqInProof, Ne.symm hl, 𝓑.hOneIdentity]
      rw [hpd]
      exact hMemUnionRightIdentity_7 _ extInProof
    · exact ⟨hMemUnionRightIdentity_7 _ (hUInclusion i hi).1, hMemUnionRightIdentity_7 _ (hUInclusion i hi).2⟩
  have hHsizeIdentity := EncardOneLeTwoPowTheory.corollariesCurves_13 hbl cardUnionLe hgvImpl hJImpl hrep P j o a₀ a₁ heightLeFinrank hHH hM ho ha hg2 memSpanPair hH hDerivativeIdentity_2
    hn₁ hΦ₁ hUNeQuotOfSize_2 hB₁ hn₂ hΦ₂ hCardLePow_2 hUNeQuotOfSize hCardLePow_4 hHcBound inlInr hN hB₂ hCardLePow_5 hInlConditionDistinct hCardIdentity_4 hEncardLePow hCardBound_16 minLeMax_2 hCNeAdd hMem_39 hT hT' hdiff toAffinePoint_50 Ψ hMulLeLam hΨ
    Φ castAddCard castAddCard_2 hMem_55 (fun f => by simp [hΦ]) U 𝒰 S B hU h𝒰 hS hB
  refine ⟨n₁ + n₂ + Ψ.card, Φ, 𝒰, S, Ξ, hyInProof_2, B, hHsizeIdentity.1, hHsizeIdentity.2.1, hHsizeIdentity.2.2.1, hHsizeIdentity.2.2.2.1, hT, hT',
    hInrEqBy_7, hHsizeIdentity.2.2.2.2, ?_⟩
  intro x z E hE hx logHeightLeFinrank hz hsF hsB
  have hxB : ∀ i, x i ∉ B₁ ∧ x i ∉ B₂ ∧ x i ∉ B₃ ∧ ∀ f ∈ Λ, x i ∉ pointsInProof_18 f := fun i => by
    have h1 := (hx i).1
    rw [hB] at h1
    simp only [Set.mem_union, Set.mem_iUnion, not_or, not_exists] at h1
    exact ⟨h1.1.1.1, h1.1.1.2, h1.1.2, fun f hf => h1.2 f hf⟩
  have polynomialAeval_27 : ∀ i f, Φ f ∈ (x i).1 := fun i f => (hx i).2.2 f
  have hSingleIdentity_3 : ∀ i, ∀ f ∈ Ψ, f ∈ (x i).1 := fun i f hf => by rw [← hMem_55 f hf]; exact polynomialAeval_27 i _
  have hmem : ∀ i, ∀ f ∈ (x i).1, P.x (.inr i) f ∈ z.A ∧ z.val (P.x (.inr i) f) = valueImpl (x i) f :=
    fun i f hf => logHeightLeFinrank.mem (.inr i) f hf
  have hzAImpl : ∀ u, z.val u ≠ 0 → u ∈ z.A := fun u hu => by
    by_contra hn; exact hu (Arithmetic.CurveFunctionFields.CoeffWeightedHomogeneousComponent.MemOfSubringOfSubringTheory.valueEqZero_148 z hn)
  have hU0Impl : ∀ u ∈ U, z.val u ≠ 0 := fun u hu => hz u (hMemUnionRightIdentity_7 u hu)
  have hMemUnionRightIdentity_3 : ∀ f ∈ toAffinePoint_50, f ∈ Ψ := fun f hf => Finset.mem_union_right _ hf
  have hCardUnionLe_2 : ∀ a, 𝓑.s a ∈ Ψ := fun a =>
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ a)))
  have hMemUnionLeft_9 : ∀ a, 𝓑.D (𝓑.s a) ∈ Ψ := fun a =>
    Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨a, Finset.mem_univ a, rfl⟩))
  have hMemUnionLeft_2 : ∀ u ∈ fixInProof_5, u ∈ toAffinePoint_50 ∧ 𝓑.D u ∈ toAffinePoint_50 := fun u hu =>
    ⟨Finset.mem_union_left _ (Finset.mem_union_right _ hu),
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_union_right _ hu))⟩
  have hMemUnionLeft_6 : ∀ u ∈ finiteSet_2, u ∈ toAffinePoint_50 ∧ 𝓑.D u ∈ toAffinePoint_50 := fun u hu =>
    ⟨Finset.mem_union_left _ (Finset.mem_union_left _ hu),
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_union_left _ hu))⟩
  have ev : ∀ i, ∀ f ∈ Ψ, valueImpl (x i) f = z.val (P.x (.inr i) f) := fun i f hf =>
    (hmem i f (hSingleIdentity_3 i f hf)).2.symm
  obtain ⟨hdetImpl, hMemUnionLeft_14, hMemUnionLeft_12⟩ := hCoeffInProof_9 x z
    (fun i => ⟨(hxB i).1, (hx i).2.1, fun f => by rw [← castAddCard]; exact polynomialAeval_27 i _⟩) logHeightLeFinrank
    (fun u hu => hz u (by rw [h𝒰]; exact Finset.mem_union_left _ (Finset.mem_union_left _ hu)))
  obtain ⟨c, m, e, hCardDistinct_2, hAevalDistinct_16⟩ := hch x z
    (fun i => ⟨(hxB i).2.1, (hx i).2.1, fun f => by rw [← castAddCard_2]; exact polynomialAeval_27 i _⟩) logHeightLeFinrank
    (fun u hu => hz u (hMemUnionLeft_3 u hu))
  set rangePoint : Finset F := (Finset.univ ×ˢ Λ).image (fun p : M × K => valueImpl (x p.1) p.2) with univImage_50
  set Hc : ℝ := G^[99] g * (1 + H) + G (G^[99] g) * (1 + G^[99] g * (1 + H) + 2 * H) with hHc
  have hG1Impl : (1 : ℝ) ≤ G^[99] g := by exact_mod_cast (show 1 ≤ G^[99] g by omega)
  have hPowEqCastNonneg_3 : (0 : ℝ) ≤ G (G^[99] g) := Nat.cast_nonneg _
  have hHcNonneg : 0 ≤ Hc := by rw [hHc]; positivity
  have hByIdentity_373 : ∀ s ∈ Sc ∪ rangePoint, ht s ≤ Hc := by
    intro s hs
    rcases Finset.mem_union.1 hs with hs | hs
    · have h1 := (hHcBound s hs).2
      have h2 : 0 ≤ (G (G^[99] g) : ℝ) * (1 + G^[99] g * (1 + H) + 2 * H) := by positivity
      rw [hHc]; linarith
    · obtain ⟨⟨i, f⟩, hp, rfl⟩ := Finset.mem_image.1 hs
      have hf : f ∈ Λ := (Finset.mem_product.1 hp).2
      have h1 := memUnionLeft_5 f hf (x i) ((hxB i).2.2.2 f hf)
      have ht1Impl := ((hx i).2.1.2.2 𝓑.t (Or.inl rfl)).2
      have ht2Impl := ((hx i).2.1.2.2 y (Or.inr (Or.inl rfl))).2
      have h3 : (G (G^[99] g) : ℝ) * (1 + G^[99] g * (1 + H) + ht (valueImpl (x i) 𝓑.t) + ht (valueImpl (x i) y)) ≤
          G (G^[99] g) * (1 + G^[99] g * (1 + H) + 2 * H) := by
        apply mul_le_mul_of_nonneg_left _ hPowEqCastNonneg_3; linarith
      have h4 : 0 ≤ (G^[99] g : ℝ) * (1 + H) := by positivity
      rw [hHc]; linarith
  have hcov' : ∀ i (w : FinitePlace F), (∀ s ∈ S, w s = 1) → ∃ u ∈ fixInProof_5, w (z.val (P.x (.inr i) u)) = 1 ∧
      ∀ a b, w (z.val (inlIdentity P (.inr i) a)) ≤ w (z.val (P.x (.inr i) (𝓑.D u))) ∧
        w (z.val (inlIdentity P (.inr i) a) * z.val (P.x (.inr i) (𝓑.D (𝓑.s b))) -
          z.val (P.x (.inr i) (𝓑.D (𝓑.s a))) * z.val (inlIdentity P (.inr i) b)) ≤
            w (z.val (P.x (.inr i) (𝓑.D u))) ^ 3 := by
    intro i w hw
    have hvalImpl : ∀ u ∈ finiteSet_11, valueImpl (x i) u ≠ 0 := fun u hu => by
      have hu1 := (hMemUnionLeft_2 u (Finset.mem_insert_of_mem hu)).1
      rw [ev i u (hMemUnionRightIdentity_3 u hu1)]; exact hU0Impl _ (hSuppLogBound i u hu1)
    have hNoetherian : IsNonarchimedean (w.1 : AbsoluteValue F ℝ) := fun a b => FinitePlace.add_le w a b
    obtain ⟨u, hu, hu1, hab⟩ := ((hcvImpl (x i) H (hx i).2.1 hvalImpl) w.1).2 hNoetherian
      (fun c hc => (hw c (by rw [hS]; simp [hc])).le)
    have hu' := hMemUnionLeft_2 u (Finset.mem_insert_of_mem hu)
    refine ⟨u, Finset.mem_insert_of_mem hu, ?_, fun a b => ⟨?_, ?_⟩⟩
    · rw [← ev i u (hMemUnionRightIdentity_3 u hu'.1)]; exact hu1
    · have h1 := (hab a b).1
      rw [ev i _ (hCardUnionLe_2 a), ev i _ (hMemUnionRightIdentity_3 _ hu'.2)] at h1
      exact h1
    · have h1 := (hab a b).2
      have m1 := (hmem i _ (hSingleIdentity_3 i _ (hCardUnionLe_2 a))).1
      have prodEqMul := (hmem i _ (hSingleIdentity_3 i _ (hMemUnionLeft_9 b))).1
      have maxLeMaxRightMap := (hmem i _ (hSingleIdentity_3 i _ (hCardUnionLe_2 b))).1
      have modelInProof := (hmem i _ (hSingleIdentity_3 i _ (hMemUnionLeft_9 a))).1
      have maximalIdealValuation_2 : 𝓑.s a * 𝓑.D (𝓑.s b) - 𝓑.s b * 𝓑.D (𝓑.s a) ∈ (x i).1 :=
        sub_mem (mul_mem (hSingleIdentity_3 i _ (hCardUnionLe_2 a)) (hSingleIdentity_3 i _ (hMemUnionLeft_9 b)))
          (mul_mem (hSingleIdentity_3 i _ (hCardUnionLe_2 b)) (hSingleIdentity_3 i _ (hMemUnionLeft_9 a)))
      have hW : valueImpl (x i) (𝓑.s a * 𝓑.D (𝓑.s b) - 𝓑.s b * 𝓑.D (𝓑.s a)) =
          z.val (inlIdentity P (.inr i) a) * z.val (P.x (.inr i) (𝓑.D (𝓑.s b))) -
            z.val (P.x (.inr i) (𝓑.D (𝓑.s a))) * z.val (inlIdentity P (.inr i) b) := by
        rw [← (hmem i _ maximalIdealValuation_2).2, map_sub, map_mul, map_mul,
          Arithmetic.CurveFunctionFields.CoeffWeightedHomogeneousComponent.MemOfSubringOfSubringTheory.valuationBound_11 z (z.A.mul_mem m1 prodEqMul) (z.A.mul_mem maxLeMaxRightMap modelInProof),
          Arithmetic.CurveFunctionFields.CoeffWeightedHomogeneousComponent.MemOfSubringOfSubringTheory.algebraMapInProof_2 z m1 prodEqMul,
          Arithmetic.CurveFunctionFields.CoeffWeightedHomogeneousComponent.MemOfSubringOfSubringTheory.algebraMapInProof_2 z maxLeMaxRightMap modelInProof]
        unfold inlIdentity; ring
      rw [hW, ev i _ (hMemUnionRightIdentity_3 _ hu'.2)] at h1
      exact h1
  have hInlIdentityIdentity_3 : ∀ i a, inlIdentity P (.inr i) a ∈ z.A ∧ P.x (.inr i) (𝓑.D (𝓑.s a)) ∈ z.A := fun i a =>
    ⟨(hmem i _ (hSingleIdentity_3 i _ (hCardUnionLe_2 a))).1, (hmem i _ (hSingleIdentity_3 i _ (hMemUnionLeft_9 a))).1⟩
  have hFinrankEqLog : dt ∈ U := by
    rw [hU]; simp only [Finset.mem_union]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (by simp)))))
  have hMemUnionLeft_8 : dt ∈ z.A := hzAImpl _ (hU0Impl _ hFinrankEqLog)
  have hMemUnionLeft_7 : dt⁻¹ ∈ z.A := logHeightLeFinrank.inv _ hMemUnionLeft_8 (hU0Impl _ hFinrankEqLog)
  have hadj : ∀ a b, (Matrix.of fun b c => inlIdentity P (.inr (j c)) b).adjugate a b ∈ z.A := by
    intro a b
    let A' : Matrix 𝓑.CardCarrier 𝓑.CardCarrier z.A := fun b c => ⟨inlIdentity P (.inr (j c)) b, (hInlIdentityIdentity_3 (j c) b).1⟩
    have hA' : z.A.subtype.mapMatrix A' = Matrix.of fun b c => inlIdentity P (.inr (j c)) b := by ext; rfl
    rw [← hA', ← RingHom.map_adjugate]
    exact (A'.adjugate a b).2
  have hdc : ∀ a b, matrixInlIdentity P j a b ∈ z.A := fun a b => by
    unfold matrixInlIdentity
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
    exact z.A.mul_mem hMemUnionLeft_7 (hadj a b)
  have hUD : ∀ a, ∀ i ∉ Set.range j, subalgebraOpensDualNumber P j a i ∈ U := fun a i hi => by
    rw [hU]; simp only [Finset.mem_union]
    exact Or.inr (Finset.mem_image.2 ⟨(a, i), Finset.mem_product.2 ⟨Finset.mem_univ _,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩, rfl⟩)
  have hUS : ∀ i ∉ insert o (Set.range j), valuationIdentity_5 P j o a₀ a₁ i ∈ U := fun i hi => by
    rw [hU]; simp only [Finset.mem_union]
    exact Or.inl (Or.inr (Finset.mem_image.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩, rfl⟩))
  have hS0 : ∀ s ∈ S, s ≠ 0 := by
    intro s hs; rw [hS] at hs
    simp only [Finset.mem_union, Finset.mem_singleton] at hs
    rcases hs with ((hs | hs) | hs) | rfl
    · exact (hHcBound s hs).1
    · exact (hCNeAdd s hs).1
    · exact (hCardIdentity_4 s hs).1
    · exact Nat.cast_ne_zero.2 (by omega)
  obtain ⟨hsingImpl, hrestImpl⟩ := corollariesCurves_15 hpf hfactImpl infinitePlaceInProof_41 equationInProof hfactHgauge_2 hIsUltrametricDistEqBy hToPair_2 P j o a₀ a₁ k ho z S Sc rangePoint
    Ξ hyInProof_2 finiteSet_6 fixInProof_5 finiteSet_2 c h m e r N E Hc logHeightLeFinrank.const
    (fun i u hu => Finset.mem_inter.1 (hsub i (Finset.mem_union_left _ hu)))
    (fun i f hf => Finset.mem_inter.1 (hsub i (Finset.mem_union_right _
      (Finset.mem_map_of_mem _ (Finset.mem_union_right _ hf)))))
    (fun i f hf => (Finset.mem_inter.1 (hsub i (Finset.mem_union_right _
      (Finset.mem_map_of_mem _ (Finset.mem_union_left _ hf))))).1)
    hdiff logHeightLeNum
    (fun i u hu => ⟨hz _ (hInrEqBy_7 i u (Finset.mem_union.1 hu)).1, hz _ (hInrEqBy_7 i u (Finset.mem_union.1 hu)).2⟩)
    hInlIdentityIdentity_3 hdc (fun a i hi => hU0Impl _ (hUD a i hi)) (fun i => hz _ (hMemUnionLeft_3 _ (hh i)))
    (fun i hi => hU0Impl _ (hUS i hi)) hCardDistinct_2 hr inlInr logHeightLeFinrank.inv (by rw [hS]; simp)
    ⟨𝓑.t, Finset.mem_insert_self _ _⟩ (fun s hs => by rw [hS]; simp [hs]) hByIdentity_373 hHcNonneg hcov'
    (fun w μ hw hμ => ⟨fun ν hν hS' hValueNonneg_27 submoduleMatrix_218 => (hAevalDistinct_16 w μ hw hμ).1 ν hν hS'
      (fun i f hf => hValueNonneg_27 _ (Finset.mem_image.2 ⟨(i, f), Finset.mem_product.2 ⟨Finset.mem_univ _, hf⟩, rfl⟩)) submoduleMatrix_218,
      (hAevalDistinct_16 w μ hw hμ).2⟩) hE hsF hsB
  obtain ⟨hbIImpl, hPowBound_167, hPowBound_162, -, hPowBound_163, h2g, hPowBound_81, hAddLeL⟩ := powBoundInProof_500 hbl hJImpl g k
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast inlInr
  have hValueNonneg_25 : 0 ≤ Real.log N := Real.log_nonneg hN1
  have hℓ : Real.log N ≤ G^[110] (g + k) := by
    have h1 : Real.log N ≤ Real.log ((2 : ℝ) ^ G^[99] (g + k)) :=
      Real.log_le_log (by linarith) (by exact_mod_cast hN)
    rw [Real.log_pow] at h1
    have h2 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
    have h3 : (G^[99] (g + k) : ℝ) ≤ G^[110] (g + k) := by exact_mod_cast hbIImpl 99 (by norm_num) _ le_rfl
    have h4 : (0 : ℝ) ≤ G^[99] (g + k) := Nat.cast_nonneg _
    have h5 : (G^[99] (g + k) : ℝ) * Real.log 2 ≤ G^[99] (g + k) := mul_le_of_le_one_right h4 h2.le
    linarith
  have hPowEqLeRfl_19 : g ≤ G^[110] g := by simpa using hPowBound_167 0 (by norm_num) g le_rfl
  have hPowIdentity_144 : (1 : ℝ) ≤ G^[110] g := by exact_mod_cast (show 1 ≤ G^[110] g by omega)
  have hgT : (g : ℝ) ≤ G^[110] g := by exact_mod_cast hPowEqLeRfl_19
  have hPowEqLeSelfPow_7 : (G^[110] g : ℝ) ≤ (G^[110] g : ℝ) ^ 2 := by nlinarith
  have hPowIdentity_610 : (G^[110] g : ℝ) * G^[110] g = (G^[110] g : ℝ) ^ 2 := by ring
  have haTImpl : (G^[99] g : ℝ) ≤ G^[110] g := by exact_mod_cast hPowBound_167 99 (by norm_num) g le_rfl
  have hPowEqBy_784 : (G (G^[99] g) : ℝ) ≤ G^[110] g := by
    have : G (G^[99] g) = G^[100] g := (Function.iterate_succ_apply' G 99 g).symm
    rw [this]; exact_mod_cast hPowBound_167 100 (by norm_num) g le_rfl
  have hMg : (Fintype.card M : ℝ) ≤ g := by exact_mod_cast hM
  have hCircleIntegrableEqCongrCodiscrete : (Fintype.card 𝓑.CardCarrier : ℝ) ≤ g := by exact_mod_cast heightLeFinrank.card_le
  have hC : ((Sc.card : ℝ) + rangePoint.card) ≤ 2 * (G^[110] g : ℝ) ^ 2 := by
    have h1 : rangePoint.card ≤ Fintype.card M * Λ.card := by
      refine Finset.card_image_le.trans ?_
      rw [Finset.card_product, Finset.card_univ]
    have h1Impl : (rangePoint.card : ℝ) ≤ Fintype.card M * Λ.card := by exact_mod_cast h1
    have h2 : (Λ.card : ℝ) ≤ G^[99] g := by exact_mod_cast hCardLePow_2
    have h3 : (Sc.card : ℝ) ≤ G^[99] g := by exact_mod_cast hCardLePow_4
    have h4 : (Fintype.card M : ℝ) * Λ.card ≤ G^[110] g * G^[110] g :=
      mul_le_mul (hMg.trans hgT) (h2.trans haTImpl) (Nat.cast_nonneg _) (by linarith)
    linarith
  have hPowEqBy_133 : Hc ≤ 4 * (G^[110] g : ℝ) ^ 2 * (1 + H) := by
    rw [hHc]
    have h1 : (G^[99] g : ℝ) * (1 + H) ≤ G^[110] g * (1 + H) := mul_le_mul_of_nonneg_right haTImpl (by linarith)
    have h2 : (G (G^[99] g) : ℝ) * (1 + G^[99] g * (1 + H) + 2 * H) ≤
        G^[110] g * (1 + G^[110] g * (1 + H) + 2 * H) :=
      mul_le_mul hPowEqBy_784 (by linarith) (by positivity) (by linarith)
    have e1 : (G^[110] g : ℝ) * (1 + H) ≤ (G^[110] g : ℝ) ^ 2 * (1 + H) :=
      mul_le_mul_of_nonneg_right hPowEqLeSelfPow_7 (by linarith)
    have e2 : (G^[110] g : ℝ) * (1 + G^[110] g * (1 + H) + 2 * H) =
        (G^[110] g : ℝ) ^ 2 * (1 + H) + G^[110] g * (1 + 2 * H) := by ring
    have e3Impl : (G^[110] g : ℝ) * (1 + 2 * H) ≤ 2 * ((G^[110] g : ℝ) ^ 2 * (1 + H)) := by
      have : (G^[110] g : ℝ) * (1 + 2 * H) ≤ 2 * ((G^[110] g : ℝ) * (1 + H)) := by nlinarith
      linarith
    linarith
  have hκ : coreInProof_37 (Fintype.card M) (Fintype.card 𝓑.CardCarrier) ≤ 8 * (G^[110] g : ℝ) ^ 4 := by
    refine (powBoundInProof_1684 _ _).trans ?_
    have hPowEqHmono_4 : (10 : ℝ) ^ 6 * 2 ^ g ≤ G^[110] g := by exact_mod_cast h2g
    have hI2 : (2 : ℝ) ^ Fintype.card 𝓑.CardCarrier ≤ 2 ^ g := pow_le_pow_right₀ (by norm_num) heightLeFinrank.card_le
    have hA : (10 : ℝ) ^ 6 * (1 + Fintype.card 𝓑.CardCarrier * 2 ^ Fintype.card 𝓑.CardCarrier) ≤ 2 * (G^[110] g) ^ 2 := by
      have h1 : (1 : ℝ) ≤ 2 ^ g := one_le_pow₀ (by norm_num)
      have h3 : (Fintype.card 𝓑.CardCarrier : ℝ) * 2 ^ Fintype.card 𝓑.CardCarrier ≤ g * 2 ^ g :=
        mul_le_mul hCircleIntegrableEqCongrCodiscrete hI2 (by positivity) (Nat.cast_nonneg _)
      have h4 : (10 : ℝ) ^ 6 * (g * 2 ^ g) ≤ G^[110] g * G^[110] g := by
        have : (10 : ℝ) ^ 6 * (g * 2 ^ g) = g * (10 ^ 6 * 2 ^ g) := by ring
        rw [this]; exact mul_le_mul hgT hPowEqHmono_4 (by positivity) (by linarith)
      have h5 : (10 : ℝ) ^ 6 ≤ 10 ^ 6 * 2 ^ g := le_mul_of_one_le_right (by norm_num) h1
      have h6Impl : (10 : ℝ) ^ 6 * (Fintype.card 𝓑.CardCarrier * 2 ^ Fintype.card 𝓑.CardCarrier) ≤ 10 ^ 6 * (g * 2 ^ g) :=
        mul_le_mul_of_nonneg_left h3 (by norm_num)
      have h7 : (10 : ℝ) ^ 6 * (1 + Fintype.card 𝓑.CardCarrier * 2 ^ Fintype.card 𝓑.CardCarrier) =
        10 ^ 6 + 10 ^ 6 * (Fintype.card 𝓑.CardCarrier * 2 ^ Fintype.card 𝓑.CardCarrier) := by ring
      linarith
    have hB : ((Fintype.card M : ℝ) + 1) ^ 2 ≤ 4 * (G^[110] g) ^ 2 := by
      have h1 : (Fintype.card M : ℝ) + 1 ≤ 2 * G^[110] g := by linarith
      have h2 := pow_le_pow_left₀ (by positivity) h1 2
      have h3 : (2 * (G^[110] g : ℝ)) ^ 2 = 4 * (G^[110] g) ^ 2 := by ring
      linarith
    calc (10 : ℝ) ^ 6 * (1 + Fintype.card 𝓑.CardCarrier * 2 ^ Fintype.card 𝓑.CardCarrier) * (Fintype.card M + 1) ^ 2
        ≤ (2 * (G^[110] g) ^ 2) * (4 * (G^[110] g) ^ 2) := mul_le_mul hA hB (by positivity) (by positivity)
      _ = 8 * (G^[110] g : ℝ) ^ 4 := by ring
  have hk1Impl : (1 : ℝ) ≤ k + 1 := by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hPowIdentity_914 : 1000 * (G^[110] g : ℝ) ^ 10 ≤ G' g := by exact_mod_cast hAddLeL
  have hPowIdentity_884 : 1000 * (G^[110] (g + k) : ℝ) ^ 10 ≤ G' (g + k) := by exact_mod_cast hPowBound_81
  have hPowIdentity_745 : (G^[110] g : ℝ) ≤ G^[110] (g + k) := by exact_mod_cast hPowBound_162
  have hAr := fun κ (hκ' : κ ≤ 8 * (G^[110] g : ℝ) ^ 4) => addLeSubmodule_4 (T₀ := G^[110] g)
    (T := G^[110] (g + k)) (a := G^[99] g) (coreInProof_2 := Fintype.card M) (C := Sc.card + rangePoint.card) (Hc := Hc)
    (ℓ := Real.log N) (κ := κ) (H₀ := H₀) (H := H) (E := E) (submoduleInProof_23 := G' g) (SubmoduleParSubalgebraMatrixBindData := G' (g + k)) (kkImpl := k + 1)
    hPowIdentity_144 hPowIdentity_745 haTImpl (Nat.cast_nonneg _) (hMg.trans hgT)
    (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hC hHcNonneg hPowEqBy_133 hValueNonneg_25
    (by exact_mod_cast hℓ) hκ' memSpanPair hH hE hk1Impl hPowIdentity_914 hPowIdentity_884
  refine ⟨fun i => ?_, hdetImpl, hMemUnionLeft_14, fun i hi => ⟨(hMemUnionLeft_12 i hi).1, (hMemUnionLeft_12 i hi).2.1, fun a => ?_,
    fun i' hi' => ⟨(hMemUnionLeft_12 i hi).2.2 i' hi', ?_⟩⟩⟩
  · have hInrIdentity_65 := hlo P.L (P.pd (.inr i)) (P.x (.inr i)) z (x i)
      (S.map ⟨algebraMap F P.L, (algebraMap F P.L).injective⟩) _ (hxB i).2.2.1 (hmem i) logHeightLeFinrank.const
      (fun f => Arithmetic.CurveFunctionFields.CoeffWeightedHomogeneousComponent.NonsingInvApplyNotIsUnitLeibnizDivTheory.inrIdentity_22 P i f) logHeightLeFinrank.inv
      (fun u hu => ⟨hSingleIdentity_3 i u (hMemUnionRightIdentity_3 u (hMemUnionLeft_6 u hu).1), hSingleIdentity_3 i _ (hMemUnionRightIdentity_3 _ (hMemUnionLeft_6 u hu).2), by
        rw [ev i u (hMemUnionRightIdentity_3 u (hMemUnionLeft_6 u hu).1)]; exact hU0Impl _ (hSuppLogBound i u (hMemUnionLeft_6 u hu).1)⟩)
      (fun s hs => Finset.mem_map_of_mem _ (by rw [hS]; exact Finset.mem_union_left _ (Finset.mem_union_right _ hs)))
      (add_nonneg hE (mul_nonneg (Nat.cast_nonneg _) (add_nonneg (div_nonneg (mul_nonneg
        (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hHcNonneg) (by linarith)) (by linarith)))) (hsingImpl i)
    have hy0 := valueNonneg_406 (valueImpl (x i) y)
    have := (hAr _ hκ).1
    linarith
  · have h1 := (hrestImpl i hi i hi).1 a
    have := (hAr _ hκ).2
    linarith
  · have h1 := (hrestImpl i hi i' hi').2
    have := (hAr _ hκ).2
    linarith

end Corollaries.Curves
