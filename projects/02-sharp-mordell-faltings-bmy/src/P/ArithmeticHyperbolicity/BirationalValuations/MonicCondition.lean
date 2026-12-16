import P.ArithmeticHyperbolicity.BirationalValuations.BirationalData
import P.ArithmeticHyperbolicity.BirationalValuations.FinitePlaceLeLog
import P.ArithmeticHyperbolicity.BirationalValuations.HeightLeMult
import P.ArithmeticHyperbolicity.BirationalValuations.LogBound

noncomputable section

open MvPolynomial Arithmetic.V Arithmetic.V.SchemeSetting NumberField Module Arithmetic.BombieriLang.CiSupLeHasFiniteMulSupportTheory

namespace Arithmetic.BombieriLang.CiSupLeHasFiniteMulSupportTheory

def monicCondition_3 {K L : Type} {n M c s : ℕ} : MonicCondition K L n M c s → ℕ
  | .integer n => n + 2
  | _ => 1

end Arithmetic.BombieriLang.CiSupLeHasFiniteMulSupportTheory

namespace Arithmetic.BombieriLang

theorem compactnessHbase : ArithmeticCondition_374 := by
  intro compactness localFrameInProof localFrameInProof_4 arithmeticCondition_53 k K _ _ _ _ Y Δ p m τ f P ι h τ₀ f₀ hSLeUniv hbase
  classical
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  obtain ⟨s, hs⟩ := compactness K (SpacePtsConditionCondition Δ P) (isAdmissibleUnitUniv Δ P ι m f) (subringSubringExt Δ P) fun O =>
    let ⟨c, _, hA, hB⟩ := hNeIsHomogeneous Δ P ι m f arithmeticCondition_53 hSLeUniv hbase O
    ⟨c, hA, hB⟩
  obtain ⟨u₀, -, minimalPeriodInProof, -⟩ := arithmeticCondition_53 k K Y Δ p m τ f P ι h τ₀ f₀ hSLeUniv hbase ⊤ fun _ => trivial
  set U : Finset (Fin P.n → P.K) :=
    insert u₀ ((s.filter (IsAdmissibleImpl Δ P)).biUnion fun c => (fieldIdentity Δ P c).toFinset) with hUdef
  have hU : ∀ u ∈ U, P.matrixDet u ≠ 0 := by
    intro u hu
    rw [hUdef, Finset.mem_insert, Finset.mem_biUnion] at hu
    rcases hu with rfl | ⟨c, hc, hu⟩
    · exact minimalPeriodInProof
    · exact matrixDetNeZero Δ P (Finset.mem_filter.1 hc).2 (Option.mem_toFinset.1 hu)
  have hmemU : ∀ c ∈ s, ∀ u, IsAdmissibleImpl Δ P c → fieldIdentity Δ P c = some u → u ∈ U := fun c hc u hvImpl hu =>
    Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨c, Finset.mem_filter.2 ⟨hc, hvImpl⟩, Option.mem_toFinset.2 hu⟩)
  have hvalid : ∀ (O : ValuationSubring K) c, (∀ b ∈ subringSubringExt Δ P c, O.valuation b < 1) → IsAdmissibleImpl Δ P c := by
    intro O c hB
    by_contra hvImpl
    have := hB 1 (by simp [subringSubringExt, hvImpl])
    simp at this
  set e := U.equivFin
  set mvPolynomialEqDet : Fin U.card → Fin P.n → P.K := fun β => (e.symm β).1 with cardInProof_150
  have hIdealGtElim : ∀ β, P.matrixDet (mvPolynomialEqDet β) ≠ 0 := fun β => hU _ (e.symm β).2
  have hMfInProof : ∀ β i, mvPolynomialEqDet β i ≠ 0 := by
    intro β i h0
    apply hIdealGtElim β
    apply Matrix.det_eq_zero_of_row_eq_zero i
    intro j
    simp [h0]
  have hcov : ∀ (O : ValuationSubring K), (∀ q : ℚ, (q : K) ∈ O) → ∀ i,
      ∃ β, f i / (ι (P.matrixDet (mvPolynomialEqDet β))) ^ m ∈ O := by
    intro O hQ i
    obtain ⟨c, hc, hA, hB⟩ := hs O
    have hvImpl := hvalid O c hB
    cases hfr : fieldIdentity Δ P c with
    | none =>
      obtain ⟨n, rfl⟩ := cEqInteger Δ P hfr
      exfalso
      have h1 : O.valuation ((n + 2 : ℕ) : K) < 1 := hB _ (by simp [subringSubringExt, hvImpl, unitSmall])
      have h2 : (((n + 2 : ℕ) : K))⁻¹ ∈ O := by simpa using hQ ((n + 2 : ℚ))⁻¹
      have h3 : ((n + 2 : ℕ) : K) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero (n + 1))
      have h4 := (O.valuation_le_one_iff _).2 h2
      have h5 : O.valuation (((n + 2 : ℕ) : K) * (((n + 2 : ℕ) : K))⁻¹) < 1 := by
        rw [map_mul]
        calc O.valuation ((n + 2 : ℕ) : K) * O.valuation (((n + 2 : ℕ) : K))⁻¹
            ≤ O.valuation ((n + 2 : ℕ) : K) * 1 := by gcongr
          _ < 1 := by rwa [mul_one]
      rw [mul_inv_cancel₀ h3, map_one] at h5
      exact lt_irrefl _ h5
    | some u =>
      refine ⟨e ⟨u, hmemU c hc u hvImpl hfr⟩, ?_⟩
      simp only [cardInProof_150, Equiv.symm_apply_apply]
      exact isAdmissibleFieldIdentity Δ P ι m f hvImpl hfr hA hB i
  have hg : ∀ β, (ι (P.matrixDet (mvPolynomialEqDet β))) ^ m ≠ 0 := fun β => pow_ne_zero _ ((map_ne_zero ι).2 (hIdealGtElim β))
  choose SubmoduleMapMatrixCondition mulIdentityEqMatrix CardBoxCondition hNB hCB using fun i => localFrameInProof_4 K (Fin U.card)
    (fun β => (ι (P.matrixDet (mvPolynomialEqDet β))) ^ m) (f i) hg (fun O hO => hcov O hO i)
  choose properInProof properInProof_2 using Δ.proper
  have rEqZero : f 0 ≠ 0 := by
    intro h0
    apply hSLeUniv.2.1.1
    simp [existsSubalgebraAlgebraicIndependent, h0]
  set memUnionLeft_2 : ℕ := ∏ i, mulIdentityEqMatrix i with hInfinitePlaceEqBy
  have hProdPosIdentity_6 : 0 < memUnionLeft_2 := Finset.prod_pos fun i _ => hNB i
  set affineHeightIdeal : ℝ := 1 + ∑ i, (CardBoxCondition i : ℝ) with hAddIdentity_11
  have hMemUnionLeft_4 : ∀ i, (CardBoxCondition i : ℝ) ≤ affineHeightIdeal := fun i => by
    have := Finset.single_le_sum (f := fun i => (CardBoxCondition i : ℝ)) (fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ i)
    linarith
  have hByIdentity_536 : 1 ≤ affineHeightIdeal := by
    have : 0 ≤ ∑ i, (CardBoxCondition i : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    linarith
  have hAddNonnegIdentity_3 : 0 < affineHeightIdeal := by linarith
  set L : ℕ := ∏ c ∈ s, monicCondition_3 c with hL
  have hProdPosIdentity_5 : 0 < L := Finset.prod_pos fun c _ => by cases c <;> simp [monicCondition_3]
  set K1 : ℝ := m + Real.log affineHeightIdeal / Real.log 2 with hK1
  have hByIdentity_355 : 0 ≤ K1 := by
    have := Real.log_nonneg hByIdentity_536
    have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    positivity
  set G : Finset K := Finset.univ.biUnion SubmoduleMapMatrixCondition ∪ s.biUnion (fun c => isAdmissibleUnitUniv Δ P ι m f c ∪ subringSubringExt Δ P c) ∪
    Finset.univ.image Y.x ∪ Finset.univ.image (fun i => (Y.x i)⁻¹) ∪
    Finset.univ.image (fun symInProof : Fin Δ.count × Fin Δ.size => aevalEqn Δ symInProof.1 symInProof.2) ∪
    Finset.univ.image (fun j => (aevalEqn Δ j (properInProof j))⁻¹) ∪ Finset.univ.image f ∪ {(f 0)⁻¹} ∪
    Finset.univ.biUnion (fun β => {ι (P.matrixDet (mvPolynomialEqDet β)), (ι (P.matrixDet (mvPolynomialEqDet β)))⁻¹} ∪
      Finset.univ.image (fun i => ι (mvPolynomialEqDet β i)) ∪ Finset.univ.image (fun i => (ι (mvPolynomialEqDet β i))⁻¹)) with hGdef
  refine ⟨U.card, mvPolynomialEqDet, G, Real.log affineHeightIdeal + K1 * Real.log L + Real.log memUnionLeft_2, hIdealGtElim, ?_⟩
  intro F _ _ _ z hG hk
  have hMemUnionLeft : ∀ i, ∀ a ∈ SubmoduleMapMatrixCondition i, a ∈ z.A := fun i a ha =>
    hG _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, ha⟩)))))))))
  have iterateAttributeLe : ∀ c ∈ s, ∀ a ∈ isAdmissibleUnitUniv Δ P ι m f c, a ∈ z.A := fun c hc a ha =>
    hG _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨c, hc, Finset.mem_union_left _ ha⟩)))))))))
  have mBImpl : ∀ c ∈ s, ∀ a ∈ subringSubringExt Δ P c, a ∈ z.A := fun c hc a ha =>
    hG _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨c, hc, Finset.mem_union_right _ ha⟩)))))))))
  have valuationBound : ∀ i, Y.x i ∈ z.A := fun i => hG _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))))))))
  have hMem_32 : ∀ i, (Y.x i)⁻¹ ∈ z.A := fun i =>
    hG _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem (fun i => (Y.x i)⁻¹) (Finset.mem_univ i))))))))
  have matrixSumApply : ∀ j l, aevalEqn Δ j l ∈ z.A := fun j l =>
    hG _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem (fun symInProof : Fin Δ.count × Fin Δ.size => aevalEqn Δ symInProof.1 symInProof.2) (Finset.mem_univ (j, l))))))))
  have mE' : ∀ j, (aevalEqn Δ j (properInProof j))⁻¹ ∈ z.A := fun j =>
    hG _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem (fun j => (aevalEqn Δ j (properInProof j))⁻¹) (Finset.mem_univ j))))))
  have memSupportIffCoeffSum : ∀ i, f i ∈ z.A := fun i => hG _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem f (Finset.mem_univ i)))))
  have mf' : (f 0)⁻¹ ∈ z.A := hG _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton_self _)))
  have depInProof_7 : ∀ β, ∀ a ∈ ({ι (P.matrixDet (mvPolynomialEqDet β)), (ι (P.matrixDet (mvPolynomialEqDet β)))⁻¹} ∪
      Finset.univ.image (fun i => ι (mvPolynomialEqDet β i)) ∪ Finset.univ.image (fun i => (ι (mvPolynomialEqDet β i))⁻¹) : Finset K),
      a ∈ z.A := fun β a ha => hG _ (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨β, Finset.mem_univ _, ha⟩))
  have prodApply : ∀ β, ι (P.matrixDet (mvPolynomialEqDet β)) ∈ z.A := fun β => depInProof_7 β _ (by simp)
  have hLeSupRightIdentity_2 : ∀ β, (ι (P.matrixDet (mvPolynomialEqDet β)))⁻¹ ∈ z.A := fun β => depInProof_7 β _ (by simp)
  have mu : ∀ β i, ι (mvPolynomialEqDet β i) ∈ z.A := fun β i => depInProof_7 β _ (by simp)
  have mu' : ∀ β i, (ι (mvPolynomialEqDet β i))⁻¹ ∈ z.A := fun β i => depInProof_7 β _ (by simp)
  set J : Fin U.card → F := fun β => z.val (ι (P.matrixDet (mvPolynomialEqDet β))) with hJdef
  set sizeInProof_5 : Fin U.card → Fin P.n → F := fun β i => z.val (ι (mvPolynomialEqDet β i)) with sizeCard
  set eisensteinSeriesUpperHalfPlane : Fin (Y.M + 1) → F := fun i => z.val (Y.x i) with memUnionLeft_6
  have hJne : ∀ β, J β ≠ 0 := fun β => valuationNeZero z (prodApply β) (hLeSupRightIdentity_2 β) ((map_ne_zero ι).2 (hIdealGtElim β))
  have hUne : ∀ β i, sizeInProof_5 β i ≠ 0 := fun β i => valuationNeZero z (mu β i) (mu' β i) ((map_ne_zero ι).2 (hMfInProof β i))
  have hMfDistinct : z.val (f 0) ≠ 0 := valuationNeZero z (memSupportIffCoeffSum 0) mf' rEqZero
  have hyneImpl : ∀ i, eisensteinSeriesUpperHalfPlane i ≠ 0 := fun i => valuationNeZero z (valuationBound i) (hMem_32 i) (Y.x_ne i)
  have hEval : ∀ j l, aeval eisensteinSeriesUpperHalfPlane (Δ.eqn j l) = z.val (aevalEqn Δ j l) := fun j l =>
    ((aevalIdentity_93 z hk Y.x valuationBound (Δ.eqn j l)).2).symm
  have hAevalDistinct_2 : ∀ j, ∃ l, aeval eisensteinSeriesUpperHalfPlane (Δ.eqn j l) ≠ 0 := fun j =>
    ⟨properInProof j, by rw [hEval]; exact valuationNeZero z (matrixSumApply j (properInProof j)) (mE' j) (properInProof_2 j)⟩
  have hIoiIdentity : ∀ β, z.val ((ι (P.matrixDet (mvPolynomialEqDet β))) ^ m) = J β ^ m := fun β => valuationEqUnder z (prodApply β) m
  have : Nonempty (Fin U.card) := ⟨⟨0, Finset.card_pos.2 ⟨u₀, Finset.mem_insert_self _ _⟩⟩⟩
  choose aI haI using fun v : InfinitePlace F => Finite.exists_max fun β => v (J β)
  choose hbmaxFinitePlace hbmax using fun w : FinitePlace F => Finite.exists_max fun β => w (J β)
  have hna : ∀ w : FinitePlace F, IsNonarchimedean (w.1 : F → ℝ) := fun w x y => w.add_le x y
  choose valuationSubringInProof_14 hProdEqBy_2 using fun w : FinitePlace F => localFrameInProof K F z w.1 (hna w)
  choose padicIntDistinct valuationSubringInProof_130 valuationSubringInProof_129 valuationSubringInProof_128 using fun w => hs (valuationSubringInProof_14 w)
  have hIsAdmissibleEqHvalid : ∀ w, IsAdmissibleImpl Δ P (padicIntDistinct w) := fun w => hvalid _ _ (valuationSubringInProof_128 w)
  set idealValuationSubring_2 : FinitePlace F → Fin U.card := fun w => if hfr : (fieldIdentity Δ P (padicIntDistinct w)).isSome then
    e ⟨(fieldIdentity Δ P (padicIntDistinct w)).get hfr, hmemU _ (valuationSubringInProof_130 w) _ (hIsAdmissibleEqHvalid w) (Option.some_get hfr).symm⟩ else hbmaxFinitePlace w with mfInProof
  have complexInProof_7 : ∀ w : FinitePlace F, Real.log 2 ≤ Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) := fun w => by
    have h1 := idealStrictBound w
    have h2 : (2 : ℝ) ≤ Ideal.absNorm w.maximalIdeal.asIdeal := by
      have : 1 < Ideal.absNorm w.maximalIdeal.asIdeal := by exact_mod_cast h1
      exact_mod_cast this
    exact Real.log_le_log (by norm_num) h2
  have hLogIdentity_349 : ∀ w : FinitePlace F, 0 ≤ Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) := fun w =>
    le_trans (Real.log_nonneg (by norm_num)) (complexInProof_7 w)
  set T : FinitePlace F → ℝ := fun w => Real.log (w (J (idealValuationSubring_2 w))) -
    if ∃ i, w (sizeInProof_5 (idealValuationSubring_2 w) i) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0 with hTdef
  set Bd : FinitePlace F → ℝ := fun w =>
    if Δ.AevalEqnCondition eisensteinSeriesUpperHalfPlane w then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0 with logIdeal_15
  set matrixInProof_7 : FinitePlace F → ℝ := fun w =>
    (if w (L : F) < 1 then K1 * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) +
      -Real.log (w (memUnionLeft_2 : F)) with logInProof_197
  have hNeDistinct_15 : (memUnionLeft_2 : F) ≠ 0 := by exact_mod_cast hProdPosIdentity_6.ne'
  have hNBound_6 : ∀ w : FinitePlace F, 0 < w (memUnionLeft_2 : F) := fun w => FinitePlace.pos_iff.2 hNeDistinct_15
  have hMatrixIdentity_61 : ∀ w, 0 ≤ matrixInProof_7 w := fun w => by
    have h1 : Real.log (w (memUnionLeft_2 : F)) ≤ 0 := Real.log_nonpos (hNBound_6 w).le (submoduleLeOne w _)
    have h2 : 0 ≤ (if w (L : F) < 1 then K1 * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) := by
      split_ifs
      · exact mul_nonneg hByIdentity_355 (hLogIdentity_349 w)
      · exact le_rfl
    simp only [logInProof_197]
    linarith
  have castInProof_95 : ∀ (a : AbsoluteValue F ℝ) (β : Fin U.card), (∀ γ, a (J γ) ≤ a (J β)) → ∀ i,
      a (mulIdentityEqMatrix i) * a (z.val (f i)) ≤ CardBoxCondition i * a (J β) ^ m := by
    intro a β hβ i
    refine (hCB i F z (hMemUnionLeft i) a).trans ?_
    gcongr
    refine ciSup_le fun γ => ?_
    rw [hIoiIdentity, map_pow]
    exact pow_le_pow_left₀ (AbsoluteValue.nonneg _ _) (hβ γ) m
  have hinf : ∀ v : InfinitePlace F, Real.log (⨆ i, v (z.val (f i))) ≤ m * Real.log (v (J (aI v))) + Real.log affineHeightIdeal := by
    intro v
    refine (logBound_116 v.1 (fun i => z.val (f i)) hMfDistinct one_pos hAddNonnegIdentity_3 (v.pos_iff.2 (hJne _)) m fun i => ?_).trans
      (by simp only [Real.log_one, sub_zero]; linarith)
    have h1 := castInProof_95 v.1 (aI v) (haI v) i
    have h2 : (1 : ℝ) ≤ v.1 (mulIdentityEqMatrix i) := by
      rw [show v.1 (mulIdentityEqMatrix i : F) = v (mulIdentityEqMatrix i : F) from rfl, nIdentity_6]
      exact_mod_cast hNB i
    have h3 : 0 ≤ v.1 (z.val (f i)) := AbsoluteValue.nonneg _ _
    have h4 : 0 ≤ v.1 (J (aI v)) ^ m := pow_nonneg (AbsoluteValue.nonneg _ _) m
    calc 1 * v.1 (z.val (f i)) ≤ v.1 (mulIdentityEqMatrix i) * v.1 (z.val (f i)) := by gcongr
      _ ≤ CardBoxCondition i * v.1 (J (aI v)) ^ m := h1
      _ ≤ affineHeightIdeal * v.1 (J (aI v)) ^ m := by gcongr; exact hMemUnionLeft_4 i
  have hfin : ∀ w : FinitePlace F, Real.log (⨆ i, w (z.val (f i))) ≤ m * T w + m * Bd w + matrixInProof_7 w := by
    intro w
    have hLogEqBy_304 : Real.log (w (J (idealValuationSubring_2 w))) - Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ T w := by
      simp only [hTdef]
      split_ifs <;> linarith [hLogIdentity_349 w]
    have hByIdentity_92 : 0 ≤ Bd w := by
      simp only [logIdeal_15]
      split_ifs
      exacts [hLogIdentity_349 w, le_rfl]
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    by_cases hfr : (fieldIdentity Δ P (padicIntDistinct w)).isSome
    · obtain ⟨u, hu⟩ : ∃ u, fieldIdentity Δ P (padicIntDistinct w) = some u := Option.isSome_iff_exists.1 hfr
      have hgetImpl : (fieldIdentity Δ P (padicIntDistinct w)).get hfr = u := Option.some_injective _ (by rw [Option.some_get, hu])
      have hbIImpl : mvPolynomialEqDet (idealValuationSubring_2 w) = u := by simp [mfInProof, hfr, cardInProof_150, hgetImpl]
      have hMem_22 : ∀ a ∈ isAdmissibleUnitUniv Δ P ι m f (padicIntDistinct w), a ∈ z.A ∧ w (z.val a) ≤ 1 := fun a ha =>
        ⟨iterateAttributeLe _ (valuationSubringInProof_130 w) a ha, (hProdEqBy_2 w a (iterateAttributeLe _ (valuationSubringInProof_130 w) a ha)).1.1 (valuationSubringInProof_129 w a ha)⟩
      have hLogBound_49 : ∀ b ∈ subringSubringExt Δ P (padicIntDistinct w), b ∈ z.A ∧ w (z.val b) < 1 := fun b hb =>
        ⟨mBImpl _ (valuationSubringInProof_130 w) b hb, (hProdEqBy_2 w b (mBImpl _ (valuationSubringInProof_130 w) b hb)).2.1 (valuationSubringInProof_128 w b hb)⟩
      have hMatrixDetIdentity_16 : ι (P.matrixDet u) ∈ z.A := hbIImpl ▸ prodApply (idealValuationSubring_2 w)
      have hMatrixDetIdentity_9 : (ι (P.matrixDet u))⁻¹ ∈ z.A := hbIImpl ▸ hLeSupRightIdentity_2 (idealValuationSubring_2 w)
      have key := finitePlaceLeLog Δ P ι m f z w (padicIntDistinct w) u (hIsAdmissibleEqHvalid w) hu hk hMem_22 hLogBound_49 memSupportIffCoeffSum hMfDistinct hMatrixDetIdentity_16 hMatrixDetIdentity_9 valuationBound hMem_32 matrixSumApply
      have hT : T w = Real.log (w (z.val (ι (P.matrixDet u)))) -
          if ∃ i, w (z.val (ι (u i))) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0 := by
        simp only [hTdef, hJdef, sizeCard, hbIImpl]
      rw [hT]
      linarith [hMatrixIdentity_61 w]
    · have hFrMembership : fieldIdentity Δ P (padicIntDistinct w) = none := Option.not_isSome_iff_eq_none.1 hfr
      obtain ⟨n, hn⟩ := cEqInteger Δ P hFrMembership
      have hbIImpl : idealValuationSubring_2 w = hbmaxFinitePlace w := by simp [mfInProof, hfr]
      have hnB : ((n + 2 : ℕ) : K) ∈ subringSubringExt Δ P (padicIntDistinct w) := by
        have hvImpl := hIsAdmissibleEqHvalid w
        rw [hn] at hvImpl ⊢
        simp [subringSubringExt, unitSmall, hvImpl]
      have hnA := mBImpl _ (valuationSubringInProof_130 w) _ hnB
      have hn1 : w (z.val ((n + 2 : ℕ) : K)) < 1 := (hProdEqBy_2 w _ hnA).2.1 (valuationSubringInProof_128 w _ hnB)
      have hvalImpl : z.val ((n + 2 : ℕ) : K) = ((n + 2 : ℕ) : F) := by
        have := hk ((n + 2 : ℕ) : k)
        simpa only [map_natCast] using this
      rw [hvalImpl] at hn1
      have hL1Impl : w (L : F) < 1 := by
        have hmem : padicIntDistinct w ∈ s := valuationSubringInProof_130 w
        have h2 : monicCondition_3 (padicIntDistinct w) = n + 2 := by rw [hn]; rfl
        rw [hL, ← Finset.mul_prod_erase s _ hmem, Nat.cast_mul, map_mul, h2]
        have h1 : w ((∏ c ∈ s.erase (padicIntDistinct w), monicCondition_3 c : ℕ) : F) ≤ 1 := submoduleLeOne w _
        have h3 : 0 ≤ w ((n + 2 : ℕ) : F) := apply_nonneg w _
        calc w ((n + 2 : ℕ) : F) * w ((∏ c ∈ s.erase (padicIntDistinct w), monicCondition_3 c : ℕ) : F)
            ≤ w ((n + 2 : ℕ) : F) * 1 := mul_le_mul_of_nonneg_left h1 h3
          _ < 1 := by rwa [mul_one]
      have hbdImpl : ∀ i, w (memUnionLeft_2 : F) * w (z.val (f i)) ≤ affineHeightIdeal * w (J (hbmaxFinitePlace w)) ^ m := by
        intro i
        have h1 := castInProof_95 w.1 (hbmaxFinitePlace w) (hbmax w) i
        have h2 : w (memUnionLeft_2 : F) ≤ w (mulIdentityEqMatrix i : F) := by
          rw [hInfinitePlaceEqBy, ← Finset.mul_prod_erase Finset.univ mulIdentityEqMatrix (Finset.mem_univ i), Nat.cast_mul, map_mul]
          have h4 := submoduleLeOne w (∏ j ∈ Finset.univ.erase i, mulIdentityEqMatrix j)
          have h5 : 0 ≤ w (mulIdentityEqMatrix i : F) := apply_nonneg w _
          calc w (mulIdentityEqMatrix i : F) * w ((∏ j ∈ Finset.univ.erase i, mulIdentityEqMatrix j : ℕ) : F) ≤ w (mulIdentityEqMatrix i : F) * 1 :=
                mul_le_mul_of_nonneg_left h4 h5
            _ = w (mulIdentityEqMatrix i : F) := mul_one _
        have h6Impl : 0 ≤ w (z.val (f i)) := apply_nonneg w _
        have h7 : 0 ≤ w (J (hbmaxFinitePlace w)) ^ m := pow_nonneg (apply_nonneg w _) m
        calc w (memUnionLeft_2 : F) * w (z.val (f i)) ≤ w (mulIdentityEqMatrix i : F) * w (z.val (f i)) :=
              mul_le_mul_of_nonneg_right h2 h6Impl
          _ ≤ CardBoxCondition i * w (J (hbmaxFinitePlace w)) ^ m := h1
          _ ≤ affineHeightIdeal * w (J (hbmaxFinitePlace w)) ^ m := mul_le_mul_of_nonneg_right (hMemUnionLeft_4 i) h7
      have key := logBound_116 w.1 (fun i => z.val (f i)) hMfDistinct (hNBound_6 w) hAddNonnegIdentity_3 (w.pos_iff.2 (hJne _)) m hbdImpl
      have hLogEqBy_220 : Real.log affineHeightIdeal ≤ Real.log affineHeightIdeal / Real.log 2 * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) := by
        have h2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
        rw [div_mul_eq_mul_div, le_div_iff₀ h2]
        exact mul_le_mul_of_nonneg_left (complexInProof_7 w) (Real.log_nonneg hByIdentity_536)
      have hEx : matrixInProof_7 w = K1 * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) + -Real.log (w (memUnionLeft_2 : F)) := by
        simp only [logInProof_197, hL1Impl, ↓reduceIte]
      rw [hbIImpl] at hLogEqBy_304
      have e1 : (m : ℝ) * (Real.log (w (J (hbmaxFinitePlace w))) - Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) ≤ m * T w :=
        mul_le_mul_of_nonneg_left hLogEqBy_304 hm0
      have e2 : 0 ≤ (m : ℝ) * Bd w := mul_nonneg hm0 hByIdentity_92
      have e3Impl : K1 * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) = m * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) +
          Real.log affineHeightIdeal / Real.log 2 * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) := by
        rw [hK1]; ring
      have e4 : (m : ℝ) * (Real.log (w (J (hbmaxFinitePlace w))) - Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) =
          m * Real.log (w (J (hbmaxFinitePlace w))) - m * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) := mul_sub _ _ _
      have keyImpl : Real.log (⨆ i, w (z.val (f i))) ≤
          Real.log affineHeightIdeal + m * Real.log (w (J (hbmaxFinitePlace w))) - Real.log (w (memUnionLeft_2 : F)) := key
      rw [hEx]
      linarith
  have coefficientNormInProof : T.support.Finite := by
    rw [hTdef]
    convert finitePlaceNeLog J sizeInProof_5 hJne hUne idealValuationSubring_2
  have hSupportEqFinitePlace : Bd.support.Finite := (finitePlace_14 Δ eisensteinSeriesUpperHalfPlane hyneImpl hAevalDistinct_2).subset fun w hw => by
    by_contra hb
    simp only [Set.mem_ofPred_eq] at hb
    exact hw (by simp only [logIdeal_15, hb, ↓reduceIte])
  have hE1 : (fun w : FinitePlace F => if w (L : F) < 1 then
      K1 * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0).support.Finite :=
    (finitePlaceStrictBound_2 (F := F) L hProdPosIdentity_5).subset fun w hw => by
      by_contra hc
      simp only [Set.mem_ofPred_eq] at hc
      exact hw (by simp only [hc, ↓reduceIte])
  have hE2Impl : (fun w : FinitePlace F => -Real.log (w (memUnionLeft_2 : F))).support.Finite :=
    (FinitePlace.hasFiniteMulSupport hNeDistinct_15).subset fun w hw => by
      by_contra hc
      apply hw
      have : w (memUnionLeft_2 : F) = 1 := by simpa [Function.mem_mulSupport] using hc
      simp [this]
  have hMatrixEqUnion : matrixInProof_7.support.Finite := (hE1.union hE2Impl).subset (Function.support_add _ _)
  have hMulLeT : (fun w => (m : ℝ) * T w).support.Finite := coefficientNormInProof.subset (Function.support_mul_subset_right _ _)
  have hmBImpl : (fun w => (m : ℝ) * Bd w).support.Finite := hSupportEqFinitePlace.subset (Function.support_mul_subset_right _ _)
  have hSupportIdentity_18 : (fun w => (m : ℝ) * T w + m * Bd w).support.Finite :=
    (hMulLeT.union hmBImpl).subset (Function.support_add _ _)
  have hsupp : (fun w => m * T w + m * Bd w + matrixInProof_7 w).support.Finite :=
    (hSupportIdentity_18.union hMatrixEqUnion).subset (Function.support_add _ _)
  have hx : (fun i => z.val (f i)) ≠ 0 := fun h0 => hMfDistinct (congr_fun h0 0)
  refine ⟨aI, idealValuationSubring_2, (heightLeMult hx _ _ hsupp hinf hfin).trans ?_⟩
  have hfsImpl : infinitePlaceMult J sizeInProof_5 aI idealValuationSubring_2 = ∑ v : InfinitePlace F, v.mult * Real.log (v (J (aI v))) + ∑ᶠ w, T w := by
    unfold infinitePlaceMult
    rw [hTdef]
    try congr!
  have hbc : Δ.heightOneSpectrumValuation_4 eisensteinSeriesUpperHalfPlane = ∑ᶠ w, Bd w := by
    simp only [ModelCountSizeEqnData.heightOneSpectrumValuation_4, logIdeal_15, finsum_eq_if]
  have hsum : ∑ᶠ w, ((m : ℝ) * T w + m * Bd w + matrixInProof_7 w) = m * ∑ᶠ w, T w + m * ∑ᶠ w, Bd w + ∑ᶠ w, matrixInProof_7 w := by
    rw [finsum_add_distrib hSupportIdentity_18 hMatrixEqUnion, finsum_add_distrib hMulLeT hmBImpl, mul_finsum, mul_finsum]
  have hLEqLog := finitePlaceLeFinrank_2 (F := F) L hProdPosIdentity_5
  have hMatrixEqBy_46 : ∑ᶠ w, matrixInProof_7 w ≤ K1 * (finrank ℚ F * Real.log L) + finrank ℚ F * Real.log memUnionLeft_2 := by
    simp only [logInProof_197]
    rw [finsum_add_distrib hE1 hE2Impl, finitePlaceEqFinrank_5 memUnionLeft_2 hProdPosIdentity_6]
    have : ∑ᶠ w : FinitePlace F, (if w (L : F) < 1 then K1 * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) =
        K1 * ∑ᶠ (w : FinitePlace F) (_ : w (L : F) < 1), Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) := by
      rw [mul_finsum]
      refine finsum_congr fun w => ?_
      rw [finsum_eq_if]
      split_ifs <;> simp
    rw [this]
    have := mul_le_mul_of_nonneg_left hLEqLog hByIdentity_355
    linarith
  have hm : (∑ v : InfinitePlace F, (v.mult : ℝ)) = finrank ℚ F := by exact_mod_cast InfinitePlace.sum_mult_eq
  have hInfinitePlaceMult : ∑ v : InfinitePlace F, (v.mult : ℝ) * (m * Real.log (v (J (aI v))) + Real.log affineHeightIdeal) =
      m * ∑ v : InfinitePlace F, v.mult * Real.log (v (J (aI v))) + Real.log affineHeightIdeal * finrank ℚ F := by
    rw [← hm, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [hsum, hInfinitePlaceMult, hfsImpl, hbc]
  have e1 : (Real.log affineHeightIdeal + K1 * Real.log L + Real.log memUnionLeft_2) * finrank ℚ F =
      Real.log affineHeightIdeal * finrank ℚ F + K1 * (finrank ℚ F * Real.log L) + finrank ℚ F * Real.log memUnionLeft_2 := by ring
  have e2 : (m : ℝ) * (∑ v : InfinitePlace F, v.mult * Real.log (v (J (aI v))) + ∑ᶠ w, T w) =
      m * ∑ v : InfinitePlace F, v.mult * Real.log (v (J (aI v))) + m * ∑ᶠ w, T w := mul_add _ _ _
  rw [e1, e2]
  linarith

end Arithmetic.BombieriLang
