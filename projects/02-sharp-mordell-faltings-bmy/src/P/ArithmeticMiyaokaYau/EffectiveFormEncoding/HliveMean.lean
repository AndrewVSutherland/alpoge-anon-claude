import P.ArithmeticMiyaokaYau.EffectiveFormEncoding.ProjEncode
import P.ArithmeticMiyaokaYau.EffectiveFormEncoding.MvPolynomialIdentity
import P.ArithmeticMiyaokaYau.EffectiveFormEncoding.DivOrd

noncomputable section
namespace Arithmetic.EffectiveFormImpl
open FunctionFieldCurves DivOrdTheory
open scoped NNReal Classical IntermediateField

theorem hliveMean : TopConditionCondition_2 := by
  intro IsDomainHenselianLocalRingCondition SubmoduleCompletionIterateCondition hlive_2 L Ω _ _ _ τ hB r x hlive hlt
  have ExpSpanBoundCondition := SubmoduleCompletionIterateCondition.mean L Ω τ hB
  haveI := hB.char
  haveI : CharZero Ω := (RingHom.charZero_iff (algebraMap L Ω).injective).1 hB.char
  obtain ⟨N, -, hxNImpl, -⟩ := ExpSpanBoundCondition.level arithmeticEffectiveForm_14 ((Finset.range (2 * r)).image x)
  have hmem : ∀ i, i < 2 * r → x i ∈ N.1 := fun i hi =>
    hxNImpl _ (Finset.mem_image_of_mem x (Finset.mem_range.2 hi))
  have hAlgebraMapMemIdentity : τ ∈ N.1 := N.1.algebraMap_mem ⟨τ, IntermediateField.mem_adjoin_simple_self L τ⟩
  obtain ⟨hPolynomialMembership, π, -, -, hordImpl, spanUniv_33, -⟩ := ExpSpanBoundCondition.maximalIdealEqLog N
  haveI := hPolynomialMembership
  obtain ⟨spanToList, hsN⟩ : ∃ spanToList : Fin r → N.1, ∀ i, (spanToList i : Ω) = x (2 * (i : ℕ)) :=
    ⟨fun i => ⟨x (2 * (i : ℕ)), hmem _ (by have := i.2; omega)⟩, fun i => rfl⟩
  obtain ⟨matrixGt_3, hNormEqLtOfLeOfLt⟩ : ∃ matrixGt_3 : Fin r → N.1, ∀ i, (matrixGt_3 i : Ω) = x (2 * (i : ℕ) + 1) :=
    ⟨fun i => ⟨x (2 * (i : ℕ) + 1), hmem _ (by have := i.2; omega)⟩, fun i => rfl⟩
  obtain ⟨htlInProof, hHtl_2⟩ : ∃ htlInProof : N.1, (htlInProof : Ω) = τ := ⟨⟨τ, hAlgebraMapMemIdentity⟩, rfl⟩
  have inlInProof_57 : τ ≠ 0 := fun h => hB.trans (by rw [h]; exact isAlgebraic_zero)
  have hHtl : htlInProof ≠ 0 := fun h => inlInProof_57 (by rw [← hHtl_2, h]; rfl)
  have hs : ∃ i, spanToList i ≠ 0 := by
    obtain ⟨i, hi, hx⟩ := hlive.1
    refine ⟨⟨i, hi⟩, fun h0 => hx ?_⟩
    have := hsN ⟨i, hi⟩
    rw [h0] at this
    exact this.symm
  have ht : ∃ i, matrixGt_3 i ≠ 0 := by
    obtain ⟨i, hi, hx⟩ := hlive.2
    refine ⟨⟨i, hi⟩, fun h0 => hx ?_⟩
    have := hNormEqLtOfLeOfLt ⟨i, hi⟩
    rw [h0] at this
    exact this.symm
  obtain ⟨DsImpl, hDs⟩ : ∃ D : EqnLocallyOpensToBaseData L N.1, ∀ P, D P = supValuationIdentity spanToList hs P :=
    ⟨Finsupp.ofSupportFinite _ (supportInProof_3 (k := L) IsDomainHenselianLocalRingCondition spanToList hs), fun P => rfl⟩
  obtain ⟨Dt, hDt⟩ : ∃ D : EqnLocallyOpensToBaseData L N.1, ∀ P, D P = supValuationIdentity matrixGt_3 ht P :=
    ⟨Finsupp.ofSupportFinite _ (supportInProof_3 (k := L) IsDomainHenselianLocalRingCondition matrixGt_3 ht), fun P => rfl⟩
  have hpτ : (Function.support fun P : PlaceImpl L N.1 => max 0 (-P.valuationIdentity htlInProof)).Finite :=
    (IsDomainHenselianLocalRingCondition.ratFunc_4 L N.1 htlInProof hHtl).subset fun P hP h0 => hP (by simp [h0])
  obtain ⟨hMaxValuationIdentity, hPMemSubmoduleDep⟩ : ∃ D : EqnLocallyOpensToBaseData L N.1, ∀ P, D P = max 0 (-P.valuationIdentity htlInProof) :=
    ⟨Finsupp.ofSupportFinite _ hpτ, fun P => rfl⟩
  have hfr : (0 : ℝ) < Module.finrank L⟮τ⟯ N.1 := by
    haveI := N.2
    exact_mod_cast Module.finrank_pos
  have hlm : ∀ (a : Fin r → N.1) (h : ∃ i, a i ≠ 0) (D : EqnLocallyOpensToBaseData L N.1), (∀ P, D P = supValuationIdentity a h P) →
      valGt L τ (fun i => (a i : Ω)) = (D.asIdealEqP : ℝ) / Module.finrank L⟮τ⟯ N.1 := by
    intro a h D hD
    obtain ⟨ψ, hψ, hψs⟩ := sumIdentity_267 D
    have e : (fun b : FieldPointAbsoluteValueStrictData L τ => Real.log (⨆ i, (b.1 (a i : Ω) : ℝ))) = fun b => ψ (π b) * b.mvPolynomialIdentity N :=
      funext fun b => by rw [hψ, hD]; exact logEqMul ExpSpanBoundCondition N π hordImpl a h b
    show eNNRealLeBall (fun b : FieldPointAbsoluteValueStrictData L τ => Real.log (⨆ i, (b.1 (a i : Ω) : ℝ))) = _
    rw [e, (spanUniv_33 ψ).2, hψs]
    rfl
  have mvPolynomialSubring : (fun i : Fin r => x (2 * (i : ℕ))) = fun i => (spanToList i : Ω) := funext fun i => (hsN i).symm
  have etaleLam : (fun i : Fin r => x (2 * (i : ℕ) + 1)) = fun i => (matrixGt_3 i : Ω) := funext fun i => (hNormEqLtOfLeOfLt i).symm
  rw [mvPolynomialSubring, etaleLam, hlm spanToList hs DsImpl hDs, hlm matrixGt_3 ht Dt hDt] at hlt
  have hdegImpl : DsImpl.asIdealEqP < Dt.asIdealEqP := by
    have := (div_lt_div_iff_of_pos_right hfr).1 hlt
    exact_mod_cast this
  obtain ⟨n, hn1, hn'⟩ : ∃ n : ℕ, 1 ≤ n ∧ hMaxValuationIdentity.asIdealEqP + 2 * (genusImpl L N.1 : ℤ) + 3 ≤ (n : ℤ) :=
    ⟨(hMaxValuationIdentity.asIdealEqP + 2 * (genusImpl L N.1 : ℤ) + 2).toNat + 1, by omega, by
      have := Int.self_le_toNat (hMaxValuationIdentity.asIdealEqP + 2 * (genusImpl L N.1 : ℤ) + 2); push_cast; linarith⟩
  obtain ⟨E, hE⟩ : ∃ E : EqnLocallyOpensToBaseData L N.1, ∀ P, E P = n * Dt P - n * DsImpl P - hMaxValuationIdentity P :=
    ⟨n • Dt - n • DsImpl - hMaxValuationIdentity, fun P => by simp⟩
  have hFinrankEqBy_6 : E.asIdealEqP = n * Dt.asIdealEqP - n * DsImpl.asIdealEqP - hMaxValuationIdentity.asIdealEqP := by
    unfold EqnLocallyOpensToBaseData.asIdealEqP
    have hsub : ∀ D ∈ [E, Dt, DsImpl, hMaxValuationIdentity], D.support ⊆ DsImpl.support ∪ Dt.support ∪ hMaxValuationIdentity.support ∪ E.support := by
      intro D hD P hP
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hD
      rcases hD with rfl | rfl | rfl | rfl <;> simp [hP]
    rw [supportIdentity_6 E (hsub E (by simp)), supportIdentity_6 Dt (hsub Dt (by simp)), supportIdentity_6 DsImpl (hsub DsImpl (by simp)),
      supportIdentity_6 hMaxValuationIdentity (hsub hMaxValuationIdentity (by simp))]
    simp only [hE, Finset.sum_sub_distrib, Finset.mul_sum]
  have hLogEqBy_72 : 2 * (genusImpl L N.1 : ℤ) + 3 ≤ E.asIdealEqP := by
    rw [hFinrankEqBy_6]
    have h1 : DsImpl.asIdealEqP + 1 ≤ Dt.asIdealEqP := hdegImpl
    nlinarith [mul_nonneg (Nat.cast_nonneg n : (0 : ℤ) ≤ n) (sub_nonneg.2 h1)]
  have hderivLift := IsDomainHenselianLocalRingCondition.ratFunc_10 L N.1 E (by linarith)
  have hNeInProof : pImpl L E ≠ ⊥ := by
    intro h0
    rw [h0, finrank_bot] at hderivLift
    push_cast at hderivLift
    linarith
  obtain ⟨f, hByIdentity_54, rEqZero⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hNeInProof
  have hfo := (IsDomainHenselianLocalRingCondition.placeCondition L N.1 E f).1 hByIdentity_54
  have hint : ∀ (l i : Fin r) (e : ℕ), e ≤ 1 → x (2 * (l : ℕ) + 1) ≠ 0 →
      IsIntegral (Subring.closure (Set.range (algebraMap L Ω) ∪
        Set.range fun j : Fin r => x (2 * (j : ℕ) + 1) / x (2 * (l : ℕ) + 1)))
        ((f : Ω) * x (2 * (i : ℕ)) ^ n * τ ^ e / x (2 * (l : ℕ) + 1) ^ n) := by
    intro l i e he htlImpl
    have htl' : matrixGt_3 l ≠ 0 := fun h0 => htlImpl (by rw [← hNormEqLtOfLeOfLt l, h0]; rfl)
    rw [← mem_integralClosure_iff, ← Subalgebra.mem_toSubring, ← iInf_valuationSubring_superset,
      Subring.mem_iInf]
    rintro ⟨V, hV⟩
    have hy : algebraMap N.1 Ω (f * spanToList i ^ n * htlInProof ^ e / matrixGt_3 l ^ n) =
        (f : Ω) * x (2 * (i : ℕ)) ^ n * τ ^ e / x (2 * (l : ℕ) + 1) ^ n := by
      rw [map_div₀, map_mul, map_mul, map_pow, map_pow, map_pow]
      show (f : Ω) * (spanToList i : Ω) ^ n * (htlInProof : Ω) ^ e / (matrixGt_3 l : Ω) ^ n = _
      rw [hsN i, hNormEqLtOfLeOfLt l, hHtl_2]
    rw [← hy]
    show algebraMap N.1 Ω (f * spanToList i ^ n * htlInProof ^ e / matrixGt_3 l ^ n) ∈ V
    rw [← ValuationSubring.mem_comap]
    by_cases hW : V.comap (algebraMap N.1 Ω) = ⊤
    · rw [hW]
      exact ValuationSubring.mem_top _
    have hk : ∀ c : L, algebraMap L N.1 c ∈ V.comap (algebraMap N.1 Ω) := fun c => by
      rw [ValuationSubring.mem_comap]
      have e : algebraMap N.1 Ω (algebraMap L N.1 c) = algebraMap L Ω c := rfl
      rw [e]
      exact hV (Or.inl ⟨c, rfl⟩)
    let P : PlaceImpl L N.1 := ⟨V.comap (algebraMap N.1 Ω), hk, hW⟩
    show f * spanToList i ^ n * htlInProof ^ e / matrixGt_3 l ^ n ∈ P.R
    rw [IsDomainHenselianLocalRingCondition.placeCondition_2 L N.1 P]
    unfold PlaceImpl.oneLeFinrank
    by_cases hsi : spanToList i = 0
    · left
      rw [hsi, zero_pow (by omega), mul_zero, zero_mul, zero_div]
    right
    have logHeightLeNum : ∀ j, matrixGt_3 j ≠ 0 → P.valuationIdentity (matrixGt_3 l) ≤ P.valuationIdentity (matrixGt_3 j) := by
      intro j hj
      have hFinrankEqMemRange : matrixGt_3 j / matrixGt_3 l ∈ P.R := by
        show matrixGt_3 j / matrixGt_3 l ∈ V.comap (algebraMap N.1 Ω)
        rw [ValuationSubring.mem_comap, map_div₀]
        have := hV (Or.inr ⟨j, rfl⟩)
        beta_reduce at this
        show (matrixGt_3 j : Ω) / (matrixGt_3 l : Ω) ∈ V
        rw [hNormEqLtOfLeOfLt j, hNormEqLtOfLeOfLt l]
        exact this
      have hgeImpl := (IsDomainHenselianLocalRingCondition.placeCondition_2 L N.1 P _).1 hFinrankEqMemRange
      unfold PlaceImpl.oneLeFinrank at hgeImpl
      rcases hgeImpl with h0 | h0
      · exact absurd h0 (div_ne_zero hj htl')
      · rw [valuationIdentityIdentity_2 IsDomainHenselianLocalRingCondition P hj htl'] at h0
        linarith
    have hfsImpl : f * spanToList i ^ n ≠ 0 := mul_ne_zero rEqZero (pow_ne_zero _ hsi)
    have hnum : f * spanToList i ^ n * htlInProof ^ e ≠ 0 := mul_ne_zero hfsImpl (pow_ne_zero _ hHtl)
    rw [valuationIdentityIdentity_2 IsDomainHenselianLocalRingCondition P hnum (pow_ne_zero _ htl'), orderIdentity_2 IsDomainHenselianLocalRingCondition P hfsImpl (pow_ne_zero _ hHtl),
      orderIdentity_2 IsDomainHenselianLocalRingCondition P rEqZero (pow_ne_zero _ hsi), orderIdentity_3 IsDomainHenselianLocalRingCondition P hsi, orderIdentity_3 IsDomainHenselianLocalRingCondition P hHtl, orderIdentity_3 IsDomainHenselianLocalRingCondition P htl']
    have h1 := hfo P
    unfold PlaceImpl.oneLeFinrank at h1
    rcases h1 with h1 | h1
    · exact absurd h1 rEqZero
    rw [hE, hDs, hDt, hPMemSubmoduleDep] at h1
    have h2 := valuationIdentityBound_9 spanToList hs P hsi
    have h3 : supValuationIdentity matrixGt_3 ht P ≤ -P.valuationIdentity (matrixGt_3 l) := mBound_15 matrixGt_3 ht P fun j hj => by
      have := logHeightLeNum j hj
      linarith
    have h4 : 0 ≤ max 0 (-P.valuationIdentity htlInProof) + (e : ℤ) * P.valuationIdentity htlInProof := by
      have hm1 := le_max_left (0 : ℤ) (-P.valuationIdentity htlInProof)
      have hm2Impl := le_max_right (0 : ℤ) (-P.valuationIdentity htlInProof)
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 he with rfl | rfl
      · push_cast; linarith
      · push_cast; linarith
    have h5 : (0 : ℤ) ≤ n * (supValuationIdentity spanToList hs P + P.valuationIdentity (spanToList i)) :=
      mul_nonneg (Nat.cast_nonneg _) (by linarith)
    have h6Impl : (0 : ℤ) ≤ n * (-P.valuationIdentity (matrixGt_3 l) - supValuationIdentity matrixGt_3 ht P) :=
      mul_nonneg (Nat.cast_nonneg _) (by linarith)
    nlinarith
  have hG : ∀ T : Fin r × Fin r × Fin 2, ∃ G : List L, x (2 * (T.1 : ℕ) + 1) ≠ 0 →
      IsIntegral (Subring.closure ((algebraMap L Ω) '' {a | a ∈ G} ∪
        Set.range fun j : Fin r => x (2 * (j : ℕ) + 1) / x (2 * (T.1 : ℕ) + 1)))
        ((f : Ω) * x (2 * (T.2.1 : ℕ)) ^ n * τ ^ (T.2.2 : ℕ) / x (2 * (T.1 : ℕ) + 1) ^ n) := by
    intro T
    by_cases htlImpl : x (2 * (T.1 : ℕ) + 1) = 0
    · exact ⟨[], fun h => absurd htlImpl h⟩
    · obtain ⟨G, hG⟩ := isIntegralMemUnion _ (hint T.1 T.2.1 T.2.2 (by have := T.2.2.2; omega) htlImpl)
      exact ⟨G, fun _ => hG⟩
  choose G hLe_48 using hG
  obtain ⟨univImage_41, hRingHomIdentity_9⟩ : ∃ univImage_41 : List L, ∀ T, ∀ a ∈ G T, a ∈ univImage_41 :=
    ⟨(Finset.univ : Finset (Fin r × Fin r × Fin 2)).toList.flatMap G, fun T a ha =>
      List.mem_flatMap.2 ⟨T, Finset.mem_toList.2 (Finset.mem_univ _), ha⟩⟩
  have hclImpl : ∀ l : ℕ, Subring.closure ((algebraMap L Ω) '' {a | a ∈ univImage_41} ∪
      Set.range fun j : Fin r => x (2 * (j : ℕ) + 1) / x (2 * l + 1)) ≤
      (Algebra.adjoin ℚ (Set.range fun u => if u % 2 = 0 then (fun i => algebraMap L Ω (univImage_41.getD i 0)) (u / 2)
        else aevalEqRange r x u / x (2 * l + 1))).toSubring := by
    intro l
    rw [Subring.closure_le]
    rintro w (⟨a, ha, rfl⟩ | ⟨j, rfl⟩)
    · obtain ⟨k, hk, hka⟩ := List.getElem_of_mem ha
      refine Algebra.subset_adjoin ⟨2 * k, ?_⟩
      have h1 : (2 * k) % 2 = 0 := by omega
      have h2 : 2 * k / 2 = k := by omega
      simp [h1, h2, List.getElem?_eq_getElem hk, hka]
    · refine Algebra.subset_adjoin ⟨2 * (j : ℕ) + 1, ?_⟩
      have h1 : (2 * (j : ℕ) + 1) % 2 = 1 := by omega
      have h2 : 2 * (j : ℕ) + 1 < 2 * r := by have := j.2; omega
      simp [h1, aevalEqRange, h2]
  have hcert : ∀ T : Fin r × Fin r × Fin 2, ∃ M : ℕ, x (2 * (T.1 : ℕ) + 1) ≠ 0 →
      MonicCondition M ((f : Ω) * x (2 * (T.2.1 : ℕ)) ^ n * τ ^ (T.2.2 : ℕ) / x (2 * (T.1 : ℕ) + 1) ^ n)
        (fun u => if u % 2 = 0 then (fun i => algebraMap L Ω (univImage_41.getD i 0)) (u / 2)
          else aevalEqRange r x u / x (2 * (T.1 : ℕ) + 1)) := by
    intro T
    by_cases htlImpl : x (2 * (T.1 : ℕ) + 1) = 0
    · exact ⟨0, fun h => absurd htlImpl h⟩
    have h2 := isIntegralInProof_17 (R₂ := Algebra.adjoin ℚ (Set.range fun u => if u % 2 = 0 then
        (fun i => algebraMap L Ω (univImage_41.getD i 0)) (u / 2) else aevalEqRange r x u / x (2 * (T.1 : ℕ) + 1)))
      Subtype.val_injective (fun a => ⟨⟨a.1, hclImpl _ (subringBound_16 _ (hRingHomIdentity_9 T) a.2)⟩, rfl⟩) (hLe_48 T htlImpl)
    obtain ⟨M, hM⟩ := (hlive_2.ex _ _).1 h2
    exact ⟨M, fun _ => hM⟩
  choose M hM using hcert
  refine ⟨n, Finset.univ.sup M, fun i => univImage_41.getD i 0, ?_⟩
  unfold MonicConditionCondition
  refine ⟨(f : Ω), fun h0 => rEqZero (Subtype.ext h0), fun l hl i hi e he => ?_⟩
  by_cases htlImpl : x (2 * l + 1) = 0
  · exact Or.inl htlImpl
  · exact Or.inr (hlive_2.mono (Finset.le_sup (Finset.mem_univ ((⟨l, hl⟩, ⟨i, hi⟩, ⟨e, by omega⟩) :
      Fin r × Fin r × Fin 2))) (hM (⟨l, hl⟩, ⟨i, hi⟩, ⟨e, by omega⟩) htlImpl))

end Arithmetic.EffectiveFormImpl
