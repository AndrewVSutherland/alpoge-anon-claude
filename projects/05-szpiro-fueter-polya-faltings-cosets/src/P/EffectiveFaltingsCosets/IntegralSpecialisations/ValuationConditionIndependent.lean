module
public import P.EffectiveFaltingsCosets.IntegralSpecialisations.ApplyNonnegDecideEqFalse
public import P.EffectiveFaltingsCosets.IntegralSpecialisations.MatrixDetLeLogHeight
public import P.EffectiveFaltingsCosets.IntegralSpecialisations.IsCMCondition
public import P.EffectiveFaltingsCosets.IntegralSpecialisations.InfinitePlaceEqLogHeight
public import P.EffectiveFaltingsCosets.IntegralSpecialisations.MultBound
public import P.EffectiveFaltingsCosets.IntegralSpecialisations.OneLeLog
public import P.EffectiveFaltingsCosets.IntegralSpecialisations.Integer
public import P.EffectiveFaltingsCosets.IntegralSpecialisations.FinitePlaceBound

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open NumberField Height Module MvPolynomial IsDedekindDomain Arithmetic.V Arithmetic.V.EffectiveForm UnivConditionCondition GCondition_4

namespace GCondition_4

variable {G : ℕ → ℕ} {g : ℕ} {γ k : Type} [Fintype γ] [Field k] [CharZero k] {c : γ → k} {r : ℕ} {ι : Type}
  {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : LogForms ρ} {K : Type} [Field K] [CharZero K] [Algebra k K]
  {o : Fin (r + 1)} {ξ : Fin (r + 1) → K} {Φ : ω.DerivDerivationVolumeMinorData o ξ} {U : Finset γ} {T : Finset (Fin (r + 1))}

private theorem algOfSizeDep_6 (hL : SizeCalculus.ModelCondition G) (hG : ValuationCondition G) (hΦ : Φ.GenCardCondition g c U T) {b : Fin (r + 1)}
    (hb : ξ b ≠ 0) (β : Fin (r + 1) → Bool) {u₀ : K} (minimalPeriodInProof : AlgOfSize (G^[2] g) (depInProof_14 c U ξ T) u₀)
    (t : Fin (r + 2)) : AlgOfSize (G^[2] g) (depInProof_14 c U ξ T) (encodeBound ξ b β u₀ t) := by
  refine Fin.cases ?_ (fun l => ?_) t
  · simpa [encodeBound] using minimalPeriodInProof
  · simpa [encodeBound] using (algOfSizeSizeZMod hL hG hΦ hb β l).2

private theorem logBound_542 {x y C : ℝ} (hx : 0 < x) (hy : 0 ≤ y) (h : x ≤ C * y) (hC : 0 < C) :
    Real.log x ≤ Real.log C + Real.log y := by
  have hy' : 0 < y := by
    rcases hy.lt_or_eq with hy' | hy'
    · exact hy'
    · rw [← hy', mul_zero] at h; linarith
  rw [← Real.log_mul hC.ne' hy'.ne']
  exact Real.log_le_log hx h

end GCondition_4

set_option maxHeartbeats 1000000 in
theorem valuationConditionIndependent : GCondition_4 := by
  intro G G' hJImpl hT g γ k _ _ _ c r ι ρ hρ ω K _ _ _ o ξ Φ U T hΦ F _ _ z hz a b
  classical
  have hG : ValuationCondition G := hJImpl.1
  have hL : SizeCalculus.ModelCondition G := hT.1
  obtain ⟨s, hs⟩ := hΦ.2.2.2.1
  have hlam := sumIdentity_243 s Φ.e hs
  have hn : Φ.n ≤ g := by
    have h1 := Φ.independent.fintype_card_le_finrank
    simp only [Fintype.card_fin, Module.finrank_fin_fun] at h1
    have := hΦ.2.1
    omega
  have hr : r + 1 ≤ g := by have := hΦ.2.1; omega
  have fwdInProof : ∀ {i : ℕ} {x : K}, i ≤ 99 → AlgOfSize (G^[i] g) (depInProof_14 c U ξ T) x →
      x ∈ z.A ∧ (x ≠ 0 → z.val x ≠ 0) := fun hi hx => hz _ (algOfSize hx (powBoundInProof_38 hJImpl hi g))
  have hg2 : g ≤ G^[2] g := powBoundInProof_6 hG (i := 0) (by norm_num) le_rfl
  have applyNonneg_2 : ξ o = 1 := Φ.mvPolynomialInProof_35.2.1
  have hEmptyIdentity : ω.Λ o = ∅ := Φ.mvPolynomialInProof_35.1
  have hzo : z.val (ξ o) = 1 := by rw [applyNonneg_2, UnivConditionCondition.valuationEqOne]
  have hCNotMemAdjoin : ∀ j, algebraMap k K (c j) ∈ z.A := fun j => (fwdInProof (i := 0) (by norm_num) (algOfSizeDep hΦ j)).1
  have hAMembership_2 : ∀ l, ξ l ∈ z.A := fun l => (fwdInProof (i := 0) (by norm_num) (algOfSize_10 hΦ l)).1
  have hABound_2 : ∀ b l, ξ b ≠ 0 → ξ l / ξ b ∈ z.A := fun b l hb =>
    (fwdInProof (i := 2) (by norm_num) (algOfSizeSizeZMod hL hG hΦ hb (fun _ => false) l).1).1
  have hJA : ∀ u₀ : Fin (r + 1) → (Fin (r + 1) → Bool) → K,
      (∀ b β, ξ b ≠ 0 → AlgOfSize (G^[2] g) (depInProof_14 c U ξ T) (u₀ b β)) →
      ∀ b β (τ : Fin Φ.n → Fin (r + 2)), ξ b ≠ 0 → matrixDet_9 Φ (fun m => encodeBound ξ b β (u₀ b β) (τ m)) ∈ z.A := by
    intro u₀ minimalPeriodInProof b β τ hb
    have h := algOfSizeDep_3 hL hG hΦ hg2 _ fun m => algOfSizeDep_6 hL hG hΦ hb β (minimalPeriodInProof b β hb) (τ m)
    rw [← Function.iterate_add_apply] at h
    exact (fwdInProof (by norm_num) h).1
  obtain ⟨hCardinalIdentity, hBcard⟩ := isCMConditionLePow (G := G) hG hΦ
  haveI : Fintype (IsCMCondition g Φ c U T) := Fintype.ofFinite _
  have hqA : ∀ β : IsCMCondition g Φ c U T, Φ.D β.1.2 β.1.1 / β.1.1 ∈ z.A := fun β =>
    (fwdInProof (i := 3) (by norm_num) (algOfSizeDep_4 hL hG hΦ le_rfl β.2.1 β.1.2).2).1
  have hMem_23 : ∀ β : IsCMCondition g Φ c U T, z.val β.1.1 ≠ 0 := fun β =>
    (fwdInProof (i := 0) (by norm_num) β.2.1).2 fun h => β.2.2 (by rw [h, map_zero])
  set src : Fin (r + 1) → (Fin (r + 1) → Bool) → Option (IsCMCondition g Φ c U T) → K :=
    fun b β p => p.elim (sizeZMod ξ b β o) fun p => p.1.1 with hsrc
  have hAlgOfSizeEqBy_27 : ∀ b β p, ξ b ≠ 0 → AlgOfSize (G^[2] g) (depInProof_14 c U ξ T) (src b β p) := by
    intro b β p hb
    rcases p with _ | p
    · exact (algOfSizeSizeZMod hL hG hΦ hb β o).2
    · exact algOfSize p.2.1 hg2
  set finSumFinEquivInProof_3 : Fin (r + 1) × (Fin (r + 1) → Bool) × (Fin Φ.n → Fin (r + 2)) × Option (IsCMCondition g Φ c U T) →
      Fin Φ.n → K := fun f m => encodeBound ξ f.1 f.2.1 (src f.1 f.2.1 f.2.2.2) (f.2.2.1 m) with encodeBoundSrc
  have hAlgOfSizeIdentity_60 : ∀ f, ξ f.1 ≠ 0 → ∀ m, AlgOfSize (G^[2] g) (depInProof_14 c U ξ T) (finSumFinEquivInProof_3 f m) := fun f hb m =>
    algOfSizeDep_6 hL hG hΦ hb f.2.1 (hAlgOfSizeEqBy_27 _ _ _ hb) _
  let Y := {f : Fin (r + 1) × (Fin (r + 1) → Bool) × (Fin Φ.n → Fin (r + 2)) × Option (IsCMCondition g Φ c U T) //
    ξ f.1 ≠ 0 ∧ matrixDet_9 Φ (finSumFinEquivInProof_3 f) ≠ 0}
  have hCardEqBy_33 : Fintype.card Y ≤ G^[20] g := by
    refine (Fintype.card_subtype_le _).trans ?_
    have hP : Fintype.card (IsCMCondition g Φ c U T) ≤ G^[3] g := by rw [← Nat.card_eq_fintype_card]; exact hBcard
    have h := cardBound_95 hG hr hn hP
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, Fintype.card_option]
    calc _ = (r + 1) * 2 ^ (r + 1) * (r + 2) ^ Φ.n * (Fintype.card (IsCMCondition g Φ c U T) + 1) := by ring
      _ ≤ _ := h
  have hyA : ∀ f : Y, ∀ m, z.val (finSumFinEquivInProof_3 f.1 m) ≠ 0 := fun f m =>
    (fwdInProof (i := 2) (by norm_num) (hAlgOfSizeIdentity_60 f.1 f.2.1 m)).2 fun h0 => f.2.2 (by
      unfold matrixDet_9
      exact Matrix.det_eq_zero_of_row_eq_zero m fun t => by simp [h0])
  have hLinearIndependentGt := matrixDetLeLogHeight hJImpl hT hΦ (Y := Y) (fun f => finSumFinEquivInProof_3 f.1) hCardEqBy_33
    (fun f m => algOfSize (hAlgOfSizeIdentity_60 f.1 f.2.1 m) (powBoundInProof_6 hG (by norm_num) le_rfl))
    (fun f => f.2.2) z hz
  set ν : AbsoluteValue F ℝ → ℝ := fun w => maxInProof_55 w fun j => z.val (algebraMap k K (c j)) with hν
  have onePoint_30 : ∀ w, 1 ≤ ν w := fun w => oneLeMax_5 w _
  have hInfinitePlace_20 : ∀ v : InfinitePlace F, ∃ f : Y,
      Real.log (v ((fun β : Option (IsCMCondition g Φ c U T) => β.elim 1 fun β => z.val (Φ.D β.1.2 β.1.1 / β.1.1)) (a v))) ≤
        Real.log ((((r : ℝ) + 2) * 2 ^ g * ν v.1 ^ g) ^ Φ.n) + Real.log (v (z.val (matrixDet_9 Φ (finSumFinEquivInProof_3 f.1)))) := by
    intro v
    have hK : 0 < (((r : ℝ) + 2) * 2 ^ g * ν v.1 ^ g) ^ Φ.n :=
      pow_pos (mul_pos (mul_pos (by positivity) (by positivity)) (pow_pos (by linarith [onePoint_30 v.1]) _)) _
    have key : ∀ (q : K) (p : Option (IsCMCondition g Φ c U T)) (J : Fin Φ.n → Fin (Φ.n + 1)),
        LamMatrixDetCondition Φ (comapEqValuation s) q (fun b β => src b β p) J → q ∈ z.A → z.val q ≠ 0 →
        ∃ f : Y, v (z.val q) ≤ (((r : ℝ) + 2) * 2 ^ g * ν v.1 ^ g) ^ Φ.n * v (z.val (matrixDet_9 Φ (finSumFinEquivInProof_3 f.1))) := by
      intro q p J hq hValuationEqLtOfNotGe hq0Impl
      obtain ⟨b', β', τ, hb', hle⟩ := matrixLeadLeCard hρ Φ s c g hΦ.2.2.1 z hCNotMemAdjoin hAMembership_2 hABound_2 q _ J hq hValuationEqLtOfNotGe
        (hJA _ fun b β hb => hAlgOfSizeEqBy_27 b β p hb) v
      have hJ0Impl : matrixDet_9 Φ (fun m => encodeBound ξ b' β' (src b' β' p) (τ m)) ≠ 0 := by
        intro h
        rw [h, UnivConditionCondition.valueEqZero_2, map_zero, mul_zero] at hle
        exact (not_le.2 (InfinitePlace.pos_iff.2 hq0Impl)) hle
      exact ⟨⟨(b', β', τ, p), hb', hJ0Impl⟩, hle⟩
    by_cases hc : ∃ β, a v = some β ∧ z.val (Φ.D β.1.2 β.1.1 / β.1.1) ≠ 0
    · obtain ⟨β, hβ, hNeInProof⟩ := hc
      obtain ⟨f, hf⟩ := key _ (some β) _ (lamEqSucc hρ Φ (comapEqValuation s) hlam β.1.1 β.1.2) (hqA β) hNeInProof
      refine ⟨f, ?_⟩
      simp only [hβ, Option.elim]
      exact logBound_542 (InfinitePlace.pos_iff.2 hNeInProof) (apply_nonneg v _) hf hK
    · have hLogNonneg : Real.log (v ((fun β : Option (IsCMCondition g Φ c U T) =>
          β.elim 1 fun β => z.val (Φ.D β.1.2 β.1.1 / β.1.1)) (a v))) = 0 := by
        rcases hav : a v with _ | β
        · simp
        · have h0 : z.val (Φ.D β.1.2 β.1.1 / β.1.1) = 0 := by
            by_contra h
            exact hc ⟨β, hav, h⟩
          simp [h0]
      obtain ⟨f, hf⟩ := key 1 none Fin.succ (lamSucc hρ Φ (comapEqValuation s) hlam _) (one_mem _)
        (by rw [UnivConditionCondition.valuationEqOne]; exact one_ne_zero)
      refine ⟨f, ?_⟩
      rw [hLogNonneg]
      rw [UnivConditionCondition.valuationEqOne, map_one] at hf
      have := logBound_542 one_pos (apply_nonneg v _) hf hK
      rwa [Real.log_one] at this
  have inlInr : ∀ w : FinitePlace F, 0 ≤ Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) := fun w =>
    Real.log_nonneg (by exact_mod_cast (HeightOneSpectrum.one_lt_absNorm w.maximalIdeal).le)
  have hFinitePlace_15 : ∀ (w : FinitePlace F) (p p' q' : Prop) [Decidable p] [Decidable p'] [Decidable q'],
      (p → p' ∨ q') → (if p then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) ≤
        (if p' then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) +
          (if q' then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) := by
    intro w p p' q' _ _ _ h
    have := inlInr w
    by_cases hp : p
    · rw [if_pos hp]
      rcases h hp with h' | h'
      · rw [if_pos h']; split_ifs <;> linarith
      · rw [if_pos h' (c := q')]; split_ifs <;> linarith
    · rw [if_neg hp]; split_ifs <;> linarith
  set PbImpl : FinitePlace F → Prop := fun w => ∀ o', ω.Λ o' = ∅ → ∃ j, w (z.val (ξ o')) < w (z.val (ξ j)) with hPb
  have hdmemInProof_2 : ∀ w : FinitePlace F, ∃ f : Y,
      Real.log (w ((fun β : Option (IsCMCondition g Φ c U T) => β.elim 1 fun β => z.val (Φ.D β.1.2 β.1.1 / β.1.1)) (b w))) -
          (if ∃ t, w ((fun (β : Option (IsCMCondition g Φ c U T)) (_ : Unit) => β.elim 1 fun β => z.val β.1.1) (b w) t) ≠ 1
            then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) ≤
        Real.log (ν w.1 ^ (g * Φ.n)) + (Real.log (w (z.val (matrixDet_9 Φ (finSumFinEquivInProof_3 f.1)))) -
          (if ∃ t, w (z.val (finSumFinEquivInProof_3 f.1 t)) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0)) +
          (if PbImpl w then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) := by
    intro w
    have hK : 0 < ν w.1 ^ (g * Φ.n) := pow_pos (by linarith [onePoint_30 w.1]) _
    have key : ∀ (q : K) (p : Option (IsCMCondition g Φ c U T)) (J : Fin Φ.n → Fin (Φ.n + 1)),
        LamMatrixDetCondition Φ (comapEqValuation s) q (fun b β => src b β p) J → q ∈ z.A → z.val q ≠ 0 →
        ∃ (f : Y) (b' : Fin (r + 1)) (β' : Fin (r + 1) → Bool),
          (∀ m, w (z.val (finSumFinEquivInProof_3 f.1 m)) ≠ 1 → w (z.val (src b' β' p)) ≠ 1 ∨ PbImpl w) ∧
          (∀ l, w (z.val (sizeZMod ξ b' β' l)) ≠ 1 → PbImpl w) ∧
          Real.log (w (z.val q)) ≤ Real.log (ν w.1 ^ (g * Φ.n)) + Real.log (w (z.val (matrixDet_9 Φ (finSumFinEquivInProof_3 f.1)))) := by
      intro q p J hq hValuationEqLtOfNotGe hq0Impl
      obtain ⟨b', β', τ, hb', hle, hunit⟩ := matrixLeadLeInl hρ Φ s c g hΦ.2.2.1 z hCNotMemAdjoin hAMembership_2 hABound_2 q _ J hq
        hValuationEqLtOfNotGe (hJA _ fun b β hb => hAlgOfSizeEqBy_27 b β p hb) w
      have hConstantCoeffEqZero_2 : 0 < w (z.val q) := FinitePlace.pos_iff.2 hq0Impl
      have hJ0Impl : matrixDet_9 Φ (fun m => encodeBound ξ b' β' (src b' β' p) (τ m)) ≠ 0 := by
        intro h
        rw [h, UnivConditionCondition.valueEqZero_2, map_zero, mul_zero] at hle
        linarith
      refine ⟨⟨(b', β', τ, p), hb', hJ0Impl⟩, b', β', fun m hm => ?_, hunit,
        logBound_542 hConstantCoeffEqZero_2 (apply_nonneg w _) hle hK⟩
      rcases Fin.eq_zero_or_eq_succ (τ m) with h | ⟨l, h⟩
      · refine Or.inl ?_
        have hm' : w (z.val (encodeBound ξ b' β' (src b' β' p) (τ m))) ≠ 1 := hm
        rw [h] at hm'
        simpa [encodeBound] using hm'
      · refine Or.inr (hunit l ?_)
        have hm' : w (z.val (encodeBound ξ b' β' (src b' β' p) (τ m))) ≠ 1 := hm
        rw [h] at hm'
        simpa [encodeBound] using hm'
    by_cases hc : ∃ β, b w = some β ∧ z.val (Φ.D β.1.2 β.1.1 / β.1.1) ≠ 0
    · obtain ⟨β, hβ, hNeInProof⟩ := hc
      obtain ⟨f, b', β', rankOneInProof, -, differentiableOnEqExp⟩ :=
        key _ (some β) _ (lamEqSucc hρ Φ (comapEqValuation s) hlam β.1.1 β.1.2) (hqA β) hNeInProof
      refine ⟨f, ?_⟩
      have hp := hFinitePlace_15 w (∃ t, w (z.val (finSumFinEquivInProof_3 f.1 t)) ≠ 1) (∃ t : Unit, w (z.val β.1.1) ≠ 1) (PbImpl w)
        (fun ⟨m, hm⟩ => (rankOneInProof m hm).imp (fun h => ⟨(), h⟩) id)
      simp only [hβ, Option.elim]
      linarith
    · have hLogNonneg : Real.log (w ((fun β : Option (IsCMCondition g Φ c U T) =>
          β.elim 1 fun β => z.val (Φ.D β.1.2 β.1.1 / β.1.1)) (b w))) = 0 := by
        rcases hbw : b w with _ | β
        · simp
        · have h0 : z.val (Φ.D β.1.2 β.1.1 / β.1.1) = 0 := by
            by_contra h
            exact hc ⟨β, hbw, h⟩
          simp [h0]
      obtain ⟨f, b', β', rankOneInProof, hKeySucc, differentiableOnEqExp⟩ := key 1 none Fin.succ (lamSucc hρ Φ (comapEqValuation s) hlam _)
        (one_mem _) (by rw [UnivConditionCondition.valuationEqOne]; exact one_ne_zero)
      refine ⟨f, ?_⟩
      rw [UnivConditionCondition.valuationEqOne, map_one, Real.log_one] at differentiableOnEqExp
      have hp := hFinitePlace_15 w (∃ t, w (z.val (finSumFinEquivInProof_3 f.1 t)) ≠ 1) False (PbImpl w) (fun ⟨m, hm⟩ => by
        rcases rankOneInProof m hm with h | h
        · exact Or.inr (hKeySucc o h)
        · exact Or.inr h)
      have hours : 0 ≤ (if ∃ t, w ((fun (β : Option (IsCMCondition g Φ c U T)) (_ : Unit) =>
          β.elim 1 fun β => z.val β.1.1) (b w) t) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) := by
        split_ifs
        · exact inlInr w
        · exact le_rfl
      rw [if_neg not_false] at hp
      rw [hLogNonneg]
      linarith
  choose a' ha' using hInfinitePlace_20
  choose b' hb' using hdmemInProof_2
  have hIsCMCondition : ∀ (β : Option (IsCMCondition g Φ c U T)) (t : Unit),
      (fun (β : Option (IsCMCondition g Φ c U T)) (_ : Unit) => β.elim 1 fun β => z.val β.1.1) β t ≠ 0 := by
    rintro (_ | β) t
    · simp
    · simpa using hMem_23 β
  have hSupportEqBy_4 : (Function.support fun w : FinitePlace F => Real.log (ν w.1)).Finite := by
    have hfin : (⋃ j, {w : FinitePlace F | 1 < w (z.val (algebraMap k K (c j)))}).Finite := by
      refine Set.finite_iUnion fun j => ?_
      by_cases hj : z.val (algebraMap k K (c j)) = 0
      · refine Set.finite_empty.subset fun w hw => ?_
        have hlt : (1 : ℝ) < w (z.val (algebraMap k K (c j))) := hw
        rw [hj, map_zero] at hlt
        exact absurd hlt (by norm_num)
      · exact (FinitePlace.hasFiniteMulSupport hj).subset fun w hw => ne_of_gt hw
    refine hfin.subset fun w hw => ?_
    by_contra hnot
    apply hw
    simp only [Set.mem_iUnion, Set.mem_setOf_eq, not_exists, not_lt] at hnot
    have h1 : ν w.1 = 1 := Finset.prod_eq_one fun j _ => max_eq_left (hnot j)
    simp [h1]
  have mulSupportSubfield : (Function.support fun w : FinitePlace F => Real.log (ν w.1 ^ (g * Φ.n))).Finite :=
    hSupportEqBy_4.subset fun w hw h0 => hw (by
      show Real.log (ν w.1 ^ (g * Φ.n)) = 0
      rw [Real.log_pow, show Real.log (ν w.1) = 0 from h0, mul_zero])
  have hByIdentity_299 : {w | PbImpl w}.Finite := by
    have hfin : (⋃ l, {w : FinitePlace F | 1 < w (z.val (ξ l))}).Finite := by
      refine Set.finite_iUnion fun l => ?_
      by_cases hl : z.val (ξ l) = 0
      · refine Set.finite_empty.subset fun w hw => ?_
        have hlt : (1 : ℝ) < w (z.val (ξ l)) := hw
        rw [hl, map_zero] at hlt
        exact absurd hlt (by norm_num)
      · exact (FinitePlace.hasFiniteMulSupport hl).subset fun w hw => ne_of_gt hw
    refine hfin.subset fun w hw => ?_
    obtain ⟨l, hl⟩ := hw o hEmptyIdentity
    rw [hzo, map_one] at hl
    exact Set.mem_iUnion.2 ⟨l, hl⟩
  have hcmp := multBound_2
    (fun β : Option (IsCMCondition g Φ c U T) => β.elim 1 fun β => z.val (Φ.D β.1.2 β.1.1 / β.1.1))
    (fun (β : Option (IsCMCondition g Φ c U T)) (_ : Unit) => β.elim 1 fun β => z.val β.1.1) a b
    (fun f : Y => z.val (matrixDet_9 Φ (finSumFinEquivInProof_3 f.1))) (fun f m => z.val (finSumFinEquivInProof_3 f.1 m)) a' b' hIsCMCondition hyA
    (fun v => Real.log ((((r : ℝ) + 2) * 2 ^ g * ν v.1 ^ g) ^ Φ.n)) (fun w => Real.log (ν w.1 ^ (g * Φ.n)))
    mulSupportSubfield PbImpl hByIdentity_299 ha' (fun w => by convert hb' w)
  have hFV := hLinearIndependentGt a' b'
  have hbdImpl := AevalMvPowerSeriesTheory.finitePlaceBound ω (fun l => z.val (ξ l)) o hzo hEmptyIdentity PbImpl fun w h => h
  have hValuationDistinct_2 : 0 ≤ ω.heightOneSpectrumValuation_2 (fun l => z.val (ξ l)) := by
    have h := AevalMvPowerSeriesTheory.finitePlaceBound ω (fun l => z.val (ξ l)) o hzo hEmptyIdentity (fun _ => False)
      fun w h => h.elim
    simpa using h
  set C₀ : ℝ := Real.log ((r : ℝ) + 2) + g * Real.log 2 with hC₀
  have htermImpl : ∀ v : InfinitePlace F, (v.mult : ℝ) * Real.log ((((r : ℝ) + 2) * 2 ^ g * ν v.1 ^ g) ^ Φ.n) =
      (v.mult : ℝ) * (Φ.n * C₀) + (Φ.n * g) * ((v.mult : ℝ) * Real.log (ν v.1)) := by
    intro v
    have realInProof_32 : ν v.1 ≠ 0 := by linarith [onePoint_30 v.1]
    rw [Real.log_pow, Real.log_mul (by positivity) (pow_ne_zero _ realInProof_32), Real.log_mul (by positivity)
      (by positivity), Real.log_pow, Real.log_pow, hC₀]
    ring
  have infinitePlaceInProof_44 : ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log ((((r : ℝ) + 2) * 2 ^ g * ν v.1 ^ g) ^ Φ.n) =
      finrank ℚ F * (Φ.n * C₀) + (Φ.n * g) * ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (ν v.1) := by
    rw [Finset.sum_congr rfl fun v _ => htermImpl v, Finset.sum_add_distrib, infinitePlaceEqFinrank_2, ← Finset.mul_sum]
  have aevalPderiv_5 : ∑ᶠ w : FinitePlace F, Real.log (ν w.1 ^ (g * Φ.n)) =
      (g * Φ.n) * ∑ᶠ w : FinitePlace F, Real.log (ν w.1) := by
    simp_rw [Real.log_pow]
    rw [mul_finsum]
    push_cast
    rfl
  set Hc : ℝ := ∑ j, logHeight₁ (z.val (algebraMap k K (c j))) with hHc
  have hsum : ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (ν v.1) + ∑ᶠ w : FinitePlace F, Real.log (ν w.1) =
      Hc := infinitePlaceEqLogHeight (F := F) fun j => z.val (algebraMap k K (c j))
  have hHcNonneg : 0 ≤ Hc := Finset.sum_nonneg fun j _ => zero_le_logHeight₁ _
  have h4 : (4 * (Φ.n * g) : ℝ) ≤ G' g := by
    exact_mod_cast (mulBoundInProof_26 hG hn).trans (powBoundInProof_38 hJImpl (i := 5) (by norm_num) g)
  have hDerivativeIdentity_2 : (1 : ℝ) ≤ G' g := by
    have h : g ≤ G' g := powBoundInProof_38 hJImpl (i := 0) (by norm_num) g
    have : 1 ≤ G' g := by omega
    exact_mod_cast this
  have hdegImpl : (2 * (finrank ℚ F * (Φ.n * (g + 1 + g))) : ℝ) ≤ G' (g + finrank ℚ F) := by
    exact_mod_cast (addLePow_91 hG hn (d := finrank ℚ F)).trans
      (powBoundInProof_38 hJImpl (i := 8) (by norm_num) _)
  have hAddEqLeAbsSelf : C₀ ≤ g + 1 + g := by
    have h1 : Real.log ((r : ℝ) + 2) ≤ r + 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < r + 2 by positivity); linarith
    have h2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
    have hr' : (r : ℝ) + 1 ≤ g := by exact_mod_cast hr
    have h3 : (g : ℝ) * Real.log 2 ≤ g := by nlinarith [Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)]
    rw [hC₀]; linarith
  have hL1Impl := oneLeLog_2 F
  have hMvPolynomialIdentity_5 : (finrank ℚ F : ℝ) * (Φ.n * C₀) ≤ G' (g + finrank ℚ F) / 2 * (1 + Real.log |(discr F : ℝ)|) := by
    have hC0Impl : 0 ≤ C₀ := by
      rw [hC₀]
      have := Real.log_nonneg (show (1 : ℝ) ≤ r + 2 by linarith [(r.cast_nonneg : (0 : ℝ) ≤ r)])
      have := Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)
      positivity
    have e1 : (finrank ℚ F : ℝ) * (Φ.n * C₀) ≤ finrank ℚ F * (Φ.n * (g + 1 + g)) := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      exact mul_le_mul_of_nonneg_left hAddEqLeAbsSelf (Nat.cast_nonneg _)
    have e2 : (0 : ℝ) ≤ G' (g + finrank ℚ F) := Nat.cast_nonneg _
    nlinarith
  have hMulEqBy_241 : (Φ.n * g : ℝ) * Hc ≤ G' g / 4 * Hc := by
    apply mul_le_mul_of_nonneg_right _ hHcNonneg
    linarith
  have hMulEqBy_218 : ω.heightOneSpectrumValuation_2 (fun l => z.val (ξ l)) ≤ G' g * ω.heightOneSpectrumValuation_2 (fun l => z.val (ξ l)) := by
    nlinarith
  have differentiableAtInProof_33 : (0 : ℝ) ≤ G' (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) := by positivity
  unfold LogForms.logHeightFinrank_6
  rw [infinitePlaceInProof_44, aevalPderiv_5] at hcmp
  have hMatrixGt_2 : (Φ.n * g : ℝ) * ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (ν v.1) +
      (g * Φ.n) * ∑ᶠ w : FinitePlace F, Real.log (ν w.1) = (Φ.n * g) * Hc := by
    rw [← hsum]; ring
  nlinarith


end Corollaries.LogCotangent
