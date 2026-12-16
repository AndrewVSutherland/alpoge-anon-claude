import P.CanonicalClassInequality.NodeLengthInequality.Points
import P.CanonicalClassInequality.NodeLengthInequality.ToFunMatrixZMod

noncomputable section

namespace Arithmetic.Parshin.CanonicalClassInequality

open Module FunctionFieldCurves IntermediateField Parshin.NodalReduction
open scoped NNReal Classical Matrix

namespace ArithmeticCondition_223

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra Ω F]

theorem topIdentity_4 {S : FintFieldAlgRedData L} (M : EtaleCoordinates Ω F S) (β : S.endInProof) : M.idealMvPowerSeries (S.topInProof β) = M.idealMvPowerSeries β := by
  ext a
  simp only [EtaleCoordinates.idealMvPowerSeries, EtaleCoordinates.Over, Set.mem_ofPred_eq, S.hTopIdentity]
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨fun x hx => h1 x hx.symm, h3, h2⟩

theorem topMemRangeBound {S : FintFieldAlgRedData L} (β : S.endInProof) : S.topInProof β ∈ S.rangeBound ↔ β ∈ S.rangeBound := by
  simp only [FintFieldAlgRedData.rangeBound, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, S.hTopIdentity]
  exact ne_comm

theorem topIff_7 {S : FintFieldAlgRedData L} (P : Finset S.endInProof) (β : S.endInProof) :
    (S.topInProof β ∈ P ∨ S.topInProof (S.topInProof β) ∈ P) ↔ (β ∈ P ∨ S.topInProof β ∈ P) := by
  rw [S.hTopIdentity, or_comm]

theorem submoduleIdentity_204 {W : Type} [AddCommGroup W] [Module F W] (V : ValuationSubring F) {g h q : W} {k r : F}
    (hk : k ∈ V) (hk' : k⁻¹ ∈ V) (hk0Impl : k ≠ 0) (hr : r ∈ V) (e : h = k • (r • g + q)) :
    Submodule.span V ({g, h} : Set W) = Submodule.span V {q, g} := by
  have hq : q = k⁻¹ • h - r • g := by
    rw [e, smul_smul, inv_mul_cancel₀ hk0Impl, one_smul, add_sub_cancel_left]
  apply le_antisymm
  · refine Submodule.span_le.2 (Set.insert_subset_iff.2 ⟨Submodule.subset_span (by simp),
      Set.singleton_subset_iff.2 ?_⟩)
    rw [e]
    exact submoduleMembership_6 hk (add_mem (submoduleMembership_6 hr (Submodule.subset_span (by simp)))
      (Submodule.subset_span (by simp)))
  · refine Submodule.span_le.2 (Set.insert_subset_iff.2 ⟨?_,
      Set.singleton_subset_iff.2 (Submodule.subset_span (by simp))⟩)
    rw [hq]
    exact sub_mem (submoduleMembership_6 hk' (Submodule.subset_span (by simp)))
      (submoduleMembership_6 hr (Submodule.subset_span (by simp)))

theorem submoduleSpanInProof_37 {ρ : ℕ} {b : Valuation Ω ℝ≥0} {d : Finset (ExplicitConstantsFormCarrier Ω F ρ)} (V : ValuationSubring F)
    (hV : ValuationConditionConjCondition b V) (hc : ∀ i ∈ d, i.c = 1)
    (uniformPoints : (mvPolynomialSubring d : Set (Fin ρ → Ω)) = insert 0 (Set.range fun j => Pi.single j 1)) (hNeInProof : d.Nonempty) (u : F) :
    Submodule.span V ((fun e => u • up F e) '' tailGt b d) =
      Submodule.span V ((u • ·) '' Set.range fun j : Fin ρ => ((Pi.single j 1 : Fin ρ → F), (0 : F))) := by
  have hsingle : ∀ j, (Pi.single j (1 : Ω) : Fin ρ → Ω) ∈ tailGt b d := fun j i hi => by
    rw [hc i hi, one_smul]
    exact Submodule.subset_span (by rw [uniformPoints]; exact Set.mem_insert_of_mem _ ⟨j, rfl⟩)
  have hint : ∀ v ∈ tailGt b d, ∀ j, b (v j) ≤ 1 := by
    intro v hvImpl j
    obtain ⟨i, hi⟩ := hNeInProof
    have hv' := hvImpl i hi
    rw [hc i hi, one_smul] at hv'
    clear hvImpl
    induction hv' using Submodule.span_induction with
    | mem x hx =>
      rw [uniformPoints] at hx
      rcases hx with rfl | ⟨k, rfl⟩
      · simp
      · by_cases h : j = k
        · subst h; simp
        · simp [h]
    | zero => simp
    | add x y _ _ hx hy => exact (b.map_add _ _).trans (max_le hx hy)
    | smul a x _ hx =>
      change b (a * x j) ≤ 1
      rw [map_mul]
      exact mul_le_one' ((Valuation.mem_integer_iff _ _).1 a.2) hx
  have hupImpl : ∀ e : Fin ρ → Ω, up F e = ∑ j, algebraMap Ω F (e j) • ((Pi.single j 1 : Fin ρ → F), (0 : F)) := by
    intro e
    refine Prod.ext (funext fun k => ?_) ?_ <;>
      simp [up, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply, Algebra.smul_def]
  have hByIdentity_46 : ∀ j, up F (Pi.single j (1 : Ω)) = ((Pi.single j 1 : Fin ρ → F), (0 : F)) := by
    intro j
    refine Prod.ext (funext fun k => ?_) ?_
    · by_cases h : k = j
      · subst h; simp [up]
      · simp [up, h]
    · simp [up]
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨e, he, rfl⟩
    simp only
    rw [hupImpl e, Finset.smul_sum]
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [smul_comm]
    exact submoduleMembership_6 (hV _ (hint e he j)) (Submodule.subset_span ⟨_, ⟨j, rfl⟩, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
    exact Submodule.subset_span ⟨_, hsingle j, by simp only [hByIdentity_46]⟩

theorem lamEqGen_2 {S : FintFieldAlgRedData L} {ρ : ℕ} (X : Frame Ω F) (M : EtaleCoordinates Ω F S) (P : Finset S.endInProof)
    (lam : S.endInProof → Fin ρ → F) (io : S.endInProof → Fin ρ) (β : S.endInProof) (u : F)
    (lamTop : ∀ j, lam (S.topInProof β) j = lam β j +
      if (β ∈ P ∨ S.topInProof β ∈ P) ∧ j = io β then M.gen X β / (M.par β * M.par (S.topInProof β)) else 0)
    (hx : matrixLog M P β ≠ 0) (hy : matrixLog M P (S.topInProof β) ≠ 0) (hg : M.gen X β ≠ 0) (hg' : M.gen X (S.topInProof β) ≠ 0) :
    u • inrLeValuation X M P lam (S.topInProof β) = (M.gen X β / M.gen X (S.topInProof β)) •
      ((matrixLog M P (S.topInProof β) / matrixLog M P β) • (u • inrLeValuation X M P lam β) +
        (u / matrixLog M P β) • up F (if β ∈ P ∨ S.topInProof β ∈ P then Pi.single (io β) (1 : Ω) else 0)) := by
  by_cases hc : β ∈ P ∨ S.topInProof β ∈ P
  · have e1 : matrixLog M P β = M.par β := ite_eq_left_of_eq_true _ _ (eq_true hc)
    have e2 : matrixLog M P (S.topInProof β) = M.par (S.topInProof β) := ite_eq_left_of_eq_true _ _ (eq_true ((topIff_7 P β).2 hc))
    rw [e1] at hx ⊢
    rw [e2] at hy ⊢
    refine Prod.ext (funext fun j => ?_) ?_
    · by_cases hj : j = io β
      · subst hj
        simp [inrLeValuation, up, lamTop, hc, e1, e2]
        field_simp
      · simp [inrLeValuation, up, lamTop, hc, hj, e1, e2]
        field_simp
    · simp [inrLeValuation, up, e1, e2]
      field_simp
  · have e1 : matrixLog M P β = 1 := ite_eq_right_of_eq_false _ _ (eq_false hc)
    have e2 : matrixLog M P (S.topInProof β) = 1 := ite_eq_right_of_eq_false _ _ (eq_false (mt (topIff_7 P β).1 hc))
    rw [e1, e2]
    refine Prod.ext (funext fun j => ?_) ?_
    · simp [inrLeValuation, up, lamTop, hc, e1, e2]
      field_simp
    · simp [inrLeValuation, up, e1, e2]
      field_simp

theorem aevalEqC {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (a x g l : Γ) (hg : g ≠ 0) :
    (a * (x / g)) ^ 3 * (l * g ^ 3) = (x * a) ^ 3 * l := by
  rw [mul_pow, div_pow, mul_pow]
  calc a ^ 3 * (x ^ 3 / g ^ 3) * (l * g ^ 3) = a ^ 3 * (x ^ 3 / g ^ 3 * g ^ 3) * l := by ac_rfl
    _ = (x ^ 3 * a ^ 3) * l := by rw [div_mul_cancel₀ _ (pow_ne_zero 3 hg), mul_comm (a ^ 3)]

end ArithmeticCondition_223

theorem lamModel_5 : CountConditionCondition_3 := by
  intro k prodEqZero hC L Ω F _ _ _ _ _ _ t hB hg ρ r E η ξ hE b S M P w io hP hA f lam n G c d hF hG hc hd V hV
  have hmodImpl := hP.model
  obtain ⟨i₀, hi₀, -⟩ := hd.base
  have key : ∀ β, (∀ a ∈ M.idealMvPowerSeries β, a ∈ V) → matrixLog M P (S.topInProof β) / matrixLog M P β ∈ V → AtTopMeasureCondition t E b.1 d V := by
    intro β hO hr
    have hO' : ∀ a ∈ M.idealMvPowerSeries (S.topInProof β), a ∈ V := by
      rw [ArithmeticCondition_223.topIdentity_4]
      exact hO
    have hcan := hC L Ω F t hB hg E.X E.l E.k hE.can b S M P hP β V hO
    have hCanIdentity := hC L Ω F t hB hg E.X E.l E.k hE.can b S M P hP (S.topInProof β) V hO'
    have htwImpl : max 1 (V.valuation (algebraMap Ω F t)) ^ E.k ≠ 0 :=
      pow_ne_zero _ (ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left _ _)))
    have hl : E.l.sup V.valuation ≠ 0 := fun h => htwImpl (by rw [← hcan, h, zero_mul])
    have hv0Impl : V.valuation (M.gen E.X β) ≠ 0 := fun h => htwImpl (by rw [← hcan, h]; simp)
    have hSymIdentity_2 : V.valuation (M.gen E.X (S.topInProof β)) ≠ 0 := fun h => htwImpl (by rw [← hCanIdentity, h]; simp)
    have hveq : V.valuation (M.gen E.X β) = V.valuation (M.gen E.X (S.topInProof β)) :=
      (pow_left_inj₀ zero_le zero_le three_ne_zero).1 (mul_left_cancel₀ hl (hcan.trans hCanIdentity.symm))
    have hg0 : M.gen E.X β ≠ 0 := fun h => hv0Impl (by rw [h, map_zero])
    have hDivNeZeroDistinct : M.gen E.X (S.topInProof β) ≠ 0 := fun h => hSymIdentity_2 (by rw [h, map_zero])
    have hk : V.valuation (M.gen E.X β / M.gen E.X (S.topInProof β)) = 1 := by
      rw [map_div₀, hveq, div_self hSymIdentity_2]
    have hGenEqValuationLeOneIff : M.gen E.X β / M.gen E.X (S.topInProof β) ∈ V := (V.valuation_le_one_iff _).1 hk.le
    have hGenIdentity_8 : (M.gen E.X β / M.gen E.X (S.topInProof β))⁻¹ ∈ V :=
      (V.valuation_le_one_iff _).1 (by rw [map_inv₀, hk, inv_one])
    have hxy : matrixLog M P β ≠ 0 ∧ matrixLog M P (S.topInProof β) ≠ 0 := by
      by_cases hc : β ∈ P ∨ S.topInProof β ∈ P
      · have hn : β ∈ S.rangeBound :=
          hc.elim (fun h => hP.sub h) fun h => (ArithmeticCondition_223.topMemRangeBound β).1 (hP.sub h)
        obtain ⟨c₀, hc₀, -, he⟩ := (hmodImpl.par β).2.2 hn
        have hpp : M.par β * M.par (S.topInProof β) ≠ 0 := by
          rw [he]
          exact (map_ne_zero _).2 hc₀
        have e1 : matrixLog M P β = M.par β := ite_eq_left_of_eq_true _ _ (eq_true hc)
        have e2 : matrixLog M P (S.topInProof β) = M.par (S.topInProof β) :=
          ite_eq_left_of_eq_true _ _ (eq_true ((ArithmeticCondition_223.topIff_7 P β).2 hc))
        rw [e1, e2]
        exact ⟨left_ne_zero_of_mul hpp, right_ne_zero_of_mul hpp⟩
      · have e1 : matrixLog M P β = 1 := ite_eq_right_of_eq_false _ _ (eq_false hc)
        have e2 : matrixLog M P (S.topInProof β) = 1 :=
          ite_eq_right_of_eq_false _ _ (eq_false (mt (ArithmeticCondition_223.topIff_7 P β).1 hc))
        rw [e1, e2]
        exact ⟨one_ne_zero, one_ne_zero⟩
    have hxV : matrixLog M P β ∈ V := by
      unfold matrixLog
      split_ifs
      · exact hO _ (hmodImpl.par β).1
      · exact V.one_mem
    have hrel := ArithmeticCondition_223.lamEqGen_2 E.X M P lam io β (G β) (hF.jumpImpl β) hxy.1 hxy.2 hg0 hDivNeZeroDistinct
    have hball : ∀ j, (Pi.single j (1 : Ω) : Fin ρ → Ω) ∈ tailGt b.1 d := fun j i hi => by
      rw [hd.hasFDerivAtIdentity.1 i hi, one_smul]
      exact Submodule.subset_span (by rw [hd.hasFDerivAtIdentity.2]; exact Set.mem_insert_of_mem _ ⟨j, rfl⟩)
    refine ⟨G β, matrixLog M P β, (G β • inrLeValuation E.X M P lam β).2, hG.rangeEqTop.ne β, hxy.1, ?_, (hd.size β V hO).symm,
      hxV, ⟨if β ∈ P ∨ S.topInProof β ∈ P then Pi.single (io β) 1 else 0, ?_, ?_, (G β • inrLeValuation E.X M P lam β).1, ?_⟩, ?_⟩
    · simp only [inrLeValuation, Prod.smul_snd, smul_eq_mul, mul_one]
      exact mul_ne_zero (hG.rangeEqTop.ne β) (div_ne_zero hxy.1 hg0)
    · split_ifs
      · exact hball _
      · intro i _
        rw [smul_zero]
        exact zero_mem _
    · refine ⟨if β ∈ P ∨ S.topInProof β ∈ P then 1 else 0, Pi.single (io β) 1,
        by rw [hd.hasFDerivAtIdentity.2]; exact Set.mem_insert_of_mem _ ⟨io β, rfl⟩, ?_⟩
      split_ifs <;> simp
    · change weierstrassPIdentity (valuationLtIsAlgebraic d) V = _
      rw [hd.span β V hO, Set.image_union, Submodule.span_union, Submodule.span_union,
        ArithmeticCondition_223.submoduleSpanInProof_37 V hV hd.hasFDerivAtIdentity.1 hd.hasFDerivAtIdentity.2 ⟨i₀, hi₀⟩ (G β), Set.image_insert_eq, Set.image_singleton,
        Prod.mk.eta, ArithmeticCondition_223.submoduleIdentity_204 V hGenEqValuationLeOneIff hGenIdentity_8 (div_ne_zero hg0 hDivNeZeroDistinct) hr hrel]
    · simp only [inrLeValuation, Prod.smul_snd, smul_eq_mul, mul_one]
      rw [mapDomainEqDegree, ← hcan, map_mul, map_mul, map_div₀]
      exact ArithmeticCondition_223.aevalEqC _ _ _ _ hv0Impl
  obtain ⟨β, hβ⟩ := prodEqZero.centre L Ω F t hB E.X b S M hmodImpl.pre V hV
  rcases V.mem_or_inv_mem (matrixLog M P (S.topInProof β) / matrixLog M P β) with h | h
  · exact key β hβ h
  · refine key (S.topInProof β) (by rw [ArithmeticCondition_223.topIdentity_4]; exact hβ) ?_
    rwa [S.hTopIdentity, ← inv_div]

end Arithmetic.Parshin.CanonicalClassInequality
