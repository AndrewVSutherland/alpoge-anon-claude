import P.ArithmeticMiyaokaYau.SmoothCurveCharts.UnivMembership
noncomputable section
namespace Arithmetic.Parshin.SchemeSetting
open Module NumberField KaehlerDifferential SmoothCurve
open Scheme (CoeffEvalCondition)
open scoped ENNReal NNReal
open hdHD hdHD_2
theorem hdHD_2 : CardCarrierMvPolynomialCondition := by
  intro hB hOneEqBy hLoc overIndep_2 hG haveILimUnder hU E K _ _ _ _ hK d t m ht d1 hd hm L K' _ _ _ _ _ _ _ _ _ d' ha hd' hD' hA M n s hM
    hs hOneLeSM
  obtain ⟨⟨hK', ht'⟩, -, hupImpl⟩ := hU E K hK d t m ht d1 hd hm L K' d' ha hd' hD'
  obtain ⟨hs', hint⟩ := hupImpl n s
  replace hs' := hs' hs
  have hAlgebraMapEqHd : d' (algebraMap K K' t) = 1 := by rw [hd', d1, map_one]
  obtain ⟨M', hM', hFG, -⟩ := hOneEqBy E K hK d t m ht d1 hd hm hA
  obtain rfl : M' = M := SetLike.coe_injective (hM'.trans hM.symm)
  obtain ⟨-, β, hβ, hAevalEqMultiset, hSStrictBound⟩ := overIndep_2 E K M' n s hFG hs.1 hOneLeSM fun φ hφ => (hs.2 φ).1 (hM ▸ hφ : φ ∈ iffLinearIndependentSubmodule d m).1
  obtain ⟨f, hf, hsum⟩ := finitePlaceEqFinrank hB E L
  obtain ⟨hfin, hsum⟩ := hsum _ hAevalEqMultiset
  rw [hSStrictBound] at hsum
  have inlInProof_2 := fun σ => hG E K hK d t m ht d1 hd hm σ n s
  have continuousLinearMapProj_3 := fun τ => hG L K' hK' d' _ m ht' hAlgebraMapEqHd hD' hm τ n fun j => algebraMap K K' (s j)
  have hBoundedDegreeIdentity_2 := fun σ => haveILimUnder m n _ hm ((inlInProof_2 σ).2.2 hs)
  have hloc : ∀ (w : FinitePlace L) (c : Fin n → L), LogImpl d' (tailGt w) m (∑ j, c j • algebraMap K K' (s j)) ↔
      ∑ j, c j • algebraMap K K' (s j) ∈ Submodule.span (tailGt w) (.range fun i =>
        ∑ j, (β (f w)).map (algebraMap E L) i j • algebraMap K K' (s j)) := fun w c => by
    rw [hLoc E K hK d t m ht d1 hd hm L K' d' ha hd' hD' hA _ (((hB L).2 _).2 ⟨w, rfl⟩) _
      (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨s j, hM ▸ hOneLeSM j, rfl⟩)), ← hM]
    have h := (hβ (f w)).2
    rw [← hf w] at h
    simp only [Matrix.map_apply, algebraMapIdentity_56]
    refine SetLike.ext_iff.1 (le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)) _
    · rintro _ ⟨x, hx, rfl⟩
      have h1 := algebraMapMemSubmodule_4 (K' := K') (tailGt w) (h ▸ Submodule.subset_span hx)
      rwa [← Set.range_comp] at h1
    · rintro _ ⟨i, rfl⟩
      exact algebraMapMemSubmodule_4 (tailGt w) (h.le (Submodule.subset_span ⟨i, rfl⟩))
  set g : (E →+* ℂ) → ℝ := fun σ => Real.log (matrixDet_10 m (embeddingInProof_2 σ m s t)).toReal with hg
  have gc : ∀ σ, g (InfinitePlace.mk σ).embedding = g σ := fun σ => by
    rcases InfinitePlace.embedding_mk_eq σ with h | h
    · rw [h]
    · have e : embeddingInProof_2 (ComplexEmbedding.conjugate σ) m s t = fun c => embeddingInProof_2 σ m s t (star c) :=
        funext fun c => by rw [← (inlInProof_2 σ).2.1, star_star]
      simp only [hg, h, e, (hBoundedDegreeIdentity_2 σ).2.2.2.1]
  have hgs : ∑ w : InfinitePlace L, w.mult * g (w.embedding.comp (algebraMap E L)) = finrank E L * ∑ σ, g σ := by
    have e := PluricanonicalDegree.mulSumSimpRw E L fun v => g v.embedding
    rw [PluricanonicalDegree.mulSumSimpRw.infinitePlaceEqFinrank_2 E] at e
    simp only [gc] at e
    rw [← e]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [← gc, ← InfinitePlace.comap_mk, InfinitePlace.mk_embedding]
  have hdegImpl : finrank E L * integerNatural M' m s t =
      ∑ w : InfinitePlace L, w.mult * -g (w.embedding.comp (algebraMap E L)) +
        ∑ᶠ w : FinitePlace L, Real.log (w (algebraMap E L (β (f w)).det)) := by
    simp only [mul_neg, Finset.sum_neg_distrib]
    rw [hgs, hsum, integerNatural]
    ring
  rw [hdegImpl]
  refine ⟨hsSubmodule hs' fun γ γ' h1 h2 h3 => add_le_add (Finset.sum_le_sum fun w _ => ?_)
    (finsum_le_finsum (supportIdentity_2 h3) (supportIdentity_2 hfin) fun w => ?_), fun hi h hV => ?_⟩
  · refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have h := (hBoundedDegreeIdentity_2 (w.embedding.comp (algebraMap E L))).2.2.2.2.1 ((γ w).map w.embedding)
      (by rw [matrixEqAeval_4]; exact (_root_.map_ne_zero _).2 (h1 w).1) fun i => by
        rw [← hint]
        exact ((continuousLinearMapProj_3 w.embedding).1 (γ w i)).trans_le ((h1 w).2 i _ w.mk_embedding)
    rwa [matrixEqAeval_4, InfinitePlace.norm_embedding_eq] at h
  · obtain ⟨c, hc, e⟩ := univMembership (tailGt w) hs'.1 fun i => (hloc w _).1 ((h2 w).2 i)
    refine Real.log_le_log (FinitePlace.pos_iff.2 (h2 w).1) ?_
    rw [e, map_mul, matrixEqAeval_4]
    exact mul_le_of_le_one_left (apply_nonneg _ _) (((hB L).1 w c).1 hc)
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    have hpos : (0 : ℝ) < finrank ℚ L := by exact_mod_cast finrank_pos
    choose γ h0 h1 h2 using fun w : InfinitePlace L =>
      (hBoundedDegreeIdentity_2 (w.embedding.comp (algebraMap E L))).2.2.2.2.2 L w.embedding hi _ (div_pos hε hpos)
    have key := hV n _ γ (fun w => (β (f w)).map (algebraMap E L)) hs'
      (fun w => ⟨h0 w, fun i τ hτ => by
        have h := h1 w i
        rw [← hint] at h
        rw [← (continuousLinearMapProj_3 τ).1]
        rcases InfinitePlace.mk_eq_iff.1 (w.mk_embedding.trans hτ.symm) with rfl | rfl
        · exact h
        · exact ((continuousLinearMapProj_3 w.embedding).2.1 fun j => w.embedding (γ w i j)).trans_le h⟩)
      (fun w => ⟨by rw [matrixEqAeval_4]; exact (_root_.map_ne_zero _).2 (hβ _).1, fun i =>
        (hloc w _).2 (Submodule.subset_span ⟨i, rfl⟩)⟩) (by simpa only [matrixEqAeval_4] using hfin)
    simp only [matrixEqAeval_4] at key
    have h3 : ∑ w : InfinitePlace L, w.mult * -g (w.embedding.comp (algebraMap E L)) ≤
        ∑ w : InfinitePlace L, w.mult * (Real.log (w (γ w).det) + ε / finrank ℚ L) :=
      Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left
        (by simpa only [InfinitePlace.norm_embedding_eq] using h2 w) (Nat.cast_nonneg _)
    simp only [mul_add, Finset.sum_add_distrib] at h3
    rw [← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq, mul_div_cancel₀ _ hpos.ne'] at h3
    linarith
end Arithmetic.Parshin.SchemeSetting
