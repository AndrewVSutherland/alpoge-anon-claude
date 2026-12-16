import P.CurvesOverFunctionFields.AutomorphismAge.SchemeSetting
import P.CurvesOverFunctionFields.AutomorphismAge.EtaleCoordinatesRing

noncomputable section

namespace Arithmetic.FunctionFieldCurves.AutomorphismAge

open Module Finset
open scoped NNReal Classical

theorem matrixMean_4 : LamConditionCanonConditionCondition := by
  intro hA hM hSt boundedDegree_139 hR hP hAsIdealIff hQ hT hEvalGt hD hFactorialBound L Ω F _ _ _ _ _ _ t hb hg C hbig b r q c hq
  have matrixInProof_89 := hA.mean L Ω t hb
  obtain ⟨S, M, hm, hPar_8, hk⟩ := hSt L Ω F t hb hg C b
  obtain ⟨N₀, h0⟩ := hQ L Ω F t hb hg C b S M hm hPar_8 hk
  have hc : ∀ β : S.endInProof, ∃ x : Ω, β ∈ S.rangeBound → M.par β * M.par (S.topInProof β) = algebraMap Ω F x := fun β => by
    by_cases h : β ∈ S.rangeBound
    · obtain ⟨x, -, -, hx⟩ := (hm.par β).2.2 h
      exact ⟨x, fun _ => hx⟩
    · exact ⟨0, fun h' => (h h').elim⟩
  choose x hx using hc
  obtain ⟨N', hle, hmem, -⟩ := matrixInProof_89.level N₀ (univ.image c ∪ S.rangeBound.image x)
  have hq' : PrimCondition C b M N' := fun γ h1 h2 => h0 γ h1 fun a ha => h2 a (hle ha)
  obtain ⟨e, u, ζ, γ, ht⟩ := (hT L Ω t hb C.N N' b).1
  obtain ⟨G, hred, hlen⟩ := hEvalGt L Ω F t hb hg C b S M hm hPar_8 hk γ ht.atTopAlgebraMap
  obtain ⟨⟨lam, D, hch⟩, hgood⟩ := hD L Ω F t hb hg C b S M hm hPar_8 hk N' e u ζ γ G hq' ht hred hlen fun β hβ =>
    ⟨x β, hmem _ (mem_union_right _ (mem_image_of_mem _ hβ)), hx β hβ⟩
  obtain ⟨e1, e2⟩ := hFactorialBound L Ω F t hb hg C b S M hm hPar_8 hk N' e u ζ γ G r q c ht (by simpa using hred 1)
    (hR L S G e ζ lam D).1 hq fun j => hmem _ (mem_union_left _ (mem_image_of_mem _ (mem_univ j)))
  have hu := (matrixInProof_89.valuationIdentity_2 C.N b).1
  have hδ := (boundedDegree_139 L Ω F t hb hg C).2.1 b S M hm hPar_8
  have hl : ∀ β ∈ S.rangeBound, 0 ≤ M.lengthInProof β := fun β hβ =>
    ((hM.coord L Ω F t hb C.X b S M hm.pre β).2.2.2 hβ).1.le
  have hValueNonneg : 0 ≤ delta L C.X b.1 := hδ ▸ div_nonneg (sum_nonneg hl) zero_le_two
  have algebraMapInProof_147 := (hP L S G e ζ lam D).1
  refine ⟨fun p hp => ⟨S, M, hm, hPar_8, .inl ⟨0, fun _ => ⟨le_rfl, zero_le_one⟩, fun i => ?_, by simpa using hp⟩⟩, hValueNonneg,
    ?_, fun hUnivGtGood => ?_⟩
  · simpa using (hPar_8.1 i).1
  · rw [← e1, ← e2, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right algebraMapInProof_147 hu.le
  have hdegImpl : ∑ i, S.d i = 2 * genusImpl Ω F - 2 := hM.degree L Ω F t hb C.X b S M hm.pre
  obtain ⟨hMulLeMulOfNonnegLeftIdentity_2, h2⟩ := hAsIdealIff L S G e ζ lam D (by rw [hdegImpl]; omega) (by
    by_contra h
    push Not at h
    exact hUnivGtGood (hgood h.1 h.2))
  rw [← e1]
  refine ⟨fun p hp => ⟨S, M, hm, hPar_8, ?_⟩, ?_⟩
  · rcases hMulLeMulOfNonnegLeftIdentity_2 with ⟨τ, h1, h3, h4⟩ | ⟨β, hβ, h1, h3, h4⟩
    · refine .inl ⟨τ, h1, h3, ?_⟩
      have h5 := mul_le_mul_of_nonneg_right h4 hu.le
      rw [sum_mul] at h5
      rw [sum_congr rfl fun β hβ => show (2 * τ β - τ β ^ 2) * M.differentialEqAevalAeval β / 2 =
        (2 * τ β - τ β ^ 2) * normLeN S e lam β / 2 * b.mvPolynomialIdentity C.N by rw [hch β hβ]; ring]
      linarith
    · refine .inr ⟨β, hβ, h1, h3, ?_⟩
      have h5 := mul_le_mul_of_nonneg_right h4 hu.le
      rw [hch β hβ]
      linarith
  · have hA0Impl : 0 ≤ G.A e ζ := by
      unfold IsUnitCondition.A rangeFinInf
      positivity
    rcases h2 with h | ⟨β, hβ, h⟩
    · have := mul_le_mul_of_nonneg_right h hu.le
      linarith
    · have hn := (mem_filter.1 hβ).1
      have hf := (mem_filter.1 (((hM.skel L S).2.2.2.2.1 hPar_8 β hn).2 hβ).2).1
      have h1 := single_le_sum hl hn
      have h3 := single_le_sum hl hf
      have h4 := mul_le_mul_of_nonneg_right h hu.le
      have h5 := mul_nonneg hA0Impl hu.le
      rw [← hch β hβ, EtaleCoordinates.differentialEqAevalAeval] at h4
      rw [hδ, EtaleCoordinates.disjointUnionImpl]
      linarith

end Arithmetic.FunctionFieldCurves.AutomorphismAge
