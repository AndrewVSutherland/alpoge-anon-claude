import P.CurvesOverFunctionFields.NodalModelStabilization.Count
import P.CurvesOverFunctionFields.LocalNodalReduction.RedHa

noncomputable section

namespace Arithmetic.FunctionFieldCurves.SkelParTheory

open Module
open scoped NNReal Classical

theorem groundCondition : GroundCondition_24 := by
  intro G K hS L Ω F _ _ _ _ _ _ t hB X b S M hM
  have hC := G.aevalEqAlgebraMap
  have hV := hM.toValuationAlgebraMapInjRedData
  have hM' := K.fill L Ω F t hB X b S M hM
  have size : ∀ β c m, c ≠ 0 → M.ParAlgebraMapCondition b.1 β c m → m (M.par β) = b.1 c ∧
      (β ∈ S.rangeBound → m (M.par (S.topInProof β)) = M.v (S.topInProof β).1 (M.par β) * (b.1 c)⁻¹) := by
    intro β c m hc hm
    have h1 := hm.1.algebraMapEqMax hc 0
    rw [map_zero, sub_zero, map_zero, max_eq_left zero_le] at h1
    refine ⟨h1, fun hβ => ?_⟩
    obtain ⟨c0, -, -, hxy⟩ := (hM.par β).2.2 hβ
    rw [eq_mul_inv_iff_mul_eq₀ ((map_ne_zero _).mpr hc), ← h1, mul_comm, ← map_mul, hxy, hm.1.algebraMapIdentity_27,
      ← hV.ext (S.topInProof β).1, ← hxy, map_mul, (K.coord L Ω F t hB X b S M hM _).2.2.1, mul_one]
  have isOpenMemTarget : ∀ β c m, c ≠ 0 → M.SubmoduleSubmoduleConditionCondition b.1 β c → M.ParAlgebraMapCondition b.1 β c m → ∀ a ∈ M.idealMvPowerSeries β,
      m (a - algebraMap Ω F (algebraMap L Ω (β.2.val (M.red β.1 a)))) < 1 := by
    intro β c m hc h hm a ha
    obtain ⟨s1, s2⟩ := size β c m hc hm
    have m1 := s1.trans_lt h.1
    have prodEqMul : m (M.par (S.topInProof β)) < 1 := by
      by_cases hβ : β ∈ S.rangeBound
      · rw [s2 hβ, mul_inv_lt_iff₀ (zero_le.trans_lt (h.2 hβ)), one_mul]
        exact h.2 hβ
      · rwa [S.rangeBoundIffTop.mp hβ]
    obtain ⟨e, -, a', h1, a'', h2, he⟩ := (K.split L Ω F t hB X b S M hM β).2 a ha
    obtain ⟨x, hx⟩ := hM'.hitImpl β
    have hx' := M.overIff.mpr hx
    have small : ∀ γ, M.Over x γ → ∀ f ∈ M.idealMvPowerSeries β, x.oneLeFinrank 0 (M.par γ * f) ∧ b.1 (x.val (M.par γ * f)) < 1 := by
      intro γ hγ f hf
      have r := (hM.par γ).1.1 x hγ
      have f1 := b.1.map_add_le ((hM'.value β f hf).2 x hx).le (b.algebraMapLeOne_2 (β.2.val (M.red β.1 f)))
      rw [sub_add_cancel] at f1
      refine ⟨x.algebraMapInProof_3 hC.unfoldVAdd r (hf.1 x hx), ?_⟩
      rw [x.algebraMapInProof_2 hC.unfoldVAdd hC.addValuationWithTop hC.ratFunc hC.ratFunc_2 r (hf.1 x hx), map_mul]
      exact mul_lt_one_of_lt_of_le ((K.coord L Ω F t hB X b S M hM γ).1 x hγ).1.1 f1
    obtain ⟨p1, p2⟩ := small β hx a' h1
    obtain ⟨q1Impl, q2Impl⟩ := small _ hx' a'' h2
    have v := (hM'.value β a ha).2 x hx
    generalize algebraMap L Ω (β.2.val (M.red β.1 a)) = l at v ⊢
    have r := x.algebraMapInProof_4 hC.ratFunc e
    rw [he, x.addNePadicValRat hC.unfoldVAdd hC.addValuationWithTop hC.ratFunc hC.ratFunc_2 (hC.addValuationWithTop _ _ _ _ _ _ r p1) q1Impl,
      x.addNePadicValRat hC.unfoldVAdd hC.addValuationWithTop hC.ratFunc hC.ratFunc_2 r p1,
      x.algebraMapEqC hC.unfoldVAdd hC.addValuationWithTop hC.ratFunc hC.ratFunc_2] at v
    have w := b.1.map_sub_lt (b.1.map_sub_lt v p2) q2Impl
    rw [show a - algebraMap Ω F l = algebraMap Ω F (e - l) + M.par β * a' + M.par (S.topInProof β) * a'' by
      rw [he, map_sub]
      ring]
    refine m.map_add_lt (m.map_add_lt ?_ ?_) ?_
    · rw [hm.1.algebraMapIdentity_27]
      convert w using 2
      ring
    · exact map_mul m _ _ ▸ mul_lt_one_of_lt_of_le m1 (hm.2 _ h1)
    · exact map_mul m _ _ ▸ mul_lt_one_of_lt_of_le prodEqMul (hm.2 _ h2)
  intro β c m hc h hm
  have sep : ∀ γ, γ ≠ β → γ ≠ S.topInProof β → ∃ a ∈ M.idealMvPowerSeries γ, m a < 1 ∧ γ.2.val (M.red γ.1 a) = 1 := fun γ h1 h2 => by
    obtain ⟨a, -, a2, a3, a4Impl⟩ := hS L Ω F t hB X b S M hM β γ ∅ h1 h2
    have := isOpenMemTarget β c m hc h hm a (a2 β (by simp))
    rw [a3, map_zero, map_zero, sub_zero] at this
    exact ⟨a, a2 γ (by simp), this, a4Impl⟩
  refine ⟨isOpenMemTarget β c m hc h hm, ?_, fun γ c' hc' h' hm' => ?_, fun hβ => ?_⟩
  · rintro i rfl
    have := hC.ratFunc_8 L (S.K i)
    obtain ⟨_, ⟨P, rfl⟩, hP⟩ := (Set.infinite_range_of_injective
      (sigma_mk_injective (β := fun i => PlaceImpl L (S.K i)) (i := i))).exists_notMem_finset {β, S.topInProof β}
    obtain ⟨a, a1, a2, a3⟩ := sep ⟨i, P⟩ (fun h => hP (by simp [h])) fun h => hP (by simp [h])
    rw [(hV.polynomialIdentityEqZero _ _ a2.le).mpr a2, (P.iffAlgebraMap hC (.inl rfl)).mpr (.inl rfl)] at a3
    exact zero_ne_one a3
  · by_contra hn
    obtain ⟨a, a1, a2, a3⟩ := sep γ (not_or.mp hn).1 (not_or.mp hn).2
    have := isOpenMemTarget γ c' m hc' h' hm' a a1
    rw [a3, map_one, map_one] at this
    exact a2.ne (hOneIdentity_29.oneIdentity_44 m this)
  · have x0 : M.par β ≠ 0 := fun h => hm.1.lamNeZero (by rw [h, zero_div])
    rw [(size β c m hc hm).2 hβ, mulBoundInProof_5 ((map_ne_zero _).mpr x0) (inv_ne_zero ((map_ne_zero _).mpr hc)), logInvEq]
    rfl

end Arithmetic.FunctionFieldCurves.SkelParTheory
