import P.CanonicalClassInequality.NodalReduction.ScaleFrame
import P.CanonicalClassInequality.NodalReduction.UnderRingsCentreRedData

noncomputable section

namespace Arithmetic.Parshin.NodalReduction

open Module FunctionFieldCurves IntermediateField
open scoped NNReal Classical Matrix

namespace linearMapKer_3

variable {L : Type} [Field L] (S : FintFieldAlgRedData L) (w : S.endInProof → ℚ)

theorem topMemRangeBound_2 {β : S.endInProof} (h : β ∈ S.rangeBound) : S.topInProof β ∈ S.rangeBound := by
  simp only [FintFieldAlgRedData.rangeBound, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at h ⊢
  rw [S.hTopIdentity]
  exact fun e => h e.symm

def relativeInequalityAtDet : (S.ι → ℚ) →ₗ[ℚ] (S.ι → ℚ) where
  toFun h i := ∑ β ∈ S.rangeBound with β.1 = i, w β * (h β.1 - h (S.topInProof β).1)
  map_add' h g := by
    funext i
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun β _ => by ring
  map_smul' c h := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun β _ => by ring

def supportLeUniv : (S.ι → ℚ) →ₗ[ℚ] ℚ where
  toFun e := ∑ i, e i
  map_add' e f := by simp [Finset.sum_add_distrib]
  map_smul' c e := by simp [Finset.mul_sum]

theorem rangeBoundIdentity_12 (h : S.ι → ℚ) (i : S.ι) :
    relativeInequalityAtDet S w h i = ∑ β ∈ S.rangeBound with β.1 = i, w β * (h β.1 - h (S.topInProof β).1) := rfl

theorem sqrtBound_4 (hw : ∀ β ∈ S.rangeBound, 0 < w β ∧ w (S.topInProof β) = w β) :
    LinearMap.range (relativeInequalityAtDet S w) ≤ LinearMap.ker (supportLeUniv S) := by
  rintro _ ⟨h, rfl⟩
  show ∑ i, relativeInequalityAtDet S w h i = 0
  simp only [rangeBoundIdentity_12]
  rw [Finset.sum_fiberwise S.rangeBound (fun β => β.1) (fun β => w β * (h β.1 - h (S.topInProof β).1))]
  have hs : ∑ β ∈ S.rangeBound, w β * h (S.topInProof β).1 = ∑ β ∈ S.rangeBound, w β * h β.1 :=
    Finset.sum_nbij' S.topInProof S.topInProof (fun β hβ => topMemRangeBound_2 S hβ) (fun β hβ => topMemRangeBound_2 S hβ)
      (fun β _ => S.hTopIdentity β) (fun β _ => S.hTopIdentity β)
      (fun β hβ => by rw [(hw β hβ).2])
  simp only [mul_sub, Finset.sum_sub_distrib, hs, sub_self]

theorem idealSpan_12 (hc : S.submonoidMatrix) (hw : ∀ β ∈ S.rangeBound, 0 < w β ∧ w (S.topInProof β) = w β)
    {h : S.ι → ℚ} (hh : relativeInequalityAtDet S w h = 0) (i j : S.ι) : h i = h j := by
  have := S.pos
  obtain ⟨m, hm⟩ := Finite.exists_max h
  have key : {i | h i = h m} = Set.univ := by
    refine hc _ ⟨m, rfl⟩ fun β hβ => ?_
    simp only [Set.mem_ofPred_eq] at hβ ⊢
    by_cases hn : β ∈ S.rangeBound
    · have h0 := congrFun hh β.1
      rw [rangeBoundIdentity_12, Pi.zero_apply] at h0
      have hnn : ∀ b ∈ S.rangeBound.filter (fun b => b.1 = β.1),
          0 ≤ w b * (h b.1 - h (S.topInProof b).1) := by
        intro b hb
        rw [Finset.mem_filter] at hb
        refine mul_nonneg (hw b hb.1).1.le ?_
        rw [hb.2, hβ]
        linarith [hm (S.topInProof b).1]
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 h0 β (Finset.mem_filter.2 ⟨hn, rfl⟩)
      rcases mul_eq_zero.1 h1 with h2 | h2
      · exact absurd h2 (hw β hn).1.ne'
      · linarith
    · have ho : S.topInProof β = β := by
        by_contra hNeInProof
        exact hn (by simp [FintFieldAlgRedData.rangeBound, hNeInProof])
      rw [ho]
      exact hβ
  have hi : i ∈ {i | h i = h m} := key ▸ Set.mem_univ i
  have hj : j ∈ {i | h i = h m} := key ▸ Set.mem_univ j
  exact hi.trans hj.symm

theorem finrankBound_41 (hc : S.submonoidMatrix) (hw : ∀ β ∈ S.rangeBound, 0 < w β ∧ w (S.topInProof β) = w β) :
    Module.finrank ℚ (LinearMap.ker (relativeInequalityAtDet S w)) ≤ 1 := by
  obtain ⟨i0⟩ := S.pos
  have hNeInProof : (fun _ : S.ι => (1 : ℚ)) ≠ 0 := fun e => one_ne_zero (congrFun e i0)
  have hle : LinearMap.ker (relativeInequalityAtDet S w) ≤ Submodule.span ℚ {fun _ : S.ι => (1 : ℚ)} := by
    intro h hh
    rw [Submodule.mem_span_singleton]
    refine ⟨h i0, funext fun j => ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, mul_one]
    exact idealSpan_12 S w hc hw (LinearMap.mem_ker.1 hh) i0 j
  exact (Submodule.finrank_mono hle).trans (finrank_span_singleton hNeInProof).le

theorem linearMapIdentity_11 (hc : S.submonoidMatrix) (hw : ∀ β ∈ S.rangeBound, 0 < w β ∧ w (S.topInProof β) = w β) :
    LinearMap.range (relativeInequalityAtDet S w) = LinearMap.ker (supportLeUniv S) := by
  obtain ⟨i0⟩ := S.pos
  apply Submodule.eq_of_le_of_finrank_le (sqrtBound_4 S w hw)
  have h1 := LinearMap.finrank_range_add_finrank_ker (relativeInequalityAtDet S w)
  have h2 := LinearMap.finrank_range_add_finrank_ker (supportLeUniv S)
  have h3 : LinearMap.range (supportLeUniv S) = ⊤ := by
    refine LinearMap.range_eq_top.2 fun c => ⟨Pi.single i0 c, ?_⟩
    show ∑ i, Pi.single i0 c i = c
    simp
  rw [h3, finrank_top, Module.finrank_self] at h2
  have h4 := finrankBound_41 S w hc hw
  omega

end linearMapKer_3

theorem linearMapKer_3 : CardConditionEndConditionCondition := by
  intro L _ S w e hc hw he
  have hm : e ∈ LinearMap.ker (linearMapKer_3.supportLeUniv S) := he
  rw [← linearMapKer_3.linearMapIdentity_11 S w hc hw] at hm
  obtain ⟨h, hh⟩ := hm
  exact ⟨h, fun i => congrFun hh i⟩

end Arithmetic.Parshin.NodalReduction
