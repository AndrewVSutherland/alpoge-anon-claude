module

public import P.Framework.GaussianModelRealization.PlanarTensorFamilies.TagKroneckerMap
import P.Framework.GaussianModelRealization.PlanarTensorFamilies.Bound

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace ArithmeticProofFramework.FlatRealization

open BlankFlatTheory in
theorem cardLeSubmodule (F : Flat) {S C : Type} {𝒰 : Filter S} [𝒰.NeBot] {𝒜 : S → Type}
    [∀ σ, Fintype (𝒜 σ)] (hA : ∀ᶠ σ in 𝒰, Nonempty (𝒜 σ)) {u : C → ∀ σ, mvPolynomialMatrix (𝒜 σ)}
    (hu : TendstoIdealMembershipCondition 𝒰 u) {c₀ : C} (h₀ : ∀ᶠ σ in 𝒰, (u c₀ σ).MvPolynomialLenData) {h s : ℝ} (hh : 0 < h) (hs : h < s)
    {comapInProof_2 submoduleInProof_2 : CardMonoCondition C Unit} (ValuationMatrixCondition : TagMatrixCondition_3 F 𝒰 h u (fun _ σ => mvPolynomialMatrix.subInProof_9 (𝒜 σ)) comapInProof_2)
    (HsImpl : TagMatrixCondition_3 F 𝒰 s u (fun _ σ => mvPolynomialMatrix.subInProof_9 (𝒜 σ)) submoduleInProof_2)
    {ι ρ : Type} [Fintype ι] [Fintype ρ] [DecidableEq ρ] (a : ι → Tag C) (v : Matrix ρ ι ℚ) :
    (Fintype.card ρ : ℝ) ≤ submoduleInProof_2.N (fun _ : ρ => ⟨(), 0⟩) (fun i => ⟨(a i).c, h / s * (a i).h⟩) v +
      (Fintype.card ρ : ℝ) ^ (1 - h / s) *
        ((comapInProof_2.N (fun _ : ρ => ⟨(), 0⟩) (Sum.elim a fun _ : ρ => ⟨c₀, 0⟩) (Matrix.fromCols v 1) : ℝ) -
          comapInProof_2.N (fun _ : ρ => ⟨(), 0⟩) a v) ^ (h / s) := by
  classical
  have hs0 : 0 < s := hh.trans hs
  have hD := comapInProof_2.col (fun _ : ρ => ⟨(), 0⟩) (Sum.elim a fun _ : ρ => ⟨c₀, 0⟩) a (Matrix.fromCols v 1)
    (Matrix.fromRows 1 0) (by rintro (i | i) j hq <;> simp_all [Matrix.one_apply])
  rw [Matrix.fromCols_mul_fromRows, Matrix.mul_one, Matrix.mul_zero, add_zero] at hD
  rcases isEmpty_or_nonempty ρ with hρ | hρ
  · simp [Real.zero_rpow (sub_pos.2 ((div_lt_one hs0).2 hs)).ne']
  refine xLePow_14 (div_pos hh hs0) fun p hp => ?_
  have hp0 : 0 < p := (sub_nonneg.2 (NNReal.coe_le_coe.2 hD)).trans_lt hp
  refine powBoundInProof_335 (discriminantDerivTendsto := comapInProof_2.N (fun _ : ρ => ⟨(), 0⟩) a v) hh hs0
    (Nat.cast_pos.2 Fintype.card_pos) hp0 fun n => ?_
  have hR : Tendsto (fun σ => ∑ i, (u (a i).c σ).idealMembership) 𝒰 (𝓝 0) := by
    simpa using tendsto_finsetSum _ fun i _ => hu (a i).c
  have hG := (hR.const_mul Real.pi).const_add s
  rw [mul_zero, add_zero] at hG
  have mvPolynomialInProof_1023 := ValuationMatrixCondition (fun _ : ρ => ⟨(), 0⟩) a v
  have B1Impl := ValuationMatrixCondition (fun _ : ρ => ⟨(), 0⟩) (Sum.elim a fun _ : ρ => ⟨c₀, 0⟩) (Matrix.fromCols v 1)
  have BsImpl := HsImpl (fun _ : ρ => ⟨(), 0⟩) (fun i => ⟨(a i).c, h / s * (a i).h⟩) v
  have e (x : ℝ) : s * (h / s * x) = h * x := by field_simp
  simp only [mul_zero, neg_zero, e] at mvPolynomialInProof_1023 B1Impl BsImpl
  refine le_of_tendsto_of_tendsto (((tendsto_const_nhds.div hG hs0.ne').rexp).mul
    ((tendsto_const_nhds.div hG hs0.ne').rexp)) (tendstoGtLog_3 hh hs0 _ p n hR hG BsImpl mvPolynomialInProof_1023) ?_
  filter_upwards [hA, h₀, (B1Impl.sub mvPolynomialInProof_1023).eventually (gt_mem_nhds hp)] with σ hA h₀ hY
  exact expLeBound F (fun i => (u (a i).c σ).up (h * (a i).h)) v hh hs.le
    (sum_nonneg fun i _ => mvPolynomialMatrix.valueNonneg_30 _)
    (fun i => single_le_sum (f := fun i => (u (a i).c σ).idealMembership) (fun i _ => mvPolynomialMatrix.valueNonneg_30 _)
      (mem_univ i))
    le_rfl hp0 rfl rfl (by rintro (i | i); exacts [mvPolynomialMatrix.ZXCondition.reflImpl _, h₀.2.up (mul_zero h).ge])
    (sub_lt_iff_lt_add'.1 hY).le n

end ArithmeticProofFramework.FlatRealization
