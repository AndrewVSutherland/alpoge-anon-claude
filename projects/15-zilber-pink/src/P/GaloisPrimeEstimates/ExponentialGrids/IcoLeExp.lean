module
public import P.GaloisPrimeEstimates.ExponentialGrids.MaxMin
public import P.GaloisPrimeEstimates.ExponentialGrids.IcoLeExp2

@[expose] public section

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace ZeroFreeHalfPlane

variable {e : ℝ → ℝ} {η h : ℝ}

namespace IcoDisjointIcoConsecutiveIcoUnionTheory

theorem expLtSub (hη : 0 < η) (existsCongr : η ≤ 1 / 5) : Real.exp (-η) < 1 - η / 4 := by
  have h1 : 1 + η ≤ Real.exp η := by linarith [Real.add_one_le_exp η]
  have h2 : Real.exp (-η) * Real.exp η = 1 := by rw [← Real.exp_add]; simp
  have h3 : 0 < Real.exp (-η) := Real.exp_pos _
  nlinarith

end IcoDisjointIcoConsecutiveIcoUnionTheory

open IcoDisjointIcoConsecutiveIcoUnionTheory

theorem valueEqZero_419 (he : ContDiffTsupportCondition η e) (hη : 0 < η) (existsCongr : η ≤ 1 / 5) (hh : 0 < h) {r : ℤ}
    (hr : (icc_2 η h : ℤ) < |r|) : expInProof_49 e h r = 0 := by
  by_contra hNeInProof
  have hs := he.supp _ hNeInProof
  have hρ : η / h ≤ (icc_2 η h : ℝ) := Nat.le_ceil _
  have h1 : ((icc_2 η h : ℤ) : ℝ) + 1 ≤ |(r : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast (show (icc_2 η h : ℤ) + 1 ≤ |r| by omega)
  have h2 : η < |(r : ℝ)| * h := by
    have : η / h < |(r : ℝ)| := by push_cast at h1; linarith
    rwa [div_lt_iff₀ hh] at this
  rcases le_or_gt 0 r with h0 | h0
  · have hr0 : (0 : ℝ) ≤ r := by exact_mod_cast h0
    rw [abs_of_nonneg hr0] at h2
    have h3 : Real.exp η < Real.exp (r * h) := Real.exp_lt_exp.mpr h2
    have h4 : η + 1 ≤ Real.exp η := Real.add_one_le_exp η
    linarith [hs.2]
  · have hr0 : (r : ℝ) < 0 := by exact_mod_cast h0
    rw [abs_of_neg hr0] at h2
    have h3 : Real.exp (r * h) < Real.exp (-η) := Real.exp_lt_exp.mpr (by linarith)
    linarith [hs.1, expLtSub       hη existsCongr]

namespace IcoDisjointIcoConsecutiveIcoUnionTheory

theorem icoEqIoc_2 (j₁ j₂ t : ℤ) :
    ∑ j ∈ Finset.Ico j₁ j₂, expInProof_49 e h (t - j) = ∑ r ∈ Finset.Ioc (t - j₂) (t - j₁), expInProof_49 e h r := by
  apply Finset.sum_nbij' (fun j => t - j) (fun r => t - r)
  · intro j hj; simp only [Finset.mem_Ico, Finset.mem_Ioc] at hj ⊢; omega
  · intro r hr; simp only [Finset.mem_Ico, Finset.mem_Ioc] at hr ⊢; omega
  · intro j _; ring
  · intro r _; ring
  · intro j _; rfl

theorem sumEqFilter_5 (he : ContDiffTsupportCondition η e) (hη : 0 < η) (existsCongr : η ≤ 1 / 5) (hh : 0 < h) (s : Finset ℤ) :
    ∑ r ∈ s, expInProof_49 e h r =
      ∑ r ∈ s.filter (fun r => -(icc_2 η h : ℤ) ≤ r ∧ r ≤ icc_2 η h), expInProof_49 e h r := by
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun r _ => ?_
  split_ifs with hr
  · rfl
  · exact valueEqZero_419 he hη existsCongr hh (by rw [lt_abs]; omega)

theorem iocIdentity_24 (he : ContDiffTsupportCondition η e) (hη : 0 < η) (existsCongr : η ≤ 1 / 5) (hh : 0 < h) (j₁ j₂ t : ℤ) :
    icoExp e η h j₁ j₂ t = (∑ r ∈ (Finset.Ioc (t - j₂) (t - j₁)).filter
      (fun r => -(icc_2 η h : ℤ) ≤ r ∧ r ≤ icc_2 η h), expInProof_49 e h r) / iccExp e η h := by
  rw [icoExp, icoEqIoc_2, sumEqFilter_5 he hη existsCongr hh]

theorem valueNonneg_379 (he : ContDiffTsupportCondition η e) : 0 ≤ iccExp e η h :=
  Finset.sum_nonneg fun _ _ => he.nonneg _

end IcoDisjointIcoConsecutiveIcoUnionTheory

theorem mulBoundInProof_57 (he : ContDiffTsupportCondition η e) (hη : 0 < η) (existsCongr : η ≤ 1 / 5) (hh : 0 < h) (hh' : h ≤ η ^ 2 / 100) :
    η / (50 * h) ≤ iccExp e η h := by
  set M := ⌊η / (9 * h)⌋₊ with hM
  have hX : 500 ≤ η / h := by rw [le_div_iff₀ hh]; nlinarith
  have h9Impl : η / (9 * h) = η / h / 9 := by field_simp
  have hMle : (M : ℝ) * h ≤ η / 9 := by
    have := Nat.floor_le (show 0 ≤ η / (9 * h) by positivity)
    rw [← hM] at this
    calc (M : ℝ) * h ≤ η / (9 * h) * h := by gcongr
      _ = η / 9 := by field_simp
  have hMLtN : η / h / 9 < (M : ℝ) + 1 := by rw [← h9Impl, hM]; exact Nat.lt_floor_add_one _
  have hLamEqBy_12 : M ≤ icc_2 η h := by
    refine (Nat.floor_le_floor ?_).trans (Nat.floor_le_ceil _)
    exact div_le_div_of_nonneg_left hη.le hh (by linarith)
  have hsub : Finset.Icc (-(M : ℤ)) M ⊆ Finset.Icc (-(icc_2 η h : ℤ)) (icc_2 η h) := by
    intro r hr; simp only [Finset.mem_Icc] at hr ⊢; omega
  have hlowImpl : ∀ r ∈ Finset.Icc (-(M : ℤ)) M, (1 / 8 : ℝ) ≤ expInProof_49 e h r := by
    intro r hr
    simp only [Finset.mem_Icc] at hr
    have hr' : |(r : ℝ)| ≤ M := by
      rw [abs_le]; constructor <;> [exact_mod_cast (show -(M : ℤ) ≤ r from hr.1); exact_mod_cast hr.2]
    have hrh : |(r : ℝ) * h| ≤ η / 9 := by
      rw [abs_mul, abs_of_pos hh]; exact (mul_le_mul_of_nonneg_right hr' hh.le).trans hMle
    rw [abs_le] at hrh
    apply he.low
    constructor
    · linarith [Real.add_one_le_exp ((r : ℝ) * h)]
    · have h1 : Real.exp ((r : ℝ) * h) ≤ Real.exp (η / 9) := Real.exp_le_exp.mpr hrh.2
      have h2 : Real.exp (η / 9) < 1 / (1 - η / 9) :=
        Real.exp_bound_div_one_sub_of_interval' (by positivity) (by linarith)
      have h3 : 1 / (1 - η / 9) ≤ 1 + η / 8 := by
        rw [div_le_iff₀ (by linarith)]; nlinarith
      linarith
  have hcard : ((Finset.Icc (-(M : ℤ)) M).card : ℝ) = 2 * M + 1 := by
    rw [Int.card_Icc]
    have : (M + 1 - -(M : ℤ)).toNat = 2 * M + 1 := by omega
    rw [this]; push_cast; ring
  calc η / (50 * h) = η / h / 50 := by field_simp
    _ ≤ (2 * M + 1) * (1 / 8) := by nlinarith
    _ = ((Finset.Icc (-(M : ℤ)) M).card : ℝ) * (1 / 8) := by rw [hcard]
    _ ≤ ∑ r ∈ Finset.Icc (-(M : ℤ)) M, expInProof_49 e h r := by
        rw [← nsmul_eq_mul]; exact Finset.card_nsmul_le_sum _ _ _ hlowImpl
    _ ≤ iccExp e η h :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => he.nonneg _

theorem addIdentity_340 {j₁ j₂ j₃ : ℤ} (h₁₂ : j₁ ≤ j₂) (h₂₃ : j₂ ≤ j₃) (t : ℤ) :
    icoExp e η h j₁ j₂ t + icoExp e η h j₂ j₃ t = icoExp e η h j₁ j₃ t := by
  rw [icoExp, icoExp, icoExp, ← add_div, ← Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive j₁ j₂ j₃),
    Finset.Ico_union_Ico_eq_Ico h₁₂ h₂₃]

theorem iccMembership (he : ContDiffTsupportCondition η e) (hη : 0 < η) (existsCongr : η ≤ 1 / 5) (hh : 0 < h) (hh' : h ≤ η ^ 2 / 100)
    (j₁ j₂ t : ℤ) : icoExp e η h j₁ j₂ t ∈ Set.Icc 0 1 := by
  have hS : 0 < iccExp e η h := lt_of_lt_of_le (by positivity) (mulBoundInProof_57 he hη existsCongr hh hh')
  rw [iocIdentity_24 he hη existsCongr hh]
  constructor
  · exact div_nonneg (Finset.sum_nonneg fun _ _ => he.nonneg _) hS.le
  · rw [div_le_one hS, iccExp]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro r hr; simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc] at hr ⊢; omega
    · intro _ _ _; exact he.nonneg _

theorem valueEqZero_143 (he : ContDiffTsupportCondition η e) (hη : 0 < η) (existsCongr : η ≤ 1 / 5) (hh : 0 < h) {j₁ j₂ t : ℤ}
    (ht : t ∉ Set.Ico (j₁ - icc_2 η h) (j₂ + icc_2 η h)) : icoExp e η h j₁ j₂ t = 0 := by
  rw [iocIdentity_24 he hη existsCongr hh]
  rw [Set.mem_Ico] at ht
  have : (Finset.Ioc (t - j₂) (t - j₁)).filter (fun r => -(icc_2 η h : ℤ) ≤ r ∧ r ≤ icc_2 η h) = ∅ := by
    ext r; simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.notMem_empty, iff_false]; omega
  rw [this, Finset.sum_empty, zero_div]

theorem oneIdentity_92 (he : ContDiffTsupportCondition η e) (hη : 0 < η) (existsCongr : η ≤ 1 / 5) (hh : 0 < h) (hh' : h ≤ η ^ 2 / 100)
    {j₁ j₂ t : ℤ} (ht : t ∈ Set.Ico (j₁ + icc_2 η h) (j₂ - icc_2 η h)) :
    icoExp e η h j₁ j₂ t = 1 := by
  have hS : 0 < iccExp e η h := lt_of_lt_of_le (by positivity) (mulBoundInProof_57 he hη existsCongr hh hh')
  rw [iocIdentity_24 he hη existsCongr hh]
  rw [Set.mem_Ico] at ht
  have : (Finset.Ioc (t - j₂) (t - j₁)).filter (fun r => -(icc_2 η h : ℤ) ≤ r ∧ r ≤ icc_2 η h) =
      Finset.Icc (-(icc_2 η h : ℤ)) (icc_2 η h) := by
    ext r; simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc]; omega
  rw [this]
  exact div_self hS.ne'

theorem monotoneOnIic (he : ContDiffTsupportCondition η e) (hη : 0 < η) (existsCongr : η ≤ 1 / 5) (hh : 0 < h) (j₁ j₂ : ℤ) :
    MonotoneOn (icoExp e η h j₁ j₂) (Set.Iic (j₂ - icc_2 η h - 1)) := by
  intro t _ t' ht' htt'
  simp only [Set.mem_Iic] at ht'
  rw [iocIdentity_24 he hη existsCongr hh, iocIdentity_24 he hη existsCongr hh]
  apply div_le_div_of_nonneg_right _ (valueNonneg_379 he)
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro r hr; simp only [Finset.mem_filter, Finset.mem_Ioc] at hr ⊢; omega
  · intro _ _ _; exact he.nonneg _

theorem antitoneOnIci (he : ContDiffTsupportCondition η e) (hη : 0 < η) (existsCongr : η ≤ 1 / 5) (hh : 0 < h) (j₁ j₂ : ℤ) :
    AntitoneOn (icoExp e η h j₁ j₂) (Set.Ici (j₁ + icc_2 η h)) := by
  intro t ht t' _ htt'
  simp only [Set.mem_Ici] at ht
  rw [iocIdentity_24 he hη existsCongr hh, iocIdentity_24 he hη existsCongr hh]
  apply div_le_div_of_nonneg_right _ (valueNonneg_379 he)
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro r hr; simp only [Finset.mem_filter, Finset.mem_Ioc] at hr ⊢; omega
  · intro _ _ _; exact he.nonneg _

theorem expHh (he : ContDiffTsupportCondition η e) (hη : 0 < η) (existsCongr : η ≤ 1 / 5) (hh : 0 < h)
    (hh' : h ≤ η ^ 2 / 100) {β μ : ℝ} (hβ : 0 < β) {t j : ℤ}
    (hμ : μ ∈ Set.Icc (β * Real.exp (t * h)) (β * Real.exp ((t + 1) * h))) :
    |e (μ / (β * Real.exp (j * h))) - expInProof_49 e h (t - j)| ≤ 5 * h / η :=
  IcoEqEmptyOfLeCompDivTheory.expExpBound he hη existsCongr hh hh' hβ hμ

theorem icoLeExp_2 (he : ContDiffTsupportCondition η e) (hη : 0 < η) (existsCongr : η ≤ 1 / 5) (hh : 0 < h)
    (hh' : h ≤ η ^ 2 / 100) {β : ℝ} (hβ : 0 < β) (j₁ j₂ : ℤ) :
    ∑ j ∈ Finset.Ico j₁ j₂, β * Real.exp (j * h) * (∫ x, e x) / iccExp e η h ≤
      (∫ μ, logInProof_12 e η h β j₁ j₂ μ) + 500 * (β * Real.exp ((j₂ + icc_2 η h) * h)) * h / η ^ 2 :=
  IcoEqEmptyOfLeCompDivTheory.icoLeExp_4 he hη existsCongr hh hh' hβ j₁ j₂

theorem icoLeExp (he : ContDiffTsupportCondition η e) (hη : 0 < η) (existsCongr : η ≤ 1 / 5) (hh : 0 < h)
    (hh' : h ≤ η ^ 2 / 100) {β : ℝ} (hβ : 0 < β) (j₁ j₂ : ℤ) :
    ∑ j ∈ Finset.Ico j₁ j₂, β * Real.exp (j * h) / iccExp e η h ≤
      100 * (β * Real.exp ((j₂ + icc_2 η h) * h)) / η :=
  IcoEqEmptyOfLeCompDivTheory.icoLeExp_3 he hη existsCongr hh hh' hβ j₁ j₂

end ZeroFreeHalfPlane
