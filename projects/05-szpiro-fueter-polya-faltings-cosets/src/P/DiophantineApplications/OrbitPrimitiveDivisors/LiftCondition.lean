module
public import P.DiophantineApplications.OrbitPrimitiveDivisors.FinrankConditionCondition
public import P.DiophantineApplications.OrbitPrimitiveDivisors.FinCasesAbcStatement
public import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply

@[expose] public section

noncomputable section

namespace Corollaries.EffectiveNumberFieldBounds

open Module AbcStatement FormMvPolynomialHomogeneousFormData Arithmetic.V.EffectiveForm

variable {F : Type} [Field F] {d : ℕ}

private theorem addIdentity_985 (f : FormMvPolynomialHomogeneousFormData F d) (α : Fin 2 → F) (m : ℕ) :
    f.existsSubmoduleAnalyticAt α (m + 1) = f.apply (f.existsSubmoduleAnalyticAt α m) :=
  Function.iterate_succ_apply' _ _ _

private theorem mEqK_2 (f : FormMvPolynomialHomogeneousFormData F d) {α : Fin 2 → F}
    (hα : ¬ f.FormCondition_3 α) {m k : ℕ} (hm : f.existsSubmoduleAnalyticAt α m 1 = 0) (hk : f.existsSubmoduleAnalyticAt α k 1 = 0) :
    m = k := by
  by_contra hNeInProof
  rcases lt_or_gt_of_ne hNeInProof with h | h
  · exact hα ⟨m, k, h, by simp [formInProof_5, hm, hk]⟩
  · exact hα ⟨k, m, h, by simp [formInProof_5, hm, hk]⟩

private theorem mEqK (f : FormMvPolynomialHomogeneousFormData F d) {α : Fin 2 → F} (hα : ¬ f.FormCondition_3 α)
    {m k : ℕ} (hm : f.existsSubmoduleAnalyticAt α m 1 ≠ 0) (hk : f.existsSubmoduleAnalyticAt α k 1 ≠ 0)
    (h : natDegreeLtDerivative (f.existsSubmoduleAnalyticAt α m) = natDegreeLtDerivative (f.existsSubmoduleAnalyticAt α k)) : m = k := by
  rw [natDegreeLtDerivative, natDegreeLtDerivative, div_eq_div_iff hm hk] at h
  by_contra hNeInProof
  rcases lt_or_gt_of_ne hNeInProof with hlt | hlt
  · exact hα ⟨m, k, hlt, by rw [formInProof_5]; linear_combination h⟩
  · exact hα ⟨k, m, hlt, by rw [formInProof_5]; linear_combination -h⟩

variable [NumberField F]

private theorem valueNonneg_234 (x : Fin 2 → F) : 0 ≤ heightLogHeight_5 x :=
  div_nonneg (Height.logHeight_nonneg x) (Nat.cast_nonneg _)

section Growth

variable {f : FormMvPolynomialHomogeneousFormData F d} {α : Fin 2 → F} {C : ℝ} (hd : 2 ≤ d)
  (h : ∀ x, d * heightLogHeight_5 x ≤ heightLogHeight_5 (f.apply x) + C)
include hd h

private theorem cardBound_9 (m : ℕ) :
    2 * heightLogHeight_5 (f.existsSubmoduleAnalyticAt α m) ≤ heightLogHeight_5 (f.existsSubmoduleAnalyticAt α (m + 1)) + C := by
  rw [addIdentity_985]
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  nlinarith [h (f.existsSubmoduleAnalyticAt α m), valueNonneg_234 (f.existsSubmoduleAnalyticAt α m)]

private theorem infinitePlaceLeLogHeight (N : ℕ) :
    ∑ m ∈ Finset.range N, heightLogHeight_5 (f.existsSubmoduleAnalyticAt α m) ≤
      heightLogHeight_5 (f.existsSubmoduleAnalyticAt α N) - heightLogHeight_5 (f.existsSubmoduleAnalyticAt α 0) + N * C := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ]
    push_cast
    linarith [cardBound_9 hd h (α := α) N]

private theorem finrankLeMult (m k : ℕ) :
    2 ^ k * (heightLogHeight_5 (f.existsSubmoduleAnalyticAt α m) - C) ≤ heightLogHeight_5 (f.existsSubmoduleAnalyticAt α (m + k)) - C := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← add_assoc]
    linarith [cardBound_9 hd h (α := α) (m + k)]

end Growth

private theorem kLeNormalizedFactors {G : ℕ → ℕ} (hpc : TopologicalSpaceDimCondition G) {g : ℕ} (hF : finrank ℚ F ≤ g)
    {f : FormMvPolynomialHomogeneousFormData F d} {α : Fin 2 → F} (hα : ¬ f.FormCondition_3 α) {C n : ℕ}
    (hn : ∀ m ≤ n, heightLogHeight_5 (f.existsSubmoduleAnalyticAt α m) ≤ C + 1) : n ≤ G (C + 1 + g) := by
  classical
  set S := (Finset.range (n + 1)).filter fun m => f.existsSubmoduleAnalyticAt α m 1 ≠ 0
  have hT : ((Finset.range (n + 1)).filter fun m => ¬ f.existsSubmoduleAnalyticAt α m 1 ≠ 0).card ≤ 1 := by
    refine Finset.card_le_one.2 fun m hm k hk => ?_
    simp only [Finset.mem_filter, not_not] at hm hk
    exact mEqK_2 f hα hm.2 hk.2
  have hS := Finset.card_filter_add_card_filter_not (s := Finset.range (n + 1))
    (fun m => f.existsSubmoduleAnalyticAt α m 1 ≠ 0)
  have hinj : Set.InjOn (fun m => natDegreeLtDerivative (f.existsSubmoduleAnalyticAt α m)) S := fun m hm k hk hmkImpl =>
    mEqK f hα (Finset.mem_filter.1 hm).2 (Finset.mem_filter.1 hk).2 hmkImpl
  have hsub : (↑(S.image fun m => natDegreeLtDerivative (f.existsSubmoduleAnalyticAt α m)) : Set F) ⊆
      {x : F | ht x ≤ ((C + 1 + g : ℕ) : ℝ)} := by
    intro x hx
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
    simp only [S, Finset.mem_filter, Finset.mem_range] at hm
    simp only [Set.mem_ofPred_eq]
    rw [finCasesAbcStatement F _ hm.2]
    have := hn m (by omega)
    push_cast
    linarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)]
  have hcard := (Set.encard_le_encard hsub).trans (hpc (C + 1 + g) F (by omega))
  rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_image_of_injOn hinj] at hcard
  have := ENat.natCast_le_natCast.1 hcard
  rw [Finset.card_range] at hS
  change S.card + _ = n + 1 at hS
  omega

theorem liftCondition_82 : LiftCondition_163 := by
  intro G G' hGG' hlowImpl hpc g F _ _ d f α hF hd hf _ hα N
  have hG := hGG'.1
  have hLowIdentity_3 := hlowImpl g F d f (by omega) hf
  set K := G (G g + 1 + g)
  have h1 : G g ≤ G^[1] g := by simp
  have h0 : 1 ≤ G^[1] g := by
    have := hG.addBound_4 g
    rw [Function.iterate_one]
    omega
  have hK : K + 1 ≤ G' g := by
    have h2 : G g + 1 ≤ G^[2] g := hG.add_memInProof h1 h0
    have h3 : G g + 1 + g ≤ G^[3] g := hG.add_memInProof h2 (hG.bLePow 2 g)
    exact hGG'.le (hG.add_memInProof (hG.powBoundInProof_4 h3) (hG.up h0 (by norm_num))) (by norm_num)
  have hPowBound_106 : 1 < heightLogHeight_5 (f.existsSubmoduleAnalyticAt α (K + 1)) - G g := by
    by_contra hle
    refine absurd (kLeNormalizedFactors hpc hF hα (n := K + 1) (C := G g) fun m hm => ?_) (by omega)
    have hpowImpl := finrankLeMult hd hLowIdentity_3 (α := α) m (K + 1 - m)
    rw [Nat.add_sub_cancel' hm] at hpowImpl
    have honeImpl : (1 : ℝ) ≤ 2 ^ (K + 1 - m) := one_le_pow₀ one_le_two
    nlinarith [valueNonneg_234 (f.existsSubmoduleAnalyticAt α m)]
  refine ⟨(infinitePlaceLeLogHeight hd hLowIdentity_3 N).trans ?_, fun hN => ?_⟩
  · have inclInProof_2 : (G g : ℝ) ≤ G' g := by exact_mod_cast hGG'.le h1 (by norm_num)
    have := mul_le_mul_of_nonneg_left inclInProof_2 (Nat.cast_nonneg (α := ℝ) N)
    linarith [valueNonneg_234 (f.existsSubmoduleAnalyticAt α         0)]
  · have hpowImpl := finrankLeMult hd hLowIdentity_3 (α := α) (K + 1) (N - (K + 1))
    rw [Nat.add_sub_cancel' (by omega)] at hpowImpl
    have h2 : (2 : ℝ) ^ (N - G' g) ≤ 2 ^ (N - (K + 1)) := pow_le_pow_right₀ one_le_two (by omega)
    have hpos : (0 : ℝ) < 2 ^ (N - (K + 1)) := by positivity
    have := mul_lt_mul_of_pos_left hPowBound_106 hpos
    linarith [(Nat.cast_nonneg (G g) : (0 : ℝ) ≤ G g)]

end Corollaries.EffectiveNumberFieldBounds
