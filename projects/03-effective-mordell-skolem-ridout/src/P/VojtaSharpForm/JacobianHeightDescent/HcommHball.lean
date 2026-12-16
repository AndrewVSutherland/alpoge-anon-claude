module
public import P.VojtaSharpForm.JacobianHeightDescent.GermCondition

@[expose] public section

noncomputable section
namespace Arithmetic.V.SharpForm
open Matrix Height Arithmetic.V.EffectiveForm Arithmetic.V.UltrafilterLogDerivatives
open Fintype (card)

section Calculus
variable {K κ ν : Type} [Field K] [CharZero K]

private theorem derivation_sum_apply_2 {ι : Type} (s : Finset ι) (D : ι → Derivation ℚ K K) (y : K) :
    (∑ i ∈ s, D i) y = ∑ i ∈ s, D i y := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s h ih => rw [Finset.sum_cons, Finset.sum_cons, Derivation.add_apply, ih]

private theorem foldrIdentity_6 (v : κ → Derivation ℚ K K) (a : κ) (ℓ : List κ) (g : K) :
    foldrInProof_4 v (a :: ℓ) g = v a (foldrInProof_4 v ℓ g) := rfl

private theorem foldrIdentity_31 (v : κ → Derivation ℚ K K) (hvImpl : ∀ a b g, v a (v b g) = v b (v a g))
    {ℓ hMap_8 : List κ} (h : ℓ.Perm hMap_8) (g : K) : foldrInProof_4 v ℓ g = foldrInProof_4 v hMap_8 g := by
  induction h with
  | nil => rfl
  | cons a _ ih => rw [foldrIdentity_6, foldrIdentity_6, ih]
  | swap a b ℓ => exact hvImpl b a _
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem derivationCommutatorApplyEq_4 [Fintype κ] (u w : κ → Derivation ℚ K K) (F : Matrix κ κ ℚ)
    (hu : ∀ i, u i = ∑ b, F i b • w b) (hw : ∀ i k, ⁅w i, w k⁆ = 0) (a b : κ) (g : K) :
    u a (u b g) = u b (u a g) := by
  have hc : ∀ i k y, w i (w k y) = w k (w i y) := fun i k y => by
    have h := congrArg (fun D : Derivation ℚ K K => D y) (hw i k)
    simp only [Derivation.commutator_apply] at h
    exact sub_eq_zero.mp h
  simp only [hu, derivation_sum_apply_2, Derivation.smul_apply, map_sum, Derivation.map_smul,
    Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  rw [hc, mul_comm]

private theorem foldrMemSubmodule_2 [Fintype κ] (u w : κ → Derivation ℚ K K) (F : Matrix κ κ ℚ)
    (hu : ∀ i, u i = ∑ b, F i b • w b) (Ψ : ν → K) (ℓ : List κ) :
    foldrInProof_4 u ℓ ∘ Ψ ∈
      Submodule.span ℚ {y | ∃ hMap_8 : List κ, hMap_8.length = ℓ.length ∧ y = foldrInProof_4 w hMap_8 ∘ Ψ} := by
  induction ℓ with
  | nil => exact Submodule.subset_span ⟨[], rfl, rfl⟩
  | cons a ℓ ih =>
    let L : (ν → K) →ₗ[ℚ] (ν → K) := LinearMap.compLeft (u a).toLinearMap ν
    have hL : ∀ (y : ν → K) (l : ν), L y l = u a (y l) := fun y l => rfl
    have key : Submodule.span ℚ {y | ∃ hMap_8 : List κ, hMap_8.length = ℓ.length ∧ y = foldrInProof_4 w hMap_8 ∘ Ψ} ≤
        (Submodule.span ℚ {y | ∃ hMap_8 : List κ, hMap_8.length = (a :: ℓ).length ∧
          y = foldrInProof_4 w hMap_8 ∘ Ψ}).comap L := by
      rw [Submodule.span_le]
      rintro _ ⟨hMap_8, hDecIdentity, rfl⟩
      have hsum : L (foldrInProof_4 w hMap_8 ∘ Ψ) = ∑ b, F a b • (foldrInProof_4 w (b :: hMap_8) ∘ Ψ) := by
        funext l
        simp only [hL, hu, derivation_sum_apply_2, Derivation.smul_apply, Finset.sum_apply, Pi.smul_apply,
          Function.comp_apply, foldrIdentity_6]
      rw [SetLike.mem_coe, Submodule.mem_comap, hsum]
      exact Submodule.sum_mem _ fun b _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨b :: hMap_8, by simp [hDecIdentity], rfl⟩)
    exact key ih

end Calculus

section Values
variable {K ν : Type} [Field K] (z : PointImpl K ℚ)

private theorem pointEq {y : K} (h : y ∈ z.A) : z.val y = z.φ ⟨y, h⟩ := by
  simp [PointImpl.val, h]

private theorem addNePadicValRat {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) :
    z.val (x + y) = z.val x + z.val y := by
  rw [pointEq z (add_mem hx hy), pointEq z hx, pointEq z hy, ← map_add]
  rfl

private theorem algebraMapInProof_2 {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) :
    z.val (x * y) = z.val x * z.val y := by
  rw [pointEq z (mul_mem hx hy), pointEq z hx, pointEq z hy, ← map_mul]
  rfl

private theorem rIdentity_5 [CharZero K] (hz : Arithmetic.V.EffectiveLogDerivatives.SubmonoidEtaleCoordinatesIsOpenData z) (q : ℚ) :
    (q : K) ∈ z.A ∧ z.val (q : K) = q := by
  have hd : ((q.den : ℕ) : K) ∈ z.A := natCast_mem _ _
  have hHasDerivAtEqDifferentiableAt : z.val ((q.den : ℕ) : K) = q.den := by
    rw [pointEq z hd]
    have : (⟨((q.den : ℕ) : K), hd⟩ : z.A) = ((q.den : ℕ) : z.A) := rfl
    rw [this, map_natCast]
  have hinv : ((q.den : ℕ) : K)⁻¹ ∈ z.A := hz _ hd (by rw [hHasDerivAtEqDifferentiableAt]; exact_mod_cast q.den_ne_zero)
  have hn : ((q.num : ℤ) : K) ∈ z.A := intCast_mem _ _
  have hq : (q : K) = (q.num : K) * ((q.den : ℕ) : K)⁻¹ := by rw [Rat.cast_def, div_eq_mul_inv]
  have hmem : (q : K) ∈ z.A := hq ▸ mul_mem hn hinv
  refine ⟨hmem, ?_⟩
  have hnum : z.val ((q.num : ℤ) : K) = q.num := by
    rw [pointEq z hn]
    have : (⟨((q.num : ℤ) : K), hn⟩ : z.A) = ((q.num : ℤ) : z.A) := rfl
    rw [this, map_intCast]
  have hprodImpl : (q : K) * ((q.den : ℕ) : K) = ((q.num : ℤ) : K) := by
    exact_mod_cast Rat.mul_den_eq_num q
  have h := algebraMapInProof_2 z hmem hd
  rw [hprodImpl, hnum, hHasDerivAtEqDifferentiableAt] at h
  have hden : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  rw [eq_div_iff hden |>.mpr h.symm, Rat.num_div_den]

private theorem submoduleMembership_66 [CharZero K] (hz : Arithmetic.V.EffectiveLogDerivatives.SubmonoidEtaleCoordinatesIsOpenData z) (S : Set (ν → K))
    (hS : ∀ y ∈ S, ∀ l, y l ∈ z.A)
    {y : ν → K} (hy : y ∈ Submodule.span ℚ S) :
    (∀ l, y l ∈ z.A) ∧ z.val ∘ y ∈ Submodule.span ℚ ((fun x => z.val ∘ x) '' S) := by
  induction hy using Submodule.span_induction with
  | mem x hx => exact ⟨hS x hx, Submodule.subset_span ⟨x, hx, rfl⟩⟩
  | zero =>
    refine ⟨fun _ => zero_mem _, ?_⟩
    convert Submodule.zero_mem _ using 1
    funext l
    simp only [Function.comp_apply, Pi.zero_apply]
    rw [pointEq z (zero_mem _)]
    exact map_zero z.φ
  | add x y _ _ hx hy =>
    refine ⟨fun l => add_mem (hx.1 l) (hy.1 l), ?_⟩
    convert Submodule.add_mem _ hx.2 hy.2 using 1
    funext l
    simp only [Function.comp_apply, Pi.add_apply]
    exact addNePadicValRat z (hx.1 l) (hy.1 l)
  | smul q x _ hx =>
    obtain ⟨hq, polynomialAeval_26⟩ := rIdentity_5 z hz q
    refine ⟨fun l => ?_, ?_⟩
    · rw [Pi.smul_apply, Rat.smul_def]
      exact mul_mem hq (hx.1 l)
    · convert Submodule.smul_mem _ q hx.2 using 1
      funext l
      simp only [Function.comp_apply, Pi.smul_apply, Rat.smul_def, smul_eq_mul]
      rw [algebraMapInProof_2 z hq (hx.1 l), polynomialAeval_26]

private theorem foldrLeSubmodule {κ : Type} [CharZero K] [Fintype κ] (hz : Arithmetic.V.EffectiveLogDerivatives.SubmonoidEtaleCoordinatesIsOpenData z)
    (u w : κ → Derivation ℚ K K) (F : Matrix κ κ ℚ) (hu : ∀ i, u i = ∑ b, F i b • w b) (Ψ : ν → K)
    (k : ℕ)
    (hA : ∀ ℓ : List κ, ℓ.length < k → ∀ l, foldrInProof_4 w ℓ (Ψ l) ∈ z.A) :
    (∀ ℓ : List κ, ℓ.length < k → ∀ l, foldrInProof_4 u ℓ (Ψ l) ∈ z.A) ∧
      Submodule.span ℚ {x | ∃ ℓ : List κ, ℓ.length < k ∧ x = z.val ∘ foldrInProof_4 u ℓ ∘ Ψ} ≤
        Submodule.span ℚ {x | ∃ ℓ : List κ, ℓ.length < k ∧ x = z.val ∘ foldrInProof_4 w ℓ ∘ Ψ} := by
  have hS : ∀ y ∈ {y | ∃ hMap_8 : List κ, hMap_8.length < k ∧ y = foldrInProof_4 w hMap_8 ∘ Ψ}, ∀ l, y l ∈ z.A := by
    rintro _ ⟨hMap_8, hDecIdentity, rfl⟩ l
    exact hA hMap_8 hDecIdentity l
  have hmem : ∀ ℓ : List κ, ℓ.length < k →
      foldrInProof_4 u ℓ ∘ Ψ ∈
        Submodule.span ℚ {y | ∃ hMap_8 : List κ, hMap_8.length < k ∧ y = foldrInProof_4 w hMap_8 ∘ Ψ} :=
    fun ℓ hℓ => Submodule.span_mono (fun y hy => by
      obtain ⟨hMap_8, h, hy⟩ := hy
      exact ⟨hMap_8, h ▸ hℓ, hy⟩) (foldrMemSubmodule_2 u w F hu Ψ ℓ)
  refine ⟨fun ℓ hℓ l => (submoduleMembership_66 z hz _ hS (hmem ℓ hℓ)).1 l, ?_⟩
  rw [Submodule.span_le]
  rintro _ ⟨ℓ, hℓ, rfl⟩
  refine Submodule.span_mono ?_ (submoduleMembership_66 z hz _ hS (hmem ℓ hℓ)).2
  rintro _ ⟨y, ⟨hMap_8, hDecIdentity, rfl⟩, rfl⟩
  exact ⟨hMap_8, hDecIdentity, rfl⟩

end Values

private theorem cardLeSum_4 {κ : Type} [Fintype κ] {m : ℕ} (t : Fin m → List κ)
    (ht : ∀ i k, (t i).Perm (t k) → i = k) (j₀ : ℕ) :
    (m - j₀ ^ card κ) * j₀ ≤ ∑ i, (t i).length := by
  classical
  have hS : (Finset.univ.filter fun i => (t i).length < j₀).card ≤ j₀ ^ card κ := by
    have hcard : (Fintype.piFinset fun _ : κ => Finset.range j₀).card = j₀ ^ card κ := by simp
    rw [← hcard]
    refine Finset.card_le_card_of_injOn (fun i c => (t i).count c) ?_ ?_
    · intro i hi
      have hi' := (Finset.mem_filter.1 (Finset.mem_coe.1 hi)).2
      rw [Finset.mem_coe, Fintype.mem_piFinset]
      exact fun c => Finset.mem_range.2 (List.count_le_length.trans_lt hi')
    · intro i _ k _ hik
      exact ht i k (List.perm_iff_count.2 fun c => congrFun hik c)
  have hsplit := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
    (fun i => (t i).length < j₀)
  simp only [Finset.card_univ, Fintype.card_fin] at hsplit
  have h1 : (Finset.univ.filter fun i => ¬ (t i).length < j₀).card • j₀ ≤
      ∑ i ∈ Finset.univ.filter (fun i => ¬ (t i).length < j₀), (t i).length :=
    Finset.card_nsmul_le_sum _ _ _ fun i hi => by simpa using (Finset.mem_filter.1 hi).2
  have h2 : ∑ i ∈ Finset.univ.filter (fun i => ¬ (t i).length < j₀), (t i).length ≤
      ∑ i, (t i).length :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => Nat.zero_le _
  rw [smul_eq_mul] at h1
  calc (m - j₀ ^ card κ) * j₀ ≤ (Finset.univ.filter fun i => ¬ (t i).length < j₀).card * j₀ :=
        Nat.mul_le_mul_right _ (by omega)
    _ ≤ _ := h1.trans h2

theorem hcommHball : SubmoduleConditionCondition_42 := by
  intro logHeightInProof_9 hFLeM_2 𝒢 j ι κ ν _ _ _ _ f v Ψ ε hf hΨ hC hε hcomm hψ hSB
  obtain ⟨E, hE, hball⟩ := hSB
  obtain ⟨eQImpl, hAddEquivIdentity⟩ : ∃ eQImpl : κ → Derivation ℚ 𝒢.K 𝒢.K, ∀ i, eQImpl i = ∑ b, E i b • v b :=
    ⟨_, fun _ => rfl⟩
  have hcast : (fun i => ∑ b, (E i b : 𝒢.K) • v b) = eQImpl := by
    funext i
    rw [hAddEquivIdentity]
    refine Finset.sum_congr rfl fun b _ => ?_
    ext y
    simp [Derivation.smul_apply, Rat.smul_def]
  have hinv : E⁻¹ * E = 1 := Matrix.nonsing_inv_mul E (isUnit_iff_ne_zero.2 hE)
  have hdescInProof_2 : ∀ b, v b = ∑ i, E⁻¹ b i • eQImpl i := by
    intro b
    simp only [hAddEquivIdentity, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul, ← Matrix.mul_apply, hinv, Matrix.one_apply, ite_smul, one_smul,
      zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hS : ∀ k ≤ j + 1, 𝒢.submoduleInProof_206 v Ψ k =
      Submodule.span ℚ {x | ∃ ℓ : List κ, ℓ.length < k ∧ x = 𝒢.z.val ∘ foldrInProof_4 eQImpl ℓ ∘ Ψ} := by
    intro k hk
    have hCoefEqSumNonneg : ∀ ℓ : List κ, ℓ.length < k → ∀ l, foldrInProof_4 v ℓ (Ψ l) ∈ 𝒢.z.A :=
      fun ℓ h l => hΨ ℓ (by omega) l
    have h1 := foldrLeSubmodule 𝒢.z 𝒢.isLocal eQImpl v E hAddEquivIdentity Ψ k hCoefEqSumNonneg
    have h2 := (foldrLeSubmodule 𝒢.z 𝒢.isLocal v eQImpl E⁻¹ hdescInProof_2 Ψ k h1.1).2
    exact le_antisymm h2 h1.2
  have himgImpl : ∀ k, (fun ℓ : List κ => 𝒢.z.val ∘ foldrInProof_4 eQImpl ℓ ∘ Ψ) '' {t' | t'.length < k} =
      {y | ∃ ℓ : List κ, ℓ.length < k ∧ y = 𝒢.z.val ∘ foldrInProof_4 eQImpl ℓ ∘ Ψ} := by
    intro k
    ext y
    constructor
    · rintro ⟨ℓ, hℓ, rfl⟩
      exact ⟨ℓ, hℓ, rfl⟩
    · rintro ⟨ℓ, hℓ, rfl⟩
      exact ⟨ℓ, hℓ, rfl⟩
  have hν : 0 < card ν := by
    rcases isEmpty_or_nonempty ν with h | h
    · exact absurd (funext fun l => isEmptyElim l) hψ
    · exact Fintype.card_pos
  have hδ : (0 : ℝ) < card ν * ε := mul_pos (by exact_mod_cast hν) hε
  obtain ⟨m, t, -, hli, hspanImpl, hminImpl⟩ := hFLeM_2 ν (List κ) (fun ℓ => 𝒢.z.val ∘ foldrInProof_4 eQImpl ℓ ∘ Ψ)
    List.length (j + 1) (𝒢.z.val ∘ Ψ) (card ν * ε) hψ hδ (fun w M hM ℓ hℓ => by
      obtain ⟨y, hy, hyb⟩ := logHeightInProof_9 𝒢 j ι κ ν f v Ψ E w ε M hf hΨ hC hε.le (hball w) hM ℓ (by omega)
      rw [hcast, hS _ (by omega), ← himgImpl] at hy
      exact ⟨y, hy, hyb⟩)
  have hspan' : Submodule.span ℚ (Set.range ((fun ℓ => 𝒢.z.val ∘ foldrInProof_4 eQImpl ℓ ∘ Ψ) ∘ t)) =
      𝒢.submoduleInProof_206 v Ψ (j + 1) := by
    rw [hspanImpl, himgImpl, hS _ le_rfl]
  have hm : Module.finrank ℚ (𝒢.submoduleInProof_206 v Ψ (j + 1)) = m := by
    rw [← hspan', finrank_span_eq_card hli, Fintype.card_fin]
  have hHcommIdentity : ∀ a b g, eQImpl a (eQImpl b g) = eQImpl b (eQImpl a g) := derivationCommutatorApplyEq_4 eQImpl v E hAddEquivIdentity hcomm
  have ht : ∀ i k, (t i).Perm (t k) → i = k := by
    intro i k hik
    refine hli.injective ?_
    funext l
    simp only [Function.comp_apply]
    rw [foldrIdentity_31 eQImpl hHcommIdentity hik]
  dsimp only
  rw [hm]
  exact ⟨∑ i, (t i).length, cardLeSum_4 t ht, m,
    Matrix.of ((fun ℓ => 𝒢.z.val ∘ foldrInProof_4 eQImpl ℓ ∘ Ψ) ∘ t), hli, hspan', hminImpl⟩

end Arithmetic.V.SharpForm
