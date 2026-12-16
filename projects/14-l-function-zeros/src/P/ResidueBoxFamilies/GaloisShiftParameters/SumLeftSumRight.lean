module

public import P.ResidueBoxFamilies.GaloisShiftParameters.ArtinLSeries3
public import P.ResidueBoxFamilies.GaloisShiftParameters.RexpAbsNonneg

@[expose] public section

namespace ArtinLSeries.SubTranscendentalCondition

open Real MeasureTheory

variable {G : Type*} [Group G] [Fintype G]

structure SumLeftLamSumRightSumLeftData (Φ : (G → ℝ → ℝ) → (G → ℝ → ℝ) → ℝ) : Prop where
  sum_left : ∀ {ι : Type} (s : Finset ι) (f : ι → G → ℝ → ℝ) (g : G → ℝ → ℝ),
    (∀ i ∈ s, lamInProof (f i)) → lamInProof g → Φ (∑ i ∈ s, f i) g = ∑ i ∈ s, Φ (f i) g
  sum_right : ∀ {ι : Type} (s : Finset ι) (f : G → ℝ → ℝ) (g : ι → G → ℝ → ℝ),
    lamInProof f → (∀ i ∈ s, lamInProof (g i)) → Φ f (∑ i ∈ s, g i) = ∑ i ∈ s, Φ f (g i)
  smul_left : ∀ (c : ℝ) (f g : G → ℝ → ℝ), Φ (c • f) g = c * Φ f g
  smul_right : ∀ (c : ℝ) (f g : G → ℝ → ℝ), Φ f (c • g) = c * Φ f g

theorem iicRexp_3 (sh : G → ℕ → ℝ) (K0 : ℕ) (T : ℝ) : SumLeftLamSumRightSumLeftData (iicRexp_2 sh K0 T) :=
  ⟨fun s f _ hf hg => iicRexpIdentity_4 sh K0 T s f hf hg,
    fun s _ g hf hg => iicRexpIdentity_2 sh K0 T s hf g hg,
    iicRexpIdentity_5 sh K0 T, iicRexpIdentity_3 sh K0 T⟩

theorem mulGt_119 (T : ℝ) :
    SumLeftLamSumRightSumLeftData (fun f g : G → ℝ → ℝ => rexpInProof T f * eNNRealLeMetric T g) := by
  refine ⟨fun s f g hf _ => ?_, fun s f g _ hg => ?_, fun c f g => ?_, fun c f g => ?_⟩
  · simp only [sumIdentity_99 T s f hf, Finset.sum_mul]
  · simp only [eNNRealIdentity_2 T s g hg, Finset.mul_sum]
  · simp only [mulIdentity_422, mul_assoc]
  · simp only [coneIdentity_29]
    ring

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {ι : Type} [Fintype ι] [DecidableEq ι]

noncomputable def cardInProof_65 (X : F → G → ℝ → ℝ) : G → ℝ → ℝ :=
  (Fintype.card F : ℝ)⁻¹ • ∑ u, X u

noncomputable def artinLSeries_29 (e : ι → F) (X : ι → F → G → ℝ → ℝ) (differentiableOnIdentity : F × F) : G → ℝ → ℝ :=
  ∑ i, X i (differentiableOnIdentity.1 * e i + differentiableOnIdentity.2)

noncomputable def cardInProof_59 (Φ : F × F → ℝ) : ℝ :=
  ((Fintype.card F : ℝ)⁻¹) ^ 2 * ∑ differentiableOnIdentity, Φ differentiableOnIdentity

theorem cardIdentity_141 {Φ : (G → ℝ → ℝ) → (G → ℝ → ℝ) → ℝ} (hΦ : SumLeftLamSumRightSumLeftData Φ) (e : ι → F)
    (he : Function.Injective e) (X : ι → F → G → ℝ → ℝ) (hX : ∀ i u, lamInProof (X i u)) :
    cardInProof_59 (fun differentiableOnIdentity => Φ (artinLSeries_29 e X differentiableOnIdentity) (artinLSeries_29 e X differentiableOnIdentity)) =
      Φ (∑ i, cardInProof_65 (X i)) (∑ i, cardInProof_65 (X i)) - ∑ i, Φ (cardInProof_65 (X i)) (cardInProof_65 (X i)) +
        ∑ i, (Fintype.card F : ℝ)⁻¹ * ∑ u, Φ (X i u) (X i u) := by
  classical
  set c : ℝ := (Fintype.card F : ℝ) with hc
  have hc0 : c ≠ 0 := by rw [hc]; exact_mod_cast Fintype.card_ne_zero
  have hY : ∀ differentiableOnIdentity : F × F, ∀ i, lamInProof (X i (differentiableOnIdentity.1 * e i + differentiableOnIdentity.2)) := fun differentiableOnIdentity i => hX _ _
  have hm : ∀ i, lamInProof (cardInProof_65 (X i)) := fun i =>
    (lamGtSum Finset.univ (X i) fun u _ => hX i u).smul _
  have hexpImpl : ∀ differentiableOnIdentity : F × F, Φ (artinLSeries_29 e X differentiableOnIdentity) (artinLSeries_29 e X differentiableOnIdentity) =
      ∑ i, ∑ j, Φ (X i (differentiableOnIdentity.1 * e i + differentiableOnIdentity.2)) (X j (differentiableOnIdentity.1 * e j + differentiableOnIdentity.2)) := by
    intro differentiableOnIdentity
    unfold artinLSeries_29
    rw [hΦ.sum_left _ _ _ (fun i _ => hY differentiableOnIdentity i) (lamGtSum _ _ fun j _ => hY differentiableOnIdentity j)]
    exact Finset.sum_congr rfl fun i _ =>
      hΦ.sum_right _ _ _ (hY differentiableOnIdentity i) (fun j _ => hY differentiableOnIdentity j)
  have hmm : ∀ i j, Φ (cardInProof_65 (X i)) (cardInProof_65 (X j)) =
      c⁻¹ * c⁻¹ * ∑ u, ∑ v, Φ (X i u) (X j v) := by
    intro i j
    unfold cardInProof_65
    rw [hΦ.smul_left, hΦ.smul_right,
      hΦ.sum_left _ _ _ (fun u _ => hX i u) (lamGtSum _ _ fun v _ => hX j v),
      Finset.sum_congr rfl fun u _ =>
        hΦ.sum_right Finset.univ (X i u) (X j) (hX i u) fun v _ => hX j v]
    ring
  have hsum : Φ (∑ i, cardInProof_65 (X i)) (∑ i, cardInProof_65 (X i)) =
      ∑ i, ∑ j, Φ (cardInProof_65 (X i)) (cardInProof_65 (X j)) := by
    rw [hΦ.sum_left _ _ _ (fun i _ => hm i) (lamGtSum _ _ fun j _ => hm j)]
    exact Finset.sum_congr rfl fun i _ => hΦ.sum_right _ _ _ (hm i) (fun j _ => hm j)
  unfold cardInProof_59
  simp only [hexpImpl]
  rw [sumEqCard_7 e he (fun i j u v => Φ (X i u) (X j v)), hsum]
  simp only [hmm]
  conv_lhs => rw [Finset.mul_sum]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_lhs => rw [Finset.mul_sum]
  have key : ∀ j, c⁻¹ ^ 2 * (if i = j then c * ∑ u, Φ (X i u) (X i u)
      else ∑ u, ∑ v, Φ (X i u) (X j v)) =
      c⁻¹ * c⁻¹ * ∑ u, ∑ v, Φ (X i u) (X j v) +
        (if i = j then c⁻¹ * ∑ u, Φ (X i u) (X i u) -
          c⁻¹ * c⁻¹ * ∑ u, ∑ v, Φ (X i u) (X j v) else 0) := by
    intro j
    split_ifs
    · field_simp
      ring
    · ring
  rw [Finset.sum_congr rfl fun j _ => key j]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  ring

theorem aLeAdd_7 {X : F → G → ℝ → ℝ} {A w : ℝ}
    (hA : ∀ u τ v, X u τ v ≠ 0 → A ≤ v ∧ v < A + w) (τ : G) (v : ℝ)
    (h : cardInProof_65 X τ v ≠ 0) : A ≤ v ∧ v < A + w := by
  have h' : ∑ u, X u τ v ≠ 0 := by
    intro h0
    apply h
    simp [cardInProof_65, Finset.sum_apply, h0]
  obtain ⟨u, -, hu⟩ := Finset.exists_ne_zero_of_sum_ne_zero h'
  exact hA u τ v hu

theorem cardEqArtinLSeries (sh : G → ℕ → ℝ) (K0 : ℕ) (T : ℝ) (e : ι → F)
    (he : Function.Injective e) (X : ι → F → G → ℝ → ℝ) (hX : ∀ i u, lamInProof (X i u)) {w : ℝ}
    (hw : w ≤ Real.log 2)
    (hA : ∀ i, ∃ A : ℝ, ∀ u τ v, X i u τ v ≠ 0 → A ≤ v ∧ v < A + w) :
    cardInProof_59 (fun differentiableOnIdentity => ArtinLSeries.iicRexp sh K0 T (artinLSeries_29 e X differentiableOnIdentity)) =
      ArtinLSeries.iicRexp sh K0 T (∑ i, cardInProof_65 (X i)) := by
  simp only [artinLSeriesEqIicRexp]
  rw [cardIdentity_141 (iicRexp_3 sh K0 T) e he X hX]
  have h1 : ∀ i, iicRexp_2 sh K0 T (cardInProof_65 (X i)) (cardInProof_65 (X i)) = 0 := fun i => by
    obtain ⟨A, hA⟩ := hA i
    exact iicRexpEqZero sh T hw (aLeAdd_7 hA) (aLeAdd_7 hA)
  have h2 : ∀ i u, iicRexp_2 sh K0 T (X i u) (X i u) = 0 := fun i u => by
    obtain ⟨A, hA⟩ := hA i
    exact iicRexpEqZero sh T hw (hA u) (hA u)
  simp [h1, h2]

theorem cardBound_212 (T : ℝ) (hT : 0 ≤ T) (e : ι → F) (he : Function.Injective e)
    (X : ι → F → G → ℝ → ℝ) (hX : ∀ i u, lamInProof (X i u)) (hpos : ∀ i u τ v, 0 ≤ X i u τ v) :
    cardInProof_59 (fun differentiableOnIdentity => rexpInProof T (artinLSeries_29 e X differentiableOnIdentity) * eNNRealLeMetric T (artinLSeries_29 e X differentiableOnIdentity)) ≤
      rexpInProof T (∑ i, cardInProof_65 (X i)) * eNNRealLeMetric T (∑ i, cardInProof_65 (X i)) +
        ∑ i, (Fintype.card F : ℝ)⁻¹ * ∑ u, rexpInProof T (X i u) * eNNRealLeMetric T (X i u) := by
  rw [cardIdentity_141 (mulGt_119 T) e he X hX]
  have hm : ∀ i τ v, 0 ≤ cardInProof_65 (X i) τ v := fun i τ v => by
    simp only [cardInProof_65, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun u _ => hpos i u τ v)
  have hd : 0 ≤ ∑ i, rexpInProof T (cardInProof_65 (X i)) * eNNRealLeMetric T (cardInProof_65 (X i)) := by
    refine Finset.sum_nonneg fun i _ => mul_nonneg ?_ ?_
    · exact Finset.sum_nonneg fun τ _ => intervalIntegral.integral_nonneg hT
        fun v _ => mul_nonneg (hm i τ v) (Real.exp_pos _).le
    · exact Finset.sum_nonneg fun τ _ => intervalIntegral.integral_nonneg hT
        fun v _ => hm i τ v
  linarith

end ArtinLSeries.SubTranscendentalCondition
