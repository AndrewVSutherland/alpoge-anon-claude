module
public import P.EffectiveVojtaInequality.SumProductEstimates.Count2

@[expose] public section

noncomputable section
namespace Corollaries.SumProduct.SumPiFinsetApplyMapOrderEmbOfFinTheory
open Finset Real NumberField IsDedekindDomain Module Arithmetic.V.EffectiveForm Corollaries.SumProduct
open scoped Classical

noncomputable def valuationIdentityNormFinrank {K : Type} [Field K] [NumberField K] (S : Finset (HeightOneSpectrum (𝓞 K)))
    (Δ : HeightOneSpectrum (𝓞 K) → ℕ) (x : K) : ℝ :=
  ∑ q ∈ S with (x = 1 ∨ (Δ q : ℤ) ≤ 3 * valuationIdentity q (x - 1)), (Δ q : ℝ) / 3 * normFinrank q / finrank ℚ K

theorem exceptionalInProof_4 {σ τ F : Type} [CommRing F] {ι : σ → τ} (hι : Function.Injective ι)
    {v : τ → F} {e E : ℕ} (he : e ≤ E) (h : Exceptional e (v ∘ ι)) : Exceptional E v := by
  obtain ⟨H, hH0, ⟨hdegImpl, hcoefImpl⟩, logHeightLeFinrank⟩ := h
  refine ⟨MvPolynomial.rename ι H, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro h0
    apply hH0
    apply MvPolynomial.rename_injective ι hι
    simpa using h0
  · exact (MvPolynomial.totalDegree_rename_le ι H).trans (hdegImpl.trans he)
  · rw [MvPolynomial.support_rename_of_injective hι,
      Finset.sum_image (fun a _ b _ hab => Finsupp.mapDomain_injective hι hab)]
    simp only [MvPolynomial.coeff_rename_mapDomain ι hι]
    exact hcoefImpl.trans (Nat.pow_le_pow_right (by norm_num) he)
  · rw [MvPolynomial.aeval_rename]
    exact logHeightLeFinrank

private theorem logNonneg_3 {K : Type} [Field K] [NumberField K] (q : HeightOneSpectrum (𝓞 K)) :
    0 ≤ normFinrank q :=
  Real.log_natCast_nonneg _

private theorem normFinrankBound_5 {K : Type} [Field K] [NumberField K] (S : Finset (HeightOneSpectrum (𝓞 K)))
    (Δ : HeightOneSpectrum (𝓞 K) → ℕ) (x : K) :
    valuationIdentityNormFinrank S Δ x ≤ (∑ q ∈ S, (Δ q : ℝ) * normFinrank q) / finrank ℚ K / 3 := by
  calc valuationIdentityNormFinrank S Δ x ≤ ∑ q ∈ S, (Δ q : ℝ) / 3 * normFinrank q / finrank ℚ K :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun q _ _ =>
          div_nonneg (mul_nonneg (by positivity) (logNonneg_3 q)) (by positivity)
    _ = _ := by
        rw [Finset.sum_div, Finset.sum_div]
        exact Finset.sum_congr rfl fun q _ => by ring

private theorem affineHeightNonneg {K : Type} [Field K] [NumberField K] (x : K) : 0 ≤ affineHeightImpl x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (by positivity)

private theorem valuationIdentityIdentity_2 {K : Type} [Field K] [NumberField K] (q : HeightOneSpectrum (𝓞 K)) {x y : K}
    (hx : x ≠ 0) (hy : y ≠ 0) : valuationIdentity q (x / y) = valuationIdentity q x - valuationIdentity q y := by
  unfold valuationIdentity
  rw [map_div₀, WithZero.log_div ((Valuation.ne_zero_iff _).2 hx) ((Valuation.ne_zero_iff _).2 hy)]
  ring

private theorem univLeB_2 {K : Type} [Field K] [NumberField K]
    (S : Finset (HeightOneSpectrum (𝓞 K))) (Δ : HeightOneSpectrum (𝓞 K) → ℕ) (k E : ℕ) (T B : ℝ)
    (hunits : ∀ k' ≤ k, ∀ (s : K) (u : Fin k' → K), s ≠ 0 → (∀ j, u j ≠ 0 ∧ u j ≠ 1) →
      (∀ q ∉ S, valuationIdentity q s = 0 ∧ ∀ j, valuationIdentity q (u j) = 0) → affineHeightImpl s ≤ T → (∀ j, affineHeightImpl (u j) ≤ T) →
      ¬ Exceptional E (fun o : Option (Fin k') => o.elim s u) →
        (∑ q ∈ S, ∑ j, (max 0 (valuationIdentity q (u j - 1)) : ℝ) * normFinrank q) / finrank ℚ K ≤ B)
    (v : Fin (k + 1) → K) (hv0Impl : ∀ i, v i ≠ 0) (hvSImpl : ∀ i, ∀ q ∉ S, valuationIdentity q (v i) = 0)
    (hexc : ¬ Exceptional E v) (honeImpl : ∀ j : Fin k, v j.succ ≠ 1) (hs : affineHeightImpl (v 0) ≤ T) :
    ∑ j ∈ (univ : Finset (Fin k)).filter (fun j => affineHeightImpl (v j.succ) ≤ T), valuationIdentityNormFinrank S Δ (v j.succ) ≤ B := by
  set J := (univ : Finset (Fin k)).filter (fun j => affineHeightImpl (v j.succ) ≤ T) with hJImpl
  set emb := J.orderEmbOfFin rfl
  set u : Fin #J → K := fun i => v (emb i).succ with hu
  have hsum : ∀ f : K → ℝ, ∑ j ∈ J, f (v j.succ) = ∑ i, f (u i) := by
    intro f
    calc ∑ j ∈ J, f (v j.succ) = ∑ j ∈ (univ : Finset (Fin #J)).map emb.toEmbedding, f (v j.succ) := by
          rw [Finset.map_orderEmbOfFin_univ J rfl]
      _ = ∑ i, f (u i) := Finset.sum_map _ _ _
  have hJLeLog : #J ≤ k := (Finset.card_filter_le _ _).trans (by simp)
  have hinj : Function.Injective
      (fun o : Option (Fin #J) => o.elim (0 : Fin (k + 1)) fun i => (emb i).succ) := by
    intro a b hab
    rcases a with _ | a <;> rcases b with _ | b
    · rfl
    · exact absurd (hab.symm : (emb b).succ = 0) (Fin.succ_ne_zero _)
    · exact absurd (hab : (emb a).succ = 0) (Fin.succ_ne_zero _)
    · exact congrArg some (emb.injective (Fin.succ_injective _ hab))
  have hcomp : (v ∘ fun o : Option (Fin #J) => o.elim (0 : Fin (k + 1)) fun i => (emb i).succ) =
      fun o : Option (Fin #J) => o.elim (v 0) u := by
    funext o
    cases o <;> rfl
  have key := hunits #J hJLeLog (v 0) u (hv0Impl 0) (fun i => ⟨hv0Impl _, honeImpl _⟩)
    (fun q hq => ⟨hvSImpl 0 q hq, fun i => hvSImpl _ q hq⟩) hs
    (fun i => (Finset.mem_filter.1 (J.orderEmbOfFin_mem rfl i)).2)
    (fun h => hexc (exceptionalInProof_4 hinj le_rfl (by rw [hcomp]; exact h)))
  rw [hsum]
  refine le_trans ?_ key
  rw [Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.sum_div]
  refine (Finset.sum_le_sum fun q hq => ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ S) fun q _ _ =>
      div_nonneg (mul_nonneg (le_max_left _ _) (logNonneg_3 q)) (by positivity))
  have h3 : (Δ q : ℤ) ≤ 3 * valuationIdentity q (u i - 1) := ((Finset.mem_filter.1 hq).2).resolve_left (honeImpl _)
  have h3Impl : (Δ q : ℝ) ≤ 3 * (valuationIdentity q (u i - 1) : ℝ) := by exact_mod_cast h3
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_right _ (logNonneg_3 q)
  exact le_max_of_le_right (by linarith)

private theorem succLeExceptional {K : Type} [Field K] [NumberField K]
    (S : Finset (HeightOneSpectrum (𝓞 K))) (Δ : HeightOneSpectrum (𝓞 K) → ℕ) (k E : ℕ) (ρ T B : ℝ)
    (kInProof : 0 ≤ ρ) (hρ : ∀ x, valuationIdentityNormFinrank S Δ x ≤ ρ / 3) (hT : 0 < T) (hB : 0 ≤ B)
    (hunits : ∀ k' ≤ k, ∀ (s : K) (u : Fin k' → K), s ≠ 0 → (∀ j, u j ≠ 0 ∧ u j ≠ 1) →
      (∀ q ∉ S, valuationIdentity q s = 0 ∧ ∀ j, valuationIdentity q (u j) = 0) → affineHeightImpl s ≤ T → (∀ j, affineHeightImpl (u j) ≤ T) →
      ¬ Exceptional E (fun o : Option (Fin k') => o.elim s u) →
        (∑ q ∈ S, ∑ j, (max 0 (valuationIdentity q (u j - 1)) : ℝ) * normFinrank q) / finrank ℚ K ≤ B)
    (v : Fin (k + 1) → K) (hv0Impl : ∀ i, v i ≠ 0) (hvSImpl : ∀ i, ∀ q ∉ S, valuationIdentity q (v i) = 0) :
    ∑ j : Fin k, valuationIdentityNormFinrank S Δ (v j.succ) ≤ B + k * ρ / 3 * ((if Exceptional E v then 1 else 0) +
      ∑ j : Fin k, (if v j.succ = 1 then 1 else 0) + affineHeightImpl (v 0) / T) +
      ρ / 3 * ∑ j : Fin k, affineHeightImpl (v j.succ) / T := by
  have hnn : 0 ≤ ∑ j : Fin k, affineHeightImpl (v j.succ) / T :=
    Finset.sum_nonneg fun j _ => div_nonneg (affineHeightNonneg _) hT.le
  have hi0Impl : 0 ≤ (if Exceptional E v then (1 : ℝ) else 0) := by split_ifs <;> norm_num
  have hi1 : 0 ≤ ∑ j : Fin k, (if v j.succ = 1 then (1 : ℝ) else 0) :=
    Finset.sum_nonneg fun j _ => by split_ifs <;> norm_num
  have listHeightLog : 0 ≤ affineHeightImpl (v 0) / T := div_nonneg (affineHeightNonneg _) hT.le
  have sqrtInProof_22 : 0 ≤ (k : ℝ) * ρ / 3 := div_nonneg (mul_nonneg (Nat.cast_nonneg k) kInProof) (by norm_num)
  have hLe_69 : 0 ≤ ρ / 3 := by linarith
  by_cases hUnivGtGood : Exceptional E v ∨ (∃ j : Fin k, v j.succ = 1) ∨ T < affineHeightImpl (v 0)
  · have hallImpl : ∑ j : Fin k, valuationIdentityNormFinrank S Δ (v j.succ) ≤ k * ρ / 3 := by
      have := Finset.sum_le_card_nsmul (univ : Finset (Fin k)) (fun j => valuationIdentityNormFinrank S Δ (v j.succ)) (ρ / 3)
        fun j _ => hρ _
      simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
      linarith
    have h1 : 1 ≤ (if Exceptional E v then (1 : ℝ) else 0) +
        ∑ j : Fin k, (if v j.succ = 1 then (1 : ℝ) else 0) + affineHeightImpl (v 0) / T := by
      rcases hUnivGtGood with h | ⟨j, hj⟩ | h
      · simp only [h, ↓reduceIte]
        linarith
      · have : (1 : ℝ) ≤ ∑ j : Fin k, (if v j.succ = 1 then (1 : ℝ) else 0) := by
          calc (1 : ℝ) = if v j.succ = 1 then 1 else 0 := by simp [hj]
            _ ≤ _ := Finset.single_le_sum (f := fun j : Fin k => if v j.succ = 1 then (1 : ℝ) else 0)
                (fun j _ => by split_ifs <;> norm_num) (Finset.mem_univ j)
        linarith
      · have : 1 < affineHeightImpl (v 0) / T := (one_lt_div hT).2 h
        linarith
    nlinarith [mul_le_mul_of_nonneg_left h1 sqrtInProof_22, mul_nonneg hLe_69 hnn]
  · push Not at hUnivGtGood
    obtain ⟨hexc, honeImpl, hs⟩ := hUnivGtGood
    rw [← Finset.sum_filter_add_sum_filter_not (univ : Finset (Fin k)) (fun j => affineHeightImpl (v j.succ) ≤ T)]
    have h1 := univLeB_2 S Δ k E T B hunits v hv0Impl hvSImpl hexc honeImpl hs
    have h2 : ∑ j ∈ (univ : Finset (Fin k)).filter (fun j => ¬ affineHeightImpl (v j.succ) ≤ T),
        valuationIdentityNormFinrank S Δ (v j.succ) ≤ ρ / 3 * ∑ j : Fin k, affineHeightImpl (v j.succ) / T := by
      rw [Finset.mul_sum]
      refine (Finset.sum_le_sum fun j hj => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset _ _) fun j _ _ => mul_nonneg hLe_69 (div_nonneg (affineHeightNonneg _) hT.le))
      have : 1 < affineHeightImpl (v j.succ) / T := (one_lt_div hT).2 (not_le.1 (Finset.mem_filter.1 hj).2)
      calc valuationIdentityNormFinrank S Δ (v j.succ) ≤ ρ / 3 := hρ _
        _ ≤ ρ / 3 * (affineHeightImpl (v j.succ) / T) := le_mul_of_one_le_right hLe_69 this.le
    have hk : 0 ≤ (k : ℝ) * ρ / 3 * ((if Exceptional E v then 1 else 0) +
        ∑ j : Fin k, (if v j.succ = 1 then (1 : ℝ) else 0) + affineHeightImpl (v 0) / T) :=
      mul_nonneg sqrtInProof_22 (by linarith)
    linarith

theorem sumLeAffineHeight {K : Type} [Field K] [NumberField K] (S : Finset (HeightOneSpectrum (𝓞 K)))
    (Δ : HeightOneSpectrum (𝓞 K) → ℕ) (Γ : Finset K) (c₀ : K) (k E D R₀ : ℕ) (ρ T B : ℝ)
    (h0 : (0 : K) ∉ Γ) (hc₀ : c₀ ∈ Γ) (hValuationIdentityIdentity_27 : ∀ c ∈ Γ, ∀ q ∉ S, valuationIdentity q c = valuationIdentity q c₀)
    (hR : R₀ ≤ #Γ) (hR₀ : 1 ≤ R₀)
    (hρ : ρ = (∑ q ∈ S, (Δ q : ℝ) * normFinrank q) / finrank ℚ K) (hT : 0 < T) (hB : 0 ≤ B)
    (hspecInProof : ∀ (U : Fin (k + 1) → Finset K) (R : ℕ), 1 ≤ R → (∀ j, R ≤ #(U j)) →
      (#((Fintype.piFinset U).filter fun u => Exceptional E u) : ℝ) * R ≤ D * #(Fintype.piFinset U))
    (hunits : ∀ k' ≤ k, ∀ (s : K) (u : Fin k' → K), s ≠ 0 → (∀ j, u j ≠ 0 ∧ u j ≠ 1) →
      (∀ q ∉ S, valuationIdentity q s = 0 ∧ ∀ j, valuationIdentity q (u j) = 0) → affineHeightImpl s ≤ T → (∀ j, affineHeightImpl (u j) ≤ T) →
      ¬ Exceptional E (fun o : Option (Fin k') => o.elim s u) →
        (∑ q ∈ S, ∑ j, (max 0 (valuationIdentity q (u j - 1)) : ℝ) * normFinrank q) / finrank ℚ K ≤ B) :
    (k : ℝ) * ((∑ c ∈ Γ, valuationIdentityNormFinrank S Δ (c / c₀)) / #Γ) ≤
      B + k * ρ / 3 * ((D + k) / R₀) + 2 * k * ρ / (3 * T) * ((∑ c ∈ Γ, affineHeightImpl (c / c₀)) / #Γ) := by
  have hc0 : c₀ ≠ 0 := fun h => h0 (h ▸ hc₀)
  have hne0 : ∀ c ∈ Γ, c ≠ 0 := fun c hc h => h0 (h ▸ hc)
  set Q := Γ.image (· / c₀) with hQ
  have hinj : Set.InjOn (· / c₀) (Γ : Set K) := fun a _ b _ h => (div_left_inj' hc0).1 h
  have hMultisetEqNatDegree_2 : #Q = #Γ := Finset.card_image_of_injOn hinj
  have hNatDegreeEqBy_3 : ∀ f : K → ℝ, ∑ x ∈ Q, f x = ∑ c ∈ Γ, f (c / c₀) := fun f =>
    Finset.sum_image fun a ha b hb h => hinj ha hb h
  have hAevalGtElim : ∀ x ∈ Q, x ≠ 0 := by
    intro x hx
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hx
    exact div_ne_zero (hne0 c hc) hc0
  have hAddLeS : ∀ x ∈ Q, ∀ q ∉ S, valuationIdentity q x = 0 := by
    intro x hx q hq
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hx
    rw [valuationIdentityIdentity_2 q (hne0 c hc) hc0, hValuationIdentityIdentity_27 c hc q hq, sub_self]
  set P := Fintype.piFinset fun _ : Fin (k + 1) => Q with hP
  set N : ℕ := #Γ with hXIdentity_2
  have hN : 1 ≤ N := hR₀.trans hR
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hEmb_4 : (0 : ℝ) < R₀ := by exact_mod_cast hR₀
  have hCardEqCardFilterLe : (#P : ℝ) = (N : ℝ) ^ (k + 1) := by
    rw [hP, Fintype.card_piFinset]
    simp [hMultisetEqNatDegree_2]
  have kInProof : 0 ≤ ρ := by
    rw [hρ]
    exact div_nonneg (Finset.sum_nonneg fun q _ => mul_nonneg (Nat.cast_nonneg _) (logNonneg_3 q))
      (Nat.cast_nonneg _)
  have hLe_69 : ∀ x, valuationIdentityNormFinrank S Δ x ≤ ρ / 3 := fun x => hρ ▸ normFinrankBound_5 S Δ x
  have hAlgebraMapBound_9 : ∀ (f : K → ℝ) (i : Fin (k + 1)), ∑ v ∈ P, f (v i) = (N : ℝ) ^ k * ∑ c ∈ Γ, f (c / c₀) := by
    intro f i
    rw [hP, Fintype.sum_piFinset_apply, hMultisetEqNatDegree_2, hNatDegreeEqBy_3, nsmul_eq_mul]
    simp
  have hexc : (#(P.filter fun u => Exceptional E u) : ℝ) ≤ D * (N : ℝ) ^ k := by
    have := hspecInProof (fun _ => Q) N hN (fun _ => hMultisetEqNatDegree_2.ge)
    rw [← hP, hCardEqCardFilterLe, pow_succ, ← mul_assoc] at this
    exact le_of_mul_le_mul_right this hNpos
  have honeImpl : ∑ c ∈ Γ, (if c / c₀ = 1 then (1 : ℝ) else 0) ≤ 1 := by
    rw [Finset.sum_boole]
    exact_mod_cast Finset.card_le_one.2 fun a ha b hb => by
      rw [Finset.mem_filter, div_eq_one_iff_eq hc0] at ha hb
      rw [ha.2, hb.2]
  have hptImpl := Finset.sum_le_sum fun v (hvImpl : v ∈ P) =>
    succLeExceptional S Δ k E ρ T B kInProof hLe_69 hT hB hunits v
      (fun i => hAevalGtElim _ (Fintype.mem_piFinset.1 hvImpl i)) (fun i => hAddLeS _ (Fintype.mem_piFinset.1 hvImpl i))
  set G := ∑ c ∈ Γ, valuationIdentityNormFinrank S Δ (c / c₀) with hG
  set HsImpl := ∑ c ∈ Γ, affineHeightImpl (c / c₀) with hHs
  have hL : ∑ v ∈ P, ∑ j : Fin k, valuationIdentityNormFinrank S Δ (v j.succ) = k * ((N : ℝ) ^ k * G) := by
    rw [Finset.sum_comm]
    simp only [hAlgebraMapBound_9, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← hG]
  have e1 : ∑ v ∈ P, (if Exceptional E v then (1 : ℝ) else 0) = #(P.filter fun u => Exceptional E u) := by
    rw [Finset.sum_boole]
  have e2 : ∑ v ∈ P, ∑ j : Fin k, (if v j.succ = 1 then (1 : ℝ) else 0) =
      k * ((N : ℝ) ^ k * ∑ c ∈ Γ, (if c / c₀ = 1 then (1 : ℝ) else 0)) := by
    rw [Finset.sum_comm, Finset.sum_congr rfl fun j _ => hAlgebraMapBound_9 (fun x => if x = 1 then (1 : ℝ) else 0) j.succ]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have e3Impl : ∑ v ∈ P, affineHeightImpl (v 0) = (N : ℝ) ^ k * HsImpl := hAlgebraMapBound_9 affineHeightImpl 0
  have e4 : ∑ v ∈ P, ∑ j : Fin k, affineHeightImpl (v j.succ) / T = k * ((N : ℝ) ^ k * HsImpl) / T := by
    rw [Finset.sum_comm, Finset.sum_congr rfl fun j _ => hAlgebraMapBound_9 (fun x => affineHeightImpl x / T) j.succ]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← Finset.sum_div, ← hHs]
    ring
  have hRs : ∑ v ∈ P, (B + k * ρ / 3 * ((if Exceptional E v then 1 else 0) +
      ∑ j : Fin k, (if v j.succ = 1 then 1 else 0) + affineHeightImpl (v 0) / T) +
      ρ / 3 * ∑ j : Fin k, affineHeightImpl (v j.succ) / T) =
      B * #P + k * ρ / 3 * (∑ v ∈ P, (if Exceptional E v then (1 : ℝ) else 0) +
        ∑ v ∈ P, ∑ j : Fin k, (if v j.succ = 1 then (1 : ℝ) else 0) + (∑ v ∈ P, affineHeightImpl (v 0)) / T) +
      ρ / 3 * ∑ v ∈ P, ∑ j : Fin k, affineHeightImpl (v j.succ) / T := by
    simp only [Finset.sum_add_distrib, mul_add, Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, Finset.sum_div]
    ring
  rw [hL, hRs, e1, e2, e3Impl, e4, hCardEqCardFilterLe] at hptImpl
  have ha : 0 ≤ (k : ℝ) * ρ / 3 := div_nonneg (mul_nonneg (Nat.cast_nonneg k) kInProof) (by norm_num)
  have integerInProof_15 : 0 < (N : ℝ) ^ k := pow_pos hNpos k
  have hSumNonnegIdentity_6 : 0 ≤ HsImpl := Finset.sum_nonneg fun c _ => affineHeightNonneg _
  have hm1 := mul_le_mul_of_nonneg_left hexc ha
  have hm2Impl := mul_le_mul_of_nonneg_left honeImpl (mul_nonneg ha (mul_nonneg (Nat.cast_nonneg k) integerInProof_15.le))
  have step1Impl : (k : ℝ) * G * (N : ℝ) ^ k ≤
      (B * N + k * ρ / 3 * (D + k) + 2 * k * ρ / (3 * T) * HsImpl) * (N : ℝ) ^ k := by
    have hT' : k * ρ / 3 * ((N : ℝ) ^ k * HsImpl / T) + ρ / 3 * (k * ((N : ℝ) ^ k * HsImpl) / T) =
        2 * k * ρ / (3 * T) * HsImpl * (N : ℝ) ^ k := by
      field_simp
      ring
    have hB' : B * (N : ℝ) ^ (k + 1) = B * N * (N : ℝ) ^ k := by ring
    nlinarith [hm1, hm2Impl, hT', hB']
  have step2Impl := le_of_mul_le_mul_right step1Impl integerInProof_15
  have hValueEqZero_19 : (k : ℝ) * ρ / 3 * ((D + k) / N) ≤ k * ρ / 3 * ((D + k) / R₀) :=
    mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity) hEmb_4 (by exact_mod_cast hR)) ha
  have hdivImpl : (k : ℝ) * (G / N) ≤ B + k * ρ / 3 * ((D + k) / N) + 2 * k * ρ / (3 * T) * (HsImpl / N) := by
    rw [← sub_nonneg]
    have : B + k * ρ / 3 * ((D + k) / N) + 2 * k * ρ / (3 * T) * (HsImpl / N) - k * (G / N) =
        (B * N + k * ρ / 3 * (D + k) + 2 * k * ρ / (3 * T) * HsImpl - k * G) / N := by
      field_simp
    rw [this]
    exact div_nonneg (by linarith) hNpos.le
  linarith

theorem normFinrankLeCls {K : Type} [Field K] [NumberField K]
    (cls : Finset (Finset K)) (wt : Finset K → ℝ) (S : Finset (HeightOneSpectrum (𝓞 K)))
    (Δ : HeightOneSpectrum (𝓞 K) → ℕ) (κ : ℝ) (R₀ : ℕ)
    (hNeInProof : ∀ Γ ∈ cls, Γ.Nonempty ∧ (0 : K) ∉ Γ)
    (hκ : ∀ q ∈ S, κ ≤ ∑ Γ ∈ cls with R₀ ≤ #Γ, wt Γ *
        #((Γ ×ˢ Γ).filter fun p => p.1 = p.2 ∨ (Δ q : ℤ) ≤ 3 * valuationIdentity q (p.2 / p.1 - 1)) / (#Γ : ℝ) ^ 2) :
    κ * ((∑ q ∈ S, (Δ q : ℝ) * normFinrank q) / finrank ℚ K) / 3 ≤
      ∑ Γ ∈ cls with R₀ ≤ #Γ, wt Γ * (∑ c₀ ∈ Γ, ∑ c ∈ Γ, valuationIdentityNormFinrank S Δ (c / c₀)) / (#Γ : ℝ) ^ 2 := by
  have hw : ∀ q, 0 ≤ (Δ q : ℝ) / 3 * normFinrank q / finrank ℚ K := fun q =>
    div_nonneg (mul_nonneg (by positivity) (Real.log_natCast_nonneg _)) (Nat.cast_nonneg _)
  have hcountImpl : ∀ Γ ∈ cls, ∑ c₀ ∈ Γ, ∑ c ∈ Γ, valuationIdentityNormFinrank S Δ (c / c₀) =
      ∑ q ∈ S, (#((Γ ×ˢ Γ).filter fun p => p.1 = p.2 ∨ (Δ q : ℤ) ≤ 3 * valuationIdentity q (p.2 / p.1 - 1)) : ℝ) *
        ((Δ q : ℝ) / 3 * normFinrank q / finrank ℚ K) := by
    intro Γ hΓ
    have h0 := (hNeInProof Γ hΓ).2
    rw [← sum_product' (f := fun c₀ c => valuationIdentityNormFinrank S Δ (c / c₀))]
    simp only [valuationIdentityNormFinrank, sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun q _ => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    congr 3
    refine filter_congr fun p hp => ?_
    have hp1 : p.1 ≠ 0 := fun h => h0 (h ▸ (mem_product.1 hp).1)
    rw [div_eq_one_iff_eq hp1, eq_comm]
  calc κ * ((∑ q ∈ S, (Δ q : ℝ) * normFinrank q) / finrank ℚ K) / 3
      = ∑ q ∈ S, κ * ((Δ q : ℝ) / 3 * normFinrank q / finrank ℚ K) := by
        rw [sum_div, mul_sum, sum_div]
        exact sum_congr rfl fun q _ => by ring
    _ ≤ ∑ q ∈ S, (∑ Γ ∈ cls with R₀ ≤ #Γ, wt Γ *
          #((Γ ×ˢ Γ).filter fun p => p.1 = p.2 ∨ (Δ q : ℤ) ≤ 3 * valuationIdentity q (p.2 / p.1 - 1)) / (#Γ : ℝ) ^ 2) *
          ((Δ q : ℝ) / 3 * normFinrank q / finrank ℚ K) :=
        sum_le_sum fun q hq => mul_le_mul_of_nonneg_right (hκ q hq) (hw q)
    _ = ∑ Γ ∈ cls with R₀ ≤ #Γ, wt Γ * (∑ c₀ ∈ Γ, ∑ c ∈ Γ, valuationIdentityNormFinrank S Δ (c / c₀)) / (#Γ : ℝ) ^ 2 := by
        simp_rw [sum_mul]
        rw [sum_comm]
        refine sum_congr rfl fun Γ hΓ => ?_
        rw [hcountImpl Γ (mem_filter.1 hΓ).1, mul_sum, sum_div]
        exact sum_congr rfl fun q _ => by ring

end Corollaries.SumProduct.SumPiFinsetApplyMapOrderEmbOfFinTheory
