module
public import P.EffectiveHeightBounds.WittVectorHeights.ComputableCondition2
public import P.EffectiveHeightBounds.KappaConstants.MinpolyNatDegree
public import Mathlib.Computability.Primrec.Basic

noncomputable section

namespace Arithmetic.AbelianHeights

open NumberField NumberField.InfinitePlace Height Module ComplexConjugate
open Arithmetic.Roth.Subspace (kappa32 minpolyNatDegree)

variable {L : Type} [Field L] [NumberField L]

private def equivFinInfinitePlace (w : InfinitePlace L) : ℕ :=
  (Fintype.equivFin (InfinitePlace L) w : ℕ)

open Classical in
private def isRealInProof (R : ℝ) (w : InfinitePlace L) : ℂ :=
  (R : ℂ) * ((equivFinInfinitePlace w : ℂ) + if w.IsReal then 0 else Complex.I)

open Classical in
private def embeddingIsReal (R : ℝ) (φ : L →+* ℂ) : ℂ :=
  if (mk φ).embedding = φ then isRealInProof R (mk φ) else conj (isRealInProof R (mk φ))

private lemma addLeFinrank (w : InfinitePlace L) :
    (equivFinInfinitePlace w : ℝ) + 1 ≤ finrank ℚ L := by
  have h1 : equivFinInfinitePlace w < Fintype.card (InfinitePlace L) := (Fintype.equivFin _ w).isLt
  have h2 : Fintype.card (InfinitePlace L) ≤ Fintype.card (L →+* ℂ) :=
    Fintype.card_le_of_surjective _ fun w => ⟨w.embedding, mk_embedding w⟩
  rw [Embeddings.card L ℂ] at h2
  exact_mod_cast (Nat.succ_le_of_lt (lt_of_lt_of_le h1 h2))

private lemma isRealEqMul (R : ℝ) (w : InfinitePlace L) :
    (isRealInProof R w).re = R * equivFinInfinitePlace w := by
  unfold isRealInProof
  split_ifs <;> simp

private lemma isRealEqZero (R : ℝ) {w : InfinitePlace L} (hw : w.IsReal) :
    (isRealInProof R w).im = 0 := by
  unfold isRealInProof
  simp [hw]

private lemma isRealEqR (R : ℝ) {w : InfinitePlace L} (hw : ¬ w.IsReal) :
    (isRealInProof R w).im = R := by
  unfold isRealInProof
  simp [hw]

open Classical in
private lemma isRealLeFinrank {R : ℝ} (hR : 0 ≤ R) (w : InfinitePlace L) :
    ‖isRealInProof R w‖ ≤ R * finrank ℚ L := by
  have h1 : ‖(equivFinInfinitePlace w : ℂ) + (if w.IsReal then 0 else Complex.I)‖ ≤
      (equivFinInfinitePlace w : ℝ) + 1 := by
    refine (norm_add_le _ _).trans ?_
    split_ifs <;> simp
  unfold isRealInProof
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR]
  exact mul_le_mul_of_nonneg_left (h1.trans (addLeFinrank w)) hR

private lemma mulIdentity_478 (R : ℝ) (φ : L →+* ℂ) :
    (embeddingIsReal R φ).re = R * equivFinInfinitePlace (mk φ) := by
  unfold embeddingIsReal
  split_ifs <;> simp [isRealEqMul]

private lemma normLeFinrank_4 {R : ℝ} (hR : 0 ≤ R) (φ : L →+* ℂ) :
    ‖embeddingIsReal R φ‖ ≤ R * finrank ℚ L := by
  unfold embeddingIsReal
  split_ifs
  · exact isRealLeFinrank hR _
  · rw [Complex.norm_conj]
    exact isRealLeFinrank hR _

private lemma normBoundInProof_45 {R ρ : ℝ} {a : L}
    (hap : ∀ w : InfinitePlace L, ‖isRealInProof R w - w.embedding a‖ ≤ ρ) (φ : L →+* ℂ) :
    ‖embeddingIsReal R φ - φ a‖ ≤ ρ := by
  unfold embeddingIsReal
  split_ifs with he
  · have h := hap (mk φ)
    rwa [he] at h
  · have heImpl : (mk φ).embedding = ComplexEmbedding.conjugate φ :=
      (embedding_mk_eq φ).resolve_left he
    have h := hap (mk φ)
    rw [heImpl, ComplexEmbedding.conjugate_coe_eq] at h
    rw [← Complex.norm_conj, map_sub, Complex.conj_conj]
    exact h

private lemma rLeConj {R : ℝ} (hR : 0 ≤ R) {z : ℂ} (hz : z.im = R) :
    R ≤ ‖z - conj z‖ := by
  have e : (z - conj z).im = 2 * R := by
    simp [hz]
    ring
  calc R ≤ |2 * R| := by rw [abs_of_nonneg (by linarith)]; linarith
    _ = |(z - conj z).im| := by rw [e]
    _ ≤ ‖z - conj z‖ := Complex.abs_im_le_norm _

private lemma subBound_29 {m m' : ℕ} (h : m ≠ m') : (1 : ℝ) ≤ |(m : ℝ) - m'| := by
  rcases Nat.lt_or_gt_of_ne h with hlt | hlt
  · have : (m : ℝ) + 1 ≤ m' := by exact_mod_cast hlt
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    linarith
  · have : (m' : ℝ) + 1 ≤ m := by exact_mod_cast hlt
    rw [abs_of_nonneg (by linarith)]
    linarith

private lemma rLeNorm {R : ℝ} (hR : 0 ≤ R) {φ ψ : L →+* ℂ} (hφψ : φ ≠ ψ) :
    R ≤ ‖embeddingIsReal R φ - embeddingIsReal R ψ‖ := by
  by_cases h : mk φ = mk ψ
  · have hc : ComplexEmbedding.conjugate φ = ψ := (mk_eq_iff.mp h).resolve_left hφψ
    have hnr : ¬ (mk φ).IsReal := by
      intro hr
      have := ComplexEmbedding.isReal_iff.mp (isReal_mk_iff.mp hr)
      exact hφψ (this.symm.trans hc)
    have himImpl := isRealEqR R hnr
    unfold embeddingIsReal
    rw [← h]
    rcases embedding_mk_eq φ with he | he
    · have hNeInProof : (mk φ).embedding ≠ ψ := by rw [he]; exact hφψ
      simp only [he, hφψ, ↓reduceIte]
      exact rLeConj hR himImpl
    · have hψ : (mk φ).embedding = ψ := he.trans hc
      have hNeInProof : (mk φ).embedding ≠ φ := by rw [hψ]; exact fun e => hφψ e.symm
      simp only [hψ, Ne.symm hφψ, ↓reduceIte]
      rw [norm_sub_rev]
      exact rLeConj hR himImpl
  · have hk : equivFinInfinitePlace (mk φ) ≠ equivFinInfinitePlace (mk ψ) := fun e =>
      h ((Fintype.equivFin _).injective (Fin.ext e))
    have hreImpl : (embeddingIsReal R φ - embeddingIsReal R ψ).re =
        R * ((equivFinInfinitePlace (mk φ) : ℝ) - equivFinInfinitePlace (mk ψ)) := by
      rw [Complex.sub_re, mulIdentity_478, mulIdentity_478]
      ring
    calc R = R * 1 := (mul_one R).symm
      _ ≤ R * |(equivFinInfinitePlace (mk φ) : ℝ) - equivFinInfinitePlace (mk ψ)| :=
        mul_le_mul_of_nonneg_left (subBound_29 hk) hR
      _ = |(embeddingIsReal R φ - embeddingIsReal R ψ).re| := by
        rw [hreImpl, abs_mul, abs_of_nonneg hR]
      _ ≤ _ := Complex.abs_re_le_norm _

public theorem computablePrimrec_2 : ComputableCondition_57 := by
  refine ⟨fun N => kappa32 N + N + 3, ?_, ?_⟩
  · change Computable fun N : ℕ => 2 * N * (N + 1) + N + 3
    exact (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp
      (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id)
      (Primrec.nat_add.comp Primrec.id (Primrec.const 1))) Primrec.id)
      (Primrec.const 3)).to_comp
  intro N d₀ hDLeN L _ _ hnGe H hH
  have hL : finrank ℚ L ≤ N := hnGe.trans hDLeN
  have hF : (((kappa32 N + N + 3 : ℕ)) : ℝ) = (kappa32 N : ℝ) + N + 3 := by push_cast; ring
  beta_reduce at hH ⊢
  rw [hF] at hH ⊢
  set C : ℝ := (kappa32 N : ℝ) + N + 3 with hCdef
  set n := finrank ℚ L
  set x := Real.log |(discr L : ℝ)|
  have hD : 0 ≤ x := by
    apply Real.log_nonneg
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero L)
  have hnd : (n : ℝ) ≤ N := by exact_mod_cast hL
  have hcov : (kappa32 n : ℝ) ≤ kappa32 N := by
    unfold kappa32
    exact_mod_cast Nat.mul_le_mul (Nat.mul_le_mul_left 2 hL) (Nat.succ_le_succ hL)
  have hAlgebraMapEqValuation : (0 : ℝ) ≤ kappa32 N := Nat.cast_nonneg _
  have hd0Impl : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hC0Impl : 3 ≤ C := by rw [hCdef]; linarith
  have hsplit : C * (x + 1) = (kappa32 N : ℝ) * (x + 1) + (N + 3) * (x + 1) := by
    rw [hCdef]; ring
  have h3 : (3 : ℝ) ≤ (N + 3) * (x + 1) := by nlinarith
  have hcx : (kappa32 n : ℝ) * (1 + x) ≤
      (kappa32 N : ℝ) * (x + 1) := by
    rw [add_comm 1 x]; exact mul_le_mul_of_nonneg_right hcov (by linarith)
  have hAevalIdentity_15 : 3 ≤ H := by
    have := mul_nonneg hAlgebraMapEqValuation (show (0 : ℝ) ≤ x + 1 by linarith)
    linarith
  set R := Real.exp H
  have hR0Impl : 0 ≤ R := (Real.exp_pos H).le
  have hIdealEqPosOfNeZero : 0 < R / 2 := by positivity
  obtain ⟨a, ha, hap⟩ := minpolyNatDegree n L rfl
    (isRealInProof R) (fun w hw => isRealEqZero R hw)
  set ρ := Real.exp ((kappa32 n : ℝ) * (1 + x))
  have hρ : 4 * ρ ≤ R := by
    have hLogEqBy_4 : Real.log 4 ≤ 3 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)
      linarith
    have hexpImpl : 4 * ρ = Real.exp (Real.log 4 + (kappa32 n : ℝ) * (1 + x)) := by
      rw [Real.exp_add, Real.exp_log (by norm_num)]
    rw [hexpImpl]
    exact Real.exp_le_exp.mpr (by linarith)
  have aevalInProof_80 := normBoundInProof_45 hap
  have hsep : ∀ φ ψ : L →+* ℂ, φ ≠ ψ → R / 2 ≤ ‖φ a - ψ a‖ := by
    intro φ ψ h
    have h1 := rLeNorm hR0Impl h
    have h2 := aevalInProof_80 φ
    have h3 := aevalInProof_80 ψ
    have e : embeddingIsReal R φ - embeddingIsReal R ψ =
        (embeddingIsReal R φ - φ a) - (embeddingIsReal R ψ - ψ a) + (φ a - ψ a) := by ring
    have h4 := norm_add_le ((embeddingIsReal R φ - φ a) - (embeddingIsReal R ψ - ψ a)) (φ a - ψ a)
    have h5 := norm_sub_le (embeddingIsReal R φ - φ a) (embeddingIsReal R ψ - ψ a)
    rw [← e] at h4
    linarith
  have hsize : ∀ φ : L →+* ℂ, ‖φ a‖ ≤ Real.exp (H + C) := by
    intro φ
    have h1 := normLeFinrank_4 hR0Impl φ
    have h2 := aevalInProof_80 φ
    have h3 : ‖φ a‖ ≤ ‖embeddingIsReal R φ‖ + ‖embeddingIsReal R φ - φ a‖ := by
      have := norm_sub_le (embeddingIsReal R φ) (embeddingIsReal R φ - φ a)
      rwa [sub_sub_cancel] at this
    have h4 : (N : ℝ) + 1 ≤ Real.exp C := by have := Real.add_one_le_exp C; linarith
    have h5 : R * n ≤ R * N := mul_le_mul_of_nonneg_left hnd hR0Impl
    have h6Impl : R * (N + 1) ≤ R * Real.exp C := mul_le_mul_of_nonneg_left h4 hR0Impl
    rw [Real.exp_add]
    linarith
  have hLogEqBy_104 : ∀ φ : L →+* ℂ, Real.log ‖φ a‖ ≤ H + C := by
    intro φ
    rcases (norm_nonneg (φ a)).eq_or_lt with h0 | hpos
    · rw [← h0, Real.log_zero]; linarith
    · exact (Real.log_le_iff_le_exp hpos).mpr (hsize φ)
  have affineHeightFinsupp : logHeight ![(1 : L), a] ≤ n * (H + C) := by
    rw [logHeight_swap, logHeight_eq_log_mulHeight, ← mulHeight₁_eq_mulHeight,
      ← logHeight₁_eq_log_mulHeight₁, NumberField.logHeight₁_eq]
    have hfin : ∑ᶠ v : FinitePlace L, (v a).posLog = 0 := by
      refine finsum_eq_zero_of_forall_eq_zero fun v => ?_
      have hv0Impl : 0 ≤ v a := by rw [FinitePlace.coe_apply]; exact v.1.nonneg a
      rw [Real.posLog_eq_zero_iff, abs_of_nonneg hv0Impl]
      have h := FinitePlace.norm_le_one (K := L) (FinitePlace.maximalIdeal v) (⟨a, ha⟩ : 𝓞 L)
      rwa [← FinitePlace.mk_apply, FinitePlace.mk_maximalIdeal] at h
    rw [hfin, add_zero]
    calc ∑ w : InfinitePlace L, (w.mult : ℝ) * (w a).posLog
        ≤ ∑ w : InfinitePlace L, (w.mult : ℝ) * (H + C) := by
          refine Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          change max 0 (Real.log (w a)) ≤ H + C
          refine max_le (by linarith) ?_
          rw [← norm_embedding_eq w a]
          exact hLogEqBy_104 _
      _ = n * (H + C) := by
          rw [← Finset.sum_mul]
          congr 1
          exact_mod_cast sum_mult_eq
  have hprim : IntermediateField.adjoin ℚ {a} = ⊤ := by
    refine (Field.primitive_element_iff_algHom_eq_of_eval' ℚ ℂ
      (fun y => IsAlgClosed.splits _) a).mpr ?_
    intro f g hfg
    by_contra hNeInProof
    have hne' : (f : L →+* ℂ) ≠ (g : L →+* ℂ) := fun e => hNeInProof (AlgHom.coe_ringHom_injective e)
    have h := hsep _ _ hne'
    have hfg' : (f : L →+* ℂ) a = (g : L →+* ℂ) a := hfg
    rw [hfg', sub_self, norm_zero] at h
    linarith
  refine ⟨⟨a, ha⟩, hprim, fun φ => hLogEqBy_104 φ, fun φ ψ h => ?_, affineHeightFinsupp⟩
  have h := hsep φ ψ h
  have hLogIdentity_3 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  calc H - C ≤ H - Real.log 2 := by linarith
    _ = Real.log (R / 2) := by rw [Real.log_div (by positivity) (by norm_num), Real.log_exp]
    _ ≤ Real.log ‖φ a - ψ a‖ := Real.log_le_log hIdealEqPosOfNeZero h

end Arithmetic.AbelianHeights
