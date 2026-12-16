module

public import P.EntropyEstimates.ScaleWindowEstimates.NeZeroIco

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.Filter.MeasureTheoryRpowLeRpowTheory.PiSplitAtSymmApplyToNatAddToNatNegTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.ProjectiveLineCones ArtinLSeries.Filter

variable {κ m N N₁ : ℕ}

def matrixInProof_386 (𝓔 : Finset (matrixInProof_2 κ m → ℤ)) (N : ℕ) (x : CoeffEvalCondition 𝓔 N) (D : matrixInProof_2 κ m → ZMod N₁) : matrixInProof_2 κ m → ℤ :=
  fun α => (((x.2 α).val : ℤ) + ((D α).val : ℤ)) / (N : ℤ)

theorem zModEqAdd_22 [NeZero N] (r : ZMod N) (E : ℕ) :
    (((r + (E : ZMod N)).val : ℕ) : ℤ) = ((r.val : ℤ) + E) % (N : ℤ) := by
  have h : r + (E : ZMod N) = (((r.val : ℤ) + E : ℤ) : ZMod N) := by
    push_cast
    rw [ZMod.natCast_zmod_val]
  rw [h, ZMod.val_intCast]

theorem univBound_11 [NeZero N] (E : ℤ) :
    (((Finset.univ.filter fun r : ZMod N => ((r.val : ℤ) + E) / (N : ℤ) ≠ 0).card : ℕ) : ℤ) ≤ |E| := by
  classical
  set S := Finset.univ.filter fun r : ZMod N => ((r.val : ℤ) + E) / (N : ℤ) ≠ 0 with hS
  have hsub : S.image (fun r : ZMod N => (r.val : ℤ)) ⊆
      Finset.Ico ((N : ℤ) - E) (N : ℤ) ∪ Finset.Ico 0 (-E) := by
    intro z hz
    simp only [hS, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hz
    obtain ⟨r, hr, rfl⟩ := hz
    have hvImpl : ((r.val : ℕ) : ℤ) < N := by exact_mod_cast r.val_lt
    have hv0Impl : (0 : ℤ) ≤ ((r.val : ℕ) : ℤ) := Int.natCast_nonneg _
    simp only [Finset.mem_union, Finset.mem_Ico]
    by_contra hc
    apply hr
    apply Int.ediv_eq_zero_of_lt <;> omega
  have hinj : Function.Injective (fun r : ZMod N => (r.val : ℤ)) := by
    intro a b h
    have h' : ((a.val : ℕ) : ℤ) = b.val := h
    exact ZMod.val_injective N (by exact_mod_cast h')
  have h1 : S.card ≤ E.toNat + (-E).toNat := by
    rw [← Finset.card_image_of_injective S hinj]
    calc _ ≤ (Finset.Ico ((N : ℤ) - E) (N : ℤ) ∪ Finset.Ico 0 (-E)).card := Finset.card_le_card hsub
      _ ≤ (Finset.Ico ((N : ℤ) - E) (N : ℤ)).card + (Finset.Ico 0 (-E)).card := Finset.card_union_le _ _
      _ = E.toNat + (-E).toNat := by rw [Int.card_Ico, Int.card_Ico]; congr 2 <;> ring
  rw [Int.toNat_add_toNat_neg_eq_natAbs] at h1
  calc ((S.card : ℕ) : ℤ) ≤ ((E.natAbs : ℕ) : ℤ) := by exact_mod_cast h1
    _ = |E| := Int.natCast_natAbs E

theorem sumEqCard_17 [NeZero N] (𝓔 : Finset (matrixInProof_2 κ m → ℤ)) (α : matrixInProof_2 κ m) (g : ZMod N → ℕ) :
    (∑ x : CoeffEvalCondition 𝓔 N, g (x.2 α)) * N = Fintype.card (CoeffEvalCondition 𝓔 N) * ∑ r, g r := by
  classical
  have hsplit : ∀ h : ZMod N → ℕ, ∑ f : matrixInProof_2 κ m → ZMod N, h (f α) =
      Fintype.card ({j // j ≠ α} → ZMod N) * ∑ r, h r := by
    intro h
    rw [← (Equiv.piSplitAt α (fun _ => ZMod N)).symm.sum_comp]
    simp only [Equiv.piSplitAt_symm_apply]
    rw [Fintype.sum_prod_type]
    simp [Finset.sum_const, Finset.card_univ, Finset.mul_sum]
  have hcard : Fintype.card (matrixInProof_2 κ m → ZMod N) = N * Fintype.card ({j // j ≠ α} → ZMod N) := by
    rw [Fintype.card_congr (Equiv.piSplitAt α (fun _ => ZMod N)), Fintype.card_prod, ZMod.card]
  rw [Fintype.sum_prod_type]
  simp only [hsplit, Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_prod, hcard,
    Fintype.card_coe]
  ring

theorem matrixIdentity_738 [NeZero N] (𝓔 : Finset (matrixInProof_2 κ m → ℤ)) (x : CoeffEvalCondition 𝓔 N) (D : matrixInProof_2 κ m → ZMod N₁) :
    matrixInProof_47 𝓔 N (zMod_15 x D) = matrixInProof_47 𝓔 N x + (fun α => ((D α).val : ℤ)) - (N : ℤ) • matrixInProof_386 𝓔 N x D := by
  funext α
  have h := zModEqAdd_22 (x.2 α) (D α).val
  simp only [matrixInProof_47, zMod_15, zMod_2, matrixInProof_386, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [h, Int.emod_def]
  ring

theorem submoduleGt_16 [NeZero N] (𝓔 : Finset (matrixInProof_2 κ m → ℤ)) (D : matrixInProof_2 κ m → ZMod N₁) :
    Function.Bijective fun x : CoeffEvalCondition 𝓔 N => zMod_15 x D := by
  constructor
  · intro x y hxy
    simp only [zMod_15, zMod_2, Prod.mk.injEq] at hxy
    exact Prod.ext hxy.1 (funext fun α => add_right_cancel (congrFun hxy.2 α))
  · intro x
    refine ⟨(x.1, fun α => x.2 α - (((D α).val : ℕ) : ZMod N)), Prod.ext rfl (funext fun α => ?_)⟩
    simp only [zMod_15, zMod_2, sub_add_cancel]

theorem matrixGt_46 [NeZero N] [NeZero N₁] {𝓔 : Finset (matrixInProof_2 κ m → ℤ)} (hN₁ : N₁ ≤ N) (x : CoeffEvalCondition 𝓔 N)
    (D : matrixInProof_2 κ m → ZMod N₁) : matrixInProof_386 𝓔 N x D ∈ Fintype.piFinset fun _ => ({-1, 0, 1} : Finset ℤ) := by
  rw [Fintype.mem_piFinset]
  intro α
  have hN : (0 : ℤ) < N := by exact_mod_cast NeZero.pos N
  have hE : (((D α).val : ℕ) : ℤ) < N := by exact_mod_cast lt_of_lt_of_le (D α).val_lt hN₁
  have hE0 : (0 : ℤ) ≤ (((D α).val : ℕ) : ℤ) := Int.natCast_nonneg _
  have hvImpl : (((x.2 α).val : ℕ) : ℤ) < N := by exact_mod_cast (x.2 α).val_lt
  have hv0Impl : (0 : ℤ) ≤ (((x.2 α).val : ℕ) : ℤ) := Int.natCast_nonneg _
  show (((x.2 α).val : ℤ) + ((D α).val : ℤ)) / (N : ℤ) ∈ ({-1, 0, 1} : Finset ℤ)
  generalize ((x.2 α).val : ℤ) = v at *
  generalize ((D α).val : ℤ) = E at *
  have hmodImpl := Int.mul_ediv_add_emod (v + E) N
  have hr0 := Int.emod_nonneg (v + E) hN.ne'
  have hr1 := Int.emod_lt_of_pos (v + E) hN
  generalize (v + E) / (N : ℤ) = q at *
  generalize (v + E) % (N : ℤ) = s at *
  have hq1Impl : q ≤ 1 := by
    by_contra hc
    push Not at hc
    nlinarith
  have hq2Impl : -1 ≤ q := by
    by_contra hc
    push Not at hc
    nlinarith
  simp only [Finset.mem_insert, Finset.mem_singleton]
  omega

theorem univFilter_43 [NeZero N] [NeZero N₁] {𝓔 : Finset (matrixInProof_2 κ m → ℤ)} :
    ((Finset.univ.filter fun p : CoeffEvalCondition 𝓔 N × (matrixInProof_2 κ m → ZMod N₁) => matrixInProof_386 𝓔 N p.1 p.2 ≠ 0).card : ℝ) ≤
      (κ * (m + 1) * N₁ / N) * (Fintype.card (CoeffEvalCondition 𝓔 N) * Fintype.card (matrixInProof_2 κ m → ZMod N₁)) := by
  classical
  set R := Fintype.card (CoeffEvalCondition 𝓔 N) with hR
  set CardMonoCondition := Fintype.card (matrixInProof_2 κ m → ZMod N₁) with aevalCoeff_5
  have hN : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  have hγ : ∀ (α : matrixInProof_2 κ m) (D : matrixInProof_2 κ m → ZMod N₁),
      (((∑ x : CoeffEvalCondition 𝓔 N, if matrixInProof_386 𝓔 N x D α ≠ 0 then 1 else 0 : ℕ)) : ℝ) ≤ (N₁ : ℝ) / N * R := by
    intro α D
    have hs := sumEqCard_17 (N := N) 𝓔 α
      (fun r : ZMod N => if ((r.val : ℤ) + ((D α).val : ℤ)) / (N : ℤ) ≠ 0 then 1 else 0)
    have hb := univBound_11 (N := N) ((D α).val : ℤ)
    set c := (Finset.univ.filter fun r : ZMod N =>
      ((r.val : ℤ) + ((D α).val : ℤ)) / (N : ℤ) ≠ 0).card with hc
    have hE : (((D α).val : ℕ) : ℝ) ≤ N₁ := by exact_mod_cast (D α).val_lt.le
    have hb' : (c : ℝ) ≤ N₁ := by
      have : ((c : ℤ) : ℝ) ≤ ((|((D α).val : ℤ)| : ℤ) : ℝ) := by exact_mod_cast hb
      rw [abs_of_nonneg (Int.natCast_nonneg _)] at this
      push_cast at this
      linarith
    have hs2Impl : (∑ x : CoeffEvalCondition 𝓔 N, if matrixInProof_386 𝓔 N x D α ≠ 0 then 1 else 0 : ℕ) * N = R * c := by
      rw [hc, Finset.card_filter]
      exact hs
    have hs' : (((∑ x : CoeffEvalCondition 𝓔 N, if matrixInProof_386 𝓔 N x D α ≠ 0 then 1 else 0 : ℕ)) : ℝ) * N =
        R * c := by exact_mod_cast hs2Impl
    rw [div_mul_eq_mul_div, le_div_iff₀ hN, hs']
    nlinarith [(Nat.cast_nonneg R : (0 : ℝ) ≤ R)]
  have hα : ∀ α : matrixInProof_2 κ m, ((Finset.univ.filter fun p : CoeffEvalCondition 𝓔 N × (matrixInProof_2 κ m → ZMod N₁) =>
      matrixInProof_386 𝓔 N p.1 p.2 α ≠ 0).card : ℝ) ≤ (N₁ : ℝ) / N * (R * CardMonoCondition) := by
    intro α
    rw [Finset.card_filter, Fintype.sum_prod_type, Finset.sum_comm, Nat.cast_sum]
    calc _ ≤ ∑ D : matrixInProof_2 κ m → ZMod N₁, (N₁ : ℝ) / N * R := Finset.sum_le_sum fun D _ => hγ α D
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have hsub : (Finset.univ.filter fun p : CoeffEvalCondition 𝓔 N × (matrixInProof_2 κ m → ZMod N₁) => matrixInProof_386 𝓔 N p.1 p.2 ≠ 0) ⊆
      Finset.univ.biUnion fun α : matrixInProof_2 κ m =>
        Finset.univ.filter fun p : CoeffEvalCondition 𝓔 N × (matrixInProof_2 κ m → ZMod N₁) => matrixInProof_386 𝓔 N p.1 p.2 α ≠ 0 := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion] at hp ⊢
    by_contra hc
    push Not at hc
    exact hp (funext hc)
  have h1 := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  calc _ ≤ ((∑ α : matrixInProof_2 κ m, (Finset.univ.filter fun p : CoeffEvalCondition 𝓔 N × (matrixInProof_2 κ m → ZMod N₁) =>
        matrixInProof_386 𝓔 N p.1 p.2 α ≠ 0).card : ℕ) : ℝ) := by exact_mod_cast h1
    _ ≤ ∑ α : matrixInProof_2 κ m, (N₁ : ℝ) / N * (R * CardMonoCondition) := by
      rw [Nat.cast_sum]
      exact Finset.sum_le_sum fun α _ => hα α
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_fin]
      push_cast
      ring

end ArtinLSeries.Filter.MeasureTheoryRpowLeRpowTheory.PiSplitAtSymmApplyToNatAddToNatNegTheory

end
