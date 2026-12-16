module
public import P.BoxTileEstimates.TiledBoxFamilies.BoxZMod

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.BoxTileEstimates.BoxMeasureTheoryTheory.BoxValLtTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.BoxShearEstimates ArtinLSeries.BoxTileEstimates

variable {Pl rInProof_4 σ : Type} (e : InjectiveElimCondition Pl rInProof_4 σ) {N Q : σ → ℕ}

theorem unfoldZModEq (u : ℤ) (b : Box Q) (z : Box N) (α : σ) (hα : ¬ e.LimitsPullbackCondition α) :
    boxInProof_14 e u b z α = b α := by
  unfold boxInProof_14
  rw [InjectiveElimCondition.boxSurjectiveEq e u _ α hα, InjectiveElimCondition.boxSurjectiveEq e u _ α hα]
  simp only [zMod_2, add_sub_cancel_right]

theorem zModIdentity_103 [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (u : ℤ) (b : Box Q) (z : Box N) (π : Pl)
    (hu : |u| * (N (e.lo π) : ℤ) ≤ N (e.up π)) (idealAbsNorm_17 : N (e.lo π) ≤ Q (e.lo π)) :
    boxInProof_14 e u b z (e.up π) = b (e.up π) + ((u * ((b (e.lo π)).val : ℤ) : ℤ) : ZMod (Q (e.up π))) +
      (((if artinLSeries_24 e u z π then Int.sign u * (N (e.up π) : ℤ) else 0) : ℤ) : ZMod (Q (e.up π))) -
      (((if artinLSeries_32 e b z π then u * (Q (e.lo π) : ℤ) else 0) : ℤ) : ZMod (Q (e.up π))) := by
  have hCastNonnegIdentity_37 : (0 : ℤ) ≤ (z (e.lo π)).val := Nat.cast_nonneg _
  have hzlImpl : ((z (e.lo π)).val : ℤ) < N (e.lo π) := by exact_mod_cast ZMod.val_lt _
  have hNormDistinct : (0 : ℤ) ≤ (z (e.up π)).val := Nat.cast_nonneg _
  have hzu : ((z (e.up π)).val : ℤ) < N (e.up π) := by exact_mod_cast ZMod.val_lt _
  have hNpos : (0 : ℤ) < N (e.up π) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have hC : ((zMod_2 b z (e.lo π)).val : ℤ) = (b (e.lo π)).val + (z (e.lo π)).val -
      (if artinLSeries_32 e b z π then (Q (e.lo π) : ℤ) else 0) := by
    have hLtOfLtOfLeIdentity_33 : (z (e.lo π)).val < Q (e.lo π) := lt_of_lt_of_le (ZMod.val_lt _) idealAbsNorm_17
    have hbl : (b (e.lo π)).val < Q (e.lo π) := ZMod.val_lt _
    have hvImpl : (zMod_2 b z (e.lo π)).val = ((b (e.lo π)).val + (z (e.lo π)).val) % Q (e.lo π) := by
      simp only [zMod_2]
      rw [ZMod.val_add, ZMod.val_natCast, Nat.mod_eq_of_lt hLtOfLtOfLeIdentity_33]
    rw [hvImpl]
    unfold artinLSeries_32
    by_cases h : Q (e.lo π) ≤ (b (e.lo π)).val + (z (e.lo π)).val
    · have h2 : (b (e.lo π)).val + (z (e.lo π)).val - Q (e.lo π) < Q (e.lo π) := by omega
      rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt h2, if_pos (decide_eq_true h)]
      omega
    · have h2 : (b (e.lo π)).val + (z (e.lo π)).val < Q (e.lo π) := by omega
      rw [Nat.mod_eq_of_lt h2, if_neg (fun h' => h (of_decide_eq_true h'))]
      omega
  have habs : |u * ((z (e.lo π)).val : ℤ)| < N (e.up π) := by
    rw [abs_mul, abs_of_nonneg hCastNonnegIdentity_37]
    rcases eq_or_ne u 0 with h0 | h0
    · subst h0; simpa using hNpos
    · have h1 : 1 ≤ |u| := Int.one_le_abs h0
      nlinarith [mul_nonneg (abs_nonneg u) (by linarith : (0 : ℤ) ≤ N (e.lo π) - 1 - (z (e.lo π)).val)]
  obtain ⟨hl1Impl, hl2Impl⟩ := abs_lt.mp habs
  have hW : ((z (e.up π) + ((u * ((z (e.lo π)).val : ℤ) : ℤ) : ZMod (N (e.up π)))).val : ℤ) =
      (z (e.up π)).val + u * (z (e.lo π)).val - (if artinLSeries_24 e u z π then Int.sign u * (N (e.up π) : ℤ) else 0) := by
    have hcast : z (e.up π) + ((u * ((z (e.lo π)).val : ℤ) : ℤ) : ZMod (N (e.up π))) =
        ((((z (e.up π)).val : ℤ) + u * ((z (e.lo π)).val : ℤ) : ℤ) : ZMod (N (e.up π))) := by
      simp
    rw [hcast]
    unfold artinLSeries_24
    obtain ⟨s, hs⟩ : ∃ s : ℤ, s = ((z (e.up π)).val : ℤ) + u * ((z (e.lo π)).val : ℤ) := ⟨_, rfl⟩
    rw [← hs]
    rcases lt_or_ge s 0 with hneg | hnn
    · have hu0 : u < 0 := by
        by_contra hc
        push_neg at hc
        have := mul_nonneg hc hCastNonnegIdentity_37
        linarith
      rw [if_pos (decide_eq_true (Or.inl hneg)), Int.sign_eq_neg_one_of_neg hu0]
      rw [show ((s : ℤ) : ZMod (N (e.up π))) = ((s + N (e.up π) : ℤ) : ZMod (N (e.up π))) by simp,
        ZMod.val_intCast, Int.emod_eq_of_lt (by linarith) (by linarith)]
      ring
    · rcases lt_or_ge s (N (e.up π)) with hlt | hgeImpl
      · rw [if_neg (fun h' => by
          rcases of_decide_eq_true h' with h'' | h''
          · linarith
          · linarith), ZMod.val_intCast, Int.emod_eq_of_lt hnn hlt, sub_zero]
      · have hu0 : 0 < u := by
          by_contra hc
          push_neg at hc
          have := mul_nonpos_of_nonpos_of_nonneg hc hCastNonnegIdentity_37
          linarith
        rw [if_pos (decide_eq_true (Or.inr hgeImpl)), Int.sign_eq_one_of_pos hu0]
        rw [show ((s : ℤ) : ZMod (N (e.up π))) = ((s - N (e.up π) : ℤ) : ZMod (N (e.up π))) by simp,
          ZMod.val_intCast, Int.emod_eq_of_lt (by linarith) (by linarith)]
        ring
  have hW' : (((z (e.up π) + ((u * ((z (e.lo π)).val : ℤ) : ℤ) : ZMod (N (e.up π)))).val : ℕ) :
      ZMod (Q (e.up π))) = ((((z (e.up π)).val + u * (z (e.lo π)).val -
        (if artinLSeries_24 e u z π then Int.sign u * (N (e.up π) : ℤ) else 0) : ℤ)) : ZMod (Q (e.up π))) := by
    rw [← hW, Int.cast_natCast]
  unfold boxInProof_14
  rw [InjectiveElimCondition.zModIdentity_23 e u _ π, InjectiveElimCondition.zModIdentity_23 e u _ π, hC, hW']
  simp only [zMod_2]
  by_cases hcb : artinLSeries_32 e b z π = true <;> by_cases hwb : artinLSeries_24 e u z π = true <;>
    simp only [hcb, hwb, if_true, if_false, ↓reduceIte] <;> push_cast <;> ring

end ArtinLSeries.BoxTileEstimates.BoxMeasureTheoryTheory.BoxValLtTheory
