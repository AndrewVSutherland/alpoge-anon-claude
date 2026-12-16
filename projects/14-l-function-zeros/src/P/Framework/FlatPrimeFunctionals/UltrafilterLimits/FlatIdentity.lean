module

public import P.Framework.FlatPrimeFunctionals.PadicTensorValuations.AlgebraMapIdentity

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.NegMulLogDivAtTopTheory
variable {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] {I : Finset BinaryIndex} {E : Finset ℝ}
  {s : FilteredColumnSystem BinaryIndex ρ κ}

theorem PosTopCardEventuallyCurryIffData.sumBound_96 [Nonempty ρ] {φ : GNonnegMonoGNonnegData (MoveCarrier E)} {j n : ℕ} {L K : ℝ}
    {τ : MoveCarrier E → κ ⊕ ρ → ℕ}
    (h : PosTopCardEventuallyCurryIffData φ s I j L n τ) (hL : 1 ≤ L) (hK : -K ≤ cardSSup φ s I j L) :
    -(|K| + ∑ i, |s.β i| + 1) ≤ logCard_8 φ s I j L n τ := by
  obtain ⟨π, hπ⟩ := existsNeIffZeroApply h.ne
  have hβ := (hπ.unfoldSupp h.pos h.ne).sumBound_60 s.β
  simp only [hπ.sumIdentity_165] at hβ
  have hc : (1 : ℝ) ≤ Fintype.card ρ := Nat.one_le_cast.2 Fintype.card_pos
  have h1 : 1 / L ≤ 1 := (div_le_one (by linarith)).2 hL
  have hA : -|K| ≤ logCard_8 φ s I j L n τ + ∑ i, inlInr_17 τ i / n * s.β i + 1 / L := by
    nlinarith [h.top, mul_nonneg (sub_nonneg.2 hc) (abs_nonneg K), le_abs_self K]
  linarith

theorem logBound_254 (hs : s.IsAdmissible (LocalImpl I E)) :
    ∃ K : ℝ, ∀ (F : Flat) (j n : ℕ) (L : ℝ) τ (π : ρ → κ → ℕ),
    #I ≤ j → 1 ≤ L → 0 < n → moveCarrier s I E j n τ ≠ 0 → MatrixSuppRowEventuallyCurryIffData s.v τ π →
    logCard_8 (polynomialGNonneg F.toTensorValuation (inlInr_8 E j L)) s I j L n τ ≤
      K - L * (Real.log (Fintype.card ρ) - negMulLogInProof (algebraMapIdentity_17 π n)) := by
  classical
  obtain ⟨K, hK⟩ := polynomialDistinct hs
  refine ⟨K, fun F j n L τ π hj hL hn h hπ => ?_⟩
  rw [logCard_8, polynomialGNonnegEqPolynomial, hπ.negMulLogIdentity, sub_le_iff_le_add, div_le_iff₀ (Nat.cast_pos.2 hn)]
  linarith [hK F j n L τ hj hL hn h]

theorem primesLePadicValInt [Nonempty ρ] (F : Flat) (hs : s.IsAdmissible (LocalImpl I E))
    (Φ : ℕ × ℕ → GNonnegMonoGNonnegData (MoveCarrier E))
    (hΦ : ∀ p {X : MoveCarrier E → Type} [∀ v, Fintype (X v)] (T : (∀ v, X v) → ℚ), Integral T → T ≠ 0 →
      (Φ p).val T ≤ F.val (labelledTensor T (inlInr_8 E p.2 p.1)))
    (J : ColumnFunctional BinaryIndex)
    (hJImpl : ∀ β, Tendsto (fun p => cardSSup (Φ p) (s.withShifts β) I p.2 p.1) ultrafilterInProof (𝓝 (J (s.withShifts β))))
    {n : ℕ × ℕ → ℕ} {τ : ℕ × ℕ → MoveCarrier E → κ ⊕ ρ → ℕ} {π : ℕ × ℕ → ρ → κ → ℕ}
    (h : ∀ᶠ p in ultrafilterInProof, PosTopCardEventuallyCurryIffData (Φ p) s I p.2 p.1 (n p) (τ p) ∧ MatrixSuppRowEventuallyCurryIffData s.v (τ p) (π p)) :
    ∃ w : Matrix ρ κ ℝ, IsRowAllocation s.v (fun i => ∑ r, w r i) w ∧ IsShiftSubgradient J s (fun i => ∑ r, w r i) ∧
      Tendsto (fun p => Fintype.card ρ * (logWeightPlusEntropy s.v (algebraMapIdentity_17 (π p) (n p)) -
        negMulLogInProof (algebraMapIdentity_17 (π p) (n p)))) ultrafilterInProof
        (𝓝 (logWeightPlusEntropy s.v w)) := by
  classical
  obtain ⟨K, hK⟩ := logBound_254 hs
  have hs0 : Tendsto (fun p => cardSSup (Φ p) s I p.2 p.1) ultrafilterInProof (𝓝 (J s)) := hJImpl s.β
  have logHeightLeFinrank : ∀ᶠ p in ultrafilterInProof, MatrixSuppTotalNegMulLogData s.v (algebraMapIdentity_17 (π p) (n p)) ∧ (p.1 : ℝ) *
      (Real.log (Fintype.card ρ) - negMulLogInProof (algebraMapIdentity_17 (π p) (n p))) ≤
        K + |1 - J s| + ∑ i, |s.β i| + 1 := by
    filter_upwards [h, filterBound_3 (filterInProof_16 (I := I)),
      hs0.eventually (lt_mem_nhds (sub_one_lt _))]
      with p ⟨ht, hπ⟩ ⟨hL, hj⟩ hJpImpl
    have h1 := ht.sumBound_96 (K := |1 - J s|) (by linarith) (by linarith [le_abs_self (1 - J s)])
    rw [abs_abs] at h1
    exact ⟨hπ.unfoldSupp ht.pos ht.ne, by linarith [h1.trans (le_trans (by
      unfold logCard_8; gcongr; exact hΦ p _ (integralInProof_9 _ (integralInProof_8 s p.2) _ _) ht.ne)
      (hK F p.2 (n p) p.1 (τ p) (π p) hj (by linarith) ht.pos ht.ne hπ))]⟩
  obtain ⟨w, hw, hcol, hLogNonneg_2⟩ := tendstoGt_16 ultrafilterInProof (tendstoGtFilter.mono_left filterBound_3) logHeightLeFinrank
  refine ⟨w, hw, fun β => ?_, hLogNonneg_2⟩
  have hlim := (hs0.add (tendsto_finsetSum univ fun i _ => (hcol i).mul_const (β i - s.β i))).sub
    (tendstoGt_12 (Fintype.card ρ))
  rw [sub_zero] at hlim
  refine le_of_tendsto_of_tendsto hlim (hJImpl β) ?_
  filter_upwards [h] with p ⟨ht, hπ⟩
  simp only [hπ.sumIdentity_165, mul_sub, sum_sub_distrib, mul_assoc, ← mul_sum]
  linarith [cardBound_85 (Φ p) s p.1 ht.pos ht.ne β, ht.top, mul_one_div (Fintype.card ρ : ℝ) p.1]

theorem flatIdentity_5 [Nonempty ρ] (C : LiouvilleFlatCertificate) (hs : s.IsAdmissible (LocalImpl I E)) (K₀ : ℝ) :
    ∃ K : ℝ, ∀ (j : ℕ) (L : ℝ), #I ≤ j → 2 ≤ L →
      -K₀ ≤ cardSSup (polynomialGNonneg C.F.toTensorValuation (inlInr_8 E j L)) s I j L →
      ∃ n τ π, PosTopCardEventuallyCurryIffData (polynomialGNonneg C.F.toTensorValuation (inlInr_8 E j L)) s I j L n τ ∧ MatrixSuppRowEventuallyCurryIffData s.v τ π ∧
        ∀ (P : Finset ℕ) (ψ : ℕ → GNonnegMonoGNonnegData (MoveCarrier E)), (∀ ℓ ∈ P, ℓ.Prime) →
          (∀ ℓ ∈ P, ∀ T : (MoveCarrier E → Fin n → MoveCarrier_2 ρ κ I j) → ℚ,
            (ψ ℓ).val T = sInfPolynomial C.F.toTensorValuation ℓ (Flat.Vleft (inlInr_8 E j L)) T (inlInr_8 E j L)) →
          ∑ ℓ ∈ P, Real.log ℓ * (cardSSup (polynomialGNonneg C.F.toTensorValuation (inlInr_8 E j L)) s I j L -
            cardSSup (ψ ℓ) s I j L) ≤
            Fintype.card ρ * (logWeightPlusEntropy s.v (algebraMapIdentity_17 π n) - negMulLogInProof (algebraMapIdentity_17 π n)) +
              Fintype.card ρ * (K + ∑ ℓ ∈ P, Real.log ℓ) / L := by
  classical
  obtain ⟨K, hK⟩ := inlInrIdentity_2 C hs
  refine ⟨1 + K * (|K₀| + ∑ i, |s.β i| + 2), fun j L hj hL h0 => ?_⟩
  obtain ⟨n, τ, ht, differentiableOnEqExp⟩ := logBound_82 (L := L) (polynomialGNonneg C.F.toTensorValuation (inlInr_8 E j L)) hs hj
    (by linarith) K
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 ht.pos
  have hD := ht.sumBound_96 (by linarith) h0
  rw [logCard_8, polynomialGNonnegEqPolynomial, le_sub_iff_add_le, le_div_iff₀ hn] at hD
  obtain ⟨π, hsupp, mulLeAdd, hcol, hd⟩ := hK j n L (n * (|K₀| + ∑ i, |s.β i| + 1)) τ hj hL ht.pos
    (by positivity) ht.ne (by linarith)
  have hπ : MatrixSuppRowEventuallyCurryIffData s.v τ π := ⟨hsupp, mulLeAdd, hcol⟩
  refine ⟨n, τ, π, ht, hπ, fun P ψ hP hψ => ?_⟩
  specialize hd P hP
  rw [← hπ.negMulLogIdentity] at hd
  change _ ≤ n * (logWeightPlusEntropy s.v (algebraMapIdentity_17 π n) - negMulLogInProof (algebraMapIdentity_17 π n)) + _ + _ at hd
  have hper : ∀ ℓ ∈ P, Real.log ℓ * (cardSSup (polynomialGNonneg C.F.toTensorValuation (inlInr_8 E j L)) s I j L -
      cardSSup (ψ ℓ) s I j L) ≤
      Fintype.card ρ / n * (Real.log ℓ * (C.F.val (labelledTensor (moveCarrier s I E j n τ) (inlInr_8 E j L)) -
        sInfPolynomial C.F.toTensorValuation ℓ (Flat.Vleft (inlInr_8 E j L)) (moveCarrier s I E j n τ) (inlInr_8 E j L))) +
        Fintype.card ρ / L * Real.log ℓ := by
    intro ℓ hℓ
    have h1 : _ ≤ cardSSup (ψ ℓ) s I j L := cardBound_85 (ψ ℓ) s L ht.pos ht.ne s.β
    calc _ ≤ Real.log ℓ * (Fintype.card ρ *
          (logCard_8 (polynomialGNonneg C.F.toTensorValuation (inlInr_8 E j L)) s I j L n τ -
          logCard_8 (ψ ℓ) s I j L n τ + 1 / L)) :=
          mul_le_mul_of_nonneg_left (by linarith [ht.top]) (Real.log_natCast_nonneg ℓ)
      _ = _ := by simp only [logCard_8, polynomialGNonnegEqPolynomial, hψ ℓ hℓ]; ring
  have hsum := sum_le_sum hper
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at hsum
  calc _ ≤ _ := hsum
    _ ≤ Fintype.card ρ / n * (n * (logWeightPlusEntropy s.v (algebraMapIdentity_17 π n) - negMulLogInProof (algebraMapIdentity_17 π n)) + n / L +
          K * (n * (|K₀| + ∑ i, |s.β i| + 1) + n) / L) +
          Fintype.card ρ / L * ∑ ℓ ∈ P, Real.log ℓ := by
      gcongr; linarith
    _ = _ := by field_simp; ring

end ArithmeticProofFramework.FlatRealization.NegMulLogDivAtTopTheory
