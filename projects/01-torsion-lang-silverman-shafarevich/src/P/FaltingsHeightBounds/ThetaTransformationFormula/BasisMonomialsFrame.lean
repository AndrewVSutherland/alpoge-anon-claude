module
public import P.FaltingsHeightBounds.ThetaTransformationFormula.FrameCondition
public import P.FaltingsHeightBounds.ThetaTransformationFormula.ExpDual

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open Matrix Complex MvPolynomial Filter Topology

namespace OfNonnegOfLeHasSumTheory

variable {g : ℕ}

theorem powGt_94 {M : ℕ} (hM : 0 < M) (f : Frame g M) :
    ∃ e, SummableExpCondition (2 * M ^ 2) e (fun τ => genFinsuppMembership M τ f) := by
  have hentry : ∀ s t : Option (arithmeticAbelianHeights g), ∃ e, SummableExpCondition (2 * M ^ 2) e
      (fun τ => (Matrix.of fun s t : Option (arithmeticAbelianHeights g) =>
        t.elim (expInProof M τ (f s)) fun p => derivExp M τ (f s) p) s t) := by
    intro s t
    cases t with
    | none => simpa using powGt_46 hM (f s)
    | some p => simpa using powGt_41 hM (f s) p
  have h := sumGt_33 (L := 2 * M ^ 2)
    (Finset.univ : Finset (Equiv.Perm (Option (arithmeticAbelianHeights g))))
    (F := fun σ τ => ((Equiv.Perm.sign σ : ℤ) : ℂ) *
      ∏ i, (Matrix.of fun s t : Option (arithmeticAbelianHeights g) =>
        t.elim (expInProof M τ (f s)) fun p => derivExp M τ (f s) p) (σ i) i)
    (fun σ _ => mulGt_42 (isAlgebraic_intCast _)
      (prodGt_48 Finset.univ (fun i _ => hentry (σ i) i)))
  simpa only [genFinsuppMembership, Matrix.det_apply'] using h

theorem powGtAeval {M : ℕ} (hM : 0 < M) (m : CharZeroDerivationRankGermData g M ⊕ Frame g M →₀ ℕ) :
    ∃ e, SummableExpCondition (2 * M ^ 2) e
      (fun τ => aeval (frameInProof_23 M τ) (monomial m (1 : ℂ))) := by
  have hgen : ∀ s : CharZeroDerivationRankGermData g M ⊕ Frame g M,
      ∃ e, SummableExpCondition (2 * M ^ 2) e (fun τ => frameInProof_23 M τ s) := by
    intro s
    cases s with
    | inl c => exact powGt_46 hM c
    | inr f => exact powGt_94 hM f
  have h := prodGt_48 (L := 2 * M ^ 2) m.support
    (F := fun s τ => ∏ _k ∈ Finset.range (m s), frameInProof_23 M τ s)
    (fun s _ => prodGt_48 _ (fun _ _ => hgen s))
  simpa [aeval_monomial, Finsupp.prod, Finset.prod_const, Finset.card_range] using h

end OfNonnegOfLeHasSumTheory

open OfNonnegOfLeHasSumTheory

theorem basisMonomialsFrame : MvPolynomialFrameCondition_4 := by
  intro g M hM
  refine ⟨2 * M ^ 2, by positivity, ?_⟩
  choose ψ hψ using fun m => powGtAeval (g := g) hM m
  let Φ := (basisMonomials (CharZeroDerivationRankGermData g M ⊕ Frame g M) ℂ).constr ℂ ψ
  have hPolynomialIdentity_12 : ∀ u a, Φ (monomial u a) = a • ψ u := by
    intro u a
    have : monomial u a = a • (basisMonomials (CharZeroDerivationRankGermData g M ⊕ Frame g M) ℂ) u := by
      rw [coe_basisMonomials, smul_monomial, smul_eq_mul, mul_one]
    rw [this, map_smul, Module.Basis.constr_basis]
  have key : ∀ G : MvPolynomial (CharZeroDerivationRankGermData g M ⊕ Frame g M) ℂ,
      (∀ T, Φ G T ≠ 0 → ArithmeticAbelianHeightsCondition_29 T) ∧ ∀ τ, SiegelImpl τ →
        Summable (fun T => ‖Φ G T * expInProof_46 (2 * M ^ 2) T τ‖) ∧
        HasSum (fun T => Φ G T * expInProof_46 (2 * M ^ 2) T τ)
          (aeval (frameInProof_23 M τ) G) := by
    intro G
    induction G using MvPolynomial.induction_on' with
    | monomial u a =>
      obtain ⟨h1, -, h3⟩ := hψ u
      refine ⟨fun T hT => h1 T ?_, fun τ hτ => ?_⟩
      · intro h0
        apply hT
        rw [hPolynomialIdentity_12, Pi.smul_apply, h0, smul_zero]
      · obtain ⟨hs, hh⟩ := h3 τ hτ
        have e1 : aeval (frameInProof_23 M τ) (monomial u a) =
            a * aeval (frameInProof_23 M τ) (monomial u (1 : ℂ)) := by
          simp only [aeval_monomial, map_one, one_mul, Algebra.algebraMap_self, RingHom.id_apply]
        rw [hPolynomialIdentity_12, e1]
        refine ⟨?_, ?_⟩
        · simpa only [Pi.smul_apply, smul_eq_mul, mul_assoc, norm_mul] using hs.mul_left ‖a‖
        · simpa only [Pi.smul_apply, smul_eq_mul, mul_assoc] using hh.mul_left a
    | add p q hp hq =>
      refine ⟨fun T hT => ?_, fun τ hτ => ?_⟩
      · rw [map_add, Pi.add_apply] at hT
        by_cases h : Φ p T = 0
        · rw [h, zero_add] at hT
          exact hq.1 T hT
        · exact hp.1 T h
      · obtain ⟨hs1, hh1Impl⟩ := hp.2 τ hτ
        obtain ⟨hs2Impl, hh2Impl⟩ := hq.2 τ hτ
        rw [map_add, map_add]
        refine ⟨?_, ?_⟩
        · refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun T => ?_) (hs1.add hs2Impl)
          simp only [Pi.add_apply, add_mul]
          exact norm_add_le _ _
        · simpa only [Pi.add_apply, add_mul] using hh1Impl.add hh2Impl
  refine ⟨Φ, fun G T hT => (key G).1 T hT, fun G τ hτ => ((key G).2 τ hτ).2, fun m T => ?_,
    fun G hG => ?_⟩
  · rw [hPolynomialIdentity_12, one_smul]
    exact (hψ m).2.1 T
  · refine valueEqZero_176 (L := 2 * M ^ 2) (by positivity) _
      (fun τ hτ => ((key G).2 τ hτ).1) (fun τ hτ => ?_)
    simpa only [hG τ hτ] using ((key G).2 τ hτ).2

end Arithmetic.AbelianHeights
