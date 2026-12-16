module
public import P.FaltingsHeightBounds.NeronModels.ValueEqZero
public import P.FaltingsHeightBounds.NeronModels.HaveIValuation

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.Neron.LogConditionCondition
open NumberField IsDedekindDomain
open scoped Nat

theorem hstabRMembership : NumberFieldHeightOneSpectrum_55 := by
  intro L K _ _ _ _ g l E w R u D ev hl valuationInProof_86 hR logHeightLeFinrank hValuationEqOne hstab
  classical
  have hmem := rMembership_7 R D hstab
  let finiteIndexInProof_63 : (Fin g →₀ ℕ) → R → R := fun α r => ⟨ofFnProd D α r, hmem α r r.2⟩
  have hFac_4 : ∀ α r, (finiteIndexInProof_63 α r : K) = ofFnProd D α r := fun _ _ => rfl
  let fac : (Fin g →₀ ℕ) → L := fun α => (l : L) ^ (2 * α.degree) / ∏ j, ((α j)! : L)
  have hLogIdentity_29 : ∀ α : Fin g →₀ ℕ, (∏ j, ((α j)! : L)) ≠ 0 := fun α =>
    Finset.prod_ne_zero_iff.2 fun j _ => Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have hFacIdentity_2 : fac 0 = 1 := by simp [fac]
  have hPMemAntidiagonal : ∀ (α : Fin g →₀ ℕ) (p : (Fin g →₀ ℕ) × (Fin g →₀ ℕ)), p ∈ Finset.antidiagonal α →
      ((∏ j, (α j).choose (p.1 j) : ℕ) : L) * fac α = fac p.1 * fac p.2 := by
    intro α p hp
    rw [Finset.mem_antidiagonal] at hp
    subst hp
    have key : ∀ j, ((p.1 j + p.2 j).choose (p.1 j) : L) * (((p.1 j)! : L) * ((p.2 j)! : L)) =
        ((p.1 j + p.2 j)! : L) := by
      intro j
      rw [← mul_assoc]
      have := Nat.add_choose_mul_factorial_mul_factorial (p.1 j) (p.2 j)
      rw [← Nat.choose_symm_add] at this
      exact_mod_cast this
    have hprodImpl : (∏ j, ((p.1 j + p.2 j).choose (p.1 j) : L)) * ((∏ j, ((p.1 j)! : L)) * ∏ j, ((p.2 j)! : L)) =
        ∏ j, ((p.1 j + p.2 j)! : L) := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun j _ => key j
    have hc0 : (∏ j, ((p.1 j + p.2 j).choose (p.1 j) : L)) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun j _ => Nat.cast_ne_zero.2 (Nat.choose_pos (Nat.le_add_right _ _)).ne'
    have h1 := hLogIdentity_29 p.1
    have h2 := hLogIdentity_29 p.2
    simp only [fac, Finsupp.coe_add, Pi.add_apply, map_add, Nat.cast_prod]
    rw [← hprodImpl, mul_add, pow_add]
    field_simp
  let mvPowerSeriesFac : R → MvPowerSeries (Fin g) L := fun r => fun α => ev (finiteIndexInProof_63 α r) * fac α
  have hCardIdentity_10 : ∀ r α, MvPowerSeries.coeff α (mvPowerSeriesFac r) = ev (finiteIndexInProof_63 α r) * fac α := fun _ _ => rfl
  let τ : R →+* MvPowerSeries (Fin g) L :=
    { toFun := mvPowerSeriesFac
      map_one' := by
        refine MvPowerSeries.ext fun α => ?_
        rw [MvPowerSeries.coeff_one, hCardIdentity_10]
        split_ifs with h0
        · subst h0
          have : finiteIndexInProof_63 0 1 = 1 := Subtype.ext (by simp [hFac_4, oneIdentity_192])
          rw [this, map_one, hFacIdentity_2, mul_one]
        · have : finiteIndexInProof_63 α 1 = 0 :=
            Subtype.ext (by simpa [hFac_4] using valueEqZero_779 D (fun j => (D j).map_one_eq_zero) h0)
          rw [this, map_zero, zero_mul]
      map_mul' := by
        intro r s
        refine MvPowerSeries.ext fun α => ?_
        show MvPowerSeries.coeff α (mvPowerSeriesFac (r * s)) = MvPowerSeries.coeff α (mvPowerSeriesFac r * mvPowerSeriesFac s)
        rw [MvPowerSeries.coeff_mul, hCardIdentity_10]
        simp only [hCardIdentity_10]
        have hL : finiteIndexInProof_63 α (r * s) = ∑ p ∈ Finset.antidiagonal α,
            ((∏ j, (α j).choose (p.1 j) : ℕ) : R) * (finiteIndexInProof_63 p.1 r * finiteIndexInProof_63 p.2 s) := by
          apply Subtype.ext
          push_cast
          simpa [hFac_4] using subsingletonElimInProof_6 L K g D α (r : K) (s : K)
        rw [hL, map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [map_mul, map_mul, map_natCast]
        linear_combination (ev (finiteIndexInProof_63 p.1 r) * ev (finiteIndexInProof_63 p.2 s)) * hPMemAntidiagonal α p hp
      map_zero' := by
        refine MvPowerSeries.ext fun α => ?_
        show MvPowerSeries.coeff α (mvPowerSeriesFac 0) = _
        rw [hCardIdentity_10]
        have : finiteIndexInProof_63 α 0 = 0 := Subtype.ext (by simp [hFac_4])
        rw [this, map_zero, zero_mul, map_zero]
      map_add' := by
        intro r s
        refine MvPowerSeries.ext fun α => ?_
        show MvPowerSeries.coeff α (mvPowerSeriesFac (r + s)) = MvPowerSeries.coeff α (mvPowerSeriesFac r + mvPowerSeriesFac s)
        rw [map_add, hCardIdentity_10, hCardIdentity_10, hCardIdentity_10]
        have : finiteIndexInProof_63 α (r + s) = finiteIndexInProof_63 α r + finiteIndexInProof_63 α s := Subtype.ext (by simp [hFac_4])
        rw [this, map_add, add_mul] }
  have hcoeff : ∀ r α, MvPowerSeries.coeff α (τ r) = ev (finiteIndexInProof_63 α r) * fac α := fun _ _ => rfl
  refine ⟨τ, ?_, ?_, ?_⟩
  · intro c h hc
    refine MvPowerSeries.ext fun α => ?_
    rw [hcoeff, MvPowerSeries.coeff_C]
    split_ifs with h0
    · subst h0
      have : finiteIndexInProof_63 0 ⟨_, h⟩ = ⟨_, h⟩ := Subtype.ext (by simp [hFac_4, oneIdentity_192])
      obtain ⟨h', hMvPolynomialIdentity_3⟩ := hR c hc
      rw [this, hFacIdentity_2, mul_one]
      exact hMvPolynomialIdentity_3
    · have : finiteIndexInProof_63 α ⟨_, h⟩ = 0 := Subtype.ext (by
        simpa [hFac_4] using valueEqZero_779 D (fun j => (D j).map_algebraMap c) h0)
      rw [this, map_zero, zero_mul]
  · intro i
    have hx : ∀ j k, D k (D j (u i : K)) = 0 := by
      intro j k
      rw [hValuationEqOne]
      split_ifs <;> simp [Derivation.leibniz_pow, Derivation.map_natCast]
    have hsne : ∀ j : Fin g, (Finsupp.single j 1 : Fin g →₀ ℕ) ≠ 0 := fun j =>
      Finsupp.single_ne_zero.2 one_ne_zero
    refine MvPowerSeries.ext fun α => ?_
    rw [hcoeff, map_add, MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_C, MvPowerSeries.coeff_X]
    by_cases h0 : α = 0
    · subst h0
      have : finiteIndexInProof_63 0 (u i) = u i := Subtype.ext (by simp [hFac_4, oneIdentity_192])
      rw [this, hFacIdentity_2, if_pos rfl, if_neg (hsne i).symm]
      ring
    by_cases h1 : α.degree = 1
    · obtain ⟨j, rfl⟩ := tEqFinsupp h1
      have hIdealIdentity_35 : (∏ k, (((Finsupp.single j 1 : Fin g →₀ ℕ) k)! : L)) = 1 :=
        Finset.prod_eq_one fun k _ => by
          rw [Finsupp.single_apply]
          split_ifs <;> simp
      have hfsImpl : fac (Finsupp.single j 1) = (l : L) ^ 2 := by
        simp only [fac, hIdealIdentity_35, Finsupp.degree_single, div_one, mul_one]
      have hitImpl : finiteIndexInProof_63 (Finsupp.single j 1) (u i) = if i = j then (l : R) ^ E else 0 := by
        apply Subtype.ext
        rw [hFac_4, finsuppIdentity_86, hValuationEqOne]
        split_ifs <;> simp
      rw [hitImpl, hfsImpl, if_neg h0]
      by_cases hij : i = j
      · subst hij
        rw [if_pos rfl, if_pos rfl, map_pow, map_natCast]
        ring
      · rw [if_neg hij, if_neg (fun h => hij ((Finsupp.single_left_inj one_ne_zero).1 h).symm), map_zero]
        ring
    · have h2 : 2 ≤ α.degree := by
        have : α.degree ≠ 0 := fun h => h0 ((Finsupp.degree_eq_zero_iff _).1 h)
        omega
      have : finiteIndexInProof_63 α (u i) = 0 := Subtype.ext (by
        simpa [hFac_4] using valueEqZero_760 D hx h2)
      have hNeInProof : α ≠ Finsupp.single i 1 := fun h => h1 (by rw [h, Finsupp.degree_single])
      rw [this, map_zero, zero_mul, if_neg h0, if_neg hNeInProof]
      ring
  · intro r α
    rw [hcoeff, map_mul]
    have hpos : 0 < w.valuation L (∏ j, ((α j)! : L)) :=
      zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 (hLogIdentity_29 α))
    calc w.valuation L (ev (finiteIndexInProof_63 α r)) * w.valuation L (fac α) ≤ 1 * w.valuation L (l : L) ^ α.degree := by
          refine mul_le_mul' (logHeightLeFinrank _) ?_
          simp only [fac, map_div₀]
          exact (div_le_iff₀ hpos).2 (haveIValuation L g l w hl valuationInProof_86 α)
      _ = _ := one_mul _

end Arithmetic.AbelianHeights.Neron.LogConditionCondition
