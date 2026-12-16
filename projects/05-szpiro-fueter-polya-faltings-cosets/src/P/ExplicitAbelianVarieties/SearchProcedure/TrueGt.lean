import P.ExplicitAbelianVarieties.ThetaFunctions.PullbackCategory
import P.ExplicitAbelianVarieties.SearchProcedure.PiFinsetGtIcc
import P.ExplicitAbelianVarieties.SearchProcedure.BasisMemRangeImage
import P.ExplicitAbelianVarieties.SearchProcedure.NatAbs

open ExplicitBounds.DimCondition
namespace ExplicitAbelianVarieties.AbelianVarietyEnumeration

open Finset Module

theorem trueGt_2 {n : ℕ} {K : intermediateFieldInProof_5} [NumberField K] {β : Basis (Fin n) ℚ K}
    {T : Fin n → Matrix (Fin n) (Fin n) ℤ} (table : ∀ i j, β i * β j = ∑ k, T i k j • β k) (H : ℕ) :
    RangePiFinsetCondition T H (blockSizeLamIdentity T H) fun _ => True := by
  have basis := fun i => (natAbsInProof_10 table i).lamInProof_2 (Nat.le_add_left _ H)
  have hH := Nat.le_add_right H (n + (2 * (∑ i, ∑ j, ∑ k, (T i j k).natAbs + 1)) ^ n)
  have A₀ : H + (n + (2 * (∑ i, ∑ j, ∑ k, (T i j k).natAbs + 1)) ^ n) ≠ 0 := by positivity
  rw [blockSizeLamIdentity, add_assoc, factorialInProof_149]
  generalize H + _ = A at basis hH A₀
  obtain ⟨L, _, _, N, z, hN, hD, short, mem, top⟩ := intermediateFieldEqTop_10 A
  replace hD := hD.trans (Nat.pow_le_pow_right A₀.bot_lt hN)
  generalize (2 * A + 1) ^ (A + 1) * A = N' at hN hD
  generalize A ^ N' = D at hD
  have c₀ : (A.factorial : L) ≠ 0 := Nat.cast_ne_zero.2 A.factorial_ne_zero
  have int {x : L} (h : PolynomialNatDegreeCondition_2 A x) : IsIntegral ℤ (A.factorial * x) :=
    (isIntegral_algHom_iff L.val.toRingHom.toIntAlgHom Subtype.val_injective).1 h.isIntegralFactorial
  obtain ⟨t, ht, pb, gen⟩ :=
    genEqDim (z := fun i => A.factorial * z i) (top_unique (top.ge.trans
    (IntermediateField.adjoin_le_iff.2 (by
      rintro _ ⟨i, rfl⟩
      simpa [c₀] using div_mem (IntermediateField.subset_adjoin ℚ (Set.range fun i =>
        A.factorial * z i) ⟨i, rfl⟩)
        (natCast_mem _ A.factorial))))) hD
  have isIntegralIff : IsIntegral ℤ pb.gen :=
    gen ▸ IsIntegral.sum _ fun i _ => ((isIntegral_natCast t).pow _).mul (int (short i))
  have size (σ : L →+* ℂ) :
      ‖σ pb.gen‖ ≤ ((N' + 1) * (N' * D ^ 2 + 1) ^ N' * (A.factorial * (A + 1)) : ℕ) := by
    rw [gen, map_sum]
    refine (norm_sum_le _ _).trans
      ((sum_le_card_nsmul _ _ (((N' * D ^ 2 + 1) ^ N' : ℕ) * (A.factorial * (A + 1)) : ℝ)
      fun i _ => ?_).trans ?_)
    · rw [map_mul, map_mul, ← Nat.cast_pow, map_natCast, map_natCast, norm_mul, norm_mul,
        Complex.norm_natCast,
        Complex.norm_natCast]
      refine mul_le_mul (Nat.cast_le.2 ?_) (mul_le_mul_of_nonneg_left ((short i).filterLeDist_2 σ)
        (Nat.cast_nonneg _))
        (by positivity) (Nat.cast_nonneg _)
      exact (Nat.pow_le_pow_left (ht.trans ((Nat.mul_le_mul_right _ hN).trans (Nat.le_succ _)))
        _).trans
        (Nat.pow_le_pow_right (Nat.succ_pos _) (i.2.le.trans hN))
    · rw [card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
      push_cast
      gcongr
      exact_mod_cast hN.trans (Nat.le_succ _)
  have low : A + 1 ≤ (N' + 1) * (N' * D ^ 2 + 1) ^ N' * (A.factorial * (A + 1)) :=
    (Nat.le_mul_of_pos_left _ A.factorial_pos).trans (Nat.le_mul_of_pos_left _ (by positivity))
  generalize (N' + 1) * (N' * D ^ 2 + 1) ^ N' * (A.factorial * (A + 1)) = R at size low
  have dim : pb.dim ≤ D := pb.finrank.ge.trans hD
  have coord {x : L} := basisMemRangeImage pb isIntegralIff dim (by omega) size A.factorial_ne_zero
    (Nat.le_add_left _ (D + (2 * R) ^ D)) (x := x)
  have coord' {x : L} (h : PolynomialNatDegreeCondition_2 A x) :=
    coord (int h) fun σ => (h.filterLeDist_2 σ).trans (by exact_mod_cast low)
  obtain ⟨s, hs, f, hf, κ, hκ, h⟩ := piFinsetGtIcc_2 table pb isIntegralIff (H := H) (fun x hx => by
      rw [show x = (⟨x, hx⟩ : K) from rfl, ← β.sum_repr ⟨x, hx⟩]
      push_cast
      exact sum_mem fun i _ => L.smul_mem (mem _ (basis i)))
    (fun x hx => mem x (hx.lamInProof_2 hH)) (dim.trans ((Nat.le_add_right _ _).trans
      (Nat.le_add_right _ _)))
    (fun i => (minpolyLePow isIntegralIff hD (by omega) size i).trans
      ((Nat.le_add_left _ D).trans (Nat.le_add_right _ (factorialInProof_53 D R A.factorial)))) (by
      rintro x (⟨σ, rfl⟩ | ⟨i, e⟩ | h)
      · exact coord ((isIntegral_natCast _).mul (isIntegralIff.map σ.toRingEquiv.toRingHom.toIntAlgHom))
          fun τ => size (τ.comp σ.toRingEquiv.toRingHom)
      · exact coord' (e ▸ basis i)
      · exact coord' (h.lamInProof_2 hH))
  exact ⟨s, hs, f, hf, κ, hκ, h, trivial⟩

end ExplicitAbelianVarieties.AbelianVarietyEnumeration
