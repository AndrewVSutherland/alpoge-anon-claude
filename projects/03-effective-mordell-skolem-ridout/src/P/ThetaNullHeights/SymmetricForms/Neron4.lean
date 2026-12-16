module
public import P.ThetaNullHeights.SymmetricForms.IsWeightedHomogeneousHomogeneous

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.ThetaNullHeight
open MvPolynomial Arithmetic.V.EffectiveForm NumberField Height Module Fintype

namespace LiftCondition_20

theorem exceptionalInProof {e e' : ℕ} {σ F : Type} [CommRing F] {t : σ → F} (h : Exceptional e t) (he : e ≤ e') :
    Exceptional e' t := by
  obtain ⟨H, hH, hb, h0⟩ := h
  exact ⟨H, hH, ⟨hb.1.trans he, hb.2.trans (Nat.pow_le_pow_right (by norm_num) he)⟩, h0⟩

variable {ι α β γ K : Type} [Fintype α] [Fintype β] [Fintype γ] [Field K] [CharZero K]

theorem valueNeZero_81 {s ρ n : ℕ} {w : ι → K} {θ : α → ι} {u : β → ι} {v : γ → ι}
    (π : PolynomialMvPolynomialNumRelData s ρ w θ u v n) {S : Type} [Field S] {t : Fin (n + 2) → S} {y : S}
    (hΔ : aeval t π.Δ ≠ 0) (hF : π.F.eval₂ (aeval (R := ℤ) t).toRingHom y = 0)
    (hnum : (π.num none).eval₂ (aeval (R := ℤ) t).toRingHom y = aeval t π.Δ) : t ≠ 0 := by
  rintro rfl
  have hz : ∀ (p : MvPolynomial (Fin (n + 2)) ℤ) (d : ℕ), p.IsHomogeneous d → 0 < d →
      aeval (0 : Fin (n + 2) → S) p = 0 := by
    intro p d hp hd
    rw [show (0 : Fin (n + 2) → S) = fun _ => 0 from rfl, aeval_zero', constantCoeff_eq, hp.coeff_eq_zero (d := 0) (by simp; omega), map_zero]
  have hN : 0 < π.F.natDegree := by
    by_contra h0
    have h1 : π.F = 1 := π.monic.1.natDegree_eq_zero.1 (by omega)
    rw [h1, Polynomial.eval₂_one] at hF
    exact one_ne_zero hF
  have hy : y = 0 := by
    rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, Finset.sum_eq_zero] at hF
    · have : y ^ π.F.natDegree = 0 := by simpa [π.monic.1.coeff_natDegree] using hF
      exact (pow_eq_zero_iff hN.ne').1 this
    · intro i hi
      rw [Finset.mem_range] at hi
      have := hz _ _ (π.homogeneous.2.1 i hi.le) (Nat.mul_pos (by omega) π.ne_zero.1)
      simp [this]
  subst hy
  rw [Polynomial.eval₂_at_zero] at hnum
  apply hΔ
  rw [← hnum]
  rcases π.homogeneous.2.2 none 0 with h | ⟨d, hd, h⟩
  · simp [h]
  · simpa using hz _ d h (by simp at hd; omega)

theorem neron (hC : CharZeroCardCondition_4) (hS : CharZeroConeCondition) (hE : OffMvPolynomialCondition)
    (hH : NumberFieldCondition_31) : LiftCondition_20 := by
  intro flatAlgebraMap G G' hL hT hSB hpreimageSub E s ρ b ι α β γ _ _ _ _ _ w θ u v T finInfLeD hcard hy h1 hu hvImpl argumentInProof_2 F _ _ x hdegImpl hx
  have hG := hL.1
  obtain ⟨n, ⟨π⟩⟩ := hpreimageSub E s ρ ι α β γ w θ u v T finInfLeD (by omega) hy h1 hu hvImpl
  have hRootInProof_4 := flatAlgebraMap ι α β γ E.K s (G s) ρ b n w θ u v π h1 argumentInProof_2
  obtain ⟨a₀, ha₀⟩ := h1
  by_cases hoff : aeval x π.off = 0
  · left
    refine exceptionalInProof (hE G E s (G s) ι w (θ ∘ T) π.off F x hG hT.1 finInfLeD hy π.size.2.2.2.2.2.2
      π.ne_zero.2.2.2.2 hx hoff) ?_
    have h2 : s + G s ≤ G^[2] s := hG.add_memInProof (hG.bLePow 1 s) le_rfl
    exact ((hG.powBoundInProof_32 3 h2).trans (hG.powLeSize (by norm_num) le_rfl)).trans (hL.2 s)
  right
  obtain ⟨t, y, hΔ, hMvPolynomialEqZero_3, hnum⟩ := π.gEqInl F x hx hoff
  obtain ⟨i₀, j₀, hptImpl⟩ := π.point
  have hx' : ∀ o, ((Units.mk0 _ hΔ)⁻¹ : Fˣ).1 * (π.num o).eval₂ (aeval (R := ℤ) t).toRingHom y = o.elim 1 x := by
    intro o
    rw [hnum o, Units.val_inv_eq_inv_val, Units.val_mk0, ← mul_assoc, inv_mul_cancel₀ hΔ, one_mul]
  obtain ⟨-, hunit, hlinImpl, -⟩ := hptImpl F t y (Units.mk0 _ hΔ) rfl hMvPolynomialEqZero_3
  simp only [hx', Option.elim, one_mul] at hunit hlinImpl
  have hu0 : x (u i₀) ≠ 0 := fun h => by simp [h] at hunit
  have hv0Impl : x (v j₀) ≠ 0 := fun h => by simp [h] at hunit
  have hθ₀ : x (θ a₀) = 1 := by
    have := hx (X (θ a₀) - 1) (by simp [ha₀])
    simpa [sub_eq_zero] using this
  have hderImpl : π.F.derivative.eval₂ (aeval (R := ℤ) t).toRingHom y ≠ 0 := by
    intro h0
    obtain ⟨a, c, hac⟩ := Ideal.mem_span_pair.1 π.separable
    have := congrArg (Polynomial.eval₂ (aeval (R := ℤ) t).toRingHom y) hac
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_C, hMvPolynomialEqZero_3, h0, mul_zero,
      add_zero] at this
    exact hΔ (by simpa using this.symm)
  have ht0Impl : t ≠ 0 := valueNeZero_81 π hΔ hMvPolynomialEqZero_3 (by rw [hnum none]; simp)
  have hwt : π.wt ≤ G s := by have := π.size.1; omega
  have hNatDegreeIdentity_3 : π.F.natDegree ≤ G s := π.size.2.1.1
  have hm : 0 < s + 1 := Nat.succ_pos s
  have h2 : 1 ≤ 2 ^ G s := Nat.one_le_two_pow
  have hsub : (π.F.natDegree - 1) * π.wt ≤ π.F.natDegree * π.wt := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  have midInProof_2 := hS ι α β γ E.K (G s) ρ b n (s + 1) (s + 2 ^ G s) w θ u v π ⟨a₀, ha₀⟩ hm hRootInProof_4
  have hLogLeZ := hC ι α β γ E.K (G s) ρ n (s + 1)
    (liftCondition_94 (G s) (s + 1) (card γ * card α) + (s + 2 ^ G s + b * (s + 1) + π.F.natDegree * π.wt))
    w θ u v π (Nat.le_add_right _ _)
  have independentInProof_2 := hSB _ 1 (s + 1) _ _ _ hLogLeZ one_pos (by omega) (by omega) (by omega) midInProof_2 s ρ (by omega)
  have hjpImpl : (π.coneImpl (s + 1)).elimAlgebraMap t (fun _ => y) = Sum.elim t fun _ => y := by
    funext l; cases l <;> rfl
  have hrel : ∀ P ∈ (π.coneImpl (s + 1)).I, aeval ((π.coneImpl (s + 1)).elimAlgebraMap t fun _ => y) P = 0 := by
    intro P hP
    obtain ⟨H, rfl⟩ := Ideal.mem_span_singleton'.1 hP
    rw [hjpImpl]
    erw [map_mul, aevalEqEval_23, hMvPolynomialEqZero_3, mul_zero]
  have hAevalDistinct_24 : ∃ c, aeval ((π.coneImpl (s + 1)).elimAlgebraMap t fun _ => y) ((π.coneImpl (s + 1)).Δ c) ≠ 0 := by
    refine ⟨(), ?_⟩
    rw [hjpImpl]
    show aeval _ (rename Sum.inl π.Δ * mvPolynomialInProof_333 (Polynomial.derivative π.F)) ≠ 0
    erw [map_mul, aeval_rename, aevalEqEval_23, Sum.elim_comp_inl]
    exact mul_ne_zero hΔ hderImpl
  have hW : (fun f => aeval ((π.coneImpl (s + 1)).elimAlgebraMap t fun _ => y) ((π.coneImpl (s + 1)).W f)) =
      fun f : γ × α => (aeval t π.Δ * x (v f.1) * (aeval t π.Δ * x (θ f.2))) ^ (s + 1) := by
    funext f
    rw [hjpImpl]
    show aeval _ ((mvPolynomialInProof_333 (π.num (some (v f.1))) * mvPolynomialInProof_333 (π.num (some (θ f.2)))) ^ (s + 1)) = _
    erw [map_pow, map_mul, aevalEqEval_23, aevalEqEval_23, hnum, hnum]
    rfl
  have hB := independentInProof_2 F F hdegImpl t (fun _ => y) hrel hAevalDistinct_24 ht0Impl
  rw [hW] at hB
  simp only [Nat.cast_one, one_mul] at hB
  have hK := hH F ι α β γ (n + 2) ρ (G s) (s + 1) x θ u v t π.ℓ (aeval t π.Δ) (1 / (ρ + 1 : ℝ))
    (G (liftCondition_94 (G s) (s + 1) (card γ * card α) + (s + 2 ^ G s + b * (s + 1) + π.F.natDegree * π.wt) + s + ρ))
    hΔ ⟨a₀, by rw [hθ₀]; exact one_ne_zero⟩ (fun h => hu0 (congrFun h i₀)) (fun h => hv0Impl (congrFun h j₀)) hm
    (by positivity) (le_of_eq (one_div_mul_cancel (by positivity))) (by positivity) π.size.2.2.2.2.1 (fun j => by rw [hlinImpl j]; simp [isHomogeneousEqEval_2]) hB
  have s1 : s ≤ G^[1] s := hG.bLePow 1 s
  have g1 : G s ≤ G^[1] s := le_rfl
  have c1 : 2 ≤ G^[1] s := le_trans (by omega) (hG.addBound_4 s)
  have k2Impl : 1000 ≤ G^[2] s := hG.powBoundInProof_7 s
  have U : ∀ {x i j : ℕ}, x ≤ G^[i] s → i ≤ j → x ≤ G^[j] s := fun h hij => hG.up h hij
  have h11Impl : G (liftCondition_94 (G s) (s + 1) (card γ * card α) + (s + 2 ^ G s + b * (s + 1) + π.F.natDegree * π.wt)
      + s + ρ) ≤ G^[12] s := by
    have e1 : 2 ^ G s ≤ G^[2] s := hG.powLeExp g1
    have e2 : s + 1 ≤ G^[2] s := hG.add_memInProof s1 (le_trans (by norm_num) c1)
    have e3Impl : b * (s + 1) ≤ G^[3] s := hG.mulLeMax (U (le_trans (by omega) s1) (by norm_num)) e2
    have e4 : π.F.natDegree * π.wt ≤ G^[2] s := hG.mulLeMax (hNatDegreeIdentity_3.trans g1) (hwt.trans g1)
    have e5 : s + 2 ^ G s ≤ G^[3] s := hG.add_memInProof (U s1 (by norm_num)) e1
    have e6 : s + 2 ^ G s + b * (s + 1) ≤ G^[4] s := hG.add_memInProof e5 e3Impl
    have hp0 : s + 2 ^ G s + b * (s + 1) + π.F.natDegree * π.wt ≤ G^[5] s := hG.add_memInProof e6 (U e4 (by norm_num))
    have f1 : 3 * G s ≤ G^[3] s := hG.mulLeMax (le_trans (by norm_num) k2Impl) (U g1 (by norm_num))
    have f2 : 3 * G s + 3 ≤ G^[4] s := hG.add_memInProof f1 (U (le_trans (by norm_num) k2Impl) (by norm_num))
    have f3Impl : (3 * G s + 3) ^ 2 ≤ G^[5] s := hG.derivIdealSheafIterate_pow_le f2 (U (le_trans (by norm_num) k2Impl) (by norm_num))
    have f4 : s + 1 + 1 ≤ G^[3] s := hG.add_memInProof e2 (le_trans (by norm_num) k2Impl)
    have f5 : (s + 1 + 1) * (3 * G s + 3) ^ 2 ≤ G^[6] s := hG.mulLeMax (U f4 (by norm_num)) (U f3Impl (by norm_num))
    have pairIdentity_2 : 2 ^ ((s + 1 + 1) * (3 * G s + 3) ^ 2) ≤ G^[7] s := hG.powLeExp f5
    have valueEqZero_24 : card γ * card α ≤ G^[2] s := hG.mulLeMax (le_trans (by omega) s1) (le_trans (by omega) s1)
    have hcone : liftCondition_94 (G s) (s + 1) (card γ * card α) ≤ G^[8] s := hG.add_memInProof (U valueEqZero_24 (by norm_num)) pairIdentity_2
    have hN := hG.add_memInProof hcone (U hp0 (by norm_num))
    have h9Impl := hG.add_memInProof hN (U s1 (by norm_num))
    have h10Impl := hG.add_memInProof h9Impl (U (show ρ ≤ G^[1] s from le_trans (by omega) s1) (by norm_num : 1 ≤ 8 + 1 + 1))
    exact hG.powBoundInProof_4 h10Impl
  generalize G (liftCondition_94 (G s) (s + 1) (card γ * card α) + (s + 2 ^ G s + b * (s + 1) + π.F.natDegree * π.wt)
    + s + ρ) = C0 at hK h11Impl
  have hnatImpl : s * (C0 + 2 * (s * (s * s)) + 2 * (G s + 1)) ≤ G' s := by
    have k1Impl : s * (s * s) ≤ G^[3] s := hG.mulLeMax (U s1 (by norm_num)) (hG.mulLeMax s1 s1)
    have matrixIdentity_41 : 2 * (s * (s * s)) ≤ G^[4] s := hG.mulLeMax (le_trans (by norm_num) (U k2Impl (by norm_num))) k1Impl
    have k3 : 2 * (G s + 1) ≤ G^[3] s :=
      hG.mulLeMax (le_trans (by norm_num) k2Impl) (hG.add_memInProof g1 (le_trans (by norm_num) c1))
    have k4 : C0 + 2 * (s * (s * s)) ≤ G^[13] s := hG.add_memInProof h11Impl (U matrixIdentity_41 (by norm_num))
    have k5 : C0 + 2 * (s * (s * s)) + 2 * (G s + 1) ≤ G^[14] s := hG.add_memInProof k4 (U k3 (by norm_num))
    have k6 := hG.mulLeMax (U s1 (by norm_num)) k5
    exact (k6.trans (hG.powLeSize (by norm_num) le_rfl)).trans (hL.2 s)
  have hcast : ((s + 1 : ℕ) : ℝ) = (s : ℝ) + 1 := by push_cast; ring
  rw [hcast] at hK
  refine hK.trans (add_le_add le_rfl ?_)
  have hcardImpl : card (β × α × α) ≤ s * (s * s) := by
    rw [Fintype.card_prod, Fintype.card_prod]
    exact Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by omega))
  have l1 : Real.log (card (β × α × α)) ≤ ((s * (s * s) : ℕ) : ℝ) :=
    (Real.log_le_self (by positivity)).trans (by exact_mod_cast hcardImpl)
  have l2Impl : Real.log ((G s : ℝ) + 1) ≤ ((G s + 1 : ℕ) : ℝ) :=
    (Real.log_le_self (by positivity)).trans (by push_cast; rfl)
  have analyticAtInProof : 0 ≤ Real.log (card (β × α × α)) := Real.log_natCast_nonneg _
  have expLeNorm : 0 ≤ Real.log ((G s : ℝ) + 1) :=
    Real.log_nonneg (by linarith [(Nat.cast_nonneg (G s) : (0 : ℝ) ≤ G s)])
  calc (finrank ℚ F : ℝ) * ((C0 : ℝ) + 2 * Real.log (card (β × α × α)) + 2 * Real.log ((G s : ℝ) + 1))
      ≤ (s : ℝ) * ((C0 : ℝ) + 2 * ((s * (s * s) : ℕ) : ℝ) + 2 * ((G s + 1 : ℕ) : ℝ)) :=
        mul_le_mul (by exact_mod_cast hdegImpl) (by linarith) (by positivity) (by positivity)
    _ = ((s * (C0 + 2 * (s * (s * s)) + 2 * (G s + 1)) : ℕ) : ℝ) := by push_cast; ring
    _ ≤ G' s := by exact_mod_cast hnatImpl

end LiftCondition_20

end Arithmetic.AbelianHeights.ThetaNullHeight
