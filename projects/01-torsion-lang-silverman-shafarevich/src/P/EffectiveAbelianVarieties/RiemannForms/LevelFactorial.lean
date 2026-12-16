import P.EffectiveAbelianVarieties.RiemannForms.FactorOdd
import P.EffectiveAbelianVarieties.TraceHeightBounds.NumberFieldMatrix
import P.EffectiveAbelianVarieties.RiemannForms.ComputableSum

namespace ExplicitAbelianVarieties

open Matrix NumberField Module BotLtDvdMulTheory AlgebraicNumberSetting ThetaConstants ThetaConstants.repEqZero subgroupInProof_3

theorem leRfl_8 {g : ℕ} (Ω : Matrix (Fin g) (Fin g) ℂ) : MatrixCondition_14 Ω Ω 1 :=
  ⟨1, le_rfl, fun _ => 1, fun _ => 1, fun _ => by simp, by simp⟩

theorem levelFactorial (h : ComputableCondition_36) : ComputableAddSubgroupCondition_4 := fun b => by
  classical
  obtain ⟨H, _, hH, -, h⟩ := h b
  obtain ⟨Q, hQ, q⟩ := logHeightBound_5
  obtain ⟨M, M₀, h8Impl, level⟩ : ∃ M ≠ 0, 8 ∣ M ∧ ∀ g ≤ b, factorialInProof_6 g ∣ M :=
    ⟨8 * ∏ g ∈ Finset.Iic b, factorialInProof_6 g, by unfold factorialInProof_6; positivity, dvd_mul_right _ _,
      fun g l => (Finset.dvd_prod_of_mem _ (Finset.mem_Iic.2 l)).mul_left _⟩
  obtain ⟨W, hW, w⟩ : ∃ W : ℕ → ℕ, Computable W ∧ ∀ H, W H =
      ((flatMapComputableGt ((H * H) ^ H * 2 ^ H * H ^ H) (H + 1)).map List.length).sum :=
    ⟨_, AlgebraicNumberSetting.affineHeightIdeal.computableGtSum (AlgebraicNumberSetting.affineHeightIdeal.map computableGtPow_2 (AlgebraicNumberSetting.affineHeightIdeal.computableGt_3 .snd)), fun _ => rfl⟩
  have := computableInProof_2
  obtain ⟨Y, hY, y⟩ : ∃ Y : ℕ → ℕ, Computable Y ∧
      ∀ n, factorialTowerConst (b + M + (H n).factorial) + H n + (b + b + 1 + M) = Y n := ⟨_, by fun_prop, fun _ => rfl⟩
  refine ⟨fun n => (W (3 ^ (Q (Y n) + Y n)) + 1) ^ (M ^ b * M ^ b * (M ^ b * M ^ b)) * 2 ^ (H n).factorial ^ (b + b),
    by fun_prop, fun n => ?_⟩
  have k₀ := (H n).factorial_ne_zero
  choose S c m using fun g l => existsMatrixCard M₀ h8Impl (level g l) (3 ^ (Q (Y n) + Y n))
  choose T c' m' using fun g => sMembership_24 (g := g) k₀
  refine ⟨fun g => if l : g ≤ b then (S g l).biUnion (T g) else ∅, fun g => ?_,
    fun K _ A σ U t u hb hA hK good x => ?_⟩
  · beta_reduce
    split_ifs with l
    · have := M₀.bot_lt
      have := k₀.bot_lt
      refine (Finset.card_biUnion_le_card_mul _ _ _ fun Ω _ => c' g Ω).trans (Nat.mul_le_mul ((w _ ▸ c g l).trans
        ((Nat.pow_le_pow_left (Nat.le_succ _) _).trans (Nat.pow_le_pow_right (Nat.succ_pos _) ?_)))
        (Nat.pow_le_pow_right two_pos ?_)) <;> gcongr <;> assumption
    · exact Nat.zero_le _
  obtain ⟨Ω, N, mvPowerSeriesPderiv, hN, ker, exp, low, -⟩ := h n K A σ U t u hb hA hK good x
  obtain ⟨P, out, -⟩ := unionEqNumberField K n
  obtain ⟨_, ε, _, _, X, ρ, B, rfl, -, r⟩ := inlInrDet (A := comapIffValuation A) (g := GaloisIsCommMonObjOfIsProperOfTheory.dim A) (u := u) rfl
    ⟨x.1, x.2, x.3, x.4⟩ mvPowerSeriesPderiv hN k₀ (fun z o => (ker z o).imp fun _ => Eq.symm)
    fun m => (u.map_nsmul _ _).symm.trans (exp _ ⟨m, rfl⟩)
  obtain ⟨L, _, z, eq, deg, -⟩ := liftNumberField (n := b + M + (H n).factorial) (hb.trans (by omega))
    (by omega) M₀ (by omega) h8Impl (fun w hw γ i => i.elim fun E _ => good w E (out w hw E) γ i) (B.detNeAlgebraMap k₀ r)
    (by omega) k₀ le_add_self fun _ => B.natDegreeEqQ k₀ r
  rw [← eq] at ker exp low
  replace deg : finrank ℚ L ≤ Y n := y n ▸ le_add_right (le_add_right (le_add_right deg))
  obtain ⟨Ω, mem, φ, hφ⟩ := m _ hA L z ((le_add_left deg).trans (Nat.lt_pow_self (by decide)).le)
    (mulHeightLePow ((q _ _ 1 M (Y n) L z _ (y n ▸ le_add_left (by omega)) one_ne_zero M₀ deg z.pNeEval
      (low.mono (y n ▸ le_add_right le_add_self)) (leRfl_8 _)).trans (Nat.cast_le.2 le_self_add)))
  let ψ := φ.symm.trans (N.toLinearEquiv' (N.invertibleOfIsUnitDet hN.isUnit))
  simp only [hA, dite_true]
  refine ⟨u.ker.comap ψ.toLinearMap.toAddMonoidHom, Finset.mem_biUnion.2 ⟨Ω, mem, m' _ _ _ (fun v o => ?_)
    fun v o => ?_⟩, ψ.symm, fun v => iff_of_eq (congrArg (· ∈ u.ker) (ψ.apply_symm_apply v))⟩
  · exact φ.apply_symm_apply v ▸ (hφ _).2 (ker _ o)
  · rw [AddSubgroup.mem_comap, map_nsmul]
    exact exp _ ((hφ _).1 ((φ.apply_symm_apply v).symm ▸ o))

end ExplicitAbelianVarieties
