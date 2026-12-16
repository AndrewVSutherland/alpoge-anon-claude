import P.EffectiveAbelianVarieties.ThetaValueHeights.HomComp
import P.EffectiveAbelianVarieties.ThetaValueHeights.ExplicitInequalities

namespace ExplicitAbelianVarieties.ThetaHeights

open ThetaCharacteristics.K SubgroupRingAutMatrixActionData

variable {e C : ℕ → ℕ → ℕ} {d G : ℕ} {Γ : Subgroup (RingAut ℂ)}

private theorem bLePow (j : ℕ) (x : ℕ × ℕ × ℕ) : x.2.2 ≤ ((hcoeffHnorm_2 e C d G)^[j] x).2.2 := by
  induction j generalizing x with
  | zero => exact le_rfl
  | succ j ih => exact le_trans (by simp only [hcoeffHnorm_2]; omega) (ih (hcoeffHnorm_2 e C d G x))

private theorem NumberFieldLogHeightCondition_3.mono {g k} {X : SubgroupRingAutMatrixActionData g k Γ} {D D' H H'} (h : X.NumberFieldLogHeightCondition_3 D H) (hD : D ≤ D') (hH : H ≤ H') :
    X.NumberFieldLogHeightCondition_3 D' H' := by
  obtain ⟨⟨L, _, _, i, y, a, b, c⟩, S, s, t⟩ := h
  exact ⟨⟨L, _, ‹_›, i, y, a, b.trans hD, c.trans hH⟩, S, s, t.trans hH⟩

theorem computableCondition_13 : IndexAddSubgroupCondition → ComputableCondition_5 → EvenLatticeConditionCondition → RealCondition_6 → IndexLatticeConditionCondition → IndexHcoeffHnormCondition := by
  intro rules computableCondition zero restrict low e C elimInProof_3 G Γ X d a η i₀ hd fixed height
  have specCommRingCat_9 := height.1
  suffices key : ∀ j g k (Y : SubgroupRingAutMatrixActionData g k Γ) (φ : Hom Y X) b ν B, g < j → g ≤ G → φ.IsometrySymRealActionData → 0 < ν →
      ν • a - φ.real b ∈ X.addSubgroupInProof_3 → X.AddSubgroupRealCondition a ((hcoeffHnorm_2 e C d G)^[j] (k, ν, B)).2.2 η from
    key _ G 1 X (.idImpl X) a 1 1 G.lt_succ_self le_rfl Hom.reflectsInProof one_pos (by simp [Hom.idImpl])
  intro j
  induction j with
  | zero => exact fun _ _ _ _ _ _ _ h => absurd h (Nat.not_lt_zero _)
  | succ j ih =>
    intro g k Y φ b ν B hj hG hφ measureInProof_22 hb
    have up := bLePow (e := e) (C := C) (d := d) (G := G) j (hcoeffHnorm_2 e C d G (k, ν, B))
    rw [Function.iterate_succ_apply]
    change B + k + ν + ν ^ 2 * rangeFactorial_7 e C d (G + k) ≤ _ at up
    obtain ⟨f₁, h₁⟩ := (rules _ _ _ X a η fixed).2 ν _ measureInProof_22.ne' hb
    obtain ⟨p₁, p₂⟩ := computableCondition _ _ _ X _ _ Y φ b hφ
    have f₂ := p₁.1 f₁
    rcases eq_or_ne g 0 with rfl | g₀
    · exact ⟨ν, measureInProof_22, by omega, .inl (by rwa [Subsingleton.elim b 0, map_zero, sub_zero] at hb)⟩
    by_cases test : Y.LatticeCondition_4 (rangeRangeBound e C d (G + k)) b
    · have one : 1 ≤ ν ^ 2 := Nat.one_le_pow _ _ measureInProof_22
      refine ⟨ν, measureInProof_22, by omega, .inr ⟨g, hG, k, by omega, Y, φ, b, hφ, hb, NumberFieldLogHeightCondition_3.mono
        (low e C elimInProof_3 _ _ _ Y d _ b _ g₀ (by omega) i₀ hd f₂ ((p₂ i₀ f₂ _).1 (h₁ height)) test) (by nlinarith) ?_⟩⟩
      rw [← mul_assoc, mul_comm _ (_ ^ 2)]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast le_add_self.trans up) specCommRingCat_9
    obtain ⟨p, q, hp, hq, x, hx⟩ := zero _ _ _ Y (rangeRangeBound e C d (G + k)) (G + k + rangeRangeBound e C d (G + k)) b (by omega)
      (mul_ne_zero two_ne_zero (Nat.factorial_ne_zero _)) (even_two_mul _) f₂ test
    obtain ⟨g', hg', Y', φ', hφ', range⟩ := restrict _ _ _ Y _ p q (Nat.factorial_ne_zero _) hp hq
    obtain ⟨b', hb'⟩ := range x
    refine ih g' _ Y' (φ.comp φ') b' _ _ (by omega) (by omega) (hφ.comp hφ') (mul_pos measureInProof_22 (Nat.factorial_pos _)) ?_
    have := add_mem (nsmul_mem hb (factorialInProof_11 (G + k + rangeRangeBound e C d (G + k))).factorial) (φ.realMemAddSubgroup hx)
    rw [map_sub, map_nsmul, ← hb', smul_sub, sub_add_sub_cancel, ← mul_smul, mul_comm] at this
    exact this

end ExplicitAbelianVarieties.ThetaHeights
