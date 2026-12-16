import P.PointedCurveHeights.FamilyHeightBounds.RestrictAtlas

namespace Arithmetic.SmoothCurve.FamilyHeightBounds
open CategoryTheory AlgebraicGeometry Module NumberField Height Filter NodalFamilyLemmas NodalFamily

namespace SrcTgtCoreConditionToRData
variable {X : Scheme.{0}} [IsIntegral X] {L : Type} [Field L] {p : Spec (.of L) ⟶ X} {f g : X.functionField} {a b : L}

theorem zIdentity_11 (hV : DerivationValuationCondition) (h : Value p f a) (h' : Value p f b) : a = b := by
  obtain ⟨ψ, hψ, -⟩ := (hV X L p).1
  obtain ⟨_, rfl⟩ := (hψ f a).1 h
  obtain ⟨_, rfl⟩ := (hψ f b).1 h'
  rfl

theorem iffBasicOpen (hV : DerivationValuationCondition) (h : Value p f a) : a ≠ 0 ↔ IsUnitAt (comapAlgebraMap p) f := by
  obtain ⟨ψ, hψ, h2⟩ := (hV X L p).1
  obtain ⟨_, rfl⟩ := (hψ f a).1 h
  exact h2 _

theorem existsBasicOpen (h : f ∈ localRing (comapAlgebraMap p)) : ∃ a, Value p f a :=
  let ⟨u, hu⟩ := h
  ⟨_, u, hu, rfl⟩

theorem mulDistinct (h : Value p f a) (h' : Value p g b) : Value p (f * g) (a * b) := by
  obtain ⟨u, rfl, rfl⟩ := h
  obtain ⟨v, rfl, rfl⟩ := h'
  exact ⟨u * v, map_mul _ _ _, map_mul _ _ _⟩

theorem valueIdentity_5 (h : Value p f a) (n : ℕ) : Value p (f ^ n) (a ^ n) := by
  obtain ⟨u, rfl, rfl⟩ := h
  exact ⟨u ^ n, map_pow _ _ _, map_pow _ _ _⟩

end SrcTgtCoreConditionToRData
open SrcTgtCoreConditionToRData

theorem existsEqAddOneHform : OpensConditionArithmeticCondition_4 := by
  intro hK Φ P U a m hm hUBound_4 hu N
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one.2 hm
  obtain ⟨d, hd⟩ := hK.restrictInProof_9 _ _ P.δ P.functionFieldInProof_3 a
  refine ⟨d + 1, N, fun E _ _ φ τ κ H hH hform _ => ?_⟩
  by_cases hU : comapAlgebraMap φ.q ∈ U
  swap
  · exact ⟨∅, by simp, by simp, fun β η η' _ hb _ => absurd hb.1 hU⟩
  obtain ⟨t, ρ, hres⟩ := (hK.restrictInProof_18 Φ E φ P.tocardCharZero).1 (hUBound_4 hU)
  obtain ⟨hgen, -⟩ := (hK.restrictInProof_18 Φ E φ P.tocardCharZero).2 t ρ hres
  have hV := hK.restrictInProof
  have maxInProof_112 := P.unit _ (hUBound_4 hU)
  obtain ⟨he, hc⟩ := div_ne_zero_iff.1 maxInProof_112.1
  obtain ⟨ε, hε⟩ := existsBasicOpen maxInProof_112.2.1
  have hε0 := (iffBasicOpen hV hε).2 maxInProof_112
  have hδ := (iffBasicOpen hV (hres.2.2 (P.δ a))).2 (hu _ hU)
  have hκ : κ ≠ 0 := fun h => hform.1 (by rw [h, zero_smul])
  have hvalImpl := mulDistinct (hres.2.2 (P.δ a)) hε
  refine ⟨{(ρ a, ρ (P.δ a) * ε * κ, 1)}, by simp, fun z hz => ?_,
    fun β η η' hβ hb hη => ⟨_, Finset.mem_singleton_self _, Or.inr ?_⟩⟩
  · obtain rfl := Finset.mem_singleton.1 hz
    refine ⟨?_, mul_ne_zero (mul_ne_zero hδ hε0) hκ, (hd E _ t ρ hgen hδ).2.trans d.le_succ, one_ne_zero, by simpa⟩
    refine (hform.2 _ _ _ _ ?_ (hres.2.2 a) hvalImpl).trans (smul_smul _ _ _)
    rw [SubgroupEquivBoxPminData, mul_assoc, div_mul_cancel₀ _ hc]
    exact P.slope a
  · obtain ⟨u, hu1, hu2⟩ := hb.2 _ (Set.mem_insert _ _)
    obtain rfl := zIdentity_11 hV (hres.2.2 a) hu2
    obtain ⟨w, hw1, hw2Impl⟩ := hb.2 _ (Set.mem_insert_of_mem _ rfl)
    have h1 : w * (ρ (P.δ a) * ε) ^ (m + 1) = η' * ρ a ^ m := by
      refine zIdentity_11 hV (mulDistinct hw2Impl (valueIdentity_5 hvalImpl _)) ?_
      convert mulDistinct hη (valueIdentity_5 hu2 m) using 1
      have := (hu _ hU).1
      rw [Nat.add_sub_cancel, mul_pow, mul_pow, div_pow]
      field_simp
    have h2 : η' * κ ^ (m + 1) * (ρ a / (ρ (P.δ a) * ε * κ)) ^ (m + 1) = w * ρ a := by
      rw [div_pow, mul_pow _ κ, ← mul_div_assoc,
        div_eq_iff (mul_ne_zero (pow_ne_zero _ (mul_ne_zero hδ hε0)) (pow_ne_zero _ hκ))]
      linear_combination (-κ ^ (m + 1) * ρ a) * h1
    dsimp only
    rw [h2]
    refine ⟨hβ.mono _ _ hu1, hβ.mul _ _ _ hw1 _ hu1, hβ.mono _ _ ?_⟩
    by_cases h0 : ρ a = 0
    · rwa [h0, div_zero, ← h0]
    · rwa [mul_div_cancel_right₀ _ h0]

end Arithmetic.SmoothCurve.FamilyHeightBounds
