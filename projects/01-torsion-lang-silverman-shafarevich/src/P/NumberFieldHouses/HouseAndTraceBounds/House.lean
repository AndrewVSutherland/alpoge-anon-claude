import P.NumberFieldHouses.HouseAndTraceBounds.ArithmeticAllDegreesFormCondition2

noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField Module

variable {F : Type} [Field F] [NumberField F]

private theorem houseIdentity_3 (x : F) : house (-x) = house x := by
  simp only [house, map_neg, norm_neg]

private theorem houseBound_4 (x z : F) : house (x - z) ≤ house x + house z := by
  rw [sub_eq_add_neg, ← houseIdentity_3 z]
  exact house_add_le x (-z)

private theorem arithmeticAllDegreesFormMap : TraceHouseCondition (id : 𝓞 F → 𝓞 F) (0 : F) :=
  fun _ => ⟨0, by simp⟩

private theorem addMulMapAddMap {x z : F} (hx : TraceHouseCondition (id : 𝓞 F → 𝓞 F) x)
    (hz : TraceHouseCondition (id : 𝓞 F → 𝓞 F) z) : TraceHouseCondition (id : 𝓞 F → 𝓞 F) (x + z) := by
  intro i
  obtain ⟨m, hm⟩ := hx i
  obtain ⟨n, hn⟩ := hz i
  exact ⟨m + n, by rw [add_mul, map_add, hm, hn]; push_cast; ring⟩

private theorem subMulMapSubMap {x z : F} (hx : TraceHouseCondition (id : 𝓞 F → 𝓞 F) x)
    (hz : TraceHouseCondition (id : 𝓞 F → 𝓞 F) z) : TraceHouseCondition (id : 𝓞 F → 𝓞 F) (x - z) := by
  intro i
  obtain ⟨m, hm⟩ := hx i
  obtain ⟨n, hn⟩ := hz i
  exact ⟨m - n, by rw [sub_mul, map_sub, hm, hn]; push_cast; ring⟩

private theorem arithmeticAllDegreesFormMap_2 {x : F} (hx : TraceHouseCondition (id : 𝓞 F → 𝓞 F) x) (c : 𝓞 F) :
    TraceHouseCondition (id : 𝓞 F → 𝓞 F) ((c : F) * x) := by
  intro i
  obtain ⟨m, hm⟩ := hx (c * i)
  refine ⟨m, ?_⟩
  rw [← hm]
  simp only [id]
  push_cast
  congr 1
  ring

private def idealInProof_31 (y : F) : Ideal (𝓞 F) where
  carrier := {t | TraceHouseCondition (id : 𝓞 F → 𝓞 F) ((t : F) * y)}
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    push_cast
    rw [add_mul]
    exact addMulMapAddMap ha hb
  zero_mem' := by
    simp only [Set.mem_ofPred_eq]
    push_cast
    rw [zero_mul]
    exact arithmeticAllDegreesFormMap
  smul_mem' := by
    intro c t ht
    simp only [Set.mem_ofPred_eq, smul_eq_mul] at ht ⊢
    push_cast
    rw [mul_assoc]
    exact arithmeticAllDegreesFormMap_2 ht c

theorem houseInProof : ArithmeticAllDegreesFormCondition_75 := by
  intro hlowImpl F _ _ g R ε hR hε hValueNonneg_84
  by_cases hex : ∃ s₀ : 𝓞 F, s₀ ≠ 0 ∧ house (s₀ : F) ≤ R ∧
      ∃ specCommRingCat_9, TraceHouseCondition (id : 𝓞 F → 𝓞 F) specCommRingCat_9 ∧ house ((s₀ : F) * g - specCommRingCat_9) ≤ ε
  · obtain ⟨s₀, hs₀, hHouse_17, specCommRingCat_9, hValueNonneg_4, hHouse_26⟩ := hex
    have hHouse_5 : (s₀ : F) ≠ 0 := by exact_mod_cast hs₀
    refine ⟨specCommRingCat_9 / s₀, idealInProof_31 (specCommRingCat_9 / (s₀ : F)), ?_, fun s => Iff.rfl, ?_⟩
    · intro hbot
      have hmem : s₀ ∈ idealInProof_31 (specCommRingCat_9 / (s₀ : F)) := by
        change TraceHouseCondition (id : 𝓞 F → 𝓞 F) ((s₀ : F) * (specCommRingCat_9 / s₀))
        rwa [mul_div_cancel₀ _ hHouse_5]
      rw [hbot, Ideal.mem_bot] at hmem
      exact hs₀ hmem
    · rintro s hSMemR ⟨η, hη, hAddLeOne⟩
      have hkeyImpl : (s : F) * specCommRingCat_9 = (s₀ : F) * η := by
        by_contra hNeInProof
        have hd : TraceHouseCondition (id : 𝓞 F → 𝓞 F) ((s : F) * specCommRingCat_9 - (s₀ : F) * η) :=
          subMulMapSubMap (arithmeticAllDegreesFormMap_2 hValueNonneg_4 s) (arithmeticAllDegreesFormMap_2 hη s₀)
        have hrw : (s : F) * specCommRingCat_9 - (s₀ : F) * η =
            (s₀ : F) * ((s : F) * g - η) - (s : F) * ((s₀ : F) * g - specCommRingCat_9) := by ring
        have finsuppSingle_53 : house ((s : F) * specCommRingCat_9 - (s₀ : F) * η) ≤ 2 * R * ε := by
          rw [hrw]
          calc _ ≤ house ((s₀ : F) * ((s : F) * g - η)) +
                house ((s : F) * ((s₀ : F) * g - specCommRingCat_9)) := houseBound_4 _ _
            _ ≤ house (s₀ : F) * house ((s : F) * g - η) +
                house (s : F) * house ((s₀ : F) * g - specCommRingCat_9) :=
                add_le_add (house_mul_le _ _) (house_mul_le _ _)
            _ ≤ R * ε + R * ε :=
                add_le_add (mul_le_mul hHouse_17 hAddLeOne (house_nonneg _) hR)
                  (mul_le_mul hSMemR hHouse_26 (house_nonneg _) hR)
            _ = 2 * R * ε := by ring
        have hbig := hlowImpl F _ hd (sub_ne_zero.mpr hNeInProof)
        nlinarith [mul_nonneg hR hε]
      have hsy : (s : F) * (specCommRingCat_9 / s₀) = η := by
        rw [mul_div_assoc', hkeyImpl, mul_div_cancel_left₀ _ hHouse_5]
      refine ⟨?_, ?_⟩
      · change TraceHouseCondition (id : 𝓞 F → 𝓞 F) ((s : F) * (specCommRingCat_9 / s₀))
        rw [hsy]
        exact hη
      · rw [mul_sub, hsy]
        exact hAddLeOne
  · refine ⟨0, ⊤, top_ne_bot, fun s => ?_, ?_⟩
    · simp only [Submodule.mem_top, mul_zero, true_iff]
      exact arithmeticAllDegreesFormMap
    · rintro s hSMemR ⟨η, hη, hAddLeOne⟩
      have hs : s = 0 := by
        by_contra hs
        exact hex ⟨s, hs, hSMemR, η, hη, hAddLeOne⟩
      subst hs
      refine ⟨Submodule.mem_top, ?_⟩
      simp [house, hε]

end Arithmetic.AllDegreesForm
