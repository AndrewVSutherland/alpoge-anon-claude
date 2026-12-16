module
public import P.BombieriLangHeights.HeightTransferSites.SubringIsNoetherianRingCondition
public import P.BombieriLangHeights.HeightTransferSites.HaveIFree
public import P.BombieriLangHeights.HeightTransferSites.Submonoid
public import P.BombieriLangHeights.HeightTransferSites.IsLocalRingEssFiniteType
public import P.BombieriLangHeights.HeightTransferSites.HaveIIsFractionRing

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights.Neron.NumberFieldSubalgebraCondition_6

open NumberField Module KaehlerDifferential

variable {L K : Type} [Field L] [Field K] [Algebra L K] {g : ℕ}

theorem exteriorPowerIdentity_11 (O : Subring K) (t : Fin g → K) (v : Fin g → Ω[K⁄L])
    (hvImpl : ∀ i, ∃ c : Fin g → K, (∀ j, c j ∈ O) ∧ v i = ∑ j, c j • D L K (t j)) :
    ∃ h ∈ O, exteriorPower.ιMulti K g v = h • exteriorPower.ιMulti K g (fun i => D L K (t i)) := by
  choose c hOneBound_27 hc using hvImpl
  set η := exteriorPower.ιMulti K g (fun i => D L K (t i))
  have hvc : v = fun i => ∑ j, c i j • D L K (t j) := funext hc
  have hs : exteriorPower.ιMulti K g (fun i => ∑ j, c i j • D L K (t j)) =
      ∑ r : Fin g → Fin g, exteriorPower.ιMulti K g (fun i => c i (r i) • D L K (t (r i))) :=
    (exteriorPower.ιMulti K g).toMultilinearMap.map_sum (fun i j => c i j • D L K (t j))
  rw [hvc, hs]
  refine Finset.sum_induction _ (fun x => ∃ h ∈ O, x = h • η) ?_ ⟨0, O.zero_mem, by simp⟩ ?_
  · rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a + b, O.add_mem ha hb, by rw [add_smul]⟩
  · intro σ _
    have hsmImpl : exteriorPower.ιMulti K g (fun i => c i (σ i) • D L K (t (σ i))) =
        (∏ i, c i (σ i)) • exteriorPower.ιMulti K g (fun i => D L K (t (σ i))) :=
      (exteriorPower.ιMulti K g).toMultilinearMap.map_smul_univ (fun i => c i (σ i)) (fun i => D L K (t (σ i)))
    rw [hsmImpl]
    have hprodImpl : ∏ i, c i (σ i) ∈ O := O.prod_mem fun i _ => hOneBound_27 i (σ i)
    by_cases hσ : Function.Injective σ
    · let e : Equiv.Perm (Fin g) := Equiv.ofBijective σ (Finite.injective_iff_bijective.1 hσ)
      have permInProof_11 := (exteriorPower.ιMulti K g).map_perm (fun i => D L K (t i)) e
      have he : (fun i => D L K (t (σ i))) = (fun i => D L K (t i)) ∘ e := rfl
      refine ⟨(∏ i, c i (σ i)) * ((Equiv.Perm.sign e : ℤ) : K), O.mul_mem hprodImpl (intCast_mem O _), ?_⟩
      rw [he, permInProof_11, mul_smul, Units.smul_def, Int.cast_smul_eq_zsmul K]
    · refine ⟨0, O.zero_mem, ?_⟩
      rw [(exteriorPower.ιMulti K g).map_eq_zero_of_not_injective _ (fun h => hσ fun a b hab =>
        h (congrArg (fun k => D L K (t k)) hab)), smul_zero, zero_smul]

theorem sumIdentity_549 (O : Subring K) (B : Set K) (hBSubsetO : B ⊆ O) (hO : ArithmeticAbelianHeightsCondition_340 B O) (t : Fin g → K)
    (ht : ∀ b ∈ B, ∃ c : Fin g → K, (∀ i, c i ∈ B) ∧ D L K b = ∑ i, c i • D L K (t i)) (y : K) (hy : y ∈ O) :
    ∃ c : Fin g → K, (∀ j, c j ∈ O) ∧ D L K y = ∑ j, c j • D L K (t j) := by
  obtain ⟨b, hb, s, hs, hs0, hSMemO, rfl⟩ := hO y hy
  obtain ⟨cbImpl, hcb, hDb⟩ := ht b hb
  obtain ⟨cs, hcs, hDs⟩ := ht s hs
  have hinv : D L K s⁻¹ = -(s⁻¹ * s⁻¹) • D L K s := by
    have h1 : D L K (s * s⁻¹) = 0 := by rw [mul_inv_cancel₀ hs0, Derivation.map_one_eq_zero]
    rw [Derivation.leibniz] at h1
    have h2 : s • D L K s⁻¹ = -(s⁻¹ • D L K s) := eq_neg_of_add_eq_zero_left h1
    calc D L K s⁻¹ = s⁻¹ • (s • D L K s⁻¹) := by rw [smul_smul, inv_mul_cancel₀ hs0, one_smul]
      _ = _ := by rw [h2, smul_neg, smul_smul, neg_smul]
  refine ⟨fun j => s⁻¹ * cbImpl j + b * (-(s⁻¹ * s⁻¹)) * cs j, fun j => ?_, ?_⟩
  · exact O.add_mem (O.mul_mem hSMemO (hBSubsetO (hcb j)))
      (O.mul_mem (O.mul_mem (hBSubsetO hb) (O.neg_mem (O.mul_mem hSMemO hSMemO))) (hBSubsetO (hcs j)))
  · rw [Derivation.leibniz, hinv, hDb, hDs, smul_smul]
    simp only [Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [smul_smul, ← add_smul]
    congr 1
    ring

theorem exteriorPowerIdentity_7 (O : Subring K) (B : Set K) (hBSubsetO : B ⊆ O) (hO : ArithmeticAbelianHeightsCondition_340 B O) (t : Fin g → K)
    (ht : ∀ b ∈ B, ∃ c : Fin g → K, (∀ i, c i ∈ B) ∧ D L K b = ∑ i, c i • D L K (t i))
    (ω : ⋀[K]^g Ω[K⁄L]) (hω : RegularOn L (O : Set K) ω) :
    ∃ h ∈ O, ω = h • exteriorPower.ιMulti K g (fun i => D L K (t i)) := by
  obtain ⟨n, a, f, hmem, rfl⟩ := hω
  refine Finset.sum_induction _ (fun x => ∃ h ∈ O, x = h • exteriorPower.ιMulti K g (fun i => D L K (t i))) ?_
    ⟨0, O.zero_mem, by simp⟩ ?_
  · rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a + b, O.add_mem ha hb, by rw [add_smul]⟩
  · intro j _
    obtain ⟨h, hh, he⟩ := exteriorPowerIdentity_11 O t _ fun i =>
      sumIdentity_549 O B hBSubsetO hO t ht (f j i) ((hmem j).2 i)
    exact ⟨a j * h, O.mul_mem (hmem j).1 hh, by rw [he, mul_smul]⟩

theorem placeSubalgebra (hD : NumberFieldSubalgebraCondition_15) (hF : NumberFieldSubalgebraCondition_17) (hN : NumberFieldSubalgebraCondition_12)
    (hK : SubringIsNoetherianRingCondition) : NumberFieldSubalgebraCondition_6 := by
  intro L K _ _ _ _ g B ω hg hB hreg
  obtain ⟨t, htBImpl, ht⟩ := hD L K g B hg hB
  have place : ∀ O : Subalgebra (𝓞 L) K, B ≤ O → (∀ y : K, y ∈ O ∨ y⁻¹ ∈ O) → ArithmeticAbelianHeightsCondition_340 (B : Set K) O →
      ∃ h ∈ O, ω = h • exteriorPower.ιMulti K g (fun i => D L K (t i)) := by
    intro O hBSubsetO hvImpl hfr
    obtain ⟨h1, h2⟩ := hF L K B O hB hBSubsetO hfr
    exact exteriorPowerIdentity_7 O.toSubring B hBSubsetO hfr t ht ω (hreg O ⟨hvImpl, h1, h2⟩ hBSubsetO)
  have hValuationIdentity := hB.2.1
  have htop : ArithmeticAbelianHeightsCondition_340 (B : Set K) (⊤ : Subalgebra (𝓞 L) K) := by
    intro y _
    obtain ⟨a, s, hs, rfl⟩ := IsFractionRing.div_surjective (A := B) y
    refine ⟨a, a.2, s, s.2, ?_, Algebra.mem_top, div_eq_mul_inv _ _⟩
    exact fun h0 => nonZeroDivisors.ne_zero hs (Subtype.ext h0)
  obtain ⟨h₀, -, hSubalgebraIdentity_6⟩ := place ⊤ le_top (fun _ => Or.inl (Algebra.mem_top)) htop
  by_cases hη : exteriorPower.ιMulti K g (fun i => D L K (t i)) = 0
  · refine ⟨0, Fin.elim0, fun j => Fin.elim0 j, fun j => Fin.elim0 j, ?_⟩
    rw [hSubalgebraIdentity_6, hη, smul_zero]
    simp
  · have hB₀ : h₀ ∈ B := by
      by_contra hx
      obtain ⟨hNoethImpl, hInt⟩ := hN L K B hB
      obtain ⟨O, hBSubsetO, hvImpl, hfr, hxO⟩ := hK K B.toSubring hNoethImpl hInt hValuationIdentity h₀ hx
      let O' : Subalgebra (𝓞 L) K := { O with algebraMap_mem' := fun r => hBSubsetO (B.algebraMap_mem r) }
      obtain ⟨h, hh, hω⟩ := place O' (fun x hx => hBSubsetO hx) hvImpl hfr
      have : h₀ = h := smul_left_injective K hη (hSubalgebraIdentity_6.symm.trans hω)
      exact hxO (by rw [this]; exact hh)
    refine ⟨1, fun _ => h₀, fun _ => t, fun _ => ⟨hB₀, htBImpl⟩, ?_⟩
    rw [Fin.sum_univ_one]
    exact hSubalgebraIdentity_6

end Arithmetic.AbelianHeights.Neron.NumberFieldSubalgebraCondition_6

namespace Arithmetic.AbelianHeights.Neron

public theorem placeSubalgebraHaveIFree : NumberFieldSubalgebraCondition_6 :=
  NumberFieldSubalgebraCondition_6.placeSubalgebra NumberFieldSubalgebraCondition_6.haveIFree NumberFieldSubalgebraCondition_6.letISubalgebra
    NumberFieldSubalgebraCondition_6.isLocalRingEssFiniteType NumberFieldSubalgebraCondition_6.haveIIsFractionRing

end Arithmetic.AbelianHeights.Neron
