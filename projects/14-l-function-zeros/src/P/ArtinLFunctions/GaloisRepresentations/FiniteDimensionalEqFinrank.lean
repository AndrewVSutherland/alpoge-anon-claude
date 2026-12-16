module

public import P.ArtinLFunctions.GaloisRepresentations.Representation2
public import P.ArtinLFunctions.GaloisRepresentations.ExistsFiniteDimensional
public import P.ArtinLFunctions.GaloisRepresentations.IntertwiningMap
public import P.ArtinLFunctions.GaloisRepresentations.LinHomInvariants
public import P.ArtinLFunctions.GaloisRepresentations.RepresentationIntertwiningMap
public import P.ArtinLFunctions.GaloisRepresentations.FiniteDimensionalRepresentationEq

@[expose] public section

namespace ArtinLSeries.RepresentationInvariantsTheory

noncomputable section

open NumberField IsDedekindDomain

variable {G : Type} [Group G] [Fintype G]

theorem finiteDimensionalRepresentation {W : Type} [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] (τ : Representation ℂ G W) :
    FiniteDimensionalRepresentation_2 (G := G) (fun (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (ρ : Representation ℂ G V) => Module.finrank ℂ (ρ.linHom τ).invariants) := by
  refine ⟨?_, ?_⟩
  · intro V V' _ _ _ _ _ _ ρ ρ' h
    obtain ⟨e⟩ := h
    exact finrankIdentity_32 ρ ρ' τ e
  · intro V V' _ _ _ _ _ _ ρ σ
    exact finrankIdentity_64 ρ σ τ

open Classical in
theorem finiteDimensionalEqFinrank_4 {N : FiniteDimensionalRepresentation G} (hN : FiniteDimensionalRepresentation_2 N) :
    ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℂ W) (_ : FiniteDimensional ℂ W)
      (τ : Representation ℂ G W),
      ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
        (ρ : Representation ℂ G V), N V ρ = Module.finrank ℂ (ρ.linHom τ).invariants := by
  obtain ⟨k, E, _, _, _, σ, hirr, hcov⟩ := existsFiniteDimensional (G := G)
  obtain ⟨a, mvPowerSeriesSlice⟩ : ∃ a : Fin k → ℕ, ∀ j, a j =
      if ∃ i < j, Nonempty ((σ i).Equiv (σ j)) then 0 else N (E j) (σ j) := ⟨_, fun _ => rfl⟩
  refine ⟨∀ j, Fin (a j) → E j, inferInstance, inferInstance, inferInstance,
    representationInProof fun j => representationInProof fun _ : Fin (a j) => σ j, ?_⟩
  intro V _ _ _ ρ
  refine finiteDimensionalRepresentationEq hN (finiteDimensionalRepresentation _) ?_ ρ
  intro U _ _ _ π hπ
  show N U π = Module.finrank ℂ (π.linHom (representationInProof fun j => representationInProof fun _ : Fin (a j) => σ j)).invariants
  simp only [finrankIdentity_68, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  obtain ⟨j₁, hj₁⟩ := hcov U π hπ
  set S : Finset (Fin k) := Finset.univ.filter fun j => Nonempty (π.Equiv (σ j)) with hS
  have hSneImpl : S.Nonempty := ⟨j₁, by simp [S, hj₁]⟩
  obtain ⟨j₀, hPowEqBy_33, hminImpl_2⟩ : ∃ j₀ ∈ S, ∀ j ∈ S, j₀ ≤ j :=
    ⟨S.min' hSneImpl, S.min'_mem hSneImpl, fun j hj => S.min'_le j hj⟩
  have hMulLeAdd : Nonempty (π.Equiv (σ j₀)) := by simpa [S] using hPowEqBy_33
  have hminImpl : ∀ j, Nonempty (π.Equiv (σ j)) → j₀ ≤ j := fun j hj => hminImpl_2 j (by simp [S, hj])
  obtain ⟨f₀⟩ := hMulLeAdd
  have ha₀ : a j₀ = N (E j₀) (σ j₀) := by
    rw [mvPowerSeriesSlice, if_neg]
    rintro ⟨i, hi, ⟨e⟩⟩
    exact absurd (hminImpl i ⟨f₀.trans e.symm⟩) (not_le.mpr hi)
  have ha : ∀ j, j ≠ j₀ → Nonempty (π.Equiv (σ j)) → a j = 0 := by
    intro j hNeInProof hn
    obtain ⟨f⟩ := hn
    have hlt : j₀ < j := lt_of_le_of_ne (hminImpl j ⟨f⟩) (Ne.symm hNeInProof)
    rw [mvPowerSeriesSlice, if_pos ⟨j₀, hlt, ⟨f₀.symm.trans f⟩⟩]
  have key : ∀ j, a j * Module.finrank ℂ (π.linHom (σ j)).invariants =
      if j = j₀ then N (E j₀) (σ j₀) else 0 := by
    intro j
    rw [finrankEqEquiv π (σ j) hπ (hirr j)]
    by_cases hjj : j = j₀
    · subst hjj
      rw [if_pos ⟨f₀⟩, if_pos rfl, ha₀, mul_one]
    · rw [if_neg hjj]
      by_cases hn : Nonempty (π.Equiv (σ j))
      · rw [ha j hjj hn, zero_mul]
      · rw [if_neg hn, mul_zero]
  rw [Finset.sum_congr rfl fun j _ => key j]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  exact hN.1 U (E j₀) π (σ j₀) ⟨f₀⟩

end

end ArtinLSeries.RepresentationInvariantsTheory
