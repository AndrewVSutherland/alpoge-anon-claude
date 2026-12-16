module
public import P.EffectiveVojtaInequality.WittTaylorExpansion.IsPoint

@[expose] public section

noncomputable section
namespace Arithmetic.V.WittTaylorExpansion
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.V.FinitePlaceCoreTheory
open Arithmetic.WittVectorMethod.Core (ModelInProof)

section degree
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K]

theorem qMemDep {x y : ℝ} {Q : idealMvPowerSeries K dep} (hQ : Q ∈ submoduleDep p dep K 1 x) (h : x ≤ y) : Q ∈ submoduleDep p dep K 1 y :=
  depIffSupport.2 fun b hb => (depIffSupport.1 hQ b hb).trans h

theorem powMemDep_4 {Q : idealMvPowerSeries K dep} {k : ℕ} (hQ : Q ∈ submoduleDep p dep K 1 k) (a : ℕ) :
    Q ^ a ∈ submoduleDep p dep K 1 ((a * k : ℕ) : ℝ) := by
  have h := powMemDep hQ a
  push_cast
  exact h

end degree

theorem keyMvPolynomial_2 {γ Φ B : Type} {s : ℕ} (𝓜 : ModelInProof γ s Φ B) (κ : FrameTopSideSideData Φ B s) {l E p n : ℕ} [Fact p.Prime]
    {c : γ → WittVector p (ResidueGeometry.PrimeFieldClosure p)} {Q : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : Fin s => n}
    {R : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : TowerConstantsImpl Φ s => n} (h : κ.SubfieldWittVectorCondition 𝓜 l E p n c Q R) (a : ℕ) :
    FrameTopSideSideData.SubfieldWittVectorCondition 𝓜 { κ with N := a * κ.N } (a * l) (a * E) p n c (Q ^ a) (R ^ a) := by
  intro S _ _ T Θ v u c' hdl hW hvImpl
  have key := h S T Θ v u hdl hW hvImpl
  have hg : FrameTopSideSideData.mvPolynomialInProof_4 𝓜 { κ with N := a * κ.N } (a * l) (a * E) v u = FrameTopSideSideData.mvPolynomialInProof_4 𝓜 κ l E v u ^ a := by
    show v (𝓜.primrecGtUnpair_2 κ.frame) ^ (a * l) * v κ.top ^ (a * E) * (((u κ.side)⁻¹ ^ (a * κ.N) : (WittVector p S)ˣ) :
        WittVector p S) = (v (𝓜.primrecGtUnpair_2 κ.frame) ^ l * v κ.top ^ E * (((u κ.side)⁻¹ ^ κ.N : (WittVector p S)ˣ) :
        WittVector p S)) ^ a
    rw [mul_pow, mul_pow, ← Units.val_pow_eq_pow_val, ← pow_mul', ← pow_mul', ← pow_mul']
  have hc : ∀ x : WittVector p S, (x ^ a).coeff 0 = x.coeff 0 ^ a := fun x => map_pow WittVector.constantCoeff x a
  have ht : FrameTopSideSideData.towerImpl 𝓜 { κ with N := a * κ.N } v u = FrameTopSideSideData.towerImpl 𝓜 κ v u := rfl
  rw [map_pow, map_pow, key, hg, ht, hc]
  ring

theorem taylorElim_2 : ArithmeticTaylorExpansionCondition_4 := by
  intro taylor elim γ Φ B _ s 𝓜 I hM hC n hn
  obtain ⟨D', hD'⟩ := taylor γ Φ B s 𝓜 I hM hC n (2 * (s + 1) * n) hn
  refine ⟨D', fun k a => ?_⟩
  obtain ⟨e₀, he₀⟩ := elim s n (a * k) hn
  refine ⟨max e₀ (a * k + D'), fun p _ hp c hc Q₀ inrInProof_38 hk => ?_⟩
  obtain ⟨m, J, A, h, hh, hdegImpl, hEqInProof_34, hJA⟩ := he₀ p (lt_of_le_of_lt (le_max_left _ _) hp) (ResidueGeometry.PrimeFieldClosure p)
    (Q₀ ^ a) (pow_ne_zero a inrInProof_38) (powMemDep_4 hk a)
  refine ⟨m, fun i => D p _ (J i) (Q₀ ^ a), A, h, hh, hdegImpl.trans (le_max_left _ _), hEqInProof_34, fun i =>
    ⟨qMemDep (hJA i).2 (by exact_mod_cast le_max_left _ _), ?_⟩⟩
  intro κ l E R₀ hR₀ hF
  obtain ⟨R', hR', hF'⟩ := hD' p c hc { κ with N := a * κ.N } (a * l) (a * E) (a * k) (Q₀ ^ a) (R₀ ^ a)
    (powMemDep_4 hR₀ a) (keyMvPolynomial_2 𝓜 κ hF a) (J i) (hJA i).1
  exact ⟨R', qMemDep hR' (by exact_mod_cast le_max_right _ _), hF'⟩

end Arithmetic.V.WittTaylorExpansion
