module
public import P.VarietiesOverNumberFields.PlacesAndVarieties.Dominates
public import P.VarietiesOverNumberFields.RegularFunctions.LocalRing

@[expose] public section

noncomputable section
namespace Arithmetic.CompleteVarieties
open AlgebraicGeometry Module IsLocalRing Arithmetic.V.SchemeSetting Variety

namespace ArithmeticCondition_233

private theorem algebraMapMemSubring_3 {k K : Type} [Field k] [NumberField k] [Field K] [Algebra k K]
    (O : ValuationSubring K) (hO : ∀ q : ℚ, (q : K) ∈ O) (c : k) : algebraMap k K c ∈ O := by
  have hc : IsAlgebraic ℤ c :=
    (IsFractionRing.isAlgebraic_iff ℤ ℚ k).mpr (Algebra.IsIntegral.isIntegral c).isAlgebraic
  obtain ⟨y, hy, hyc⟩ := hc.exists_integral_multiple
  have hvImpl : O.valuation.Integers O :=
    { hom_inj := Subtype.coe_injective
      map_le_one := O.valuation_le_one
      exists_of_le_one := fun {x} h => ⟨⟨x, (O.valuation_le_one_iff x).mp h⟩, rfl⟩ }
  have h1 : IsIntegral O (algebraMap k K (y • c)) :=
    (hyc.map (IsScalarTower.toAlgHom ℤ k K)).tower_top
  have h2 : algebraMap k K (y • c) ∈ O :=
    (O.valuation_le_one_iff _).mp (hvImpl.isIntegral_iff_v_le_one.mp h1)
  have h3 : (((y : ℚ)⁻¹ : ℚ) : K) ∈ O := hO _
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have hy' : (y : K) ≠ 0 := Int.cast_ne_zero.mpr hy
  have : algebraMap k K c = (((y : ℚ)⁻¹ : ℚ) : K) * algebraMap k K (y • c) := by
    rw [zsmul_eq_mul, map_mul, map_intCast, ← mul_assoc]
    push_cast
    rw [inv_mul_cancel₀ hy', one_mul]
  rw [this]
  exact mul_mem h3 h2

private theorem algebraMapMemO_2 {k K : Type} [Field k] [Field K] [Algebra k K] (O : ValuationSubring K)
    {s : ℕ} (t : Fin s → K) (hk : ∀ c : k, algebraMap k K c ∈ O) (ht : ∀ j, t j ∈ O) {f : K}
    (hf : f ∈ Algebra.adjoin k (Set.range t)) : f ∈ O := by
  induction hf using Algebra.adjoin_induction with
  | mem x hx => obtain ⟨j, rfl⟩ := hx; exact ht j
  | algebraMap c => exact hk c
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

end ArithmeticCondition_233

open ArithmeticCondition_233 in
theorem regAt_5 : ArithmeticCondition_233 := by
  intro existsOfLeOne hx'UInProof hx'UInProof_3 k _ _ V U s t K ω κ O hU ht hK hκ hO
  obtain ⟨x, hxU, -, O', hDomRestrict, hdom⟩ := existsOfLeOne k V U O hU fun f hf =>
    algebraMapMemO_2 O t (algebraMapMemSubring_3 O hO.1) hO.2 ((ht f).mp hf)
  obtain ⟨I, -, hI⟩ := hx'UInProof k V U s t x ht hxU
  have hRegAtEqSubsetAdjoin : ∀ j, RegAt x (t j) := fun j =>
    (ht (t j)).mpr (Algebra.subset_adjoin ⟨j, rfl⟩) x hxU
  choose y hy using fun l => hRegAtEqSubsetAdjoin (I l)
  have hform : PresheafStalkCondition_2 x (κ⁻¹ • ω) := by
    rw [hK.2]
    have h := (hκ x hxU).2.2
    rwa [inv_div, div_eq_mul_inv, mul_comm] at h
  obtain ⟨T, c, z, hc, hz, hω⟩ := hform
  choose c' hc' using hc
  choose z' hz' using hz
  obtain ⟨σ, hσ⟩ := hx'UInProof_3 k V.K (V.X.presheaf.stalk x) V.dim y (fun a => by
      obtain ⟨e, he, hD⟩ := hI (algebraMap _ V.K a) ⟨a, rfl⟩
      choose e' heImpl using he
      exact ⟨e', by simp only [heImpl, hy, hD]⟩) T c' z'
  refine ⟨I, algebraMap _ V.K σ, hDomRestrict (hdom.1 σ), ?_⟩
  rw [hω]
  simpa only [dimInProof_4, hc', hz', hy, Function.comp_def] using hσ

end Arithmetic.CompleteVarieties
