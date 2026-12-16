module
public import P.VarietiesOverNumberFields.SpecialisationAtPlaces.LiftCondition
public import P.VarietiesOverNumberFields.RegularFunctions.LocalRing

@[expose] public section

noncomputable section
namespace Arithmetic.CompleteVarieties
open NumberField Arithmetic.V Arithmetic.V.EffectiveForm Variety

namespace TowerConditionArithmeticCondition

theorem exceptionalInProof {e e' : ℕ} {σ R : Type} [CommRing R] {t : σ → R} (h : e ≤ e')
    (ht : Exceptional e t) : Exceptional e' t := by
  obtain ⟨H, hH, ⟨hd, hc⟩, hz⟩ := ht
  exact ⟨H, hH, ⟨hd.trans h, hc.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, hz⟩

theorem mulLePow_3 {G : ℕ → ℕ} (hG : ValuationCondition G) (b : ℕ) : b ≤ G b :=
  (Nat.le_add_right b 2).trans ((Nat.le_self_pow (by omega) (b + 2)).trans (hG.2 b))

theorem eqOrNeInvZeroEq {K F : Type} [Field K] [Field F] (z : PointImpl K F) {y : K} (hy : y ∈ z.A)
    (hy' : y⁻¹ ∈ z.A) (h₀ : y ≠ 0) : z.val y⁻¹ = (z.val y)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  have h : (⟨y⁻¹, hy'⟩ : z.A) * ⟨y, hy⟩ = 1 := Subtype.ext (inv_mul_cancel₀ h₀)
  simp only [PointImpl.val, hy, hy', dite_true]
  rw [← map_mul, h, map_one]

theorem boundBound_4 (hL : NumberFieldPlaceCondition) {F : Type} [Field F] [NumberField F] (w : Place F)
    {a b : ℕ} (h : a ≤ b) : w.bound (factorial a) ≤ w.bound (factorial b) := by
  obtain ⟨c, hc⟩ := Nat.factorial_dvd_factorial h
  have hc₀ : 0 < c :=
    Nat.pos_of_ne_zero fun h₀ => (Nat.factorial_pos b).ne' (by rw [hc, h₀, mul_zero])
  have hN : factorial b = factorial a * ⟨c, hc₀⟩ := PNat.eq hc
  obtain ⟨h₁, h₂, -⟩ := (hL F).2.1 w (factorial a) ⟨c, hc₀⟩
  obtain ⟨h₃, -⟩ := (hL F).2.1 w ⟨c, hc₀⟩ 1
  rw [hN, h₂]
  exact le_mul_of_one_le_right (zero_le_one.trans h₁) h₃

theorem oMembership_46 (hC : ValuationSubringAlgebraMapCondition_7) {k : Type} [Field k] [NumberField k] {V : Variety k}
    {q s : ℕ} (𝒜 : V.Atlas q s) (O : ValuationSubring V.K) (hO : ∀ c : ℚ, (c : V.K) ∈ O) :
    ∃ i, ∀ j, 𝒜.t i j ∈ O := by
  have hk : ∀ c : k, algebraMap k V.K c ∈ O := fun c =>
    ArithmeticCondition_2.fMemO_2 (t := (Empty.elim : Empty → V.K)) ⟨hO, fun j => j.elim⟩
      (Subalgebra.algebraMap_mem _ c)
  obtain ⟨x, hx⟩ := hC k V O hk
  obtain ⟨i, hi⟩ := 𝒜.covers x
  exact ⟨i, fun j => hx _ ((𝒜.coordinates i (𝒜.t i j)).2 (Algebra.subset_adjoin ⟨j, rfl⟩) x hi)⟩

abbrev indepInProof_4 {k : Type} [Field k] [NumberField k] {V : Variety k} {q s : ℕ} (𝒜 : V.Atlas q s) :
    FieldCharZeroCharZeroQuotData where
  K := V.K
  τ := Fin V.dim
  y := 𝒜.τ
  indep := 𝒜.independent

theorem dimBound {k : Type} [Field k] [NumberField k] {V : Variety k} {q s : ℕ} (𝒜 : V.Atlas q s) :
    V.dim ≤ s := by
  simpa using Fintype.card_le_of_injective 𝒜.base (𝒜.independent.injective.of_comp)

end TowerConditionArithmeticCondition

open TowerConditionArithmeticCondition in
theorem hGGHsize : TowerConditionArithmeticCondition := by
  intro hL hC G G' hGG' hS hT hP g k _ _ V q s 𝒜 hsize F _ _ _ P hPU
  obtain ⟨hG, hG'⟩ := hGG'
  have hmono := Function.monotone_iterate_of_id_le (mulLePow_3 hG)
  have h₁ : g ≤ G g := mulLePow_3 hG g
  have h₂ : G g ≤ G (G g) := mulLePow_3 hG _
  have h₃ : G (G g) ≤ G' g := (hmono (by norm_num : 2 ≤ 99) g).trans (hG' g)
  have h₄ : G (G (G g)) ≤ G' g := (hmono (by norm_num : 3 ≤ 99) g).trans (hG' g)
  have hqs : q + s ≤ g := hsize.1
  obtain ⟨z, hzPImpl, hz⟩ := hP k V q s 𝒜 F P (hPU 0)
  have hAlgOfSizeEqBy_12 : 𝒜.CardNatAbsCondition (G (G g)) :=
    ⟨hsize.1.trans (h₁.trans h₂), fun i j => exceptionalInProof (h₁.trans h₂) (hsize.2 i j)⟩
  rcases hz _ hAlgOfSizeEqBy_12 with hex | hgen
  · exact Or.inl (exceptionalInProof h₄ hex)
  refine Or.inr fun w i hbest j => ?_
  have : Nonempty (Fin s) := ⟨j⟩
  choose φ hφ using fun i => Finite.exists_max fun j => w.norm (P.value (𝒜.t i j))
  have hinv : ∀ i, AlgOfSize (G g) 𝒜.τ (𝒜.t i (φ i))⁻¹ := fun i =>
    (hS.1 (indepInProof_4 𝒜) g _ _ (hsize.2 i (φ i)) (hsize.2 i (φ i))).2.2.2.1
  have hcard : Fintype.card (Fin V.dim) ≤ G g := by
    simpa using (dimBound 𝒜).trans (by omega : s ≤ g) |>.trans h₁
  obtain ⟨i₀, hi₀⟩ := hT (indepInProof_4 𝒜) (G g) Empty (Fin (q + 1)) Empty.elim (fun i => (𝒜.t i (φ i))⁻¹)
    ⟨hcard, by simp, fun l => l.elim⟩
    ⟨hcard, by simpa using (by have := j.2; omega : q + 1 ≤ g).trans h₁, hinv⟩
    (fun O hO => by
      obtain ⟨i, hi⟩ := oMembership_46 hC 𝒜 O hO.1
      refine ⟨i, ?_⟩
      have hle : O.valuation (𝒜.t i (φ i)) ≤ 1 := (O.valuation_le_one_iff _).2 (hi _)
      calc (1 : _) = O.valuation (𝒜.t i (φ i) * (𝒜.t i (φ i))⁻¹) := by
            rw [mul_inv_cancel₀ (𝒜.ne_zero i (φ i)), map_one]
        _ = O.valuation (𝒜.t i (φ i)) * O.valuation (𝒜.t i (φ i))⁻¹ := map_mul _ _ _
        _ ≤ 1 * O.valuation (𝒜.t i (φ i))⁻¹ := by gcongr
        _ = _ := one_mul _)
    F z w hgen (fun i => i.elim)
  have hB : 1 ≤ w.bound (factorial (G (G g))) := ((hL F).2.1 w _ 1).1
  have hvalImpl : z.val (𝒜.t i₀ (φ i₀))⁻¹ = (z.val (𝒜.t i₀ (φ i₀)))⁻¹ :=
    eqOrNeInvZeroEq z (hgen _ (exceptionalInProof (h₁.trans h₂) (hsize.2 i₀ (φ i₀))))
      (hgen _ (exceptionalInProof h₂ (hinv i₀))) (𝒜.ne_zero i₀ (φ i₀))
  have hmax : w.norm (P.value (𝒜.t i₀ (φ i₀))) ≤ w.bound (factorial (G (G g))) := by
    obtain ⟨-, hNormIdentity_10, houseNonneg, -⟩ := (hL F).1 w (P.value (𝒜.t i₀ (φ i₀))) 0
    rw [hvalImpl, hzPImpl, hNormIdentity_10] at hi₀
    rcases houseNonneg.eq_or_lt with h0 | hpos
    · rw [← h0]; exact zero_le_one.trans hB
    · rwa [← div_eq_mul_inv, one_le_div hpos] at hi₀
  exact (hbest.2 i₀ (hPU i₀) _ hB (fun j => (hφ i₀ j).trans hmax) j).trans
    (boundBound_4 hL w h₃)

end Arithmetic.CompleteVarieties
