module
public import P.VarietiesOverNumberFields.SpecialisationAtPlaces.LiftCondition
public import P.VarietiesOverNumberFields.SpecialisationAtPlaces.MulIdentity
public import P.VarietiesOverNumberFields.SpecialisationAtPlaces.AlgOfSize2
public import P.VarietiesOverNumberFields.SpecialisationAtPlaces.AlgOfSizeFoldr

@[expose] public section

noncomputable section
namespace Arithmetic.CompleteVarieties
open Arithmetic.V.EffectiveForm Arithmetic.CompleteVarieties.LiftCondition_21 Variety

section Bounds
variable {G : ℕ → ℕ}

private theorem bStrictBound (hG : ValuationCondition G) (b : ℕ) : b < G b := by
  have := (Nat.le_self_pow (by omega : b + 2 ≠ 0) (b + 2)).trans (hG.2 b)
  omega

private theorem addLePow_195 (hG : ValuationCondition G) (i b : ℕ) : b + i ≤ G^[i] b := by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    have := bStrictBound hG (G^[i] b)
    omega

private theorem powBoundInProof_132 (hG : ValuationCondition G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') :
    G^[i] b ≤ G^[j] b' := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [Function.iterate_add_apply]
  exact hG.1.iterate i (hb.trans ((Nat.le_add_right _ _).trans (addLePow_195 hG m b')))

end Bounds

private theorem algOfSize_4 {τ R : Type} [CommRing R] {g g' : ℕ} {y : τ → R} {x : R}
    (hx : AlgOfSize g y x) (h : g ≤ g') : AlgOfSize g' y x := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, ⟨hb.1.trans h, hb.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, hz⟩

theorem liftCondition_112 : LiftCondition_21 := by
  intro hDF hMulDistinct_2 hFE G G' hJImpl hL g k _ _ V q s 𝒜 aevalEqPolynomial K D φ κ h i hsize hderImpl hU hK hκ hD hh O hO
  have hG : ValuationCondition G := hJImpl.1
  obtain ⟨I, d, u, hd, ⟨c, hOneBound_27, hc⟩, hu, hvImpl⟩ :=
    hDF k V (𝒜.U i) s (𝒜.t i) K D (φ • dimInProof_4 𝒜.τ) κ h O hU (𝒜.coordinates i) hK hκ hD hh.1 hO
  let y : Fin V.dim → V.K := 𝒜.t i ∘ I
  let d' : Fin V.dim → Derivation ℚ V.K V.K := fun l => (d l).restrictScalars ℚ
  have hd' : ∀ a l, d' l (y a) = if a = l then 1 else 0 := hd
  have hform : κ⁻¹ * φ = c * arithmeticEqMvPolynomial (fun j => aevalEqPolynomial j) y :=
    mulIdentity_316 hFE (hMulDistinct_2 k V) aevalEqPolynomial hderImpl hc
  have hValueNonneg_22 : κ ≠ 0 := by
    obtain ⟨x, hx⟩ := hU
    exact (div_ne_zero_iff.1 (hκ x hx).1).1
  have hConstantCoeffEqZero : φ ≠ 0 := fun h0 => hK.1 (by rw [h0, zero_smul])
  have hcJ : c * arithmeticEqMvPolynomial (fun j => aevalEqPolynomial j) y ≠ 0 := hform ▸ mul_ne_zero (inv_ne_zero hValueNonneg_22) hConstantCoeffEqZero
  have hc0 : c ≠ 0 := left_ne_zero_of_mul hcJ
  have hJ0Impl : arithmeticEqMvPolynomial (fun j => aevalEqPolynomial j) y ≠ 0 := right_ne_zero_of_mul hcJ
  have hAlgebraMapEqSub : κ / φ * arithmeticEqMvPolynomial (fun j => aevalEqPolynomial j) y = c⁻¹ := by
    have hφ : φ = κ * (c * arithmeticEqMvPolynomial (fun j => aevalEqPolynomial j) y) := by
      rw [← hform, ← mul_assoc, mul_inv_cancel₀ hValueNonneg_22, one_mul]
    rw [hφ]
    field_simp
  have hvc : 1 ≤ O.valuation c⁻¹ := by
    have h1 : O.valuation c ≤ 1 := (O.valuation_le_one_iff c).2 hOneBound_27
    calc (1 : _) = O.valuation c⁻¹ * O.valuation c := by
          rw [← map_mul, inv_mul_cancel₀ hc0, map_one]
      _ ≤ O.valuation c⁻¹ := mul_le_of_le_one_right' h1
  have hjd : arithmeticEqMvPolynomial d' u = arithmeticEqMvPolynomial (fun j => aevalEqPolynomial j) u * (Matrix.of fun j l => d' l (𝒜.τ j)).det :=
    matrixIdentity_494 hderImpl d' u
  have hjm : arithmeticEqMvPolynomial (fun j => aevalEqPolynomial j) y * (Matrix.of fun j l => d' l (𝒜.τ j)).det = 1 :=
    matrixEqOne_49 hderImpl d' hd'
  have hjacImpl : arithmeticEqMvPolynomial d' u = arithmeticEqMvPolynomial d u := rfl
  rw [hjacImpl] at hjd
  have key : κ / φ * h * (Matrix.of fun a j => aevalEqPolynomial j (u a) / u a).det =
      (h * arithmeticEqMvPolynomial d u / ∏ a, u a) * c⁻¹ := by
    rw [matrixEqProd, ← hAlgebraMapEqSub]
    linear_combination (-(κ / φ * h * arithmeticEqMvPolynomial (fun j => aevalEqPolynomial j) u / ∏ a, u a)) * hjm +
      (-(h / (∏ a, u a) * (κ / φ * arithmeticEqMvPolynomial (fun j => aevalEqPolynomial j) y))) * hjd
  have hdim : V.dim ≤ g := by
    have hinj : Function.Injective 𝒜.base := 𝒜.independent.injective.of_comp
    have := Fintype.card_le_of_injective _ hinj
    simp only [Fintype.card_fin] at this
    have := hsize.1
    omega
  have lamTop : G^[G^[99] g] g ≤ G' g := by simpa only [Function.iterate_one, jump] using hJImpl.2 g
  have hPowEqLeTrans_5 : g + 6 ≤ G^[99] g := (by omega : g + 6 ≤ g + 99).trans (addLePow_195 hG 99 g)
  have hle : ∀ m, m ≤ g + 6 → G^[m] g ≤ G' g := fun m hm =>
    (powBoundInProof_132 hG (hm.trans hPowEqLeTrans_5) le_rfl).trans lamTop
  refine ⟨u, fun a => ?_, ?_⟩
  · rcases hu a with ⟨l, hl⟩ | ⟨L, hlen, hl⟩
    · rw [hl]
      exact algOfSize_4 (hsize.2 i l) ((addLePow_195 hG 0 g).trans (hle 0 (by omega)))
    · rw [hl]
      have hSpanGtWithLp : ∀ l j, AlgOfSize (G^[6] g) 𝒜.τ (d' l (𝒜.τ j)) :=
        algOfSize_29 hG hL 𝒜.independent hdim hderImpl (fun a => hsize.2 i (I a)) d' hd'
      have heightLeFinrank := algOfSizeFoldr hG hL 𝒜.independent
        (hdim.trans ((Nat.le_add_right _ _).trans (addLePow_195 hG 6 g))) d' hSpanGtWithLp
        (algOfSize_4 hh.2 ((Nat.le_add_right _ _).trans (addLePow_195 hG 6 g))) L
      rw [← Function.iterate_add_apply] at heightLeFinrank
      exact algOfSize_4 heightLeFinrank (hle _ (by omega))
  · rw [key, map_mul]
    exact one_le_mul hvImpl hvc

end Arithmetic.CompleteVarieties
