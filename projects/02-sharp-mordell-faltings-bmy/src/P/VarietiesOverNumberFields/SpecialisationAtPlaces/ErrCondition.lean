import P.VojtaSharpForm.GermDepthBounds.TowerConditionTowerCondition
import P.VarietiesOverNumberFields.RegularFunctions.LocalRing
import P.VarietiesOverNumberFields.SpecialisationAtPlaces.MulIdentity
import P.VarietiesOverNumberFields.SpecialisationAtPlaces.MatrixEqProd

noncomputable section
namespace Arithmetic.V.SharpForm
open Arithmetic.CompleteVarieties Arithmetic.CompleteVarieties.LiftCondition_21 Arithmetic.V.SchemeSetting Variety

namespace ErrCondition_5

private theorem oneLeValuation_4 {K : Type} [Field K] (O : ValuationSubring K) {c : K}
    (hc : c ∈ O) (hc0 : c ≠ 0) : 1 ≤ O.valuation c⁻¹ := by
  have h1 : O.valuation c ≤ 1 := (O.valuation_le_one_iff c).2 hc
  calc (1 : _) = O.valuation c⁻¹ * O.valuation c := by
        rw [← map_mul, inv_mul_cancel₀ hc0, map_one]
    _ ≤ O.valuation c⁻¹ := mul_le_of_le_one_right' h1

private theorem cNeMul_4 {K : Type} [Field K] {κ φ c J : K} (hκ : κ ≠ 0) (hφ : φ ≠ 0)
    (h : κ⁻¹ * φ = c * J) : c ≠ 0 ∧ κ / φ * J = c⁻¹ := by
  have hcJ : c * J ≠ 0 := h ▸ mul_ne_zero (inv_ne_zero hκ) hφ
  have hc0 : c ≠ 0 := left_ne_zero_of_mul hcJ
  refine ⟨hc0, ?_⟩
  have hφ' : φ = κ * (c * J) := by rw [← h, ← mul_assoc, mul_inv_cancel₀ hκ, one_mul]
  rw [hφ']
  field_simp [right_ne_zero_of_mul hcJ]

private theorem fNeZero {k : Type} [Field k] {V : Variety k} {D : V.Divisor}
    {U : V.X.affineOpens} {f : V.K} (hU : ∃ x, x ∈ U.1) (hf : D.EqnCondition_3 U f) : f ≠ 0 := by
  obtain ⟨x, hx⟩ := hU
  rintro rfl
  exact (hf x hx).1 (zero_div _)

private theorem sumIdentity_9 {K : Type} [Field K] [CharZero K] {n : ℕ} (c : Fin n → K)
    (e : Fin n → Derivation ℚ K K) (x : K) : (∑ j, c j • e j) x = ∑ j, c j * e j x := by
  change ((∑ j, c j • e j : Derivation ℚ K K) : K →ₗ[ℚ] K) x = _
  rw [Derivation.coe_sum_linearMap, LinearMap.sum_apply]
  rfl

private theorem derivationIdentity_105 {K : Type} [Field K] [CharZero K] {n : ℕ}
    (aevalEqPolynomial : Module.Basis (Fin n) K (Derivation ℚ K K)) (d : Fin n → Derivation ℚ K K)
    {y : Fin n → K} (hd : ∀ i l, d l (y i) = if i = l then 1 else 0) (l : Fin n) :
    derivationInProof_14 (fun j => aevalEqPolynomial j) y l = d l := by
  let C : Matrix (Fin n) (Fin n) K := Matrix.of fun l j => aevalEqPolynomial.repr (d l) j
  have hsum : ∀ l, d l = ∑ j, C l j • aevalEqPolynomial j := fun l => (aevalEqPolynomial.sum_repr (d l)).symm
  have hValueNonneg_31 : C * Matrix.of (fun a i => aevalEqPolynomial a (y i)) = 1 := by
    ext l i
    rw [Matrix.mul_apply, Matrix.one_apply]
    have h := hd i l
    rw [hsum l, sumIdentity_9] at h
    simp only [Matrix.of_apply]
    rw [h]
    by_cases hilImpl : i = l
    · subst hilImpl; simp
    · simp [hilImpl, Ne.symm hilImpl]
  have hinv : (Matrix.of fun a i => aevalEqPolynomial a (y i))⁻¹ = C := Matrix.inv_eq_left_inv hValueNonneg_31
  unfold derivationInProof_14
  rw [hinv, hsum l]

private theorem foldrIdentity_33 {S S' K : Type} [CommRing S] [CommRing S'] [Field K] [Algebra S K]
    [Algebra S' K] {n : ℕ} {δ : Fin n → Derivation S K K} {δ' : Fin n → Derivation S' K K}
    (h : ∀ l x, δ l x = δ' l x) (L : List (Fin n)) (x : K) :
    foldrInProof_2 δ L x = foldrInProof_2 δ' L x := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    change δ a (foldrInProof_2 δ L x) = δ' a (foldrInProof_2 δ' L x)
    rw [ih, h]

private theorem matrixIdentity_251 {K : Type} [Field K] [CharZero K] {n : ℕ} (δ : Fin n → Derivation ℚ K K)
    (u : Fin n → K) : matrixDet_2 δ u = arithmeticEqMvPolynomial δ u / ∏ i, u i := by
  rw [← matrixEqProd, ← Matrix.det_transpose]
  rfl

private theorem exists_etaleChart (hC : ValuationSubringAlgebraMapCondition_7) {k : Type} [Field k] [NumberField k]
    {V : Variety k} {q s : ℕ} (𝒜 : V.Atlas q s) (O : ValuationSubring V.K)
    (hO : ∀ c : ℚ, (c : V.K) ∈ O) : ∃ i, ArithmeticCondition_2 O (𝒜.t i) := by
  have hk : ∀ c : k, algebraMap k V.K c ∈ O := fun c =>
    ArithmeticCondition_2.fMemO_2 (t := (Empty.elim : Empty → V.K)) ⟨hO, fun j => j.elim⟩
      (Subalgebra.algebraMap_mem _ c)
  obtain ⟨x, hx⟩ := hC k V O hk
  obtain ⟨i, hi⟩ := 𝒜.covers x
  exact ⟨i, hO, fun j => hx _ ((𝒜.coordinates i (𝒜.t i j)).2 (Algebra.subset_adjoin ⟨j, rfl⟩) x hi)⟩

private theorem powMemO_2 {k : Type} [Field k] [NumberField k] {V : Variety k} {q s : ℕ}
    (𝒜 : V.Atlas q s) {i : Fin (q + 1)} {A : V.Divisor} {m : ℕ} {f σ : V.K}
    (hf : A.EqnCondition_3 (𝒜.U i) f) (hσ : A.WittVectorMvPolynomialCondition m σ) (O : ValuationSubring V.K)
    (hO : ArithmeticCondition_2 O (𝒜.t i)) : σ * f ^ m ∈ O := by
  refine hO.fMemO_2 (((𝒜.coordinates i) _).1 fun x hx => ?_)
  have hx0 : A.eqn x ≠ 0 := A.eqnNeZero x
  have hsplit : σ * f ^ m = σ * A.eqn x ^ m * (f / A.eqn x) ^ m := by
    rw [div_pow, mul_assoc, mul_div_assoc', mul_div_cancel_left₀ _ (pow_ne_zero m hx0)]
  rw [hsplit]
  exact (localRingImpl x).mul_mem (hσ x) ((localRingImpl x).pow_mem (hf x hx).2.1 m)

end ErrCondition_5

open ErrCondition_5 in
theorem errCondition_2 : ErrCondition_5 := by
  intro hC hMulDistinct_2 hFE hCF hDF k _ _ V q s 𝒜 aevalEqPolynomial hderImpl
  refine ⟨exists_etaleChart hC 𝒜, fun i hU => ⟨fun K φ κ hK hκ => ?_,
    fun A m f σ hf hσ O hO => powMemO_2 𝒜 hf hσ O hO⟩⟩
  have hValueNonneg_22 : κ ≠ 0 := fNeZero hU hκ
  have hConstantCoeffEqZero : φ ≠ 0 := fun h0 => hK.1 (by rw [h0, zero_smul])
  refine ⟨fun O hO => ?_, fun D h hD hh => ?_⟩
  · obtain ⟨I, c, hOneBound_27, hc⟩ := hCF k V (𝒜.U i) s (𝒜.t i) K (φ • dimInProof_4 𝒜.τ) κ O hU
      (𝒜.coordinates i) hK hκ hO
    have hform : κ⁻¹ * φ = c * arithmeticEqMvPolynomial (fun j => aevalEqPolynomial j) (𝒜.t i ∘ I) :=
      mulIdentity_316 hFE (hMulDistinct_2 k V) aevalEqPolynomial hderImpl hc
    obtain ⟨hc0, heq⟩ := cNeMul_4 hValueNonneg_22 hConstantCoeffEqZero hform
    refine ⟨I, ?_⟩
    rw [show arithmeticEqMvPolynomial aevalEqPolynomial (𝒜.t i ∘ I) = arithmeticEqMvPolynomial (fun j => aevalEqPolynomial j) (𝒜.t i ∘ I) from rfl, heq]
    exact oneLeValuation_4 O hOneBound_27 hc0
  · intro O hO
    obtain ⟨I, d, u, hd, ⟨c, hOneBound_27, hc⟩, hu, hvImpl⟩ :=
      hDF k V (𝒜.U i) s (𝒜.t i) K D (φ • dimInProof_4 𝒜.τ) κ h O hU (𝒜.coordinates i) hK hκ hD hh hO
    let y : Fin V.dim → V.K := 𝒜.t i ∘ I
    let d' : Fin V.dim → Derivation ℚ V.K V.K := fun l => (d l).restrictScalars ℚ
    have hd' : ∀ a l, d' l (y a) = if a = l then 1 else 0 := hd
    have hform : κ⁻¹ * φ = c * arithmeticEqMvPolynomial (fun j => aevalEqPolynomial j) y :=
      mulIdentity_316 hFE (hMulDistinct_2 k V) aevalEqPolynomial hderImpl hc
    obtain ⟨hc0, hAlgebraMapEqSub⟩ := cNeMul_4 hValueNonneg_22 hConstantCoeffEqZero hform
    have hjd : arithmeticEqMvPolynomial d' u = arithmeticEqMvPolynomial (fun j => aevalEqPolynomial j) u * (Matrix.of fun j l => d' l (𝒜.τ j)).det :=
      matrixIdentity_494 hderImpl d' u
    have hjm : arithmeticEqMvPolynomial (fun j => aevalEqPolynomial j) y * (Matrix.of fun j l => d' l (𝒜.τ j)).det = 1 :=
      matrixEqOne_49 hderImpl d' hd'
    have hjacImpl : arithmeticEqMvPolynomial d' u = arithmeticEqMvPolynomial d u := rfl
    rw [hjacImpl] at hjd
    have key : κ / φ * h * matrixDet_2 (fun j => aevalEqPolynomial j) u = (h * arithmeticEqMvPolynomial d u / ∏ a, u a) * c⁻¹ := by
      rw [matrixIdentity_251, ← hAlgebraMapEqSub]
      linear_combination (-(κ / φ * h * arithmeticEqMvPolynomial (fun j => aevalEqPolynomial j) u / ∏ a, u a)) * hjm +
        (-(h / (∏ a, u a) * (κ / φ * arithmeticEqMvPolynomial (fun j => aevalEqPolynomial j) y))) * hjd
    refine ⟨u, fun a => ?_, ?_⟩
    · rcases hu a with ⟨l, hl⟩ | ⟨L, hlen, hl⟩
      · exact Or.inl ⟨l, hl.symm⟩
      · refine Or.inr ⟨I, L, hlen, ?_⟩
        rw [hl]
        exact foldrIdentity_33 (fun l x => by rw [derivationIdentity_105 aevalEqPolynomial d' hd' l]; rfl) L h
    · rw [show matrixDet_2 aevalEqPolynomial u = matrixDet_2 (fun j => aevalEqPolynomial j) u from rfl, key, map_mul]
      exact one_le_mul hvImpl (oneLeValuation_4 O hOneBound_27 hc0)

end Arithmetic.V.SharpForm
