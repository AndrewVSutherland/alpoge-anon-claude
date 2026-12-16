module
public import P.EffectiveFaltingsCosets.GroupSchemeLogForms.MvPolynomial2
public import P.EffectiveFaltingsCosets.GroupSchemeLogForms.AevalEqLogValue

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open Module MvPolynomial TrivSqZeroExt
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

namespace GroupMapIdProjData
variable {T : MvPolynomialGroupMapIdDualNumberData ρ} {t : ℕ} {E : GroupMapIdProjData T t}

namespace ModelDerivationCondition
variable (D : E.ModelDerivationCondition) {n : ℕ} {ρ' : Fin n → MvPolynomial (Fin (cardCardCarrier r t + 1)) k}

def DualNumberAevalCondition (c' : Fin (cardCardCarrier r t + 1) → Fin (cardCardCarrier r t + 1) → Fin (cardCardCarrier r t + 1) →
      MvPolynomial (Fin (cardCardCarrier r t + 1)) k) (a : Fin (cardCardCarrier r t + 1)) (l : Fin (r + 1))
    (P : Fin (r + 1) → MvPolynomial (Fin (r + 1)) k) (κ : Fin t → k) : Prop :=
  ∀ (R : Type) [CommRing R] [Algebra k R] (ξ finiteIndexInProof : Fin (r + 1) → R) (U : Fin t → (DualNumber R)ˣ),
    ξ l = 1 → finiteIndexInProof l = 0 → (∀ i, aeval (fun m => inl (ξ m) + inr (finiteIndexInProof m) : Fin (r + 1) → DualNumber R) (ρ i) = 0) →
    ∑ m, aeval (fun m => (D.imLmEqReLm l (fun m => inl (ξ m) + inr (finiteIndexInProof m)) U m).fst)
        (c' a ((index r t).symm (l, l, none)) m) * (D.imLmEqReLm l (fun m => inl (ξ m) + inr (finiteIndexInProof m)) U m).snd =
      ∑ m, aeval ξ (P m) * finiteIndexInProof m +
        ∑ j, algebraMap k R (κ j) * ((U j : DualNumber R).snd * (((U j)⁻¹ : (DualNumber R)ˣ) : DualNumber R).fst)

theorem coordNeZero_3 (hT : ∀ j, T.CommGroupTopologicalSpaceOpenData j) (hLamBound_4 : Homogeneous ρ') (hC : D.CutOutInWeightImpl ρ') {L : Type} [Field L]
    [Algebra k L] {x : Fin (cardCardCarrier r t + 1) → L} (hx : ∀ i, aeval x (ρ' i) = 0) {b₀ : Fin (r + 1)}
    (hb₀ : x (coordImpl r t b₀ b₀ none) ≠ 0) {c : Fin (cardCardCarrier r t + 1)} (hc : x c ≠ 0)
    (ε : Option (Fin t × Bool)) : x (coordImpl r t (index r t c).2.1 (index r t c).2.1 ε) ≠ 0 := by
  obtain ⟨ξ, u, h1, kInProof, hxs⟩ := D.mvPolynomialEqAlgOfSize hLamBound_4 hC hx hb₀
  have key : ∀ m, x m ≠ 0 ↔ D.imLmEqReLm b₀ ξ u m ≠ 0 := fun m => by
    rw [← congrFun hxs m, Pi.smul_apply, smul_eq_mul, mul_ne_zero_iff, and_iff_right (inv_ne_zero hb₀)]
  have hc' : x (coordImpl r t (index r t c).1 (index r t c).2.1 (index r t c).2.2) ≠ 0 := by
    rwa [show coordImpl r t (index r t c).1 (index r t c).2.1 (index r t c).2.2 = c from
      (index r t).symm_apply_apply c]
  rw [key, D.coordIff_4 hT u h1 kInProof] at hc' ⊢
  exact ⟨hc'.2, hc'.2⟩

theorem logValueEqAeval_3 (hT : ∀ j, T.CommGroupTopologicalSpaceOpenData j) (hLamBound_4 : Homogeneous ρ') (hC : D.CutOutInWeightImpl ρ') {M : ℕ}
    {c' : Fin (cardCardCarrier r t + 1) → Fin (cardCardCarrier r t + 1) → Fin (cardCardCarrier r t + 1) →
      MvPolynomial (Fin (cardCardCarrier r t + 1)) k} (hhom : ∀ a b l, (c' a b l).IsHomogeneous M)
    (hradImpl : ∀ a b, ∑ l, c' a b l * X l = 0) {a : Fin (cardCardCarrier r t + 1)} {l : Fin (r + 1)}
    {P : Fin (r + 1) → MvPolynomial (Fin (r + 1)) k} {κ : Fin t → k} (dualNumber_38 : D.DualNumberAevalCondition c' a l P κ) {L : Type}
    [Field L] [Algebra k L] {x y : Fin (cardCardCarrier r t + 1) → L} (hxy : Arithmetic.AmpleCotangent.Tangent ρ' x y)
    (hl : x (coordImpl r t l l none) ≠ 0) {b : Fin (r + 1)} {ε : Option (Fin t × Bool)} (hc : x (coordImpl r t b l ε) ≠ 0) :
    logValue M (c' a (coordImpl r t l l none)) ∅ (coordImpl r t l l none) x y =
      ∑ m, aeval (fun m => x (coordImpl r t b m ε) / x (coordImpl r t b l ε)) (P m) *
          ((x (coordImpl r t b l ε) * y (coordImpl r t b m ε) - x (coordImpl r t b m ε) * y (coordImpl r t b l ε)) /
            x (coordImpl r t b l ε) ^ 2) +
        ∑ j, algebraMap k L (κ j) * (y (coordImpl r t l l (some (j, true))) / x (coordImpl r t l l (some (j, true))) -
          y (coordImpl r t l l none) / x (coordImpl r t l l none)) := by
  classical
  obtain ⟨-, hInlAlgHom⟩ := hxy
  let Z : Fin (cardCardCarrier r t + 1) → DualNumber L := fun n => inl (x n) + inr (y n)
  have hZImpl : ∀ i, aeval Z (ρ' i) = 0 := fun i => by
    rw [LiftPairCondition.aevalEqInl, (hInlAlgHom i).1, (hInlAlgHom i).2]
    simp
  let s : DualNumber L := inl (x (coordImpl r t l l none))⁻¹ + inr (-y (coordImpl r t l l none) / x (coordImpl r t l l none) ^ 2)
  let W : Fin (cardCardCarrier r t + 1) → DualNumber L := s • Z
  have hW : ∀ m, W m = inl ((x (coordImpl r t l l none))⁻¹ * x m) +
      inr ((y m * x (coordImpl r t l l none) - x m * y (coordImpl r t l l none)) / x (coordImpl r t l l none) ^ 2) := fun m => by
    ext
    · simp [W, s, Z]
    · simp only [W, s, Z, Pi.smul_apply, smul_eq_mul, snd_mul, fst_add, snd_add, fst_inl, snd_inl, fst_inr, snd_inr,
        op_smul_eq_mul]
      field_simp
      ring
  have hW1Impl : W (coordImpl r t l l none) = 1 := by
    rw [hW]
    ext
    · simp [hl]
    · simp only [snd_add, snd_inl, snd_inr, zero_add, snd_one]
      ring
  have hAevalIdentity_63 : ∀ i, aeval W (ρ' i) = 0 := fun i => by
    obtain ⟨d, hd⟩ := hLamBound_4 i
    rw [LiftPairCondition.aevalEqAlgebraMap_2 hd, hZImpl, mul_zero]
  obtain ⟨Ξ, U, hDualNumber_2, hDualNumber_3, hWcImpl⟩ := hC (DualNumber L) l W hW1Impl hAevalIdentity_63
  have powerSeriesCoeff_13 : Ξ = fun m => inl (Ξ m).fst + inr (Ξ m).snd := funext fun m => by ext <;> simp
  obtain ⟨Q, hQ⟩ := T.existsRelativeInequalityAt (hT l) hDualNumber_2 hDualNumber_3
  have maximalIdealValuation_2 : ∀ m, W (coordImpl r t b m ε) = Ξ m * W (coordImpl r t b l ε) := fun m => by
    rw [hWcImpl, coordEqAeval, coordEqAeval, hDualNumber_2, one_mul]
    ring
  have hCoordEqDualNumber : ∀ j, W (coordImpl r t l l (some (j, true))) = (U j : DualNumber L) := fun j => by
    rw [hWcImpl, coordEqAeval, hDualNumber_2, D.relativeInequalityAt_5 l _ Q Ξ hQ, one_mul, one_mul]
    rfl
  have key := dualNumber_38 L (fun m => (Ξ m).fst) (fun m => (Ξ m).snd) U (by simp [hDualNumber_2]) (by simp [hDualNumber_2])
    (by rw [← powerSeriesCoeff_13]; exact hDualNumber_3)
  beta_reduce at key
  rw [← powerSeriesCoeff_13, ← hWcImpl] at key
  simp only [hW, fst_add, fst_inl, fst_inr, add_zero, snd_add, snd_inl, snd_inr, zero_add] at key
  rw [← LiftPairCondition.aevalEqLogValue (hhom a _) (hradImpl a _) hl]
  refine key.trans ?_
  have hsuImpl : IsUnit s := (Units.mkOfMulEqOne s (Z (coordImpl r t l l none)) (by simpa [W] using hW1Impl)).isUnit
  have complexInProof_15 : ∀ m, Z (coordImpl r t b m ε) = Ξ m * Z (coordImpl r t b l ε) := fun m => hsuImpl.mul_left_cancel (by
    have h := maximalIdealValuation_2 m
    simp only [W, Pi.smul_apply, smul_eq_mul] at h
    rw [h]
    ring)
  have hf : ∀ m, x (coordImpl r t b m ε) = (Ξ m).fst * x (coordImpl r t b l ε) := fun m => by
    simpa [Z] using congrArg TrivSqZeroExt.fst (complexInProof_15 m)
  have hs : ∀ m, y (coordImpl r t b m ε) = (Ξ m).fst * y (coordImpl r t b l ε) + (Ξ m).snd * x (coordImpl r t b l ε) := fun m => by
    have h := congrArg TrivSqZeroExt.snd (complexInProof_15 m)
    simp only [Z, snd_mul, fst_add, fst_inl, fst_inr, add_zero, snd_add, snd_inl, snd_inr, zero_add, smul_eq_mul,
      op_smul_eq_mul] at h
    rw [h]
  have hfst : ∀ m, (Ξ m).fst = x (coordImpl r t b m ε) / x (coordImpl r t b l ε) := fun m => by
    rw [eq_div_iff hc]
    linear_combination -(hf m)
  have hsnd : ∀ m, (Ξ m).snd = (x (coordImpl r t b l ε) * y (coordImpl r t b m ε) - x (coordImpl r t b m ε) * y (coordImpl r t b l ε)) / x (coordImpl r t b l ε) ^ 2 := fun m => by
    rw [eq_div_iff (pow_ne_zero 2 hc)]
    linear_combination (-x (coordImpl r t b l ε)) * hs m + y (coordImpl r t b l ε) * hf m
  have hU : ∀ j, (U j : DualNumber L).snd * (((U j)⁻¹ : (DualNumber L)ˣ) : DualNumber L).fst =
      y (coordImpl r t l l (some (j, true))) / x (coordImpl r t l l (some (j, true))) - y (coordImpl r t l l none) / x (coordImpl r t l l none) := fun j => by
    have h1 := congrArg TrivSqZeroExt.fst (U j).inv_mul
    rw [fst_mul, ← hCoordEqDualNumber j, hW, fst_one] at h1
    simp only [fst_add, fst_inl, fst_inr, add_zero] at h1
    have hx : x (coordImpl r t l l (some (j, true))) ≠ 0 := by
      rintro h
      rw [h, mul_zero, mul_zero] at h1
      exact zero_ne_one h1
    have hinv : (((U j)⁻¹ : (DualNumber L)ˣ) : DualNumber L).fst = x (coordImpl r t l l none) / x (coordImpl r t l l (some (j, true))) := by
      rw [eq_div_iff hx]
      apply mul_left_cancel₀ (inv_ne_zero hl)
      first | linear_combination h1 | linear_combination -h1 | (field_simp at h1 ⊢; linear_combination h1)
    rw [hinv, ← hCoordEqDualNumber j, hW]
    simp only [snd_add, snd_inl, snd_inr, zero_add]
    field_simp
  rw [show (fun m => (Ξ m).fst) = fun m => x (coordImpl r t b m ε) / x (coordImpl r t b l ε) from funext hfst]
  simp only [hsnd, hU]

end ModelDerivationCondition
end GroupMapIdProjData
end Corollaries.LogCotangent
