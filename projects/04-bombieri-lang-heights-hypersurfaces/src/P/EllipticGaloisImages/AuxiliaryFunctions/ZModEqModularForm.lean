module
public import P.EllipticGaloisImages.AuxiliaryFunctions.CoreMatrixZModSubringQParamData

@[expose] public section

namespace Corollaries

open UpperHalfPlane Matrix Real Function.Periodic
open scoped MatrixGroups Manifold

variable {p : ℕ} [Fact p.Prime] {t : ZMod p} {N₀ m₀ : ℕ} {c : matrixZMod_3 p}
  {F : matrixZMod_2 p → matrixZMod_2 p → ℍ → ℂ} {ψ : matrixZMod_2 p}

private theorem modularFormIdentity_13 (γ : SL(2, ℤ)) (τ : ℍ) :
    ModularForm.discriminant (γ • τ) =
      ((γ 1 0 : ℂ) * τ + γ 1 1) ^ 12 * ModularForm.discriminant τ := by
  have h := SlashInvariantForm.slash_action_eqn'' CuspForm.discriminant
    (γ := (γ : GL (Fin 2) ℝ)) (MonoidHom.mem_range.2 ⟨γ, rfl⟩) τ
  simp only [CuspForm.coe_discriminant] at h
  rw [ModularGroup.sl_moeb, h, zpow_ofNat]
  rfl

private theorem modularFormIdentity_19 (a b c d : ℤ) (hdetImpl : a * d - b * c = 1) {v w : ℂ}
    (hw : 0 < w.im) (hvImpl : v = ((a : ℂ) * w + b) / ((c : ℂ) * w + d)) :
    ModularForm.discriminant (ofComplex v) =
      ((c : ℂ) * w + d) ^ 12 * ModularForm.discriminant (ofComplex w) := by
  let γ : SL(2, ℤ) := ⟨!![a, b; c, d], by simp [Matrix.det_fin_two_of, hdetImpl]⟩
  have hz : ofComplex w = ⟨w, hw⟩ := ofComplex_apply_of_im_pos hw
  have hγ : ofComplex v = γ • (⟨w, hw⟩ : ℍ) := by
    rw [← ofComplex_apply (γ • (⟨w, hw⟩ : ℍ)), coe_specialLinearGroup_apply, hvImpl]
    simp [γ]
  rw [hγ, hz, modularFormIdentity_13]
  simp [γ]

private theorem modularFormIdentity_16 (n : ℤ) {w : ℂ} (hw : 0 < w.im) :
    ModularForm.discriminant (ofComplex (w + n)) = ModularForm.discriminant (ofComplex w) := by
  rw [modularFormIdentity_19 1 n 0 1 (by ring) hw (by simp)]
  simp

private theorem addIdentity_747 (u : ZMod p) (z : ℤ) (h : (z : ZMod p) = u) :
    ∃ n : ℤ, (u.val : ℂ) = z + p * n := by
  have h1 : ((u.val : ℤ) : ZMod p) = ((z : ℤ) : ZMod p) := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val, h]
  obtain ⟨n, hn⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h1
  refine ⟨-n, ?_⟩
  have h2 := congrArg (Int.cast : ℤ → ℂ) hn
  push_cast at h2 ⊢
  linear_combination -h2

private noncomputable def modularFormDiscriminant_8 (ψ : matrixZMod_2 p) (τ : ℍ) : ℂ :=
  (p : ℂ) ^ (if ψ 1 0 = 0 then 12 else 0) * modularFormDiscriminant_4 1 ψ τ / ModularForm.discriminant τ

private theorem mulPos_9 (τ : ℍ) : 0 < ((p : ℂ) * τ).im := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  simpa using mul_pos hp τ.im_pos

private theorem addPos_19 (τ : ℍ) (r : ℕ) : 0 < (((τ : ℂ) + r) / p).im := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [Complex.div_natCast_im]
  simpa using div_pos τ.im_pos hp

private theorem zModIdentity_335 (ψ : matrixZMod_2 p) (τ : ℍ) :
    modularFormDiscriminant_8 (ModularGroup.T.1.map ((↑) : ℤ → ZMod p) * ψ) (ModularGroup.T • τ) =
      modularFormDiscriminant_8 ψ τ := by
  have h10Impl : (ModularGroup.T.1.map ((↑) : ℤ → ZMod p) * ψ) 1 0 = ψ 1 0 := by
    simp [ModularGroup.T, Matrix.mul_apply, Fin.sum_univ_two]
  have h00Impl : (ModularGroup.T.1.map ((↑) : ℤ → ZMod p) * ψ) 0 0 = ψ 0 0 + ψ 1 0 := by
    simp [ModularGroup.T, Matrix.mul_apply, Fin.sum_univ_two]
  have hτ : ((ModularGroup.T • τ : ℍ) : ℂ) = τ + 1 := by
    rw [modular_T_smul, coe_vadd]
    push_cast
    ring
  have hΔ : ModularForm.discriminant (ModularGroup.T • τ) = ModularForm.discriminant τ := by
    rw [modularFormIdentity_13]
    simp [ModularGroup.T]
  have h1 : (1 : Fin 2) ≠ 0 := by decide
  unfold modularFormDiscriminant_8 modularFormDiscriminant_4
  simp only [h1, ↓reduceIte]
  rw [h10Impl, h00Impl, hτ, hΔ]
  split_ifs with hy
  · have := modularFormIdentity_16 (p : ℤ) (mulPos_9 (p := p) τ)
    rw [show (p : ℂ) * (τ + 1) = p * τ + ((p : ℤ) : ℂ) by push_cast; ring, this]
  · obtain ⟨n, hn⟩ := addIdentity_747 (-(ψ 0 0 + ψ 1 0) / ψ 1 0)
      (((-ψ 0 0 / ψ 1 0).val : ℤ) - 1) (by
        push_cast
        rw [ZMod.natCast_zmod_val]
        field_simp
        ring)
    have := modularFormIdentity_16 n (addPos_19 (p := p) τ (-ψ 0 0 / ψ 1 0).val)
    have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    rw [hn, show ((τ : ℂ) + 1 + ((((-ψ 0 0 / ψ 1 0).val : ℤ) - 1 : ℤ) + p * n)) / p =
        ((τ : ℂ) + (-ψ 0 0 / ψ 1 0).val) / p + n by push_cast; field_simp; ring, this]

private theorem zModIdentity_295 (ψ : matrixZMod_2 p) (hψ : ψ.det ≠ 0) (τ : ℍ) :
    modularFormDiscriminant_8 (ModularGroup.S.1.map ((↑) : ℤ → ZMod p) * ψ) (ModularGroup.S • τ) =
      modularFormDiscriminant_8 ψ τ := by
  have h10Impl : (ModularGroup.S.1.map ((↑) : ℤ → ZMod p) * ψ) 1 0 = ψ 0 0 := by
    simp [ModularGroup.S, Matrix.mul_apply, Fin.sum_univ_two]
  have h00Impl : (ModularGroup.S.1.map ((↑) : ℤ → ZMod p) * ψ) 0 0 = -ψ 1 0 := by
    simp [ModularGroup.S, Matrix.mul_apply, Fin.sum_univ_two]
  have inlInProof_57 : (τ : ℂ) ≠ 0 := τ.ne_zero
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hValueNonneg_26 := ModularForm.discriminant_ne_zero τ
  have hτ : ((ModularGroup.S • τ : ℍ) : ℂ) = -1 / τ := by
    rw [modular_S_smul, coe_mk]
    field_simp
  have hΔ : ModularForm.discriminant (ModularGroup.S • τ) =
      (τ : ℂ) ^ 12 * ModularForm.discriminant τ := by
    rw [modularFormIdentity_13]
    simp [ModularGroup.S]
  have h1 : (1 : Fin 2) ≠ 0 := by decide
  unfold modularFormDiscriminant_8 modularFormDiscriminant_4
  simp only [h1, ↓reduceIte]
  rw [h10Impl, h00Impl, hτ, hΔ]
  by_cases hy : ψ 1 0 = 0
  · have hx : ψ 0 0 ≠ 0 := by
      intro hx
      apply hψ
      rw [Matrix.det_fin_two, hx, hy]
      ring
    simp only [hx, hy, ↓reduceIte, neg_zero, zero_div, ZMod.val_zero, Nat.cast_zero, add_zero]
    rw [modularFormIdentity_19 0 (-1) 1 0 (by ring) (mulPos_9 (p := p) τ)
        (by push_cast; field_simp; ring)]
    push_cast
    field_simp
    ring
  · simp only [hy, ↓reduceIte]
    by_cases hx : ψ 0 0 = 0
    · simp only [hx, ↓reduceIte, neg_zero, zero_div, ZMod.val_zero, Nat.cast_zero, add_zero]
      rw [modularFormIdentity_19 0 (-1) 1 0 (by ring) (w := (τ : ℂ) / p)
          (by simpa using addPos_19 (p := p) τ 0)
          (by push_cast; simp only [zero_mul, add_zero, zero_add]; field_simp)]
      push_cast
      field_simp
      ring
    · simp only [hx, ↓reduceIte]
      have hAB : ((((-(-ψ 1 0) / ψ 0 0).val * (-ψ 0 0 / ψ 1 0).val + 1 : ℕ)) : ZMod p) = 0 := by
        push_cast
        rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
        field_simp
        ring
      obtain ⟨m, hm⟩ := (ZMod.natCast_eq_zero_iff _ _).1 hAB
      generalize (-(-ψ 1 0) / ψ 0 0).val = A at hm ⊢
      generalize (-ψ 0 0 / ψ 1 0).val = B at hm ⊢
      have hmC := congrArg (Nat.cast : ℕ → ℂ) hm
      have realInProof_34 := congrArg (Nat.cast : ℕ → ℤ) hm
      push_cast at hmC realInProof_34
      have hden : ((p : ℤ) : ℂ) * (((τ : ℂ) + B) / p) + ((-(B : ℤ) : ℤ) : ℂ) = τ := by
        push_cast
        field_simp
        ring
      rw [modularFormIdentity_19 A (-m) p (-(B : ℤ)) (by linear_combination -realInProof_34)
        (addPos_19 (p := p) τ B) ?_, hden]
      · field_simp
      · rw [hden]
        push_cast
        field_simp
        linear_combination -hmC

private theorem castIdentity_2 (g h : SL(2, ℤ)) :
    (g * h).1.map ((↑) : ℤ → ZMod p) = g.1.map ((↑) : ℤ → ZMod p) * h.1.map ((↑) : ℤ → ZMod p) := by
  simpa using Matrix.map_mul (L := g.1) (M := h.1) (f := Int.castRingHom (ZMod p))

private theorem detIdentity_5 (g : SL(2, ℤ)) : (g.1.map ((↑) : ℤ → ZMod p)).det = 1 := by
  simpa [g.2] using ((Int.castRingHom (ZMod p)).map_det g.1).symm

theorem zModEqModularForm {ψ : matrixZMod_2 p} (hψ : ψ.det ≠ 0) (g : SL(2, ℤ)) (τ : ℍ) :
    (p : ℂ) ^ (if (g.1.map ((↑) : ℤ → ZMod p) * ψ) 1 0 = 0 then 12 else 0) *
        modularFormDiscriminant_4 1 (g.1.map ((↑) : ℤ → ZMod p) * ψ) (g • τ) / ModularForm.discriminant (g • τ) =
      (p : ℂ) ^ (if ψ 1 0 = 0 then 12 else 0) * modularFormDiscriminant_4 1 ψ τ / ModularForm.discriminant τ := by
  have key : ∀ g : SL(2, ℤ), ∀ ψ : matrixZMod_2 p, ψ.det ≠ 0 → ∀ τ : ℍ,
      modularFormDiscriminant_8 (g.1.map ((↑) : ℤ → ZMod p) * ψ) (g • τ) = modularFormDiscriminant_8 ψ τ := by
    intro g
    have hg : g ∈ Subgroup.closure {ModularGroup.S, ModularGroup.T} := by
      rw [SpecialLinearGroup.SL2Z_generators]
      exact Subgroup.mem_top g
    induction hg using Subgroup.closure_induction with
    | mem x hx =>
      rcases hx with rfl | rfl
      · exact zModIdentity_295
      · exact fun ψ _ τ => zModIdentity_335 ψ τ
    | one => intro ψ _ τ; simp
    | mul x y _ _ hx hy =>
      intro ψ hψ τ
      have hdetImpl : (y.1.map ((↑) : ℤ → ZMod p) * ψ).det ≠ 0 := by
        rw [Matrix.det_mul, detIdentity_5, one_mul]
        exact hψ
      rw [castIdentity_2, mul_assoc, mul_smul, hx _ hdetImpl, hy _ hψ]
    | inv x _ hx =>
      intro ψ hψ τ
      have h := hx (x⁻¹.1.map ((↑) : ℤ → ZMod p) * ψ)
        (by rw [Matrix.det_mul, detIdentity_5, one_mul]; exact hψ) (x⁻¹ • τ)
      rw [← mul_assoc, ← castIdentity_2, mul_inv_cancel, smul_inv_smul] at h
      simpa using h.symm
  exact key g ψ hψ τ

end Corollaries
