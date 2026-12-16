module

public import P.Framework.DyadicCycleBound.EqualityGadgets.LoadState
public import P.Framework.DyadicCycleBound.EqualityGadgets.EquivEqCard

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.LevelReduction
open Finset hPowIdentity_7 Classical
open MulUnusedSectionVarsTheory (zMod)
open W (F)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

variable {hyp : ZeroRelativeInequalityAtSubmodule_2 → AddMonoidAlgebraData → ℕ → Prop}

lemma cardIdentity_57 (G₁ G : Type) [Fintype G₁] [Fintype G] :
    card (elimCard G₁ G) = 3 * (card G₁ * card G) := by
  simp only [Fintype.card_sigma, Fintype.card_fin]
  simp [elimCard_3, Fintype.sum_sum_type] <;> ring

private lemma cardGtEquivPerm {D Q X X' H : Type} [Fintype X] [Fintype X'] [Fintype H] {oneLeMulOfOneLeOfOneLe s : ℕ}
    {π' : D → Equiv.Perm X'} (h : SubmoduleFinrankBoundCondition_2 oneLeMulOfOneLeOfOneLe s π') (ε : X' × H ≃ X) {pm : Q → H → Equiv.Perm X'}
    (fl : Q → Equiv.Perm H) (hpmImpl : ∀ q u, pm q u = 1 ∨ ∃ i, pm q u = π' i) :
    SubmoduleFinrankBoundCondition_2 (card H * oneLeMulOfOneLeOfOneLe) s fun q => equivPerm_3 ε (pm q) (fl q) := by
  obtain ⟨Y, _, e, hY, hc⟩ := h
  refine ⟨H × Y, inferInstance, (Equiv.prodAssoc _ _ _).trans ((Equiv.prodComm _ _).trans
    ((e.prodCongr (Equiv.refl H)).trans ε)), by simpa using Nat.mul_le_mul_left _ hY,
    fun q => addIdentity_146.2 ?_⟩
  choose σ v hvImpl using fun u => show ∃ σ, ∃ v : Y → zMod s, ∀ y w,
      pm q u (e (y, w)) = e (σ y, w + v y) from (hpmImpl q u).elim
    (fun h1 => ⟨id, 0, by simp [h1]⟩) fun ⟨i, hi⟩ => by rw [hi]; exact addIdentity_146.1 (hc i)
  exact ⟨fun p => (fl q p.1, σ p.1 p.2), fun p => v p.1 p.2, fun ⟨u, y⟩ w => by simp [hvImpl]⟩

private lemma mulLeLam_9 {x d h c t lam : ℕ} {g y Ψ toAffinePoint_50 Φ toExtInProof : ℝ} (hΨ : 0 ≤ Ψ) (hh : h ≤ 4 * d)
    (hx : x ≤ toExtInProof) (hy0 : 0 ≤ y) (hy : y ≤ toExtInProof) (hΦ : x * d * Ψ ≤ Φ) (ht : 6 * c ≤ t)
    (hMulLeLam : g * toAffinePoint_50 ≤ (16 * lam + 2) * h * Ψ + c * x + c * y) :
    x * (3 * g) * toAffinePoint_50 ≤ (192 * lam + 24) * Φ + t * toExtInProof ^ 2 := by
  have hx0 : (0 : ℝ) ≤ x := x.cast_nonneg
  have h3 : (x : ℝ) * x ≤ toExtInProof ^ 2 := by nlinarith
  have h4 : (x : ℝ) * y ≤ toExtInProof ^ 2 := by nlinarith
  have h5 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (by exact_mod_cast hh : (h : ℝ) ≤ 4 * d) (by positivity : (0 : ℝ) ≤ 16 * lam + 2)) hΨ
  calc (x : ℝ) * (3 * g) * toAffinePoint_50 = 3 * x * (g * toAffinePoint_50) := by ring
    _ ≤ 3 * x * ((16 * lam + 2) * (4 * d) * Ψ + c * x +           c * y) :=
      mul_le_mul_of_nonneg_left (hMulLeLam.trans (by linarith))     (by positivity)
    _ = (192 * lam + 24) * (x * d * Ψ) + 3 * c * (x * x)          + 3 * c * (x * y) := by ring
    _ ≤ (192 * lam + 24) * Φ + 3 * c * toExtInProof ^ 2 + 3 * c *      toExtInProof ^ 2 := by gcongr
    _ ≤ _ := by
      nlinarith [mul_le_mul_of_nonneg_right (by exact_mod_cast    ht : (6 * c : ℝ) ≤ t) (sq_nonneg toExtInProof)]

lemma existsElimCardLam (D : Type) {G₁ G : Type} [Fintype D] [Fintype G₁] [Fintype G] [Nonempty G₁]
    [Nonempty G] {k lam β ld : ℕ} (hk : 2 ^ k ≤ 4 * card D) (port : D × Bool ↪ zMod k)
    {f₁ : G₁ → Equiv.Perm (zMod k)} {fl : G → Equiv.Perm (zMod k)}
    (hh : ∀ 𝓕 p j, hyp 𝓕 p j → RelativeInequalityAtEquivCondition 𝓕 p j fl β ld) (hR : submoduleResidueField f₁ (card G) β (ld + 1) lam) (c : ℕ) :
    ∃ t f, OrderReductionHypothesesSubmodule hyp D (elimCard G₁ G) 1 (192 * lam + 24) 1 c t f := by
  obtain ⟨c', hc'⟩ := equivEqCard D fl port hR c
  refine ⟨6 * c' + 4 * card D + 1, Module.finrank (ZMod 2) (zMod k),
    fun 𝒜 nR N K oneLeMulOfOneLeOfOneLe s B toExtInProof Φ ok hy injRingHom sd hΦ psImpl => ?_⟩
  obtain ⟨X, _, _, π, Ψ, hCommState, sym, state, contDiffAtIdentity⟩ := psImpl
  have hXB : card X ≤ B := by exact_mod_cast hCommState.trans sd.nodes
  have hσ : 𝒜.σ₁ ≤ B := by
    have h1 : 𝒜.z * 𝒜.σ₁ ≤ B := by exact_mod_cast (sd.inlLeCard (by omega)).trans sd.nodes
    nlinarith [𝒜.hz.out]
  have hH : card (zMod k) ≤ 4 * card D := by simpa [zMod] using hk
  obtain ⟨X', _, _, π', ε, v, lift, sym'⟩ :=
    unfold sym ((Nat.mul_le_mul_right oneLeMulOfOneLeOfOneLe (by omega)).trans_lt sd.mapsToMemRep)
  obtain ⟨pm, elimCardEquiv, toAffinePoint_50, hpmImpl, st, hStateLift⟩ := hc' 𝒜 X X' π π' ε v nR N K B Ψ lift ok (by omega)
    (hh _ _ _ (hy _ (by omega) (by omega))) state (sd.addStrictBound_2 (by omega)) (contDiffAtIdentity.trans hΦ)
    sd.indexBound (sd.mulBoundInProof_59 (by nlinarith) (by omega))
  obtain ⟨Y, _, e, hY, hc⟩ := cardGtEquivPerm sym' ε elimCardEquiv hpmImpl
  refine ⟨X, _, ‹_›, fun q => equivPerm_3 ε (pm q) (elimCardEquiv q), toAffinePoint_50, by simpa using hCommState,
    ⟨Y, _, e, hY.trans (Nat.mul_le_mul_right _ (by omega)), hc⟩,
    st.mono (by omega) (by gcongr; omega) (by nlinarith) (Nat.mul_le_mul_right _ (by omega)) le_rfl,
    ?_⟩
  simp only [cardIdentity_57, Nat.cast_mul, Nat.cast_ofNat]
  exact mulLeLam_9 state.valueNonneg_3 hH hCommState (by positivity) (sd.inlLeCard (by omega)) contDiffAtIdentity (by omega) hStateLift

end
end ArithmeticProofFramework.DyadicCycleBound.LevelReduction
