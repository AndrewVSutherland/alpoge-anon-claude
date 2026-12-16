module
public import P.EffectiveVojtaInequality.DegreeOneTransfer.Specialize

@[expose] public section

noncomputable section
namespace Arithmetic.V.DegreeOneTransfer
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial NumberField Module AbcStatement Arithmetic.WittVectorMethod.RationalPointInProof
open Arithmetic.modularFormCard (varLocalHeight logDiscr)

private theorem submoduleDepBound {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {ν : Type} {k k' : ℕ} (h : k ≤ k') :
    submoduleDep p (fun _ : ν => n) K 1 (k : ℝ) ≤ submoduleDep p (fun _ : ν => n) K 1 (k' : ℝ) := fun _ hQ =>
  depIffSupport.2 fun b hb => (depIffSupport.1 hQ b hb).trans (Nat.cast_le.2 h)

private theorem unfoldSubmoduleLe {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {ι κ : Type} {k k' : ℕ}
    (r : Pt p κ (idealMvPowerSeries K fun _ : ι => n)) (h : k ≤ k') : submoduleInProof_15 p K n k r ≤ submoduleInProof_15 p K n k' r :=
  Submodule.map_mono (inf_le_inf_left _ (submoduleDepBound h))

private theorem SubmoduleDenCondition.mono {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {α β σ : Type}
    {den : MvPolynomial α (WittVector p K)} {num : β → MvPolynomial α (WittVector p K)} {e : σ → α} {u : α}
    {τ : α ⊕ β → ℝ} {γ : ℝ} {a a' κ E k k' : ℕ} (h : SubmoduleDenCondition p K n den num e u τ γ a a' κ E k) (hk : k ≤ k') :
    SubmoduleDenCondition p K n den num e u τ γ a a' κ E k' := by
  obtain ⟨𝒳, h1, h2, h3, H, hH0, hLogHeightEqLogHeightNonneg, hH⟩ := h
  refine ⟨𝒳, h1.trans (submoduleDepBound hk), h2, fun Q hQ => ?_, H, hH0, hLogHeightEqLogHeightNonneg,
    SetLike.le_def.1 (mul_le_mul' (sup_le_sup_left (unfoldSubmoduleLe _ hk) _) (submoduleDepBound hk)) hH⟩
  obtain ⟨B, hB, hB'⟩ := h3 Q hQ
  exact ⟨B, submoduleDepBound hk hB, SetLike.le_def.1 (mul_le_mul' (unfoldSubmoduleLe _ hk) (submoduleDepBound hk)) hB'⟩

private theorem NumberFieldDenMvPolynomialCofData.mono {γ α β F : Type} [Field F] [NumberField F] {den : MvPolynomial (γ ⊕ α) ℤ}
    {num : β → MvPolynomial (γ ⊕ α) ℤ} {k k' : ℕ} {ρ J : ℝ} {c : γ → 𝓞 F} {z : α ⊕ β → 𝓞 F} {τ : α ⊕ β → ℝ}
    {M : ℤ} (h : NumberFieldDenMvPolynomialCofData den num k ρ J c z τ M) (hk : k ≤ k') (hJImpl : 0 ≤ J) :
    NumberFieldDenMvPolynomialCofData den num k' ρ J c z τ M where
  discr := h.discr
  small := h.small
  size l := ⟨(h.size l).1, (h.size l).2.trans (Nat.cast_le.2 hk)⟩
  denNeZero := h.denNeZero
  rel := h.rel
  modulus := ⟨h.modulus.1, h.modulus.2.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hk) hJImpl)⟩

theorem bGtNumBound : BirationalDataCondition_6 := by
  intro bGt numBoundInProof bound filterInProof_2 γ α β σ _ _ _ _ den num e u n k d κ hn hk r hr
  classical
  obtain ⟨argInProof_2, hNdImpl, -⟩ := bound γ α den
  choose idealInProof_8 hNl _ using fun l => bound γ α (num l)
  obtain ⟨t, ht⟩ := numBoundInProof n (argInProof_2 + ∑ l, idealInProof_8 l) hn
  set a : ℕ := k * (d * k * t + 1) with ha
  obtain ⟨E, k', hk'⟩ := ht k κ a
  obtain ⟨ρ, hρ, hmainImpl⟩ := filterInProof_2 γ α β σ den num e u n (max k k') d a a κ E hn r hr
  refine ⟨ρ, hρ, fun F _ _ hd J γ' c z τ M hP hγ hnorm hfam => ?_⟩
  have hJImpl : 0 < J := pos_of_mul_pos_right (lt_of_lt_of_le one_pos ((bGt F).1.trans hP.discr)) hρ.le
  have hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ (k : ℝ) := fun l => by
    refine ⟨?_, (hP.size l).2⟩
    have h0 : 0 ≤ τ l * J := ((bGt F).2 (z l) (z l)).2.2.2.1.trans (hP.size l).1
    by_contra hneg
    nlinarith [not_le.1 hneg]
  have hk0Impl : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
  refine hmainImpl F hd J ((a : ℝ) * γ' + (k : ℝ) * (t : ℝ)) c z τ M (hP.mono (le_max_left _ _) hJImpl.le)
    (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hγ) (by positivity)) ?_ ?_
  · have key : ((d : ℝ) * ((a : ℝ) * γ' + (k : ℝ) * (t : ℝ)) + 1) * J =
        (a : ℝ) * (((d : ℝ) * γ' + 1 / (k : ℝ)) * J) := by
      rw [ha]
      push_cast
      field_simp
      ring
    rw [key]
    exact mul_le_mul_of_nonneg_left hnorm (Nat.cast_nonneg _)
  · intro p _ hp hPDvdM s hden
    have hsum : ∀ l, idealInProof_8 l ≤ argInProof_2 + ∑ l, idealInProof_8 l := fun l =>
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)).trans (Nat.le_add_left _ _)
    exact (hk' p (ResidueGeometry.PrimeFieldClosure p) α β σ (specialize (s ∘ c) den) (fun l => specialize (s ∘ c) (num l)) e u τ γ'
      (k : ℝ) ((hNdImpl _ _).trans (Nat.le_add_right _ _)) (fun l => (hNl l _ _).trans (hsum l)) hden hτ
      (hfam p (lt_of_le_of_lt (le_max_left _ _) hp) hPDvdM s)).mono (le_max_right _ _)

end Arithmetic.V.DegreeOneTransfer
