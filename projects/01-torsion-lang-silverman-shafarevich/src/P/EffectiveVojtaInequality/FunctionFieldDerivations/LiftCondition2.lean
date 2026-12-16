module
public import P.EffectiveVojtaInequality.DegreeOneTransfer.EffectiveFormLiftCondition
public import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply

@[expose] public section

noncomputable section
namespace Arithmetic.V.EffectiveForm.ModelProximityRelations
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial NumberField Module AbcStatement Arithmetic.WittVectorMethod.RationalPointInProof Arithmetic.V.DegreeOneTransfer
open Arithmetic.modularFormCard (varLocalHeight logDiscr)
open Fintype (card)

namespace LiftCondition_15

theorem submoduleDepBound {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {ν : Type} {k k' : ℕ} (h : k ≤ k') :
    submoduleDep p (fun _ : ν => n) K 1 (k : ℝ) ≤ submoduleDep p (fun _ : ν => n) K 1 (k' : ℝ) := fun _ hQ =>
  depIffSupport.2 fun b hb => (depIffSupport.1 hQ b hb).trans (Nat.cast_le.2 h)

theorem unfoldSubmoduleLe {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {ι κ : Type} {k k' : ℕ}
    (r : Pt p κ (idealMvPowerSeries K fun _ : ι => n)) (h : k ≤ k') : submoduleInProof_15 p K n k r ≤ submoduleInProof_15 p K n k' r :=
  Submodule.map_mono (inf_le_inf_left _ (submoduleDepBound h))

theorem denNum_2 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {α β σ : Type}
    {den : MvPolynomial α (WittVector p K)} {num : β → MvPolynomial α (WittVector p K)} {e : σ → α} {u : α}
    {τ : α ⊕ β → ℝ} {γ : ℝ} {a a' κ E k k' : ℕ} (h : SubmoduleDenCondition p K n den num e u τ γ a a' κ E k) (hk : k ≤ k') :
    SubmoduleDenCondition p K n den num e u τ γ a a' κ E k' := by
  obtain ⟨𝒳, h1, h2, h3, H, hH0, hLogHeightEqLogHeightNonneg, hH⟩ := h
  refine ⟨𝒳, h1.trans (submoduleDepBound hk), h2, fun Q hQ => ?_, H, hH0, hLogHeightEqLogHeightNonneg,
    SetLike.le_def.1 (mul_le_mul' (sup_le_sup_left (unfoldSubmoduleLe _ hk) _) (submoduleDepBound hk)) hH⟩
  obtain ⟨B, hB, hB'⟩ := h3 Q hQ
  exact ⟨B, submoduleDepBound hk hB, SetLike.le_def.1 (mul_le_mul' (unfoldSubmoduleLe _ hk) (submoduleDepBound hk)) hB'⟩

theorem denNum_8 {γ α β F : Type} [Field F] [NumberField F] {den : MvPolynomial (γ ⊕ α) ℤ}
    {num : β → MvPolynomial (γ ⊕ α) ℤ} {k k' : ℕ} {ρ J : ℝ} {c : γ → 𝓞 F} {z : α ⊕ β → 𝓞 F} {τ : α ⊕ β → ℝ}
    {M : ℤ} (h : NumberFieldDenMvPolynomialCofData den num k ρ J c z τ M) (hk : k ≤ k') (hJImpl : 0 ≤ J) :
    NumberFieldDenMvPolynomialCofData den num k' ρ J c z τ M where
  discr := h.discr
  small := h.small
  size l := ⟨(h.size l).1, (h.size l).2.trans (Nat.cast_le.2 hk)⟩
  denNeZero := h.denNeZero
  rel := h.rel
  modulus := ⟨h.modulus.1, h.modulus.2.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hk) hJImpl)⟩

theorem boundedDegree {g g' : ℕ} {ν : Type} {P : MvPolynomial ν ℤ} (h : Bounded g P) (hg : g ≤ g') :
    Bounded g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

theorem valueNonneg_7 {F : Type} [Field F] [NumberField F] (x : 𝓞 F) : 0 ≤ varLocalHeight x :=
  Real.log_nonneg (le_max_left _ _)

theorem oneBound_5 (F : Type) [Field F] [NumberField F] : 1 ≤ logDiscr F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have := Real.log_nonneg h
  unfold logDiscr
  linarith

end LiftCondition_15

open LiftCondition_15 in
theorem liftCondition_46 : LiftCondition_15 := by
  intro G G' hG numBoundInProof bound filterInProof_2 γ α β σ _ _ _ _ den num e u n k d κ g r hn hk hg hden hnum hr
  classical
  have hdegImpl : ∀ (R : Type) [CommRing R] (c : γ → R), (specialize c den).totalDegree ≤ g :=
    (bound γ α den g hden).1
  have coeffInProof_54 : ∀ l (R : Type) [CommRing R] (c : γ → R), (specialize c (num l)).totalDegree ≤ g :=
    fun l => (bound γ α (num l) g (hnum l)).1
  obtain ⟨t, ht, mulIdentity_19⟩ := numBoundInProof n g hn
  set a : ℕ := k * (d * k * t + 1) with ha
  obtain ⟨E, k', naturalInProof_42, hk'⟩ := mulIdentity_19 k κ a
  set g' : ℕ := g + 2 * a + G (n + g + k + κ + a) with hg'
  have hgg : g ≤ g' := by omega
  have hsize : n + max k k' + d + a + a + κ + E + card γ + card α + card β + card σ ≤ g' := by
    have : max k k' ≤ k + k' := max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
    omega
  have hr' : 1 ≤ (g' : ℝ) * r := by
    have hr0 : 0 ≤ r := by
      by_contra hneg
      have : (g : ℝ) * r ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (not_le.1 hneg).le
      linarith
    exact hr.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hgg) hr0)
  obtain ⟨ρ, hρ, hmainImpl⟩ := filterInProof_2 γ α β σ den num e u n (max k k') d a a κ E g' r hn hsize
    (boundedDegree hden hgg) (fun l => boundedDegree (hnum l) hgg) hr'
  have kInProof : 0 < ρ := by
    by_contra hneg
    have : (G g' : ℝ) * ρ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (not_lt.1 hneg)
    linarith
  have hFInProof : G g' ≤ G' g := by
    have h0 : g ≤ G^[0] g := le_rfl
    have hn1 : n ≤ G^[0] g := by simp; omega
    have hk1Impl : k ≤ G^[0] g := by simp; omega
    have hd1Impl : d ≤ G^[0] g := by simp; omega
    have hOneStrictBound_3 : κ ≤ G^[0] g := by simp; omega
    have hng : n + g ≤ G^[1] g := hG.1.add_memInProof hn1 h0
    have ht2Impl : t ≤ G^[2] g := ht.trans (hG.1.powBoundInProof_4 hng)
    have hdk : d * k ≤ G^[1] g := hG.1.mulLeMax hd1Impl hk1Impl
    have hPowIdentity_834 : d * k * t ≤ G^[3] g := hG.1.mulLeMax (hG.1.up hdk (by norm_num)) ht2Impl
    have honeImpl : 1 ≤ G^[3] g := hG.1.up (i := 0) (show 1 ≤ g by omega) (by norm_num)
    have hPowEqAddMem_13 : d * k * t + 1 ≤ G^[4] g := hG.1.add_memInProof hPowIdentity_834 honeImpl
    have hPowIdentity_35 : a ≤ G^[5] g := hG.1.mulLeMax (hG.1.up hk1Impl (by norm_num)) hPowEqAddMem_13
    have hInrMembership : n + g + k ≤ G^[2] g := hG.1.add_memInProof (hG.1.up hng (by norm_num)) (hG.1.up hk1Impl (by norm_num))
    have hsum2 : n + g + k + κ ≤ G^[3] g := hG.1.add_memInProof hInrMembership (hG.1.up hOneStrictBound_3 (by norm_num))
    have hCardEqStabilizer : n + g + k + κ + a ≤ G^[6] g := hG.1.add_memInProof (hG.1.up hsum2 (by norm_num)) hPowIdentity_35
    have hMvPolynomialEqZero : G (n + g + k + κ + a) ≤ G^[7] g := hG.1.powBoundInProof_4 hCardEqStabilizer
    have htwo : 2 ≤ G^[5] g :=
      hG.1.up (i := 1) (show 2 ≤ G g by have := hG.1.addBound_4 g; omega) (by norm_num)
    have h2aImpl : 2 * a ≤ G^[6] g := hG.1.mulLeMax htwo hPowIdentity_35
    have hPowEqAddMem_5 : g + 2 * a ≤ G^[7] g := hG.1.add_memInProof (hG.1.up h0 (by norm_num)) h2aImpl
    have hPowEqAddMem_2 : g' ≤ G^[8] g := hG.1.add_memInProof hPowEqAddMem_5 hMvPolynomialEqZero
    exact hG.le (hG.1.powBoundInProof_4 hPowEqAddMem_2) (by norm_num)
  refine ⟨ρ, hρ.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hFInProof) kInProof.le),
    fun F _ _ hd J γ' c z τ M hP hγ hnorm hfam => ?_⟩
  have hJImpl : 0 < J := pos_of_mul_pos_right (lt_of_lt_of_le one_pos ((oneBound_5 F).trans hP.discr)) kInProof.le
  have hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ (k : ℝ) := fun l => by
    refine ⟨?_, (hP.size l).2⟩
    have h0 : 0 ≤ τ l * J := (valueNonneg_7 (z l)).trans (hP.size l).1
    by_contra hneg
    nlinarith [not_le.1 hneg]
  have hk0Impl : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
  refine hmainImpl F hd J ((a : ℝ) * γ' + (k : ℝ) * (t : ℝ)) c z τ M (denNum_8 hP (le_max_left _ _) hJImpl.le)
    (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hγ) (by positivity)) ?_ ?_
  · have key : ((d : ℝ) * ((a : ℝ) * γ' + (k : ℝ) * (t : ℝ)) + 1) * J =
        (a : ℝ) * (((d : ℝ) * γ' + 1 / (k : ℝ)) * J) := by
      rw [ha]
      push_cast
      field_simp
      ring
    rw [key]
    exact mul_le_mul_of_nonneg_left hnorm (Nat.cast_nonneg _)
  · intro p _ hp hPDvdM s hProdEqDerivation
    exact denNum_2 (hk' p (ResidueGeometry.PrimeFieldClosure p) α β σ (specialize (s ∘ c) den)
      (fun l => specialize (s ∘ c) (num l)) e u τ γ' (k : ℝ) (hdegImpl _ _) (fun l => coeffInProof_54 l _ _) hProdEqDerivation hτ
      (hfam p (lt_of_le_of_lt (le_max_left _ _) hp) hPDvdM s)) (le_max_right _ _)

end Arithmetic.V.EffectiveForm.ModelProximityRelations
