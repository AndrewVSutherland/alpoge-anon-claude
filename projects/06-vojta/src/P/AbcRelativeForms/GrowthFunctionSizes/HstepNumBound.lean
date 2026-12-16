module
public import P.AbcRelativeForms.GrowthFunctionSizes.ArithmeticCondition

@[expose] public section

noncomputable section
namespace Arithmetic.V.GrowthSteps
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials NumberField Module AbcStatement Arithmetic.WittVectorMethod.RationalPointInProof Arithmetic.V.DegreeOneTransfer
open Arithmetic.V.EffectiveForm
open Arithmetic.V.EffectiveForm.ModelProximityRelations
open Arithmetic.modularFormCard (varLocalHeight logDiscr)
open Fintype (card)

private theorem MonotoneCondition.powLeExp_8 {a : ℕ} {G : ℕ → ℕ} (hG : MonotoneCondition a G) (x : ℕ) :
    (x + 2) ^ 4 ≤ G x := by
  have h1 : (x + 2) ^ 4 ≤ (a + x + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
  have h2 : (a + x + 2) ^ 4 ≤ (a + x + 2) ^ (a + 10) ^ 2 :=
    Nat.pow_le_pow_right (by omega)
      (le_trans (by norm_num) (Nat.pow_le_pow_left (Nat.le_add_left 10 a) 2))
  exact h1.trans (h2.trans (hG.2 x))

private theorem MonotoneCondition.mulBoundInProof_26 {a : ℕ} {G : ℕ → ℕ} (hG : MonotoneCondition a G) (x : ℕ) : 4 * x ≤ G x := by
  have h := hG.powLeExp_8 x
  have h2 : (x + 2) ^ 2 ≤ (x + 2) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h3 : 4 * x ≤ (x + 2) ^ 2 := by nlinarith [Nat.zero_le x]
  omega

private theorem boundedDegree {ι : Type} {P : MvPolynomial ι ℤ} {g g' : ℕ} (h : Bounded g P)
    (hg : g ≤ g') : Bounded g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

private theorem submoduleDepBound {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {ν : Type}
    {k k' : ℕ} (h : k ≤ k') :
    submoduleDep p (fun _ : ν => n) K 1 (k : ℝ) ≤ submoduleDep p (fun _ : ν => n) K 1 (k' : ℝ) := fun _ hQ =>
  depIffSupport.2 fun b hb => (depIffSupport.1 hQ b hb).trans (Nat.cast_le.2 h)

private theorem unfoldSubmoduleLe {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {ι κ : Type}
    {k k' : ℕ} (r : Pt p κ (idealMvPowerSeries K fun _ : ι => n)) (h : k ≤ k') :
    submoduleInProof_15 p K n k r ≤ submoduleInProof_15 p K n k' r :=
  Submodule.map_mono (inf_le_inf_left _ (submoduleDepBound h))

private theorem denNum_2 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {α β σ : Type}
    {den : MvPolynomial α (WittVector p K)} {num : β → MvPolynomial α (WittVector p K)} {e : σ → α}
    {u : α} {τ : α ⊕ β → ℝ} {γ : ℝ} {a a' κ E k k' : ℕ}
    (h : SubmoduleDenCondition p K n den num e u τ γ a a' κ E k) (hk : k ≤ k') :
    SubmoduleDenCondition p K n den num e u τ γ a a' κ E k' := by
  obtain ⟨𝒳, h1, h2, h3, H, hH0, hLogHeightEqLogHeightNonneg, hH⟩ := h
  refine ⟨𝒳, h1.trans (submoduleDepBound hk), h2, fun Q hQ => ?_, H, hH0, hLogHeightEqLogHeightNonneg,
    SetLike.le_def.1 (mul_le_mul' (sup_le_sup_left (unfoldSubmoduleLe _ hk) _) (submoduleDepBound hk)) hH⟩
  obtain ⟨B, hB, hB'⟩ := h3 Q hQ
  exact ⟨B, submoduleDepBound hk hB,
    SetLike.le_def.1 (mul_le_mul' (unfoldSubmoduleLe _ hk) (submoduleDepBound hk)) hB'⟩

private theorem denNum_8 {γ α β F : Type} [Field F] [NumberField F]
    {den : MvPolynomial (γ ⊕ α) ℤ} {num : β → MvPolynomial (γ ⊕ α) ℤ} {k k' : ℕ} {ρ J : ℝ}
    {c : γ → 𝓞 F} {z : α ⊕ β → 𝓞 F} {τ : α ⊕ β → ℝ} {M : ℤ}
    (h : NumberFieldDenMvPolynomialCofData den num k ρ J c z τ M) (hk : k ≤ k') (hJImpl : 0 ≤ J) :
    NumberFieldDenMvPolynomialCofData den num k' ρ J c z τ M where
  discr := h.discr
  small := h.small
  size l := ⟨(h.size l).1, (h.size l).2.trans (Nat.cast_le.2 hk)⟩
  denNeZero := h.denNeZero
  rel := h.rel
  modulus := ⟨h.modulus.1, h.modulus.2.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hk) hJImpl)⟩

private theorem oneLeLogDiscr_3 (F : Type) [Field F] [NumberField F] : 1 ≤ logDiscr F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have := Real.log_nonneg h
  simp only [Arithmetic.modularFormCard.logDiscr]
  linarith

theorem hstepNumBound : EffectiveFormExplicitInequalities := by
  intro a G G' hstepImpl numBoundInProof bound filterInProof_2 γ α β σ _ _ _ _ den num e u n k d κ g Q r hσ hn hk hg
    hden hnum hr
  classical
  have hG := hstepImpl.1
  have hmono := hG.1
  have hNdImpl := (bound γ α den g hden).1
  have hNl := fun l => (bound γ α (num l) g (hnum l)).1
  obtain ⟨t, ht, hkill⟩ := numBoundInProof n g hn
  set A : ℕ := k * (d * k * t + 1) with hA
  obtain ⟨E, k', naturalInProof_42, hk'⟩ := hkill k κ A
  set valuationLtIsAlgebraic : ℕ := g + (E + k') + 2 * A with hgs
  have hmax : max k k' ≤ k + k' := max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
  have hsize : n + max k k' + d + A + A + κ + E + card γ + card α + card β + card σ ≤ valuationLtIsAlgebraic := by
    omega
  obtain ⟨ρ, hρ, hmainImpl⟩ := filterInProof_2 γ α β σ den num e u n (max k k') d A A κ E valuationLtIsAlgebraic Q r hσ hn hsize
    (boundedDegree hden (by omega)) (fun l => boundedDegree (hnum l) (by omega)) hr
  have hg1 : 2 * g ≤ G g := by have := hG.mulBoundInProof_26 g; omega
  have ht2Impl : t ≤ G (G g) := ht.trans (hmono (by omega))
  have hg2 : g ≤ G (G g) := by
    have h1 := hG.mulBoundInProof_26 g
    have h2 := hG.mulBoundInProof_26 (G g)
    omega
  have hA3 : A ≤ G (G (G g)) := by
    refine le_trans ?_ (hG.powLeExp_8 _)
    have hk2Impl : k ≤ G (G g) := by omega
    have hd2Impl : d ≤ G (G g) := by omega
    have h1 : d * k * t ≤ G (G g) * G (G g) * G (G g) :=
      Nat.mul_le_mul (Nat.mul_le_mul hd2Impl hk2Impl) ht2Impl
    have h2 : A ≤ G (G g) * (G (G g) * G (G g) * G (G g) + 1) :=
      Nat.mul_le_mul hk2Impl (by omega)
    refine h2.trans ?_
    set y := G (G g)
    nlinarith [Nat.zero_le y, Nat.zero_le (y * y), Nat.zero_le (y * y * y)]
  have hg3 : g ≤ G (G (G g)) := hg2.trans (by have := hG.mulBoundInProof_26 (G (G g)); omega)
  have hAddEqHmono : E + k' ≤ G (G (G (G (G g)))) := by
    refine naturalInProof_42.trans (hmono ?_)
    have := hG.mulBoundInProof_26 (G (G (G g)))
    omega
  have hPosOfMulPosRight : valuationLtIsAlgebraic ≤ G (G (G (G (G (G g))))) := by
    have h4 := hG.mulBoundInProof_26 (G (G (G g)))
    have h5 := hG.mulBoundInProof_26 (G (G (G (G g))))
    have h6Impl := hG.mulBoundInProof_26 (G (G (G (G (G g)))))
    omega
  have coefficientNormInProof_5 : G valuationLtIsAlgebraic ≤ G' g := by
    refine (hmono hPosOfMulPosRight).trans ?_
    refine le_trans ?_ (hstepImpl.2 g)
    have h8Impl := hG.mulBoundInProof_26 (G (G (G (G (G (G (G g)))))))
    have h7 := hG.mulBoundInProof_26 (G (G (G (G (G (G g))))))
    have h9Impl := hG.mulBoundInProof_26 (G (G (G (G (G (G (G (G g))))))))
    have intermediateFieldIndepConditionMap : G^[9] g = G (G (G (G (G (G (G (G (G g)))))))) := by
      simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [intermediateFieldIndepConditionMap]
    omega
  have hQ : (0 : ℝ) < ((Q : ℝ) + 2) ^ G valuationLtIsAlgebraic := by positivity
  have kInProof : 0 < ρ := pos_of_mul_pos_right (lt_of_lt_of_le one_pos hρ) hQ.le
  refine ⟨ρ, hρ.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg Q : (0 : ℝ) ≤ Q)]) coefficientNormInProof_5) kInProof.le), ?_⟩
  intro F _ _ hd J γ' c z τ M hP hγ hnorm hfam
  have hJImpl : 0 < J :=
    pos_of_mul_pos_right (lt_of_lt_of_le one_pos ((oneLeLogDiscr_3 F).trans hP.discr)) kInProof.le
  have hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ (k : ℝ) := fun l => by
    refine ⟨?_, (hP.size l).2⟩
    have h0 : 0 ≤ τ l * J := (Real.log_nonneg (le_max_left _ _)).trans (hP.size l).1
    by_contra hneg
    nlinarith [not_le.1 hneg]
  have hk0Impl : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
  refine hmainImpl F hd J ((A : ℝ) * γ' + (k : ℝ) * (t : ℝ)) c z τ M
    (denNum_8 hP (le_max_left _ _) hJImpl.le)
    (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hγ) (by positivity)) ?_ ?_
  · have key : ((d : ℝ) * ((A : ℝ) * γ' + (k : ℝ) * (t : ℝ)) + 1) * J =
        (A : ℝ) * (((d : ℝ) * γ' + 1 / (k : ℝ)) * J) := by
      rw [hA]
      push_cast
      field_simp
      ring
    rw [key]
    exact mul_le_mul_of_nonneg_left hnorm (Nat.cast_nonneg _)
  · intro p _ hp hPDvdM s hProdEqDerivation
    exact denNum_2 (hk' p (ResidueGeometry.PrimeFieldClosure p) α β σ (specialize (s ∘ c) den)
      (fun l => specialize (s ∘ c) (num l)) e u τ γ' (k : ℝ) (hNdImpl _ _) (fun l => hNl l _ _) hProdEqDerivation
      hτ (hfam p (lt_of_le_of_lt (le_max_left _ _) hp) hPDvdM s)) (le_max_right _ _)

end Arithmetic.V.GrowthSteps
