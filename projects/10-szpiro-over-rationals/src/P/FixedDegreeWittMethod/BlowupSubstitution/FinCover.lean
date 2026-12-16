module
public import P.FixedDegreeWittMethod.BlowupSubstitution.Specialises

@[expose] public section

noncomputable section
namespace Arithmetic.WittVectorMethod.NumberFieldSide
open Arithmetic Arithmetic.WittVectorMethod.Core Arithmetic.WittVectorMethod.ArithmeticCondition_3 MvPolynomial NumberField

namespace TreeNatCastNeZeroTheory

theorem resultantLeLog {x : ℤ} {X b : ℕ} (hX : 1 ≤ X) (h : x.natAbs ≤ X ^ b) : intLogHeight x ≤ b * Real.log X := by
  rw [← Real.log_pow]
  refine Real.log_le_log (by positivity) (max_le (one_le_pow₀ (Nat.one_le_cast.2 hX)) ?_)
  rw [← Int.cast_abs, ← Nat.cast_natAbs]
  exact_mod_cast h

theorem treeLog (hT : ModelEmptyCondition) {γ Φ B : Type} {s : ℕ} {𝓖 : ModelInProof γ s Φ B} {c : γ → ℤ}
    {𝓜 : ModelInProof Empty s Φ B} (hs : SpecialisesImpl 𝓖 c 𝓜) {X b κ m J₀ Q N : ℕ} (hc : ∀ g, (c g).natAbs ≤ X ^ b) (hX : 2 ≤ X)
    (hV : HeightLogHeightCondition_3 𝓖 b κ m J₀ Q) (hN : 2 * (J₀ + Q * b ^ 2) ≤ N) {J : ℝ} (hJImpl : N * Real.log X ≤ J) {t : Fin s → ℚ}
    {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {ϑ : L} {w : Nat.Primes → PrImpl L} {β : Nat.Primes → B}
    {τ : L →+* ℂ} {βi : B} (hat : ModelEmptyNumberFieldPermData 𝓜 b t L ϑ) (ht : ∀ i, Height.logHeight₁ (t i) ≤ b * J)
    (hw : ∀ q : Nat.Primes, Over (w q) q ∧ (b < (q : ℕ) → ∀ i, ValuationSubringIdealCondition (w q) (𝓜.val Empty.elim t ϑ (𝓜.fr (β q) i))))
    (hsum : J / b ≤ (∑ᶠ q : Nat.Primes, (pMemIdeal (w q) q (𝓜.val Empty.elim t ϑ (𝓜.primrecGtUnpair_2 (β q))) -
        𝓜.inlEqOne Empty.elim t ϑ (w q) (β q)) * Real.log (q : ℕ)) - Real.log ‖τ (𝓜.val Empty.elim t ϑ (𝓜.primrecGtUnpair_2 βi))‖) :
    ValuationSubmonoidCondition κ m J t := by
  obtain ⟨hH, hP, hvalImpl⟩ := hT 𝓖 c 𝓜 hs
  obtain ⟨-, hfr, -, -, -, -, -, hph⟩ := hs.tree
  have l2Impl : 1 / 2 ≤ Real.log X :=
    le_trans (by linarith [Real.log_two_gt_d9]) (Real.log_le_log two_pos (by exact_mod_cast hX))
  have analyticAtInProof : 0 ≤ Real.log X := by linarith
  have hN' : (2 * (J₀ + Q * b ^ 2) : ℝ) * Real.log X ≤ J :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hN) analyticAtInProof).trans hJImpl
  have a1 : (J₀ : ℝ) * (1 / 2) ≤ J₀ * Real.log X := mul_le_mul_of_nonneg_left l2Impl (Nat.cast_nonneg _)
  have a2 : (Q * b ^ 2 : ℝ) * (1 / 2) ≤ Q * b ^ 2 * Real.log X := mul_le_mul_of_nonneg_left l2Impl (by positivity)
  have a3 : (0 : ℝ) ≤ J₀ := Nat.cast_nonneg _
  have a4Impl : (0 : ℝ) ≤ Q * b ^ 2 := by positivity
  have LatticeSubmoduleCondition : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  have bbImpl : (b : ℝ) ≤ b ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero b
  have root : subInProof_4 c (fun i => (t i : L)) ϑ 𝓖.W = 0 := by
    have := hat.root
    rwa [subInProof_4, Polynomial.eval₂_eq_eval_map, ← (hP L _).2.1, ← Polynomial.eval₂_eq_eval_map] at this
  refine hV J c t b.factorial (by linarith) (fun g => ?_) (hH hat.theoremProved) ht ((hP ℚ t).1 ▸ hat.ne)
    (fun f => (hP ℚ t).2.2 f ▸ hat.sep f) (Int.natCast_ne_zero.2 b.factorial_ne_zero) ?_ L ϑ w β τ βi hat.card
    ((hP L _).2.1 ▸ hat.split.1) (fun f => (hP L _).2.2 f ▸ hat.split.2 f) root (fun q => ⟨(hw q).1, fun h i => ?_⟩) ?_
  · have := mul_le_mul_of_nonneg_left ((resultantLeLog (by omega) (hc g)).trans (mul_le_mul_of_nonneg_right bbImpl analyticAtInProof)) LatticeSubmoduleCondition
    linarith
  · have h₁ : intLogHeight (b.factorial : ℤ) ≤ b * Real.log (b + 1 : ℕ) :=
      resultantLeLog (Nat.succ_pos b) (b.factorial_le_pow.trans (Nat.pow_le_pow_left b.le_succ b))
    have h₂ : Real.log (b + 1 : ℕ) ≤ b := by
      simpa using Real.log_le_sub_one_of_pos (x := (b + 1 : ℕ)) (by positivity)
    have := mul_le_mul_of_nonneg_left (h₁.trans (mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg b))) LatticeSubmoduleCondition
    linarith
  · rw [hvalImpl, hfr]
    exact (hw q).2 (not_le.1 fun hq => h (Int.natCast_dvd_natCast.2 (q.2.dvd_factorial.2 hq))) i
  · simpa only [ModelInProof.inlEqOne, hvalImpl, hfr, hph] using hsum

theorem ptsLeEval {I : Type} [Finite I] (f : I → ℕ) : ∃ N, ∀ i, f i ≤ N :=
  (Set.finite_range f).bddAbove.imp fun _ h i => h ⟨i, rfl⟩

end TreeNatCastNeZeroTheory
open TreeNatCastNeZeroTheory

theorem finCover : ArithmeticSubmoduleMatrixCondition_30 := by
  intro hT hG hV d
  choose 𝒢 fin _ cover using fun (b s : ℕ) (S : Finset (Frame d s)) => hG (ArithmeticSubmoduleMatrixCarrier_2 d s S) S s b
  have : ∀ b s S, Finite (𝒢 b s S) := fun b s S => (fin b s S).to_subtype
  choose κ J₀ Q hQ using fun (b : ℕ) (i : Σ (s : Fin d) (S : Finset (Frame d (s + 1))), 𝒢 (b + 1) (s + 1) S) =>
    hV _ _ _ _ i.2.2.1 (b + 1) (Nat.succ_pos _) b.succ_pos
  choose zilberPinkHeightsIdentity realInProof_51 using fun b => ptsLeEval (κ b)
  choose finrankBound_3 hFieldTermLeMul using fun b m => ptsLeEval fun i => 2 * (J₀ b i m + Q b i m * (b + 1) ^ 2)
  refine ⟨fun b => zilberPinkHeightsIdentity (b - 1), fun b => finrankBound_3 (b - 1), fun G hKMembership_2 s S 𝓜 X b m J t L _ _ _ ϑ w β τ βi hs hsdImpl hdb hX hsmImpl hJImpl hat
    ht hw hsum => ?_⟩
  obtain ⟨s, rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  obtain ⟨𝓖, hCover_6, c, hspImpl, hc⟩ := cover _ _ S X 𝓜 hsmImpl
  obtain ⟨H, H0, HsImpl, expSym_6⟩ := treeLog hT hspImpl hc hX (hQ b ⟨⟨s, hsdImpl⟩, S, 𝓖, hCover_6⟩ m)
    (hFieldTermLeMul b m ⟨⟨s, hsdImpl⟩, S, 𝓖, hCover_6⟩) hJImpl hat ht hw hsum
  exact ⟨H, H0, ⟨HsImpl.1.trans ((realInProof_51 b _).trans (hKMembership_2 (b + 1))), HsImpl.2⟩, expSym_6⟩

end Arithmetic.WittVectorMethod.NumberFieldSide
