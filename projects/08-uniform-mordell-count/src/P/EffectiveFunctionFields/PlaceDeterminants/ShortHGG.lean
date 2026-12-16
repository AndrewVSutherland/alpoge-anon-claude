module
public import P.EffectiveFunctionFields.PlaceDeterminants.BoundConditionCondition
public import P.EffectiveFunctionFields.PlaceDeterminants.DetElimCondition
public import P.EffectiveVojtaInequality.IteratedDerivatives.MvPolynomialIdentity
public import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply

@[expose] public section

noncomputable section
namespace Arithmetic.V.EffectiveLogDerivatives.PlaceDeterminants
open AbcStatement Module Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveForm.Field Arithmetic.V.UltrafilterLogDerivatives Arithmetic.V.EffectiveLogDerivatives
open Arithmetic.V.UltrafilterLogDerivatives.PlaceDeterminants (surjectiveIffValuation NumberFieldPlaceCondition)
open Matrix

private theorem boundedDegree {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded g P)
    (hg : g ≤ g') : Bounded g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

private theorem algOfSize {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ}
    (h : AlgOfSize g y x) (hg : g ≤ g') : AlgOfSize g' y x := by
  obtain ⟨H, hH, hb, hz⟩ := h
  exact ⟨H, hH, boundedDegree hb hg, hz⟩

private theorem sizeDim (X : EtaleCoordinates) {g e e' : ℕ} {J : ℝ} (h : X.IntermediateFieldValMaskMaskData g e J) (he : e' ≤ e) :
    X.IntermediateFieldValMaskMaskData g e' J := by
  obtain ⟨h1, h2, ⟨h3, h4⟩, h5⟩ := h
  have heImpl : (e' : ℝ) ≤ e := by exact_mod_cast he
  refine ⟨h1, h2, ⟨heImpl.trans h3, fun k => le_trans ?_ (h4 k)⟩,
    fun f hf => h5 f (algOfSize hf he)⟩
  have h0 : 0 ≤ ht (X.z.val (X.c k)) := div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  exact mul_le_mul_of_nonneg_right heImpl h0

private theorem arithmeticMem_2 {G G' : ℕ → ℕ} (hGG' : Lift G G') (bGt : SizeCalculus.ModelCondition G) (X : EtaleCoordinates)
    {g : ℕ} {J : ℝ} (pNat_3 : X.IntermediateFieldValMaskMaskData g (G' g) J) (d : Derivation ℚ X.K X.K) {f : X.K}
    (hf : AlgOfSize g X.y f) (hd : AlgOfSize (G g) X.y (d f)) : d f / f ∈ X.z.A := by
  let B : FieldCharZeroCharZeroQuotData := { K := X.K, τ := Fin X.m ⊕ Fin X.s, y := X.y, indep := pNat_3.1.indep }
  have hG := hGG'.1
  have hf' : AlgOfSize (G g) X.y f := algOfSize hf (hG.bLePow 1 g)
  have hinv : AlgOfSize (G (G g)) X.y f⁻¹ := (bGt.1 B (G g) f f hf' hf').2.2.2.1
  have hd' : AlgOfSize (G (G g)) X.y (d f) := algOfSize hd (hG.bLePow 1 (G g))
  have hq : AlgOfSize (G (G (G g))) X.y (d f * f⁻¹) := (bGt.1 B (G (G g)) _ _ hd' hinv).2.1
  rw [div_eq_mul_inv]
  exact pNat_3.2.2.2 _ (algOfSize hq (hGG'.le (i := 3) le_rfl (by norm_num)))

private theorem powLeExp_37 {G G' : ℕ → ℕ} (hGG' : Lift G G') {r g : ℕ} (hr : r ≤ g) :
    (r : ℝ) * 3 ^ r ≤ Real.exp (G' g) := by
  have hG := hGG'.1
  have hr2Impl : r ≤ G^[2] g := hr.trans (hG.bLePow 2 g)
  have h3 : 3 ≤ G^[2] g := le_trans (by norm_num) (hG.powBoundInProof_7 g)
  have hp : 3 ^ r ≤ G^[3] g := hG.derivIdealSheafIterate_pow_le h3 hr2Impl
  have hr3Impl : r ≤ G^[3] g := hG.up hr2Impl (by norm_num)
  have hn : r * 3 ^ r ≤ G' g := hGG'.le (hG.mulLeMax hr3Impl hp) (by norm_num)
  have hn' : (r : ℝ) * 3 ^ r ≤ G' g := by exact_mod_cast hn
  linarith [Real.add_one_le_exp (G' g : ℝ)]

theorem shortHGG : LiftBoundConditionCondition := by
  intro maximalIdealEqLog short G G' hGG' bGt deriv shortHGG_2 X E Φ r g v Λ J pNat_3 hlevel transcendentalAlgebraMap_9
  classical
  have hderImpl := deriv X g (Fin r) v pNat_3.1 transcendentalAlgebraMap_9
  have hr : r ≤ g := by
    have h1 := hderImpl.1
    have h2 := pNat_3.1.card_le
    rw [Fintype.card_fin] at h1
    omega
  have hSizeDimIdentity : X.IntermediateFieldValMaskMaskData g (G g) J := sizeDim X pNat_3 (hGG'.le (i := 1) le_rfl (by norm_num))
  have hvol := fun w => ((shortHGG_2 X E Φ g (Fin r) v J hSizeDimIdentity hlevel transcendentalAlgebraMap_9).1 w).1
  set x : Φ → Fin r → ℚ := fun f => X.row v f with hx
  set R : Option Nat.Primes → Φ → Fin r → ℚ :=
    fun w f => if X.CharZeroCondition_4 E w f then X.row v f else 0 with hR
  have hIdealEqPosOfNeZero : ∀ w, 0 < addLeCard (surjectiveIffValuation w) (R w) := fun w => hvol w
  have castAddInProof_7 : ∀ w f, R w f = x f ∨ R w f = 0 := fun w f => by
    by_cases h : X.CharZeroCondition_4 E w f
    · left; simp only [hR, hx, h, ↓reduceIte]
    · right; simp only [hR, h, ↓reduceIte]
  have key := PlaceDeterminants.SubmoduleCondition_12.sumIdentityAbsurd maximalIdealEqLog short x R castAddInProof_7 hIdealEqPosOfNeZero (Real.exp_pos (-Λ))
    (Finset.prod_pos fun p _ => (x p.1 p.2).den_pos)
    (fun f a => PlaceDeterminants.NatLtOneIffEqOneOfDvdTheory.denEqOne_3 (Finset.dvd_prod_of_mem
      (fun p : Φ × Fin r => (x p.1 p.2).den) (Finset.mem_univ (f, a))))
    (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _))
    (fun f a => le_add_of_nonneg_of_le zero_le_one (Finset.single_le_sum
      (f := fun p : Φ × Fin r => |(x p.1 p.2 : ℝ)|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ (f, a))))
  rcases key with ⟨θ, hValuePos_26, hθ, -⟩ | ⟨e, P, he0, he, -⟩
  · left
    refine ⟨θ, hValuePos_26, fun w => ?_⟩
    obtain ⟨fr, c, hdetImpl, hc, hsum⟩ := hθ w
    have hallImpl : ∀ k, X.CharZeroCondition_4 E w (fr k) := fun k => by
      by_contra hk
      exact hdetImpl (Matrix.det_eq_zero_of_row_eq_zero k fun a => by simp [hR, hk])
    have mulLeAdd : ∀ k a, R w (fr k) a = X.row v (fr k) a := fun k a => by
      simp only [hR, hallImpl k, ↓reduceIte]
    refine ⟨fun k => (fr k : X.K), c, fun k => ⟨(fr k).2, hallImpl k, ?_⟩, ?_, fun a => ?_⟩
    · have h1 := hc k
      rcases w with _ | q
      · simpa [bound] using h1
      · simpa [bound] using h1
    · intro h0
      apply hdetImpl
      have hmem : ∀ a i, v a (fr i : X.K) / (fr i : X.K) ∈ X.z.A := fun a i =>
        arithmeticMem_2 hGG' bGt X pNat_3 (v a) (hlevel.1.2 _ (fr i).2)
          (hderImpl.2.1 a _ (hlevel.1.2 _ (fr i).2))
      have e1 := Arithmetic.Variants.LogDerivativeLemmas.WronskianSimpleTheory.detEqMatrix X.z
        (Matrix.of fun a i => v a (fr i : X.K) / (fr i : X.K)) fun a i => hmem a i
      have e2 : (Matrix.of fun b a => R w (fr b) a) =
          ((Matrix.of fun a i => v a (fr i : X.K) / (fr i : X.K)).map X.z.val)ᵀ := by
        ext b a
        rw [Matrix.of_apply, mulLeAdd]
        rfl
      rw [e2, Matrix.det_transpose, ← e1]
      have h0Impl : (Matrix.of fun a i => v a (fr i : X.K) / (fr i : X.K)).det = 0 := h0
      rw [h0Impl]
      exact Arithmetic.Variants.LogDerivativeLemmas.WronskianSimpleTheory.valueEqZero_2 X.z
    · rw [hsum a]
      simp only [mulLeAdd]
  · right
    refine ⟨eᵀ, by rwa [Matrix.det_transpose], fun w f hf halImpl a => ?_⟩
    have e1 : (eᵀ *ᵥ X.row v f) a = ∑ b, R w ⟨f, hf⟩ b * e b a := by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, hR, halImpl, ↓reduceIte]
      exact Finset.sum_congr rfl fun b _ => mul_comm _ _
    rw [e1]
    refine (he w ⟨f, hf⟩ a).trans ?_
    rcases w with _ | q
    · simp only [Option.elim, bound]
      rw [Real.exp_add, div_eq_mul_inv, ← Real.exp_neg, neg_neg, mul_comm (Real.exp Λ)]
      exact mul_le_mul_of_nonneg_right (powLeExp_37 hGG' hr) (Real.exp_pos _).le
    · simp [bound]

end Arithmetic.V.EffectiveLogDerivatives.PlaceDeterminants
