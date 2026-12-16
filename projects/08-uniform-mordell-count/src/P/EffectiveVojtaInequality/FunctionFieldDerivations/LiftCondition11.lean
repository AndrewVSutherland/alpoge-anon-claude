module
public import P.EffectiveVojtaInequality.FunctionFieldDerivations.Sized

@[expose] public section

noncomputable section
namespace Arithmetic.V.EffectiveForm.Field
open AbcStatement NumberField Height MvPolynomial Module

namespace LiftCondition_52

theorem mulLePow_3 {G : ℕ → ℕ} (hG : ValuationCondition G) (b : ℕ) : b ≤ G b :=
  ((Nat.le_add_right b 2).trans (Nat.le_self_pow (by omega) (b + 2))).trans (hG.2 b)

theorem mulBoundInProof_502 {G : ℕ → ℕ} (hG : ValuationCondition G) (b : ℕ) : 3 * b ≤ G b := by
  have h1 : 3 * b ≤ (b + 2) ^ 2 := by nlinarith
  have h2 : (b + 2) ^ 2 ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  exact h1.trans (h2.trans (hG.2 b))

theorem powBoundInProof_95 {G G' : ℕ → ℕ} (hL : Lift G G') {n : ℕ} (hn : n ≤ 99) (b : ℕ) : G^[n] b ≤ G' b :=
  (Function.monotone_iterate_of_id_le (mulLePow_3 hL.1) hn b).trans (hL.2 b)

theorem algOfSize {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (hg : g ≤ g')
    (hx : AlgOfSize g y x) : AlgOfSize g' y x := by
  obtain ⟨H, hH, ⟨hdegImpl, hsum⟩, logHeightLeFinrank⟩ := hx
  exact ⟨H, hH, ⟨hdegImpl.trans hg, hsum.trans (Nat.pow_le_pow_right (by omega) hg)⟩, logHeightLeFinrank⟩

theorem boundedDegreeMvPolynomial_2 {σ : Type} (g : ℕ) : Bounded g (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  simp [MvPolynomial.support_one, Nat.one_le_two_pow]

theorem valueNonneg_2 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x := by
  unfold ht
  positivity

theorem mvPolynomialIdentity_7 {ι A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (v : ι → A)
    (p : MvPolynomial ι ℤ) : φ (aeval v p) = aeval (fun l => φ (v l)) p := by
  induction p using MvPolynomial.induction_on <;> simp_all

theorem pointEq {K F : Type} [Field K] [Field F] (z : Arithmetic.V.PointImpl K F) {x : K} (hx : x ∈ z.A) :
    z.val x = z.φ ⟨x, hx⟩ := by
  simp [Arithmetic.V.PointImpl.val, hx]

theorem algebraMapInProof_2 {K F : Type} [Field K] [Field F] (z : Arithmetic.V.PointImpl K F) {x x' : K} (hx : x ∈ z.A)
    (hx' : x' ∈ z.A) : z.val (x * x') = z.val x * z.val x' := by
  rw [pointEq z hx, pointEq z hx', pointEq z (z.A.mul_mem hx hx'), ← map_mul]
  rfl

theorem mvPolynomialIdentity_3 {ι K F : Type} [Field K] [Field F] (z : Arithmetic.V.PointImpl K F) {w : ι → K} (hw : ∀ l, w l ∈ z.A)
    (p : MvPolynomial ι ℤ) : aeval w p ∈ z.A ∧ z.val (aeval w p) = aeval (fun l => z.val (w l)) p := by
  let v : ι → z.A := fun l => ⟨w l, hw l⟩
  have he : aeval w p = z.A.subtype (aeval v p) := by
    rw [mvPolynomialIdentity_7]
    rfl
  refine ⟨he ▸ (aeval v p).2, ?_⟩
  have hvImpl : (fun l => z.val (w l)) = fun l => z.φ (v l) := funext fun l => pointEq z (hw l)
  rw [hvImpl, ← mvPolynomialIdentity_7, pointEq z (he ▸ (aeval v p).2)]
  congr 1
  exact Subtype.ext he

end LiftCondition_52

open LiftCondition_52 in
theorem liftCondition : LiftCondition_52 := by
  classical
  intro G G' hL hS hQ E g ι _ w S hw hSfLeMul hgen
  obtain ⟨hHasSumEqBy, hAddBound_27, hwa⟩ := hw
  have hq : ∀ f ∈ S, QuotOfSize (G g) w f := fun f hf =>
    hS.2.2.2.2.1 E g ι w f ⟨hHasSumEqBy, hAddBound_27, hwa⟩ (hSfLeMul.2 f hf) (hgen f hf)
  choose! num den hnd using hq
  have hDerivativeIdentity_2 : g ≤ G g := mulLePow_3 hL.1 g
  have hG1Impl : G g ≤ G' g := powBoundInProof_95 hL (n := 1) (by omega) g
  have hG2Impl : G (G g) ≤ G' g := powBoundInProof_95 hL (n := 2) (by omega) g
  refine ⟨S ∪ Finset.univ.image w ∪ S.image fun f => (aeval w (den f))⁻¹, ⟨?_, ?_⟩, ?_⟩
  · have h1 := Finset.card_union_le (S ∪ Finset.univ.image w) (S.image fun f => (aeval w (den f))⁻¹)
    have h2 := Finset.card_union_le S (Finset.univ.image w)
    have h3 : (Finset.univ.image w).card ≤ g := Finset.card_image_le.trans (by simpa using hAddBound_27)
    have h4 : (S.image fun f => (aeval w (den f))⁻¹).card ≤ g := Finset.card_image_le.trans hSfLeMul.1
    have h5 := mulBoundInProof_502 hL.1 g
    have h6Impl := hSfLeMul.1
    omega
  · intro x hx
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hx
    rcases hx with (hx | ⟨l, rfl⟩) | ⟨f, hf, rfl⟩
    · exact algOfSize (hDerivativeIdentity_2.trans hG1Impl) (hSfLeMul.2 x hx)
    · exact algOfSize (hDerivativeIdentity_2.trans hG1Impl) (hwa l)
    · obtain ⟨-, hb, hNeInProof, -⟩ := hnd f hf
      refine algOfSize hG2Impl ((hS.2.1 E (G g) ι).1 w _ (fun l => algOfSize hDerivativeIdentity_2 (hwa l)) ?_)
      exact ⟨1, den f, boundedDegreeMvPolynomial_2 _, hb, hNeInProof, by rw [map_one, mul_inv_cancel₀ hNeInProof]⟩
  · intro F _ _ z hz f hf
    have hwA : ∀ l, w l ∈ z.A := fun l => hz _ (by simp)
    have hfA : f ∈ z.A := hz _ (by simp [hf])
    have hIABound : (aeval w (den f))⁻¹ ∈ z.A := hz _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hf))
    obtain ⟨ha, hb, hNeInProof, heq⟩ := hnd f hf
    obtain ⟨hMem_21, hbv⟩ := mvPolynomialIdentity_3 z hwA (den f)
    obtain ⟨-, hav⟩ := mvPolynomialIdentity_3 z hwA (num f)
    have honeImpl : z.val (aeval w (den f)) * z.val (aeval w (den f))⁻¹ = 1 := by
      rw [← algebraMapInProof_2 z hMem_21 hIABound, mul_inv_cancel₀ hNeInProof, pointEq z z.A.one_mem]
      exact map_one z.φ
    have hne' : aeval (fun l => z.val (w l)) (den f) ≠ 0 := hbv ▸ left_ne_zero_of_mul_eq_one honeImpl
    have heq' : aeval (fun l => z.val (w l)) (den f) * z.val f = aeval (fun l => z.val (w l)) (num f) := by
      rw [← hbv, ← hav, ← algebraMapInProof_2 z hMem_21 hfA, heq]
    have hFinrankIdentity := hQ (G g) F ι (fun l => z.val (w l)) (z.val f) ⟨num f, den f, ha, hb, hne', heq'⟩
    have hsum : 0 ≤ 1 + ∑ l, ht (z.val (w l)) :=
      add_nonneg zero_le_one (Finset.sum_nonneg fun l _ => valueNonneg_2 _)
    exact hFinrankIdentity.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hG2Impl) hsum)

end Arithmetic.V.EffectiveForm.Field
