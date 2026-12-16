module
public import P.EffectiveFunctionFields.PlaceDeterminants.BoundConditionCondition
import P.EffectiveFunctionFields.PlaceDeterminants.Arithmetic2
import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply
import P.EffectiveVojtaInequality.IteratedDerivatives.MvPolynomialIdentity

@[expose] public section

noncomputable section
namespace Arithmetic.V.EffectiveLogDerivatives.PlaceDeterminants
open AbcStatement Module Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveForm.Field Arithmetic.V.UltrafilterLogDerivatives Arithmetic.V.UltrafilterLogDerivatives.ContinuousDifferentiableAtCondition
open Arithmetic.V.UltrafilterLogDerivatives.PlaceDeterminants (surjectiveIffValuation NumberFieldPlaceCondition)
open Arithmetic.V.UltrafilterLogDerivatives.PlaceDeterminants.ComputableFactorialCondition (inrLeMul_4 matrixLeCard_11 aevalIdentity_146
  aevalEqSum_8 arithmeticAbelianHeights_107 arithmeticInProof_199 mulIdentity_633 arithmeticIdentity_5
  addEqOne_12 aevalIdentity_233)
open Arithmetic.Variants.LogDerivativeLemmas.WronskianSimpleTheory (valueEqZero_2 valuationEqOne addNePadicValRat algebraMapInProof_2 valuationBound_11 algebraMapEqSum mvPolynomialIdentity_17
  detEqMatrix)

section PairFilterLogUpdateCommData

private theorem algOfSize {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : AlgOfSize g y x) : AlgOfSize g' y x := by
  obtain ⟨H, hH, ⟨hd, hc⟩, hz⟩ := hx
  exact ⟨H, hH, ⟨hd.trans h, hc.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, hz⟩

private theorem algOfSize_2 {τ K : Type} [CommRing K] [Nontrivial K] (y : τ → K) {g : ℕ}
    (hg : 1 ≤ g) : AlgOfSize g y 0 := by
  classical
  refine ⟨MvPolynomial.X none, MvPolynomial.X_ne_zero _, ⟨?_, ?_⟩, by simp⟩
  · rw [MvPolynomial.totalDegree_X]; exact hg
  · rw [MvPolynomial.support_X, Finset.sum_singleton, MvPolynomial.coeff_X]
    simpa using Nat.one_le_two_pow

variable {G : ℕ → ℕ}

private theorem algOfSize_70 (algOfSizeNatAbs : SizeCalculus.AlgOfSizeNatAbsCondition G) (E : FieldCharZeroCharZeroQuotData) {i h : ℕ} {a b : E.K}
    (ha : AlgOfSize (G^[i] h) E.y a) (hb : AlgOfSize (G^[i] h) E.y b) :
    AlgOfSize (G^[i + 1] h) E.y (a + b) ∧ AlgOfSize (G^[i + 1] h) E.y (a * b) ∧
      AlgOfSize (G^[i + 1] h) E.y (-a) ∧ AlgOfSize (G^[i + 1] h) E.y a⁻¹ := by
  rw [Function.iterate_succ_apply']
  obtain ⟨h1, h2, h3, h4, -⟩ := algOfSizeNatAbs E _ a b ha hb
  exact ⟨h1, h2, h3, h4⟩

private theorem algOfSize_22 (hG : ValuationCondition G) {τ K : Type} [CommRing K] {y : τ → K} {x : K} {i j h : ℕ}
    (hij : i ≤ j) (hx : AlgOfSize (G^[i] h) y x) : AlgOfSize (G^[j] h) y x :=
  algOfSize (hG.powLeSize hij le_rfl) hx

private theorem algOfSize_68 (hG : ValuationCondition G) (algOfSizeNatAbs : SizeCalculus.AlgOfSizeNatAbsCondition G) (E : FieldCharZeroCharZeroQuotData) (h : ℕ) (m : ℤ)
    (hm : m.natAbs ≤ 1) : AlgOfSize (G^[2] h) E.y (m : E.K) := by
  have h0 : AlgOfSize (G^[1] h) E.y (0 : E.K) :=
    algOfSize_2 E.y ((Nat.le_add_left 1 h).trans (hG.addLeMax 1 h))
  have := (algOfSizeNatAbs E (G^[1] h) 0 0 h0 h0).2.2.2.2.2 m (hm.trans Nat.one_le_two_pow)
  rwa [← Function.iterate_succ_apply' G 1 h] at this

private theorem algOfSizeMembership (hG : ValuationCondition G) (bGt : SizeCalculus.ModelCondition G) (E : FieldCharZeroCharZeroQuotData) {n h : ℕ} (hn : n ≤ h)
    (a : Fin n → E.K) (ha : ∀ i, AlgOfSize h E.y (a i)) : AlgOfSize (G^[5] h) E.y (∑ i, a i) := by
  classical
  have ha' : ∀ i, AlgOfSize (G^[2] h) E.y (a i) := fun i =>
    algOfSize (hG.bLePow 2 h) (ha i)
  have h1 : AlgOfSize (G^[2] h) E.y (1 : E.K) := by
    simpa using algOfSize_68 hG bGt.1 E h 1 (by norm_num)
  have hm1 : AlgOfSize (G^[2] h) E.y (-1 : E.K) := by
    simpa using algOfSize_68 hG bGt.1 E h (-1) (by norm_num)
  set M : Matrix (Fin n) (Fin n) E.K :=
    1 + Matrix.replicateCol Unit (fun _ => (1 : E.K)) * Matrix.replicateRow Unit a with hMdefImpl
  have hM : ∀ i j, AlgOfSize (G^[3] h) E.y (M i j) := by
    intro i j
    have e : M i j = (if i = j then 1 else 0) + a j := by
      simp [hMdefImpl, Matrix.add_apply, Matrix.one_apply, Matrix.mul_apply, Matrix.replicateCol,
        Matrix.replicateRow]
    rw [e]
    split_ifs
    · exact (algOfSize_70 bGt.1 E h1 (ha' j)).1
    · rw [zero_add]; exact algOfSize_22 hG (by norm_num) (ha' j)
  have hdetImpl : AlgOfSize (G^[4] h) E.y M.det := by
    have := (bGt.2.1 E (G^[3] h) (Fin n)).2 M (by simpa using hn.trans (hG.bLePow 3 h)) hM
    rwa [← Function.iterate_succ_apply' G 3 h] at this
  have hvalImpl : M.det = 1 + ∑ i, a i := by
    rw [hMdefImpl, Matrix.det_one_add_replicateCol_mul_replicateRow]
    simp [dotProduct]
  have hs : ∑ i, a i = M.det + -1 := by rw [hvalImpl]; ring
  rw [hs]
  exact (algOfSize_70 bGt.1 E hdetImpl (algOfSize_22 hG (by norm_num) hm1)).1

end PairFilterLogUpdateCommData

section MatrixLinearIndependentCondition
variable {G : ℕ → ℕ}

private abbrev indepInProof_4 (X : EtaleCoordinates) {g : ℕ} (hX : X.CardNatAbsCondition g) : FieldCharZeroCharZeroQuotData where
  K := X.K
  τ := Fin X.m ⊕ Fin X.s
  y := X.y
  indep := hX.indep

private theorem valueNonneg_2 (x : ℚ) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem sizeBound_2 (X : EtaleCoordinates) {g g' : ℕ} (h : g ≤ g') (hX : X.CardNatAbsCondition g) : X.CardNatAbsCondition g' :=
  ⟨hX.indep, hX.base, hX.top, hX.card_le.trans h, fun j => algOfSize h (hX.size.1 j),
    fun l => algOfSize h (hX.size.2.1 l), fun i => algOfSize h (hX.size.2.2 i)⟩

private theorem sizeDim (X : EtaleCoordinates) {g g' e e' : ℕ} {J : ℝ} (hg : g ≤ g') (he : e' ≤ e)
    (hX : X.IntermediateFieldValMaskMaskData g e J) : X.IntermediateFieldValMaskMaskData g' e' J := by
  obtain ⟨hs, ⟨hw, hT⟩, ⟨hJImpl, hc⟩, hgen⟩ := hX
  have hJ0Impl : 0 ≤ J := (Nat.cast_nonneg _).trans hJImpl
  have hgg : (g : ℝ) * J ≤ g' * J := mul_le_mul_of_nonneg_right (by exact_mod_cast hg) hJ0Impl
  have hee : (e' : ℝ) ≤ e := by exact_mod_cast he
  exact ⟨sizeBound_2 X hg hs, ⟨fun l => (hw l).trans hgg, fun i => (hT i).trans hgg⟩,
    ⟨hee.trans hJImpl, fun k => (mul_le_mul_of_nonneg_right hee (valueNonneg_2 _)).trans (hc k)⟩,
    fun f hf => hgen f (algOfSize he hf)⟩

private theorem arithmeticGt_15 (X : EtaleCoordinates) {g : ℕ} {κ κ' : Type} {v : κ → Derivation ℚ X.K X.K}
    (hvImpl : X.LinearIndependentCondition g v) {e : κ' → κ} (he : Function.Injective e) : X.LinearIndependentCondition g (fun x => v (e x)) :=
  ⟨fun a => hvImpl.1 (e a), hvImpl.2.1.comp e he, fun a i => hvImpl.2.2 (e a) i⟩

private theorem algOfSizeAeval_7 (hG : ValuationCondition G) (bGt : SizeCalculus.ModelCondition G) (X : EtaleCoordinates) {g n : ℕ}
    (hX : X.CardNatAbsCondition g) (hn : n ≤ g) (D : Derivation ℚ X.K X.K) (f γ : Fin n → X.K)
    (hf : ∀ i, AlgOfSize g X.y (f i))
    (hγ : ∀ i, AlgOfSize g X.y (γ i)) (hD : ∀ i, AlgOfSize (G g) X.y (D (f i))) :
    AlgOfSize (G^[8] g) X.y (aevalInProof_2 f γ D) := by
  have htermImpl : ∀ i, AlgOfSize (G^[3] g) X.y (γ i * (D (f i) / f i)) := by
    intro i
    have hinv := (algOfSize_70 (i := 0) bGt.1 (indepInProof_4 X hX) (hf i) (hf i)).2.2.2
    have hq := (algOfSize_70 (i := 1) bGt.1 (indepInProof_4 X hX) (hD i) hinv).2.1
    rw [div_eq_mul_inv]
    exact (algOfSize_70 (i := 2) bGt.1 (indepInProof_4 X hX) (algOfSize_22 hG (i := 0) (by norm_num) (hγ i)) hq).2.1
  have := algOfSizeMembership hG bGt (indepInProof_4 X hX) (hn.trans (hG.bLePow 3 g)) _ htermImpl
  rwa [← Function.iterate_add_apply] at this

private theorem algOfSizeSubmoduleDerivation (hG : ValuationCondition G) (bGt : SizeCalculus.ModelCondition G) (X : EtaleCoordinates) {g n : ℕ}
    (hX : X.CardNatAbsCondition g) (hn : n ≤ g) (x y : Derivation ℚ X.K X.K) (f γ : Fin n → X.K)
    (hf : ∀ i, AlgOfSize g X.y (f i))
    (hx : ∀ i, AlgOfSize (G g) X.y (x (f i)) ∧ AlgOfSize (G g) X.y (x (γ i)))
    (hy : ∀ i, AlgOfSize (G g) X.y (y (f i)) ∧ AlgOfSize (G g) X.y (y (γ i))) :
    AlgOfSize (G^[10] g) X.y (submoduleDerivation f γ x y) := by
  have htermImpl : ∀ i,
      AlgOfSize (G^[5] g) X.y (y (γ i) * (x (f i) / f i) - x (γ i) * (y (f i) / f i)) := by
    intro i
    have hinv := (algOfSize_70 (i := 0) bGt.1 (indepInProof_4 X hX) (hf i) (hf i)).2.2.2
    have evalDerivative_2 := (algOfSize_70 (i := 1) bGt.1 (indepInProof_4 X hX) (hx i).1 hinv).2.1
    have hqyImpl := (algOfSize_70 (i := 1) bGt.1 (indepInProof_4 X hX) (hy i).1 hinv).2.1
    have hp := (algOfSize_70 (i := 2) bGt.1 (indepInProof_4 X hX)
      (algOfSize_22 hG (i := 1) (by norm_num) (hy i).2) evalDerivative_2).2.1
    have hp' := (algOfSize_70 (i := 2) bGt.1 (indepInProof_4 X hX)
      (algOfSize_22 hG (i := 1) (by norm_num) (hx i).2) hqyImpl).2.1
    have hn' := (algOfSize_70 (i := 3) bGt.1 (indepInProof_4 X hX) hp' hp').2.2.1
    rw [div_eq_mul_inv, div_eq_mul_inv, sub_eq_add_neg]
    exact (algOfSize_70 (i := 4) bGt.1 (indepInProof_4 X hX) (algOfSize_22 hG (by norm_num) hp) hn').1
  have := algOfSizeMembership hG bGt (indepInProof_4 X hX) (hn.trans (hG.bLePow 5 g)) _ htermImpl
  rwa [← Function.iterate_add_apply] at this

open Classical in
private def rowInProof_7 (X : EtaleCoordinates) (E : Finset Nat.Primes) (Φ : Finset X.K) {κ : Type}
    (v : κ → Derivation ℚ X.K X.K) (w : Option Nat.Primes) : Φ → κ → ℚ :=
  fun f => if X.CharZeroCondition_4 E w f then X.row v f else 0

private theorem rowIdentity_14 (X : EtaleCoordinates) {E : Finset Nat.Primes} {Φ : Finset X.K}
    {κ : Type} {v : κ → Derivation ℚ X.K X.K} {w : Option Nat.Primes} {f : X.K} (hf : f ∈ Φ)
    (h : X.CharZeroCondition_4 E w f) (a : κ) : rowInProof_7 X E Φ v w ⟨f, hf⟩ a = X.z.val (v a f / f) := by
  simp [rowInProof_7, h, EtaleCoordinates.row]

private theorem matrixDetEqRow (X : EtaleCoordinates) (E : Finset Nat.Primes) (Φ : Finset X.K) {κ κ' : Type}
    [Fintype κ'] [DecidableEq κ'] (v : κ → Derivation ℚ X.K X.K) (e : κ' → κ)
    (w : Option Nat.Primes) :
    X.matrixDet_6 E Φ (fun x => v (e x)) w =
      addLeCard (surjectiveIffValuation w) (fun f => rowInProof_7 X E Φ v w f ∘ e) := by
  unfold EtaleCoordinates.matrixDet_6
  congr 1
  funext f
  unfold rowInProof_7
  split_ifs <;> rfl

private theorem sumIdentity_279 {K : Type} [Field K] (z : PointImpl K ℚ) {n : ℕ}
    (a p q p' q' : Fin n → K) (ha : ∀ k, a k ∈ z.A) (hp : ∀ k, p k ∈ z.A) (hq : ∀ k, q k ∈ z.A)
    (hp' : ∀ k, p' k ∈ z.A)
    (hq' : ∀ k, q' k ∈ z.A) :
    z.val (∑ k, a k * (p k * q k - p' k * q' k)) =
      ∑ k, z.val (a k) * (z.val (p k) * z.val (q k) - z.val (p' k) * z.val (q' k)) := by
  have hm : ∀ k, p k * q k ∈ z.A := fun k => z.A.mul_mem (hp k) (hq k)
  have hm' : ∀ k, p' k * q' k ∈ z.A := fun k => z.A.mul_mem (hp' k) (hq' k)
  rw [algebraMapEqSum z _ _ fun k _ => z.A.mul_mem (ha k) (z.A.sub_mem (hm k) (hm' k))]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [algebraMapInProof_2 z (ha k) (z.A.sub_mem (hm k) (hm' k)), valuationBound_11 z (hm k) (hm' k),
    algebraMapInProof_2 z (hp k) (hq k), algebraMapInProof_2 z (hp' k) (hq' k)]

end MatrixLinearIndependentCondition

theorem bracketHGG : LiftBoundConditionCondition_2 := by
  intro maximalIdealEqLog liftCondition_22 bracket G G' hGG' bGt values foldrInProof_3 liftCondition_4 formsImpl liftConditionBracket X E Φ g n r c
    f₀ γ₀ b t Λ J pNat_3 hΦ hb hn hsize ht0Impl hinv hkerImpl hlast hradImpl hdetImpl hloc
  classical
  have hG : ValuationCondition G := hGG'.1
  obtain ⟨hplImpl, hnon, -⟩ := maximalIdealEqLog
  have heightLeFinrank : X.CardNatAbsCondition g := pNat_3.1
  have maxIdentity : ∀ k, k ≤ 98 → G (G^[k] g) ≤ G' g := fun k hk =>
    hGG'.le (i := k + 1) (by rw [Function.iterate_succ_apply']) (by omega)
  have mem : ∀ k, k ≤ 98 → ∀ x, AlgOfSize (G^[k] g) X.y x → x ∈ X.z.A := fun k hk x hx =>
    pNat_3.2.2.2 x (algOfSize ((hG.valuationStrictBound_2 _).le.trans (maxIdentity k hk)) hx)
  have nz : ∀ k, k ≤ 98 → ∀ x, AlgOfSize (G^[k] g) X.y x → x ≠ 0 → X.z.val x ≠ 0 :=
    fun k hk x hx hx0 =>
      ((values X (G^[k] g) J).2 (sizeDim X (hG.bLePow k g) (maxIdentity k hk) pNat_3) x hx).1 hx0
  have hR : X.IntermediateFieldValMaskMaskData g (G g) J := sizeDim X le_rfl (maxIdentity 0 (by norm_num)) pNat_3
  have hD := foldrInProof_3 X g _ b heightLeFinrank hb
  have hcard : r + c + 1 ≤ g := by
    have h1 := hD.1
    have h2 := heightLeFinrank.card_le
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit] at h1
    omega
  have hAlgOfSizeEqBy_2 : ∀ z x, AlgOfSize g X.y x → AlgOfSize (G g) X.y (b z x) := hD.2.1
  have hAlgOfSizeIdentity_43 : ∀ f ∈ Φ, AlgOfSize g X.y f := hΦ.1.2
  have hq : ∀ z f, f ∈ Φ → b z f / f ∈ X.z.A := fun z f hf =>
    (mvPolynomialIdentity_17 X.z X.isLocal (mem 1 (by norm_num) _ (hAlgOfSizeEqBy_2 z f (hAlgOfSizeIdentity_43 f hf)))
      (mem 0 (by norm_num) _ (hAlgOfSizeIdentity_43 f hf)) (nz 0 (by norm_num) _ (hAlgOfSizeIdentity_43 f hf) (hΦ.2.1 f hf))).1
  have hb₁ : X.LinearIndependentCondition g fun x : Fin r ⊕ Fin c => b (.inl x) := arithmeticGt_15 X hb Sum.inl_injective
  have hu : X.LinearIndependentCondition g fun a : Fin r => b (.inl (.inl a)) :=
    arithmeticGt_15 X hb (Sum.inl_injective.comp Sum.inl_injective)
  have spanSubmoduleZMod := liftCondition_4 X E Φ g _ b J hR hΦ hb
  have V₁ := liftCondition_4 X E Φ g _ (fun x : Fin r ⊕ Fin c => b (.inl x)) J hR hΦ hb₁
  have V₀ := liftCondition_4 X E Φ g _ (fun a : Fin r => b (.inl (.inl a))) J hR hΦ hu
  set N₁ : ℝ := ((G (Fintype.card Φ + Fintype.card (Fin r ⊕ Fin c) + Fintype.card Unit +
    Fintype.card (Fin n)) : ℕ) : ℝ) with hN₁
  set N₂ : ℝ := ((G (Fintype.card Φ + Fintype.card (Fin r) + Fintype.card (Fin c) +
    Fintype.card (Fin n ⊕ Fin n)) : ℕ) : ℝ) with hN₂
  have hy₁ : t * X.z.val (aevalInProof_2 f₀ γ₀ (b (.inr ()))) ≠ 0 :=
    mul_ne_zero ht0Impl (nz 8 (by norm_num) _ (algOfSizeAeval_7 hG bGt X heightLeFinrank hn _ f₀ γ₀
      (fun i => (hsize i).1) (fun i => (hsize i).2) fun i => hAlgOfSizeEqBy_2 _ _ (hsize i).1) hlast)
  set M : Matrix (Fin c) (Fin c) X.K :=
    Matrix.of fun a a' => aevalInProof_2 f₀ γ₀ ⁅b (.inl (.inr a)), b (.inl (.inr a'))⁆ with hMdefImpl
  have hAlgOfSizeEqBy_7 : ∀ a a', AlgOfSize (G^[10] g) X.y (M a a') := by
    intro a a'
    rw [hMdefImpl, Matrix.of_apply, bracket _ _ f₀ γ₀ _ _ (hkerImpl (.inr a)) (hkerImpl (.inr a'))]
    exact algOfSizeSubmoduleDerivation hG bGt X heightLeFinrank hn _ _ f₀ γ₀ (fun i => (hsize i).1)
      (fun i => ⟨hAlgOfSizeEqBy_2 _ _ (hsize i).1, hAlgOfSizeEqBy_2 _ _ (hsize i).2⟩)
      (fun i => ⟨hAlgOfSizeEqBy_2 _ _ (hsize i).1, hAlgOfSizeEqBy_2 _ _ (hsize i).2⟩)
  have hMdet : AlgOfSize (G^[11] g) X.y M.det := by
    have := (bGt.2.1 (indepInProof_4 X heightLeFinrank) (G^[10] g) (Fin c)).2 M
      (by simpa using (show c ≤ g by omega).trans (hG.bLePow 10 g)) hAlgOfSizeEqBy_7
    rwa [← Function.iterate_succ_apply' G 10 g] at this
  have hDetIdentity_12 : X.z.val M.det = (M.map X.z.val).det :=
    detEqMatrix X.z M fun a a' => mem 10 (by norm_num) _ (hAlgOfSizeEqBy_7 a a')
  have hy₂ : t ^ c * (M.map X.z.val).det ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ ht0Impl) (hDetIdentity_12 ▸ nz 11 (by norm_num) _ hMdet hdetImpl)
  have IsCompactSpanBoundCondition : ∀ w, ∃ f γ : Fin n → X.K, (∀ x, aevalInProof_2 f γ (b x) = aevalInProof_2 f₀ γ₀ (b x)) ∧
      (∀ k l, (γ k / γ l = 0 ∨ γ k / γ l ∈ Φ) ∧ (1 + γ k / γ l = 0 ∨ 1 + γ k / γ l ∈ Φ)) ∧
      (∀ k, f k ∈ Φ ∧ X.CharZeroCondition_4 E w (f k) ∧ γ k ∈ X.z.A) ∧ ∃ l, γ l ≠ 0 ∧ X.z.val (γ l) ≠ 0 ∧
        t * X.z.val (γ l) ≠ 0 ∧ surjectiveIffValuation w (t * X.z.val (γ l)) ≤ bound (-Λ) w ∧
        ∀ k, surjectiveIffValuation w (t * X.z.val (γ k)) ≤ surjectiveIffValuation w (t * X.z.val (γ l)) := by
    intro w
    obtain ⟨f, γ, hagImpl, logHeightLeNum, hAevalEqPow⟩ := hloc w
    obtain ⟨k₀, hk₀⟩ : ∃ k, γ k ≠ 0 := by
      by_contra hcon
      push Not at hcon
      apply hlast
      rw [← hagImpl]
      simp [aevalInProof_2, hcon]
    obtain ⟨l, -, hl⟩ := Finset.exists_max_image Finset.univ (fun k => surjectiveIffValuation w (t * X.z.val (γ k)))
      ⟨k₀, Finset.mem_univ _⟩
    have hle : ∀ k, surjectiveIffValuation w (t * X.z.val (γ k)) ≤ surjectiveIffValuation w (t * X.z.val (γ l)) := fun k =>
      hl k (Finset.mem_univ _)
    have hρ : t * X.z.val (γ l) ≠ 0 := by
      intro h0
      have h := hle k₀
      rw [h0, map_zero] at h
      exact mul_ne_zero ht0Impl (nz 0 (by norm_num) _ (hAevalEqPow k₀).2.2.1 hk₀)
        ((surjectiveIffValuation w).eq_zero.1 (le_antisymm h ((surjectiveIffValuation w).nonneg _)))
    have realInProof_103 : γ l ≠ 0 := fun h0 => hρ (by rw [h0, valueEqZero_2, mul_zero])
    exact ⟨f, γ, hagImpl, logHeightLeNum, fun k => ⟨(hAevalEqPow k).1, (hAevalEqPow k).2.1, mem 0 (by norm_num) _ (hAevalEqPow k).2.2.1⟩,
      l, realInProof_103, nz 0 (by norm_num) _ (hAevalEqPow l).2.2.1 realInProof_103, hρ, by rw [hplImpl]; exact (hAevalEqPow l).2.2.2, hle⟩
  have CardCondition_2 : ∀ w, elimPadicNorm w (t * X.z.val (aevalInProof_2 f₀ γ₀ (b (.inr ())))) *
      X.matrixDet_6 E Φ (fun x : Fin r ⊕ Fin c => b (.inl x)) w ≤
        evalNeTop (surjectiveIffValuation w) N₁ * bound (-Λ) w ^ 1 * X.matrixDet_6 E Φ b w := by
    intro w
    obtain ⟨f, γ, hagImpl, -, hAevalEqPow, l, -, -, hρ, hBBound_9, hle⟩ := IsCompactSpanBoundCondition w
    have hsum : ∀ z, ∑ k, t * X.z.val (γ k) * rowInProof_7 X E Φ b w ⟨f k, (hAevalEqPow k).1⟩ z =
        t * X.z.val (aevalInProof_2 f₀ γ₀ (b z)) := by
      intro z
      rw [← hagImpl z, aevalInProof_2, algebraMapEqSum X.z _ _ fun k _ => X.z.A.mul_mem (hAevalEqPow k).2.2 (hq z _ (hAevalEqPow k).1),
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [rowIdentity_14 X (hAevalEqPow k).1 (hAevalEqPow k).2.1,
        algebraMapInProof_2 X.z (hAevalEqPow k).2.2 (hq z _ (hAevalEqPow k).1)]
      ring
    have h := inrLeMul_4 (surjectiveIffValuation w) N₁
      (fun A c' l' => formsImpl Φ (Fin r ⊕ Fin c) Unit (Fin n) ℚ (surjectiveIffValuation w) A c' l')
      (rowInProof_7 X E Φ b w) (fun k => t * X.z.val (γ k)) (fun k => ⟨f k, (hAevalEqPow k).1⟩) _ _
      (spanSubmoduleZMod.1 w).1 hρ hle hBBound_9 (fun a => (hsum (.inl a)).trans (by rw [hkerImpl a, valueEqZero_2, mul_zero]))
    rw [hsum (.inr ())] at h
    have e₁ : X.matrixDet_6 E Φ (fun x : Fin r ⊕ Fin c => b (.inl x)) w =
        addLeCard (surjectiveIffValuation w) (fun α => rowInProof_7 X E Φ b w α ∘ Sum.inl) :=
      matrixDetEqRow X E Φ b Sum.inl w
    rw [pow_one, ← hplImpl, e₁]
    exact h
  have hDet : ∀ w, elimPadicNorm w (t ^ c * (M.map X.z.val).det) *
      X.matrixDet_6 E Φ (fun a : Fin r => b (.inl (.inl a))) w ^ 2 ≤
        evalNeTop (surjectiveIffValuation w) N₂ * bound (-Λ) w ^ c *
          X.matrixDet_6 E Φ (fun x : Fin r ⊕ Fin c => b (.inl x)) w ^ 2 := by
    intro w
    obtain ⟨f, γ, hagImpl, logHeightLeNum, hAevalEqPow, l, realInProof_103, hvl, hρ, hBBound_9, hle⟩ := IsCompactSpanBoundCondition w
    have hDominantModulusEqLtOfLeOfNe : 0 < surjectiveIffValuation w (t * X.z.val (γ l)) := (surjectiveIffValuation w).pos hρ
    set R := rowInProof_7 X E Φ (fun x : Fin r ⊕ Fin c => b (.inl x)) w with hSubmoduleConditionEqMaxSubmodule
    have hCIdentityIdentity_2 : ∀ k, γ k / γ l ∈ X.z.A ∧ X.z.val (γ k / γ l) = X.z.val (γ k) / X.z.val (γ l) :=
      fun k => mvPolynomialIdentity_17 X.z X.isLocal (hAevalEqPow k).2.2 (hAevalEqPow l).2.2 hvl
    have hAddIdentity_444 : ∀ k, 1 + γ k / γ l ∈ X.z.A ∧ X.z.val (1 + γ k / γ l) = 1 + X.z.val (γ k / γ l) :=
      fun k => ⟨X.z.A.add_mem X.z.A.one_mem (hCIdentityIdentity_2 k).1,
        by rw [addNePadicValRat X.z X.z.A.one_mem (hCIdentityIdentity_2 k).1, valuationEqOne]⟩
    have hc2Impl : ∀ k, ¬ X.CharZeroCondition_4 E w (γ k / γ l) → (∃ q, w = some q) ∧ 1 + γ k / γ l ∈ Φ ∧
        X.CharZeroCondition_4 E w (1 + γ k / γ l) ∧ 1 + γ k / γ l ≠ 0 := by
      intro k hna
      simp only [EtaleCoordinates.CharZeroCondition_4, not_forall] at hna
      obtain ⟨q, hwq, -, hne1⟩ := hna
      subst hwq
      have e : t * X.z.val (γ k) = t * X.z.val (γ l) * X.z.val (γ k / γ l) := by
        rw [(hCIdentityIdentity_2 k).2]; field_simp
      have hg1 : surjectiveIffValuation (some q) (X.z.val (γ k / γ l)) ≤ 1 := by
        have h := hle k
        rw [e, map_mul] at h
        exact (mul_le_iff_le_one_right hDominantModulusEqLtOfLeOfNe).1 h
      have hlt : surjectiveIffValuation (some q) (X.z.val (γ k / γ l)) < 1 :=
        lt_of_le_of_ne hg1 (by rw [hplImpl]; exact hne1)
      have h1 : surjectiveIffValuation (some q) (X.z.val (1 + γ k / γ l)) = 1 := by
        rw [(hAddIdentity_444 k).2]; exact addEqOne_12 (hnon q) hlt
      have hne0 : 1 + γ k / γ l ≠ 0 := by
        intro h0; rw [h0, valueEqZero_2, map_zero] at h1; exact zero_ne_one h1
      refine ⟨⟨q, rfl⟩, ((logHeightLeNum k l).2.resolve_left hne0), ?_, hne0⟩
      intro q' hq' _
      cases hq'
      rw [← hplImpl]; exact h1
    obtain ⟨χ, hχ⟩ : ∃ χ : Fin n → Fin 3, χ = fun k =>
        if γ k / γ l = 0 then 0 else if X.CharZeroCondition_4 E w (γ k / γ l) then 1 else 2 := ⟨_, rfl⟩
    have hcaseImpl : ∀ k, (χ k = 0 ∧ γ k / γ l = 0) ∨
        (χ k = 1 ∧ γ k / γ l ≠ 0 ∧ X.CharZeroCondition_4 E w (γ k / γ l)) ∨
        (χ k = 2 ∧ γ k / γ l ≠ 0 ∧ ¬ X.CharZeroCondition_4 E w (γ k / γ l)) := by
      intro k; subst hχ
      by_cases h0 : γ k / γ l = 0
      · exact Or.inl ⟨by simp [h0], h0⟩
      · by_cases h1 : X.CharZeroCondition_4 E w (γ k / γ l)
        · exact Or.inr (Or.inl ⟨by simp [h0, h1], h0, h1⟩)
        · exact Or.inr (Or.inr ⟨by simp [h0, h1], h0, h1⟩)
    have ex := fun k => arithmeticIdentity_5 f (fun k => γ k / γ l) χ k
    set e := arithmeticAbelianHeights_107 (fun k => γ k / γ l) χ with hedef
    set φ := arithmeticInProof_199 f (fun k => γ k / γ l) χ with hDerivativeIdentity_4
    have h0 : ∀ k, χ k = 0 → γ k / γ l = 0 := fun k h => by
      rcases hcaseImpl k with ⟨_, hg⟩ | ⟨h', -⟩ | ⟨h', -⟩
      · exact hg
      · exact absurd (h.symm.trans h') (by decide)
      · exact absurd (h.symm.trans h') (by decide)
    have h1 : ∀ k, χ k = 1 → γ k / γ l ≠ 0 := fun k h => by
      rcases hcaseImpl k with ⟨h', -⟩ | ⟨_, hg, -⟩ | ⟨h', -⟩
      · exact absurd (h.symm.trans h') (by decide)
      · exact hg
      · exact absurd (h.symm.trans h') (by decide)
    have h2 : ∀ k, χ k ≠ 0 → χ k ≠ 1 → 1 + γ k / γ l ≠ 0 := fun k c0 c1 => by
      rcases hcaseImpl k with ⟨h', -⟩ | ⟨h', -⟩ | ⟨_, -, hna⟩
      · exact absurd h' c0
      · exact absurd h' c1
      · exact (hc2Impl k hna).2.2.2
    have hφ' : ∀ k, φ k ∈ Φ ∧ X.CharZeroCondition_4 E w (φ k) := by
      intro k
      rcases hcaseImpl k with ⟨h, -⟩ | ⟨h, hg, ha⟩ | ⟨h, -, hna⟩
      · rw [((ex k).1 h).2]; exact ⟨(hAevalEqPow k).1, (hAevalEqPow k).2.1⟩
      · rw [((ex k).2.1 h).2]; exact ⟨(logHeightLeNum k l).1.resolve_left hg, ha⟩
      · rw [((ex k).2.2 h).2]; exact ⟨(hc2Impl k hna).2.1, (hc2Impl k hna).2.2.1⟩
    have germInProof_15 : ∀ k, e k ∈ X.z.A := by
      intro k
      rcases hcaseImpl k with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
      · rw [((ex k).1 h).1]; exact X.z.A.zero_mem
      · rw [((ex k).2.1 h).1]; exact (hCIdentityIdentity_2 k).1
      · rw [((ex k).2.2 h).1]; exact (hAddIdentity_444 k).1
    have haAImpl : ∀ k, γ l * e k ∈ X.z.A := fun k => X.z.A.mul_mem (hAevalEqPow l).2.2 (germInProof_15 k)
    have hCLeSetoidSmul : ∀ k, surjectiveIffValuation w (t * X.z.val (γ l * e k)) ≤ surjectiveIffValuation w (t * X.z.val (γ l)) := by
      intro k
      rcases hcaseImpl k with ⟨h, -⟩ | ⟨h, -, -⟩ | ⟨h, -, hna⟩
      · rw [((ex k).1 h).1, mul_zero, valueEqZero_2, mul_zero, map_zero]; exact hDominantModulusEqLtOfLeOfNe.le
      · rw [((ex k).2.1 h).1, mul_div_cancel₀ _ realInProof_103]; exact hle k
      · obtain ⟨⟨q, hq'⟩, -⟩ := hc2Impl k hna
        rw [((ex k).2.2 h).1, mul_add, mul_one, mul_div_cancel₀ _ realInProof_103,
          addNePadicValRat X.z (hAevalEqPow l).2.2 (hAevalEqPow k).2.2, mul_add]
        subst hq'
        exact ((hnon q) _ _).trans (max_le le_rfl (hle k))
    have he : ∀ k (D : Derivation ℚ X.K X.K), D (γ k / γ l) = e k * (D (φ k) / φ k) := fun k D =>
      mulIdentity_633 f (fun k => γ k / γ l) χ k (h0 k) (h1 k) (h2 k) D
    have hmem : ∀ x y : Fin r ⊕ Fin c,
        ⁅b (.inl x), b (.inl y)⁆ ∈ Submodule.span X.K (Set.range b) := fun x y =>
      hinv _ (Submodule.subset_span ⟨_, rfl⟩) _ (Submodule.subset_span ⟨_, rfl⟩)
    have hAevalIdentity_113 : ∀ x, aevalInProof_2 f γ (b (.inl x)) = 0 := fun x => (hagImpl _).trans (hkerImpl x)
    have hSubalgebraEndMembership : ∀ k x, R ⟨f k, (hAevalEqPow k).1⟩ x = X.z.val (b (.inl x) (f k) / f k) := fun k x =>
      rowIdentity_14 X (hAevalEqPow k).1 (hAevalEqPow k).2.1 x
    have hAevalIdentity_49 : ∀ k x, R ⟨φ k, (hφ' k).1⟩ x = X.z.val (b (.inl x) (φ k) / φ k) := fun k x =>
      rowIdentity_14 X (hφ' k).1 (hφ' k).2 x
    have hB : ∀ x y : Fin r ⊕ Fin c,
        ∑ k, (t * X.z.val (γ l * e k) * R ⟨f k, (hAevalEqPow k).1⟩ x * R ⟨φ k, (hφ' k).1⟩ y -
          t * X.z.val (γ l * e k) * R ⟨φ k, (hφ' k).1⟩ x * R ⟨f k, (hAevalEqPow k).1⟩ y) =
        t * X.z.val (aevalInProof_2 f₀ γ₀ ⁅b (.inl x), b (.inl y)⁆) := by
      intro x y
      rw [← aevalIdentity_146 hagImpl (hmem x y),
        aevalEqSum_8 bracket f γ e φ realInProof_103 he _ _ (hAevalIdentity_113 x) (hAevalIdentity_113 y),
        sumIdentity_279 X.z _ _ _ _ _ haAImpl (fun k => hq _ _ (hAevalEqPow k).1) (fun k => hq _ _ (hφ' k).1)
          (fun k => hq _ _ (hφ' k).1) (fun k => hq _ _ (hAevalEqPow k).1), Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hSubalgebraEndMembership, hSubalgebraEndMembership, hAevalIdentity_49, hAevalIdentity_49]
      ring
    have h := matrixLeCard_11 (surjectiveIffValuation w) N₂
      (fun A c' l' r' => liftConditionBracket Φ (Fin r) (Fin c) (Fin n ⊕ Fin n) ℚ (surjectiveIffValuation w) A c' l' r')
      R (fun k => t * X.z.val (γ l * e k)) (fun k => ⟨f k, (hAevalEqPow k).1⟩) (fun k => ⟨φ k, (hφ' k).1⟩)
      _ _ (V₁.1 w).1 hρ hCLeSetoidSmul hBBound_9
      (fun a x => ⟨(hB (.inl a) x).trans (by rw [hradImpl a x, valueEqZero_2, mul_zero]),
        (hB x (.inl a)).trans
          (by rw [← lie_skew, aevalIdentity_233, hradImpl a x, neg_zero, valueEqZero_2, mul_zero])⟩)
    have hmat : (Matrix.of fun a a' : Fin c =>
        ∑ k, (t * X.z.val (γ l * e k) * R ⟨f k, (hAevalEqPow k).1⟩ (.inr a) * R ⟨φ k, (hφ' k).1⟩ (.inr a') -
          t * X.z.val (γ l * e k) * R ⟨φ k, (hφ' k).1⟩ (.inr a) * R ⟨f k, (hAevalEqPow k).1⟩ (.inr a'))) =
        t • M.map X.z.val := by
      ext a a'
      rw [Matrix.of_apply, hB (.inr a) (.inr a')]
      rfl
    rw [hmat, Matrix.det_smul, Fintype.card_fin] at h
    have e₀ : X.matrixDet_6 E Φ (fun a : Fin r => b (.inl (.inl a))) w =
        addLeCard (surjectiveIffValuation w) (fun α => R α ∘ Sum.inl) :=
      matrixDetEqRow X E Φ (fun x => b (.inl x)) Sum.inl w
    rw [← hplImpl, e₀]
    exact h
  have lin := liftCondition_22 (fun w => X.matrixDet_6 E Φ (fun x : Fin r ⊕ Fin c => b (.inl x)) w)
    (fun w => X.matrixDet_6 E Φ b w) (-Λ) N₁ 1 _ hy₁ V₁.2.1 spanSubmoduleZMod.2.1
    fun w => ⟨(V₁.1 w).1, (spanSubmoduleZMod.1 w).1, CardCondition_2 w⟩
  have singleIdentity_8 := liftCondition_22 (fun w => X.matrixDet_6 E Φ (fun a : Fin r => b (.inl (.inl a))) w ^ 2)
    (fun w => X.matrixDet_6 E Φ (fun x : Fin r ⊕ Fin c => b (.inl x)) w ^ 2) (-Λ) N₂ c _ hy₂
    (V₀.2.1.subset fun w hw =>
      right_ne_zero_of_mul (by rwa [Function.mem_support, Real.log_pow] at hw))
    (V₁.2.1.subset fun w hw =>
      right_ne_zero_of_mul (by rwa [Function.mem_support, Real.log_pow] at hw))
    fun w => ⟨pow_pos (V₀.1 w).1 2, pow_pos (V₁.1 w).1 2, hDet w⟩
  simp only [Real.log_pow] at singleIdentity_8
  rw [← mul_finsum, ← mul_finsum] at singleIdentity_8
  have h4 : 4 * g ≤ G^[2] g := by
    have h1 : g + g ≤ G^[1] g := hG.add_memInProof (i := 0) le_rfl le_rfl
    have h2 : g + g + (g + g) ≤ G^[2] g := hG.add_memInProof (i := 1) h1 h1
    omega
  have coeffInProof_58 : Fintype.card Φ ≤ g := by rw [Fintype.card_coe]; exact hΦ.1.1
  have hN : 2 * N₁ + N₂ ≤ G' g := by
    have a₁ : G (Fintype.card Φ + Fintype.card (Fin r ⊕ Fin c) + Fintype.card Unit +
        Fintype.card (Fin n)) ≤ G^[3] g := hG.powBoundInProof_4 (i := 2)
      (by simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]; omega)
    have a₂ : G (Fintype.card Φ + Fintype.card (Fin r) + Fintype.card (Fin c) +
        Fintype.card (Fin n ⊕ Fin n)) ≤ G^[3] g := hG.powBoundInProof_4 (i := 2)
      (by simp only [Fintype.card_sum, Fintype.card_fin]; omega)
    have s₁ := hG.add_memInProof a₁ a₁
    have s₂ := hG.add_memInProof (i := 4) s₁ (hG.up a₂ (by norm_num))
    have := hGG'.le s₂ (by norm_num)
    rw [hN₁, hN₂]
    exact_mod_cast (show 2 * _ + _ ≤ G' g by omega)
  unfold EtaleCoordinates.integralIdentity
  push_cast at lin singleIdentity_8
  linarith

end Arithmetic.V.EffectiveLogDerivatives.PlaceDeterminants
