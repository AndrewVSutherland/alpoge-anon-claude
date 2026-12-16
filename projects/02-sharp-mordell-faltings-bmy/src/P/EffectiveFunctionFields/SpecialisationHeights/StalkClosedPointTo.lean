import P.EffectiveFunctionFields.SpecialisationHeights.ValuationConditionCondition
import P.EffectiveFunctionFields.SpecialisationHeights.Height

noncomputable section

namespace Arithmetic.MilnorWood.Cone
open MvPolynomial Arithmetic.V.EffectiveForm

section Values
variable {K F : Type} [Field K] [Field F] (z : FieldPointAbsoluteValueStrictData K F)

private lemma FieldPointAbsoluteValueStrictData.pointEq {y : K} (h : y ∈ z.A) : z.val y = z.φ ⟨y, h⟩ := by
  simp [FieldPointAbsoluteValueStrictData.val, h]

private lemma FieldPointAbsoluteValueStrictData.valuationEqOne : z.val 1 = 1 := by
  rw [FieldPointAbsoluteValueStrictData.pointEq z z.A.one_mem]; exact map_one z.φ

private lemma FieldPointAbsoluteValueStrictData.algebraMapInProof_2 {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) : z.val (x * y) = z.val x * z.val y := by
  rw [FieldPointAbsoluteValueStrictData.pointEq z (z.A.mul_mem hx hy), FieldPointAbsoluteValueStrictData.pointEq z hx, FieldPointAbsoluteValueStrictData.pointEq z hy, ← map_mul]; rfl

private lemma FieldPointAbsoluteValueStrictData.mvPolynomialIdentity_16 {ι : Type} (w : ι → K) (hw : ∀ i, w i ∈ z.A) (p : MvPolynomial ι ℤ) :
    aeval w p ∈ z.A ∧ z.val (aeval w p) = aeval (z.val ∘ w) p := by
  let w' : ι → z.A := fun i => ⟨w i, hw i⟩
  have h1 : aeval w p = z.A.subtype.toIntAlgHom (aeval w' p) := by
    rw [comp_aeval_apply]; rfl
  have hmem : aeval w p ∈ z.A := h1 ▸ (aeval w' p).2
  refine ⟨hmem, ?_⟩
  have h2 : (⟨aeval w p, hmem⟩ : z.A) = aeval w' p := Subtype.ext h1
  have h3 : z.val ∘ w = z.φ.toIntAlgHom ∘ w' := funext fun i => FieldPointAbsoluteValueStrictData.pointEq z (hw i)
  rw [FieldPointAbsoluteValueStrictData.pointEq z hmem, h2, h3]
  exact comp_aeval_apply (f := w') z.φ.toIntAlgHom p

private lemma aevalMemSubring {ι : Type} (f : ι → F) (p : MvPolynomial ι ℤ) :
    aeval f p ∈ Subfield.closure (Set.range f) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp => rw [map_mul, aeval_X]; exact mul_mem hp (Subfield.subset_closure ⟨i, rfl⟩)

end Values

section PairFilterLogUpdateCommData

private lemma boundedDegree {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded g P) :
    Bounded g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private lemma algOfSize {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : AlgOfSize g y x) : AlgOfSize g' y x := by
  obtain ⟨H, hH, hb, he⟩ := hx
  exact ⟨H, hH, boundedDegree h hb, he⟩

private lemma boundedDegreeMvPolynomial_2 {σ : Type} (g : ℕ) : Bounded g (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  simpa [support_one] using Nat.one_le_two_pow

private lemma boundedDegreeMvPolynomial {σ : Type} [DecidableEq σ] (i : σ) : Bounded 1 (X i : MvPolynomial σ ℤ) := by
  refine ⟨(totalDegree_X i).le, ?_⟩
  rw [support_X, Finset.sum_singleton, coeff_X]
  norm_num

private lemma addBound_619 {G : ℕ → ℕ} (hG : ValuationCondition G) (b : ℕ) : b + 1 ≤ G b :=
  (Nat.le_self_pow (by omega) (b + 2)).trans' (by omega) |>.trans (hG.2 b)

private lemma bLePow_7 {G : ℕ → ℕ} (hG : ValuationCondition G) : ∀ (k b : ℕ), b ≤ G^[k] b
  | 0, _ => le_rfl
  | k + 1, b => by
    rw [Function.iterate_succ_apply']
    exact (bLePow_7 hG k b).trans ((Nat.le_succ _).trans (addBound_619 hG _))

private lemma powBoundInProof_940 {G : ℕ → ℕ} (hG : ValuationCondition G) {k m : ℕ} (h : k ≤ m) (b : ℕ) : G^[k] b ≤ G^[m] b := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Function.iterate_add_apply]
  exact (hG.1.iterate k) (bLePow_7 hG j b)

end PairFilterLogUpdateCommData

namespace submoduleInProof_4
variable {n : ℕ} (X : submoduleInProof_4 n)

private def indepInProof_4 : FieldCharZeroCharZeroQuotData where
  K := X.K
  τ := Fin n
  y := X.τ
  indep := X.basis.1

private lemma aevalNeZero_38 {H : MvPolynomial (Fin n) ℤ} (hH : H ≠ 0) : aeval X.τ H ≠ 0 := by
  intro h
  apply hH
  have h1 : aeval X.τ (map (algebraMap ℤ ℚ) H) = 0 := by rw [aeval_map_algebraMap]; exact h
  have h2 := X.basis.1.eq_zero_of_aeval_eq_zero _ h1
  exact map_injective _ (algebraMap ℤ ℚ).injective_int (h2.trans (map_zero _).symm)

private lemma algOfSize_69 {G : ℕ → ℕ} (phiInProof_4 : SizeCalculus.AlgOfSizeNatAbsCondition G) (l : Fin n) : AlgOfSize (G 1) X.τ (X.τ l) := by
  have h0 : AlgOfSize 1 X.τ (0 : X.K) := ⟨MvPolynomial.X none, X_ne_zero _, boundedDegreeMvPolynomial _, by simp⟩
  exact (phiInProof_4 X.indepInProof_4 1 0 0 h0 h0).2.2.2.2.1 l

variable {E : Type} [Field E] (z : FieldPointAbsoluteValueStrictData X.K E) {G : ℕ → ℕ} {e : ℕ}

private lemma algOfSizeIndepNe (hG : ValuationCondition G) (phiInProof_4 : SizeCalculus.AlgOfSizeNatAbsCondition G) (hgen : X.FilterCondition z e) {g : ℕ} (hg : G g ≤ e)
    {x : X.K} (hx0 : x ≠ 0) (hx : AlgOfSize g X.τ x) : z.val x ≠ 0 ∧ z.val x⁻¹ = (z.val x)⁻¹ := by
  have hinv : AlgOfSize (G g) X.τ x⁻¹ := (phiInProof_4 X.indepInProof_4 g x x hx hx).2.2.2.1
  have hxA := hgen x (algOfSize (((Nat.le_succ g).trans (addBound_619 hG g)).trans hg) hx)
  have hIABound := hgen _ (algOfSize hg hinv)
  have hmul : z.val x * z.val x⁻¹ = 1 := by
    rw [← FieldPointAbsoluteValueStrictData.algebraMapInProof_2 z hxA hIABound, mul_inv_cancel₀ hx0, FieldPointAbsoluteValueStrictData.valuationEqOne]
  exact ⟨left_ne_zero_of_mul_eq_one hmul, eq_inv_of_mul_eq_one_right hmul⟩

private lemma aevalNeZero_61 (hG : ValuationCondition G) (phiInProof_4 : SizeCalculus.AlgOfSizeNatAbsCondition G) (hR : SizeCalculus.AlgOfSizeQuotOfSizeCondition G) (hgen : X.FilterCondition z e)
    {g : ℕ} (hg : G (G g) ≤ e) {ι : Type} (w : ι → X.K) (hw : ∀ i, AlgOfSize g X.τ (w i))
    (p : MvPolynomial ι ℤ) (hp : Bounded g p) (hNeInProof : aeval w p ≠ 0) : z.val (aeval w p) ≠ 0 := by
  have hq : QuotOfSize g w (aeval w p) := ⟨p, 1, hp, boundedDegreeMvPolynomial_2 g, by simp, by simp⟩
  have hx : AlgOfSize (G g) X.τ (aeval w p) := (hR X.indepInProof_4 g ι).1 w _ hw hq
  exact (X.algOfSizeIndepNe z hG phiInProof_4 hgen hg hNeInProof hx).1

end submoduleInProof_4

theorem stalkClosedPointToInProof : FilterConditionCondition_2 := by
  intro G G' hL hS s n X E _ z hns hgen
  obtain ⟨hG, hitImpl⟩ := hL
  obtain ⟨phiInProof_4, hR, -, -, hQ, -⟩ := hS
  have hle : ∀ k ≤ 99, G^[k] s ≤ G' s := fun k hk => (powBoundInProof_940 hG hk s).trans (hitImpl s)
  have h1 : G s ≤ G' s := hle 1 (by norm_num)
  have h2 : G (G s) ≤ G' s := hle 2 (by norm_num)
  have h3 : G (G (G s)) ≤ G' s := hle 3 (by norm_num)
  have hs : ∀ x, AlgOfSize s X.τ x → x ∈ z.A := fun x hx =>
    hgen x (algOfSize ((Nat.le_succ s).trans ((addBound_619 hG s).trans h1)) hx)
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨H, hH0, boundedDegree_138, cardFinset⟩
    have hτ : ∀ l, AlgOfSize (G (s + 1)) X.τ (X.τ l) := fun l =>
      algOfSize (hG.1 (by omega)) (X.algOfSize_69 phiInProof_4 l)
    have hg : G (G (G (s + 1))) ≤ G' s :=
      (hG.1 (hG.1 (hG.1 (addBound_619 hG s)))).trans (hle 4 (by norm_num))
    have hgs : s ≤ G (s + 1) := (Nat.le_succ s).trans ((Nat.le_succ _).trans (addBound_619 hG _))
    have hMulEqMapMul : ∀ l, X.τ l ∈ z.A := fun l =>
      hgen _ (algOfSize ((show G (s + 1) ≤ G (G (G (s + 1))) from bLePow_7 hG 2 _).trans hg) (hτ l))
    apply X.aevalNeZero_61 z hG phiInProof_4 hR hgen hg X.τ hτ H (boundedDegree hgs boundedDegree_138) (X.aevalNeZero_38 hH0)
    rw [(FieldPointAbsoluteValueStrictData.mvPolynomialIdentity_16 z X.τ hMulEqMapMul H).2]
    exact cardFinset
  · exact fun x hx0 hx => X.algOfSizeIndepNe z hG phiInProof_4 hgen h1 hx0 hx
  · intro ι _ w hw
    have hwA : ∀ i, w i ∈ z.A := fun i => hs _ (hw i)
    refine ⟨fun p => ⟨(FieldPointAbsoluteValueStrictData.mvPolynomialIdentity_16 z w hwA p).2, fun hp hz => ?_⟩, fun hcard x hx hxs => ?_⟩
    · by_contra hNeInProof
      exact X.aevalNeZero_61 z hG phiInProof_4 hR hgen h2 w hw p hp hNeInProof ((FieldPointAbsoluteValueStrictData.mvPolynomialIdentity_16 z w hwA p).2.trans hz)
    · obtain ⟨a, b, ha, hb, hb0Impl, hab⟩ :=
        (hQ X.indepInProof_4 s ι w x ⟨(show Fintype.card X.indepInProof_4.τ = n from Fintype.card_eq_nat_card.trans
          ((Nat.card_eq_fintype_card (α := Fin n)).trans (Fintype.card_fin n))).le.trans hns, hcard, hw⟩ hxs hx : QuotOfSize (G s) w x)
      have hwG : ∀ i, AlgOfSize (G s) X.τ (w i) := fun i =>
        algOfSize ((Nat.le_succ s).trans (addBound_619 hG s)) (hw i)
      have hbv := X.aevalNeZero_61 z hG phiInProof_4 hR hgen h3 w hwG b hb hb0Impl
      obtain ⟨hMem_21, hMvPolynomial⟩ := FieldPointAbsoluteValueStrictData.mvPolynomialIdentity_16 z w hwA b
      obtain ⟨-, hValues_9⟩ := FieldPointAbsoluteValueStrictData.mvPolynomialIdentity_16 z w hwA a
      have hvalImpl : z.val (aeval w b) * z.val x = z.val (aeval w a) := by
        rw [← FieldPointAbsoluteValueStrictData.algebraMapInProof_2 z hMem_21 (hs x hxs)]
        exact congrArg z.val hab
      have hxv : z.val x = aeval (z.val ∘ w) a / aeval (z.val ∘ w) b := by
        rw [← hValues_9, ← hMvPolynomial, eq_div_iff hbv, mul_comm, hvalImpl]
      rw [hxv]
      exact div_mem (aevalMemSubring _ a) (aevalMemSubring _ b)

end Arithmetic.MilnorWood.Cone
