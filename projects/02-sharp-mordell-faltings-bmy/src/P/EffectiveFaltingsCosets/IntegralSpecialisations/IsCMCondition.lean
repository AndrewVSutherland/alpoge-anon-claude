module
public import P.EffectiveFaltingsCosets.IntegralSpecialisations.LamMatrixDetCondition
public import P.EffectiveFunctionFields.DivisorialForms.MvPolynomial3
public import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.GCondition_4
open Module MvPolynomial Arithmetic.V.EffectiveForm UnivConditionCondition GPointConditionCondition.MonomialZeroEqZeroOfAevalEqZeroTheory

variable {G : ℕ → ℕ} {g : ℕ} {γ k : Type} [Fintype γ] [Field k] [CharZero k] {c : γ → k} {r : ℕ} {ι : Type}
  {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : LogForms ρ} {K : Type} [Field K] [CharZero K] [Algebra k K]
  {o : Fin (r + 1)} {ξ : Fin (r + 1) → K} {Φ : ω.DerivDerivationVolumeMinorData o ξ} {U : Finset γ} {T : Finset (Fin (r + 1))}

private theorem boundedDegree_18 {σ : Type} {m m' : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded m P) (h : m ≤ m') :
    Bounded m' P :=
  (boundedDegree_2 σ σ m m' P 0).1 h hP

private theorem algOfSize {τ L : Type} [CommRing L] {y : τ → L} {x : L} {m m' : ℕ} (h : m ≤ m')
    (hx : AlgOfSize m y x) : AlgOfSize m' y x := by
  obtain ⟨H, h0, hb, he⟩ := hx
  exact ⟨H, h0, boundedDegree_18 hb h, he⟩

private theorem algOfSize_2 {τ L : Type} [CommRing L] (y : τ → L) {m : ℕ} (hm : 1 ≤ m) : AlgOfSize m y 0 :=
  ⟨X none, X_ne_zero _, boundedDegree_18 ((boundedDegree_2 (Option τ) τ 1 1 0 0).2.2.1 none) hm, by simp⟩

private theorem cardLeG (hΦ : Φ.GenCardCondition g c U T) : Fintype.card (U ⊕ T) ≤ g := by
  have h := hΦ.2.1
  have hU : U.card ≤ Fintype.card γ := Finset.card_le_univ U
  have hT : T.card ≤ r + 1 := (Finset.card_le_univ T).trans (Fintype.card_fin _).le
  rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe]
  omega

private theorem addBound_6 (hΦ : Φ.GenCardCondition g c U T) : Φ.n ≤ g := by
  obtain ⟨a, ha⟩ := hΦ.2.2.2.1
  have hinj : Function.Injective a := by
    intro i j hij
    have h := ha i j
    rw [← hij, ha i i, if_pos rfl] at h
    by_contra hNeInProof
    rw [if_neg hNeInProof] at h
    exact one_ne_zero h
  have h := Fintype.card_le_of_injective a hinj
  rw [Fintype.card_fin, Fintype.card_fin] at h
  have := hΦ.2.1
  omega

private theorem algOfSizeDep_5 (hΦ : Φ.GenCardCondition g c U T) (i : Fin Φ.n) {m : ℕ} (hm : g ≤ m) (t : U ⊕ T) :
    AlgOfSize m (depInProof_14 c U ξ T) (Φ.D i (depInProof_14 c U ξ T t)) := by
  cases t with
  | inl j =>
    have h : Φ.D i (depInProof_14 c U ξ T (Sum.inl j)) = 0 := Derivation.map_algebraMap _ _
    rw [h]
    exact algOfSize_2 _ (by have := hΦ.2.1; omega)
  | inr t => exact algOfSize hm ((hΦ.2.2.2.2.2.2 t).2 i)

private theorem quotOfSizeFinsuppMembership {b : Fin (r + 1)} (hb : ξ b ≠ 0) (β : Fin (r + 1) → Bool) (l : Fin (r + 1))
    {m : ℕ} (hm : 2 ≤ m) : QuotOfSize m ξ (ξ l / ξ b) ∧ QuotOfSize m ξ (sizeZMod ξ b β l) := by
  have hX : ∀ i, Bounded m (X i : MvPolynomial (Fin (r + 1)) ℤ) := fun i =>
    boundedDegree_18 ((boundedDegree_2 (Fin (r + 1)) (Fin (r + 1)) 1 1 0 0).2.2.1 i) (by omega)
  have ecInProof_2 : Bounded m (X b + X l : MvPolynomial (Fin (r + 1)) ℤ) :=
    boundedDegree_18 ((boundedDegree_2 (Fin (r + 1)) (Fin (r + 1)) 1 1 (X b) (X l)).2.2.2.2.2.1
      ((boundedDegree_2 (Fin (r + 1)) (Fin (r + 1)) 1 1 0 0).2.2.1 b)
      ((boundedDegree_2 (Fin (r + 1)) (Fin (r + 1)) 1 1 0 0).2.2.1 l)) hm
  have hq : QuotOfSize m ξ (ξ l / ξ b) :=
    ⟨X l, X b, hX l, hX b, by simpa using hb, by rw [aeval_X, aeval_X]; field_simp⟩
  refine ⟨hq, ?_⟩
  unfold sizeZMod
  cases h : β l with
  | false => exact hq
  | true =>
    refine ⟨X b + X l, X b, ecInProof_2, hX b, by simpa using hb, ?_⟩
    simp only [map_add, aeval_X, cond_true]
    field_simp

private theorem finsuppLeCard (hG : ValuationCondition G) (g : ℕ) : (2 ^ (g + 1) + 1) ^ (g + 1) ^ (g + 1) * g * g ≤ G^[3] g := by
  set A := (g + 2) ^ (g + 2) with hAEqAdd
  have hA : A ≤ G g := hG.2 g
  have hA1 : 0 < A := Nat.pow_pos (by omega)
  have h1 : 2 ^ (g + 1) + 1 ≤ A := by
    have h4 : 2 ^ (g + 2) ≤ A := Nat.pow_le_pow_left (by omega) _
    have h5 := Nat.one_le_two_pow (n := g + 1)
    rw [pow_succ 2 (g + 1)] at h4
    omega
  have h2 : (g + 1) ^ (g + 1) ≤ A :=
    (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have h3 : g * g ≤ A := by
    have h6Impl : g * g ≤ (g + 2) ^ 2 := by nlinarith
    exact h6Impl.trans (Nat.pow_le_pow_right (by omega) (by omega))
  calc (2 ^ (g + 1) + 1) ^ (g + 1) ^ (g + 1) * g * g
        = (2 ^ (g + 1) + 1) ^ (g + 1) ^ (g + 1) * (g * g) := by ring
    _ ≤ A ^ A * A := Nat.mul_le_mul ((Nat.pow_le_pow_left h1 _).trans (Nat.pow_le_pow_right hA1 h2)) h3
    _ = A ^ (A + 1) := by ring
    _ ≤ (A + 2) ^ (A + 2) := (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
    _ ≤ G A := hG.2 A
    _ ≤ G (G g) := hG.1 hA
    _ ≤ G^[3] g := hG.powLeSize (i := 2) (j := 3) (by norm_num) le_rfl

private def polynomialInProof_99 {σ : Type} (v : σ → K) (H : MvPolynomial (Option σ) ℤ) : Polynomial K :=
  (optionEquivLeft ℤ σ H).map (aeval v).toRingHom

private theorem polynomialEqAeval_28 {σ : Type} (v : σ → K) (H : MvPolynomial (Option σ) ℤ) (x : K) :
    (polynomialInProof_99 v H).eval x = aeval (fun o : Option σ => o.elim x v) H := by
  unfold polynomialInProof_99
  rw [Polynomial.eval_map]
  induction H using MvPolynomial.induction_on with
  | C a =>
    simp only [map_intCast, aeval_C, algebraMap_int_eq, eq_intCast]
    exact map_intCast (Polynomial.eval₂RingHom _ x) a
  | add p q hp hq => rw [map_add, Polynomial.eval₂_add, hp, hq, map_add]
  | mul_X p o hp =>
    rw [map_mul, Polynomial.eval₂_mul, hp, map_mul]
    cases o with
    | none => simp [optionEquivLeft_X_none]
    | some s => simp [optionEquivLeft_X_some]

private theorem polynomialNeZero_28 {σ : Type} {v : σ → K} (hvImpl : AlgebraicIndependent ℚ v)
    {H : MvPolynomial (Option σ) ℤ} (hH : H ≠ 0) : polynomialInProof_99 v H ≠ 0 := by
  have hinj : Function.Injective (aeval v : MvPolynomial σ ℤ →ₐ[ℤ] K).toRingHom := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    change aeval v p = 0 at hp
    rw [← aeval_map_algebraMap ℚ] at hp
    exact map_injective _ (algebraMap ℤ ℚ).injective_int (by rw [hvImpl.eq_zero_of_aeval_eq_zero _ hp, map_zero])
  unfold polynomialInProof_99
  rw [Ne, Polynomial.map_eq_zero_iff hinj]
  exact fun h => hH ((optionEquivLeft ℤ σ).injective (by rw [h, map_zero]))

private theorem polynomialLeE {σ : Type} (v : σ → K) {H : MvPolynomial (Option σ) ℤ} {e : ℕ}
    (hH : Bounded e H) : (polynomialInProof_99 v H).natDegree ≤ e :=
  Polynomial.natDegree_map_le.trans
    ((boundedDegree_2 σ σ e e 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 H hH).1

abbrev IsCMCondition (g : ℕ) (Φ : ω.DerivDerivationVolumeMinorData o ξ) (c : γ → k) (U : Finset γ) (T : Finset (Fin (r + 1))) : Type :=
  {β : K × Fin Φ.n // AlgOfSize g (depInProof_14 c U ξ T) β.1 ∧ Φ.D β.2 β.1 ≠ 0}

theorem isCMConditionLePow (hG : ValuationCondition G) (hΦ : Φ.GenCardCondition g c U T) :
    Finite (IsCMCondition g Φ c U T) ∧ Nat.card (IsCMCondition g Φ c U T) ≤ G^[3] g := by
  classical
  let S := (mvPolynomialInProof_368 (Option (U ⊕ T)) g).filter fun H => H ≠ 0 ∧ Bounded g H
  let F : Finset K := S.biUnion fun H => (polynomialInProof_99 (depInProof_14 c U ξ T) H).roots.toFinset
  have hmem : ∀ β : IsCMCondition g Φ c U T, β.1.1 ∈ F := by
    intro β
    obtain ⟨H, hH0, boundedDegree_138, hHe⟩ := β.2.1
    refine Finset.mem_biUnion.2 ⟨H, Finset.mem_filter.2 ⟨hMemMvPolynomial boundedDegree_138, hH0, boundedDegree_138⟩, ?_⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (polynomialNeZero_28 hΦ.2.2.2.2.1 hH0), Polynomial.IsRoot,
      polynomialEqAeval_28]
    exact hHe
  let f : IsCMCondition g Φ c U T → F × Fin Φ.n := fun β => (⟨β.1.1, hmem β⟩, β.1.2)
  have hf : Function.Injective f := by
    intro β β' h
    simp only [f, Prod.mk.injEq, Subtype.mk.injEq] at h
    exact Subtype.ext (Prod.ext h.1 h.2)
  refine ⟨Finite.of_injective f hf, ?_⟩
  have hcard : Nat.card (IsCMCondition g Φ c U T) ≤ F.card * Φ.n := by
    refine (Nat.card_le_card_of_injective f hf).trans_eq ?_
    rw [Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_coe, Fintype.card_fin]
  have hF : F.card ≤ S.card * g := by
    refine Finset.card_biUnion_le.trans ((Finset.sum_le_sum fun H hH => ?_).trans_eq
      (by rw [Finset.sum_const, smul_eq_mul]))
    exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans
      (polynomialLeE _ (Finset.mem_filter.1 hH).2.2))
  have hσ : Fintype.card (Option (U ⊕ T)) ≤ g + 1 := by
    rw [Fintype.card_option]
    have := cardLeG hΦ
    omega
  have hS : S.card ≤ (2 ^ (g + 1) + 1) ^ (g + 1) ^ (g + 1) :=
    (Finset.card_filter_le _ _).trans (mvPolynomialLeCard_4.trans
      (Nat.pow_le_pow_right (by positivity) (Nat.pow_le_pow_right (by omega) hσ)))
  calc Nat.card (IsCMCondition g Φ c U T) ≤ F.card * Φ.n := hcard
    _ ≤ S.card * g * g := Nat.mul_le_mul hF (addBound_6 hΦ)
    _ ≤ (2 ^ (g + 1) + 1) ^ (g + 1) ^ (g + 1) * g * g := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hS)
    _ ≤ G^[3] g := finsuppLeCard hG g

theorem algOfSizeDep (hΦ : Φ.GenCardCondition g c U T) (j : γ) :
    AlgOfSize g (depInProof_14 c U ξ T) (algebraMap k K (c j)) := by
  obtain ⟨H, hH0, boundedDegree_138, hHe⟩ := hΦ.2.2.2.2.2.1 j
  refine ⟨rename (Option.map Sum.inl) H, fun h => hH0 (rename_injective _ (Option.map_injective Sum.inl_injective)
    (by rw [h, map_zero])), (boundedDegree_2 (Option U) (Option (U ⊕ T)) g g H 0).2.2.2.2.2.2.2.2.2.1 boundedDegree_138 _, ?_⟩
  rw [aeval_rename]
  have e : ((fun o : Option (U ⊕ T) => o.elim (algebraMap k K (c j)) (depInProof_14 c U ξ T)) ∘ Option.map Sum.inl) =
      algebraMap k K ∘ fun o : Option U => o.elim (c j) fun j : U => c j := by
    funext o
    cases o <;> rfl
  rw [e, aeval_algebraMap_apply, hHe, map_zero]

theorem algOfSize_10 (hΦ : Φ.GenCardCondition g c U T) (l : Fin (r + 1)) :
    AlgOfSize g (depInProof_14 c U ξ T) (ξ l) :=
  (hΦ.2.2.2.2.2.2 l).1

theorem algOfSizeSizeZMod (hL : SizeCalculus.ModelCondition G) (hG : ValuationCondition G) (hΦ : Φ.GenCardCondition g c U T) {b : Fin (r + 1)} (hb : ξ b ≠ 0)
    (β : Fin (r + 1) → Bool) (l : Fin (r + 1)) :
    AlgOfSize (G^[2] g) (depInProof_14 c U ξ T) (ξ l / ξ b) ∧
      AlgOfSize (G^[2] g) (depInProof_14 c U ξ T) (sizeZMod ξ b β l) := by
  obtain ⟨-, toSInProof, -⟩ := hL
  let E : FieldCharZeroCharZeroQuotData := { K := K, τ := U ⊕ T, y := depInProof_14 c U ξ T, indep := hΦ.2.2.2.2.1 }
  have hw : ∀ l, AlgOfSize (G g) E.y (ξ l) := fun l => algOfSize (hG.bLePow 1 g) (hΦ.2.2.2.2.2.2 l).1
  have h2 : 2 ≤ G g := by have := hG.addBound_4 g; omega
  obtain ⟨hq1Impl, hq2Impl⟩ := quotOfSizeFinsuppMembership hb β l h2
  exact ⟨(toSInProof E (G g) (Fin (r + 1))).1 ξ _ hw hq1Impl, (toSInProof E (G g) (Fin (r + 1))).1 ξ _ hw hq2Impl⟩

theorem algOfSizeDep_4 (hL : SizeCalculus.ModelCondition G) (hG : ValuationCondition G) (hΦ : Φ.GenCardCondition g c U T) {m : ℕ} (hm : g ≤ m)
    {u : K} (hu : AlgOfSize m (depInProof_14 c U ξ T) u) (i : Fin Φ.n) :
    AlgOfSize (G^[3] m) (depInProof_14 c U ξ T) u⁻¹ ∧ AlgOfSize (G^[3] m) (depInProof_14 c U ξ T) (Φ.D i u / u) := by
  haveI := ofAlgebraMapEq (k := k) (K := K)
  obtain ⟨phiInProof_4, -, -, -, -, -, -, ofSymmApply, -⟩ := hL
  let E : FieldCharZeroCharZeroQuotData := { K := K, τ := U ⊕ T, y := depInProof_14 c U ξ T, indep := hΦ.2.2.2.2.1 }
  have hcard : Fintype.card E.τ ≤ m := (cardLeG hΦ).trans hm
  have hinv : AlgOfSize (G m) E.y u⁻¹ := (phiInProof_4 E m u u hu hu).2.2.2.1
  have hD : AlgOfSize (G m) E.y (Φ.D i u) :=
    ofSymmApply E m ((Φ.D i).restrictScalars ℚ) u ⟨hcard, hcard, algOfSizeDep_5 hΦ i hm⟩ hu
  have hq : AlgOfSize (G (G m)) E.y (Φ.D i u / u) := by
    rw [div_eq_mul_inv]
    exact (phiInProof_4 E (G m) _ _ hD hinv).2.1
  exact ⟨algOfSize (hG.powLeSize (i := 1) (j := 3) (by norm_num) le_rfl) hinv,
    algOfSize (hG.powLeSize (i := 2) (j := 3) (by norm_num) le_rfl) hq⟩

theorem algOfSizeDep_3 (hL : SizeCalculus.ModelCondition G) (hG : ValuationCondition G) (hΦ : Φ.GenCardCondition g c U T) {m : ℕ} (hm : g ≤ m)
    (y : Fin Φ.n → K) (hy : ∀ i, AlgOfSize m (depInProof_14 c U ξ T) (y i)) :
    AlgOfSize (G^[5] m) (depInProof_14 c U ξ T) (matrixDet_9 Φ y) := by
  have hNormLeX : ∀ a t, AlgOfSize (G^[3] m) (depInProof_14 c U ξ T) (Φ.D t (y a) / y a) := fun a t =>
    (algOfSizeDep_4 hL hG hΦ hm (hy a) t).2
  obtain ⟨-, toSInProof, -⟩ := hL
  let E : FieldCharZeroCharZeroQuotData := { K := K, τ := U ⊕ T, y := depInProof_14 c U ξ T, indep := hΦ.2.2.2.2.1 }
  have hn : Fintype.card (Fin Φ.n) ≤ G^[3] m := by
    rw [Fintype.card_fin]
    exact ((addBound_6 hΦ).trans hm).trans (hG.bLePow 3 m)
  have h := (toSInProof E (G^[3] m) (Fin Φ.n)).2 (Matrix.of fun a t => Φ.D t (y a) / y a) hn fun a t => hNormLeX a t
  rw [← Function.iterate_succ_apply' G 3 m] at h
  exact algOfSize (hG.powLeSize (by norm_num) le_rfl) h

end Corollaries.LogCotangent.GCondition_4
