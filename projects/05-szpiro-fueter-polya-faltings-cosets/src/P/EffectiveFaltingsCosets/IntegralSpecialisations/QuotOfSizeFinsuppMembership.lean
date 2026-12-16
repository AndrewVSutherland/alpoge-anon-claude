module
public import P.EffectiveFaltingsCosets.IntegralSpecialisations.Coeff
public import P.EffectiveFaltingsCosets.IntegralSpecialisations.GenGenIdentity

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.GPointConditionCondition
open NumberField Height Module MvPolynomial AbcStatement Arithmetic.V Arithmetic.V.EffectiveForm

namespace HderivHentryTheory

private theorem addBound_9 {G : ℕ → ℕ} (hG : ValuationCondition G) (b : ℕ) : b ≤ G b :=
  (Nat.le_add_right b 2).trans ((Nat.le_self_pow (by omega) _).trans (hG.2 b))

private theorem monotoneGtPow {G : ℕ → ℕ} (hG : ValuationCondition G) (b : ℕ) {i j : ℕ} (hij : i ≤ j) : G^[i] b ≤ G^[j] b :=
  (monotone_nat_of_le_succ (f := fun k => G^[k] b) fun k => by
    show G^[k] b ≤ G^[k + 1] b
    rw [Function.iterate_succ_apply']
    exact addBound_9 hG _) hij

private theorem addBound_114 {G : ℕ → ℕ} (hG : ValuationCondition G) (b : ℕ) : 2 * b + 1 ≤ G b := by
  have h1 : (b + 2) ^ 2 ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  nlinarith [hG.2 b]

private theorem boundedDegree {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded g P) :
    Bounded g' P :=
  (boundedDegree_2 σ σ g g' P 0).1 h hP

private theorem boundedDegreeMvPolynomial {σ : Type} (i : σ) : Bounded 1 (X i : MvPolynomial σ ℤ) :=
  (boundedDegree_2 σ σ 1 1 0 0).2.2.1 i

private theorem boundedDegreeMvPolynomial_4 {σ : Type} {g : ℕ} (a : ℤ) (ha : a.natAbs ≤ 2 ^ g) : Bounded g (C a : MvPolynomial σ ℤ) :=
  (boundedDegree_2 σ σ g g 0 0).2.2.2.1 a ha

private theorem boundedDegree_3 {σ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded g P) (hQ : Bounded g' Q) :
    Bounded (g + g') (P * Q) :=
  (boundedDegree_2 σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

private theorem boundedDegreeRename {σ τ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (f : σ → τ) (hP : Bounded g P) :
    Bounded g (rename f P) :=
  (boundedDegree_2 σ τ g g P 0).2.2.2.2.2.2.2.2.2.1 hP f

private theorem boundedDegreeMembership_2 {σ ι : Type} {g : ℕ} (s : Finset ι) (f : ι → MvPolynomial σ ℤ)
    (hf : ∀ i ∈ s, Bounded g (f i)) : Bounded (g + s.card) (∑ i ∈ s, f i) :=
  ((boundedDegree_2 σ ι g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 s f hf).1

private theorem algOfSize {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : AlgOfSize g y x) : AlgOfSize g' y x := by
  obtain ⟨H, h0, hb, he⟩ := hx
  exact ⟨H, h0, boundedDegree h hb, he⟩

private theorem quotOfSize {τ K : Type} [CommRing K] {w : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : QuotOfSize g w x) : QuotOfSize g' w x := by
  obtain ⟨a, b, ha, hb, h0, he⟩ := hx
  exact ⟨a, b, boundedDegree h ha, boundedDegree h hb, h0, he⟩

private theorem algOfSize_2 {τ K : Type} [CommRing K] (y : τ → K) {g : ℕ} (hg : 1 ≤ g) : AlgOfSize g y 0 :=
  ⟨X none, X_ne_zero _, boundedDegree hg (boundedDegreeMvPolynomial none), by simp⟩

private theorem algOfSize_5 {τ K : Type} [CommRing K] (y : τ → K) {g : ℕ} (hg : 2 ≤ g) : AlgOfSize g y 1 := by
  have hL := boundedDegree_2 (Option τ) (Option τ) 1 g (X none) (C (-1))
  have h2 : Bounded 2 (X none + C (-1) : MvPolynomial (Option τ) ℤ) :=
    hL.2.2.2.2.2.1 (hL.2.2.1 none) (hL.2.2.2.1 (-1) (by norm_num))
  have e : (X none - 1 : MvPolynomial (Option τ) ℤ) = X none + C (-1) := by simp [sub_eq_add_neg]
  refine ⟨X none - 1, fun h => ?_, ?_, by simp⟩
  · have := congrArg (eval fun _ => (0 : ℤ)) h
    simp at this
  · rw [e]
    exact (boundedDegree_2 (Option τ) (Option τ) 2 g (X none + C (-1)) 0).1 hg h2

private theorem aevalIdentity_48 {k : Type} [Field k] {r : ℕ} (θ : k)
    (q : MvPolynomial (Option (Fin (r + 1))) ℤ) {L : Type} [CommRing L] [Algebra k L]
    (y : Option (Fin (r + 1)) → L) (hy : y none = algebraMap k L θ) :
    aeval y q = aeval (y ∘ some) (GeneratedCotangent.specialise θ q) := by
  unfold GeneratedCotangent.specialise
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p n hp =>
    simp only [map_mul, hp, aeval_X]
    congr 1
    cases n with
    | none => simp [hy]
    | some l => simp

variable {C : Type} [Field C] [CharZero C]

private def valueImpl {ι : Type} (W : ι → C) (i : ι) : gen W := ⟨W i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩

private theorem mvPolynomialIdentity_3 {ι : Type} (W : ι → C) {σ : Type} (f : σ → gen W) (p : MvPolynomial σ ℤ) :
    ((aeval f p : gen W) : C) = aeval (fun o => (f o : C)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p o hp => simp [hp]

private theorem quotOfSizeValue (S : UltrafilterTendstoTendstoCharZero) [Algebra S.k C] [Algebra S.E C] [IsScalarTower S.k S.E C] {N p : ℕ}
    {g : ℕ} (θ : S.k) (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (lam : Fin p × Fin S.ω.g → S.E)
    (y : Fin N × Fin (S.r + 1) → C) (n : Fin N → ℕ) (o : Fin N → Fin (S.r + 1)) (hLe_66 : S.ω.g ≤ g)
    (hc : ∀ a b l, Sized g θ (S.ω.c a b l)) (j : Fin N) (hn : 0 < n j ∧ n j ≤ g) (i : Fin p)
    (l : Fin (S.r + 1)) : QuotOfSize (2 * g + 1) (valueImpl (finsuppMembership θ lam y)) (coeff S θ lam y hθ n o j i l) := by
  choose q hq hqc using fun a => hc a (o j) l
  let f : Option (Fin (S.r + 1)) → Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) :=
    fun o' => o'.elim none fun l' => some (Sum.inr (j, l'))
  have hn0Impl : (n j : C) ≠ 0 := Nat.cast_ne_zero.2 hn.1.ne'
  refine ⟨∑ a, X (some (Sum.inl (i, a))) * rename f (q a), MvPolynomial.C (n j : ℤ), ?_, ?_, ?_, ?_⟩
  · refine boundedDegree ?_ (boundedDegreeMembership_2 Finset.univ _ fun a _ => boundedDegree_3 (boundedDegreeMvPolynomial _) (boundedDegreeRename f (hq a)))
    rw [Finset.card_univ, Fintype.card_fin]
    omega
  · exact boundedDegreeMvPolynomial_4 _ (by rw [Int.natAbs_natCast]; exact (hn.2.trans (by omega : g ≤ 2 * g + 1)).trans Nat.lt_two_pow_self.le)
  · intro h
    have h' := congrArg Subtype.val h
    rw [mvPolynomialIdentity_3] at h'
    simp at h'
    omega
  · apply Subtype.ext
    have htermImpl : ∀ a, aeval (fun o' => (valueImpl (finsuppMembership θ lam y) (f o') : C)) (q a) =
        aeval (fun m => y (j, m)) (S.ω.c a (o j) l) := by
      intro a
      rw [aevalIdentity_48 θ (q a) _ rfl, hqc a]
      rfl
    rw [MulMemClass.coe_mul, mvPolynomialIdentity_3, mvPolynomialIdentity_3]
    show _ * algebraMapLam_2 S lam y n o j i l = _
    simp only [algebraMapLam_2, aeval_C, map_sum, map_mul, aeval_X, aeval_rename, Function.comp_def, htermImpl]
    rw [eq_intCast, Int.cast_natCast, mul_inv_cancel_left₀ hn0Impl]
    rfl

end HderivHentryTheory

open HderivHentryTheory in
theorem quotOfSizeFinsuppMembership_2 {G : ℕ → ℕ} (hL : SizeCalculus.ModelCondition G) (hG : ValuationCondition G) (S : UltrafilterTendstoTendstoCharZero) (g : ℕ) (θ : S.k)
    (hS : S.GenCardCondition g θ) (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (C : Type) [Field C] [CharZero C]
    [Algebra S.k C] [Algebra S.E C] [IsScalarTower S.k S.E C] (N p : ℕ) (n : Fin N → ℕ)
    (o : Fin N → Fin (S.r + 1)) (y : Fin N × Fin (S.r + 1) → C) (lam : Fin p × Fin S.ω.g → S.E)
    (hlam : ∀ i, Exceptional g fun _ : Unit => lam i)
    (hy : ∀ j, 0 < n j ∧ n j ≤ g ∧ S.ω.AevalCondition (o j) (fun l => y (j, l))) (m : ℕ) (hgm : g ≤ m)
    (hcard : Fintype.card (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))) + 2 ≤ m)
    (T₀ : Finset (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))))
    (hind : AlgebraicIndependent ℚ fun t : T₀ => finsuppMembership θ lam y t)
    (heightLeFinrank : ∀ i, AlgOfSize m (fun t : T₀ => finsuppMembership θ lam y t) (finsuppMembership θ lam y i))
    (aevalEqPolynomial : Basis (Fin T₀.card) (gen (finsuppMembership θ lam y)) (Derivation ℚ (gen (finsuppMembership θ lam y)) (gen (finsuppMembership θ lam y))))
    (hSpanGtWithLp : HeightBounds.ArithmeticEffectiveFormCondition (rootSharpMordellConjecture_2 (finsuppMembership θ lam y) aevalEqPolynomial) (cardInProof_19 T₀)) (j₀ : Fin N) (J₀ : Fin T₀.card → Fin p)
    (h0 : adjugateEqPerm S θ lam y hθ n o j₀ aevalEqPolynomial J₀ ≠ 0) :
    (∀ J, QuotOfSize (G^[20] m) (rootSharpMordellConjecture_2 (finsuppMembership θ lam y) aevalEqPolynomial).x
      (adjugateEqPerm S θ lam y hθ n o j₀ aevalEqPolynomial J / adjugateEqPerm S θ lam y hθ n o j₀ aevalEqPolynomial J₀)) ∧
    ∀ J, AlgOfSize (G^[20] m) ((rootSharpMordellConjecture_2 (finsuppMembership θ lam y) aevalEqPolynomial).x ∘ cardInProof_19 T₀) (adjugateEqPerm S θ lam y hθ n o j₀ aevalEqPolynomial J) := by
  have logHeightInProof_8 := genGenIdentity hL hG (finsuppMembership θ lam y) T₀ aevalEqPolynomial m hcard hind heightLeFinrank
  obtain ⟨phiInProof_4, toSInProof, -, -, quotInProof_4, -, -, ofSymmApply, -⟩ := hL
  obtain ⟨_, hD, -⟩ := hS
  let E : FieldCharZeroCharZeroQuotData :=
    { K := gen (finsuppMembership θ lam y)
      τ := Fin T₀.card
      y := (rootSharpMordellConjecture_2 (finsuppMembership θ lam y) aevalEqPolynomial).x ∘ cardInProof_19 T₀
      indep := logHeightInProof_8.2.1 }
  have hm2Impl : 2 ≤ m := by omega
  have monicInProof_33 : m ≤ G m := addBound_9 hG m
  have hTm : T₀.card ≤ m := (Finset.card_le_univ T₀).trans (by omega)
  have hG2Impl : G m ≤ G (G m) := addBound_9 hG _
  have hG3 : G (G m) ≤ G (G (G m)) := addBound_9 hG _
  have hMulLtN := addBound_114 hG m
  have hτ : ∀ b, T₀.card ≤ b → Fintype.card E.τ ≤ b := fun b h => (Fintype.card_fin _).trans_le h
  have hx : ∀ b, AlgOfSize (G m) E.y ((rootSharpMordellConjecture_2 (finsuppMembership θ lam y) aevalEqPolynomial).x b) := logHeightInProof_8.2.2.1
  have hvalImpl : ∀ i, AlgOfSize (G m) E.y (valueImpl (finsuppMembership θ lam y) i) := by
    intro i
    by_cases hi : finsuppMembership θ lam y i = 0
    · have h0Impl : valueImpl (finsuppMembership θ lam y) i = 0 := Subtype.ext hi
      rw [h0Impl]
      exact algOfSize_2 _ (by omega)
    · have h1 : valueImpl (finsuppMembership θ lam y) i = (rootSharpMordellConjecture_2 (finsuppMembership θ lam y) aevalEqPolynomial).x (Fintype.equivFin _ i).succ :=
        Subtype.ext (by simp [valueImpl, rootSharpMordellConjecture_2, imLmEqReLm, cardInProof_20, corollariesLogCotangent_2, hi])
      rw [h1]
      exact hx _
  have hcoeff : ∀ i l, AlgOfSize (G (G m)) E.y (coeff S θ lam y hθ n o j₀ i l) := fun i l =>
    (toSInProof E (G m) _).1 (valueImpl (finsuppMembership θ lam y)) _ hvalImpl
      (quotOfSize (by omega)
        (quotOfSizeValue S θ hθ lam y n o hD.2.2.2.2.2.1 hD.2.2.2.2.2.2.2 j₀ ⟨(hy j₀).1, (hy j₀).2.1⟩ i l))
  have hderiv : ∀ t l, AlgOfSize (G (G m)) E.y (aevalEqPolynomial t (valuationIdentity_4 S θ lam y j₀ l)) := by
    intro t l
    refine ofSymmApply E (G m) (aevalEqPolynomial t) (valuationIdentity_4 S θ lam y j₀ l)
      ⟨hτ _ (hTm.trans monicInProof_33), hτ _ (hTm.trans monicInProof_33), fun s => ?_⟩ (hvalImpl (some (Sum.inr (j₀, l))))
    show AlgOfSize (G m) E.y (aevalEqPolynomial t ((rootSharpMordellConjecture_2 (finsuppMembership θ lam y) aevalEqPolynomial).x (cardInProof_19 T₀ s)))
    rw [show aevalEqPolynomial t ((rootSharpMordellConjecture_2 (finsuppMembership θ lam y) aevalEqPolynomial).x (cardInProof_19 T₀ s)) = if s = t then 1 else 0 from hSpanGtWithLp s t]
    split_ifs
    · exact algOfSize_5 _ (by omega)
    · exact algOfSize_2 _ (by omega)
  have hentry : ∀ (J : Fin T₀.card → Fin p) i t, AlgOfSize (G (G (G m))) E.y
      (∑ l, coeff S θ lam y hθ n o j₀ (J i) l * aevalEqPolynomial t (valuationIdentity_4 S θ lam y j₀ l)) := by
    intro J i t
    refine (toSInProof E (G (G m)) _).1 (Sum.elim (fun ilImpl : Fin p × Fin (S.r + 1) => coeff S θ lam y hθ n o j₀ ilImpl.1 ilImpl.2)
      (fun tendstoGtCoeff : Fin T₀.card × Fin (S.r + 1) => aevalEqPolynomial tendstoGtCoeff.1 (valuationIdentity_4 S θ lam y j₀ tendstoGtCoeff.2))) _
      (fun ilImpl => ?_) ⟨∑ l, X (Sum.inl (J i, l)) * X (Sum.inr (t, l)), MvPolynomial.C 1, ?_, ?_, ?_, ?_⟩
    · rcases ilImpl with ilImpl | tendstoGtCoeff
      · exact hcoeff _ _
      · exact hderiv _ _
    · refine boundedDegree ?_ (boundedDegreeMembership_2 Finset.univ _ fun l _ => boundedDegree_3 (boundedDegreeMvPolynomial _) (boundedDegreeMvPolynomial _))
      rw [Finset.card_univ, Fintype.card_fin]
      have := hD.2.2.2.1
      omega
    · exact boundedDegreeMvPolynomial_4 1 (by simpa using Nat.one_le_two_pow)
    · simp
    · simp [map_sum]
  have hMatrixGt : ∀ J, AlgOfSize (G (G (G (G m)))) E.y (adjugateEqPerm S θ lam y hθ n o j₀ aevalEqPolynomial J) := fun J =>
    (toSInProof E (G (G (G m))) (Fin T₀.card)).2
      (Matrix.of fun i t => ∑ l, coeff S θ lam y hθ n o j₀ (J i) l * aevalEqPolynomial t (valuationIdentity_4 S θ lam y j₀ l))
      (by rw [Fintype.card_fin]; omega) fun i t => hentry J i t
  have expInProof_148 : G m ≤ G^[6] m := monotoneGtPow hG m (i := 1) (by norm_num)
  refine ⟨fun J => ?_, fun J => algOfSize (monotoneGtPow hG m (i := 4) (by norm_num)) (hMatrixGt J)⟩
  have hinv := (phiInProof_4 E _ _ _ (hMatrixGt J₀) (hMatrixGt J)).2.2.2.1
  have infinitePlaceInProof_41 := (phiInProof_4 E (G (G (G (G (G m))))) _ _ (algOfSize (addBound_9 hG _) (hMatrixGt J)) hinv).2.1
  rw [div_eq_mul_inv]
  refine quotOfSize (monotoneGtPow hG m (i := 7) (by norm_num))
    (quotInProof_4 E _ _ (rootSharpMordellConjecture_2 (finsuppMembership θ lam y) aevalEqPolynomial).x _ ⟨hτ _ (hTm.trans (monicInProof_33.trans expInProof_148)),
      (Fintype.card_fin _).trans_le (logHeightInProof_8.1.trans expInProof_148), fun b => algOfSize expInProof_148 (hx b)⟩ infinitePlaceInProof_41 ?_)
  exact (rootSharpMordellConjecture_2 (finsuppMembership θ lam y) aevalEqPolynomial).hIntermediateFieldEqTop.ge IntermediateField.mem_top

end Corollaries.LogCotangent.GPointConditionCondition
