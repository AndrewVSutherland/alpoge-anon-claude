module
public import P.BombieriLangHeights.ExplicitHeights.Regular
public import P.ArithmeticVariants.EtaleCoordinateSystems.SupportCoeff

@[expose] public section

noncomputable section
namespace Arithmetic.ExplicitHeights.PairLiftTheory
open AbcStatement MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveForm.MvPolynomialBoundedDegreeCondition

theorem exceptionalInProof {e e' : ℕ} (h : e ≤ e') {σ F : Type} [CommRing F] {t : σ → F}
    (ht : Exceptional e t) : Exceptional e' t := by
  obtain ⟨H, h0, hb, hz⟩ := ht
  exact ⟨H, h0, boundedDegree h hb, hz⟩

theorem quotOfSize {g g' : ℕ} (h : g ≤ g') {τ K : Type} [CommRing K] {w : τ → K} {x : K}
    (hx : QuotOfSize g w x) : QuotOfSize g' w x := by
  obtain ⟨a, b, ha, hb, hNeInProof, heq⟩ := hx
  exact ⟨a, b, boundedDegree h ha, boundedDegree h hb, hNeInProof, heq⟩

theorem boundedDegree_9 {g g' : ℕ} (h : g ≤ g') {P : Pair} {T : Fin P.n → Fin (P.M + 1)}
    (hP : AlgebraicIndependentAlgOfSize g P T) : AlgebraicIndependentAlgOfSize g' P T :=
  ⟨hP.1.trans h, hP.2.1, fun b => exceptionalInProof h (hP.2.2.1 b),
    fun j => boundedDegree h (hP.2.2.2 j)⟩

theorem hsizeExceptional {g g' : ℕ} (h : g ≤ g') {P : Pair} {T : Fin P.n → Fin (P.M + 1)}
    {m k N : ℕ} {f : Fin N → P.K} (hf : QuotOfSizeMatrixDetCondition g P T m k f) : QuotOfSizeMatrixDetCondition g' P T m k f :=
  ⟨boundedDegree_9 h hf.1, hf.2.1.trans h, fun i => quotOfSize h (hf.2.2 i)⟩

theorem hframeInProof {g g' : ℕ} (h : g ≤ g') {P : Pair} {m k N : ℕ} {f : Fin N → P.K}
    (hf : TagMatrixIccData g P m k f) : TagMatrixIccData g' P m k f := by
  obtain ⟨t, ht, u, hu, hfr⟩ := hf
  exact ⟨t, ht.trans h, u, fun l => quotOfSize h (hu l), hfr⟩

theorem quotOfSize_2 {g : ℕ} {τ K : Type} [Field K] {w : τ → K} {J : K} (hJImpl : J ≠ 0) {m N : ℕ}
    {f : Fin N → K} (hf : ∀ i, QuotOfSize g w (f i / J ^ m)) (i j : Fin N) :
    QuotOfSize (2 * g) w (f i / f j) := by
  by_cases h0 : f j = 0
  · refine ⟨0, 1, boundedDegreeMvPolynomial_3 _, ?_, by simp, by simp [h0]⟩
    have h1 : (1 : ℤ).natAbs ≤ 2 ^ (2 * g) := by simpa using Nat.one_le_two_pow
    simpa using boundedDegreeMvPolynomial_4 (σ := τ) h1
  obtain ⟨a, b, ha, hb, hb0Impl, hab⟩ := hf i
  obtain ⟨a', b', ha', hb', hAlgebraMapNeMapNeZero, hab'⟩ := hf j
  have hJLeIsLocalRing : J ^ m ≠ 0 := pow_ne_zero _ hJImpl
  have hIdealEqHa : aeval w a' ≠ 0 := by rw [← hab']; exact mul_ne_zero hAlgebraMapNeMapNeZero (div_ne_zero h0 hJLeIsLocalRing)
  refine ⟨a * b', b * a', ?_, ?_, by simp [hb0Impl, hIdealEqHa], ?_⟩
  · rw [two_mul]; exact boundedDegree_3 ha hb'
  · rw [two_mul]; exact boundedDegree_3 hb ha'
  simp only [map_mul, ← hab, ← hab']
  field_simp

theorem powBoundInProof_195 {G : ℕ → ℕ} (hG : ValuationCondition G) (x : ℕ) : 4 * x ^ 2 + 4 ≤ G x := by
  have h1 : x < (x + 2) ^ x := Nat.lt_pow_self (by omega)
  have h2 : (x + 2) ^ (x + 2) = (x + 2) ^ x * (x + 2) ^ 2 := pow_add _ _ _
  have h3 : 4 * x ^ 2 + 4 ≤ (x + 2) ^ (x + 2) := by rw [h2]; nlinarith
  exact h3.trans (hG.2 x)

theorem mulBoundInProof_125 {G : ℕ → ℕ} (hG : ValuationCondition G) (x : ℕ) : 3 * x ≤ G x := by
  have := powBoundInProof_195 hG x
  nlinarith

theorem sqrtBound {G G' : ℕ → ℕ} (hL : Lift G G') {g d m g' : ℕ} (hm : m ≤ g)
    (hg' : g' + 1 = 2 * G (2 * g)) :
    G (2 * g) ≤ G' g ∧ G g' ≤ G' g ∧ G (2 * g) ≤ G' (g + d) ∧ G (g' + d) ≤ G' (g + d) ∧
      2 * G (2 * g) * m ≤ G' g ∧ 2 * G (2 * g) * (1 + G (g' + d)) ≤ G' (g + d) := by
  have hG := hL.1
  have mono := hG.1
  have t3Impl := mulBoundInProof_125 hG
  have up : ∀ k j b, G^[k] b ≤ G^[k + j] b := fun k j b => by
    induction j with
    | zero => exact le_rfl
    | succ j ih =>
      rw [← add_assoc, Function.iterate_succ_apply']
      exact ih.trans ((t3Impl _).trans' (by omega))
  have lift : ∀ k ≤ 99, ∀ b, G^[k] b ≤ G' b := fun k hk b =>
    ((up k (99 - k) b).trans_eq (by rw [Nat.add_sub_cancel' hk])).trans (hL.2 b)
  set c := g + d
  set A := G (2 * g)
  have hA2 : 2 * g ≤ A := (t3Impl _).trans' (by omega)
  have hgA : 2 * g ≤ G g := (t3Impl g).trans' (by omega)
  have rangeConst : 2 * c ≤ G c := (t3Impl c).trans' (by omega)
  have hMonoIdentity_65 : A ≤ G (G g) := mono hgA
  have hMonoIdentity_57 : A ≤ G (G c) := mono (by omega)
  have hMulMemIdentity : g' ≤ 2 * A := by omega
  have e1 : A ≤ G' g := hMonoIdentity_65.trans (lift 2 (by norm_num) g)
  have e2 : G g' ≤ G' g := by
    have : g' ≤ G (G (G g)) := by have := t3Impl A; have := mono hMonoIdentity_65; omega
    exact (mono this).trans (lift 4 (by norm_num) g)
  have e3Impl : A ≤ G' c := hMonoIdentity_57.trans (lift 2 (by norm_num) c)
  have hTrans_2 : c ≤ G (G c) := by have := t3Impl (G c); omega
  have hB : g' + d ≤ G (G (G c)) := by have := t3Impl (G (G c)); omega
  have e4 : G (g' + d) ≤ G' c := (mono hB).trans (lift 4 (by norm_num) c)
  have e5 : 2 * A * m ≤ G' g := by
    have hmAImpl : m ≤ A := by omega
    have h1 : 2 * A * m ≤ G A := by have := powBoundInProof_195 hG A; nlinarith
    have h2 : G A ≤ G (G (G g)) := mono hMonoIdentity_65
    exact h1.trans (h2.trans (lift 3 (by norm_num) g))
  have e6 : 2 * A * (1 + G (g' + d)) ≤ G' c := by
    set x := G (G (G (G c)))
    have hordle : G (g' + d) ≤ x := mono hB
    have hAx : A ≤ x := by have := t3Impl (G (G (G c))); have := t3Impl (G (G c)); omega
    have h1 : 2 * A * (1 + G (g' + d)) ≤ G x := by have := powBoundInProof_195 hG x; nlinarith
    exact h1.trans (lift 5 (by norm_num) c)
  exact ⟨e1, e2, e3Impl, e4, e5, e6⟩

end Arithmetic.ExplicitHeights.PairLiftTheory
