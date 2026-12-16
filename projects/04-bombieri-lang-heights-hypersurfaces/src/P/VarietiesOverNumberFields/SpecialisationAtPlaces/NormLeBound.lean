module
public import P.VarietiesOverNumberFields.SpecialisationAtPlaces.Specialises

@[expose] public section

noncomputable section
namespace Arithmetic.CompleteVarieties.LangErrCondition
open AbcStatement MvPolynomial NumberField Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveLogDerivatives

private theorem algOfSize {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ}
    (h : AlgOfSize g y x) (hg : g ≤ g') : AlgOfSize g' y x := by
  obtain ⟨H, hH, hb, he⟩ := h
  exact ⟨H, hH, ⟨hb.1.trans hg, hb.2.trans (Nat.pow_le_pow_right two_pos hg)⟩, he⟩

private theorem addBound_6 {g : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)} (hP : AlgebraicIndependentAlgOfSize g P T) : P.n ≤ g := by
  have h1 := Fintype.card_le_of_injective T fun a b h => hP.2.1.injective (congrArg P.x h)
  simp only [Fintype.card_fin] at h1
  obtain ⟨j, -⟩ := P.proper
  have h2 := hP.1
  have h3 := j.pos
  omega

private theorem oneLeValuation_2 {L : Type} [Field L] (O : ValuationSubring L) {c : L}
    (hc : c ≠ 0) (h : c⁻¹ ∈ O) : 1 ≤ O.valuation c := by
  have h1 := (O.valuation_le_one_iff _).2 h
  have h2 : O.valuation c * O.valuation c⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hc, map_one]
  calc 1 = O.valuation c * O.valuation c⁻¹ := h2.symm
    _ ≤ O.valuation c * 1 := by gcongr
    _ = O.valuation c := mul_one _

private theorem boundedDegreeMonomial_3 {ι : Type} {g : ℕ} (s : ι →₀ ℕ) (hs : (s.sum fun _ e => e) ≤ g) :
    Bounded g (monomial s (1 : ℤ)) := by
  classical
  refine ⟨by rw [totalDegree_monomial s one_ne_zero]; exact hs, ?_⟩
  simp only [support_monomial, one_ne_zero, ite_false, Finset.sum_singleton, coeff_monomial, ite_true,
    Int.natAbs_one]
  exact Nat.one_le_two_pow

private theorem valueEqZero_2 {K F : Type} [Field K] [Field F] (z : PointImpl K F) : z.val 0 = 0 := by
  unfold PointImpl.val
  split_ifs
  · exact map_zero z.φ
  · rfl

private theorem boundBound {F : Type} [Field F] [NumberField F] (hl : NumberFieldPlaceCondition) (w : Place F) {N N' : ℕ+}
    (h : N ∣ N') : w.bound N ≤ w.bound N' := by
  obtain ⟨k, rfl⟩ := h
  obtain ⟨-, h2, -⟩ := hl F
  rw [(h2 w N k).2.1]
  have h1 := (h2 w N k).1
  have hk := (h2 w k N).1
  nlinarith

theorem normLeBound_3 {G : ℕ → ℕ} (hl : NumberFieldPlaceCondition) (hG : ValuationCondition G) (hS : SizeCalculus.ModelCondition G) (hT : NumberFieldGermCondition G)
    {g : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)} {q s m : ℕ} {t : Fin q → Fin s → P.K} {a : Fin q → P.K}
    {σ : Fin (P.n + 1) → P.K} (hP : AlgebraicIndependentAlgOfSize g P T) (hs : s ≤ g) (hm : m ≤ g)
    (ht : ∀ i j, AlgOfSize g (P.x ∘ T) (t i j)) (ha : ∀ i, AlgOfSize g (P.x ∘ T) (a i))
    (hσ : ∀ l, AlgOfSize g (P.x ∘ T) (σ l))
    (hsecImpl : ∀ i (O : ValuationSubring P.K), ArithmeticCondition_2 O (t i) → ∀ l, σ l * a i ^ m ∈ O)
    {F : Type} [Field F] [NumberField F] (z : PointImpl P.K F) (hz : AlgOfSizeCondition (G (G (g + 1))) (P.x ∘ T) z)
    (w : Place F) (i : Fin q) (hw : ∀ j, w.norm (z.val (t i j)) ≤ w.bound (factorial g)) (l : Fin (P.n + 1)) :
    w.norm (z.val (σ l * a i ^ m)) ≤ w.bound (factorial (G (G (g + 1)))) := by
  classical
  obtain ⟨hN, hB, -⟩ := hl F
  set e := G (g + 1) with he
  have hgeImpl : g + 1 < e := hG.valuationStrictBound_2 (g + 1)
  have heG : e < G e := hG.valuationStrictBound_2 e
  by_cases hb : σ l * a i ^ m = 0
  · rw [hb, valueEqZero_2, ((hN w 0 0).2.2.2.1).2 rfl]
    exact zero_le_one.trans (hB w _ 1).1
  let E : FieldCharZeroCharZeroQuotData := { K := P.K, τ := Fin P.n, y := P.x ∘ T, indep := hP.2.1 }
  have hτ : Fintype.card E.τ ≤ e := by
    change Fintype.card (Fin P.n) ≤ e
    rw [Fintype.card_fin]
    have := addBound_6 hP
    omega
  let v : Fin 2 → P.K := ![σ l, a i]
  have hvImpl : ∀ k, AlgOfSize (g + 1) E.y (v k) := by
    intro k
    fin_cases k
    · exact algOfSize (hσ l) (Nat.le_succ g)
    · exact algOfSize (ha i) (Nat.le_succ g)
  let d : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 m
  have hd : (d.sum fun _ e => e) ≤ g + 1 := by
    simp only [d]
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl,
      Finsupp.sum_single_index rfl]
    omega
  have hden : aeval v (monomial d (1 : ℤ)) = σ l * a i ^ m := by
    simp [d, v, aeval_monomial, Finsupp.prod_add_index', pow_add, Finsupp.prod_single_index]
  have honeImpl : Bounded (g + 1) (1 : MvPolynomial (Fin 2) ℤ) := by
    rw [← C_1, C_apply]
    exact boundedDegreeMonomial_3 0 (by simp)
  have logHeightLeNum := (hS.2.1 E (g + 1) (Fin 2)).1 v
  have hAlgOfSizeEqBy_2 : AlgOfSize e E.y (σ l * a i ^ m) :=
    logHeightLeNum _ hvImpl ⟨monomial d 1, 1, boundedDegreeMonomial_3 d hd, honeImpl, by rw [map_one]; exact one_ne_zero,
      by rw [map_one, one_mul, hden]⟩
  have hAevalEqMapInv : AlgOfSize e E.y (σ l * a i ^ m)⁻¹ :=
    logHeightLeNum _ hvImpl ⟨1, monomial d 1, honeImpl, boundedDegreeMonomial_3 d hd, by rw [hden]; exact hb,
      by rw [hden, mul_inv_cancel₀ hb, map_one]⟩
  have hFa : E.FamImpl e (t i) :=
    ⟨hτ, by rw [Fintype.card_fin]; omega, fun j => algOfSize (ht i j) (by omega)⟩
  have modelInProof_49 : E.FamImpl e (fun _ : Fin 1 => (σ l * a i ^ m)⁻¹) :=
    ⟨hτ, by rw [Fintype.card_fin]; omega, fun _ => hAevalEqMapInv⟩
  have hvalImpl : ∀ O : ValuationSubring E.K, ArithmeticCondition_2 O (t i) →
      ∃ j : Fin 1, 1 ≤ O.valuation ((fun _ : Fin 1 => (σ l * a i ^ m)⁻¹) j) := fun O hO =>
    ⟨0, oneLeValuation_2 O (inv_ne_zero hb) (by rw [inv_inv]; exact hsecImpl i O hO l)⟩
  have hbnd : ∀ j, w.norm (z.val (t i j)) ≤ w.bound (factorial e) := fun j =>
    (hw j).trans (boundBound hl w (PNat.dvd_iff.2 (Nat.factorial_dvd_factorial (by omega))))
  obtain ⟨-, hT'⟩ := hT E e (Fin s) (Fin 1) (t i) _ hFa modelInProof_49 hvalImpl F z w hz hbnd
  have hmem : σ l * a i ^ m ∈ z.A := cMembership z hz heG.le hAlgOfSizeEqBy_2
  have hmemImpl : (σ l * a i ^ m)⁻¹ ∈ z.A := cMembership z hz heG.le hAevalEqMapInv
  obtain ⟨hinv, hNeInProof⟩ := eqOrNeInvZeroEq z hmem hmemImpl hb
  rw [hinv, (hN w _ 0).2.1] at hT'
  have hpos : 0 < w.norm (z.val (σ l * a i ^ m)) :=
    lt_of_le_of_ne (hN w _ 0).2.2.1 fun h => hNeInProof (((hN w _ 0).2.2.2.1).1 h.symm)
  rwa [← div_eq_mul_inv, one_le_div hpos] at hT'

end Arithmetic.CompleteVarieties.LangErrCondition
