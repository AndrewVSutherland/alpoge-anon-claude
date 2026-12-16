import P.MilnorWoodMethod.RootMonodromy.Curves

noncomputable section

open Set Polynomial

namespace Arithmetic.MilnorWood.MarkedCurves.InjectiveElimCondition
open RootMonodromy

private lemma injectiveInProof_189 {D : ℕ} (R : LamCountableCondition D) (b : SubmoduleColIdentityCondition D) : Function.Injective (R.y b) := by
  intro p q h
  apply (R.sorted b).injective
  simp [h]

private lemma polynomialEqZero_6 {D : ℕ} (y : Fin D → ℂ) (z : ℂ) :
    (∏ p, (X - C (y p))).eval z = 0 ↔ ∃ p, y p = z := by
  rw [eval_prod, Finset.prod_eq_zero_iff]
  simp [sub_eq_zero, eq_comm]

private lemma iffEvalMulMulEqZero {D e n : ℕ} {y : Fin D → ℂ} {a : Fin e → ℂ} {x : Fin n → ℂ}
    (h : ∏ p, (X - C (y p)) = (∏ i, (X - C (a i))) * ∏ l, (X - C (x l))) (z : ℂ) :
    (∃ p, y p = z) ↔ (∃ i, a i = z) ∨ ∃ l, x l = z := by
  rw [← polynomialEqZero_6, h, eval_mul, mul_eq_zero, polynomialEqZero_6, polynomialEqZero_6]

private lemma isCoprimeEvalNe {e n : ℕ} {a : Fin e → ℂ} {x : Fin n → ℂ}
    (h : ((∏ i, (X - C (a i))) * ∏ l, (X - C (x l))).Separable) (i : Fin e) (l : Fin n) :
    a i ≠ x l := by
  intro hilImpl
  obtain ⟨f, g, hfg⟩ := h.isCoprime
  have h1 := congrArg (eval (a i)) hfg
  have ha : (∏ i, (X - C (a i))).eval (a i) = 0 := (polynomialEqZero_6 a _).2 ⟨i, rfl⟩
  have hx : (∏ l, (X - C (x l))).eval (a i) = 0 := (polynomialEqZero_6 x _).2 ⟨l, hilImpl.symm⟩
  simp [eval_add, eval_mul, ha, hx] at h1

theorem curvesCondition_24 : CurvesCondition_14 := by
  intro hc hj hvImpl k d n hk factorialInProof_2
  classical
  obtain ⟨R⟩ := hc.nestedInProof_14 (d + 2)
  obtain ⟨R'⟩ := hc.nestedInProof_14 (d + n + 2)
  obtain ⟨S⟩ := hc.frameCondition k (d + 2) hk
  choose ε hε using fun u : RootMonodromy.ValuationCondition k (d + 2) => hc.nestedInProof_13 k d R S u hk
  have hjl := hj k (d + 2) n (d + n + 2) hk (by omega)
  let joined : AtTopMeasureCondition k (d + 2) n → SubmoduleColIdentityCondition (d + n + 2) := fun u => ⟨valuationLtOne_7 _ u.1, (hjl.2 u.1).2.1 u.2⟩
  have hprodImpl : ∀ u : AtTopMeasureCondition k (d + 2) n, ∏ p, (X - C (R'.y (joined u) p)) =
      (∏ i, (X - C (R.y u.aevalEqAlgebraMap.aevalIdentity_17 i))) * ∏ l, (X - C ((u.1.2 l).1)) := by
    intro u
    have h1 : orderEqLeadingCoeff (joined u).1 = _ := R'.prod (joined u)
    have h2 : orderEqLeadingCoeff u.1.1.2 = _ := R.prod u.aevalEqAlgebraMap.aevalIdentity_17
    rw [← h1, ← h2]
    exact (hjl.2 u.1).1
  have hsep : ∀ u : AtTopMeasureCondition k (d + 2) n,
      ((∏ i, (X - C (R.y u.aevalEqAlgebraMap.aevalIdentity_17 i))) * ∏ l, (X - C ((u.1.2 l).1))).Separable := by
    intro u
    rw [← hprodImpl u, ← R'.prod (joined u)]
    exact (joined u).2
  have hJoinedEqAevalIdentity : ∀ (u : AtTopMeasureCondition k (d + 2) n) i, ∃ p, R'.y (joined u) p = R.y u.aevalEqAlgebraMap.aevalIdentity_17 i :=
    fun u i => (iffEvalMulMulEqZero (hprodImpl u) _).2 (Or.inl ⟨i, rfl⟩)
  have hJoinedIdentity : ∀ (u : AtTopMeasureCondition k (d + 2) n) l, ∃ p, R'.y (joined u) p = (u.1.2 l).1 :=
    fun u l => (iffEvalMulMulEqZero (hprodImpl u) _).2 (Or.inr ⟨l, rfl⟩)
  choose j₀ hMulLeAdd using hJoinedEqAevalIdentity
  choose m hm using hJoinedIdentity
  have hmono : ∀ u, StrictMono (j₀ u) := by
    intro u i i' hii'
    have := R.sorted u.aevalEqAlgebraMap.aevalIdentity_17 hii'
    simp only at this
    rw [← hMulLeAdd u i, ← hMulLeAdd u i'] at this
    exact (R'.sorted (joined u)).lt_iff_lt.1 this
  choose valuationLtOne_9 hvx using fun (u : AtTopMeasureCondition k (d + 2) n) l =>
    (hvImpl k (d + 2) S u.1.1 hk (u.1.2 l) (u.2.2.1 l)).1.exists
  let ε' : AtTopMeasureCondition k (d + 2) n → Fin (d + n + 2) → Sym2 (Fin k) := fun u p =>
    if h : ∃ i, j₀ u i = p then ε u.aevalEqAlgebraMap h.choose
    else if h' : ∃ l, m u l = p then s(valuationLtOne_9 u h'.choose, valuationLtOne_9 u h'.choose) else s(⟨0, hk⟩, ⟨0, hk⟩)
  have hjm : ∀ u i l, j₀ u i ≠ m u l := by
    intro u i l h
    apply isCoprimeEvalNe (hsep u) i l
    rw [← hMulLeAdd, ← hm, h]
  have hInjectiveEqPolynomial : ∀ u, Function.Injective (m u) := by
    intro u l l' h
    apply u.2.2.2
    simp only [← hm, h]
  have hJoined_2 : ∀ u i, ε' u (j₀ u i) = ε u.aevalEqAlgebraMap i := by
    intro u i
    have h : ∃ i', j₀ u i' = j₀ u i := ⟨i, rfl⟩
    simp only [ε', h, ↓reduceDIte]
    rw [(hmono u).injective h.choose_spec]
  have hJoined : ∀ u l, ε' u (m u l) = s(valuationLtOne_9 u l, valuationLtOne_9 u l) := by
    intro u l
    have h : ¬∃ i, j₀ u i = m u l := fun ⟨i, hi⟩ => hjm u i l hi
    have h' : ∃ l', m u l' = m u l := ⟨l, rfl⟩
    simp only [ε', h, h', ↓reduceDIte]
    rw [hInjectiveEqPolynomial u h'.choose_spec]
  refine ⟨{
    R := R, S := S, ε := ε, edges := hε, pos := hk, genusImpl := factorialInProof_2, R' := R', «all» := joined,
    all_eq := fun u => rfl, j := fun u => OrderEmbedding.ofStrictMono (j₀ u) (hmono u), m := m,
    ε' := ε', branch := fun u i => hMulLeAdd u i, point := ?_, cover := ?_, extend := ?_ }⟩
  · intro u l
    exact ⟨hm u l, valuationLtOne_9 u l, hvx u l, hJoined u l⟩
  · intro u p
    simp only [OrderEmbedding.coe_ofStrictMono, mem_range]
    constructor
    · intro hp
      rcases (iffEvalMulMulEqZero (hprodImpl u) (R'.y (joined u) p)).1 ⟨p, rfl⟩ with ⟨i, hi⟩ | ⟨l, hl⟩
      · exact absurd ⟨i, injectiveInProof_189 R' _ ((hMulLeAdd u i).trans hi)⟩ hp
      · exact ⟨l, injectiveInProof_189 R' _ ((hm u l).trans hl)⟩
    · rintro ⟨l, rfl⟩ ⟨i, hi⟩
      exact hjm u i l hi
  · intro u
    refine ⟨fun i => ⟨hJoined_2 u i, (hε u.aevalEqAlgebraMap).1.1 i⟩, ?_⟩
    intro p hp
    simp only [OrderEmbedding.coe_ofStrictMono, mem_range] at hp
    by_cases h' : ∃ l, m u l = p
    · obtain ⟨l, rfl⟩ := h'
      rw [hJoined]
      exact Sym2.mk_isDiag_iff.2 rfl
    · simp only [ε', hp, h', ↓reduceDIte]
      exact Sym2.mk_isDiag_iff.2 rfl

end Arithmetic.MilnorWood.MarkedCurves.InjectiveElimCondition
