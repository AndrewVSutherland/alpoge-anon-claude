import P.CurvesOverFunctionFields.FieldOfModuli.InlInr

namespace Arithmetic.FunctionFieldCurves.FieldOfModuli.DvdOfDvdMulLeftBotNeCoeTheory

open Arithmetic.FunctionFieldCurves Arithmetic.FunctionFieldCurves.FieldOfModuli Polynomial Module

section primeAlgebraicNumbers

variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k]

theorem valuationIdentityNonneg_6 (h : CardInjectiveSupportMonomialPrimes) (Q Pinf : PlaceImpl k (RatFunc k))
    (huniq : ∀ Q : PlaceImpl k (RatFunc k), Q.valuationIdentity RatFunc.X = -1 → Q = Pinf) (hQ : Q ≠ Pinf) :
    0 ≤ Q.valuationIdentity RatFunc.X := by
  have : IrreducibleSubmoduleCondition k (RatFunc k) := (h.ratFunc_50 k).1
  rcases (h.ratFunc_40 k).1 Q with ⟨c, hc⟩ | hX
  · have hgeImpl : Q.oneLeFinrank 0 (RatFunc.X - algebraMap k (RatFunc k) c + algebraMap k (RatFunc k) c) :=
      h.addValuationWithTop k _ Q 0 _ _ (Or.inr (by rw [hc]; omega)) (Q.algebraMapInProof_4 h.ratFunc c)
    rw [sub_add_cancel] at hgeImpl
    exact (Q.valuationIdentityIff RatFunc.X_ne_zero).mp hgeImpl
  · exact absurd (huniq Q hX) hQ

variable {F : Type} [Field F] [Algebra k F] [Algebra (RatFunc k) F]
  [IsScalarTower k (RatFunc k) F] [FiniteDimensional (RatFunc k) F] [IrreducibleSubmoduleCondition k F]
  {a b : ℕ} {c : ℕ × ℕ → k}

theorem valuationEqIdeal (h : CardInjectiveSupportMonomialPrimes) (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    (hc : c (b, 0) ≠ 0) (hle : finrank (RatFunc k) F ≤ a) {y : F}
    (heq : y ^ a + ∑ p ∈ finitePlaceEqFinrank a b,
      algebraMap k F (c p) * algebraMap (RatFunc k) F RatFunc.X ^ p.1 * y ^ p.2 = 0) :
    ∃ P : PlaceImpl k F, P.valuationIdentity (algebraMap (RatFunc k) F RatFunc.X) = -a ∧ P.valuationIdentity y = -b ∧
      ∀ Q : PlaceImpl k F, Q ≠ P →
        Q.oneLeFinrank 0 (algebraMap (RatFunc k) F RatFunc.X) ∧ Q.oneLeFinrank 0 y := by
  classical
  have : IrreducibleSubmoduleCondition k (RatFunc k) := (h.ratFunc_50 k).1
  set x := algebraMap (RatFunc k) F RatFunc.X with hxdef
  have hx : x ≠ 0 := (_root_.map_ne_zero _).mpr RatFunc.X_ne_zero
  obtain ⟨Pinf, hInfinitePlaceIdentity_5, huniq⟩ := (h.ratFunc_40 k).2.2
  obtain ⟨S, hS, hsum⟩ := h.ratFunc_26 k (RatFunc k) F Pinf
  have hordImpl : ∀ Q : PlaceImpl k F,
      Q.valuationIdentity x = (Q.hasDerivAtEqEta (RatFunc k) : ℤ) * (Q.finitePlaceEqFinrank (RatFunc k)).valuationIdentity RatFunc.X :=
    fun Q => h.ratFunc_28 k _ F Q _ RatFunc.X_ne_zero
  have hpos : 0 < finrank (RatFunc k) F := Module.finrank_pos
  obtain ⟨P, errInProof_14, isDedekindDomainHeightOneSpectrum_8⟩ : ∃ P ∈ S, 0 < P.hasDerivAtEqEta (RatFunc k) := by
    by_contra hno
    have : ∑ Q ∈ S, Q.hasDerivAtEqEta (RatFunc k) = 0 :=
      Finset.sum_eq_zero fun Q hQ => Nat.eq_zero_of_not_pos fun hp => hno ⟨Q, hQ, hp⟩
    omega
  set e := P.hasDerivAtEqEta (RatFunc k) with measurableEquivPiFinSuccAbove
  have hPx : P.valuationIdentity x = -(e : ℤ) := by
    rw [hordImpl, (hS P).2 errInProof_14, hInfinitePlaceIdentity_5]
    ring
  have hrel := valuationIdentityIdentity_49 h ha hb hab hc hx heq P (by omega)
  rw [hPx] at hrel
  have hdvd : a ∣ e := by
    have : (a : ℤ) ∣ ((b * e : ℕ) : ℤ) := ⟨-P.valuationIdentity y, by push_cast; linarith⟩
    exact hab.dvd_of_dvd_mul_left (Int.natCast_dvd_natCast.mp this)
  have hFinrankIdentity_53 : e ≤ finrank (RatFunc k) F :=
    hsum ▸ Finset.single_le_sum (f := fun Q : PlaceImpl k F => Q.hasDerivAtEqEta (RatFunc k))
      (fun _ _ => Nat.zero_le _) errInProof_14
  have he : e = a := le_antisymm (hFinrankIdentity_53.trans hle) (Nat.le_of_dvd isDedekindDomainHeightOneSpectrum_8 hdvd)
  refine ⟨P, by rw [hPx, he], ?_, fun Q hQ => ?_⟩
  · rw [he] at hrel
    have ha' : (0 : ℤ) < a := by exact_mod_cast ha
    nlinarith
  · have hxQ : 0 ≤ Q.valuationIdentity x := by
      rw [hordImpl]
      by_cases hBMemRoots : Q.finitePlaceEqFinrank (RatFunc k) = Pinf
      · have hAddLeS := (hS Q).1 hBMemRoots
        have pairInProof_27 : e + Q.hasDerivAtEqEta (RatFunc k) ≤ finrank (RatFunc k) F := by
          rw [← hsum, measurableEquivPiFinSuccAbove, ← Finset.sum_pair (Ne.symm hQ)]
          refine Finset.sum_le_sum_of_subset fun R hR => ?_
          rcases Finset.mem_insert.mp hR with rfl | hR
          · exact errInProof_14
          · rw [Finset.mem_singleton.mp hR]
            exact hAddLeS
        have : Q.hasDerivAtEqEta (RatFunc k) = 0 := by omega
        simp [this]
      · exact mul_nonneg (by positivity) (valuationIdentityNonneg_6 h _ Pinf huniq hBMemRoots)
    exact ⟨Or.inr hxQ, inlInr_89 h hx heq Q hxQ⟩

end primeAlgebraicNumbers

section Generators

variable {k : Type} [Field k] {L : Type} [Field L] [Algebra (RatFunc k) L] [Algebra k L]
  [IsScalarTower k (RatFunc k) L]

theorem intermediateFieldEqTop (y : L) :
    IntermediateField.adjoin k {algebraMap (RatFunc k) (IntermediateField.adjoin (RatFunc k) {y})
      RatFunc.X, IntermediateField.AdjoinSimple.gen (RatFunc k) y} = ⊤ := by
  set F := IntermediateField.adjoin (RatFunc k) {y}
  set x := algebraMap (RatFunc k) F RatFunc.X
  set A := IntermediateField.adjoin k {x, IntermediateField.AdjoinSimple.gen (RatFunc k) y}
  have hxA : Algebra.adjoin k {x} ≤ A.toSubalgebra :=
    Algebra.adjoin_le (Set.singleton_subset_iff.mpr (IntermediateField.subset_adjoin k _ (by simp)))
  have aevalEqEvalEval : ∀ q : k[X], algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) q) ∈ A := by
    intro q
    let φ : k[X] →ₐ[k] F :=
      (IsScalarTower.toAlgHom k (RatFunc k) F).comp (IsScalarTower.toAlgHom k k[X] (RatFunc k))
    have hφ : algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) q) = aeval x q := by
      calc algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) q) = φ (aeval X q) := by
            rw [aeval_X_left_apply]
            rfl
        _ = aeval (φ X) q := (aeval_algHom_apply φ X q).symm
        _ = aeval x q := by simp [φ, x, RatFunc.algebraMap_X]
    rw [hφ]
    exact hxA (aeval_mem_adjoin_singleton k x)
  have hK : ∀ f : RatFunc k, algebraMap (RatFunc k) F f ∈ A := by
    intro f
    rw [← RatFunc.num_div_denom f, map_div₀]
    exact A.div_mem (aevalEqEvalEval _) (aevalEqEvalEval _)
  rw [eq_top_iff]
  rintro ⟨z, hz⟩ -
  induction hz using IntermediateField.adjoin_induction with
  | mem w hw =>
    rw [Set.mem_singleton_iff] at hw
    subst hw
    exact IntermediateField.subset_adjoin k _ (Or.inr rfl)
  | algebraMap f => exact hK f
  | add w₁ w₂ _ _ h₁ h₂ => exact A.add_mem h₁ h₂
  | inv w _ h₁ => exact A.inv_mem h₁
  | mul w₁ w₂ _ _ h₁ h₂ => exact A.mul_mem h₁ h₂

end Generators

end Arithmetic.FunctionFieldCurves.FieldOfModuli.DvdOfDvdMulLeftBotNeCoeTheory

namespace Arithmetic.FunctionFieldCurves.FieldOfModuli

open Arithmetic.FunctionFieldCurves DvdOfDvdMulLeftBotNeCoeTheory Polynomial Module

theorem ratFuncAlgebraMap : SchemeTowerConstantsCondition := by
  intro h k _ _ _ a b c ha hb hab hc
  have : IrreducibleSubmoduleCondition k (RatFunc k) := (h.ratFunc_50 k).1
  set p : (RatFunc k)[X] := X ^ a + ∑ q ∈ finitePlaceEqFinrank a b,
    C (algebraMap k (RatFunc k) (c q) * RatFunc.X ^ q.1) * X ^ q.2 with hp
  have hdegImpl : (∑ q ∈ finitePlaceEqFinrank a b,
      C (algebraMap k (RatFunc k) (c q) * RatFunc.X ^ q.1) * (X : (RatFunc k)[X]) ^ q.2).degree
        < (a : WithBot ℕ) := by
    refine lt_of_le_of_lt (degree_sum_le _ _) ?_
    rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
    intro q hq
    exact lt_of_le_of_lt (degree_C_mul_X_pow_le _ _)
      (by exact_mod_cast (addIff_20.mp hq).1.2)
  have hpdeg : p.degree = a := by
    rw [hp, degree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), degree_X_pow]
  have hp0 : p ≠ 0 := by
    intro h0
    rw [h0, degree_zero] at hpdeg
    exact WithBot.bot_ne_coe hpdeg
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_aeval_eq_zero (AlgebraicClosure (RatFunc k)) p
    (by rw [hpdeg]; exact_mod_cast (by omega : a ≠ 0))
  have hint : IsIntegral (RatFunc k) y := Algebra.IsIntegral.isIntegral y
  have : FiniteDimensional (RatFunc k) (IntermediateField.adjoin (RatFunc k) {y}) :=
    IntermediateField.adjoin.finiteDimensional hint
  have : IrreducibleSubmoduleCondition k (IntermediateField.adjoin (RatFunc k) {y}) :=
    h.ratFunc_31 k (RatFunc k) _
  set y' := IntermediateField.AdjoinSimple.gen (RatFunc k) y
  have hpy : aeval y' p = 0 := by
    apply (algebraMap (IntermediateField.adjoin (RatFunc k) {y})
      (AlgebraicClosure (RatFunc k))).injective
    rw [← aeval_algebraMap_apply, IntermediateField.AdjoinSimple.algebraMap_gen, hy, map_zero]
  have heq : y' ^ a + ∑ q ∈ finitePlaceEqFinrank a b, algebraMap k _ (c q) *
      algebraMap (RatFunc k) _ RatFunc.X ^ q.1 * y' ^ q.2 = 0 := by
    rw [← hpy, hp]
    simp [map_sum, IsScalarTower.algebraMap_apply k (RatFunc k)
      (IntermediateField.adjoin (RatFunc k) {y})]
  have hle : finrank (RatFunc k) (IntermediateField.adjoin (RatFunc k) {y}) ≤ a := by
    rw [IntermediateField.adjoin.finrank hint]
    exact natDegree_le_of_degree_le ((minpoly.degree_le_of_ne_zero _ y hp0 hy).trans hpdeg.le)
  obtain ⟨P, hPx, hAlgebraicNumbersDivisibility, hreg⟩ := valuationEqIdeal h (by omega) (by omega) hab hc hle heq
  exact ⟨_, inferInstance, inferInstance, inferInstance, _, y', P,
    ⟨by rw [mvPolynomialEqAlgebraMap_18]; exact heq, intermediateFieldEqTop y, ⟨hPx, hAlgebraicNumbersDivisibility⟩, hreg⟩⟩

end Arithmetic.FunctionFieldCurves.FieldOfModuli
