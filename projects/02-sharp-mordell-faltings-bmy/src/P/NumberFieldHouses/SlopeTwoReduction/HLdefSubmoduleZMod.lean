import P.NumberFieldHouses.SlopeTwoReduction.ZModIdentity

open scoped BigOperators
noncomputable section
namespace Arithmetic.Flat.SlopeTwoReduction
open MvPolynomial NumberField modularFormCard Arithmetic.AllDegreesForm Module IsDedekindDomain

namespace FactorialOrderCondition_2

variable {F : Type} [Field F] [NumberField F]

theorem logBound_704 {r : ℕ} (f : FrameTopSideSideData r) {m δ y u w isBigOInProof realInProof_172 : ℕ} (elimSym_2 : SignIdentityWittVectorCondition f m δ y) (o : Fin 6 → ℝ)
    (ho : o = ![((u + m : ℕ) : ℝ), (u : ℝ), (w : ℝ), ((f.e * y : ℕ) : ℝ), (isBigOInProof : ℝ), ((δ + 1 : ℕ) : ℝ)])
    (habc : 2 * u + m ≤ realInProof_172) (hOneBound_68 : 1 ≤ realInProof_172) (hMulBound_69 : 3 * δ ≤ realInProof_172)
    (hL : if f.shift then u + 1 ≤ w ∧ w ≤ u + δ + 1 ∧ isBigOInProof + u = δ + w
      else w = u + m ∧ isBigOInProof + f.k * y = δ + 1 + m) :
    f.LeastShiftRelSymbolData o (o 0 + o 1 - logInProof f m δ y) ∧ ∑ s, o s ≤ 6 * (realInProof_172 : ℝ) + 3 * (logInProof f m δ y : ℝ) := by
  subst ho
  obtain ⟨-, hValueNonneg_46, -, hsh⟩ := elimSym_2
  unfold logInProof
  cases hs : f.shift
  · simp only [hs, Bool.false_eq_true, if_false] at hsh hL ⊢
    obtain ⟨rfl, hE⟩ := hL
    obtain ⟨Q, hQ⟩ : ∃ Q, f.k * y = Q := ⟨_, rfl⟩
    obtain ⟨P, hP⟩ : ∃ P, f.e * y = P := ⟨_, rfl⟩
    have hrel : (f.k : ℝ) * P = f.e * Q := by rw [← hP, ← hQ]; push_cast; ring
    rw [hQ] at hsh hE ⊢
    rw [hP] at hValueNonneg_46 ⊢
    have hPl : (P : ℝ) ≤ ((max P (δ + 1 + m - Q) : ℕ) : ℝ) := by exact_mod_cast le_max_left _ _
    have hNormLeMul : (isBigOInProof : ℝ) ≤ ((max P (δ + 1 + m - Q) : ℕ) : ℝ) := by exact_mod_cast (by omega : isBigOInProof ≤ max P (δ + 1 + m - Q))
    have hd : ((δ : ℝ) + 1) ≤ P := by exact_mod_cast hValueNonneg_46
    have hEImpl : (isBigOInProof : ℝ) + Q = δ + 1 + m := by exact_mod_cast hE
    have hPowNeZeroIdentity : (2 * u + m : ℝ) ≤ realInProof_172 := by exact_mod_cast habc
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · intro s; fin_cases s <;> simp <;> positivity
    · simp [hs]
    · simp only [Fin.isValue, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one]
      push_cast
      linear_combination -(f.e : ℝ) * hEImpl - hrel
    · simp only [Fin.isValue, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one]
      push_cast at hPl hNormLeMul ⊢
      refine ⟨by linarith, by linarith, by linarith, by simp [hs]⟩
    · simp only [Fin.sum_univ_succ, Fin.isValue, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one,
        Fin.sum_univ_zero]
      push_cast at hPl hNormLeMul ⊢
      linarith
  · simp only [hs, if_true] at hsh hL ⊢
    obtain ⟨rfl, he, hk, rfl⟩ := hsh
    obtain ⟨hw1, hw2Impl, hE⟩ := hL
    have hw1Impl : (u : ℝ) + 1 ≤ w := by exact_mod_cast hw1
    have hw2Impl_2 : (w : ℝ) ≤ u + δ + 1 := by exact_mod_cast hw2Impl
    have hEImpl : (isBigOInProof : ℝ) + u = δ + w := by exact_mod_cast hE
    have hPowNeZeroIdentity : (2 * u : ℝ) ≤ realInProof_172 := by exact_mod_cast (by omega : 2 * u ≤ realInProof_172)
    have hfin : (3 * u + 2 * δ + 4 : ℝ) ≤ 6 * realInProof_172 := by exact_mod_cast (by omega : 3 * u + 2 * δ + 4 ≤ 6 * realInProof_172)
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · intro s; fin_cases s <;> simp <;> positivity
    · simp only [Fin.isValue, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one]
      push_cast
      exact ⟨by simp, by linarith, by simp [hs]⟩
    · simp only [Fin.isValue, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [he, hk]
      push_cast
      linear_combination -((δ : ℝ) + 1) * hEImpl
    · simp only [Fin.isValue, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [he]
      push_cast
      refine ⟨by linarith, by linarith, by linarith, fun _ => by linarith⟩
    · simp only [Fin.sum_univ_succ, Fin.isValue, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one,
        Fin.sum_univ_zero]
      rw [he]
      push_cast
      linarith

end FactorialOrderCondition_2

open FactorialOrderCondition_2 in
theorem hLdefSubmoduleZMod : FactorialOrderCondition_2 := by
  intro hR hT hL hP F _ _ x θ a b r f S m y hB hf hS
  obtain ⟨π, A, n, E, L, hπ, hn, hE, hL0Impl, hLdef, hA0Impl, hrel, hMulBound_43, toNNRealInProof, isUnitEqMul, sAImpl, linearMapFstAdd, submoduleZMod_11, submoduleZMod, fn, specInProof, hordImpl⟩ :=
    zModIdentity_25 hR hT hL hP hB hf hS
  obtain ⟨hAlgebraMapNeZero, hValueNeZero_41, hPosLog_2, hFieldIdentity_13, hsum⟩ := addNeHeightOneSpectrum hB f.fieldIdentity
  have hθ := valueNonneg_50 hB
  have hw : f.expBound = ![7 * f.e, 14 * f.k + 20, 21 * f.k + 20, 7, 7] := by
    rcases f with f | f
    · rfl
    · simp at hf
  refine ⟨![π ^ f.e, E, n, 1, A], ?_⟩
  have hfst : aeval (elimValueValue a b ![π ^ f.e, E, n, 1, A]) f.computableGt = ![a, b, a + b] f.fieldIdentity := by
    unfold FrameTopSideSideData.computableGt; generalize f.fieldIdentity = j; fin_cases j <;> simp [elimValueValue]
  have hsnd : aeval (elimValueValue a b ![π ^ f.e, E, n, 1, A]) f.snd = ![b, a, a] f.fieldIdentity := by
    unfold FrameTopSideSideData.snd; generalize f.fieldIdentity = j; fin_cases j <;> simp [elimValueValue]
  have hMulEqAlgebraMap : ∀ i, aeval (elimValueValue a b ![π ^ f.e, E, n, 1, A]) (f.sizeZMod i) = ![π ^ f.e, E, n, 1, A] i :=
    fun i => by simp [FrameTopSideSideData.sizeZMod, elimValueValue]
  have hunit : aeval (elimValueValue a b ![π ^ f.e, E, n, 1, A]) f.mvPolynomialIdentity = 1 := by
    unfold FrameTopSideSideData.mvPolynomialIdentity; split_ifs <;> simp [hMulEqAlgebraMap]
  have htop : aeval (elimValueValue a b ![π ^ f.e, E, n, 1, A]) f.top = L := by
    unfold FrameTopSideSideData.top; rw [hLdef]; split_ifs <;> simp [hMulEqAlgebraMap, hfst, hsnd]
  have hform : ∀ s, aeval (elimValueValue a b ![π ^ f.e, E, n, 1, A]) (f.natDegreeIdentity s) =
      ![![a, b, a + b] f.fieldIdentity, ![b, a, a] f.fieldIdentity, L, π ^ f.e, E, n] s := by
    intro s; fin_cases s <;> simp [FrameTopSideSideData.natDegreeIdentity, hfst, hsnd, htop, hMulEqAlgebraMap]
  have sY : varLocalHeight (π ^ f.e) ≤ ((7 * f.e : ℕ) : ℝ) * θ := by
    calc varLocalHeight (π ^ f.e) ≤ f.e * varLocalHeight π := powLeMul _ _
      _ ≤ f.e * (7 * θ) := by gcongr
      _ = _ := by push_cast; ring
  refine ⟨⟨⟨by simp, ?_⟩, ?_, ?_⟩, ?_⟩
  · intro i
    rw [hw]
    fin_cases i
    · exact ⟨submoduleZMod_11, sY⟩
    · exact ⟨submoduleZMod, toNNRealInProof⟩
    · exact ⟨fn, isUnitEqMul⟩
    · refine ⟨by simpa using (hR (𝓞 F) 2).1 1, ?_⟩
      simpa [endInProof_5] using (by linarith : (0 : ℝ) ≤ 7 * θ)
    · exact ⟨specInProof, by simpa using sAImpl⟩
  · simp only [FrameTopSideSideData.hNeBoundedDegree, map_sub, map_pow, map_mul, hMulEqAlgebraMap, htop, hunit, hsnd]
    simp only [Fin.isValue, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]
    rw [sub_eq_zero, hrel]
    ring
  · intro s
    rw [hform]
    fin_cases s
    · exact ⟨hAlgebraMapNeZero, by simpa [FrameTopSideSideData.inlInProof_13] using hPosLog_2⟩
    · exact ⟨hValueNeZero_41, by simpa [FrameTopSideSideData.inlInProof_13] using hFieldIdentity_13⟩
    · exact ⟨hL0Impl, by simpa [FrameTopSideSideData.inlInProof_13] using linearMapFstAdd⟩
    · refine ⟨pow_ne_zero _ hπ, ?_⟩
      simp only [FrameTopSideSideData.inlInProof_13, hw]
      simpa using sY
    · refine ⟨hE, ?_⟩
      simp only [FrameTopSideSideData.inlInProof_13, hw]
      simpa using toNNRealInProof
    · refine ⟨hn, ?_⟩
      simp only [FrameTopSideSideData.inlInProof_13, hw]
      simpa using isUnitEqMul
  · intro v hvImpl
    obtain ⟨hConsVal, hm, elimSym_2⟩ := hS v hvImpl
    obtain ⟨hValuationLtOne, hValuationLeOne, basisInProof_18⟩ := hordImpl v hvImpl
    have hpo : valuationIdentityAeval f a b ![π ^ f.e, E, n, 1, A] v =
        ![((valuationIdentity v (![b, a, a] f.fieldIdentity) + m v : ℕ) : ℝ), (valuationIdentity v (![b, a, a] f.fieldIdentity) : ℝ), (valuationIdentity v L : ℝ),
          ((f.e * y v : ℕ) : ℝ), (valuationIdentity v E : ℝ), ((multiplicityAsIdeal v + 1 : ℕ) : ℝ)] := by
      funext s
      unfold valuationIdentityAeval
      rw [hform]
      fin_cases s <;> simp [hm, orderIdentity_3 v hπ, hValuationLtOne, hValuationLeOne]
    have hDerivation_5 : valuationIdentity v n + valuationIdentity v L = f.k * valuationIdentity v π + (valuationIdentity v E + valuationIdentity v (![b, a, a] f.fieldIdentity)) := by
      have := congrArg (valuationIdentity v) hrel
      rwa [orderIdentity_2 v hn hL0Impl, orderIdentity_2 v (pow_ne_zero _ hπ) (mul_ne_zero hE hValueNeZero_41), orderIdentity_3 v hπ,
        orderIdentity_2 v hE hValueNeZero_41] at this
    have hOneBound_68 : 1 ≤ valuationIdentity v (a * b * (a + b)) := (orderIffIdeal v hB.eq.2 1).1 (by rwa [pow_one])
    refine logBound_704 f elimSym_2 _ hpo ?_ hOneBound_68 (mulLeValuationIdentity hB v) ?_
    · have := hsum v
      rw [hm] at this
      omega
    · obtain ⟨-, -, -, hsh⟩ := elimSym_2
      cases hs : f.shift
      · simp only [hs, Bool.false_eq_true, if_false] at hLdef hsh ⊢
        subst hLdef
        rw [hm, hValuationLtOne, hValuationLeOne] at hDerivation_5
        refine ⟨hm, ?_⟩
        generalize f.k * y v = Q at hDerivation_5 ⊢
        omega
      · simp only [hs, if_true] at hsh ⊢
        obtain ⟨-, -, hk, hy⟩ := hsh
        rw [hValuationLtOne, hValuationLeOne, hk, hy] at hDerivation_5
        obtain ⟨h1, h2⟩ := basisInProof_18 hs
        exact ⟨h1, h2, by omega⟩

end Arithmetic.Flat.SlopeTwoReduction
