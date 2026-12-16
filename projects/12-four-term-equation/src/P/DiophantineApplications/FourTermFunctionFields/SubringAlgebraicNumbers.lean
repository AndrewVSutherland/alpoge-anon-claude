import P.DiophantineApplications.FourTermFunctionFields.UnfoldSubringIdentityEq

namespace Arithmetic.LevelSeven
open Arithmetic.FourTermSeventhPowers Classical

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem withLpIdentity {w : Valuation F Γ} {a b : F} (h : w (a + b) < w a) : w b = w a := by
  rw [← w.map_neg a] at h ⊢; exact w.map_eq_of_sub_lt (by rwa [sub_neg_eq_add, add_comm])

theorem SubMatrixRelEqCases.castAddEqV {u : Fin 4 → F} (s : SubMatrixRelEqCases D u) : u 0 + u 1 + u 2 + u 3 = 0 := by
  simpa [Fin.sum_univ_four] using s.eq

theorem maxIdentityTransEqLt {u : Fin 4 → F} (s : SubMatrixRelEqCases D u) {w : Valuation F Γ} (h : w (u 0 + u 1) < maxCoordinateValuation w u) :
    (w (u 0) = maxCoordinateValuation w u ∧ w (u 1) = maxCoordinateValuation w u) ∨
      (w (u 0) < maxCoordinateValuation w u ∧ w (u 1) < maxCoordinateValuation w u ∧ w (u 2) = maxCoordinateValuation w u ∧ w (u 3) = maxCoordinateValuation w u) := by
  obtain ⟨n, hn⟩ := existsExistsMemEqSupUniv_2 w u
  have le := fun i => (maxIdentity_3.1 hn i).trans_eq hn
  by_cases a : w (u 0) = maxCoordinateValuation w u
  · exact .inl ⟨a, (withLpIdentity (a ▸ h)).trans a⟩
  by_cases b : w (u 1) = maxCoordinateValuation w u
  · exact absurd ((withLpIdentity (by rwa [add_comm, b])).trans b) a
  rw [show u 0 + u 1 = -(u 2 + u 3) by linear_combination s.castAddEqV, w.map_neg] at h
  refine .inr ⟨(le 0).lt_of_ne a, (le 1).lt_of_ne b, ?_⟩
  fin_cases n
  · exact absurd hn a
  · exact absurd hn b
  · exact ⟨hn, (withLpIdentity (h.trans_eq hn.symm)).trans hn⟩
  · exact ⟨(withLpIdentity (by rw [add_comm]; exact h.trans_eq hn.symm)).trans hn, hn⟩

def subringAlgebraicNumbers (w : Valuation F Γ) (v : Fin 4 → F) : Prop := w (v 0) < w (v 3) ∧ w (v 1) < w (v 3)
theorem subringAlgebraicNumbers.mvPolynomialIdentity {v : Fin 4 → F} (s : SubMatrixRelEqCases D v) {w : Valuation F Γ} (h : subringAlgebraicNumbers w v) :
    w (v 2) = w (v 3) ∧ w (v 3) = maxCoordinateValuation w v := by
  have e : w (v 2) = w (v 3) := withLpIdentity (by
    rw [show v 3 + v 2 = -(v 0 + v 1) by linear_combination s.castAddEqV, w.map_neg]; exact w.map_add_lt h.1 h.2)
  refine ⟨e, maxIdentity_3.2 fun j => ?_⟩
  fin_cases j
  exacts [h.1.le, h.2.le, e.le, le_rfl]

theorem subringIdentityStrictBound [IsAlgClosed K] [CharZero K] (hA : LocValCondition) (hB : LocValCondition_2) (hC : LocValCondition_3) (hD : SubmonoidEndNonnegativeCondition) (hL : Loc)
    {v : Fin 4 → F} (s : SubMatrixRelEqCases D v) {w : Valuation F Γ} {δ q : F → F} (h2 : w 2 < 1) (ap : IsHomogeneousSubalgebraCondition 2 w δ)
    (fr : BoundMaxOfFnData w δ q) (r : ∀ k, SubmoduleGenCondition D w δ q v k ↔ k = 0 ∨ k = 1) :
    (subringAlgebraicNumbers w v → (w (analyticAtIdentity D v 0 1 3) * w (analyticAtIdentity D v 1 3 3)) ^ 7 = dEqAdd D w δ v ∧ w (analyticAtIdentity D v 0 3 3) = w (analyticAtIdentity D v 1 3 3)) ∧
    (¬ subringAlgebraicNumbers w v → w (v 0) = maxCoordinateValuation w v ∧ w (v 1) = maxCoordinateValuation w v ∧
      (w (v 2) = maxCoordinateValuation w v → w (v 3) = maxCoordinateValuation w v → w (subringIdentity D (v 0 / v 1)) < w (subringIdentity D (v 0 / v 3)))) := by
  have subIsSymm := hL.2.1 K F D v s w δ q h2 ap fr
  refine ⟨fun o => ?_, fun o => ?_⟩
  · have toNNRealSubmodule := (o.mvPolynomialIdentity s).2
    have a := hA hL K F D v s w δ q h2 ap fr (toNNRealSubmodule ▸ o.1) (toNNRealSubmodule ▸ o.2) ((r 0).2 (.inl rfl))
    have b := hA hL K F D _ (s.cardLeFactorial (Equiv.swap 0 1)) w δ q h2 ap fr (by rw [maxIdentityEq, ← toNNRealSubmodule]; exact o.2)
      (by rw [maxIdentityEq, ← toNNRealSubmodule]; exact o.1) ((iffArithmeticLevelSeven _ (subIsSymm.2.1 _) 0).2 ((r _).2 (by decide)))
    rw [unfoldValuationEq, unfoldValuationEq, subIsSymm.2.1, ← a] at b
    change (pp D w v 1 0 * pp D w v 0 3) ^ 7 = _ at b
    rw [unfoldSubringIdentityEq w s.ne 1 0] at b
    simp only [unfoldMapPowEq toNNRealSubmodule] at a b
    exact ⟨a, mul_left_cancel₀ (fun z => subIsSymm.1 (by rw [← a, z]; simp)) ((pow_left_inj₀ zero_le' zero_le' (by norm_num)).1 b)⟩
  have kill : ∀ a b c d : Fin 4, (∃ τ : Equiv.Perm (Fin 4), τ 0 = a ∧ τ 1 = b ∧ τ 2 = c ∧ τ 3 = d) →
      max (pp D w v a b) (pp D w v c d) < maxWronskianRatio D w v → (w (v a) = maxCoordinateValuation w v → a = 0 ∨ a = 1 → b = 0 ∨ b = 1) ∧
        (w (v a) = maxCoordinateValuation w v ∨ w (v c) = maxCoordinateValuation w v ∧ w (v d) = maxCoordinateValuation w v) := by
    rintro a b c d ⟨τ, rfl, rfl, rfl, rfl⟩ z
    have z' : pairedWronskianRatio D w (v ∘ τ) < maxWronskianRatio D w (v ∘ τ) := by rwa [unfoldProdCongrEq, pairedWronskianRatio, unfoldValuationEq, unfoldValuationEq]
    have p := maxIdentityTransEqLt (s.cardLeFactorial τ) (hD K F D _ (s.cardLeFactorial τ) w z').1
    rw [maxIdentityEq] at p
    exact ⟨fun n c => (r _).1 ((iffArithmeticLevelSeven τ (subIsSymm.2.1 τ) 1).1 (hB hL K F D _ (s.cardLeFactorial τ) w δ q h2 ap fr z'
      (by rwa [maxIdentityEq]) ((iffArithmeticLevelSeven τ (subIsSymm.2.1 τ) 0).2 ((r _).2 c)))), p.imp (·.1) (·.2.2)⟩
  by_cases z : NonnegativeMaxNonnegativeCondition D w v
  swap
  · exact hC hL K F D v s w δ q h2 ap fr z ((r 0).2 (.inl rfl)) ((r 1).2 (.inr rfl)) (by rw [r]; decide)
      (by rw [r]; decide)
  obtain ⟨i, z⟩ := z
  rw [toFunInvFun, pairedWronskianRatio, unfoldValuationEq, unfoldValuationEq] at z
  fin_cases i
  · obtain ⟨d1, d2⟩ := hD K F D v s w z
    rcases maxIdentityTransEqLt s d1 with p | p
    · exact ⟨p.1, p.2, fun a b => d2 fun i => by fin_cases i; exacts [p.1, p.2, a, b]⟩
    · exact absurd ⟨p.2.2.2 ▸ p.1, p.2.2.2 ▸ p.2.1⟩ o
  · obtain ⟨k1Impl, k2Impl | k2Impl⟩ := kill 0 2 1 3 (by decide) z
    · exact absurd (k1Impl k2Impl (.inl rfl)) (by decide)
    · exact absurd ((kill 1 3 0 2 (by decide) (by rw [max_comm]; exact z)).1 k2Impl.1 (.inr rfl)) (by decide)
  · obtain ⟨k1Impl, k2Impl | k2Impl⟩ := kill 0 3 2 1 (by decide) z
    · exact absurd (k1Impl k2Impl (.inl rfl)) (by decide)
    · exact absurd ((kill 1 2 0 3 (by decide) (by rw [max_comm, unfoldSubringIdentityEq w s.ne 1 2]; exact z)).1 k2Impl.2 (.inr rfl))
        (by decide)

theorem DualNumberInProof.algebraMapIdentity_26 (S : DualNumberInProof 2 K F D) (d : S.Dir) (c : K) : S.w d (algebraMap K F c) = S.finsuppStrictBound (algebraMap K F c) := by
  rcases eq_or_ne (algebraMap K F c) 0 with z | n
  · simp [z]
  exact aEqB_8 (by simpa using n) (by simpa using n) (S.size _ _) (by rw [S.const, S.hPrimrecSuccEqZero])

theorem ofRealEqZero [CharZero K] (S : DualNumberInProof 2 K F D) (d : S.Dir) {η e : F} (he : ∀ d, S.w d e = 1) (h1 : S.w d η < 1)
    (h2 : ¬ S.finsuppStrictBound η < 1) : S.finsuppStrictBound η = 1 ∧ S.w d (1 - η) = 1 ∧ S.w d η ^ 2 ≤ S.w d (1 - e * (1 - η) ^ 6) ∧
      S.w d (1 - e * (1 - η) ^ 6) ≤ 1 := by
  have p1 := (S.w d).map_one_sub_of_lt h1
  have e0 : S.finsuppStrictBound η = 1 := le_antisymm (by simpa using DualNumberInProof.notLtAbsurdLe S d (h := 1) (by simpa using h1.le)) (not_lt.1 h2)
  refine ⟨e0, p1, ?_, (S.w d).map_sub_le (by simp) (by simp [he, p1])⟩
  obtain ⟨c, hc⟩ := S.regular e fun d => (he d).le
  have smImpl : ∀ g, S.finsuppStrictBound g < 1 → S.w d g < S.w d η ^ 2 := fun g hg => by
    rw [← map_pow]; exact DualNumberInProof.eqOrNeZeroLtIffLt S d (by simpa [e0] using hg)
  have s1 : S.w d η ^ 2 < 1 := pow_lt_one₀ zero_le' h1 (by norm_num)
  have c1 : S.w d (algebraMap K F c) = 1 := by
    rw [← he d]; exact (S.w d).map_eq_of_sub_lt (by rw [he, Valuation.map_sub_swap]; exact (smImpl _ hc).trans s1)
  have a2 : S.w d (η - 2) = S.w d η := (S.w d).map_eq_of_sub_lt (by
    simpa using DualNumberInProof.eqOrNeZeroLtIffLt S d (g := 2) (h := η) (e0 ▸ (smallDualNumberLt S).1))
  have q1Impl : S.w d (1 + (1 - η) ^ 2 * (η * (η - 2) + 2)) = 1 := (S.w d).map_one_add_of_lt (by
    rw [map_mul, map_pow, p1, one_pow, one_mul]
    exact (S.w d).map_add_lt (by rw [map_mul, a2, ← sq]; exact s1) ((smallDualNumberLt S).2 d))
  set M := algebraMap K F c * (η * (η - 2) * (1 + (1 - η) ^ 2 * (η * (η - 2) + 2)))
  have m : S.w d M = S.w d η ^ 2 := by simp only [M, map_mul, c1, a2, q1Impl, one_mul, mul_one]; rw [sq]
  have t : S.w d ((e - algebraMap K F c) * (1 - η) ^ 6) < S.w d η ^ 2 := by simpa [p1] using smImpl _ hc
  have eq : 1 - e * (1 - η) ^ 6 = algebraMap K F (1 - c) - M - (e - algebraMap K F c) * (1 - η) ^ 6 := by
    simp only [M, map_sub, map_one]; ring
  by_cases k : S.finsuppStrictBound (algebraMap K F (1 - c)) < 1
  · refine (m.symm.trans (((S.w d).map_neg M).symm.trans ((S.w d).map_eq_of_sub_lt ?_).symm)).le
    rw [Valuation.map_neg, m]
    convert (S.w d).map_sub_lt (smImpl _ k) t using 2
    rw [eq]; ring
  · have k1Impl : 1 ≤ S.w d (algebraMap K F (1 - c)) := DualNumberInProof.algebraMapIdentity_26 S d _ ▸ not_lt.1 k
    refine (s1.le.trans k1Impl).trans ((S.w d).map_eq_of_sub_lt ?_).ge
    refine lt_of_lt_of_le ?_ k1Impl
    rw [Valuation.map_sub_swap]
    convert (S.w d).map_add_lt (m ▸ s1) (t.trans s1) using 2
    rw [eq]; ring

end Arithmetic.LevelSeven
