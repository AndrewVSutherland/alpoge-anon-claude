import P.ArithmeticMiyaokaYau.GaloisStablePoints.ArithmeticEffectiveFormCondition
import P.ArithmeticMiyaokaYau.GaloisStablePoints.LenEq

noncomputable section

namespace Arithmetic.EffectiveFormImpl

open Parshin Parshin.PluricanonicalDegree Module NumberField DynamicalSetting MvPolynomial
open scoped Classical

namespace ValCondition_12

theorem comp {F : Type} [Field F] [Algebra F AlgebraicClosureCarrier] {s r r' : ℕ} {b : Fin s → AlgebraicClosureCarrier}
    {u : Fin r' → Fin s → AlgebraicClosureCarrier} {η : ℝ} (h : ZModInfFinAbsoluteValueData F b u η) (σ : Fin r → Fin r') : ZModInfFinAbsoluteValueData F b (fun a => u (σ a)) η where
  zMod_5 γ i j e a := h.zMod_5 γ i j e (σ a)
  inf τ a := h.inf τ (σ a)
  fin v hvImpl p hp hl := by
    obtain ⟨⟨ρ, c, h1, h2, h3⟩, h4, h5, h6Impl⟩ := h.fin v hvImpl p hp hl
    exact ⟨⟨fun a => ρ (σ a), c, fun a => h1 _, h2, fun a => h3 _⟩, fun a => h4 _, fun a => h5 _, fun a => h6Impl _⟩

theorem polynomialIdentity_2 (hC : PluricanonicalDegree.ArithmeticRelativeFormCarrier) (d s : ℕ) (ε : ℝ) (x y : ℕ → ℕ) (valuationBound : Monotone x)
    (hD : ∀ (n : ℕ) (A : Finset (MvPolynomial (Fin s) ℤ)), (∀ p ∈ A, primrecInProof_2 p ≤ x n) →
      ∃ Z : ∀ n, Finset (MvPolynomial (Fin n) ℤ), (∀ n, 0 ∉ Z n) ∧ (∀ k, ∀ p ∈ Z k, primrecInProof_2 p ≤ y n) ∧
        NumberFieldCondition_2 fun F _ _ _ => finrank ℚ F ≤ d → ∀ b : Fin s → AlgebraicClosureCarrier, PointsImpl F b →
          ∃ (r : ℕ) (u : Fin r → Fin s → AlgebraicClosureCarrier), SubringOrderExponentTestData b u A Z ∧ ZModInfFinAbsoluteValueData F b u (ε * (ht b + 1)))
    (hV : ∀ (k : ℕ) (q : MvPolynomial (Fin k) ℤ), q ≠ 0 → ∃ Y : Finset (MvPolynomial (Fin k) ℤ),
      (∀ n, primrecInProof_2 q ≤ y n → ∀ q' ∈ Y, primrecInProof_2 q' ≤ x (n + 1)) ∧
        ∀ b : Fin k → AlgebraicClosureCarrier, aeval b q = 0 → ∃ q' ∈ Y, aeval b q' = 0 ∧ evalLeUniv b q' ≠ 0) (k : ℕ) : ∀ n, n + k = s →
    ∀ Q : Finset (Fin n → MvPolynomial (Fin s) ℤ), (∀ p ∈ Q, ∀ j, primrecInProof_2 (p j) ≤ x n) →
      ∃ P : Finset (Σ n, Fin n → MvPolynomial (Fin s) ℤ), (∀ p ∈ P, ∀ j, primrecInProof_2 (p.2 j) ≤ x s) ∧
      NumberFieldCondition_2 fun F _ _ _ => finrank ℚ F ≤ d → ∀ b : Fin s → AlgebraicClosureCarrier, PointsImpl F b → ∀ p ∈ Q, (∀ j, aeval b (p j) = 0) →
        LinearIndependent AlgebraicClosureCarrier (fun j => evalLeUniv b (p j)) →
        ∃ p ∈ P, ∃ (r : ℕ) (u : Fin r → Fin s → AlgebraicClosureCarrier), IndexMatrixCondition p.2 b u ∧ ZModInfFinAbsoluteValueData F b u (ε * (ht b + 1)) := by
  have im : ∀ n ≤ s, ∀ Q : Finset (Fin n → MvPolynomial (Fin s) ℤ), (∀ p ∈ Q, ∀ j, primrecInProof_2 (p j) ≤ x n) →
      ∀ p ∈ (Q.image fun p => ⟨n, p⟩ : Finset (Σ n, Fin n → MvPolynomial (Fin s) ℤ)), ∀ j, primrecInProof_2 (p.2 j) ≤ x s := by
    intro n hn Q hQ p hp
    obtain ⟨p', hp', rfl⟩ := Finset.mem_image.1 hp
    exact fun j => (hQ p' hp' j).trans (valuationBound hn)
  induction k with
  | zero =>
    intro n hn Q hQ
    refine ⟨Q.image fun p => ⟨n, p⟩, im n (by omega) Q hQ, fun F _ _ _ _ b _ p hp h0 hi =>
      ⟨⟨n, p⟩, Finset.mem_image_of_mem _ hp, 0, Fin.elim0,
      ⟨hn, linearIndependent_empty_type, hi, fun j => ⟨h0 j, fun a => a.elim0⟩⟩, fun _ _ _ _ a => a.elim0,
      fun _ a => a.elim0, fun v _ _ _ _ => ⟨⟨Fin.elim0, 0, fun a => a.elim0, fun _ => by simp, fun a => a.elim0⟩,
        fun a => a.elim0, fun a => a.elim0, fun a => a.elim0⟩⟩⟩
  | succ k ih =>
    intro n hn Q hQ
    obtain ⟨Z, hZImpl, hZc, H⟩ := hD n (Q.biUnion fun p => Finset.univ.image p) fun q hq => by
      obtain ⟨p, hp, hq⟩ := Finset.mem_biUnion.1 hq
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hq
      exact hQ p hp j
    choose! Y hLocGt hY using hV (k + 1)
    obtain ⟨P, hPc, hP⟩ := ih (n + 1) (by omega) (Q.biUnion fun p => Finset.univ.biUnion fun T : Fin (k + 1) → Fin s =>
      (Z (k + 1)).biUnion fun q => (Y q).image fun q' => Fin.cons (rename T q') p) fun p' hp' => by
        obtain ⟨p, hp, hp'⟩ := Finset.mem_biUnion.1 hp'
        obtain ⟨T, -, hp'⟩ := Finset.mem_biUnion.1 hp'
        obtain ⟨q, hq, hp'⟩ := Finset.mem_biUnion.1 hp'
        obtain ⟨q', hq', rfl⟩ := Finset.mem_image.1 hp'
        exact Fin.cases ((PderivMonomialNatAbsNegTheory.primrecBound T q').trans (hLocGt q (fun h => hZImpl _ (h ▸ hq)) n (hZc _ q hq) q' hq'))
          fun j => (hQ p hp j).trans (valuationBound (Nat.le_succ n))
    refine ⟨P ∪ Q.image fun p => ⟨n, p⟩, fun p hp => (Finset.mem_union.1 hp).elim (hPc p) (im n (by omega) Q hQ p),
      fun F _ _ _ hd b hb p hp h0 hi => ?_⟩
    obtain ⟨r', u, ⟨h1, h2⟩, hm⟩ := H F hd b hb
    obtain ⟨r, T, hT, hr, hy⟩ := (hC AlgebraicClosureCarrier s).1 n _ hi
    obtain rfl : r = k + 1 := by omega
    rcases h2 (k + 1) (by omega) T with ⟨q, hq, hq0Impl⟩ | h3
    · obtain ⟨q', hq', h4, h5⟩ := hY q (fun h => hZImpl _ (h ▸ hq)) _ hq0Impl
      have h6Impl := hy (evalLeUniv b (rename T q')) (fun h => h5 (funext fun i => by
        have := congrFun h (T i)
        rwa [evalLeUniv, pderiv_rename hT, aeval_rename] at this)) fun i hi => by
          rw [evalLeUniv, pderiv_eq_zero_of_notMem_vars fun h => ?_, map_zero]
          obtain ⟨j, _, rfl⟩ := mem_vars_rename T q' h
          exact hi ⟨j, rfl⟩
      obtain ⟨p', hp', h7⟩ := hP F hd b hb (Fin.cons (rename T q') p) (Finset.mem_biUnion.2 ⟨p, hp, Finset.mem_biUnion.2
        ⟨T, Finset.mem_univ _, Finset.mem_biUnion.2 ⟨q, hq, Finset.mem_image_of_mem _ hq'⟩⟩⟩)
        (Fin.cases (by rw [Fin.cons_zero, aeval_rename]; exact h4) fun j => h0 j)
        (by convert h6Impl using 2 with j; exact Fin.cases rfl (fun _ => rfl) j)
      exact ⟨p', Finset.mem_union_left _ hp', h7⟩
    · obtain ⟨σ, hσ⟩ := (hC AlgebraicClosureCarrier s).2 _ _ u T h3
      exact ⟨⟨n, p⟩, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp), k + 1, fun a => u (σ a),
        ⟨hr, hσ, hi, fun j => ⟨h0 j, fun a => h1 _ _ (Finset.mem_biUnion.2
          ⟨p, hp, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩) (h0 j)⟩⟩, comp hm σ⟩

end ValCondition_12

theorem logDiscrRangeIff : ValCondition_12 := by
  rintro ⟨continuousGtFderiv, ⟨AnalyticOnNhdMetricCondition, primeWittVector, -, logDiscr⟩, hD⟩ ⟨cVImpl, ⟨hExpEqLeTrans, kV, rangeIff_2, locFinrankCondition⟩, hV⟩ hC
  have explicitBounds_8 : lamInProof AnalyticOnNhdMetricCondition := .lamInProof_17 primeWittVector
  have tV : lamInProof hExpEqLeTrans := .lamInProof_17 kV
  obtain ⟨H, logInProof_18, -, hH⟩ := lamInProof.iterate (G := fun c => c + hExpEqLeTrans (AnalyticOnNhdMetricCondition c)) (by fun_prop)
  refine ⟨fun p => H (sz p), logInProof_18.comp lamInProof.id'.size, fun d s ε hε => ?_⟩
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = sz (d, s, inlEqOne ε) := ⟨_, rfl⟩
  have hm' : m = d + (s + sz (inlEqOne ε)) := hm
  let x : ℕ → ℕ := fun n => Nat.rec 0 (fun _ t => t + m + hExpEqLeTrans (AnalyticOnNhdMetricCondition (t + m))) n
  have xs : ∀ n, x (n + 1) = x n + m + hExpEqLeTrans (AnalyticOnNhdMetricCondition (x n + m)) := fun _ => rfl
  obtain ⟨P, hPc, hP⟩ := ValCondition_12.polynomialIdentity_2 hC d s ε x (fun n => AnalyticOnNhdMetricCondition (x n + m))
    (monotone_nat_of_le_succ fun n => by rw [xs]; omega)
    (fun n A hA => by
      obtain ⟨Z, h1, h2, h3⟩ := hD d s A ε hε (x n) hA
      refine ⟨Z, h1, fun k p hp => (h2 k p hp).trans ((logDiscr _).trans_eq (congrArg AnalyticOnNhdMetricCondition ?_)), h3⟩
      show d + (s + (x n + sz (inlEqOne ε))) = _
      omega)
    (fun k q hq => by
      obtain ⟨Y, h1, h2⟩ := hV k q hq
      exact ⟨Y, fun n hn q' hq' => (h1 q' hq').trans ((locFinrankCondition _).trans ((rangeIff_2 hn).trans (Nat.le_add_left _ _))), h2⟩)
    s 0 (zero_add s) {Fin.elim0} fun _ _ j => j.elim0
  refine ⟨P, fun p hp j => (hPc p hp j).trans ?_, fun F _ _ _ hd b hb =>
    hP F hd b hb _ (Finset.mem_singleton_self _) (fun j => j.elim0) linearIndependent_empty_type⟩
  beta_reduce
  rw [← hm]
  exact hH x s m (by omega) (Nat.zero_le _) fun i _ => ⟨x i + m, le_rfl, (xs i).le⟩

end Arithmetic.EffectiveFormImpl
