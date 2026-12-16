import P.TranscendenceValuations.ConstructibleSets.Cone
set_option autoImplicit false

noncomputable section
namespace ErgodicHeights.InfLeFiniteMinimalPrimesOfIsTheory
open MvPolynomial ErgodicHeights.A

theorem qBound_2 {ι : Type} [Fintype ι] (T : Set (ι → ℂ)) {w : Ideal (valuationSubringInProof ι)} (hw : w.IsPrime) (h : ∀ P, (∀ y ∈ T, eval y P = 0) → P ∈ w) :
    ∃ q ≤ w, q.IsPrime ∧ (∀ P, (∀ y ∈ T, eval y P = 0) → P ∈ q) ∧ (∀ g ∉ q, ∃ y ∈ T, y ∈ idealMvPolynomial_9 q ∧ eval y g ≠ 0) ∧
      ∀ q' ≤ q, q'.IsPrime → (∀ P, (∀ y ∈ T, eval y P = 0) → P ∈ q') → q ≤ q' := by
  classical
  obtain ⟨I, hI⟩ : ∃ I : Ideal (valuationSubringInProof ι), ∀ P, P ∈ I ↔ ∀ y ∈ T, eval y P = 0 :=
    ⟨⨅ y ∈ T, RingHom.ker (eval y), fun P => by simp only [Ideal.mem_iInf, RingHom.mem_ker]⟩
  obtain ⟨q, hq, hPowEqMapPow⟩ := Ideal.exists_minimalPrimes_le (I := I) (J := w) fun P m => h P ((hI P).1 m)
  have fin := Ideal.finite_minimalPrimes_of_isNoetherianRing _ I
  obtain ⟨a, a1, a2⟩ := SetLike.not_le_iff_exists.1 (mt (hq.1.1.inf_le' (s := fin.toFinset.erase q) (f := id)).1 (by
    rintro ⟨q', m, le⟩
    obtain ⟨m1, prodEqMul⟩ := Finset.mem_erase.1 m
    exact m1 (le_antisymm le (hq.2 (fin.mem_toFinset.1 prodEqMul).1 le))))
  refine ⟨q, hPowEqMapPow, hq.1.1, fun P m => hq.1.2 ((hI P).2 m), fun g g0Impl => ?_, fun q' le p m => hq.2 ⟨p, fun P n => m P ((hI P).1 n)⟩ le⟩
  by_contra hn
  refine (hq.1.1.mem_or_mem (hq.1.2 ((hI (g * a)).2 fun y hy => ?_))).elim g0Impl a2
  have := RingHom.ker_isPrime (eval y : valuationSubringInProof ι →+* ℂ)
  obtain ⟨q', m, le⟩ := Ideal.exists_minimalPrimes_le (I := I) (J := RingHom.ker (eval y)) fun P m => (hI P).1 m y hy
  rw [map_mul, mul_eq_zero]
  by_cases e : q' = q
  · exact .inl (by_contra fun n => hn ⟨y, hy, fun P m => le (e ▸ m), n⟩)
  · exact .inr (le ((Finset.inf_le (f := id) (Finset.mem_erase.2 ⟨e, fin.mem_toFinset.2 m⟩) : _ ≤ q') a1))

theorem isHomogeneousEqEval_8 (neBotIffMemIff : A.IdealValuationSubringCondition_2) (core : V.SubringPullCondition) : repEqZero.IdealValuationSubringCondition_5 := by
  refine ⟨fun ι _ T w hw h => ?_, fun N T cn x hx x0 => ?_⟩
  · obtain ⟨q, a, b, c, d, -⟩ := qBound_2 T hw h
    exact ⟨q, a, b, c, (((neBotIffMemIff ι q).1 b).2.2 T).2.2 d⟩
  obtain ⟨q, a, b, c, d, aevalEqZero⟩ := qBound_2 T (RingHom.ker_isPrime (eval x)) hx
  have sc : ∀ (s : ℂ) (y : Fin (N + 1) → ℂ) (P : valuationSubringInProof (Fin (N + 1))), eval y (bind₁ (fun i => C s * X i) P) = eval (s • y) P := fun s y P =>
    (aeval_bind₁ y _ P).trans (congrArg (fun z => aeval z P) (funext fun i => by simp))
  obtain ⟨Q, IsNoetherianRingIsAlgebraicCondition, valuationSubringInProof_4⟩ := core _ Unit (fun _ => ()) q b
  have hQBound_5 := aevalEqZero Q (fun P m => by simpa using (valuationSubringInProof_4 P).1 m (fun _ => 1) fun _ => one_ne_zero) IsNoetherianRingIsAlgebraicCondition fun P m =>
    (valuationSubringInProof_4 P).2 fun s s0 => c _ fun y hy => (sc _ y P).trans (m _ (cn y hy _ (s0 _)))
  obtain ⟨i, hi⟩ := Function.ne_iff.1 x0
  have key : ∀ A, (∀ y ∈ T ∩ {y | y ≠ 0 ∧ ∀ P ∈ q, eval y P = 0}, eval y A = 0) → A ∈ q := fun A hA => by_contra fun n => by
    obtain ⟨y, y1Impl, y2, hRLeY⟩ := d (A * X i) fun m => (b.mem_or_mem m).elim n fun m => hi ((eval_X i).symm.trans (a m))
    rw [map_mul, eval_X, mul_ne_zero_iff] at hRLeY
    exact hRLeY.1 (hA y ⟨y1Impl, fun e => hRLeY.2 (congrFun e i), y2⟩)
  exact ⟨{y | y ≠ 0 ∧ ∀ P ∈ q, eval y P = 0}, ⟨⟨⟨q, rfl⟩, ⟨x, x0, a⟩, fun A B h => (b.mem_or_mem (key _ fun y m => h y m.2)).imp
    (fun m y n => n.2 _ m) fun m y n => n.2 _ m⟩, fun y m s s0 => ⟨smul_ne_zero s0 m.1, fun P n =>
      (sc s y P).symm.trans (m.2 _ ((valuationSubringInProof_4 P).1 (hQBound_5 n) (fun _ => s) fun _ => s0))⟩⟩, ⟨x0, a⟩, fun y m P n => m.2 P (c P n), fun A h y m => m.2 A (key A h)⟩

end ErgodicHeights.InfLeFiniteMinimalPrimesOfIsTheory
