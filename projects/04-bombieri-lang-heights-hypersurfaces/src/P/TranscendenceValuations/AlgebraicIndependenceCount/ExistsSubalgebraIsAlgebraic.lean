import P.TranscendenceValuations.AlgebraicIndependenceCount.AlgebraicIndependentEncard
import P.TranscendenceValuations.AlgebraicIndependenceCount.Box
import P.TranscendenceValuations.AlgebraicIndependenceCount.Gen
set_option autoImplicit false
namespace UniformPoints.IntermediateFieldCardCoeTheory.S
open MvPolynomial Set

theorem existsSubalgebraIsAlgebraic (uniformPoints_50 : UniformPoints.S.MvPolynomialTotalDegreeCondition_31) (uniformPoints_22 : UniformPoints.S.MvPolynomialAevalCondition_13) (uniformPoints_25 : UniformPoints.S.GeneralTypeIsTranscendenceBasis) (evalEqZero_14 : UniformPoints.S.MvPolynomialDynamicalSetting) : UniformPoints.S.subalgebraPowerSeries := by
  intro va k _ _ _ L _ _ N δ X ξ cut genIdentity top
  classical
  have normIff := uniformPoints_25 va k L N δ X ξ cut genIdentity top
  have c1 : N + 8 ≤ (δ + 2) ^ 2 ^ (N + 16) := le_trans (by omega) (((N + 16).lt_two_pow_self.trans (2 ^ (N + 16)).lt_two_pow_self).le.trans (Nat.pow_le_pow_left le_add_self _))
  have c2 : δ ≤ (δ + 2) ^ 2 ^ (N + 16) := le_self_add.trans (Nat.le_self_pow (Nat.two_pow_pos _).ne' _)
  rw [show 2 * N + 24 = N + 16 + (N + 8) by omega, pow_add 2 (N + 16), pow_mul]
  dsimp only at normIff
  generalize (δ + 2) ^ 2 ^ (N + 16) = c at normIff c1 c2
  obtain ⟨D, hD⟩ : ∃ D, D = (N + 1) * (c + 2) ^ N := ⟨_, rfl⟩
  obtain ⟨V, v1, v2⟩ := box (Fin N) c
  choose U u1 primrecGtUnpair using fun d => box (Option (Fin d)) D
  have sp : ∀ {ι : Type} [Fintype ι] {a : MvPolynomial ι k} {n : ℕ}, a.totalDegree ≤ n → ∀ γ ∈ a.support, ∑ i, γ i ≤ n := fun h γ m =>
    (Finsupp.sum_fintype γ (fun _ e => e) fun _ => rfl).ge.trans ((le_totalDegree m).trans h)
  choose T t1 t2 using fun i : Fin (N + 1) × Fin (D + 1) => evalIffAeval (k := k) ((U i.1).filter (· none ≤ i.2)) (fun l : V => l.1.prod fun i e => ξ i ^ e)
    fun γ m => (u1 _ γ).1 (Finset.mem_filter.1 m).1
  choose 𝒵 z1Impl z2Impl powMemAddSubmonoid using fun i => uniformPoints_50 k _ _ (T i) (t1 i)
  refine (logLeFinrank _ 𝒵 _ (B := (2 * (D + 1) + 4) ^ ((N + 2) * (c + N) ^ N + (D + (N + 1)) ^ (N + 1))) (fun i => (z1Impl i).trans (Nat.cast_le.2 (Nat.pow_le_pow_right (Nat.succ_pos _) ?_))) (fun i Z z => evalEqZero_14 k L _ V (Fin i.1) (fun l => l.1.prod fun i e => ξ i ^ e)
    (fun o l => .inl (o, l)) (gen k _ _) Z (top ▸ IntermediateField.fg_adjoin_of_finite (finite_range ξ) : (⊤ : IntermediateField k L).FG) (powMemAddSubmonoid i Z z)
      fun p m b => (t2 i p b).1 ((z2Impl i).le ⟨Z, z, m⟩)) fun W g => ?_).trans (Nat.cast_le.2 (le_of_eq_of_le (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]) (ackBound c1 hD)))
  · have := i.1.2
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_option, Fintype.card_fin, Fintype.card_coe] at primrecGtUnpair v2 ⊢
    exact add_le_add (Nat.mul_le_mul (by omega) (v2.trans_le (Nat.choose_le_pow _ _))) ((Finset.card_filter_le _ _).trans ((primrecGtUnpair _).trans_le ((Nat.choose_le_pow _ _).trans
      ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))))))
  obtain ⟨d, sumSubDistribSubEqAddNegGt, w, tb, evalEqSuccAbove, hw⟩ := normIff W g ⟨W.val⟩
  obtain ⟨a, b, a1, b1Impl, b0Impl, e⟩ := hw W.val
  obtain ⟨f1, f2, f3Impl⟩ := algebraMapMapRingHom tb evalEqSuccAbove
  rw [show W.val ∘ w = _ from funext e] at f1 f2 f3Impl
  obtain ⟨R, r1, r2, addBound⟩ := uniformPoints_22 k L N δ X ξ cut genIdentity top c c2 _ a b a1 b1Impl f1 f2
  rw [← hD] at addBound
  have differentiableOnIdentity : ∀ o : Option (Option (Fin d)), (o.elim b a).totalDegree ≤ c := by
    rintro (_ | o)
    exacts [b1Impl, a1 o]
  let i : Fin (N + 1) × Fin (D + 1) := (⟨d, Nat.lt_succ_of_le sumSubDistribSubEqAddNegGt⟩, ⟨R.degreeOf none, Nat.lt_succ_of_le ((degreeOf_le_totalDegree _ _).trans addBound)⟩)
  obtain ⟨p, p1, p2⟩ : ∃ p : (Option (Option (Fin d)) × V) ⊕ (U d).filter (· none ≤ R.degreeOf none) → k,
      (∀ o, ∑ l : V, p (.inl (o, l)) • l.1.prod (fun i e => ξ i ^ e) = aeval ξ (o.elim b a)) ∧ map (eval p) (gen k _ _) = R :=
    ⟨Sum.elim (fun q => (q.1.elim b a).coeff q.2) fun γ => R.coeff γ, fun o => coeffEqAeval V (R := o.elim b a) (fun γ m => (v1 γ).2 (sp (differentiableOnIdentity o) γ m)) ξ,
      (evalEqMonomial _ _).trans (rep _ fun γ m => Finset.mem_filter.2 ⟨(u1 _ γ).2 (sp addBound γ m), monomial_le_degreeOf none m⟩)⟩
  have q : UniformPoints.S.rtImpl (fun l : V => l.1.prod fun i e => ξ i ^ e) (fun o l => p (.inl (o, l))) = fun o => aeval ξ (a o) / aeval ξ b :=
    funext fun o => congrArg₂ (· / ·) (p1 (some o)) (p1 none)
  have n0 := (p1 none).trans_ne b0Impl
  obtain ⟨Z, z, m⟩ := (z2Impl i).ge ((t2 i p n0).2 ((congrArg₂ (aeval · ·) q p2).trans (r1.ge (Ideal.mem_span_singleton_self R))))
  rw [← q] at f1 f3Impl r2
  exact ⟨i, Z, z, p, ⟨m, n0, p2.trans_ne fun o => f2 ((RingHom.injective_iff_ker_eq_bot _).2 (r1.trans (Ideal.span_singleton_eq_bot.2 o))), f1,
    (genBound_5 _ fun γ m => (Finset.mem_filter.1 m).2).trans r2.le, (congrArg (fun W : IntermediateField k L => GT.GeneralType k W) f3Impl).mpr g⟩, f3Impl⟩
end UniformPoints.IntermediateFieldCardCoeTheory.S
