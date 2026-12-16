import P.SiegelModularVarieties.TangentSpaceHeights.FunSubHasDerivAt

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace MixedSiegelBounds.ThetaHeightBounds
open Matrix Complex SiegelModularVarieties OptimalSubvarieties Filter Topology
open MvPolynomial (aeval)
open SiegelOptimalBounds (ContainsSpecialLinearImpl iteratedTower)
open SiegelModularVarieties.IntegralClosureBounds (submoduleInProof_10)
open OptimalSubvarieties.ThetaGaloisOrbits (snocLast PrimrecConstCondition tendstoGtAtTop_2 derivLogDeriv hasDerivAtGtEval)
open OptimalSubvarieties.ThetaGaloisOrbits.AffineHeightSubfieldCondition
open MixedSiegelBounds.H (MatrixPosDefCondition_4 comapIdentity)

theorem Pa.add {ι : Type} {y : ℂ → ι → ℂ} {Y : ℕ} {h h' : ℂ → ℂ} (a : Pa y Y h) (b : Pa y Y h') :
    Pa y (Y + 1) fun s => h s + h' s :=
  let ⟨_, p, e⟩ := a; let ⟨_, q, e'⟩ := b
  ⟨_, submoduleInProof_10.mono (submoduleInProof_10.add p q) (Nat.le_succ _) (by rw [pow_succ, mul_two]), fun s => by rw [map_add, e, e']⟩

section
variable {g r M N : ℕ} {k : snocLast} {X α : Type} [Fintype X] [Fintype α] {D : EncArrTopEncData g r M k X α} {δ : D.expSymElim → k} {Δ : Pt (g + r)}

theorem EncArrTopEncData.SubringLamCondition.valueNonposIdentity_3 (ok : D.SubringLamCondition N) (t : D.Tn δ Δ) (φ : D.Φ → k) (c : expSym M D.T) (χ : X) : (D.adjugateEqDet δ φ c χ : ℂ) = φ (c, χ) -
    ∑ o, D.e χ o * (hasDerivAtGtEval M (rankLeMinpoly D.T) (c.1 o) (valueNonpos D.T o) (valueNonpos Δ o) - hasDerivAtGtEval M (rankLeMinpoly D.T) (D.c₀.1 none) 0 (valueNonpos Δ o)) := by
  refine congrArg ((φ (c, χ) : ℂ) - ·) ((map_sum (algebraMap k ℂ) _ _).trans (Finset.sum_congr rfl fun o _ => ?_))
  rw [map_mul, map_intCast, (ok.jt _ _ (valueNonpos Δ o) (ok.valueNonposIff c o)).2, ← funext (ok.subringIdentityEqInr t o), ← funext (ok.inlEqValueNonpos_2 c o),
    ← ok.mvPolynomialIdentity_254, ← MvPolynomial.aeval_algebraMap_apply]
  rfl

theorem EncArrTopEncData.SubringLamCondition.inrIdentity_54 (ok : D.SubringLamCondition N) (δ : D.expSymElim → k) (c : expSym M D.T) (χ : X) :
    (D.x (c, .inr χ) : ℂ) * D.rangeIdentity_3 δ (c, χ) = δ (c, .inr χ) := mul_inv_cancel_left₀ (ok.algebraMapDistinct_6 c χ) _

theorem EncArrTopEncData.SubringLamCondition.mvPolynomialEqZero_3 (ok : D.SubringLamCondition N) (t : D.Tn δ Δ) (h : ∀ j, (δ (D.c₀, j) : ℂ) = 0) : δ = 0 := by
  have z0 : ∀ o, valueNonpos D.T o + (0 : ℂ) • valueNonpos Δ o = valueNonpos D.T o := fun o => by rw [zero_smul, add_zero]
  have a : ∀ o b, derivLogDeriv M (rankLeMinpoly D.T) (D.c₀.1 o) (valueNonpos D.T o) (valueNonpos Δ o) b = 0 := fun o b => ((t.2.2 D.c₀).1 (o, b)).symm.trans (h _)
  funext ⟨c, j⟩
  refine Subtype.ext (show (δ (c, j) : ℂ) = 0 from ?_)
  rcases j with ⟨o, b⟩ | χ
  · rw [(t.2.2 c).1, (ok.jt _ _ (valueNonpos Δ o) (ok.valueNonposIff c o)).1]
    simp only [ok.A o, a, mul_zero, Finset.sum_const_zero]
  · have b := (mul_eq_zero.1 ((ok.inrIdentity_54 δ D.c₀ χ).trans (h _))).resolve_left (ok.algebraMapDistinct_6 _ χ)
    rw [(t.2.2 _).2] at b
    rw [← ok.inrIdentity_54, (t.2.2 c).2, Eq.trans (Finset.sum_congr rfl fun o _ => ?_) b, mul_zero]
    have := addEqSub_2 (τ := rankLeMinpoly D.T) ok.mem.2 _ _ ((z0 o).symm ▸ ok.valueNonposIff D.c₀ o) ((z0 o).symm ▸ ok.valueNonposIff c o)
    rw [z0, a, mul_zero] at this
    rw [pImpl, pImpl, sub_eq_zero.1 this.symm]
end

theorem haveIAlgebraMap (flow : MvPolynomialMvPolynomialCondition_7) : SubfieldAddSubmonoidCondition := by
  intro g r M k _ X α γ _ _ _ D N κ ok hκ Z Y δ Δ φ hZImpl st t hκ' hφ
  have τ : rankLeMinpoly D.T ∈ pNeEval g := ok.mem.2
  have factorialBoundIdentity : 65536 ≤ N := ok.factorialBound
  have isAdicCompleteSpan := ok.cardBound_125.2.2
  have hY : ∀ {a}, a ≤ 99 * N → a ≤ Y := fun l => (aBound_9 ok.factorialBound l).trans (hZImpl.trans ((SiegelOptimalBounds.xBound 4 Z).trans st.le))
  obtain ⟨S, s1, s2⟩ := memFactorialBound g r M k X α γ D N κ ok hκ δ Δ φ t (Set.subset_union_left.trans hκ')
    (submoduleMembership_22.2 (submoduleBound_17 (hZImpl.trans (SiegelOptimalBounds.xBound 4 Z)) (submoduleMembership_22.1 hφ)))
  have hΔ : Δ.IsSymm ∧ rankLeMinpoly Δ = 0 := ⟨t.1, t.2.1⟩
  have z0 : ∀ o, valueNonpos D.T o + (0 : ℂ) • valueNonpos Δ o = valueNonpos D.T o := fun o => by rw [zero_smul, add_zero]
  have n0 : ∀ o, tendstoGtAtTop_2 M (rankLeMinpoly D.T) (D.c₀.1 o) (valueNonpos D.T o + (0 : ℂ) • valueNonpos Δ o) ≠ 0 := fun o => (z0 o).symm ▸ ok.valueNonposIff D.c₀ o
  have ci := genIdentityIdentity D.c₀.1 D.e ok.mem hΔ s1
  let y : ℂ → α ⊕ CanonicalHeightsSubMembership g r M X → ℂ := fun s => Sum.elim (comapIdentity D.a) (comapIffValuation D.c₀.1 D.e D.T Δ S s)
  have pairIdentity : ∀ χ, ∑ o, D.e χ o * pImpl M D.T Δ (D.c₀.1 o) o (atTopElim S o) 0 = D.rangeIdentity_3 δ (D.c₀, χ) := fun χ => by
    simp only [(t.2.2 _).2, pImpl, mul_zero, zero_mul]
  have derivationRatFunc_2 : ∀ j, y 0 (.inr (lieLeNorm j)) = D.x (D.c₀, j) ∧ HasDerivAt (y · (.inr (lieLeNorm j))) (δ (D.c₀, j)) 0 := fun j => by
    have a : genIdentity D.c₀.1 D.e (constantCoeffEqAlgebraMap D.T Δ S 0) j = D.x (D.c₀, j) := by rw [tIdentity, ok.x]
    refine ⟨(congrFun (ci 0) j).trans a, ?_⟩
    rcases j with ⟨o, b⟩ | χ
    · exact (hasDerivAtGtAdd τ _ _ (n0 o) b).congr_deriv (by rw [z0]; exact ((t.2.2 _).1 (o, b)).symm)
    · exact (hasDerivAtGtGenIdentity _ _ ok.mem hΔ s1 n0 χ).congr_deriv (by rw [a, pairIdentity, ok.inrIdentity_54])
  have powLePowRightTwoPos := congrFun (ok.mvPolynomialIdentity_254 0 0)
  have coeffEqSupport : ∀ {j} {a : k}, a ∈ Set.range κ → (∀ s, y s j = a) → ∃ i, y 0 j = Sum.elim κ (Sum.elim D.x (D.rangeIdentity_3 δ)) i ∧
      HasDerivAt (y · j) (Sum.elim (0 : γ → k) (Sum.elim δ φ) i : k) 0 := fun ⟨i, e⟩ h =>
    ⟨.inl i, (h 0).trans (congrArg Subtype.val e).symm, by rw [funext h]; exact hasDerivAt_const _ _⟩
  have E : ∀ j, ∃ i, y 0 j = Sum.elim κ (Sum.elim D.x (D.rangeIdentity_3 δ)) i ∧
      HasDerivAt (y · j) (Sum.elim (0 : γ → k) (Sum.elim δ φ) i : k) 0 := by
    rintro (a | ⟨o, b, _ | ⟨i, c⟩⟩ | χ | χ | χ)
    · exact coeffEqSupport (hκ ⟨.inl a, rfl⟩) fun _ => rfl
    · exact coeffEqSupport (hκ ⟨.inr none, rfl⟩) fun _ => (powLePowRightTwoPos none).symm
    · fin_cases i
      · exact coeffEqSupport (hκ ⟨.inr (some (0, c)), rfl⟩) fun _ => (powLePowRightTwoPos (some (0, c))).symm
      · exact coeffEqSupport (hκ ⟨.inr (some (1, c)), rfl⟩) fun _ => (powLePowRightTwoPos (some (1, c))).symm
      · cases b
        · exact coeffEqSupport (hκ ⟨.inr (some (2, c)), rfl⟩) fun _ => rfl
        · exact coeffEqSupport (hκ' (.inl ⟨(o, c), rfl⟩)) fun _ => (ok.subringIdentityEqInr t o c).symm
      · exact ⟨.inr (.inl (D.c₀, .inl (o, c))), derivationRatFunc_2 (.inl (o, c))⟩
    · exact ⟨.inr (.inl (D.c₀, .inr χ)), derivationRatFunc_2 (.inr χ)⟩
    · refine ⟨.inr (.inr (D.c₀, χ)), pairIdentity χ, (HasDerivAt.fun_sum fun o _ => (hasDerivAtValueNonpos ok.mem (n0 o) _).const_mul _).congr_deriv ?_⟩
      have a := (ok.valueNonposIdentity_3 t φ D.c₀ χ).symm.trans (s2 _ χ)
      simp only [z0, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, Sum.elim_inr] at a ⊢
      linear_combination -a
    · exact coeffEqSupport (hκ' (.inr ⟨χ, rfl⟩)) fun _ => (s2 _ χ).symm
  have p2 : (2 : ℂ) ^ N ≠ 0 := pow_ne_zero _ two_ne_zero
  have V : ∀ j, Pa y 1 (y · j) := fun j => Pa.existsArithmeticAbelianHeights ⟨j, fun _ => rfl⟩
  have F : ∀ j, ∃ h, Pa y Y h ∧ ∀ s, (∀ o, tendstoGtAtTop_2 M (rankLeMinpoly D.T) (D.c₀.1 o) (valueNonpos D.T o + s • valueNonpos Δ o) ≠ 0) →
      HasDerivAt (y · j) ((2 ^ N)⁻¹ * h s) s := by
    have c0 : ∀ a : ℂ, ∃ h, Pa y Y h ∧ ∀ s, (∀ o, tendstoGtAtTop_2 M (rankLeMinpoly D.T) (D.c₀.1 o) (valueNonpos D.T o + s • valueNonpos Δ o) ≠ 0) →
        HasDerivAt (fun _ => a) ((2 ^ N)⁻¹ * h s) s := fun a =>
      ⟨_, Pa.isIntegralIff (n := 0) (Nat.zero_le _), fun s _ => (hasDerivAt_const s a).congr_deriv (by simp)⟩
    rintro (a | ⟨o, b, _ | ⟨i, c⟩⟩ | χ | χ | χ)
    · exact c0 _
    · exact c0 _
    · fin_cases i
      iterate 3 exact c0 _
      obtain ⟨h, a1, a2⟩ := ok.supportMemIdeal t (y := y) (by
          rintro (a | _ | ⟨i, c⟩)
          · exact ⟨.inl a, fun _ => rfl⟩
          · exact ⟨.inr (.inl (none, false, none)), fun _ => (powLePowRightTwoPos none).symm⟩
          · fin_cases i
            exacts [⟨.inr (.inl (none, false, some (0, c))), fun _ => (powLePowRightTwoPos (some (0, c))).symm⟩,
              ⟨.inr (.inl (none, false, some (1, c))), fun _ => (powLePowRightTwoPos (some (1, c))).symm⟩,
              ⟨.inr (.inl (none, false, some (2, c))), fun _ => rfl⟩, ⟨.inr (.inl (none, false, some (2, c))), fun _ => rfl⟩])
        (fun p => ⟨.inr (.inl (p.1, true, some (2, p.2))), fun _ => (ok.subringIdentityEqInr t p.1 p.2).symm⟩) o (D.c₀.1 o) c
        (z := fun s => valueNonpos D.T o + s • valueNonpos Δ o) fun e => ⟨.inr (.inl (o, false, some (3, e))), fun _ => rfl⟩
      exact ⟨h, a1.mono (hY (by omega)), fun s hs => (hasDerivAtGtAdd τ _ _ (hs o) c).congr_deriv (by
        rw [a2 s (hs o), inv_mul_cancel_left₀ p2])⟩
    · exact ⟨_, ((Pa.starIdentity (Y := N)).mul ((V (.inr (.inr (.inl χ)))).mul (V (.inr (.inr (.inr (.inl χ))))))).mono (hY (by omega)),
        fun s hs => (hasDerivAtGtGenIdentity _ _ ok.mem hΔ s1 hs χ).congr_deriv (inv_mul_cancel_left₀ p2 _).symm⟩
    · refine ⟨_, (((Pa.mprInProof Finset.univ fun o => (Pa.isIntegralIff ((ok.e χ).2 o)).mul (Pa.sNeMass (y := y)
        (w := fun s j => y s (.inr (.inl (o, true, j)))) (fun i => ⟨_, fun _ => rfl⟩) (ok.sq (D.c₀.1 o)).1)).mono
          (show _ ≤ 9 * N by rw [Finset.card_univ]; omega)).add
        (((Pa.starIdentity (Y := N)).mul (V (.inr (.inr (.inr (.inr χ)))))).mono (by omega))).mono (hY (by omega)),
        fun s hs => (expIdentity_11 _ _ ok.mem hΔ s1 ok.jt hs (.inr (.inr (.inl χ)))).congr_deriv ?_⟩
      simp only [mul_left_comm _ ((2 : ℂ) ^ N), ← Finset.mul_sum, ← mul_add]
      rw [mul_inv_cancel_left₀ p2]
      refine (map_add _ _ _).trans ?_
      rw [MvPolynomial.aeval_X, map_sum]
      simp only [map_mul, map_intCast, MvPolynomial.aeval_rename]
      rfl
    · exact c0 _
  choose e e1 e2 using E
  choose h h1 h2 using F
  choose P p1 p3Impl using h1
  have y0Impl : y 0 = algebraMap k ℂ ∘ (Sum.elim κ (Sum.elim D.x (D.rangeIdentity_3 δ)) ∘ e) := funext e1
  have ev : ∀ f, algebraMap k ℂ (aeval (Sum.elim κ (Sum.elim D.x (D.rangeIdentity_3 δ)) ∘ e) f) = aeval (y 0) f := fun f =>
    y0Impl ▸ (aevalIdentity_96 (v := 0) (algebraMap k ℂ) f).1
  have K := flow _ k Z Y _ P (2 ^ N)⁻¹ (st.comp e ((Nat.le_add_left _ _).trans (ok.card.trans ((SiegelOptimalBounds.xBound 9 N).trans hZImpl)))) p1
    (Set.mem_of_eq_of_mem (funext fun j => (algebraMap k ℂ).injective (by
      rw [ev, p3Impl, Pi.smul_apply, smul_eq_mul, map_mul, map_pow, map_ofNat]
      exact (mul_inv_cancel_left₀ p2 _).symm.trans (congrArg _ ((h2 j 0 n0).unique (e2 j)))))
      (Submodule.smul_mem _ ((2 : k) ^ N) (submoduleMembership_36 (submoduleMembership_22.1 hφ) e))) y y0Impl
    ((eventually_all.2 fun o => valueNeZero_13 τ _ (valueNonpos Δ o) (ok.valueNonposIff D.c₀ o)).mono fun s hs => hasDerivAt_pi.2 fun j => by
      simp only [p3Impl]; exact h2 j s hs)
  have finrankIdentity_2 : ∀ s f, aeval (y s) (MvPolynomial.rename (Sum.map id lieLeNorm) f) =
      aeval (R := ℤ) (Sum.elim (comapIdentity D.a) (genIdentity D.c₀.1 D.e (constantCoeffEqAlgebraMap D.T Δ S s))) f := fun s f => by
    rw [MvPolynomial.aeval_rename, ← ci]
    exact congrArg (aeval · f) (funext (Sum.rec (fun _ => rfl) fun _ => rfl))
  have Q := ok.par Δ S t.1 t.2.1 s1 fun f sf pairIdentity => by
    simp only [← finrankIdentity_2]
    exact K _ (subringInProof_5.mono (submoduleRename sf _) (hY (by omega))) ((map_eq_zero _).1 ((ev _).trans (by rw [finrankIdentity_2, tIdentity, pairIdentity])))
  exact ok.mvPolynomialEqZero_3 t fun j => (derivationRatFunc_2 j).2.unique ((hasDerivAt_const _ _).congr_of_eventuallyEq
    ((Q j).mono fun s hs => (congrFun (ci s) j).trans hs))

end MixedSiegelBounds.ThetaHeightBounds
