import P.SiegelModularVarieties.TangentSpaceHeights.ArtinLSeries

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace MixedSiegelBounds.ThetaHeightBounds
open Matrix Complex SiegelModularVarieties OptimalSubvarieties Filter Topology
open MvPolynomial (aeval pderiv)
open SiegelOptimalBounds (ContainsSpecialLinearImpl iteratedTower)
open SiegelModularVarieties.IntegralClosureBounds (submoduleInProof_10)
open OptimalSubvarieties.ThetaGaloisOrbits (snocLast PrimrecConstCondition tendstoGtAtTop_2 derivLogDeriv hasDerivAtGtEval)
open OptimalSubvarieties.ThetaGaloisOrbits.AffineHeightSubfieldCondition
open MixedSiegelBounds.H (MatrixPosDefCondition_4 comapIdentity)

def Pa {ι : Type} (y : ℂ → ι → ℂ) (Y : ℕ) (h : ℂ → ℂ) : Prop := ∃ f, subringInProof_5 Y f ∧ ∀ s, aeval (y s) f = h s
namespace Pa
variable {ι τ : Type} {y : ℂ → ι → ℂ} {w : ℂ → τ → ℂ} {Y Y' : ℕ} {h h' : ℂ → ℂ}
theorem mono (a : Pa y Y h) (l : Y ≤ Y') : Pa y Y' h := let ⟨f, p, e⟩ := a; ⟨f, subringInProof_5.mono p l, e⟩
theorem congr (a : Pa y Y h) (l : ∀ s, h s = h' s) : Pa y Y h' := funext l ▸ a
theorem supportEqAlgebraMap (hw : ∀ i, ∃ j, ∀ s, y s j = w s i) {f : MvPolynomial τ ℤ} (p : subringInProof_5 Y f) : Pa y Y fun s => aeval (w s) f := by
  choose e he using hw
  exact ⟨_, submoduleRename p e, fun s => by
    rw [MvPolynomial.aeval_rename]; exact congrArg (aeval · f) (funext fun i => he i s)⟩
theorem existsArithmeticAbelianHeights (hw : ∃ j, ∀ s, y s j = h s) : Pa y 1 h :=
  let ⟨j, e⟩ := hw; ⟨_, submoduleInProof_10.mono (submoduleInProof_10.X j) le_rfl (by norm_num), fun s => (MvPolynomial.aeval_X _ _).trans (e s)⟩
theorem int {n : ℤ} (l : n.natAbs ≤ 2 ^ Y) : Pa y Y fun _ => n :=
  ⟨_, submoduleInProof_10.mono (submoduleInProof_10.C n) (Nat.zero_le _) (by rw [← Int.cast_abs, ← Nat.cast_natAbs]; exact_mod_cast l), fun s => by simp⟩
theorem isIntegralIff {n : ℤ} (l : n.natAbs ≤ Y) : Pa y Y fun _ => n := int (l.trans Nat.lt_two_pow_self.le)
theorem starIdentity : Pa y Y fun _ => 2 ^ Y := (int (n := 2 ^ Y) (by simp)).congr fun _ => by simp
theorem mul (a : Pa y Y h) (b : Pa y Y' h') : Pa y (Y + Y') fun s => h s * h' s :=
  let ⟨_, p, e⟩ := a; let ⟨_, q, e'⟩ := b
  ⟨_, submoduleInProof_10.mono (submoduleInProof_10.mul p q) le_rfl (pow_add _ _ _).ge, fun s => by rw [map_mul, e, e']⟩
theorem intermediateFieldGt (a : Pa y Y h) (b : Pa y Y h') : Pa y (Y + 1) fun s => h s - h' s :=
  let ⟨_, p, e⟩ := a; let ⟨_, q, e'⟩ := b
  ⟨_, submoduleInProof_10.mono (submoduleInProof_10.intermediateFieldGt p q) (Nat.le_succ _) (by rw [pow_succ, mul_two]), fun s => by rw [map_sub, e, e']⟩
theorem mprInProof (t : Finset τ) {F : τ → ℂ → ℂ} (a : ∀ i, Pa y Y (F i)) : Pa y (t.card + Y) fun s => ∑ i ∈ t, F i s := by
  choose f p e using a
  refine ⟨_, submoduleInProof_10.mono (submoduleInProof_10.mprInProof t fun i _ => p i) (Nat.le_add_left _ _) ?_, fun s => by simp only [map_sum, e]⟩
  rw [pow_add]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.lt_two_pow_self.le) (by positivity)
theorem sNeMass (hw : ∀ i, ∃ j, ∀ s, y s j = w s i) {f : MvPolynomial τ ℚ} (p : MatrixPosDefCondition_4 Y f) :
    Pa y (2 * Y) fun s => 2 ^ Y * aeval (w s) f := by
  obtain ⟨P, e, p⟩ := p
  refine (supportEqAlgebraMap hw (f := P) (submoduleInProof_10.mono p (by omega) (by rw [pow_mul]; norm_num))).congr fun s => ?_
  rw [← MvPolynomial.aeval_map_algebraMap ℚ, algebraMap_int_eq, e, map_mul, map_pow, map_ofNat]

variable [Fintype ι]
theorem hasDerivAtGtAeval_5 {v : ι → ℂ} (hy : ∀ j, HasDerivAt (y · j) (v j) 0) (f : MvPolynomial ι ℤ) :
    HasDerivAt (fun s => aeval (y s) f) (natDegreeBound (y 0) v f) 0 := by
  induction f using MvPolynomial.induction_on with
  | C a => simp only [MvPolynomial.aeval_C, polynomialIdentity_13]; exact hasDerivAt_const _ _
  | add p q a b => simp only [map_add, matrixNegRight]; exact a.fun_add b
  | mul_X p j a =>
    simp only [map_mul, mulEqEval, polynomialEqZero, MvPolynomial.aeval_X]
    exact (a.fun_mul (hy j)).congr_deriv (by ring)
theorem centerInvariant {k : snocLast} {z v : ι → k} (a : Pa y Y h) (hvImpl : v ∈ submoduleInProof_186 Y z) (h0 : ∀ j, y 0 j = z j ∧ HasDerivAt (y · j) (v j) 0)
    {d : ℂ} (e : h =ᶠ[𝓝 0] h') (e0 : h' 0 = 0) (e1 : HasDerivAt h' d 0) : d = 0 := by
  obtain ⟨f, p, q⟩ := a
  have m := aevalIdentity_96 (z := z) (v := v) (algebraMap k ℂ) f
  have y0Impl : algebraMap k ℂ ∘ z = y 0 := funext fun j => (h0 j).1.symm
  rw [y0Impl, q, e.eq_of_nhds, e0, map_eq_zero] at m
  have c := hasDerivAtGtAeval_5 (fun j => (h0 j).2) f
  rw [funext q] at c
  exact ((e1.congr_of_eventuallyEq e).unique c).trans (m.2.symm.trans (by rw [hvImpl f p m.1, map_zero]))
end Pa

theorem addEqHasDerivAt (a b : ℂ) : a + 0 * b = a ∧ HasDerivAt (fun s : ℂ => a + s * b) b 0 :=
  ⟨by rw [zero_mul, add_zero], (hasDerivAt_mul_const b).const_add a⟩
theorem aBound_9 {a Y : ℕ} (h : ContainsSpecialLinearImpl Y) (l : a ≤ 99 * Y) : a ≤ iteratedTower 9 Y :=
  (l.trans (Nat.mul_le_mul_right _ (le_trans (by norm_num) h))).trans
    ((SiegelOptimalBounds.idealLeValuationBound h).trans (SiegelOptimalBounds.monotoneNatOfLeSuccAddBoundLe (a := 1) (by norm_num) Y))

namespace EncArrTopEncData
variable {g r M N : ℕ} {k : snocLast} {X α ι : Type} [Fintype X] [Fintype α] {D : EncArrTopEncData g r M k X α} {δ : D.expSymElim → k} {Δ : Pt (g + r)}
namespace SubringLamCondition
theorem cardBound_125 (ok : D.SubringLamCondition N) : Fintype.card D.expSymElim ≤ N ∧ Fintype.card (toLexInProof g M) ≤ N ∧ Fintype.card (Ox r) ≤ N :=
  have a : Fintype.card D.expSymElim ≤ N := by have := ok.card; omega
  ⟨a, (Fintype.card_le_of_injective (fun b => ((D.c₀, .inl (none, b)) : D.expSymElim)) fun _ _ h => by simpa using h).trans a,
    (Fintype.card_le_of_injective (fun o => ((D.c₀, .inl (o, D.c₀.1 none)) : D.expSymElim)) fun _ _ h => by simpa using h).trans a⟩
theorem valueNonposIff (ok : D.SubringLamCondition N) (c : expSym M D.T) (o : Ox r) : tendstoGtAtTop_2 M (rankLeMinpoly D.T) (c.1 o) (valueNonpos D.T o) ≠ 0 :=
  left_ne_zero_of_mul (addIdentity_11 ok.mem.1 o (c.1 o) ▸ c.2 o)
theorem inlEqValueNonpos_2 (ok : D.SubringLamCondition N) (c : expSym M D.T) (o : Ox r) (b : toLexInProof g M) :
    (D.x (c, .inl (o, b)) : ℂ) = tendstoGtAtTop_2 M (rankLeMinpoly D.T) b (valueNonpos D.T o) / tendstoGtAtTop_2 M (rankLeMinpoly D.T) (c.1 o) (valueNonpos D.T o) := by
  rw [ok.x, genIdentity, Sum.elim_inl, addIdentity_11 ok.mem.1, addIdentity_11 ok.mem.1, mul_div_mul_right _ _ (ThetaGaloisAction.valueNeZero _)]
theorem algebraMapDistinct_6 (ok : D.SubringLamCondition N) (c : expSym M D.T) (χ : X) : (D.x (c, .inr χ) : ℂ) ≠ 0 :=
  (ok.x c _).trans_ne (Finset.prod_ne_zero_iff.2 fun o _ => zpow_ne_zero _ (c.2 o))
theorem subringIdentityEqInr (ok : D.SubringLamCondition N) (t : D.Tn δ Δ) (o : Ox r) (b : toLexInProof g M) :
    (D.submoduleInProof δ (o, b) : ℂ) = derivLogDeriv M (rankLeMinpoly D.T) (D.c₀.1 none) 0 (valueNonpos Δ o) b :=
  ((map_sum (algebraMap k ℂ) _ _).trans (Finset.sum_congr rfl fun c _ =>
    congrArg ((D.A o b c : ℂ) * ·) ((t.2.2 D.c₀).1 (o, c)))).trans (ok.A o _ b).symm
theorem mvPolynomialIdentity_254 (ok : D.SubringLamCondition N) (p q : toLexInProof g M → k) : (fun i => ((mvPowerSeriesDegree D.ζ D.u p q i : k) : ℂ)) =
    mvPowerSeriesDegree (ThetaGaloisOrbits.mvPolynomialInProof_7 M) (matrixIdentity_3 M (D.c₀.1 none) (rankLeMinpoly D.T)) (fun c => p c) fun c => q c := by
  rw [← ok.ζ, ← funext ok.u]
  exact finCasesExactsGt (fun a : k => (a : ℂ)) (fun _ => rfl) _ _ _ _
theorem supportMemIdeal (ok : D.SubringLamCondition N) (t : D.Tn δ Δ) {y : ℂ → ι → ℂ} (h1 : ∀ i, ∃ j, ∀ s, y s j = D.AlgebraicClosureMvPolynomialCarrier i) (h2 : ∀ p, ∃ j, ∀ s, y s j = D.submoduleInProof δ p)
    (o : Ox r) (c b : toLexInProof g M) {z : ℂ → Fin g → ℂ} (h3 : ∀ e, ∃ j, ∀ s, y s j = tendstoGtAtTop_2 M (rankLeMinpoly D.T) e (z s) / tendstoGtAtTop_2 M (rankLeMinpoly D.T) c (z s)) :
    ∃ h, Pa y (3 * N + 1) h ∧ ∀ s, tendstoGtAtTop_2 M (rankLeMinpoly D.T) c (z s) ≠ 0 → h s = 2 ^ N * derivLogDeriv M (rankLeMinpoly D.T) c (z s) (valueNonpos Δ o) b := by
  have a : ∀ i, ∃ j, ∀ s, y s j = mvPowerSeriesDegree (ThetaGaloisOrbits.mvPolynomialInProof_7 M) (matrixIdentity_3 M (D.c₀.1 none) (rankLeMinpoly D.T)) 0 0 i := fun i =>
    (h1 (.inr i)).imp fun _ h s => (h s).trans (congrFun (ok.mvPolynomialIdentity_254 0 0) i)
  have a' : ∀ i, ∃ j, ∀ s, y s j = mvPowerSeriesDegree (ThetaGaloisOrbits.mvPolynomialInProof_7 M) (matrixIdentity_3 M (D.c₀.1 none) (rankLeMinpoly D.T)) 0
      (fun e => tendstoGtAtTop_2 M (rankLeMinpoly D.T) e (z s) / tendstoGtAtTop_2 M (rankLeMinpoly D.T) c (z s)) i := by
    rintro (_ | ⟨i, e⟩)
    · exact a none
    · fin_cases i
      exacts [a (some (0, e)), a (some (1, e)), a (some (2, e)), h3 e]
  refine ⟨_, (Pa.mprInProof Finset.univ fun e => (Pa.sNeMass a' ((ok.sq c).2 b e)).mul (Pa.existsArithmeticAbelianHeights (h2 (o, e)))).mono
    (by have := ok.cardBound_125.2.1; rw [Finset.card_univ]; omega), fun s hs => ?_⟩
  simp only [(ok.jt c _ (valueNonpos Δ o) hs).1 b, ok.subringIdentityEqInr t, Finset.mul_sum, mul_assoc]
end SubringLamCondition
end EncArrTopEncData

theorem elimPairIdentity : SubringCardCondition_3 := by
  intro g r M k _ X α γ _ _ _ D N κ ok hκ γ' _ κ' Y δ Δ φ hN _ hδ t hκ' hφ
  obtain ⟨ψ, hψ⟩ : ∃ ψ : D.expSymElim → k, ψ = fun j => Sum.elim (fun _ => 0) (fun χ => D.x j * φ (j.1, χ)) j.2 := ⟨_, rfl⟩
  rw [← hψ]
  refine submoduleMembership_22.2 fun f sf pairIdentity => ?_
  let y : ℂ → γ' ⊕ D.expSymElim ⊕ D.Φ → ℂ := fun s => Sum.elim (comapIdentity κ') (Sum.elim (comapIdentity D.x) fun j => D.rangeIdentity_3 δ j + s * φ j)
  have coeffEqSupport : ∀ a ∈ Set.range κ ∪ Set.range (D.submoduleInProof δ), ∃ j, ∀ s, y s j = a := fun a ha =>
    let ⟨i, e⟩ := hκ' ha
    ⟨.inl i, fun _ => congrArg Subtype.val e⟩
  have G : ∀ j, Pa y (3 * N + 2) fun s => 2 ^ N * (δ j + s * ψ j) := by
    rintro ⟨c, ⟨o, b⟩ | χ⟩
    · obtain ⟨h, a1, a2⟩ := ok.supportMemIdeal t (fun i => coeffEqSupport _ (.inl (hκ ⟨i, rfl⟩))) (fun p => coeffEqSupport _ (.inr ⟨p, rfl⟩)) o (c.1 o) b
        (z := fun _ => valueNonpos D.T o) fun e => ⟨.inr (.inl (c, .inl (o, e))), fun _ => ok.inlEqValueNonpos_2 c o e⟩
      refine (a1.mono (Nat.le_succ _)).congr fun s => ?_
      rw [a2 s (ok.valueNonposIff c o), (t.2.2 c).1, show (ψ (c, .inl (o, b)) : ℂ) = 0 by rw [hψ]; rfl, mul_zero, add_zero]
    · refine (((Pa.starIdentity (Y := N)).mul ((Pa.existsArithmeticAbelianHeights (y := y) ⟨.inr (.inl (c, .inr χ)), fun _ => rfl⟩).mul
        (Pa.existsArithmeticAbelianHeights ⟨.inr (.inr (c, χ)), fun _ => rfl⟩))).mono (by omega)).congr fun s => ?_
      rw [hψ]
      change 2 ^ N * ((D.x (c, .inr χ) : ℂ) * ((D.x (c, .inr χ) : ℂ)⁻¹ * δ (c, .inr χ) + s * φ (c, χ))) =
        2 ^ N * (_ + s * ((D.x (c, .inr χ) : ℂ) * φ (c, χ)))
      rw [mul_add (D.x (c, .inr χ) : ℂ), mul_inv_cancel_left₀ (ok.algebraMapDistinct_6 c χ), mul_left_comm _ s]
  have P : ∀ j, Pa y (Y + Y) fun _ => aeval (comapIdentity (Sum.elim κ D.x)) (pderiv (.inr j) f) := fun j =>
    Pa.supportEqAlgebraMap (w := fun _ => comapIdentity (Sum.elim κ D.x)) (Sum.rec (fun i => coeffEqSupport _ (.inl ⟨i, rfl⟩)) fun j => ⟨.inr (.inl j), fun _ => rfl⟩)
      (submoduleInProof_10.mono ((IntegralClosureBounds.subgroupInProof_6.p3Impl _ _ _ _ _).1 sf) (Nat.le_add_right _ _) (pow_add _ _ _).ge)
  have e : ∀ v : D.expSymElim → k, ∑ j, (v j : ℂ) * aeval (comapIdentity (Sum.elim κ D.x)) (pderiv (.inr j) f) =
      algebraMap k ℂ (natDegreeBound (Sum.elim κ D.x) (Sum.elim 0 v) f) := fun v => by
    rw [(aevalIdentity_96 _ f).2, natDegreeBound, Fintype.sum_sum_type, Finset.sum_eq_zero (s := (Finset.univ : Finset γ)) fun _ _ => zero_mul _,
      zero_add]
    rfl
  have e0 := e δ
  rw [submoduleMembership_22.1 hδ f sf pairIdentity, map_zero] at e0
  have K := ((Pa.mprInProof Finset.univ fun j => (G j).mul (P j)).mono (aBound_9 (ok.factorialBound.mono hN)
    ((Nat.add_le_add_right ok.cardBound_125.1 _).trans (by have : 65536 ≤ N := ok.factorialBound; omega)))).centerInvariant (submoduleMembership_22.1 hφ) (by
      rintro (i | j | j)
      exacts [⟨rfl, hasDerivAt_const _ _⟩, ⟨rfl, hasDerivAt_const _ _⟩, addEqHasDerivAt _ _])
    (h' := fun s => 2 ^ N * 0 + s * (2 ^ N * algebraMap k ℂ (natDegreeBound (Sum.elim κ D.x) (Sum.elim 0 ψ) f))) (.of_forall fun s => by
      beta_reduce
      rw [← e ψ, ← e0, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring) ((addEqHasDerivAt _ _).1.trans (mul_zero _)) (addEqHasDerivAt _ _).2
  exact (map_eq_zero _).1 ((mul_eq_zero.1 K).resolve_left (pow_ne_zero _ two_ne_zero))

theorem memFactorialBound : SubringRangeCondition := by
  intro g r M k _ X α γ _ _ _ D N κ ok hκ δ Δ φ t hκ' hφ
  classical
  have τ : rankLeMinpoly D.T ∈ pNeEval g := ok.mem.2
  have factorialBoundIdentity : 65536 ≤ N := ok.factorialBound
  have isAdicCompleteSpan := ok.cardBound_125.2.2
  have z0 : ∀ o, valueNonpos D.T o + (0 : ℂ) • valueNonpos Δ o = valueNonpos D.T o := fun o => by rw [zero_smul, add_zero]
  have n0 : ∀ (c : expSym M D.T) o, tendstoGtAtTop_2 M (rankLeMinpoly D.T) (c.1 o) (valueNonpos D.T o + (0 : ℂ) • valueNonpos Δ o) ≠ 0 := fun c o => (z0 o).symm ▸ ok.valueNonposIff c o
  let y : ℂ → γ ⊕ D.expSymElim ⊕ D.Φ → ℂ := fun s => Sum.elim (comapIdentity κ) (Sum.elim (fun j => j.2.elim (fun p =>
    tendstoGtAtTop_2 M (rankLeMinpoly D.T) p.2 (valueNonpos D.T p.1 + s • valueNonpos Δ p.1) / tendstoGtAtTop_2 M (rankLeMinpoly D.T) (j.1.1 p.1) (valueNonpos D.T p.1 + s • valueNonpos Δ p.1))
      fun _ => D.x j + s * δ j) fun j => D.rangeIdentity_3 δ j + s * φ j)
  have coeffEqSupport : ∀ a ∈ Set.range κ, ∃ j, ∀ s, y s j = a := fun a ⟨i, e⟩ => ⟨.inl i, fun _ => congrArg Subtype.val e⟩
  have K : ∀ {Y h h' d}, Pa y Y h → Y ≤ 99 * N → h =ᶠ[𝓝 0] h' → h' 0 = 0 → HasDerivAt h' d 0 → d = 0 := fun a l =>
    (a.mono (aBound_9 ok.factorialBound l)).centerInvariant (submoduleMembership_22.1 hφ) (by
      rintro (i | ⟨c, ⟨o, b⟩ | χ⟩ | j)
      · exact ⟨rfl, hasDerivAt_const _ _⟩
      · refine ⟨Eq.trans ?_ (ok.inlEqValueNonpos_2 c o b).symm, (hasDerivAtGtAdd τ _ _ (n0 c o) b).congr_deriv ?_⟩
        · simp only [y, Sum.elim_inr, Sum.elim_inl, z0]
        · rw [z0]; exact ((t.2.2 c).1 (o, b)).symm
      · exact addEqHasDerivAt _ _
      · exact addEqHasDerivAt _ _)
  have V : ∀ j, Pa y 1 fun s => D.rangeIdentity_3 δ j + s * φ j := fun j => Pa.existsArithmeticAbelianHeights ⟨.inr (.inr j), fun _ => rfl⟩
  obtain ⟨ψ, hψ⟩ : ∃ ψ : expSym M D.T → X → ℂ, ∀ c χ,
    ψ c χ = φ (c, χ) - ∑ o, D.e χ o * hasDerivAtGtEval M (rankLeMinpoly D.T) (c.1 o) (valueNonpos D.T o) (valueNonpos Δ o) := ⟨_, fun _ _ => rfl⟩
  have a : ∀ c χ, ψ c χ = ψ D.c₀ χ := fun c χ => by
    choose h a1 a2 using fun o => ok.supportMemIdeal t (fun i => coeffEqSupport _ (hκ ⟨i, rfl⟩)) (fun p => coeffEqSupport _ (hκ' ⟨p, rfl⟩)) o (D.c₀.1 o) (c.1 o)
      (z := fun s => valueNonpos D.T o + s • valueNonpos Δ o) fun e => ⟨.inr (.inl (D.c₀, .inl (o, e))), fun _ => rfl⟩
    have k1Impl := K ((((Pa.starIdentity (Y := N)).mul ((V (c, χ)).intermediateFieldGt (V (D.c₀, χ)))).mono (show _ ≤ 9 * N by omega)).intermediateFieldGt
      ((Pa.mprInProof Finset.univ fun o => (Pa.isIntegralIff ((ok.e χ).2 o)).mul
        ((Pa.existsArithmeticAbelianHeights (y := y) ⟨.inr (.inl (c, .inl (o, D.c₀.1 o))), fun _ => rfl⟩).mul (a1 o))).mono
        (by rw [Finset.card_univ]; omega))) (by omega)
      (h' := fun s => 2 ^ N * (D.rangeIdentity_3 δ (c, χ) + s * φ (c, χ) - (D.rangeIdentity_3 δ (D.c₀, χ) + s * φ (D.c₀, χ)) - ∑ o, D.e χ o *
        (MatrixPosDefCondition M (rankLeMinpoly D.T) (c.1 o) (valueNonpos D.T o) (valueNonpos Δ o) s - MatrixPosDefCondition M (rankLeMinpoly D.T) (D.c₀.1 o) (valueNonpos D.T o) (valueNonpos Δ o) s)))
      ((eventually_all.2 fun o => (valueNeZero_13 τ _ (valueNonpos Δ o) (ok.valueNonposIff D.c₀ o)).and (valueNeZero_13 τ _ (valueNonpos Δ o) (ok.valueNonposIff c o))).mono
        fun s hs => by
          beta_reduce
          rw [mul_sub _ _ (Finset.sum _ _), Finset.mul_sum]
          refine congrArg _ (Finset.sum_congr rfl fun o _ => ?_)
          rw [a2 o s (hs o).1, ← addEqSub_2 τ _ _ (hs o).1 (hs o).2, inv_div]
          simp only [y, Sum.elim_inr, Sum.elim_inl]
          ring)
      (by simp only [(t.2.2 _).2, pImpl, zero_mul, add_zero, ← Finset.sum_sub_distrib, ← mul_sub, add_sub_add_right_eq_sub,
        sub_self, mul_zero, Finset.sum_const_zero])
      ((((addEqHasDerivAt _ _).2.fun_sub (addEqHasDerivAt _ _).2).fun_sub (HasDerivAt.fun_sum fun o _ =>
        ((hasDerivAtInProof_2 τ _ _ (n0 c o)).fun_sub (hasDerivAtInProof_2 τ _ _ (n0 D.c₀ o))).const_mul _)).const_mul _)
    have k2Impl := (mul_eq_zero.1 k1Impl).resolve_left (pow_ne_zero _ two_ne_zero)
    simp only [z0, mul_sub, Finset.sum_sub_distrib] at k2Impl
    rw [hψ, hψ]
    linear_combination k2Impl
  obtain ⟨n, m, b, n1, n2Impl, toNNRealSubmodule⟩ := ok.cons
  have matrixInProof_8 : m.card ≤ N := m.card_le_univ.trans ((Fintype.card_le_of_injective _ (Option.some_injective _)).trans isAdicCompleteSpan)
  have lin : ∀ χ (u : Ox r → ℂ), n * ∑ o, D.e χ o * u o = ∑ μ ∈ m, D.e χ (some μ) * ∑ o, D.e (b μ) o * u o := fun χ u => by
    simp only [Finset.mul_sum, ← mul_assoc, ← Int.cast_mul, toNNRealSubmodule, Int.cast_sum, Finset.sum_mul]
    exact Finset.sum_comm
  have c : ∀ χ, n * ψ D.c₀ χ = ∑ μ ∈ m, D.e χ (some μ) * ψ D.c₀ (b μ) := fun χ => by
    have k1Impl := K ((((Pa.isIntegralIff n2Impl).mul (V (D.c₀, χ))).mono (show _ ≤ 9 * N by omega)).intermediateFieldGt
      ((Pa.mprInProof m fun μ => (Pa.isIntegralIff ((ok.e χ).2 (some μ))).mul (V (D.c₀, b μ))).mono (by omega))) (by omega) .rfl
      (by simp only [(t.2.2 _).2, zero_mul, add_zero, lin, sub_self])
      (((addEqHasDerivAt _ _).2.const_mul _).fun_sub (HasDerivAt.fun_sum fun μ _ => (addEqHasDerivAt _ _).2.const_mul _))
    simp only [hψ, mul_sub, Finset.sum_sub_distrib, lin, sub_eq_zero.1 k1Impl]
  have nn : (n : ℂ) ≠ 0 := Int.cast_ne_zero.2 n1
  obtain ⟨S, s1, s2⟩ := isSymmIdentity (fun o : Ox r => o.elim 0 fun μ =>
    if μ ∈ m then ψ D.c₀ (b μ) / n / (2 * Real.pi * I) / 2 else 0) rfl
  refine ⟨S, s1, fun c' χ => ?_⟩
  have e1 : ∑ o, D.e χ o * (2 * Real.pi * I * (2 * atTopElim S o)) = ψ c' χ := by
    rw [a, Fintype.sum_option, ← mul_div_cancel_left₀ (ψ D.c₀ χ) nn, c, Finset.sum_div]
    simp only [s2, Option.elim, mul_zero, zero_add, mul_ite, Finset.sum_ite_mem, Finset.univ_inter,
      mul_div_cancel₀ _ (two_ne_zero' ℂ), mul_div_cancel₀ _ two_pi_I_ne_zero, mul_div_assoc]
  have e2 : (D.adjugateEqDet δ φ c' χ : ℂ) = φ (c', χ) - ∑ o, D.e χ o *
      (hasDerivAtGtEval M (rankLeMinpoly D.T) (c'.1 o) (valueNonpos D.T o) (valueNonpos Δ o) - hasDerivAtGtEval M (rankLeMinpoly D.T) (D.c₀.1 none) 0 (valueNonpos Δ o)) := by
    refine congrArg ((φ (c', χ) : ℂ) - ·) ((map_sum (algebraMap k ℂ) _ _).trans (Finset.sum_congr rfl fun o _ => ?_))
    rw [map_mul, map_intCast, (ok.jt _ _ (valueNonpos Δ o) (ok.valueNonposIff c' o)).2, ← funext (ok.subringIdentityEqInr t o), ← funext (ok.inlEqValueNonpos_2 c' o),
      ← ok.mvPolynomialIdentity_254, ← MvPolynomial.aeval_algebraMap_apply]
    rfl
  simp only [e2, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, e1, hψ]
  ring

end MixedSiegelBounds.ThetaHeightBounds
