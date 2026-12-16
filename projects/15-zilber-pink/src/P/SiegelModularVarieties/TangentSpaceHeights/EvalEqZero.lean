import P.SiegelModularVarieties.TangentSpaceHeights.ArtinLSeries

set_option autoImplicit false
noncomputable section
namespace MixedSiegelBounds.ThetaHeightBounds.SzProdZpowTheory
open Matrix Complex SiegelModularVarieties OptimalSubvarieties Filter Topology
open MvPolynomial (aeval X rename)
open SiegelOptimalBounds (ContainsSpecialLinearImpl iteratedTower Le)
open SiegelModularVarieties.IntegralClosureBounds (submoduleInProof_10)
open OptimalSubvarieties.ThetaGaloisOrbits (snocLast PrimrecConstCondition tendstoGtAtTop_2 derivLogDeriv)
open OptimalSubvarieties.ThetaGaloisOrbits.AffineHeightSubfieldCondition
open MixedSiegelBounds.H (comapIdentity)

theorem differentiableOnGt_2 {γ γ' ν ν' : Type} [Fintype ν] [Fintype ν'] {Y Y' : ℕ} {κ : γ → ℂ} {κ' : γ' → ℂ} {x v : ν' → ℂ}
    (h : MetricBallCondition Y' κ' x v) (l : Y ≤ Y') (hκ : ∀ i, ∃ j, κ' j = κ i) (e : ν → ν') : MetricBallCondition Y κ (x ∘ e) (v ∘ e) := by
  obtain ⟨y, a1, a2, a3, a4Impl⟩ := h
  choose b hb using hκ
  have k : ∀ w : ν' → ℂ, Sum.elim κ' w ∘ Sum.map b e = Sum.elim κ (w ∘ e) := fun w => by
    rw [Sum.elim_comp_map, show κ' ∘ b = κ from funext hb]
  refine ⟨fun s => y s ∘ e, analyticAt_pi_iff.2 fun i => analyticAt_pi_iff.1 a1 (e i), congrArg (· ∘ e) a2,
    hasDerivAt_pi.2 fun i => hasDerivAt_pi.1 a3 (e i), fun f s h0 => ?_⟩
  simpa only [MvPolynomial.aeval_rename, k] using
    a4Impl _ (submoduleRename (s.mono l) (Sum.map b e)) (by rwa [MvPolynomial.aeval_rename, k])

variable {ι κ : Type} [Fintype ι] {Y : ℕ}
theorem comapIdentityMemSubmodule {k : snocLast} {z v : ι → k} (h : v ∈ submoduleInProof_186 Y z) : comapIdentity v ∈ submoduleInProof_186 Y (comapIdentity z) := fun f s h0 =>
  (aevalIdentity_96 (algebraMap k ℂ) f).2.symm.trans ((congrArg _ (h f s ((algebraMap k ℂ).injective
    ((aevalIdentity_96 (v := v) (algebraMap k ℂ) f).1.trans (h0.trans (map_zero _).symm))))).trans (map_zero _))

variable {z v : ι → ℂ}
theorem powBoundInProof_688 {j : ι} (h : z j ≠ 0) (a : ℕ) : natDegreeBound z v (X j ^ a) = z j ^ a * (a * ((z j)⁻¹ * v j)) := by
  induction a with
  | zero => simpa using polynomialIdentity_13 (z := z) (v := v) 1
  | succ a ih =>
    rw [pow_succ, mulEqEval, ih, polynomialEqZero, map_pow, MvPolynomial.aeval_X]
    push_cast; field_simp; ring
theorem prodEqSum_45 (s : Finset κ) {m : κ → ι} (h : ∀ i, z (m i) ≠ 0) (a : κ → ℕ) :
    natDegreeBound z v (∏ i ∈ s, X (m i) ^ a i) = (∏ i ∈ s, z (m i) ^ a i) * ∑ i ∈ s, a i * ((z (m i))⁻¹ * v (m i)) := by
  induction s using Finset.cons_induction with
  | empty => simpa using polynomialIdentity_13 (z := z) (v := v) 1
  | cons i s hi ih =>
    simp only [Finset.prod_cons, Finset.sum_cons, mulEqEval, ih, powBoundInProof_688 (h i), map_pow, map_prod, MvPolynomial.aeval_X]
    ring
omit [Fintype ι] in
theorem submoduleMonomial (s : Finset κ) (m : κ → ι) (a : κ → ℕ) : submoduleInProof_10 (∏ i ∈ s, X (m i) ^ a i) (∑ i ∈ s, a i) 1 := by
  induction s using Finset.cons_induction with
  | empty => exact submoduleInProof_10.ackMembership
  | cons i s hi ih =>
    rw [Finset.prod_cons, Finset.sum_cons]
    exact (((submoduleInProof_10.X _).pow _).mul ih).mono (by simp) (by simp)

theorem powEqHasAntidiagonal [Fintype κ] (h : v ∈ submoduleInProof_186 Y z) (m : κ → ι) (n : κ → ℤ) {N : ℕ} (hn : ∀ i, (n i).natAbs ≤ N)
    (l : Fintype.card κ * N + 1 ≤ Y) (h0 : ∀ i, z (m i) ≠ 0) (e : ∏ i, z (m i) ^ n i = 1) :
    ∑ i, n i * ((z (m i))⁻¹ * v (m i)) = 0 := by
  have p : ∀ a : κ → ℕ, (∀ i, a i ≤ N) → submoduleInProof_10 (∏ i, X (m i) ^ a i) Y 1 := fun a ha => (submoduleMonomial _ m a).mono
    ((Finset.sum_le_card_nsmul _ _ _ fun i _ => ha i).trans (Nat.le_of_succ_le l)) le_rfl
  have q : ∏ i, z (m i) ^ (n i).toNat = ∏ i, z (m i) ^ (-n i).toNat := by
    rw [← one_mul (∏ i, z (m i) ^ (-n i).toNat), ← e, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => by
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (h0 i)]; congr 1; omega
  have := h _ (((p (fun i => (n i).toNat) fun i => by have := hn i; omega).intermediateFieldGt
    (p (fun i => (-n i).toNat) fun i => by have := hn i; omega)).mono le_rfl
      (one_add_one_eq_two.le.trans (le_self_pow₀ one_le_two (by omega))))
    (by simp only [map_sub, map_prod, map_pow, MvPolynomial.aeval_X, q, sub_self])
  rw [subEqEval_2, prodEqSum_45 _ h0, prodEqSum_45 _ h0, q, ← mul_sub, ← Finset.sum_sub_distrib] at this
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_)
    ((mul_eq_zero.1 this).resolve_left (Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (h0 i)))
  rw [← sub_mul]
  congr 1
  exact_mod_cast (Int.toNat_sub_toNat_neg (n i)).symm
theorem mulEqSum_20 [Fintype κ] (h : v ∈ submoduleInProof_186 Y z) (j : ι) (a : ℤ) (m : κ → ι) (n : κ → ℤ) {N : ℕ} (ha : a.natAbs ≤ N)
    (hn : ∀ i, (n i).natAbs ≤ N) (l : (Fintype.card κ + 1) * N + 1 ≤ Y) (hj : z j ≠ 0) (h0 : ∀ i, z (m i) ≠ 0)
    (e : z j ^ a = ∏ i, z (m i) ^ n i) : a * ((z j)⁻¹ * v j) = ∑ i, n i * ((z (m i))⁻¹ * v (m i)) := by
  have := powEqHasAntidiagonal h (fun o : Option κ => o.elim j m) (fun o => o.elim (-a) n) (N := N)
    (Option.forall.2 ⟨(Int.natAbs_neg a).le.trans ha, hn⟩) (by rwa [Fintype.card_option]) (Option.forall.2 ⟨hj, h0⟩) (by
      simp only [Fintype.prod_option, Option.elim, ← e, _root_.zpow_neg, inv_mul_cancel₀ (zpow_ne_zero a hj)])
  simp only [Fintype.sum_option, Option.elim, Int.cast_neg] at this
  linear_combination -this

theorem sumEqProd_6 {x : ℂ} (h : x ≠ 0) (s : Finset κ) (e : κ → ℤ) : x ^ ∑ i ∈ s, e i = ∏ i ∈ s, x ^ e i := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih => rw [Finset.prod_cons, Finset.sum_cons, zpow_add₀ h, ih]

variable {g r M : ℕ}
theorem addIdentity_794 {τ : Pt g} (h : τ ∈ pNeEval g) {c₀ c₁ : toLexInProof g M} {z : Fin g → ℂ} (w : Fin g → ℂ) (h0 : tendstoGtAtTop_2 M τ c₀ z ≠ 0)
    (h1 : tendstoGtAtTop_2 M τ c₁ z ≠ 0) (e : toLexInProof g M) :
    derivLogDeriv M τ c₀ z w e = tendstoGtAtTop_2 M τ e z / tendstoGtAtTop_2 M τ c₁ z * derivLogDeriv M τ c₀ z w c₁ + tendstoGtAtTop_2 M τ c₁ z / tendstoGtAtTop_2 M τ c₀ z * derivLogDeriv M τ c₁ z w e := by
  have k : ∀ c e : toLexInProof g M, tendstoGtAtTop_2 M τ c z ≠ 0 → derivLogDeriv M τ c z w e = (deriv (fun s : ℂ => tendstoGtAtTop_2 M τ e (z + s • w)) 0 * tendstoGtAtTop_2 M τ c z -
      tendstoGtAtTop_2 M τ e z * deriv (fun s : ℂ => tendstoGtAtTop_2 M τ c (z + s • w)) 0) / tendstoGtAtTop_2 M τ c z ^ 2 := fun c e hc => by
    have := ((differentiableGtAdd h e z w 0).hasDerivAt.fun_div (differentiableGtAdd h c z w 0).hasDerivAt (by rwa [zero_smul, add_zero])).deriv
    rwa [zero_smul, add_zero] at this
  rw [k _ _ h0, k _ _ h0, k _ _ h1]
  field_simp
  ring
theorem distBoundEqValueNonpos {Δ : Pt (g + r)} {S : Pt r} (h : Δ.IsSymm) (h0 : rankLeMinpoly Δ = 0) (hS : S.IsSymm) :
    (Δ + distBound_6 g S).IsSymm ∧ rankLeMinpoly (Δ + distBound_6 g S) = 0 ∧ ∀ o, valueNonpos (Δ + distBound_6 g S) o = valueNonpos Δ o ∧
      oneIdentity_25 (Δ + distBound_6 g S) o = oneIdentity_25 Δ o + atTopElim S o := by
  have a2 : zzImpl (Δ + distBound_6 g S) = zzImpl Δ := by ext i j; simp [zzImpl, distBound_6]
  have a3 : (Δ + distBound_6 g S).submatrix (Fin.natAdd g) (Fin.natAdd g) = Δ.submatrix (Fin.natAdd g) (Fin.natAdd g) + S := by
    ext i j; simp [distBound_6]
  refine ⟨h.add ((IsSymm.fromBlocks isSymm_zero transpose_zero hS).submatrix _), ?_, fun o => ⟨by rw [valueNonpos, a2, valueNonpos], ?_⟩⟩
  · rw [← h0]; ext i j; simp [rankLeMinpoly, distBound_6]
  · simp only [oneIdentity_25, a3, atTopElim, add_mulVec, dotProduct_add, add_div]

theorem evalEqZero_19 (idealQuotientXBound : MvPolynomialElimCondition_3) : SubringMvPolynomialCondition_4 := by
  classical
  intro g r M k _ 𝒳 α γ _ _ _ D N κ ok hκ X' Y hN st v hvImpl
  have hx : ∀ c j, comapIdentity D.x (c, j) = genIdentity c.1 D.e D.T j := ok.x
  obtain ⟨Δ, d1, d2, d3⟩ := ok.tan (comapIdentity v ∘ fun p => (D.c₀, .inl p)) (by
    have := differentiableOnGt_2 (κ := fun o : Option (toLexInProof g M) => o.elim (ThetaGaloisOrbits.mvPolynomialInProof_7 M) (matrixIdentity_3 M (D.c₀.1 none) (rankLeMinpoly D.T)))
      (idealQuotientXBound _ _ k X' Y κ D.x st v hvImpl) (hN.trans ((SiegelOptimalBounds.xBound 4 X').trans st.le)) (Option.forall.2
        ⟨(hκ ⟨.inr none, rfl⟩).imp fun j e => (congrArg Subtype.val e).trans ok.ζ,
          fun c => (hκ ⟨.inr (some (0, c)), rfl⟩).imp fun j e => (congrArg Subtype.val e).trans (ok.u c)⟩)
      fun p => (D.c₀, .inl p)
    rwa [show (comapIdentity D.x ∘ fun p => (D.c₀, .inl p)) = fun p => OptimalSubvarieties.co M D.T p / OptimalSubvarieties.co M D.T (p.1, D.c₀.1 p.1) from
      funext fun p => hx _ _] at this)
  have fderivEqAdd : comapIdentity v ∈ submoduleInProof_186 (iteratedTower 4 X') (comapIdentity D.x) := comapIdentityMemSubmodule (submoduleMembership_36 (submoduleMembership_22.1 hvImpl) Sum.inr)
  have matrixInProof_26 : ∀ (c : expSym M D.T) o, tendstoGtAtTop_2 M (rankLeMinpoly D.T) (c.1 o) (valueNonpos D.T o) ≠ 0 := fun c o =>
    left_ne_zero_of_mul (addIdentity_11 (M := M) ok.mem.1 o _ ▸ c.2 o)
  have x1 : ∀ (c : expSym M D.T) o b, comapIdentity D.x (c, .inl (o, b)) =
      tendstoGtAtTop_2 M (rankLeMinpoly D.T) b (valueNonpos D.T o) / tendstoGtAtTop_2 M (rankLeMinpoly D.T) (c.1 o) (valueNonpos D.T o) := fun c o b => by
    rw [hx, genIdentity, Sum.elim_inl, addIdentity_11 ok.mem.1, addIdentity_11 ok.mem.1, mul_div_mul_right _ _ (ThetaGaloisAction.valueNeZero _)]
  have x2Impl : ∀ (c : expSym M D.T) χ, comapIdentity D.x (c, .inr χ) = ∏ o, OptimalSubvarieties.co M D.T (o, c.1 o) ^ D.e χ o := fun c χ => hx c _
  have powBoundInProof_2 : ∀ (c : expSym M D.T) χ, comapIdentity D.x (c, .inr χ) ≠ 0 := fun c χ =>
    x2Impl c χ ▸ Finset.prod_ne_zero_iff.2 fun o _ => zpow_ne_zero _ (c.2 o)
  have inlInr_2 : 65536 ≤ N := ok.factorialBound
  have isAdicCompleteSpan : Fintype.card (Ox r) ≤ N := (Fintype.card_le_of_injective (β := α ⊕ CanonicalHeightsSubMembership g r M 𝒳)
    (fun o => .inr (.inl (o, true, none))) fun a b e => by simpa using e).trans ((Nat.le_add_left _ _).trans ok.card)
  have sz : (N + 2) * N + 1 ≤ iteratedTower 4 X' := (Le.add (Le.mul (Le.add (Le.subInProof_2 hN) Le.ackBound) (Le.subInProof_2 hN)) Le.ackBound : Le 4 X' _) st.factorialBound
  have sz' : ∀ a ≤ N + 1, (a + 1) * N + 1 ≤ iteratedTower 4 X' := fun a h =>
    (Nat.succ_le_succ (Nat.mul_le_mul_right N (Nat.succ_le_succ h))).trans sz
  obtain ⟨n, s, b, n0, n1, n2Impl⟩ := ok.cons
  obtain ⟨f, hf⟩ : ∃ f : expSym M D.T → 𝒳 → ℂ, ∀ c χ, f c χ = (comapIdentity D.x (c, .inr χ))⁻¹ * comapIdentity v (c, .inr χ) := ⟨_, fun _ _ => rfl⟩
  have A : ∀ c χ, f c χ = f D.c₀ χ + ∑ o, D.e χ o * (pImpl M D.T Δ (c.1 o) o 0 0 - pImpl M D.T Δ (D.c₀.1 o) o 0 0) := fun c χ => by
    have := mulEqSum_20 fderivEqAdd (c, .inr χ) 1 (fun o : Option (Ox r) => o.elim (D.c₀, .inr χ) fun o => (D.c₀, .inl (o, c.1 o)))
      (fun o => o.elim 1 (D.e χ)) (N := N) (le_trans (by norm_num) inlInr_2)
      (Option.forall.2 ⟨le_trans (by norm_num) inlInr_2, (ok.e χ).2⟩)
      (sz' _ (Fintype.card_option.le.trans (Nat.succ_le_succ isAdicCompleteSpan))) (powBoundInProof_2 c χ)
      (Option.forall.2 ⟨powBoundInProof_2 _ χ, fun o => (x1 _ o _).trans_ne (div_ne_zero (matrixInProof_26 c o) (matrixInProof_26 _ o))⟩) (by
        rw [Fintype.prod_option]
        simp only [Option.elim_none, Option.elim_some, zpow_one, x2Impl]
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun o _ => by rw [← mul_zpow, hx, genIdentity, Sum.elim_inl, mul_div_cancel₀ _ (D.c₀.2 o)])
    rw [Fintype.sum_option] at this
    simp only [Option.elim_none, Option.elim_some, Int.cast_one, one_mul, ← hf] at this
    refine this.trans (congrArg _ (Finset.sum_congr rfl fun o _ => congrArg _ ?_))
    have l := addEqSub_2 ok.mem.2 (valueNonpos D.T o) (valueNonpos Δ o) (s := 0) (c₁ := D.c₀.1 o) (e := c.1 o)
      (by rw [zero_smul, add_zero]; exact matrixInProof_26 _ o) (by rw [zero_smul, add_zero]; exact matrixInProof_26 c o)
    rw [zero_smul, add_zero] at l
    rw [x1, show comapIdentity v (D.c₀, .inl (o, c.1 o)) = _ from d3 (o, c.1 o), pImpl, pImpl, add_sub_add_right_eq_sub]
    exact l
  have B : ∀ χ, n * f D.c₀ χ = ∑ μ ∈ s, D.e χ (some μ) * f D.c₀ (b μ) := fun χ => by
    have := mulEqSum_20 fderivEqAdd (D.c₀, .inr χ) n (fun μ : s => (D.c₀, .inr (b μ))) (fun μ => D.e χ (some μ)) n1 (fun _ => (ok.e χ).2 _)
      (sz' _ ((Fintype.card_le_of_injective (β := Ox r) (fun μ : s => some μ.1)
        fun a b e => Subtype.ext (Option.some.inj e)).trans (isAdicCompleteSpan.trans N.le_succ))) (powBoundInProof_2 _ _) (fun _ => powBoundInProof_2 _ _) (by
        rw [Finset.prod_coe_sort s fun μ => comapIdentity D.x (D.c₀, .inr (b μ)) ^ D.e χ (some μ)]
        simp only [x2Impl, ← Finset.prod_zpow, ← _root_.zpow_mul]
        rw [Finset.prod_comm]
        refine Finset.prod_congr rfl fun o _ => ?_
        rw [mul_comm, n2Impl, sumEqProd_6 (D.c₀.2 o)]
        exact Finset.prod_congr rfl fun μ _ => by rw [mul_comm])
    simp only [← hf] at this
    exact this.trans (Finset.sum_coe_sort s fun μ => (D.e χ (some μ) : ℂ) * f D.c₀ (b μ))
  obtain ⟨φ, hφ⟩ : ∃ φ : 𝒳 → ℂ, ∀ χ, φ χ = f D.c₀ χ - ∑ o, D.e χ o * pImpl M D.T Δ (D.c₀.1 o) o 0 0 := ⟨_, fun _ => rfl⟩
  have C : ∀ χ, n * φ χ = ∑ μ ∈ s, D.e χ (some μ) * φ (b μ) := fun χ => by
    simp only [hφ, mul_sub, B, Finset.sum_sub_distrib, Finset.mul_sum, ← mul_assoc, ← Int.cast_mul, n2Impl, Int.cast_sum,
      Finset.sum_mul]
    rw [Finset.sum_comm]
  obtain ⟨S, s1, s2⟩ := isSymmIdentity (fun o : Ox r => o.elim 0 fun μ => if μ ∈ s then φ (b μ) / (n * (2 * Real.pi * I)) else 0) rfl
  have F : ∀ χ, ∑ o, D.e χ o * (2 * Real.pi * I * atTopElim S o) = φ χ := fun χ => by
    have n' : (n : ℂ) ≠ 0 := Int.cast_ne_zero.2 n0
    have := two_pi_I_ne_zero
    refine mul_left_cancel₀ n' ?_
    rw [C, Fintype.sum_option, s2, Option.elim_none, mul_zero, mul_zero, zero_add, Finset.mul_sum,
      ← Finset.sum_subset s.subset_univ fun μ _ h => by rw [s2, Option.elim_some, if_neg h]; ring]
    refine Finset.sum_congr rfl fun μ h => ?_
    rw [s2, Option.elim_some, if_pos h]
    generalize 2 * (Real.pi : ℂ) * I = p at this ⊢
    field_simp
  obtain ⟨e1, e2, e3Impl⟩ := distBoundEqValueNonpos d1 d2 s1
  refine ⟨_, e1, e2, fun c => ⟨fun ⟨o, p⟩ => ?_, fun χ => ?_⟩⟩
  · have := fderivEqAdd (X (c, .inl (o, p)) * X (D.c₀, .inl (o, c.1 o)) - X (D.c₀, .inl (o, p)))
      (subringInProof_5.mono (Y := 2) ((((submoduleInProof_10.X _).mul (submoduleInProof_10.X _)).intermediateFieldGt ((submoduleInProof_10.X _).mono one_le_two le_rfl)).mono le_rfl (by norm_num))
        (le_trans (by nlinarith) sz))
      (by simp only [map_sub, map_mul, MvPolynomial.aeval_X, x1, div_mul_div_cancel₀ (matrixInProof_26 c o), sub_self])
    rw [subEqEval_2, mulEqEval, polynomialEqZero, polynomialEqZero, polynomialEqZero, MvPolynomial.aeval_X, MvPolynomial.aeval_X, x1, x1,
      show comapIdentity v (D.c₀, .inl (o, c.1 o)) = _ from d3 (o, c.1 o), show comapIdentity v (D.c₀, .inl (o, p)) = _ from d3 (o, p)] at this
    rw [(e3Impl _).1]
    refine mul_left_cancel₀ (div_ne_zero (matrixInProof_26 c o) (matrixInProof_26 D.c₀ o)) ?_
    have q := addIdentity_794 (show rankLeMinpoly D.T ∈ pNeEval g from ok.mem.2) (valueNonpos Δ o) (matrixInProof_26 D.c₀ o) (matrixInProof_26 c o) p
    change _ * comapIdentity v (c, .inl (o, p)) = _
    dsimp only at this ⊢
    linear_combination this + q
  · have l : ∀ o, pImpl M D.T (Δ + distBound_6 g S) (c.1 o) o 0 0 = pImpl M D.T Δ (c.1 o) o 0 0 + 2 * Real.pi * I * atTopElim S o := fun o => by
      rw [pImpl, pImpl, (e3Impl o).1, (e3Impl o).2]; ring
    refine (hf c χ).symm.trans ?_
    simp only [A c χ, l, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, F, hφ]
    ring

end MixedSiegelBounds.ThetaHeightBounds.SzProdZpowTheory
