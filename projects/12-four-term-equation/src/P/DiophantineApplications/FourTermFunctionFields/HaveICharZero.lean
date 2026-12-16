import P.DiophantineApplications.FourTermFunctionFields.ArithmeticCondition2
import P.DiophantineApplications.FourTermFunctionFields.TendstoGtAtTop
import P.DiophantineApplications.WronskianRatioBounds.InjectiveGt

noncomputable section
namespace Arithmetic.FourTermFunctionFields
open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs Arithmetic.LevelSeven

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {v w : Valuation F Γ}
theorem levelSevenUnion : (subringIdentityPderivDivisibility D u).Finite := (levelSeven_2 u).union
  (((Set.finite_range fun q : Fin 4 × Fin 4 => subringIdentity D (u q.1 / u q.2)).union
    (Set.toFinite {pderivDivisibility D u ^ 4, (∏ i, u i) ^ 3})).subset (by
      rintro g (⟨i, j, rfl⟩ | h)
      exacts [Or.inl ⟨(i, j), rfl⟩, Or.inr h]))
theorem placeIsEquivEq (e : v.IsEquiv w) {i : Fin 4} (h : v (u i) = maxCoordinateValuation v u) : w (u i) = maxCoordinateValuation w u :=
  maxIdentity_3.2 fun j => (e _ _).1 (maxIdentity_3.1 h j)
theorem valuationIdentityIdentity_116 (hu : ∀ i, u i ≠ 0) (hvImpl : PlaceImpl K v) (hw : PlaceImpl K w) (e : v.IsEquiv w) {s t : F} (hs : primrecSucc (v s) = 1)
    (ht : primrecSucc (w t) = 1) (i : Fin 4) : valuationIdentity v u i = valuationIdentity w u i := by
  have s0 : s ≠ 0 := fun z => by simp [z, primrecSuccEqZero] at hs
  have key : ∀ g, g ≠ 0 → v g ≤ 1 → primrecSucc (w g) = primrecSucc (v g) * primrecSucc (w s) := fun g g0Impl h => by
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le ((primrecSuccIff_2 hvImpl).1 h)
    have a : primrecSucc (v g) = primrecSucc (v (s ^ n)) := by rw [map_pow, primrecSuccIdentity_2 (valuationPos v s0).ne', hs, hn, mul_one]
    rw [le_antisymm ((e _ _).1 ((powBoundInProof_53 hvImpl g0Impl (pow_ne_zero n s0)).2 a.ge))
      ((e _ _).1 ((powBoundInProof_53 hvImpl (pow_ne_zero n s0) g0Impl).2 a.le)), map_pow, primrecSuccIdentity_2 (valuationPos w s0).ne', hn]
  have a := key t (fun z => by simp [z, primrecSuccEqZero] at ht) (e.le_one_iff_le_one.2 ((primrecSuccIff_2 hw).2 (by omega)))
  have b : primrecSucc (w s) = 1 := Int.eq_one_of_mul_eq_one_left
    ((primrecSuccIff_2 hw).1 (e.le_one_iff_le_one.1 ((primrecSuccIff_2 hvImpl).2 (by omega)))) (a.symm.trans ht)
  obtain ⟨k, hk⟩ := existsExistsMemEqSupUniv_2 v u
  rw [valuationIdentity, valuationIdentity, ← placeIsEquivEq e hk, ← hk, ← primrecSuccIdentity_5 (hu i) (hu k), ← primrecSuccIdentity_5 (hu i) (hu k), key _ (div_ne_zero (hu i) (hu k))
    (by rw [map_div₀, div_le_one₀ (valuationPos v (hu k))]; exact maxIdentity_3.1 hk i), b, mul_one]
theorem valuationIdentityIdentity_123 (σ : Equiv.Perm (Fin 4)) (i : Fin 4) : valuationIdentity v (u ∘ σ) i = valuationIdentity v u (σ i) := by
  rw [valuationIdentity, maxIdentityEq]; rfl
end

theorem haveICharZero_6 (existsEqNegOfNatSmul : PlaceMaxCondition_2) (valueNonpos : ArithmeticCondition_287) : PlaceMaxCondition_6 := by
  intro hG hQ hR hE hY K F _ _ _ _ _ D u s hD hC hA f
  haveI : CharZero F := (RingHom.charZero_iff (algebraMap K F).injective).1 inferInstance
  obtain ⟨v, hvImpl, j, hj⟩ : ∃ v : Valuation F Γ, PlaceImpl K v ∧ ∃ j, v (u 0) < v (u j) := by
    by_contra c
    choose k hk using fun j => hD.const (u j / u 0) fun v hvImpl => by
      rw [map_div₀, div_le_one₀ (valuationPos v (s.ne 0))]; exact le_of_not_gt fun z => c ⟨v, hvImpl, j, z⟩
    obtain ⟨i, j, h⟩ := s.atTopAlgebraMap
    exact h (by rw [← div_div_div_cancel_right₀ (s.ne 0), hk, hk, ← map_div₀, Derivation.map_algebraMap])
  have hk : ∀ i l, ∃ c : K, v (u i) = v (u l) → v (subringIdentity D (u i / u l) - algebraMap K F c) < 1 := fun i l => by
    by_cases a : v (u i) = v (u l)
    · have b : v (u i / u l) = 1 := by rw [map_div₀, a, div_self (valuationPos v (s.ne l)).ne']
      exact (TwoAdicEighthPowers.InvMemClassProdEqMulTheory.injectiveGt hC hvImpl (div_ne_zero (s.ne 0) (s.ne j))
        (by rwa [map_div₀, div_lt_one₀ (valuationPos v (s.ne j))]) (y := subringIdentity D (u i / u l))
        (by rw [subringIdentity, map_div₀, b, div_one]; exact hD.reg v hvImpl _ b.le)).imp fun _ z _ => z
    · exact ⟨0, fun z => (a z).elim⟩
  choose k hk using hk
  have fpImpl : ∀ σ : Equiv.Perm (Fin 4), PlacePrimrecSuccCondition K (u ∘ σ) fun _ e => e = 0 ∨ 7 ≤ e := fun σ w a b i => by
    rw [valuationIdentityIdentity_123]; exact f w a b _
  choose T₀ submoduleInProof_51 hT using fun σ : Equiv.Perm (Fin 4) => valueNonpos hE K F D _ (s.cardLeFactorial σ) hC (fpImpl σ) (k (σ 2) (σ 3))
  obtain ⟨B, T, specInProof_3, hSpec_5, b1Impl, b2Impl, t1, t2⟩ : ∃ (B : Set F) (T : (F → F) → (F → F) → Set F), B.Finite ∧
      (∀ δ q, (T δ q).Finite) ∧ (∀ σ : Equiv.Perm (Fin 4), subringIdentityPderivDivisibility D (u ∘ σ) ⊆ B) ∧ (∀ m, subalgebraInProof_6 ((k 1 3)⁻¹ • D) (algebraMapMemV m u) ∈ B) ∧
      (∀ δ q, tendstoGtAtTop_2 D u (k 1 3) (k 2 3) δ ⊆ T δ q) ∧ ∀ (σ : Equiv.Perm (Fin 4)) δ q, univImageUniv D δ q (u ∘ σ) ⊆ T δ q ∧
        univImageUniv_2 D δ (u ∘ σ) ⊆ T δ q ∧ T₀ σ ⊆ T δ q :=
    ⟨(⋃ σ : Equiv.Perm (Fin 4), subringIdentityPderivDivisibility D (u ∘ σ)) ∪ Set.range fun m => subalgebraInProof_6 ((k 1 3)⁻¹ • D) (algebraMapMemV m u),
      fun δ q => tendstoGtAtTop_2 D u (k 1 3) (k 2 3) δ ∪ ⋃ σ : Equiv.Perm (Fin 4), univImageUniv D δ q (u ∘ σ) ∪ (univImageUniv_2 D δ (u ∘ σ) ∪ T₀ σ),
      (Set.finite_iUnion fun _ => levelSevenUnion).union (Set.finite_range _), fun δ _ => (finiteIUnionFiniteToSet _ _ δ).union
        (Set.finite_iUnion fun σ => (univImage_7 _ _).union ((univImage_7 _ _).union (submoduleInProof_51 σ))),
      fun σ _ h => Or.inl (Set.mem_iUnion.2 ⟨σ, h⟩), fun m => Or.inr ⟨m, rfl⟩, fun _ _ _ h => Or.inl h,
      fun σ _ _ => ⟨fun _ h => Or.inr (Set.mem_iUnion.2 ⟨σ, Or.inl h⟩),
        fun _ h => Or.inr (Set.mem_iUnion.2 ⟨σ, Or.inr (Or.inl h)⟩),
        fun _ h => Or.inr (Set.mem_iUnion.2 ⟨σ, Or.inr (Or.inr h)⟩)⟩⟩
  obtain ⟨C, ⟨l, hl⟩, subringEqOne⟩ := hA B T specInProof_3 hSpec_5
  have b0Impl : ∀ σ : Equiv.Perm (Fin 4), LevelSeven.algebraMapIdentity (u ∘ σ) ⊆ B := fun σ _ h => b1Impl σ (Or.inl h)
  have ub : ∀ i, u i ∈ B := fun i => b0Impl 1 (Or.inl ⟨i, rfl⟩)
  obtain ⟨x0, d0, v', e', hv'⟩ := subringEqOne v hvImpl (by_contra fun c => hj.not_ge ((powBoundInProof_53 hvImpl (s.ne j) (s.ne 0)).2 (by
    rw [not_not.1 fun z => c ⟨_, ub 0, z⟩, not_not.1 fun z => c ⟨_, ub j, z⟩])))
  have e : v.IsEquiv v' := Valuation.isEquiv_iff_val_le_one.2 (e' _)
  have v0 : v' (u 0) < maxCoordinateValuation v' u := (unfoldLeSupLe _ _ _).lt_of_ne fun z => hj.not_ge (maxIdentity_3.1 (placeIsEquivEq e.symm z) j)
  have hk' : ∀ i l, v' (u i) = v' (u l) → v' (subringIdentity D (u i / u l) - algebraMap K F (k i l)) < 1 := fun i l a =>
    e.lt_one_iff_lt_one.1 (hk i l (le_antisymm ((e _ _).2 a.le) ((e _ _).2 a.ge)))
  have key : ∀ x d w, PlacePrimrecSuccCondition_2 (C.S x) (C.q x d) (T ((C.S x).δ d) (C.q x d)) d w → ∀ i, valuationIdentity w u i = 0 ∨ valuationIdentity w u i = 8 := by
    by_cases z : NonnegativeMaxNonnegativeCondition D (C.S C.root).finsuppStrictBound u
    · obtain ⟨i, hi⟩ := z
      obtain ⟨σ, hValueNonneg_29, hσ⟩ : ∃ σ : Equiv.Perm (Fin 4), σ 0 = 0 ∧
          LevelSeven.pairedWronskianRatio D (C.S C.root).finsuppStrictBound (u ∘ σ) < LevelSeven.maxWronskianRatio D (C.S C.root).finsuppStrictBound (u ∘ σ) :=
        ⟨Equiv.swap 1 i.succ, Equiv.swap_apply_of_ne_of_ne (by decide) i.succ_ne_zero.symm, hi.trans_eq (unfoldProdCongrEq _ _ _).symm⟩
      obtain ⟨L, Θ, h⟩ := hR K F D _ (s.cardLeFactorial σ) (fpImpl σ) B (b0Impl σ) (C.mono fun δ q => (t2 σ δ q).1) C.root hσ
      replace h : ∀ y, PrimrecSuccOneCondition (u ∘ σ) (C.S y) L Θ ∧ IsNeronIsProperCondition (u ∘ σ) (C.S y) L Θ := h
      have := (hT σ B T C L Θ (b1Impl σ) (fun δ q => (t2 σ δ q).2) h
        ⟨x0, d0, v', hv', by rwa [maxIdentityEq, Function.comp_apply, hValueNonneg_29], hk' _ _⟩).resolve_right fun c =>
          hY K F D _ (s.cardLeFactorial σ) (fpImpl σ) B (b1Impl σ) (C.mono fun δ q => (t2 σ δ q).2.1) L Θ fun x => ⟨(h x).1, c x⟩
      intro x d w hw i
      simpa only [valuationIdentityIdentity_123, Equiv.apply_symm_apply] using this x d w hw (σ.symm i)
    · have C1 : ∀ δ q, univImageUniv D δ q u ⊆ T δ q := fun δ q => (t2 1 δ q).1
      have bu : LevelSeven.algebraMapIdentity u ⊆ B := b0Impl 1
      obtain ⟨notBallCountable, L, hLNonneg, hPrimrecSuccEqZero_10, hL⟩ := existsEqNegOfNatSmul hG hQ K F D u s f B bu (C.mono C1) ⟨C.root, z⟩
      obtain ⟨x, mv⟩ := (C.mono C1).atTopAlgebraMap s bu
      obtain ⟨E, θ, η, t, h⟩ := logHeightLeMul s f (fun m => ⟨ub m, b2Impl m⟩) t1 hl ⟨⟨x, (C.differentiableOnGtFderiv s bu x).some⟩, mv⟩
        (fun e m a i => notBallCountable e.1 e.2 m i a) hLNonneg hPrimrecSuccEqZero_10 hL (e0 := ⟨x0, d0⟩) hv' v0 (hk' 1 3) (hk' 2 3)
      exact fun x d w hw => h.mulEqInr (e := ⟨x, d⟩) hw
  rintro w hw ⟨t, ht⟩ i
  by_cases c : ∃ g ∈ B, primrecSucc (w g) ≠ 0
  · obtain ⟨x, d, w', a, b⟩ := subringEqOne w hw c
    obtain ⟨t', ht'⟩ := b.2.1
    rw [valuationIdentityIdentity_116 s.ne hw b.1 (Valuation.isEquiv_iff_val_le_one.2 (a _)) ht ht']
    exact key x d w' b i
  · obtain ⟨n, hn⟩ := existsExistsMemEqSupUniv_2 w u
    left
    rw [valuationIdentity, ← hn, not_not.1 fun z => c ⟨_, ub i, z⟩, not_not.1 fun z => c ⟨_, ub n, z⟩, sub_self]

end Arithmetic.FourTermFunctionFields
