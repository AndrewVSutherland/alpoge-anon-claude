import P.TranscendenceValuations.SmoothHypersurfaceCharts.FieldsAtlasGermToFrameData

noncomputable section

open Matrix IntermediateField Set UniformBounds

namespace ProjectiveVarieties.K

namespace MinpolyIdentitySubDepCondition

theorem mLeLog {k E L α : Type} [Field k] [Field L] [Algebra k L] [Fintype α] (ζ ζ' : Derivation k L L) (φ : E → L) (η : α → E → E) (c c' : α → L)
    (h : ∀ x, ζ (φ x) = ∑ j, c j * φ (η j x)) (h' : ∀ x, ζ' (φ x) = ∑ j, c' j * φ (η j x)) (x : E) :
    ζ (ζ' (φ x)) - ζ' (ζ (φ x)) = ∑ i, ∑ j, c i * c' j * (φ (η i (η j x)) - φ (η j (η i x))) + ∑ l, (ζ (c' l) - ζ' (c l)) * φ (η l x) := by
  have e1 : ζ (ζ' (φ x)) = ∑ i, ∑ j, c i * c' j * φ (η i (η j x)) + ∑ l, ζ (c' l) * φ (η l x) := by
    rw [h' x, map_sum, Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Derivation.leibniz, h, smul_eq_mul, smul_eq_mul, Finset.mul_sum, mul_comm (φ _)]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  have e2 : ζ' (ζ (φ x)) = ∑ i, ∑ j, c i * c' j * φ (η j (η i x)) + ∑ l, ζ' (c l) * φ (η l x) := by
    rw [h x, map_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Derivation.leibniz, h', smul_eq_mul, smul_eq_mul, Finset.mul_sum, mul_comm (φ _)]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e1, e2]
  simp only [mul_sub, sub_mul, Finset.sum_sub_distrib]
  ring

theorem pderivIdentity_18 {k E α : Type} [Field k] [Field E] [Algebra k E] [Fintype α] (c : α → E) (D : α → Derivation k E E) (x : E) :
    (∑ a, c a • D a) x = ∑ a, c a * D a x := by
  have := map_sum (Derivation.coeFnAddMonoidHom (R := k) (A := E) (M := E)) (fun a => c a • D a) Finset.univ
  have h2 := congrFun this x
  rw [Finset.sum_apply] at h2
  exact h2

theorem sumLeExp_4 {L α : Type} [Field L] (v : AbsoluteValue L ℝ) (hvImpl : IsNonarchimedean v) (s : Finset α) (f g : α → L) (h : ∀ a, v (f a) ≤ 1)
    (h' : ∀ a, v (g a) ≤ 1) : v (∑ a ∈ s, f a * g a) ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine (hvImpl _ _).trans (max_le ?_ ih)
    rw [v.map_mul]
    exact mul_le_one₀ (h a) (v.nonneg _) (h' a)

theorem sumLeCard_21 {α M : Type} [Fintype α] [DecidableEq α] [AddCommMonoid M] (f : α → α → α → M) :
    ∑ J : Fin 3 → α, f (J 0) (J 1) (J 2) = ∑ a, ∑ b, ∑ c, f a b c := by
  let e : (Fin 3 → α) ≃ α × α × α := ⟨fun J => (J 0, J 1, J 2), fun q => ![q.1, q.2.1, q.2.2],
    fun J => by funext i; fin_cases i <;> rfl, fun q => rfl⟩
  rw [Fintype.sum_equiv e (fun J => f (J 0) (J 1) (J 2)) (fun q => f q.1 q.2.1 q.2.2) fun _ => rfl]
  simp only [Fintype.sum_prod_type]

theorem evalEqZero_6 (hT : ProjectiveVarietiesCondition_11) {E L : Type} [Field E] [CharZero E] [Field L] [IsAlgClosed L] (A : AbsoluteValueIsNonarchimedeanNatData E L) {s r : ℕ} (a : A.P → Matrix (Fin s) (Fin s) L)
    (c : A.P → Matrix (Fin r) (Fin r) L) (ε : ℝ) (hε : 0 < ε) (hb : DetCondition_3 A fun p => fromBlocks (a p) 0 0 (c p))
    (h1 : MatrixLinearIndependentCondition_2 A (fun p => fromBlocks (a p) 0 0 (c p)) (range .inl) 0) (h2 : MatrixLinearIndependentCondition_2 A (fun p => fromBlocks (a p) 0 0 (c p)) (range .inr) (-ε))
    (β : Fin r → Fin r → Fin s → E) (hβ : ∀ p i j t, A.v p (∑ t', a p t t' * ∑ i', ∑ j', c p i i' * c p j j' * A.e p (β i' j' t')) ≤ 1) (i j : Fin r) (t : Fin s) :
    β i j t = 0 := by
  by_contra hNeInProof
  let T : Fin s ⊕ Fin r → Fin s ⊕ Fin r → Fin s ⊕ Fin r → E := Sum.elim (fun t => Sum.elim (fun _ _ => 0) fun i => Sum.elim (fun _ => 0) fun j => β i j t) fun _ _ _ => 0
  have key := hT E L _ A _ hb Bool Sum.isLeft (fun l => cond l 0 (-ε)) 3 ![true, false, false] (fun J => T (J 0) (J 1) (J 2))
    (fun p x y hxy => by rcases x with x | x <;> rcases y with y | y <;> simp at hxy ⊢)
    (fun l => by
      cases l
      · rw [show {j : Fin s ⊕ Fin r | j.isLeft = false} = range .inr by ext x; rcases x with x | x <;> simp]
        exact h2
      · rw [show {j : Fin s ⊕ Fin r | j.isLeft = true} = range .inl by ext x; rcases x with x | x <;> simp]
        exact h1)
    (fun e => hNeInProof (congrFun e ![.inl t, .inr i, .inr j]))
    (fun I hI => by
      have : (I 0).isLeft = true ∧ (I 1).isLeft = false ∧ (I 2).isLeft = false := by
        revert hI
        rcases I 0 with x | x <;> rcases I 1 with y | y <;> rcases I 2 with w | w <;> simp [T]
      funext q
      fin_cases q
      exacts [this.1, this.2.1, this.2.2])
  have h0 : 0 ≤ aevalLeTotalDegree_2 A (fun p => fromBlocks (a p) 0 0 (c p)) fun J : Fin 3 → Fin s ⊕ Fin r => T (J 0) (J 1) (J 2) := by
    rw [aevalLeTotalDegree_2, ← finsum_neg_distrib]
    refine finsum_nonneg fun p => neg_nonneg.2 (Real.log_nonpos (Real.iSup_nonneg fun I => (A.v p).nonneg _) (Real.iSup_le (fun I => ?_) zero_le_one))
    simp only [arithmeticActionImpl, Fin.prod_univ_three, Function.comp_apply]
    rw [sumLeCard_21 fun x y w => fromBlocks (a p) 0 0 (c p) (I 0) x * fromBlocks (a p) 0 0 (c p) (I 1) y * fromBlocks (a p) 0 0 (c p) (I 2) w * A.e p (T x y w)]
    rcases I 0 with x | x <;> rcases I 1 with y | y <;> rcases I 2 with w | w <;> simp [T, Fintype.sum_sum_type]
    have := hβ p y w x
    simpa only [Finset.mul_sum, mul_assoc] using this
  simp only [Fin.sum_univ_three] at key
  have : (0 : ℝ) ≤ 0 + -ε + -ε := h0.trans key
  linarith

end MinpolyIdentitySubDepCondition

open MinpolyIdentitySubDepCondition in
theorem charZeroCharZeroOfInjectiveAlgebra_23 : SmoothHypersurfacesProjectiveData → MatrixUnivCondition_2 := by
  intro o k E _ _ _ _ n z D μ X hF hX hdegImpl hslImpl
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  obtain ⟨s, r, h, h', κ, κ', a, b, c, ε, i1Impl, i2Impl, hε, H, b1Impl, b2Impl, b3Impl, b4Impl, pointSubmoduleLePow, phiInProof⟩ := o.split E _ (Fin n) X.A (X.co z) hX X.F fun p =>
    ⟨fun x => by rw [X.emb]; exact (X.germ p).sub x, fun i j => ((X.germ p).keep i _ ((X.germ p).sub _)).1⟩
  obtain ⟨s0, tendstoGtAtTop⟩ := phiInProof hdegImpl hslImpl
  have hn : n = s + r := by simpa using Matrix.square_of_invertible h h' i1Impl i2Impl
  set φ := algebraMap E (AlgebraicClosure E) with hφ
  let η : Fin s ⊕ Fin r → Derivation k E E := fun γ => ∑ a, h' γ a • D a
  have hIsLeft_2 : ∀ γ a, η γ (z a) = h' γ a := fun γ a => by
    show (∑ a, h' γ a • D a) (z a) = _
    rw [pderivIdentity_18]; simp [hF.dual]
  have valueNeZero_15 : ∀ (δ : Derivation k E E) x, δ x = ∑ a, δ (z a) * D a x := fun δ x => by
    have := ((o.smoothHypersurfaces k E).1 (range z) x).1 (hF.tb.isAlgebraic_field.isAlgebraic x) (δ - ∑ a, δ (z a) • D a) (by
      rintro _ ⟨a, rfl⟩
      rw [Derivation.sub_apply, pderivIdentity_18]; simp [hF.dual])
    rwa [Derivation.sub_apply, pderivIdentity_18, sub_eq_zero] at this
  have expBound_6 : ∀ (δ : Derivation k E E) x, δ x = ∑ γ, (∑ a, δ (z a) * h a γ) * η γ x := fun δ x => by
    have e1 : ∀ γ, η γ x = (h' *ᵥ fun a => D a x) γ := fun γ => pderivIdentity_18 _ _ x
    have e2 : (fun a => δ (z a)) ⬝ᵥ (fun a => D a x) = ((fun a => δ (z a)) ᵥ* h) ⬝ᵥ (h' *ᵥ fun a => D a x) := by
      rw [← dotProduct_mulVec, mulVec_mulVec, i1Impl, one_mulVec]
    simp only [e1]
    exact (valueNeZero_15 δ x).trans e2
  have hPowEqLeDivIff_2 : ∀ γ γ', ∑ a, η γ (z a) * h a γ' = if γ = γ' then 1 else 0 := fun γ γ' => by
    simp only [hIsLeft_2]
    rw [← mul_apply, i2Impl, one_apply]
  have submoduleInProof_71 : ∀ p m γ, ∑ a, X.ξ p m (φ (z a)) * φ (h a γ) = (κ p * fromBlocks (a p) (b p) 0 (c p)) m γ := fun p m γ => by
    rw [← (H p).1, X.emb, mul_apply]; rfl
  have expBound_7 : ∀ p m x, X.ξ p m (φ x) = ∑ γ, (κ p * fromBlocks (a p) (b p) 0 (c p)) m γ * φ (η γ x) := fun p m x => by
    obtain ⟨u, i, D', t, -, -, -, f, -⟩ := (X.germ p).frame
    simp only [← submoduleInProof_71, hφ, f]
    rw [expBound_6 (D' m) x]
    simp only [map_sum, _root_.map_mul, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  have weierstrassPIdentity : ∀ p i x, ∑ m, κ' p (.inr i) m * X.ξ p m (φ x) = ∑ j, c p i j * φ (η (.inr j) x) := fun p i x => by
    have e1 : (κ' p *ᵥ ((κ p * fromBlocks (a p) (b p) 0 (c p)) *ᵥ fun γ => φ (η γ x))) (.inr i) = ∑ j, c p i j * φ (η (.inr j) x) := by
      rw [mulVec_mulVec, ← Matrix.mul_assoc, (H p).2.2.1, Matrix.one_mul]
      simp [mulVec, dotProduct, Fintype.sum_sum_type]
    simp only [expBound_7]
    exact e1
  have hβ := evalEqZero_6 o.tensor X.A (fun p => (a p)⁻¹ᵀ) c ε hε b3Impl b4Impl pointSubmoduleLePow (fun i j t => ∑ a, ⁅η (.inr i), η (.inr j)⁆ (z a) * h a (.inl t)) (fun p i j t => by
    let ζ : Fin r → Derivation k (AlgebraicClosure E) (AlgebraicClosure E) := fun i => ∑ m, κ' p (.inr i) m • X.ξ p m
    have z1Impl : ∀ i y, ζ i y = ∑ m, κ' p (.inr i) m * X.ξ p m y := fun i y => pderivIdentity_18 _ _ y
    let w : Fin n → AlgebraicClosure E := fun m => ζ i (κ' p (.inr j) m) - ζ j (κ' p (.inr i) m)
    have finsuppStrictBound : ∀ i j m, X.A.v p (ζ i (κ' p (.inr j) m)) ≤ 1 := fun i j m => by
      rw [z1Impl]
      exact sumLeExp_4 _ (X.A.sumLeMul p) _ _ _ (fun m' => ((H p).2.2.2 m' _).2.1) fun m' =>
        ((X.germ p).keep m' _ ((H p).2.2.2 m _).2.2.2).2 ((H p).2.2.2 m _).2.1
    have w1Impl : ∀ m, X.A.v p (w m) ≤ 1 := fun m => by
      simp only [w, sub_eq_add_neg]
      exact (X.A.sumLeMul p _ _).trans (max_le (finsuppStrictBound _ _ _) (((X.A.v p).map_neg _).trans_le (finsuppStrictBound _ _ _)))
    have q1Impl : ∀ x, ∑ i', ∑ j', c p i i' * c p j j' * φ (⁅η (.inr i'), η (.inr j')⁆ x) + ∑ l, (ζ i (c p j l) - ζ j (c p i l)) * φ (η (.inr l) x) =
        ∑ m, w m * X.ξ p m (φ x) := fun x => by
      have e1 := mLeLog (ζ i) (ζ j) φ (fun l => η (.inr l)) (c p i) (c p j) (fun x => (z1Impl i _).trans (weierstrassPIdentity p i x)) (fun x => (z1Impl j _).trans (weierstrassPIdentity p j x)) x
      have e2 := mLeLog (ζ i) (ζ j) id (fun m => X.ξ p m) (κ' p (.inr i)) (κ' p (.inr j)) (z1Impl i) (z1Impl j) (φ x)
      have e3Impl : ∀ m m', X.ξ p m (X.ξ p m' (φ x)) - X.ξ p m' (X.ξ p m (φ x)) = 0 := fun m m' => sub_eq_zero.2 ((X.germ p).comm m m' _)
      simp only [id, e3Impl, mul_zero, Finset.sum_const_zero, zero_add] at e2
      simp only [Derivation.commutator_apply, map_sub]
      exact e1.symm.trans e2
    have q2Impl : ∀ t', ∑ i', ∑ j', c p i i' * c p j j' * φ (∑ a, ⁅η (.inr i'), η (.inr j')⁆ (z a) * h a (.inl t')) =
        (((w ᵥ* κ p) ∘ Sum.inl) ᵥ* a p) t' := fun t' => by
      have e1 : ∑ a, (∑ m, w m * X.ξ p m (φ (z a))) * φ (h a (.inl t')) = (w ᵥ* (κ p * fromBlocks (a p) (b p) 0 (c p))) (.inl t') := by
        simp only [vecMul, dotProduct, ← submoduleInProof_71, Finset.sum_mul, Finset.mul_sum, mul_assoc]
        exact Finset.sum_comm
      have e2 : ∑ a, (∑ l, (ζ i (c p j l) - ζ j (c p i l)) * φ (η (.inr l) (z a))) * φ (h a (.inl t')) = 0 := by
        simp only [Finset.sum_mul, mul_assoc]
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun l _ => ?_
        simp only [← Finset.mul_sum, ← _root_.map_mul, ← map_sum, hPowEqLeDivIff_2]
        simp
      simp only [← q1Impl, add_mul, Finset.sum_add_distrib, e2, add_zero] at e1
      rw [← vecMul_vecMul, vecMul_fromBlocks, Sum.elim_inl, vecMul_zero, add_zero] at e1
      rw [← e1]
      simp only [map_sum, _root_.map_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
      rw [Finset.sum_comm (γ := Fin n)]
      refine Finset.sum_congr rfl fun i' _ => ?_
      exact Finset.sum_comm
    simp only [X.emb, ← hφ, q2Impl]
    have q3Impl : ∑ t', (a p)⁻¹ᵀ t t' * (((w ᵥ* κ p) ∘ Sum.inl) ᵥ* a p) t' = (((w ᵥ* κ p) ∘ Sum.inl) ᵥ* (a p * (a p)⁻¹)) t := by
      rw [← vecMul_vecMul]
      exact Finset.sum_congr rfl fun t' _ => mul_comm _ _
    have q4Impl : IsUnit (a p).det := by
      have := b3Impl.1 p
      rw [det_fromBlocks_zero₂₁, det_transpose] at this
      exact isUnit_nonsing_inv_det_iff.1 (isUnit_iff_ne_zero.2 (left_ne_zero_of_mul this))
    rw [q3Impl, mul_nonsing_inv _ q4Impl, vecMul_one]
    exact sumLeExp_4 _ (X.A.sumLeMul p) Finset.univ w (fun m => κ p m (.inl t)) w1Impl fun m => ((H p).2.2.2 m _).1)
  refine ⟨r, fun i => η (.inr i), c, ε, tendstoGtAtTop, by omega, hε, ?_, b1Impl, b2Impl, fun p i => ⟨κ' p (.inr i), fun m =>
    ⟨((H p).2.2.2 m _).2.2.2, ((H p).2.2.2 m _).2.1⟩, weierstrassPIdentity p i⟩, fun i j => ⟨fun l => ∑ a, ⁅η (.inr i), η (.inr j)⁆ (z a) * h a (.inr l), fun x => ?_⟩⟩
  · refine Fintype.linearIndependent_iff.2 fun g hg i => ?_
    have e1 : ∑ a, (∑ j, g j • η (.inr j)) (z a) * h a (.inr i) = g i := by
      simp only [pderivIdentity_18 g, Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, hPowEqLeDivIff_2]
      simp
    rw [← e1, hg]; simp
  · rw [← Derivation.commutator_apply, expBound_6 _ x, Fintype.sum_sum_type]
    simp only [hβ, zero_mul, Finset.sum_const_zero, zero_add]

end ProjectiveVarieties.K
