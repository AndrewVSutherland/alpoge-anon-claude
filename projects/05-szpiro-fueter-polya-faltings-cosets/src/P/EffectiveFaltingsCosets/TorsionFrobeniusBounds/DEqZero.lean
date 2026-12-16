module
public import P.EffectiveFaltingsCosets.TorsionFrobeniusBounds.MvPolynomialIsHomogeneousCondition6Mono
public import P.EffectiveFunctionFields.DivisorialForms.BoundedDegree

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.PointConditionCondition
open MvPolynomial Arithmetic.V.EffectiveForm

variable (S : UltrafilterTendstoTendstoCharZero)

private theorem aevalLeSupportCoeff {σ τ : Type} {a b : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded a P)
    (f : σ → MvPolynomial τ ℤ) (hf : ∀ i, Bounded b (f i)) : Bounded (a + a * b) (aeval f P) :=
  (boundedDegree_2 σ τ a b P P).2.2.2.2.2.2.2.2.2.2.2.1 hP f hf

private theorem boundedDegree {σ : Type} {a b : ℕ} {P : MvPolynomial σ ℤ} (hab : a ≤ b) (hP : Bounded a P) :
    Bounded b P :=
  (boundedDegree_2 σ σ a b P P).1 hab hP

private theorem boundedDegreeMvPolynomial {σ : Type} {b : ℕ} (hb : 1 ≤ b) (i : σ) : Bounded b (X i : MvPolynomial σ ℤ) :=
  boundedDegree hb ((boundedDegree_2 σ σ b b (X i) (X i)).2.2.1 i)

private theorem aevalIdentity_110 {σ τ B : Type} [CommRing B] (F : σ → MvPolynomial τ ℤ) (y : τ → B)
    (P : MvPolynomial σ ℤ) : aeval y (aeval F P) = aeval (fun i => aeval y (F i)) P := by
  rw [← AlgHom.comp_apply, comp_aeval]

theorem aevalIdentity_169 {R : Type} [CommRing R] [Algebra S.k R] {θ : S.k} {j : Fin S.G.n} {l : Fin (S.r + 1)}
    {q : MvPolynomial (Option (Fin (S.r + 1) ⊕ Fin (S.r + 1))) ℤ}
    (hq : aeval (fun o : Option (Fin (S.r + 1) ⊕ Fin (S.r + 1)) => o.elim (C θ) X) q = S.G.law j l)
    (u v : Fin (S.r + 1) → R) :
    aeval (Sum.elim u v) (S.G.law j l) = aeval (fun o => Option.elim o (algebraMap S.k R θ) (Sum.elim u v)) q := by
  rw [← hq]
  have h := congrArg (fun φ : MvPolynomial (Option (Fin (S.r + 1) ⊕ Fin (S.r + 1))) ℤ →ₐ[ℤ] R => φ q)
    (MvPolynomial.comp_aeval (R := ℤ) (fun o : Option (Fin (S.r + 1) ⊕ Fin (S.r + 1)) => o.elim (C θ) X)
      ((aeval (Sum.elim u v) : MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.k →ₐ[S.k] R).restrictScalars ℤ))
  simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply] at h
  rw [h]
  refine congrArg (fun f => aeval f q) (funext fun o => ?_)
  rcases o with _ | o <;> simp

theorem dEqZero_8 {g M : ℕ} {θ : S.k} (hS : S.GenCardCondition g θ) (hGLeM : g ≤ M) (hM : 1 ≤ M) {κ : Type}
    (c : κ → S.E) (A : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1) ⊕ κ) ℤ) (hA : ∀ l, Bounded M (A l))
    (j₀ j₁ j₂ : Fin S.G.n) (totalDegreeGt e isAdicCompleteIdeal v : Fin (S.r + 1) → S.E)
    (hcqImpl : ∀ i, isAdicCompleteIdeal i = aeval (Sum.elim e totalDegreeGt) (S.G.law j₀ i))
    (hvImpl : ∀ m, v m = aeval (Sum.elim (fun l' => aeval (Sum.elim e isAdicCompleteIdeal) (S.G.law j₁ l')) c) (A m))
    (W : Option (κ ⊕ (Fin (S.r + 1) ⊕ Fin (S.r + 1))) → S.E)
    (hW : ∀ p, W p = Option.elim p (algebraMap S.k S.E θ) (Sum.elim c (Sum.elim totalDegreeGt e))) :
    ∃ U : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1) ⊕ Option (κ ⊕ (Fin (S.r + 1) ⊕ Fin (S.r + 1)))) ℤ,
      (∀ l, Bounded (5 * M ^ 4) (U l)) ∧
      (∀ l, ∃ submoduleInProof_69 : MvPolynomial (Option (κ ⊕ (Fin (S.r + 1) ⊕ Fin (S.r + 1)))) ℤ, Bounded (5 * M ^ 4) submoduleInProof_69 ∧
        aeval W submoduleInProof_69 = aeval (Sum.elim e W) (U l)) ∧
      ∀ (R : Type) [CommRing R] [Algebra S.k R] [Algebra S.E R] [IsScalarTower S.k S.E R]
        (x : Fin (S.r + 1) → R) l,
        aeval (Sum.elim x fun p => algebraMap S.E R (W p)) (U l) =
          aeval (Sum.elim (fun m => aeval (Sum.elim (fun l' =>
            aeval (Sum.elim x fun i => algebraMap S.E R (isAdicCompleteIdeal i)) (S.G.law j₁ l')) fun i => algebraMap S.E R (c i))
              (A m)) fun m => algebraMap S.E R (v m)) (S.G.law j₂ l) := by
  classical
  obtain ⟨_, -, hL⟩ := hS
  choose q hq hqe using hL
  let elimInProof_6 : Option (κ ⊕ (Fin (S.r + 1) ⊕ Fin (S.r + 1))) →
      MvPolynomial (Fin (S.r + 1) ⊕ Option (κ ⊕ (Fin (S.r + 1) ⊕ Fin (S.r + 1)))) ℤ := fun p => X (Sum.inr p)
  let finiteIndexInProof_57 : Fin S.G.n → Fin (S.r + 1) →
      (Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1) ⊕ Option (κ ⊕ (Fin (S.r + 1) ⊕ Fin (S.r + 1)))) ℤ) →
      (Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1) ⊕ Option (κ ⊕ (Fin (S.r + 1) ⊕ Fin (S.r + 1)))) ℤ) →
      MvPolynomial (Fin (S.r + 1) ⊕ Option (κ ⊕ (Fin (S.r + 1) ⊕ Fin (S.r + 1)))) ℤ :=
    fun j l u w => aeval (fun o => Option.elim o (elimInProof_6 none) (Sum.elim u w)) (q j l)
  let toFunFinsupp : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1) ⊕ Option (κ ⊕ (Fin (S.r + 1) ⊕ Fin (S.r + 1)))) ℤ :=
    fun l => elimInProof_6 (some (Sum.inr (Sum.inr l)))
  let xU : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1) ⊕ Option (κ ⊕ (Fin (S.r + 1) ⊕ Fin (S.r + 1)))) ℤ :=
    fun l => elimInProof_6 (some (Sum.inr (Sum.inl l)))
  let mvPolynomialInProof_1046 : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1) ⊕ Option (κ ⊕ (Fin (S.r + 1) ⊕ Fin (S.r + 1)))) ℤ :=
    fun l => finiteIndexInProof_57 j₀ l toFunFinsupp xU
  let valueNeZero_26 : (Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1) ⊕ Option (κ ⊕ (Fin (S.r + 1) ⊕ Fin (S.r + 1)))) ℤ) →
      Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1) ⊕ Option (κ ⊕ (Fin (S.r + 1) ⊕ Fin (S.r + 1)))) ℤ :=
    fun u m => aeval (Sum.elim u fun i => elimInProof_6 (some (Sum.inl i))) (A m)
  let elimInr_9 := valueNeZero_26 fun l => finiteIndexInProof_57 j₁ l toFunFinsupp mvPolynomialInProof_1046
  let U : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1) ⊕ Option (κ ⊕ (Fin (S.r + 1) ⊕ Fin (S.r + 1)))) ℤ :=
    fun l => finiteIndexInProof_57 j₂ l (valueNeZero_26 fun l' => finiteIndexInProof_57 j₁ l' (fun i => X (Sum.inl i)) mvPolynomialInProof_1046) elimInr_9
  have hq' : ∀ j l, Bounded M (q j l) := fun j l => boundedDegree hGLeM (hq j l)
  have hPowEqMatrix : ∀ {b : ℕ}, 1 ≤ b → ∀ j l u w, (∀ i, Bounded b (u i)) → (∀ i, Bounded b (w i)) →
      Bounded (M + M * b) (finiteIndexInProof_57 j l u w) := by
    intro b hb j l u w hu hw
    refine aevalLeSupportCoeff (hq' j l) _ fun o => ?_
    rcases o with _ | (i | i)
    · exact boundedDegreeMvPolynomial hb _
    · exact hu i
    · exact hw i
  have haU : ∀ {b : ℕ}, 1 ≤ b → ∀ u, (∀ i, Bounded b (u i)) → ∀ m, Bounded (M + M * b) (valueNeZero_26 u m) := by
    intro b hb u hu m
    refine aevalLeSupportCoeff (hA m) _ fun o => ?_
    rcases o with i | i
    · exact hu i
    · exact boundedDegreeMvPolynomial hb _
  have hBoundedDegreeIdentity_25 : ∀ i, Bounded (M + M * 1) (mvPolynomialInProof_1046 i) := fun i =>
    hPowEqMatrix le_rfl j₀ i toFunFinsupp xU (fun _ => boundedDegreeMvPolynomial le_rfl _) fun _ => boundedDegreeMvPolynomial le_rfl _
  have hb1 : 1 ≤ M + M * 1 := by omega
  have h1 : ∀ i, Bounded (M + M * (M + M * 1)) (finiteIndexInProof_57 j₁ i toFunFinsupp mvPolynomialInProof_1046) := fun i =>
    hPowEqMatrix hb1 j₁ i toFunFinsupp mvPolynomialInProof_1046 (fun _ => boundedDegreeMvPolynomial hb1 _) hBoundedDegreeIdentity_25
  have h1Impl : ∀ i, Bounded (M + M * (M + M * 1)) (finiteIndexInProof_57 j₁ i (fun i => X (Sum.inl i)) mvPolynomialInProof_1046) := fun i =>
    hPowEqMatrix hb1 j₁ i _ mvPolynomialInProof_1046 (fun _ => boundedDegreeMvPolynomial hb1 _) hBoundedDegreeIdentity_25
  have hb2 : 1 ≤ M + M * (M + M * 1) := by omega
  have h2 : ∀ m, Bounded (M + M * (M + M * (M + M * 1))) (elimInr_9 m) := haU hb2 _ h1
  have h2' : ∀ m, Bounded (M + M * (M + M * (M + M * 1))) (valueNeZero_26 (fun l' => finiteIndexInProof_57 j₁ l' (fun i => X (Sum.inl i)) mvPolynomialInProof_1046) m) :=
    haU hb2 _ h1Impl
  have coeffInProof_53 : 1 ≤ M + M * (M + M * (M + M * 1)) := by omega
  have h3 : ∀ l, Bounded (M + M * (M + M * (M + M * (M + M * 1)))) (U l) := fun l => hPowEqMatrix coeffInProof_53 j₂ l _ _ h2' h2
  have hle : M + M * (M + M * (M + M * (M + M * 1))) ≤ 5 * M ^ 4 := by
    have h2 : M ≤ M ^ 2 := by nlinarith
    have h3 : M ^ 2 ≤ M ^ 3 := by nlinarith
    have h4 : M ^ 3 ≤ M ^ 4 := by nlinarith
    nlinarith
  refine ⟨U, fun l => boundedDegree hle (h3 l), fun l => ?_, fun R _ _ _ _ x l => ?_⟩
  · refine ⟨rename (Sum.elim (fun i => some (Sum.inr (Sum.inr i))) id) (U l),
      (boundedDegree_2 _ _ _ 0 (U l) (U l)).2.2.2.2.2.2.2.2.2.1 (boundedDegree hle (h3 l)) _, ?_⟩
    rw [aeval_rename]
    refine congrArg (fun f => aeval f (U l)) (funext fun s => ?_)
    rcases s with i | p
    · simp [hW]
    · rfl
  · set hMulIdentity_114 := (aeval (Sum.elim x fun p => algebraMap S.E R (W p)) :
      MvPolynomial (Fin (S.r + 1) ⊕ Option (κ ⊕ (Fin (S.r + 1) ⊕ Fin (S.r + 1)))) ℤ →ₐ[ℤ] R)
    have hθ : hMulIdentity_114 (elimInProof_6 none) = algebraMap S.k R θ := by
      simp [hMulIdentity_114, elimInProof_6, hW, IsScalarTower.algebraMap_apply S.k S.E R]
    have hF : ∀ j l u w,
        hMulIdentity_114 (finiteIndexInProof_57 j l u w) = aeval (Sum.elim (fun i => hMulIdentity_114 (u i)) fun i => hMulIdentity_114 (w i)) (S.G.law j l) := by
      intro j l u w
      rw [aevalIdentity_169 S (hqe j l)]
      change hMulIdentity_114 (aeval _ (q j l)) = _
      rw [aevalIdentity_110]
      refine congrArg (fun f => aeval f (q j l)) (funext fun o => ?_)
      rcases o with _ | (i | i)
      · exact hθ
      · rfl
      · rfl
    have haF : ∀ u m, hMulIdentity_114 (valueNeZero_26 u m) = aeval (Sum.elim (fun i => hMulIdentity_114 (u i)) fun i => algebraMap S.E R (c i)) (A m) := by
      intro u m
      change hMulIdentity_114 (aeval _ (A m)) = _
      rw [aevalIdentity_110]
      refine congrArg (fun f => aeval f (A m)) (funext fun o => ?_)
      rcases o with i | i
      · rfl
      · simp [hMulIdentity_114, elimInProof_6, hW]
    have hE : ∀ j l (u w : Fin (S.r + 1) → S.E), aeval (Sum.elim (fun i => algebraMap S.E R (u i))
        fun i => algebraMap S.E R (w i)) (S.G.law j l) = algebraMap S.E R (aeval (Sum.elim u w) (S.G.law j l)) := by
      intro j l u w
      rw [← aeval_algebraMap_apply]
      refine congrArg (fun f => aeval f (S.G.law j l)) (funext fun s => ?_)
      rcases s with i | i <;> rfl
    have hAlgebraMapIdentity_199 : ∀ i, hMulIdentity_114 (mvPolynomialInProof_1046 i) = algebraMap S.E R (isAdicCompleteIdeal i) := by
      intro i
      rw [hF, hcqImpl i, ← hE]
      refine congrArg (fun f => aeval f (S.G.law j₀ i)) (funext fun s => ?_)
      rcases s with i | i <;> simp [hMulIdentity_114, toFunFinsupp, xU, elimInProof_6, hW]
    have hv' : ∀ m, hMulIdentity_114 (elimInr_9 m) = algebraMap S.E R (v m) := by
      intro m
      rw [haF, hvImpl m, ← aeval_algebraMap_apply]
      refine congrArg (fun f => aeval f (A m)) (funext fun s => ?_)
      rcases s with i | i
      · simp only [Sum.elim_inl, Function.comp_apply]
        rw [hF, ← hE]
        refine congrArg (fun f => aeval f (S.G.law j₁ i)) (funext fun s => ?_)
        rcases s with i | i
        · simp [hMulIdentity_114, toFunFinsupp, elimInProof_6, hW]
        · exact hAlgebraMapIdentity_199 i
      · rfl
    change hMulIdentity_114 (finiteIndexInProof_57 j₂ l _ elimInr_9) = _
    rw [hF]
    refine congrArg (fun f => aeval f (S.G.law j₂ l)) (funext fun s => ?_)
    rcases s with m | m
    · simp only [Sum.elim_inl]
      rw [haF]
      refine congrArg (fun f => aeval f (A m)) (funext fun s => ?_)
      rcases s with i | i
      · simp only [Sum.elim_inl]
        rw [hF]
        refine congrArg (fun f => aeval f (S.G.law j₁ i)) (funext fun s => ?_)
        rcases s with i | i
        · simp [hMulIdentity_114]
        · exact hAlgebraMapIdentity_199 i
      · rfl
    · exact hv' m

end Corollaries.LogCotangent.PointConditionCondition
