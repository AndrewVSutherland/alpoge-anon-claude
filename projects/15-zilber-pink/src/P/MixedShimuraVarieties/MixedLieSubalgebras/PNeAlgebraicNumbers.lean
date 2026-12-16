import P.SiegelModularVarieties.UniformOptimalBounds.ForallMemImageSubfield

set_option autoImplicit false
noncomputable section
namespace MixedSiegelBounds.S
open SiegelModularVarieties.F SiegelOptimalBounds SiegelOptimalBounds.IntermediateFieldAdjoinCondition SiegelOptimalBounds.subalgebraInProof_13 SiegelOptimalBounds.SubmoduleCondition_4 MvPolynomial IntermediateField
open SiegelModularVarieties (IdealIndRenameBindData)

theorem pNeAlgebraicNumbers (f : subgroupRingAut) {A κ : Type} [Fintype κ] {X : Set A} {θ : A → κ → ℂ} {𝒯 : Finset (Finset κ)} {subMembershipSubalgebra : Set A → Prop}
    {sp : A → Set A} {EncArrTopEncData : Set A → ℕ → Prop} {ζ : ℂ} (hM : ModelInProof X θ 𝒯) (hS : Spec X θ subMembershipSubalgebra sp EncArrTopEncData ζ) (hζ : ζ ∈ AlgebraicNumbersImpl)
    {S : Set A} (h : subMembershipSubalgebra S) {w n : ℕ} (hw : dim X (isHomogeneousIdentity θ) S = w)
    (hn : ∀ (c₀ : κ) (j : Fin w → κ) (s : Fin w → ℂ),
      (totalDegreeEqAeval θ c₀ '' {τ ∈ S | θ τ c₀ ≠ 0 ∧ totalDegreeEqAeval θ c₀ τ ∘ j = s}).Countable → ∀ Q : Finset A,
      (∀ p ∈ Q, p ∈ S ∧ θ p c₀ ≠ 0 ∧ totalDegreeEqAeval θ c₀ p ∘ j = s) → (∀ p ∈ Q, ∀ q ∈ Q, IdealIndRenameBindData (θ p) (θ q) → p = q) → Q.card ≤ n)
    (c : Fin (w + 2) → κ) : ∃ P : MvPolynomial (Fin (w + 2)) ℂ, P ≠ 0 ∧ SubfieldWittVectorCondition AlgebraicNumbersImpl ((w + 1) * n + 1) P ∧
      ∀ τ ∈ S, eval (θ τ ∘ c) P = 0 := by
  classical
  have hac : IsAlgClosed AlgebraicNumbersImpl := (algebraicClosure.isAlgClosure ℚ ℂ).isAlgClosed
  have hK : Countable AlgebraicNumbersImpl := Cardinal.mk_le_aleph0_iff.1
    ((Algebra.IsAlgebraic.cardinalMk_le_max ℚ (algebraicClosure ℚ ℂ)).trans (max_le Cardinal.mk_le_aleph0 le_rfl))
  have hN := f.submoduleMatrix_13 A X (isHomogeneousIdentity θ) (f.coeffX_2 A κ X θ 𝒯 hM).1
  obtain ⟨mvPolynomialInProof_9, differentiableOnGtEval⟩ := hS.sub S h
  have cl := ((f.subgroupInProof_21 A κ X θ).1 S mvPolynomialInProof_9.1).2.1 _ differentiableOnGtEval
  have sub : S ⊆ X := by obtain ⟨T, -, e⟩ := cl; rw [e]; exact Set.sep_subset _ _
  have leCiSupBddAboveRangeLe : ∀ τ ∈ S, detLog X θ AlgebraicNumbersImpl τ ⊆ S := fun τ hτ y hy => by
    obtain ⟨T, hT, e⟩ := cl
    rw [e] at hτ ⊢
    exact ⟨hy.1, fun u hu => hy.2 u (hT hu) (hτ.2 u hu)⟩
  have p2 := fun τ hτ => ((f.binaryPolynomial A κ X θ 𝒯 hM).2 (hS.sub X hS.top).2 AlgebraicNumbersImpl hac τ (sub hτ)).2
  obtain ⟨p, hp, hl⟩ := (f.binaryPolynomial A κ X θ 𝒯 hM).1 S AlgebraicNumbersImpl mvPolynomialInProof_9 (Set.countable_coe_iff.1 hK)
  have alg : ∀ c₀ (j : Fin w → κ) s, AlgebraicIndependent AlgebraicNumbersImpl s → ∀ τ ∈ S, θ τ c₀ ≠ 0 → totalDegreeEqAeval θ c₀ τ ∘ j = s → ∀ a,
      totalDegreeEqAeval θ c₀ τ a ∈ algebraicClosure (EsImpl AlgebraicNumbersImpl 1 s) ℂ := fun c₀ j s hs τ hτ hc e a => by
    refine aMemAlgebraicClosure_2 (K := AlgebraicNumbersImpl) s
      (fun k hk => isAlgebraic_algebraMap (⟨k, kBound_6 s hk⟩ : EsImpl AlgebraicNumbersImpl 1 s)) (subfieldSubsetClosureMem _) hs _ fun hi => ?_
    have h1 := ((p2 τ hτ c₀ hc).2 _).2 ⟨Fin.cons a j, by rw [Fin.comp_cons, e]; exact hi⟩
    have h2 := hN.2.2.2.1 _ _ (leCiSupBddAboveRangeLe τ hτ)
    omega
  have deg : ∀ c₀ (j : Fin w → κ), θ p c₀ ≠ 0 → AlgebraicIndependent AlgebraicNumbersImpl (totalDegreeEqAeval θ c₀ p ∘ j) →
      IntermediateFieldFiniteDimensional (EsImpl AlgebraicNumbersImpl 1 (totalDegreeEqAeval θ c₀ p ∘ j)) n (θ p) := fun c₀ j hc hs => by
    have hE := countableInProof_8 (K := AlgebraicNumbersImpl) (ζ := 1) (totalDegreeEqAeval θ c₀ p ∘ j)
    obtain ⟨d, σ, s1, -, ⟨L, a1, a2, a3⟩, s2⟩ := (f.coeffX_4 _ hE).2.2 κ (θ p) (hM.ne p (sub hp)) fun c₁ a => by
      rw [← TorCondition.divDivDivCancelRightEq hc]
      exact mem_algebraicClosure_iff.1 (div_mem (alg c₀ j _ hs p hp hc rfl a) (alg c₀ j _ hs p hp hc rfl c₁))
    have z := fun i => s1 i ζ (kBound_6 _ hζ)
    choose q hq _ using fun i => hS.overSpec (σ i) (z i) p (sub hp)
    have inj : ∀ i i', IdealIndRenameBindData (θ (q i)) (θ (q i')) → i = i' := fun i i' e =>
      s2 i i' (mulSmulInvSmulSmul (hq i).2.2 (hq i').2.2 e)
    refine ⟨L, a1, a2.trans ?_, a3⟩
    have := hn c₀ j (totalDegreeEqAeval θ c₀ p ∘ j) ((Set.countable_pi (s := fun _ : κ =>
        ((algebraicClosure (EsImpl AlgebraicNumbersImpl 1 (totalDegreeEqAeval θ c₀ p ∘ j)) ℂ).toSubfield : Set ℂ))
        fun _ => Set.countable_coe_iff.1 (countableAlgebraicClosure _)).mono (by
          rintro _ ⟨τ, b, rfl⟩ a
          exact alg c₀ j _ hs τ b.1 b.2.1 b.2.2 a)) (Finset.univ.image q)
      (Finset.forall_mem_image.2 fun i _ => by
        obtain ⟨a, a0, e⟩ := (hq i).2.2
        have e' : ∀ c, θ (q i) c = a * σ i (θ p c) := fun c => by simpa using congrFun e c
        refine ⟨(((((f.subIff_5 A κ X θ 𝒯 subMembershipSubalgebra sp EncArrTopEncData ζ hM hS).2.2 (σ i) (z i)).2 p (q i) (hq i)).2 _
          fun y hy => s1 i y (kBound_6 _ hy)).2 S cl).1.1 hp, ?_, funext fun k => ?_⟩
        · rw [e']; exact mul_ne_zero a0 ((map_ne_zero _).2 hc)
        · have := s1 i _ (subfieldSubsetClosureMem (K := AlgebraicNumbersImpl) (ζ := 1) (totalDegreeEqAeval θ c₀ p ∘ j) k)
          simp only [Function.comp, totalDegreeEqAeval, map_div₀] at this ⊢
          rw [e', e', mul_div_mul_left _ _ a0, this])
      (Finset.forall_mem_image.2 fun i _ => Finset.forall_mem_image.2 fun i' _ e => congrArg q (inj i i' e))
    rwa [Finset.card_image_of_injective _ fun i i' e => inj i i' ⟨1, one_ne_zero, by rw [e, one_smul]⟩, Finset.card_univ,
      Fintype.card_fin] at this
  have : ∃ (k : ℕ) (P : MvPolynomial (Fin (w + 2)) AlgebraicNumbersImpl), P ≠ 0 ∧ k ≤ (w + 1) * n + 1 ∧
      P.IsHomogeneous k ∧ eval (θ p) (map (algebraMap AlgebraicNumbersImpl ℂ) (rename c P)) = 0 := by
    by_cases hc : θ p (c 0) = 0
    · exact ⟨1, MvPolynomial.X 0, X_ne_zero _, by omega, isHomogeneous_X _ _, by simpa using hc⟩
    obtain ⟨R, r1, r2, addBound⟩ := coeffNeBinaryPolynomial (A := AlgebraicNumbersImpl) (n := 1 * n) (totalDegreeEqAeval θ (c 0) p)
      (((p2 p hp _ hc).2 w).1 (hw.ge.trans (hN.2.2.2.1 _ _ hl))) (fun j hj a => by
        obtain ⟨L, a1, a2, a3⟩ := deg _ j hc hj
        exact generalPosition_7 (generalPosition_5 one_pos (one_pow 1) _ _ fun L' => ⟨fun x hx => L'.algebraMap_mem (algebraMap AlgebraicNumbersImpl _ ⟨x, hx⟩),
          fun i => L'.algebraMap_mem ⟨_, subset_adjoin _ _ ⟨i, rfl⟩⟩⟩) ⟨L, a1, a2, Set.singleton_subset_iff.2 (a3 _ a)⟩)
      (c ∘ Fin.succ)
    obtain ⟨P, p1, p3Impl, primrecGtPair⟩ := toRingHomEqAlgebraMap R r1
    refine ⟨_, P, p1, (r2.trans (by rw [one_mul])).trans (Nat.le_succ _), p3Impl, ?_⟩
    rw [← TorCondition.evalIff_17 (p3Impl.rename_isHomogeneous.map _) hc, eval_map, ← aeval_def, aeval_rename, ← addBound, ← primrecGtPair]
    congr 2
    funext i
    exact Fin.cases (div_self hc) (fun _ => rfl) i
  obtain ⟨k, P, p1, p3Impl, primrecGtPair, primrecGt⟩ := this
  refine ⟨map (algebraMap AlgebraicNumbersImpl ℂ) P, (map_ne_zero_iff _ (map_injective _ (algebraMap AlgebraicNumbersImpl ℂ).injective)).2 p1,
    ⟨⟨k, p3Impl, primrecGtPair.map _⟩, fun m => by rw [coeff_map]; exact (P.coeff m).2⟩, fun τ hτ => ?_⟩
  rw [← eval_rename, ← map_rename]
  exact (hl hτ).2 _ ⟨k, _, primrecGtPair.rename_isHomogeneous.map _, fun m => by rw [coeff_map]; exact Subtype.prop _, rfl⟩ primrecGt

end MixedSiegelBounds.S
