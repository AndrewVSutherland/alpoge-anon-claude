import P.TranscendenceValuations.DescentWindows.AevalRenameCardEqFintypeCard
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace EffectiveElimination.B
open MvPolynomial Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveLogDerivatives Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCondition Z
open Arithmetic.V (PointImpl)
open Fintype (card)
namespace Z
theorem algOfSize_11 {τ A : Type} [CommRing A] (t : τ → A) (i : τ) : AlgOfSize 2 t (t i) :=
  ⟨X none - X (some i), sub_ne_zero.2 (X_injective.ne (by simp)), boundedDegree_17 (mvPolynomialBound_3 _) (mvPolynomialBound_3 _), by simp⟩
theorem aevalIdentity_7 {τ A B : Type} [Finite τ] [CommRing A] [CommRing B] (f : A →+* B) {g} {t : τ → A} {a} (h : AlgOfSize g t a) :
    AlgOfSize g (f ∘ t) (f a) := let ⟨H, a, b, c⟩ := h; ⟨H, a, b, by rw [← elimIdentity_14, ← polynomialIdentity_3, c, map_zero]⟩
variable {F K ι π : Type} [Field F] [CharZero F] [Field K] [CharZero K] [Fintype ι] [Fintype π] {S : Finset ι} {g G : ℕ}
theorem lift (x₀ : ι ⊕ π → F) (ρ : ι → MvPolynomial (Option S) ℤ)
    (r : ∀ i, aeval (fun o : Option S => o.elim (x₀ (.inl i)) fun t : S => x₀ (.inl t)) (ρ i) = 0)
    (d : ∀ i, aeval (fun o : Option S => o.elim (x₀ (.inl i)) fun t : S => x₀ (.inl t)) (pderiv none (ρ i)) ≠ 0) :
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (x : ι ⊕ π → K) (z : PointImpl K F), SubmonoidEtaleCoordinatesIsOpenData z ∧ (∀ i, x i ∈ z.A ∧ z.val (x i) = x₀ i) ∧
      (∀ i ∉ S, aeval (fun o : Option S => o.elim (x (.inl i)) fun t : S => x (.inl t)) (ρ i) = 0) ∧
      AlgebraicIndependent ℚ (x ∘ Sum.map (Subtype.val : S → ι) id) := by
  classical
  have constantCoeffEqAdd : ∀ (p : Empty → F) (f : Option S → ι ⊕ π) P, subst p (rename (.inr ∘ f) P) = aeval (fun o => X (f o)) P :=
    fun p f P => aeval_rename _ _ _
  obtain ⟨K, _, inst, x, z, lc, -, v, s, i, -⟩ := factorRoot ℚ F Empty (ι ⊕ π) ⟨⊤, (Rat.castHom F).comp (Subring.subtype _)⟩ Empty.elim
    (S.disjSum Finset.univ) (Sum.elim (fun i => rename (.inr ∘ fun o : Option S => .inl (o.elim i Subtype.val)) (ρ i)) 0) x₀
    (fun k => k.elim) Subfield.closure_univ (by
      refine ⟨?_, fun v p q => funext fun i => if m : i ∈ S.disjSum Finset.univ then p i m else ?_⟩
      · rintro (i | i) m
        · simp only [Sum.elim_inl, constantCoeffEqAdd, aevalIdentity_322]
          exact (congrArg (aeval · (ρ i)) (elimIdentity_14 (x₀ ∘ .inl) i Subtype.val)).trans (r i)
        · simp at m
      · rcases i with i | i
        · have := q _ m
          simp only [Sum.elim_inl, constantCoeffEqAdd] at this
          exact t2SpaceEqSource S x₀ v i _ (d i) p this
        · simp at m)
  have := algebraRat.charZero K
  obtain rfl : inst = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  refine ⟨K, _, this, x, z, lc, v, fun i m => ?_, i.comp (fun t : S ⊕ π => ⟨Sum.map Subtype.val id t, by rcases t with t | t <;> simp⟩)
    fun _ _ h => Subtype.val_injective.sumMap Function.injective_id (congrArg Subtype.val h)⟩
  have := s (.inl i) (by simpa using m)
  simp only [Sum.elim_inl, aeval_rename] at this
  exact (congrArg (aeval · (ρ i)) (elimIdentity_14 (x ∘ .inl) i Subtype.val)).symm.trans this
theorem aMembership_2 {x : ι → K} {x₀ : ι → F} {z : PointImpl K F} (lc : SubmonoidEtaleCoordinatesIsOpenData z) (v : ∀ i, x i ∈ z.A ∧ z.val (x i) = x₀ i) {ε : π → ι}
    (AddSubgroupDiffDifferentiableData : FamImpl G (x ∘ ε) x) (e : ¬ Exceptional (T 8 G) (x₀ ∘ ε)) {a} (h : QuotOfSize G x a) : a ∈ z.A := by
  obtain ⟨p, q, -, mulSumProdUnivTwo, n, o⟩ := h
  let x' : ι → z.A := fun i => ⟨x i, (v i).1⟩
  have iterateAttributeLe : ∀ P : MvPolynomial ι ℤ, ((aeval x' P : z.A) : K) = aeval x P := fun P => polynomialIdentity_3 z.A.subtype x' P
  have polynomialMvPolynomial_3 : ∀ a : z.A, z.val a = z.φ a := fun a => dif_pos a.2
  obtain ⟨μ, m0, submoduleInProof_8, toSubmoduleInProof_2⟩ := vanishingIdealIff K _ _ G _ x (aeval x q) AddSubgroupDiffDifferentiableData ⟨q, 1, mulSumProdUnivTwo, b1Impl, by simp, by simp⟩
  rw [← inv_mul_cancel_left₀ n a, o, ← iterateAttributeLe p]
  rw [← iterateAttributeLe q] at n toSubmoduleInProof_2 ⊢
  refine mul_mem (lc _ (aeval x' q).2 fun h => e ?_) (aeval x' p).2
  obtain ⟨j, j0Impl, disjointCen⟩ := optionEquivLeftNeAeval z.φ (t := x' ∘ ε) m0 n toSubmoduleInProof_2 ((polynomialMvPolynomial_3 _).symm.trans h)
  exact ⟨_, j0Impl, boundedDegreeOptionEquivLeft_2 submoduleInProof_8 j, by rwa [show x₀ ∘ ε = z.φ ∘ x' ∘ ε from funext fun t => (v _).2.symm.trans (polynomialMvPolynomial_3 (x' _))]⟩
theorem push {L : Type} [Field L] (φ : K →+* L) (z : PointImpl K F) : ∃ z' : PointImpl L F, ∀ a ∈ z.A, φ a ∈ z'.A ∧ z'.val (φ a) = z.val a := by
  refine ⟨⟨z.A.map φ, z.φ.comp (z.A.equivMapOfInjective φ φ.injective).symm.toRingHom⟩, fun a m => ⟨⟨a, m, rfl⟩, ?_⟩⟩
  unfold PointImpl.val
  rw [dif_pos ⟨a, m, rfl⟩, dif_pos m]
  exact congrArg z.φ ((z.A.equivMapOfInjective φ φ.injective).symm_apply_apply ⟨a, m⟩)
theorem evalEqZero_3 {x : ι ⊕ π → K} (i : AlgebraicIndependent ℚ (x ∘ Sum.map (Subtype.val : S → ι) id)) (c : 2 * (card ι + card π) ≤ g) (l : 2 ≤ g)
    (A : ∀ i, AlgOfSize g (fun t : S => x (.inl t)) (x (.inl i))) : FamImpl g (x ∘ Sum.map (Subtype.val : S → ι) id) x := by
  have : card S ≤ card ι := Fintype.card_le_of_injective _ Subtype.val_injective
  refine ⟨i, by rw [Fintype.card_sum, Fintype.card_sum]; omega, ?_⟩
  rintro (i | p)
  · obtain ⟨H, a, b, c⟩ := A i
    exact evalInProof_2 (f := Option.map .inl) (Option.map_injective Sum.inl_injective)
      ⟨H, a, b, .trans (congrArg (aeval · H) (funext (by rintro (_ | _) <;> rfl))) c⟩ le_rfl
  · exact exceptionalInProof_2 (algOfSize_11 (x ∘ Sum.map (Subtype.val : S → ι) id) (.inr p)) l
end Z
theorem traceEndInlInjective (hcAnd : CharZeroExceptionalCondition) : CharZeroCardCondition := by
  intro F ι π _ _ _ _ c S y k G hk hG a e
  classical
  have traceEqMul_2 := xBound_2 2 k
  have traceEnd : 65536 ≤ T 2 k := containsSpecialLinear 2 k
  choose ρ b r d using fun i => hcAnd F S _ (c i) k (fun h => e (evalInProof_2 Sum.inl_injective h (cardLeMinpoly 10))) (a i)
  obtain ⟨K, _, _, x, z, lc, v, s, i⟩ := lift (Sum.elim c y) ρ r d
  have E : ∀ {A : Type} (x : ι ⊕ π → A), Sum.elim (fun t : S => (x ∘ .inl) t) (x ∘ .inr) = x ∘ Sum.map (Subtype.val : S → ι) id :=
    fun x => funext (by rintro (_ | _) <;> rfl)
  have h2 : 2 ^ k ≤ T 1 k := Nat.pow_le_pow_right two_pos (Nat.le_add_right _ _)
  have A : ∀ i, AlgOfSize (T 2 k) (fun t : S => x (.inl t)) (x (.inl i)) := fun i => if m : i ∈ S then
    exceptionalInProof_2 (algOfSize_11 (fun t : S => x (.inl t)) ⟨i, m⟩) (by omega) else ⟨ρ i, fun o => d i (by simp [o]),
      boundedDegree_10 (b i) (cMFieldProperties 1 1 (Le.mul (j := 0) (.subInProof_2 h2) (.subInProof_2 (xBound_2 1 k)))), s i m⟩
  obtain ⟨L, _, _, _, φ, -⟩ := existsAlgClosedCharZeroEmbedding K
  obtain ⟨z', hz⟩ := push φ z
  have evalIff_4 := fun i => (hz _ (v i).1).2.trans (v i).2
  refine ⟨⟨L, (φ ∘ x) ∘ .inl, (φ ∘ x) ∘ .inr, z', ?_, fun i => aevalIdentity_7 φ (A i),
    ⟨fun i => evalIff_4 (.inl i), fun p => evalIff_4 (.inr p)⟩, ?_⟩⟩ <;> rw [Sum.elim_comp_inl_inr]
  · rw [E]
    exact evalEqZero_3 (algebraicIndependent_6 φ i) (by omega) (by omega) fun i => aevalIdentity_7 φ (A i)
  · rintro a ⟨p, q, bp, mulSumProdUnivTwo, n, o⟩
    rw [← polynomialIdentity_3, ← polynomialIdentity_3] at o
    rw [← polynomialIdentity_3] at n
    rw [← inv_mul_cancel_left₀ n a, o, ← map_inv₀, ← map_mul]
    rw [map_ne_zero] at n
    exact (hz _ (aMembership_2 lc v (evalEqZero_3 i (by omega) (by omega) fun i => exceptionalInProof_2 (A i) hG)
      (fun h => e (exceptionalInProof_2 ((E (Sum.elim c y)).symm ▸ h :) (unfoldContainsSpecialLinearLe (by omega) le_rfl))) ⟨p, q, bp, mulSumProdUnivTwo, n, mul_inv_cancel_left₀ n _⟩)).1

end EffectiveElimination.B
