import P.AbcPolynomialMethod.EtaleChartSizes.MatrixCondition

section

noncomputable section
namespace ExplicitBounds.NumberFieldAbc.ChartSizes
open Arithmetic MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm NumberFieldAbc.GrowthSteps NumberFieldAbc.FinalStage
open Fintype (card)

namespace MatrixCondition_10

theorem boundedDegree (hB : MvPolynomialBoundedDegreeCondition) {ι : Type} {g g' : ℕ} {P : MvPolynomial ι ℤ} (h : g ≤ g')
    (hP : Bounded g P) : Bounded g' P := (hB ι ι g g' P P).1 h hP

theorem boundedDegreeMvPolynomial (hB : MvPolynomialBoundedDegreeCondition) {ι : Type} (i : ι) : Bounded 1 (X i : MvPolynomial ι ℤ) :=
  (hB ι ι 0 0 0 0).2.2.1 i

theorem boundedDegreeMvPolynomial_3 (hB : MvPolynomialBoundedDegreeCondition) {ι : Type} (g : ℕ) : Bounded g (0 : MvPolynomial ι ℤ) :=
  (hB ι ι g g 0 0).2.1

theorem boundedDegreeMvPolynomial_2 (hB : MvPolynomialBoundedDegreeCondition) {ι : Type} (g : ℕ) : Bounded g (1 : MvPolynomial ι ℤ) := by
  simpa using (hB ι ι g g 0 0).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)

theorem boundedDegree_5 (hB : MvPolynomialBoundedDegreeCondition) {ι : Type} {g : ℕ} {P : MvPolynomial ι ℤ}
    (hP : Bounded g P) :
    Bounded g (-P) := (hB ι ι g g P P).2.2.2.2.1 hP

theorem boundedDegree_6 (hB : MvPolynomialBoundedDegreeCondition) {ι : Type} {g : ℕ} {P Q : MvPolynomial ι ℤ}
    (hP : Bounded g P)
    (hQ : Bounded g Q) : Bounded (g + 1) (P + Q) := (hB ι ι g g P Q).2.2.2.2.2.1 hP hQ

theorem boundedDegreeMvPolynomial_5 (hB : MvPolynomialBoundedDegreeCondition) {ι : Type} [DecidableEq ι] {g : ℕ} {P : MvPolynomial ι ℤ}
    (hP : Bounded g P) (i : ι) : Bounded (2 * g) (pderiv i P) := by
  convert (hB ι ι g g P P).2.2.2.2.2.2.2.2.1 hP i

theorem boundedDegreeRename (hB : MvPolynomialBoundedDegreeCondition) {ι τ : Type} {g : ℕ} {P : MvPolynomial ι ℤ} (f : ι → τ)
    (hP : Bounded g P) : Bounded g (rename f P) := (hB ι τ g g P P).2.2.2.2.2.2.2.2.2.1 hP f

theorem boundedDegreeCard (hB : MvPolynomialBoundedDegreeCondition) {ι τ : Type} [Fintype τ] [DecidableEq τ] {g : ℕ}
    (M : Matrix τ τ (MvPolynomial ι ℤ)) (h : ∀ i j, Bounded g (M i j)) :
    Bounded (card τ * (g + card τ)) M.det := (hB ι τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1 M h

theorem boundedDegreeSumAlgEquiv_2 (hB : MvPolynomialBoundedDegreeCondition) {ι τ : Type} {g : ℕ} (R : MvPolynomial (ι ⊕ τ) ℤ)
    (hR : Bounded g R)
    (a : ι →₀ ℕ) : Bounded g ((sumAlgEquiv ℤ ι τ R).coeff a) :=
        (hB ι τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 R hR a

theorem addBound_62 {N g W D l' : ℕ} : g ≤ arithmeticVariants N g W D l' := by
  unfold arithmeticVariants arithmeticVariants_2
  have : g ≤ (N + 1) * (2 * g + N + 2) := le_trans (by omega) (Nat.le_mul_of_pos_left _ (by omega))
  omega

theorem addBound_185 {N g W D l' a : ℕ} (ha : a ≤ N) : a * (2 * g + a) + 2 ≤
    arithmeticVariants N g W D l' := by
  unfold arithmeticVariants arithmeticVariants_2
  have : a * (2 * g + a) ≤ (N + 1) * (2 * g + N + 2) := Nat.mul_le_mul (by omega) (by omega)
  omega

theorem derivationEqAeval {γ ι S : Type} [CommRing S] (c : γ → S) (y : ι → S)
    (P : MvPolynomial (γ ⊕ ι) ℤ) :
    mvPolynomialInProof_13 c y P = aeval (Sum.elim c y) P := by
  simp [mvPolynomialInProof_13, aeval_def, algebraMap_int_eq]

theorem aevalElim_3 {γ ι Ξ S : Type} [CommRing S] (pt : ι → Ξ) (a : γ → S) (b : Ξ → S)
    (P : MvPolynomial (γ ⊕ ι) ℤ) : aeval (Sum.elim a b) (rename (Sum.map id pt) P) =
        mvPolynomialInProof_13 a (b ∘ pt) P := by
  have h : Sum.elim a b ∘ Sum.map id pt = Sum.elim a (b ∘ pt) := by
    funext k
    cases k <;> rfl
  rw [aeval_rename, derivationEqAeval, h]

theorem transfer {γ Ξ ι K S : Type} [CommRing K] [CommRing S] (hB : MvPolynomialBoundedDegreeCondition) {G : ℕ}
    {c₀ : γ → K} {q : Ξ → K} {c : γ → S} {v : Ξ → S}
    (hI : MvPolynomialBoundedDegreeCondition_3 G (Sum.elim c₀ q) (Sum.elim c v))
    (pt : ι → Ξ) (P : MvPolynomial (γ ⊕ ι) ℤ) (hP : Bounded G P) (h0 : mvPolynomialInProof_13 c₀ (q ∘ pt) P
        = 0) :
    mvPolynomialInProof_13 c (v ∘ pt) P = 0 := by
  rw [← aevalElim_3]
  exact hI _ (boundedDegreeRename hB _ hP) (by rw [aevalElim_3]; exact h0)

theorem derivationIdentity_19 {γ Ξ ι K S : Type} [CommRing K] [CommRing S] (hB : MvPolynomialBoundedDegreeCondition) {G B : ℕ}
    {c₀ : γ → K} {q : Ξ → K} {c : γ → S} {v : Ξ → S}
    (hI : MvPolynomialBoundedDegreeCondition_3 G (Sum.elim c₀ q) (Sum.elim c v))
    (pt : ι → Ξ) (P : MvPolynomial (γ ⊕ ι) ℤ) (hP : Bounded B P) (hbasisApply : B + 2 ≤ G) (p : Ξ)
    (hp : q p = mvPolynomialInProof_13 c₀ (q ∘ pt) P) : mvPolynomialInProof_13 c (v ∘ pt) P = v p := by
  have hb : Bounded (B + 1) (rename (Sum.map id pt) P) :=
    boundedDegreeRename hB _ (boundedDegree hB (by omega) hP)
  have hX : Bounded (B + 1) (-X (Sum.inr p) : MvPolynomial (γ ⊕ Ξ) ℤ) :=
    boundedDegree_5 hB (boundedDegree hB (by omega) (boundedDegreeMvPolynomial hB _))
  have h := hI _ (boundedDegree hB hbasisApply (boundedDegree_6 hB hb hX)) (by
    rw [map_add, map_neg, aevalElim_3, aeval_X, Sum.elim_inr, ← hp, add_neg_cancel])
  rw [map_add, map_neg, aevalElim_3, aeval_X, Sum.elim_inr, add_neg_eq_zero] at h
  exact h

theorem aevalIdentity_76 {γ τ S : Type} [CommRing S] (c : γ → S) (P : MvPolynomial (γ ⊕ τ) ℤ) :
    JacobianCriterionHeights.TopologicalSpaceENNRealCondition.subst c P = map (aeval c).toRingHom (sumAlgEquiv ℤ τ γ (rename Sum.swap
        P)) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [JacobianCriterionHeights.TopologicalSpaceENNRealCondition.subst]
  | add p q hp hq => simp only [JacobianCriterionHeights.TopologicalSpaceENNRealCondition.subst, map_add] at *; rw [hp, hq]
  | mul_X p k hp =>
    simp only [JacobianCriterionHeights.TopologicalSpaceENNRealCondition.subst, map_mul] at *
    rw [hp]
    rcases k with a | b <;> simp [sumAlgEquiv_X_inl, sumAlgEquiv_X_inr]

theorem coeffEqAeval_2 {γ τ S : Type} [CommRing S] (c : γ → S) (P : MvPolynomial (γ ⊕ τ) ℤ)
    (m : τ →₀ ℕ) :
    (JacobianCriterionHeights.TopologicalSpaceENNRealCondition.subst c P).coeff m = aeval c ((sumAlgEquiv ℤ τ γ (rename Sum.swap
        P)).coeff m) := by
  rw [aevalIdentity_76, coeff_map]
  rfl

theorem mvPolynomialIdentity_31 {γ τ S : Type} [CommRing S] (c : γ → S) (y : τ → S)
    (P : MvPolynomial (γ ⊕ τ) ℤ) :
    eval y (JacobianCriterionHeights.TopologicalSpaceENNRealCondition.subst c P) = mvPolynomialInProof_13 c y P := by
  rw [derivationEqAeval]
  induction P using MvPolynomial.induction_on with
  | C a => simp [JacobianCriterionHeights.TopologicalSpaceENNRealCondition.subst]
  | add p q hp hq => simp only [JacobianCriterionHeights.TopologicalSpaceENNRealCondition.subst, map_add] at *; rw [hp, hq]
  | mul_X p k hp =>
    simp only [JacobianCriterionHeights.TopologicalSpaceENNRealCondition.subst, map_mul] at *
    rw [hp]
    rcases k with a | b <;> simp

theorem pderivEqAeval_2 {γ τ S : Type} [CommRing S] [DecidableEq γ] [DecidableEq τ] (c : γ → S) (j : τ)
    (P : MvPolynomial (γ ⊕ τ) ℤ) : pderiv j (JacobianCriterionHeights.TopologicalSpaceENNRealCondition.subst c P) =
        JacobianCriterionHeights.TopologicalSpaceENNRealCondition.subst c (pderiv (Sum.inr j) P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [JacobianCriterionHeights.TopologicalSpaceENNRealCondition.subst]
  | add p q hp hq => simp only [JacobianCriterionHeights.TopologicalSpaceENNRealCondition.subst, map_add] at *; rw [hp, hq]
  | mul_X p k hp =>
    simp only [JacobianCriterionHeights.TopologicalSpaceENNRealCondition.subst, map_mul, pderiv_mul, map_add] at *
    rw [hp]
    rcases k with a | b
    · simp [pderiv_X]
    · by_cases hb : b = j
      · subst hb; simp [pderiv_X]
      · simp [pderiv_X, hb]

theorem evalEqDerivation_4 {γ σ S : Type} [CommRing S] [DecidableEq γ] [DecidableEq σ] {r : ℕ}
    (c : γ → S)
    (ρ : Fin r → MvPolynomial (γ ⊕ σ ⊕ Fin r) ℤ) (y : σ ⊕ Fin r → S) :
    eval y (matrixDependent fun i => JacobianCriterionHeights.TopologicalSpaceENNRealCondition.subst c (ρ i)) =
      mvPolynomialInProof_13 c y (Matrix.of fun i j => pderiv (Sum.inr (Sum.inr j)) (ρ i)).det := by
  have h : (matrixDependent fun i => JacobianCriterionHeights.TopologicalSpaceENNRealCondition.subst c (ρ i)) =
      JacobianCriterionHeights.TopologicalSpaceENNRealCondition.subst c (Matrix.of
          fun i j => pderiv (Sum.inr (Sum.inr j)) (ρ i)).det := by
    rw [matrixDependent, show JacobianCriterionHeights.TopologicalSpaceENNRealCondition.subst c (Matrix.of
        fun i j => pderiv (Sum.inr (Sum.inr j)) (ρ i)).det =
      (aeval (Sum.elim (fun k => C (c k)) X) :
        MvPolynomial (γ ⊕ σ ⊕ Fin r) ℤ →ₐ[ℤ] MvPolynomial (σ ⊕ Fin r) S).toRingHom
        (Matrix.of fun i j => pderiv (Sum.inr (Sum.inr j)) (ρ i)).det from rfl, RingHom.map_det]
    congr 1
    funext i j
    simp only [Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply]
    exact pderivEqAeval_2 c (Sum.inr j) (ρ i)
  rw [h, mvPolynomialIdentity_31]

theorem derivationEqMatrix {γ σ S : Type} [CommRing S] [Fintype σ] [DecidableEq σ] [DecidableEq γ]
    (E : Finset σ)
    (R : σ → MvPolynomial (γ ⊕ σ) ℤ) (c : γ → S) (y : σ → S) :
    mvPolynomialInProof_13 c y (Matrix.of
        fun i j => if i ∈ E then (if i = j then 1 else 0) else pderiv (Sum.inr j)
      (R i)).det = (Matrix.of
          fun i j => if i ∈ E then (if i = j then 1 else 0) else mvPolynomialInProof_13 c y
          (pderiv (Sum.inr j) (R i))).det := by
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp only [Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply]
  split_ifs <;> simp

theorem nameIdentity {σ Φ ψ Ξ : Type} [Fintype σ] [DecidableEq σ] {s r r' δ g W D l' : ℕ}
    {𝓛 : IsAlgClosedCharZeroCondition_2 σ r}
    {𝒩 : NameSpanChartKindData σ s 𝓛.s r r' Φ ψ} {x : σ ⊕ Fin r → ℚ} {V : Matrix σ (σ ⊕ Fin r) ℚ}
    {A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) ℚ} {ν : Matrix (Fin r') (σ ⊕ Fin r) ℚ} {q : Φ → ℚ}
    {nm : Ξ → Φ}
    (h : MatrixClassesData 𝓛 𝒩 δ g W D l' x V A ν q nm) (l : σ ⊕ Fin r) : ∃ p, 𝒩.name.x l =
        some (nm p) := by
  have hl : (𝒩.name.x l).elim 0 q = x l := congrFun (congrArg PrimeSubfieldCondition.x h.names) l
  cases hn : 𝒩.name.x l with
  | none =>
    rw [hn] at hl
    exact absurd hl.symm (h.point.ne_zero l)
  | some φ =>
    obtain ⟨p, rfl⟩ := h.named (.inl l) φ hn
    exact ⟨p, rfl⟩

end MatrixCondition_10

open MatrixCondition_10 in
theorem nameIdentityName : MatrixCondition_10 := by
  intro hB σ Φ ψ Ξ S _ _ _ s r r' δ g W D l' 𝓛 𝒩 x V A ν q nm c T v h hI hvImpl hT z
  classical
  choose pt hptImpl using nameIdentity h
  have hx : x = (q ∘ nm) ∘ pt := funext fun l => by
    have hl : (𝒩.name.x l).elim 0 q = x l := congrFun (congrArg PrimeSubfieldCondition.x h.names) l
    rw [hptImpl l] at hl
    exact hl.symm
  have hz : z.x = (v ∘ nm) ∘ pt := funext fun l => by
    show (𝒩.name.x l).elim 0 v = _
    rw [hptImpl l]
    rfl
  have hG : g ≤ arithmeticVariants (card σ + r) g W D l' := addBound_62
  refine ⟨fun l => ?_, hT, fun i => ⟨?_, ?_⟩, ?_, fun i hi => ?_, ?_⟩
  · rw [hz]
    exact hvImpl _
  · rw [hz]
    exact transfer hB hI pt _ (boundedDegree hB hG (h.size.2.2 i))
        (by rw [← hx]; exact h.point.zero i)
  · apply Finset.sup_le
    intro m hm
    by_contra hlt
    have e₀ := coeffEqAeval_2 𝓛.c (𝓛.ρ i) m
    have e₁ := coeffEqAeval_2 c (𝓛.ρ i) m
    have h0 : aeval 𝓛.c ((sumAlgEquiv ℤ (σ ⊕ Fin r) 𝓛.γ (rename Sum.swap (𝓛.ρ i))).coeff
        m) = 0 := by
      rw [← e₀]
      by_contra hNeInProof
      exact hlt (le_trans (le_totalDegree (mem_support_iff.2 hNeInProof)) (h.degree i))
    have hQ := boundedDegreeSumAlgEquiv_2 hB _ (boundedDegreeRename hB Sum.swap (h.size.2.2 i)) m
    have h1 := hI (rename Sum.inl _) (boundedDegree hB hG (boundedDegreeRename hB Sum.inl hQ))
      (by rw [aeval_rename, Sum.elim_comp_inl]; exact h0)
    rw [aeval_rename, Sum.elim_comp_inl, ← e₁] at h1
    exact mem_support_iff.1 hm h1
  · obtain ⟨p, hp⟩ := h.jacobian
    have hJImpl := boundedDegreeCard hB (Matrix.of fun i j => pderiv (Sum.inr (Sum.inr j)) (𝓛.ρ i))
      (fun i _ => boundedDegreeMvPolynomial_5 hB (h.size.2.2 i) _)
    rw [Fintype.card_fin] at hJImpl
    rw [evalEqDerivation_4, hz, derivationIdentity_19 hB hI pt _ hJImpl (addBound_185 (by omega)) p
      (by rw [← hx, ← evalEqDerivation_4, ← coe_aeval_eq_eval]; exact hp)]
    exact hvImpl _
  · have h0 : eval (x ∘ Sum.inl) (JacobianCriterionHeights.TopologicalSpaceENNRealCondition.subst 𝓛.c (𝓛.R i)) = 0 := by
      have h0 := h.point.etale.1 i hi
      rw [aeval_def, Subsingleton.elim (algebraMap ℚ ℚ) (RingHom.id ℚ)] at h0
      exact h0
    rw [mvPolynomialIdentity_31, hx] at h0
    rw [hz]
    exact transfer hB hI (pt ∘ Sum.inl) _ (boundedDegree hB hG (h.size.2.1 i)) h0
  · obtain ⟨p, hp⟩ := h.etale
    have hE := boundedDegreeCard hB (g := 2 * g) (Matrix.of fun i j => if i ∈ Finset.univ.map 𝓛.e then
        (if i = j then (1 : MvPolynomial (𝓛.γ ⊕ σ) ℤ) else 0) else pderiv (Sum.inr j) (𝓛.R i))
      (fun i j => by
        simp only [Matrix.of_apply]
        split_ifs
        · exact boundedDegreeMvPolynomial_2 hB _
        · exact boundedDegreeMvPolynomial_3 hB _
        · exact boundedDegreeMvPolynomial_5 hB (h.size.2.1 i) _)
    rw [hx] at hp
    have e := derivationIdentity_19 hB hI (pt ∘ Sum.inl) _ hE (addBound_185 (by omega)) p
      (by rw [derivationEqMatrix]; exact hp)
    rw [hz, ← derivationEqMatrix]
    exact (congrArg IsUnit e).mpr (hvImpl (nm p))

end ExplicitBounds.NumberFieldAbc.ChartSizes
