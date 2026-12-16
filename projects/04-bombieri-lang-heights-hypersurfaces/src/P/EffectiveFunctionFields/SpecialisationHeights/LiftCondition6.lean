import P.EffectiveFunctionFields.SpecialisationHeights.ValuationConditionCondition
import P.EffectiveFunctionFields.SpecialisationHeights.Height
import P.EffectiveFunctionFields.DivisorialForms.BoundedDegree

noncomputable section

namespace Arithmetic.MilnorWood.Cone
open MvPolynomial Arithmetic.V.EffectiveForm TupleHeightInequality

section
variable {n : ℕ} {G : ℕ → ℕ}

private lemma addBound_28 (hg : ValuationCondition G) (b : ℕ) : b + 2 ≤ G b :=
  (Nat.le_self_pow (by omega) (b + 2)).trans (hg.2 b)

private lemma powBoundInProof_6 (hg : ValuationCondition G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') :
    G^[i] b ≤ G^[j] b' :=
  (hg.1.iterate i hb).trans (monotone_nat_of_le_succ (f := fun k => G^[k] b') (fun k => by
    simp only [Function.iterate_succ_apply']
    exact (Nat.le_add_right _ 2).trans (addBound_28 hg _)) hij)

private lemma powBoundInProof_753 (hg : ValuationCondition G) {i b x : ℕ} (hx : x ≤ G^[i] b) : G x ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact hg.1 hx

private lemma addLePow_232 (hg : ValuationCondition G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) :
    x + y ≤ G^[i + 1] b ∧ x * y ≤ G^[i + 1] b ∧ x ^ y ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  set m := G^[i] b
  have h2 : (m + 2) ^ 2 ≤ G m := (Nat.pow_le_pow_right (by omega) (by omega)).trans (hg.2 m)
  refine ⟨le_trans ?_ h2, le_trans ?_ h2, ((Nat.pow_le_pow_left (hx.trans (by omega)) y).trans
    (Nat.pow_le_pow_right (by omega) (by omega))).trans (hg.2 m)⟩
  · nlinarith
  · nlinarith [Nat.mul_le_mul hx hy]

private lemma boundedDegree {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded g P) :
    Bounded g' P :=
  (boundedDegree_2 σ σ g g' P P).1 h hP

private lemma boundedDegree_5 {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded g P) : Bounded g (-P) :=
  (boundedDegree_2 σ σ g g P P).2.2.2.2.1 h

private lemma boundedDegree_6 {σ : Type} {g : ℕ} {P P' : MvPolynomial σ ℤ} (h : Bounded g P) (h' : Bounded g P') :
    Bounded (g + 1) (P + P') :=
  (boundedDegree_2 σ σ g g P P').2.2.2.2.2.1 h h'

private lemma boundedDegreeMvPolynomial {σ : Type} (i : σ) : Bounded 1 (X i : MvPolynomial σ ℤ) :=
  (boundedDegree_2 σ σ 1 1 0 0).2.2.1 i

private lemma boundedDegree_4 {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded g P) (k : ℕ) :
    Bounded (k * g) (P ^ k) :=
  (boundedDegree_2 σ σ g g P P).2.2.2.2.2.2.2.1 h k

private lemma boundedDegreeMvPolynomial_5 {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded g P) (i : σ) :
    Bounded (2 * g) (pderiv i P) :=
  (boundedDegree_2 σ σ g g P P).2.2.2.2.2.2.2.2.1 h i

private lemma aevalLeSupportCoeff {σ τ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded g P)
    (f : σ → MvPolynomial τ ℤ) (hf : ∀ i, Bounded g' (f i)) : Bounded (g + g * g') (aeval f P) :=
  (boundedDegree_2 σ τ g g' P P).2.2.2.2.2.2.2.2.2.2.2.1 h f hf

private lemma algOfSize {ι K : Type} [CommRing K] {g g' : ℕ} {y : ι → K} {u : K} (h : g ≤ g')
    (hu : AlgOfSize g y u) : AlgOfSize g' y u :=
  let ⟨H, hH, hb, hz⟩ := hu
  ⟨H, hH, boundedDegree h hb, hz⟩

private lemma algOfSize_3 {ι K : Type} [CommRing K] (y : ι → K) (l : ι) : AlgOfSize 2 y (y l) := by
  refine ⟨X none + -X (some l), fun h => ?_, boundedDegree_6 (boundedDegreeMvPolynomial none) (boundedDegree_5 (boundedDegreeMvPolynomial (some l))), ?_⟩
  · have := congrArg (eval fun o : Option ι => if o = none then (1 : ℤ) else 0) h
    simp at this
  · simp

private lemma filterCondition_2 {X : submoduleInProof_4 n} {E : Type} [Field E] {z : FieldPointAbsoluteValueStrictData X.K E} {e e' : ℕ} (h : e ≤ e')
    (hz : X.FilterCondition z e') : X.FilterCondition z e :=
  fun f hf => hz f (algOfSize h hf)

private lemma valueEqZero_200 {K E : Type} [Field K] [Field E] (z : FieldPointAbsoluteValueStrictData K E) : z.val 0 = 0 := by
  unfold FieldPointAbsoluteValueStrictData.val
  split_ifs with h
  · exact map_zero z.φ
  · exact absurd z.A.zero_mem h

private lemma sizeBound_2 {Q : System} {s s' : ℕ} (h : s ≤ s') (hQ : Q.CardNatAbsCondition s) : Q.CardNatAbsCondition s' :=
  ⟨hQ.1.trans h, fun i => ⟨boundedDegree h (hQ.2 i).1,
    fun S => ⟨boundedDegree h ((hQ.2 i).2 S).1, boundedDegree h ((hQ.2 i).2 S).2⟩⟩⟩

private lemma mvPolynomialIdentity_7 {K M σ : Type} [CommRing K] [CommRing M] (ρ : K →+* M) (u : σ → K)
    (P : MvPolynomial σ ℤ) : ρ (aeval u P) = aeval (ρ ∘ u) P :=
  comp_aeval_apply u ρ.toIntAlgHom P

private lemma elimIdentity_79 {K M : Type} (θ : K → M) (u : K) (t : Fin n → K) :
    (fun o : Option (Fin n) => o.elim (θ u) (θ ∘ t)) = θ ∘ fun o => o.elim u t := by
  funext o
  cases o <;> rfl

private def submoduleInProof_4.indepInProof_4 (X : submoduleInProof_4 n) : FieldCharZeroCharZeroQuotData where
  K := X.K
  τ := Fin n
  y := X.τ
  indep := X.basis.1

private lemma isPointGt {K M : Type} [Field K] [Field M] {Q : System} (ρ : K →+* M) {x : Fin Q.N → K}
    (h : Q.IsPointInProof x) : Q.IsPointInProof (ρ ∘ x) := by
  obtain ⟨h0, l, hl⟩ := h
  exact ⟨fun i => by rw [← mvPolynomialIdentity_7, h0 i, map_zero], l, by rw [← mvPolynomialIdentity_7]; exact (map_ne_zero ρ).2 hl⟩

private lemma aevalIdentity_707 {K M : Type} [Field K] [Field M] (ρ : K →+* M) {u : K} {t : Fin n → K}
    {P : MvPolynomial (Option (Fin n)) ℤ} (h0 : aeval (fun o : Option (Fin n) => o.elim u t) P = 0)
    (h1 : aeval (fun o : Option (Fin n) => o.elim u t) (pderiv none P) ≠ 0) :
    aeval (fun o : Option (Fin n) => o.elim (ρ u) (ρ ∘ t)) P = 0 ∧
      aeval (fun o : Option (Fin n) => o.elim (ρ u) (ρ ∘ t)) (pderiv none P) ≠ 0 := by
  rw [elimIdentity_79, ← mvPolynomialIdentity_7, ← mvPolynomialIdentity_7, h0, map_zero]
  exact ⟨rfl, (map_ne_zero ρ).2 h1⟩

private lemma mvPolynomialIdentity_3 (hV : DerivationValuationCondition G) {X : submoduleInProof_4 n} {E : Type} [Field E] {z : FieldPointAbsoluteValueStrictData X.K E} {g : ℕ} (hn : n ≤ g)
    (hz : X.FilterCondition z (G g)) {ι : Type} [Fintype ι] {w : ι → X.K} (hw : ∀ i, AlgOfSize g X.τ (w i))
    (p : MvPolynomial ι ℤ) :
    z.val (aeval w p) = aeval (z.val ∘ w) p ∧ (Bounded g p → aeval (z.val ∘ w) p = 0 → aeval w p = 0) :=
  ((hV g n X E z hn hz).2.2 ι w hw).1 p

private lemma aevalIdentity_519 (hV : DerivationValuationCondition G) {X : submoduleInProof_4 n} {E : Type} [Field E] {z : FieldPointAbsoluteValueStrictData X.K E} {g : ℕ}
    (hn : n ≤ 2 * g) (h2 : 2 ≤ 2 * g) (hz : X.FilterCondition z (G (2 * g))) {u : X.K} (hu : AlgOfSize (2 * g) X.τ u)
    {P : MvPolynomial (Option (Fin n)) ℤ} (hP : Bounded g P)
    (h0 : aeval (fun o : Option (Fin n) => o.elim u X.τ) P = 0)
    (h1 : aeval (fun o : Option (Fin n) => o.elim u X.τ) (pderiv none P) ≠ 0) :
    aeval (fun o : Option (Fin n) => o.elim (z.val u) (z.val ∘ X.τ)) P = 0 ∧
      aeval (fun o : Option (Fin n) => o.elim (z.val u) (z.val ∘ X.τ)) (pderiv none P) ≠ 0 := by
  have hw : ∀ o : Option (Fin n), AlgOfSize (2 * g) X.τ (o.elim u X.τ) := by
    rintro (_ | l)
    · exact hu
    · exact algOfSize h2 (algOfSize_3 X.τ l)
  rw [elimIdentity_79]
  refine ⟨by rw [← (mvPolynomialIdentity_3 hV hn hz hw P).1, h0, valueEqZero_200], fun h => h1 ?_⟩
  exact (mvPolynomialIdentity_3 hV hn hz hw _).2 (boundedDegreeMvPolynomial_5 hP none) h

private lemma algOfSizeEqB (hS : SystemCharZeroCondition_3 G) {Q : System} {X : submoduleInProof_4 n} {M : Type} [Field M]
    [CharZero M] (θ : X.K → M) (x : Fin Q.N → X.K) {g s₁ : ℕ} (hQ : Q.CardNatAbsCondition g) (hL : Q.ModelCondition) (hn : n ≤ g)
    (hptImpl : Q.IsPointInProof (θ ∘ x))
    (mvPolynomialInProof_1025 : ∀ p, ∃ P : MvPolynomial (Option (Fin n)) ℤ, Bounded g P ∧
      aeval (fun o : Option (Fin n) => o.elim (θ (x p)) (θ ∘ X.τ)) P = 0 ∧
      aeval (fun o : Option (Fin n) => o.elim (θ (x p)) (θ ∘ X.τ)) (pderiv none P) ≠ 0)
    (hg : G g ≤ s₁) (hlift : ∀ y, AlgOfSize s₁ (θ ∘ X.τ) y → ∃ a, AlgOfSize s₁ X.τ a ∧ θ a = y)
    {S : Fin Q.r} {b : Fin Q.N ⊕ Fin Q.A → M} (hb : Q.SmoothMatrixMembershipCondition (θ ∘ x) S b) :
    ∃ c : Fin Q.N ⊕ Fin Q.A → X.K, (∀ l, AlgOfSize s₁ X.τ (c l)) ∧ θ ∘ c = b := by
  have hsize := hS g n Q M (θ ∘ X.τ) (θ ∘ x) hQ hL hn hptImpl mvPolynomialInProof_1025 S b hb
  choose c hc hθ using fun l => hlift (b l) (algOfSize hg (hsize l))
  exact ⟨c, hc, funext hθ⟩

private lemma injectiveMapZero_2 {K M : Type} [Field K] [Field M] {Q : System} (ρ : K →+* M) (x : Fin Q.N → K)
    {S : Fin Q.r} {c : Fin Q.N ⊕ Fin Q.A → K} {b : Fin Q.N ⊕ Fin Q.A → M} (hc : ρ ∘ c = b)
    (h : Q.SmoothMatrixMembershipCondition (ρ ∘ x) S b) : Q.SmoothMatrixMembershipCondition x S c := by
  intro i
  apply ρ.injective
  rw [mvPolynomialIdentity_7, map_zero, Sum.comp_elim, hc]
  exact h i

private lemma evalIdentity_11 {K M : Type} {N A r : ℕ} (θ : K → M) (w : Fin r × (Fin N → M)) {b : Fin A → M}
    {c : Fin N ⊕ Fin A → K} (hc : θ ∘ c = Sum.elim w.2 b) : w = (w.1, θ ∘ (c ∘ Sum.inl)) :=
  Prod.ext rfl (funext fun p => (congrFun hc (Sum.inl p)).symm)

private lemma sIdentity_4 {K M : Type} [Field K] [Field M] [IsAlgClosed M] (ρ : K →+* M) {t : Fin n → K} {u : K}
    {g k : ℕ} (hk : 0 < k) (hu : AlgOfSize g t u) : ∃ y : M, y ^ k = ρ u ∧ AlgOfSize (g + g * k) (ρ ∘ t) y := by
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (ρ u) hk
  obtain ⟨H, hH, hb, hz⟩ := hu
  let f : Option (Fin n) → MvPolynomial (Option (Fin n)) ℤ := fun o => o.elim (X none ^ k) fun l => X (some l)
  have hf : ∀ {R : Type} [CommRing R] (v : R) (t' : Fin n → R),
      aeval (fun o : Option (Fin n) => o.elim v t') (aeval f H) =
        aeval (fun o : Option (Fin n) => o.elim (v ^ k) t') H := by
    intro R _ v t'
    rw [comp_aeval_apply]
    exact congrArg (fun φ : Option (Fin n) → R => aeval φ H) (funext fun o => by cases o <;> simp [f])
  refine ⟨y, hy, aeval f H, fun h => hH ?_, aevalLeSupportCoeff hb f ?_, ?_⟩
  · apply MvPolynomial.funext
    intro v
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq ((v none : ℤ) : ℂ) hk
    have h' := hf c fun l => ((v (some l) : ℤ) : ℂ)
    rw [h, map_zero, hc] at h'
    have hvImpl : (fun o : Option (Fin n) => o.elim ((v none : ℤ) : ℂ) fun l => ((v (some l) : ℤ) : ℂ)) =
        (Int.castRingHom ℂ) ∘ v := by
      funext o
      cases o <;> rfl
    rw [hvImpl, ← mvPolynomialIdentity_7] at h'
    rw [map_zero, ← coe_aeval_eq_eval]
    have h'' := h'.symm
    rw [eq_intCast] at h''
    exact_mod_cast h''
  · rintro (_ | l)
    · simpa [f] using boundedDegree_4 (boundedDegreeMvPolynomial (none : Option (Fin n))) k
    · exact boundedDegree hk (boundedDegreeMvPolynomial _)
  · rw [hf, hy, elimIdentity_79, ← mvPolynomialIdentity_7, hz, map_zero]

private lemma encardLeNcard {K : Type} {N r : ℕ} {T : Set K} (hT : T.Finite) {F : Set (Fin r × (Fin N → K))}
    (hF : ∀ w ∈ F, ∀ p, w.2 p ∈ T) : F.encard ≤ ((r * T.ncard ^ N : ℕ) : ℕ∞) := by
  classical
  let B : Finset (Fin r × (Fin N → K)) := Finset.univ ×ˢ Fintype.piFinset fun _ => hT.toFinset
  have hsub : F ⊆ (B : Set (Fin r × (Fin N → K))) := by
    intro w hw
    simp only [B, Finset.coe_product, Finset.coe_univ, Set.mem_prod, Set.mem_univ, true_and, Finset.mem_coe,
      Fintype.mem_piFinset, Set.Finite.mem_toFinset]
    exact hF w hw
  calc F.encard ≤ (B : Set (Fin r × (Fin N → K))).encard := Set.encard_le_encard hsub
    _ = ((r * T.ncard ^ N : ℕ) : ℕ∞) := by
      rw [Set.encard_coe_eq_coe_finsetCard, Set.ncard_eq_toFinset_card T hT]
      simp [B, Finset.card_product, Fintype.card_piFinset]
end

theorem liftCondition_155 : LiftCondition_170 := by
  intro G G' hG hLogLeZ hC hV hS s
  have hg := hG.1
  have hitImpl : ∀ {i j : ℕ}, i ≤ j → G^[i] s ≤ G^[j] s := fun h => powBoundInProof_6 hg h le_rfl
  have hs : ∀ i, s ≤ G^[i] s := fun i => hitImpl (Nat.zero_le i)
  have hsG : s + 2 ≤ G s := addBound_28 hg s
  have hlift : ∀ {i y : ℕ}, y ≤ G^[i] s → i ≤ 99 → y ≤ G' s := fun h hi => (h.trans (hitImpl hi)).trans (hG.2 s)
  refine ⟨G^[4] s, ?_, hlift le_rfl (by norm_num), ?_⟩
  · have depCondition_6 : G^[1] s ≤ G^[4] s := hitImpl (by norm_num)
    change s + 2 ≤ G^[1] s at hsG
    omega
  intro n Q X E _ _ z x hQ hL hn hx hgen compElim_2 hNormStrictBound hptImpl
  have hgen' : ∀ {e : ℕ}, e ≤ G^[5] s → X.FilterCondition z e := fun h => filterCondition_2 (hlift h (by norm_num)) hgen
  have hN : Q.N ≤ s := hx.1
  have hxs : ∀ p, AlgOfSize s X.τ (x p) := hx.2
  have hQs : 2 * Q.N + Q.A + Q.r + Q.q + Q.W + Q.E ≤ s := hQ.1
  have hCardIdentity_14 : 2 * G s ≤ G^[2] s := by
    have := (addLePow_232 hg (i := 1) (b := s) (x := G s) (y := G s) le_rfl le_rfl).1
    simpa [two_mul] using this
  have liftInProof_38 : G (G s) ≤ G^[4] s := hitImpl (i := 2) (by norm_num)
  have hVs := mvPolynomialIdentity_3 hV hn (hgen' (hitImpl (i := 1) (by norm_num))) hxs
  have hIsPointEqBy : Q.IsPointInProof x := by
    obtain ⟨h0, l, hl⟩ := hptImpl
    refine ⟨fun i => (hVs (Q.eqn i)).2 (hQ.2 i).1 (h0 i), l, fun h => hl ?_⟩
    rw [← (hVs _).1, h, valueEqZero_200]
  have mvPolynomialInProof_1025 : ∀ p, ∃ P : MvPolynomial (Option (Fin n)) ℤ, Bounded (G s) P ∧
      aeval (fun o : Option (Fin n) => o.elim (x p) X.τ) P = 0 ∧
      aeval (fun o : Option (Fin n) => o.elim (x p) X.τ) (pderiv none P) ≠ 0 :=
    fun p => hLogLeZ.2.2.2.2.2.2.1 X.indepInProof_4 s (x p) (hxs p)
  have hMvPolynomialBoundedDegree_2 : ∀ p, ∃ P : MvPolynomial (Option (Fin n)) ℤ, Bounded (G s) P ∧
      aeval (fun o : Option (Fin n) => o.elim (z.val (x p)) (z.val ∘ X.τ)) P = 0 ∧
      aeval (fun o : Option (Fin n) => o.elim (z.val (x p)) (z.val ∘ X.τ)) (pderiv none P) ≠ 0 := by
    intro p
    obtain ⟨P, hb, h0, h1⟩ := mvPolynomialInProof_1025 p
    exact ⟨P, hb, aevalIdentity_519 hV (by omega) (by omega)
      (hgen' ((powBoundInProof_753 hg hCardIdentity_14).trans (hitImpl (by norm_num)))) (algOfSize (by omega) (hxs p)) hb h0 h1⟩
  have hMvPolynomialIdentity_14 : Q.CardNatAbsCondition (G s) := sizeBound_2 (by omega) hQ
  have hAddSubgroupDistinct : n ≤ G s := by omega
  have hform : ∀ S c, Q.SmoothMatrixMembershipCondition x S c → ∀ l, AlgOfSize (G^[2] s) X.τ (c l) :=
    fun S c h => hS (G s) n Q X.K X.τ x hMvPolynomialIdentity_14 hL hAddSubgroupDistinct hIsPointEqBy mvPolynomialInProof_1025 S c h
  refine ⟨hIsPointEqBy, ?_, ?_, ?_, ?_, ?_⟩
  ·
    intro L' _ ρ w ⟨b, hb⟩
    have : CharZero L' := charZero_of_injective_ringHom ρ.injective
    obtain ⟨c, -, hc⟩ := algOfSizeEqB hS ρ x hMvPolynomialIdentity_14 hL hAddSubgroupDistinct (isPointGt ρ hIsPointEqBy)
      (fun p => let ⟨P, hP, h0, h1⟩ := mvPolynomialInProof_1025 p; ⟨P, hP, aevalIdentity_707 ρ h0 h1⟩) liftInProof_38
      (fun y hy => compElim_2 L' ρ y hy) hb
    refine ⟨(w.1, c ∘ Sum.inl), ⟨c ∘ Sum.inr, ?_⟩, evalIdentity_11 ρ w hc⟩
    exact injectiveMapZero_2 ρ x (by rw [Sum.elim_comp_inl_inr]; exact hc) hb
  ·
    intro L' _ ρ w ⟨b, hb⟩
    have : CharZero L' := charZero_of_injective_ringHom ρ.injective
    obtain ⟨c, -, hc⟩ := algOfSizeEqB hS (ρ ∘ z.val) x hMvPolynomialIdentity_14 hL hAddSubgroupDistinct (isPointGt ρ hptImpl)
      (fun p => let ⟨P, hP, h0, h1⟩ := hMvPolynomialBoundedDegree_2 p; ⟨P, hP, aevalIdentity_707 ρ h0 h1⟩) liftInProof_38
      (fun y hy => hNormStrictBound L' ρ y hy) hb
    refine ⟨(w.1, z.val ∘ (c ∘ Sum.inl)), ⟨z.val ∘ (c ∘ Sum.inr), ?_⟩, evalIdentity_11 (ρ ∘ z.val) w hc⟩
    refine injectiveMapZero_2 ρ (z.val ∘ x) ?_ hb
    rw [← Sum.comp_elim, Sum.elim_comp_inl_inr]
    exact hc
  ·
    have hn2 : Fintype.card X.indepInProof_4.τ ≤ G^[2] s := by
      show Fintype.card (Fin n) ≤ G^[2] s
      rw [Fintype.card_fin]; exact hn.trans (hs 2)
    obtain ⟨hfin, hcard⟩ := hC X.indepInProof_4 (G^[2] s) hn2
    refine (encardLeNcard hfin fun w hw p => ?_).trans ?_
    · obtain ⟨b, hb⟩ := hw
      exact hform w.1 _ hb (Sum.inl p)
    have h3 : G (G^[2] s) ≤ G^[3] s := powBoundInProof_753 hg le_rfl
    have hpowImpl : {f | AlgOfSize (G^[2] s) X.τ f}.ncard ^ Q.N ≤ G^[4] s :=
      (Nat.pow_le_pow_left (hcard.trans h3) _).trans (addLePow_232 hg le_rfl (hN.trans (hs 3))).2.2
    have hmul : Q.r * {f | AlgOfSize (G^[2] s) X.τ f}.ncard ^ Q.N ≤ G' s :=
      hlift (addLePow_232 hg (i := 4) ((by omega : Q.r ≤ s).trans (hs 4)) hpowImpl).2.1 (by norm_num)
    exact_mod_cast hmul
  ·
    ext ⟨S, w⟩
    constructor
    · rintro ⟨b, hb⟩
      obtain ⟨c, hcs, hc⟩ := algOfSizeEqB hS z.val x hMvPolynomialIdentity_14 hL hAddSubgroupDistinct hptImpl hMvPolynomialBoundedDegree_2 liftInProof_38
        (fun y hy => hNormStrictBound E (RingHom.id E) y hy) hb
      refine ⟨(S, c ∘ Sum.inl), ⟨c ∘ Sum.inr, fun i => ?_⟩, (evalIdentity_11 z.val (S, w) hc).symm⟩
      have hw : ∀ l, AlgOfSize (G^[4] s) X.τ (Sum.elim x c l) := by
        rintro (p | l)
        · exact algOfSize (hs 4) (hxs p)
        · exact hcs l
      have hV4 := mvPolynomialIdentity_3 hV (hn.trans (hs 4)) (hgen' (powBoundInProof_753 hg le_rfl)) hw (Q.bindEqAdd S i)
      rw [Sum.elim_comp_inl_inr]
      refine hV4.2 (boundedDegree (hs 4) ((hQ.2 i).2 S).1) ?_
      rw [Sum.comp_elim, hc]
      exact hb i
    · rintro ⟨⟨S', w'⟩, ⟨b, hb⟩, he⟩
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 he
      refine ⟨z.val ∘ b, fun i => ?_⟩
      have hw : ∀ l, AlgOfSize (G^[2] s) X.τ (Sum.elim x (Sum.elim w' b) l) := by
        rintro (p | l)
        · exact algOfSize (hs 2) (hxs p)
        · exact hform S' _ hb l
      have hV2 := mvPolynomialIdentity_3 hV (hn.trans (hs 2)) (hgen' ((powBoundInProof_753 hg (i := 2) le_rfl).trans (hitImpl (by norm_num)))) hw
        (Q.bindEqAdd S' i)
      simp only [Sum.comp_elim] at hV2
      rw [← hV2.1, hb i, valueEqZero_200]
  ·
    rintro w ⟨b, hb⟩
    have hw : ∀ p, AlgOfSize (G^[2] s) X.τ (w.2 p) := fun p => hform w.1 _ hb (Sum.inl p)
    refine ⟨⟨hN.trans (hs 4), fun p => algOfSize (hitImpl (by norm_num)) (hw p)⟩, ?_⟩
    intro p hp
    have hpos : 0 < Q.wt p := hL.weights.2.2 p hp
    have hdvd : Q.wt p ∣ (Q.W : ℤ) := hL.weights.2.1 p hpos.ne'
    have hle : Q.wt p ≤ Q.W := Int.le_of_dvd (by have := hL.weights.1; omega) hdvd
    obtain ⟨k, hk⟩ : ∃ k : ℕ, Q.wt p = k := ⟨(Q.wt p).toNat, (Int.toNat_of_nonneg hpos.le).symm⟩
    have hk0Impl : 0 < k := by omega
    have mulIdentity_8 : k ≤ G^[2] s := (by omega : k ≤ s).trans (hs 2)
    let ρ := algebraMap X.K (AlgebraicClosure X.K)
    obtain ⟨y, hy, hysImpl⟩ := sIdentity_4 ρ hk0Impl (hw p)
    have hmkImpl : G^[2] s * k ≤ G^[3] s := (addLePow_232 hg (i := 2) le_rfl mulIdentity_8).2.1
    have hbound : G^[2] s + G^[2] s * k ≤ G^[4] s := (addLePow_232 hg (i := 3) (hitImpl (by norm_num)) hmkImpl).1
    obtain ⟨a, ha, hTsupportEqBallSubsetBall⟩ := compElim_2 (AlgebraicClosure X.K) ρ y (algOfSize hbound hysImpl)
    refine ⟨a, ha, ?_⟩
    rw [hk, zpow_natCast]
    apply ρ.injective
    rw [map_pow]
    exact (congrArg (· ^ k) hTsupportEqBallSubsetBall).trans hy

end Arithmetic.MilnorWood.Cone
