module
public import P.EffectiveFaltingsCosets.HypersurfaceApproximation.DepIndep
public import P.EffectiveFaltingsCosets.HypersurfaceApproximation.AevalIdentity
public import P.EffectiveFaltingsCosets.HypersurfaceApproximation.AlgebraMapEqS
public import P.EffectiveFaltingsCosets.HypersurfaceApproximation.AevalEqZero2
public import P.EffectiveFunctionFields.DivisorialForms.BoundedDegree
public import P.EffectiveFaltingsCosets.EffectiveSpecialisation.AlgebraicClosureIntermediateField
public import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply
public import P.EffectiveFaltingsCosets.TorsionFrobeniusBounds.HcardHclos

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
namespace AlgebraMapCondition_3
open MvPolynomial Arithmetic.V.EffectiveForm

private theorem fMembership_8 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded g P) :
    Bounded g' P := (boundedDegree_2 σ σ g g' P P).1 h hP

private theorem boundedDegreeRename_11 {σ τ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (f : σ → τ) (hP : Bounded g P) :
    Bounded g (rename f P) := (boundedDegree_2 σ τ g g P P).2.2.2.2.2.2.2.2.2.1 hP f

private theorem boundedDegreePderiv_2 {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (i : σ) (hP : Bounded g P) :
    Bounded (2 * g) (pderiv i P) := (boundedDegree_2 σ σ g g P P).2.2.2.2.2.2.2.2.1 hP i

private theorem filterLeC_3 {σ : Type} {g : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded g P) (hQ : Bounded g Q) :
    Bounded (g + 1) (P - Q) := by
  rw [sub_eq_add_neg]
  exact (boundedDegree_2 σ σ g g P (-Q)).2.2.2.2.2.1 hP ((boundedDegree_2 σ σ g g Q Q).2.2.2.2.1 hQ)

private theorem boundedDegree_88 {σ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded g P) (hQ : Bounded g' Q) :
    Bounded (g + g') (P * Q) := (boundedDegree_2 σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

private theorem boundedDegreeMvPolynomial_102 {σ : Type} (i : σ) : Bounded 1 (MvPolynomial.X i : MvPolynomial σ ℤ) :=
  (boundedDegree_2 σ σ 0 0 0 0).2.2.1 i

private theorem boundedDegreeMembership_6 {σ τ : Type} {g : ℕ} (s : Finset τ) (f : τ → MvPolynomial σ ℤ)
    (hf : ∀ i ∈ s, Bounded g (f i)) : Bounded (g + s.card) (∑ i ∈ s, f i) :=
  ((boundedDegree_2 σ τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 s f hf).1

private theorem boundedDegreeAeval_4 {σ τ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded g P)
    (f : σ → MvPolynomial τ ℤ) (hf : ∀ i, Bounded g' (f i)) : Bounded (g + g * g') (aeval f P) :=
  (boundedDegree_2 σ τ g g' P P).2.2.2.2.2.2.2.2.2.2.2.1 hP f hf

private theorem addLePow_198 {G : ℕ → ℕ} (hG : ValuationCondition G) (m a : ℕ) (ha : a ≤ G (G m)) :
    2 + 2 * (2 * G (G m) + 1 + a) ≤ G^[50] m := by
  obtain ⟨-, -, -, hmono, hclImpl, h9Impl, -⟩ := iterateSuccPos G hG
  have hβ : G (G m) ≤ G^[3] m := hmono 2 3 m m (by norm_num) le_rfl
  have h7 : 7 ≤ G^[3] m := le_trans (by norm_num) (h9Impl m)
  have hmul : 7 * G^[3] m ≤ G^[4] m := (hclImpl 3 m 7 (G^[3] m) h7 le_rfl).2.1
  have h4 : G^[4] m ≤ G^[50] m := hmono 4 50 m m (by norm_num) le_rfl
  have h10Impl := h9Impl m
  have h5 : 2 + 2 * (2 * G (G m) + 1 + a) ≤ 7 * G^[3] m := by omega
  exact h5.trans (hmul.trans h4)

private theorem aevalIdentity_89 {σ A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (z : σ → A)
    (h : MvPolynomial σ ℤ) : aeval (fun i => f (z i)) h = f (aeval z h) := by
  induction h using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

private theorem aevalIdentity_69 {σ κ Ω : Type} [CommRing κ] [CommRing Ω] [Algebra κ Ω] (W : σ → Ω)
    (h : MvPolynomial σ ℤ) : aeval W (MvPolynomial.map (Int.castRingHom κ) h) = aeval W h := by
  induction h using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p i hp => rw [map_mul, map_mul, map_mul, hp, map_X, aeval_X, aeval_X]

private theorem aevalIdentity_67 {γ k A σ : Type} [Field k] [CommRing A] [Algebra k A] (c : γ → k) (z : σ → A)
    (Q : MvPolynomial (γ ⊕ σ) ℤ) :
    aeval z (aeval (Sum.elim (fun j => C (c j)) X) Q : MvPolynomial σ k) =
      aeval (Sum.elim (fun j => algebraMap k A (c j)) z) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => cases i <;> simp [hp]

private theorem pderivEqAeval_8 {γ k σ : Type} [Field k] [DecidableEq σ] (c : γ → k) (Q : MvPolynomial (γ ⊕ σ) ℤ)
    (j : σ) : pderiv j (aeval (Sum.elim (fun j => C (c j)) X) Q : MvPolynomial σ k) =
      aeval (Sum.elim (fun j => C (c j)) X) (pderiv (Sum.inr j) Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    cases i with
    | inl i => simp [hp, Derivation.leibniz, pderiv_X]
    | inr i =>
      simp only [map_mul, aeval_X, Sum.elim_inr, Derivation.leibniz, hp, pderiv_X, smul_eq_mul, Pi.single_apply]
      by_cases h : j = i
      · subst h; simp
      · simp [h, Ne.symm h]

variable {g : ℕ} {γ k : Type} [Fintype γ] [Field k] [CharZero k] {c : γ → k} {r : ℕ} {ι : Type}
  {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : LogForms ρ} {K : Type} [Field K] [CharZero K] [Algebra k K]
  {o : Fin (r + 1)} {ξ : Fin (r + 1) → K} {Φ : ω.DerivDerivationVolumeMinorData o ξ} {U : Finset γ} {T : Finset (Fin (r + 1))}

private theorem aevalMemAdjoin {O : ValuationSubring K} (hk : ∀ a, algebraMap k K a ∈ O) {x : Fin (r + 1) → K}
    (hx : ∀ l, x l ∈ O) (p : MvPolynomial (Fin (r + 1)) k) : aeval x p ∈ O := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using hk a
  | add p q hp hq => simpa using add_mem hp hq
  | mul_X p i hp => simpa using mul_mem hp (hx i)

private theorem valuationEqOne_119 {O : ValuationSubring K} (hk : ∀ a, algebraMap k K a ∈ O) {a : k} (ha : a ≠ 0) :
    O.valuation (algebraMap k K a) = 1 := by
  have h1 := (O.valuation_le_one_iff _).mpr (hk a)
  have h2 := (O.valuation_le_one_iff _).mpr (hk a⁻¹)
  refine le_antisymm h1 ?_
  have : O.valuation (algebraMap k K a) * O.valuation (algebraMap k K a⁻¹) = 1 := by
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ ha, map_one, map_one]
  calc (1 : _) = O.valuation (algebraMap k K a) * O.valuation (algebraMap k K a⁻¹) := this.symm
    _ ≤ O.valuation (algebraMap k K a) := mul_le_of_le_one_right' h2

private theorem algOfSize_42 {G : ℕ → ℕ} (hT : BallEtaleSizedIteratesData G) (hΦ : Φ.GenCardCondition g c U T) {b : Fin (r + 1)} (hb : ξ b ≠ 0)
    (i : Fin Φ.n) (l : Fin (r + 1)) : AlgOfSize (G (g + 2)) (depInProof_14 c U ξ T) (Φ.D i (ξ l / ξ b)) := by
  have hg : 1 ≤ g := by have := hΦ.2.1; omega
  let v : Fin (r + 1) ⊕ Fin (r + 1) → K := Sum.elim ξ fun j => Φ.D i (ξ j)
  have hvImpl : ∀ j, AlgOfSize (g + 2) (depInProof_14 c U ξ T) (v j) := by
    rintro (j | j)
    · exact algOfSize (by omega) (hΦ.2.2.2.2.2.2 j).1
    · exact algOfSize (by omega) ((hΦ.2.2.2.2.2.2 j).2 i)
  have hnum : Bounded (g + 2) (MvPolynomial.X (Sum.inr l) * MvPolynomial.X (Sum.inl b) -
      MvPolynomial.X (Sum.inl l) * MvPolynomial.X (Sum.inr b) : MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) ℤ) :=
    fMembership_8 (by omega) (filterLeC_3 (boundedDegree_88 (boundedDegreeMvPolynomial_102 _) (boundedDegreeMvPolynomial_102 _)) (boundedDegree_88 (boundedDegreeMvPolynomial_102 _) (boundedDegreeMvPolynomial_102 _)))
  have hden : Bounded (g + 2) (MvPolynomial.X (Sum.inl b) * MvPolynomial.X (Sum.inl b) :
      MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) ℤ) := fMembership_8 (by omega) (boundedDegree_88 (boundedDegreeMvPolynomial_102 _) (boundedDegreeMvPolynomial_102 _))
  have hq : QuotOfSize (g + 2) v (Φ.D i (ξ l / ξ b)) := by
    refine ⟨_, _, hnum, hden, ?_, ?_⟩
    · simpa [v] using mul_ne_zero hb hb
    · have h := Derivation.leibniz_div (Φ.D i) (ξ l) (ξ b)
      simp only [v, map_sub, map_mul, aeval_X, Sum.elim_inl, Sum.elim_inr]
      rw [h]
      simp only [smul_eq_mul]
      field_simp
  exact (hT.1.2.1 (depIndep hΦ) (g + 2) _).1 v _ hvImpl hq

theorem aevalEqMvPolynomial (G G' G'' : ℕ → ℕ) (hJImpl : ClosedConditionDimCondition 1 G G') (hJ' : ClosedConditionDimCondition 1 G' G'') (hT : BallEtaleSizedIteratesData G) (hC : MvPolynomialCardCondition_14 G)
    (hL : CharZeroCardCondition_2 G G') {g : ℕ} {γ k : Type} [Fintype γ] [Field k] [CharZero k] {c : γ → k} {r : ℕ} {ι : Type}
    {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : LogForms ρ} {K : Type} [Field K] [CharZero K] [Algebra k K]
    {o : Fin (r + 1)} {ξ : Fin (r + 1) → K} (Φ : ω.DerivDerivationVolumeMinorData o ξ) {U : Finset γ} {T : Finset (Fin (r + 1))}
    (hΦ : Φ.GenCardCondition g c U T) {b : Fin (r + 1)} (hb : ξ b ≠ 0)
    (d : Fin Φ.n → Fin (r + 1) → MvPolynomial (Fin (r + 1)) k)
    (hd : ∀ i l, Φ.D i (ξ l / ξ b) = aeval (fun j => ξ j / ξ b) (d i l))
    (O : ValuationSubring K) (hk : ∀ a, algebraMap k K a ∈ O) (hx : ∀ l, ξ l / ξ b ∈ O)
    {ι' : Type} [Fintype ι'] (τ : ι' → MvPolynomial (Fin (r + 1)) k) (hCardLeG : Fintype.card ι' ≤ g)
    (tendstoAtTop_25 : ∀ i, AlgOfSize (G' g) (depInProof_14 c U ξ T) (aeval (fun l => ξ l / ξ b) (τ i)))
    (hτ : ∀ i, O.valuation (aeval (fun l => ξ l / ξ b) (τ i)) < 1) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra k L) (X : Fin (r + 1) → L) (N : ℕ)
      (R : Fin N → MvPolynomial (Fin (r + 1)) k),
      (∀ p : MvPolynomial (Fin (r + 1)) k, aeval (fun l => ξ l / ξ b) p = 0 → aeval X p = 0) ∧
      (∀ p : MvPolynomial (Fin (r + 1)) k, aeval X p = 0 → O.valuation (aeval (fun l => ξ l / ξ b) p) < 1) ∧
      (∀ i, aeval X (τ i) = 0) ∧
      (∀ l, AlgOfSize (G'^[9] g) (depInProof_14 c U ξ T) (aeval (fun j => ξ j / ξ b) (R l)) ∧ aeval X (R l) = 0) ∧
      (∀ V : Fin (r + 1) → L, (∀ l, ∑ j, aeval X (pderiv j (R l)) * V j = 0) →
        ∀ p : MvPolynomial (Fin (r + 1)) k, aeval X p = 0 → ∑ j, aeval X (pderiv j p) * V j = 0) ∧
      ∀ F : MvPolynomial (Fin N × Fin Φ.n) ℤ, Bounded 2 F →
        O.valuation (aeval (fun q => Φ.D q.2 (aeval (fun j => ξ j / ξ b) (R q.1))) F) < 1 →
        aeval (fun q => ∑ j, aeval X (pderiv j (R q.1)) * aeval X (d q.2 j)) F = 0 := by
  classical
  set x : Fin (r + 1) → K := fun l => ξ l / ξ b with hxdef
  have differentiableAtInProof_33 : ValuationCondition G := hJImpl.1
  let w : γ ⊕ (Fin (r + 1) ⊕ ((Fin Φ.n × Fin (r + 1)) ⊕ ι')) → K :=
    Sum.elim (fun j => algebraMap k K (c j))
      (Sum.elim x (Sum.elim (fun q => Φ.D q.1 (x q.2)) fun j => aeval x (τ j)))
  have hwO : ∀ i, w i ∈ O := by
    rintro (j | l | q | j)
    · exact hk _
    · exact hx l
    · show Φ.D q.1 (x q.2) ∈ O
      rw [show Φ.D q.1 (x q.2) = aeval x (d q.1 q.2) from hd q.1 q.2]
      exact aevalMemAdjoin hk hx _
    · exact aevalMemAdjoin hk hx (τ j)
  let hOMembership_4 : _ → O := fun i => ⟨w i, hwO i⟩
  let submoduleInProof_41 := fun i => IsLocalRing.residue O (hOMembership_4 i)
  have hres : ∀ h : MvPolynomial (γ ⊕ (Fin (r + 1) ⊕ ((Fin Φ.n × Fin (r + 1)) ⊕ ι'))) ℤ, aeval submoduleInProof_41 h = 0 ↔ O.valuation (aeval w h) < 1 := by
    intro h
    rw [show aeval submoduleInProof_41 h = IsLocalRing.residue O (aeval hOMembership_4 h) from aevalIdentity_89 _ _ h,
      IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]
    rw [show ((aeval hOMembership_4 h : O) : K) = aeval w h from (aevalIdentity_89 O.subtype hOMembership_4 h).symm]
  haveI : CharZero (IsLocalRing.ResidueField O) := by
    let f : k →+* IsLocalRing.ResidueField O :=
      (IsLocalRing.residue O).comp ((algebraMap k K).codRestrict O.toSubring hk)
    letI := f.toAlgebra
    exact charZero_of_injective_algebraMap f.injective
  have hAddEqLeSelfPow : g + 2 ≤ G' g := (Nat.le_self_pow (by omega) (g + 2)).trans (hJ'.1.2 g)
  have hCardEqBy_40 : Fintype.card (γ ⊕ (Fin (r + 1) ⊕ ((Fin Φ.n × Fin (r + 1)) ⊕ ι'))) ≤ G' g := by
    have hn : Φ.n ≤ ω.g := by simpa using Φ.independent.fintype_card_le_finrank
    have h1 := hΦ.2.1
    have h2 : (g + 2) ^ 2 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have h3 := hJ'.1.2 g
    have h4 : Φ.n * (r + 1) ≤ g * g := Nat.mul_le_mul (by omega) (by omega)
    have h5 : (g + 2) ^ 2 = g * g + 4 * g + 4 := by ring
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    omega
  have hFInProof : G g ≤ G' g := le_trans (differentiableAtInProof_33.1 ((iterateSuccPos G differentiableAtInProof_33).1 g).le) (powBoundLe_2 hJImpl g)
  have hG2Impl : G (g + 2) ≤ G' g :=
    (differentiableAtInProof_33.1 ((Nat.le_self_pow (by omega) (g + 2)).trans (differentiableAtInProof_33.2 g))).trans (powBoundLe_2 hJImpl g)
  have hAlgOfSizeEqHsize : ∀ i, AlgOfSize (G' g + Fintype.card (γ ⊕ (Fin (r + 1) ⊕ ((Fin Φ.n × Fin (r + 1)) ⊕ ι'))))
      (depInProof_14 c U ξ T) (w i) := by
    have hg1 : G' g ≤ G' g + Fintype.card (γ ⊕ (Fin (r + 1) ⊕ ((Fin Φ.n × Fin (r + 1)) ⊕ ι'))) :=
      Nat.le_add_right _ _
    rintro (j | l | q | j)
    · exact algOfSize (by omega) (algOfSizeDep hΦ j)
    · exact algOfSize (hFInProof.trans hg1) (algOfSizeDep_2 hT hΦ hb l)
    · exact algOfSize (hG2Impl.trans hg1) (algOfSize_42 hT hΦ hb q.1 q.2)
    · exact algOfSize hg1 (tendstoAtTop_25 j)
  set g' := G' g + Fintype.card (γ ⊕ (Fin (r + 1) ⊕ ((Fin Φ.n × Fin (r + 1)) ⊕ ι'))) with hg'
  obtain ⟨m, Ω, _, _, _, W, IsAlgClosedRangeCondition, hgm, realInProof_59, hWx, hTB, hWs, hAevalNeZero_3⟩ := hL g' _ _ submoduleInProof_41 (by omega)
  haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap (IsLocalRing.ResidueField O) Ω).injective
  have hAevalIdentity_229 : ∀ h : MvPolynomial _ ℤ, aeval W h = 0 → aeval submoduleInProof_41 h = 0 := fun h hh => by
    have := hWx (MvPolynomial.map (Int.castRingHom (IsLocalRing.ResidueField O)) h) (by rwa [aevalIdentity_69])
    rwa [aevalIdentity_69] at this
  have hAevalIdentity_180 : ∀ h : MvPolynomial _ ℤ, Bounded (G^[50] m) h → aeval submoduleInProof_41 h = 0 → aeval W h = 0 :=
    fun h hb h0 => by_contra fun hNeInProof => hAevalNeZero_3 h hb hNeInProof h0
  have hAevalIdentity_127 : ∀ h : MvPolynomial _ ℤ, Bounded (G^[50] m) h → O.valuation (aeval w h) < 1 → aeval W h = 0 :=
    fun h hb hvImpl => hAevalIdentity_180 h hb ((hres h).2 hvImpl)
  have hWBound : Specialises w W := by
    have monicInProof_33 : G g' ≤ G^[50] m := by
      have := (iterateSuccPos G differentiableAtInProof_33).2.2.2.1 1 50 g' m (by norm_num) hgm
      simpa using this
    refine hC (depIndep hΦ) g' _ w ⟨?_, by omega, ?_⟩ Ω W fun h hh hw0 =>
      hAevalIdentity_127 h (ValuationConditionPointCondition.boundedDegree monicInProof_33 hh)
        (by have hHrEqHw : aeval w h = 0 := hw0; rw [hHrEqHw, map_zero]; exact zero_lt_one)
    · show Fintype.card (U ⊕ T) ≤ g'
      have h1 := hΦ.2.1
      have h2 : U.card ≤ Fintype.card γ := Finset.card_le_univ U
      have h3 : T.card ≤ r + 1 := (Finset.card_le_univ T).trans (by simp)
      simp only [Fintype.card_sum, Fintype.card_coe]
      omega
    · exact hAlgOfSizeEqHsize
  have hc₁ : Specialises c fun j => W (Sum.inl j) := fun h hh => by
    have h1 : aeval w (rename Sum.inl h) = 0 := by
      rw [aeval_rename]
      exact (aevalIdentity_89 (algebraMap k K) c h).trans (by rw [hh, map_zero])
    have := hWBound _ h1
    rwa [aeval_rename] at this
  have hc₂ : Specialises (fun j => W (Sum.inl j)) c := fun h hh => by
    have h1 : aeval W (rename Sum.inl h) = 0 := by rw [aeval_rename]; exact hh
    have h2 := (hres _).1 (hAevalIdentity_229 _ h1)
    rw [aeval_rename, show w ∘ Sum.inl = fun j => algebraMap k K (c j) from rfl,
      aevalIdentity_89 (algebraMap k K) c h] at h2
    by_contra hNeInProof
    rw [valuationEqOne_119 hk hNeInProof] at h2
    exact lt_irrefl _ h2
  obtain ⟨ψ, hψ⟩ := algebraMapEqS hΦ.1 hc₁ hc₂
  letI : Algebra k Ω := ψ.toAlgebra
  have hAnalyticAtEqContDiffAtImplicit : ∀ a, algebraMap k Ω a = ψ a := fun _ => rfl
  set X : Fin (r + 1) → Ω := fun l => W (Sum.inr (Sum.inl l)) with hAlgebraMapEqEval
  let finiteIndexInProof_64 : γ ⊕ Fin (r + 1) → γ ⊕ (Fin (r + 1) ⊕ ((Fin Φ.n × Fin (r + 1)) ⊕ ι')) :=
    Sum.elim Sum.inl fun l => Sum.inr (Sum.inl l)
  have hAevalIdentity_166 : ∀ Q : MvPolynomial (γ ⊕ Fin (r + 1)) ℤ, aeval w (rename finiteIndexInProof_64 Q) = aeval (Sum.elim (fun j => algebraMap k K (c j)) x) Q := fun Q => by
    rw [aeval_rename]
    exact congrArg (fun f => aeval f Q) (funext fun v => by cases v <;> rfl)
  have hAevalIdentity_177 : ∀ Q : MvPolynomial (γ ⊕ Fin (r + 1)) ℤ, aeval W (rename finiteIndexInProof_64 Q) = aeval (Sum.elim (fun j => algebraMap k Ω (c j)) X) Q := fun Q => by
    rw [aeval_rename]
    refine congrArg (fun f => aeval f Q) (funext fun v => ?_)
    cases v with
    | inl j => exact (hψ j).symm
    | inr l => rfl
  have hclear : ∀ p : MvPolynomial (Fin (r + 1)) k, ∃ (e : MvPolynomial γ ℤ) (Q : MvPolynomial (γ ⊕ Fin (r + 1)) ℤ),
      aeval c e ≠ 0 ∧ algebraMap k K (aeval c e) * aeval x p = aeval w (rename finiteIndexInProof_64 Q) ∧
        algebraMap k Ω (aeval c e) * aeval X p = aeval W (rename finiteIndexInProof_64 Q) := by
    intro p
    obtain ⟨e, Q, he, hQ⟩ := aevalIdentity_49 hΦ.1 p
    refine ⟨e, Q, he, ?_, ?_⟩
    · have := congrArg (aeval x) hQ
      rwa [map_mul, aeval_C, aevalIdentity_67, ← hAevalIdentity_166] at this
    · have := congrArg (aeval X) hQ
      rwa [map_mul, aeval_C, aevalIdentity_67, ← hAevalIdentity_177] at this
  have hAevalEqAlgebraMap_20 : ∀ e : MvPolynomial γ ℤ, aeval W (rename Sum.inl e) = algebraMap k Ω (aeval c e) := fun e => by
    rw [aeval_rename, hAnalyticAtEqContDiffAtImplicit, ← aevalIdentity_89 ψ c e]
    exact congrArg (fun f => aeval f e) (funext fun j => (hψ j).symm)
  have hAevalEqAlgebraMap_18 : ∀ e : MvPolynomial γ ℤ, aeval w (rename Sum.inl e) = algebraMap k K (aeval c e) := fun e => by
    rw [aeval_rename]
    exact aevalIdentity_89 (algebraMap k K) c e
  have hkeyImpl : ∀ (p : MvPolynomial (Fin (r + 1)) k) i, w i = aeval x p → W i = aeval X p := by
    intro p i hi
    obtain ⟨e, Q, he, hxQ, hCoeffEqConstantCoeff⟩ := hclear p
    have h0 : aeval w (rename Sum.inl e * MvPolynomial.X i - rename finiteIndexInProof_64 Q) = 0 := by
      rw [map_sub, map_mul, hAevalEqAlgebraMap_18, aeval_X, hi, hxQ, sub_self]
    have h1 := hWBound _ h0
    rw [map_sub, map_mul, hAevalEqAlgebraMap_20, aeval_X, ← hCoeffEqConstantCoeff, sub_eq_zero] at h1
    exact mul_left_cancel₀ ((map_ne_zero _).mpr he) h1
  have ha : ∀ p : MvPolynomial (Fin (r + 1)) k, aeval x p = 0 → aeval X p = 0 := by
    intro p hp
    obtain ⟨e, Q, he, hxQ, hCoeffEqConstantCoeff⟩ := hclear p
    rw [hp, mul_zero] at hxQ
    have := hWBound _ hxQ.symm
    rw [← hCoeffEqConstantCoeff] at this
    exact (mul_eq_zero.mp this).resolve_left ((map_ne_zero _).mpr he)
  have hbmImpl : ∀ p : MvPolynomial (Fin (r + 1)) k, aeval X p = 0 → O.valuation (aeval x p) < 1 := by
    intro p hp
    obtain ⟨e, Q, he, hxQ, hCoeffEqConstantCoeff⟩ := hclear p
    rw [hp, mul_zero] at hCoeffEqConstantCoeff
    have := (hres _).1 (hAevalIdentity_229 _ hCoeffEqConstantCoeff.symm)
    rwa [← hxQ, map_mul, valuationEqOne_119 hk he, one_mul] at this
  have hXMembership_2 : ∀ j, aeval X (τ j) = 0 := by
    intro j
    rw [← hkeyImpl (τ j) (Sum.inr (Sum.inr (Sum.inr j))) rfl]
    have hMeasurableConstIdentity : 1 ≤ G^[50] m := by
      obtain ⟨-, -, -, hmono, -, h9Impl, -⟩ := iterateSuccPos G differentiableAtInProof_33
      have := hmono 3 50 m m (by norm_num) le_rfl
      have := h9Impl m
      omega
    have := hAevalIdentity_127 (MvPolynomial.X (Sum.inr (Sum.inr (Sum.inr j))))
      (fMembership_8 hMeasurableConstIdentity (boundedDegreeMvPolynomial_102 _)) (by simpa [w] using hτ j)
    simpa using this
  have cardInProof_132 : ∀ i l, W (Sum.inr (Sum.inr (Sum.inl (i, l)))) = aeval X (d i l) :=
    fun i l => hkeyImpl (d i l) _ (hd i l)
  have hcU : AlgebraicIndependent ℚ fun j : U => c j := by
    have h := hΦ.2.2.2.2.1.comp Sum.inl Sum.inl_injective
    exact AlgebraicIndependent.of_comp (algebraMap k K).toRatAlgHom h
  set Z : U → Ω := fun j => W (Sum.inl (j : γ)) with spaceInProof_38
  have hAlgebraicIndependentEqBy_10 : AlgebraicIndependent ℚ Z := by
    have h := hcU.map' (f := ψ.toRatAlgHom) ψ.injective
    convert h using 1
    funext j
    exact (hψ j).symm
  have hZc : ∀ j, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range Z)) (algebraMap k Ω (c j)) := by
    intro j
    obtain ⟨H, hH0, boundedDegree_138, hH⟩ := hΦ.2.2.2.2.2.1 j
    have h1 : AlgOfSize g Z (algebraMap k Ω (c j)) := by
      refine ⟨H, hH0, boundedDegree_138, ?_⟩
      have hfunImpl : (fun o : Option U => o.elim (algebraMap k Ω (c j)) Z) =
          fun o => ψ (o.elim (c j) fun j' : U => c j') := funext fun v => by
        cases v with
        | none => rfl
        | some j' => exact (hψ j').symm
      rw [hfunImpl, aevalIdentity_89, hH, map_zero]
    exact IsAlgebraic.tower_top_of_subalgebra_le (IntermediateField.algebra_adjoin_le_adjoin ℚ _)
      (CharZeroCardCondition_2.isAlgebraicIntermediateField hAlgebraicIndependentEqBy_10 h1)
  obtain ⟨B, hB, hBmax⟩ : ∃ B : Finset (Fin (r + 1)), AlgebraicIndependent ℚ (Sum.elim Z fun t : B => X (t : Fin (r + 1))) ∧
      ∀ l : Fin (r + 1), l ∉ B → ¬ AlgebraicIndependent ℚ fun o : Option (U ⊕ B) => o.elim (X l) (Sum.elim Z fun t : B => X (t : Fin (r + 1))) := by
    classical
    let S := (Finset.univ : Finset (Finset (Fin (r + 1)))).filter
      fun B : Finset (Fin (r + 1)) => AlgebraicIndependent ℚ (Sum.elim Z fun t : B => X (t : Fin (r + 1)))
    have h0 : (∅ : Finset (Fin (r + 1))) ∈ S := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hinj : Function.Injective
          (Sum.elim id fun t : (∅ : Finset (Fin (r + 1))) => absurd t.2 (Finset.notMem_empty _) : U ⊕ _ → U) := by
        rintro (a | ⟨a, ha⟩) (b | ⟨b, hb⟩) h
        · exact congrArg _ h
        · exact absurd hb (Finset.notMem_empty _)
        · exact absurd ha (Finset.notMem_empty _)
        · exact absurd ha (Finset.notMem_empty _)
      convert hAlgebraicIndependentEqBy_10.comp _ hinj using 1
      funext v
      rcases v with j | ⟨t, ht⟩
      · rfl
      · exact absurd ht (Finset.notMem_empty _)
    obtain ⟨B, hBS, hBmax⟩ := Finset.exists_max_image S Finset.card ⟨_, h0⟩
    refine ⟨B, (Finset.mem_filter.mp hBS).2, fun l hl hind => ?_⟩
    have hinsImpl : insert l B ∈ S := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      let φ : U ⊕ (insert l B : Finset (Fin (r + 1))) → Option (U ⊕ B) := Sum.elim (fun j => some (Sum.inl j))
        fun t => if h : (t : Fin (r + 1)) = l then none
          else some (Sum.inr ⟨t, (Finset.mem_insert.mp t.2).resolve_left h⟩)
      have hφ : Function.Injective φ := by
        rintro (a | ⟨a, ha⟩) (b | ⟨b, hb⟩) h
        · simpa [φ] using h
        · by_cases hb' : b = l <;> simp [φ, hb'] at h
        · by_cases ha' : a = l <;> simp [φ, ha'] at h
        · by_cases ha' : a = l <;> by_cases hb' : b = l
          · subst ha'; subst hb'; rfl
          · simp [φ, ha', hb'] at h
          · simp [φ, ha', hb'] at h
          · simp only [φ, Sum.elim_inr, ha', hb', dite_false, Option.some.injEq, Sum.inr.injEq, Subtype.mk.injEq] at h
            subst h
            rfl
      convert hind.comp φ hφ using 1
      funext v
      rcases v with j | ⟨t, ht⟩
      · rfl
      · by_cases h : t = l
        · subst h
          simp [φ]
        · simp [φ, h]
    have := hBmax _ hinsImpl
    rw [Finset.card_insert_of_notMem hl] at this
    omega
  haveI : IsScalarTower ℚ (IsLocalRing.ResidueField O) Ω := IsScalarTower.of_algebraMap_eq fun q => by simp
  have hAlgebraicIndependentEqRestrict_4 : AlgebraicIndependent ℚ fun t : IsAlgClosedRangeCondition => W t := hTB.1.restrictScalars (algebraMap ℚ _).injective
  let E₁ : FieldCharZeroCharZeroQuotData := { K := Ω, τ := IsAlgClosedRangeCondition, y := fun t : IsAlgClosedRangeCondition => W t, indep := hAlgebraicIndependentEqRestrict_4 }
  have hcardm : Fintype.card (γ ⊕ (Fin (r + 1) ⊕ ((Fin Φ.n × Fin (r + 1)) ⊕ ι'))) ≤ m := by omega
  have hrel : ∀ l, ∃ P : MvPolynomial (Option (U ⊕ B)) ℤ, Bounded (G (G m)) P ∧
      aeval (fun o : Option (U ⊕ B) => o.elim (X l) (Sum.elim Z fun t : B => X (t : Fin (r + 1)))) P = 0 ∧ (l ∉ B →
      aeval (fun o : Option (U ⊕ B) => o.elim (X l) (Sum.elim Z fun t : B => X (t : Fin (r + 1)))) (pderiv none P) ≠ 0) := by
    intro l
    by_cases hl : l ∈ B
    · exact ⟨0, (boundedDegree_2 (Option (U ⊕ B)) (Option (U ⊕ B)) (G (G m)) 0 0 0).2.1, map_zero _, fun h => absurd hl h⟩
    · have hCardinalEqCard : Fintype.card E₁.τ ≤ m := by
        show Fintype.card IsAlgClosedRangeCondition ≤ m
        rw [Fintype.card_coe]
        exact (Finset.card_le_univ IsAlgClosedRangeCondition).trans hcardm
      have hCardEqBy_163 : Fintype.card (Option (U ⊕ B)) ≤ m := by
        have h1 := hΦ.2.1
        have h2 : U.card ≤ Fintype.card γ := Finset.card_le_univ U
        have h3 : B.card ≤ r + 1 := (Finset.card_le_univ B).trans (by simp)
        simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_coe]
        omega
      have hDepPos_3 := hT.1.2.2.1 E₁ m (Option (U ⊕ B)) (fun o => o.elim (X l) (Sum.elim Z fun t : B => X (t : Fin (r + 1))))
        ⟨hCardinalEqCard, hCardEqBy_163, fun o => by
          rcases o with _ | (j | t)
          · exact hWs _
          · exact hWs _
          · exact hWs _⟩ (hBmax l hl)
      let E₂ : FieldCharZeroCharZeroQuotData := { K := Ω, τ := U ⊕ B, y := Sum.elim Z fun t : B => X (t : Fin (r + 1)), indep := hB }
      obtain ⟨P, hPb, hP0, hP1⟩ := hT.1.2.2.2.2.2.2.1 E₂ (G m) (X l) hDepPos_3
      exact ⟨P, hPb, hP0, fun _ => hP1⟩
  choose R' hBmaxInProof hMapInjectiveDistinct hPowEqLeCeil using hrel
  let f : Fin (r + 1) → Option (U ⊕ B) → γ ⊕ Fin (r + 1) := fun l o =>
    o.elim (Sum.inr l) (Sum.elim (fun j => Sum.inl (j : γ)) fun t => Sum.inr (t : Fin (r + 1)))
  let mvPolynomialRename_17 : Fin (r + 1) → MvPolynomial (γ ⊕ Fin (r + 1)) ℤ := fun l => rename (f l) (R' l)
  let R : Fin (r + 1) → MvPolynomial (Fin (r + 1)) k :=
    fun l => aeval (Sum.elim (fun j => C (c j)) MvPolynomial.X) (mvPolynomialRename_17 l)
  have maxNonnegative_9 : ∀ l (Q : MvPolynomial (Option (U ⊕ B)) ℤ),
      aeval (Sum.elim (fun j => algebraMap k Ω (c j)) X) (rename (f l) Q) =
        aeval (fun o : Option (U ⊕ B) => o.elim (X l) (Sum.elim Z fun t : B => X (t : Fin (r + 1)))) Q := by
    intro l Q
    rw [aeval_rename]
    refine congrArg (fun F => aeval F Q) (funext fun o => ?_)
    rcases o with _ | (j | t)
    · rfl
    · exact hψ j
    · rfl
  have commuteInProof_57 : ∀ l, aeval X (R l) = 0 := fun l => by
    rw [aevalIdentity_67, maxNonnegative_9]
    exact hMapInjectiveDistinct l
  have hIsWeightedHomogeneousGtOne : ∀ l, aeval x (R l) = aeval w (rename finiteIndexInProof_64 (mvPolynomialRename_17 l)) := fun l => by
    rw [aevalIdentity_67, hAevalIdentity_166]
  have hpd : ∀ l j, pderiv j (R l) = aeval (Sum.elim (fun j => C (c j)) MvPolynomial.X) (pderiv (Sum.inr j) (mvPolynomialRename_17 l)) :=
    fun l j => pderivEqAeval_8 c (mvPolynomialRename_17 l) j
  have hf_inj : ∀ l, l ∉ B → Function.Injective (f l) := by
    intro l hl
    rintro (_ | (u₁ | ⟨u₁, hu₁⟩)) (_ | (lamSubmodule | ⟨lamSubmodule, hu₂⟩)) h
    · rfl
    · simp [f] at h
    · simp only [f, Option.elim_none, Option.elim_some, Sum.elim_inr, Sum.inr.injEq] at h
      exact absurd (h ▸ hu₂) hl
    · simp [f] at h
    · simp only [f, Option.elim_some, Sum.elim_inl, Sum.inl.injEq] at h
      rw [Subtype.ext h]
    · simp [f] at h
    · simp only [f, Option.elim_none, Option.elim_some, Sum.elim_inr, Sum.inr.injEq] at h
      exact absurd (h ▸ hu₁) hl
    · simp [f] at h
    · simp only [f, Option.elim_some, Sum.elim_inr, Sum.inr.injEq] at h
      obtain rfl := h
      rfl
  have hInsertNotMem : ∀ l, l ∉ B → ∀ j, j ∉ insert l B → pderiv j (R l) = 0 := by
    intro l hl j hj
    rw [hpd, pderiv_eq_zero_of_notMem_vars, map_zero]
    intro hvImpl
    obtain ⟨o, -, ho⟩ := Finset.mem_image.mp (vars_rename (f l) (R' l) hvImpl)
    rcases o with _ | (j' | ⟨t, ht⟩)
    · simp only [f, Option.elim_none, Sum.inr.injEq] at ho
      exact hj (ho ▸ Finset.mem_insert_self _ _)
    · simp [f] at ho
    · simp only [f, Option.elim_some, Sum.elim_inr, Sum.inr.injEq] at ho
      exact hj (ho ▸ Finset.mem_insert_of_mem ht)
  have hR₁ : ∀ l, l ∉ B → aeval X (pderiv l (R l)) ≠ 0 := by
    intro l hl
    rw [hpd, aevalIdentity_67, show (Sum.inr l : γ ⊕ Fin (r + 1)) = f l none from rfl,
      pderiv_rename (hf_inj l hl), maxNonnegative_9]
    exact hPowEqLeCeil l hl
  have hByIdentity_857 : g' ≤ G (G m) := by
    have h1 := (iterateSuccPos G differentiableAtInProof_33).1 m
    have h2 := (iterateSuccPos G differentiableAtInProof_33).1 (G m)
    omega
  have hG3 : G (G (G m)) ≤ G'^[9] g := by
    obtain ⟨-, -, -, hmono, -, -, -⟩ := iterateSuccPos G differentiableAtInProof_33
    obtain ⟨-, -, -, hSubmoduleIdentity_8, hcl', -, -⟩ := iterateSuccPos G' hJ'.1
    have h1 : G (G (G m)) ≤ G' g' := le_trans (hmono 3 50 m m (by norm_num) le_rfl) realInProof_59
    have h2 : g' ≤ G'^[2] g := by
      rw [hg']
      exact (hcl' 1 g (G' g) _ le_rfl hCardEqBy_40).1
    have h3 : G' g' ≤ G'^[3] g := hJ'.1.1 h2
    have h4 : G'^[3] g ≤ G'^[9] g := hSubmoduleIdentity_8 3 9 g g (by norm_num) le_rfl
    omega
  have hAlgOfSizeEqBy_40 : ∀ l, AlgOfSize (G'^[9] g) (depInProof_14 c U ξ T) (aeval x (R l)) := by
    intro l
    have hRb : Bounded (G (G m)) (rename finiteIndexInProof_64 (mvPolynomialRename_17 l)) := boundedDegreeRename_11 finiteIndexInProof_64 (boundedDegreeRename_11 (f l) (hBmaxInProof l))
    have h1 : Bounded (G (G m)) (1 : MvPolynomial (γ ⊕ (Fin (r + 1) ⊕ ((Fin Φ.n × Fin (r + 1)) ⊕ ι'))) ℤ) := by
      simpa using (boundedDegree_2 (γ ⊕ (Fin (r + 1) ⊕ ((Fin Φ.n × Fin (r + 1)) ⊕ ι'))) Unit (G (G m)) 0 0 0).2.2.2.1 1
        (Nat.one_le_two_pow)
    have hq := ((hT.1.2.1 (depIndep hΦ) (G (G m)) _).1 w (aeval x (R l))
      (fun i => algOfSize hByIdentity_857 (hAlgOfSizeEqHsize i)) ⟨rename finiteIndexInProof_64 (mvPolynomialRename_17 l), 1, hRb, h1, by simp, by rw [map_one]; exact (one_mul (aeval x (R l))).trans (hIsWeightedHomogeneousGtOne l)⟩)
    exact algOfSize hG3 hq
  refine ⟨Ω, inferInstance, inferInstance, X, r + 1, R, ha, hbmImpl, hXMembership_2, fun l => ⟨hAlgOfSizeEqBy_40 l, commuteInProof_57 l⟩, ?_, ?_⟩
  · intro V hV p hp
    exact aevalEqZero_66 hΦ.1 Z hZc hB R hInsertNotMem (fun l _ => commuteInProof_57 l) hR₁ V (fun l _ => hV l) p hp
  · intro F hF hvImpl
    let s : Fin (r + 1) × Fin Φ.n → MvPolynomial (γ ⊕ (Fin (r + 1) ⊕ ((Fin Φ.n × Fin (r + 1)) ⊕ ι'))) ℤ :=
      fun q => ∑ j, rename finiteIndexInProof_64 (pderiv (Sum.inr j) (mvPolynomialRename_17 q.1)) * MvPolynomial.X (Sum.inr (Sum.inr (Sum.inl (q.2, j))))
    have hMulMemAdjoin : ∀ q : Fin (r + 1) × Fin Φ.n, aeval w (s q) = Φ.D q.2 (aeval x (R q.1)) := by
      intro q
      have hD := FiniteOfAlgebraicIndependentOreTheory.mvPolynomialIdentity_18 ((Φ.D q.2).restrictScalars ℤ)
        (Sum.elim (fun j => algebraMap k K (c j)) x) (mvPolynomialRename_17 q.1)
      rw [Fintype.sum_sum_type] at hD
      simp only [Sum.elim_inl, Sum.elim_inr, Derivation.coe_restrictScalars, Derivation.map_algebraMap, smul_zero,
        Finset.sum_const_zero, zero_add, smul_eq_mul] at hD
      rw [show aeval x (R q.1) = aeval (Sum.elim (fun j => algebraMap k K (c j)) x) (mvPolynomialRename_17 q.1) from
        aevalIdentity_67 c x (mvPolynomialRename_17 q.1)]
      refine Eq.trans ?_ hD.symm
      simp only [s, map_sum, map_mul, aeval_X, hAevalIdentity_166, mul_zero, Finset.sum_const_zero, zero_add]
      rfl
    have hsWImpl : ∀ q : Fin (r + 1) × Fin Φ.n,
        aeval W (s q) = ∑ j, aeval X (pderiv j (R q.1)) * aeval X (d q.2 j) := by
      intro q
      simp only [s, map_sum, map_mul, aeval_X, hAevalIdentity_177, hpd, aevalIdentity_67]
      exact Finset.sum_congr rfl fun j _ => by rw [cardInProof_132]
    have modelInProof_49 : Bounded (G^[50] m) (aeval s F) := by
      have hβ : ∀ q : Fin (r + 1) × Fin Φ.n, Bounded (2 * G (G m) + 1 + (r + 1)) (s q) := fun q => by
        have h := boundedDegreeMembership_6 Finset.univ (fun j : Fin (r + 1) => rename finiteIndexInProof_64 (pderiv (Sum.inr j) (mvPolynomialRename_17 q.1)) *
          MvPolynomial.X (Sum.inr (Sum.inr (Sum.inl (q.2, j))))) fun j _ =>
          boundedDegree_88 (boundedDegreeRename_11 finiteIndexInProof_64 (boundedDegreePderiv_2 _ (boundedDegreeRename_11 (f q.1) (hBmaxInProof q.1)))) (boundedDegreeMvPolynomial_102 _)
        simpa using h
      refine fMembership_8 ?_ (boundedDegreeAeval_4 hF s hβ)
      have hr : r + 1 ≤ G (G m) := by
        have h1 := hΦ.2.1
        have h2 := (iterateSuccPos G differentiableAtInProof_33).1 m
        have h3 := (iterateSuccPos G differentiableAtInProof_33).1 (G m)
        omega
      exact addLePow_198 differentiableAtInProof_33 m (r + 1) hr
    have hcomp : ∀ (A : Type) [CommRing A] (z : γ ⊕ (Fin (r + 1) ⊕ ((Fin Φ.n × Fin (r + 1)) ⊕ ι')) → A),
        aeval z (aeval s F) = aeval (fun q => aeval z (s q)) F := fun A _ z => by
      rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    have h1 : O.valuation (aeval w (aeval s F)) < 1 := by
      rw [hcomp, show (fun q => aeval w (s q)) = fun q => Φ.D q.2 (aeval x (R q.1)) from funext hMulMemAdjoin]
      exact hvImpl
    have h2 := hAevalIdentity_127 (aeval s F) modelInProof_49 h1
    rwa [hcomp, show (fun q => aeval W (s q)) = fun q => ∑ j, aeval X (pderiv j (R q.1)) * aeval X (d q.2 j)
      from funext hsWImpl] at h2


end AlgebraMapCondition_3
end Corollaries.LogCotangent
