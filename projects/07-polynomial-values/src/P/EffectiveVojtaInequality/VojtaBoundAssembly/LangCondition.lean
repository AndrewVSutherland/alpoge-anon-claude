module

public import P.EffectiveVojtaInequality.VojtaBoundAssembly.ArithmeticEffectiveFormCondition
public import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply
public import P.EffectiveFunctionFields.DivisorialForms.BoundedDegree
public import P.EffectiveVojtaInequality.VojtaBoundAssembly.NotAlgebraicIndependent
public import P.EffectiveFaltingsCosets.EffectiveSpecialisation.ExistsLogHeightMvPolynomial

@[expose] public section

noncomputable section
namespace Arithmetic.V.EffectiveForm.LangImpl
open AbcStatement NumberField Height MvPolynomial Module

private theorem boundedDegree {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded g P)
    (hg : g ≤ g') : Bounded g' P :=
  ⟨hP.1.trans hg, hP.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

private theorem boundedDegreeMvPolynomial_2 {σ : Type} (g : ℕ) : Bounded g (1 : MvPolynomial σ ℤ) := by
  simp [Bounded, Nat.one_le_two_pow]

private theorem algOfSize {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ}
    (h : AlgOfSize g y x) (hg : g ≤ g') : AlgOfSize g' y x := by
  obtain ⟨H, hH, hb, hx⟩ := h
  exact ⟨H, hH, boundedDegree hb hg, hx⟩

private theorem boundedDegree_3 {σ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded g P)
    (hQ : Bounded g' Q) : Bounded (g + g') (P * Q) := by
  obtain ⟨-, -, -, -, -, -, h, -⟩ := boundedDegree_2 σ σ g g' P Q
  exact h hP hQ

private theorem boundedDegreeMembership_3 {σ τ : Type} {g : ℕ} (s : Finset τ) (f : τ → MvPolynomial σ ℤ)
    (hf : ∀ i ∈ s, Bounded g (f i)) : Bounded (s.card * g) (∏ i ∈ s, f i) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := boundedDegree_2 σ τ g g 0 0
  exact (h s f hf).2

private theorem optionEquivLeftInProof {σ : Type} {g : ℕ} {R : MvPolynomial (Option σ) ℤ}
    (hR : Bounded g R) : NatDegreeBoundedDegreeCondition g (optionEquivLeft ℤ σ R) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := boundedDegree_2 σ σ g g 0 0
  exact h R hR

private theorem aevalEqOptionEquivLeft_2 {σ A : Type} [CommRing A] (a : A) (v : σ → A)
    (P : MvPolynomial (Option σ) ℤ) :
    aeval (fun o : Option σ => o.elim a v) P =
      (optionEquivLeft ℤ σ P).eval₂ (aeval v).toRingHom a := by
  induction P using MvPolynomial.induction_on with
  | C r => rw [optionEquivLeft_C, Polynomial.eval₂_C]; simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p o hp => cases o <;> simp [hp, optionEquivLeft_X_none, optionEquivLeft_X_some]

private theorem aevalNeZero_4 {τ K : Type} [Field K] [CharZero K] {y : τ → K}
    (hy : AlgebraicIndependent ℚ y) {c : MvPolynomial τ ℤ} (hc : c ≠ 0) : aeval y c ≠ 0 := by
  intro h
  rw [← MvPolynomial.aeval_map_algebraMap ℚ] at h
  refine hc (map_injective _ (algebraMap ℤ ℚ).injective_int ?_)
  rw [algebraicIndependent_iff.1 hy _ h, map_zero]

private theorem aevalIdentity_93 {ι K F : Type} [Field K] [Field F] (z : PointImpl K F) (w : ι → K)
    (hw : ∀ l, w l ∈ z.A) (Q : MvPolynomial ι ℤ) :
    aeval w Q ∈ z.A ∧ z.val (aeval w Q) = aeval (z.val ∘ w) Q := by
  classical
  set ψ : MvPolynomial ι ℤ →+* z.A := eval₂Hom (Int.castRingHom z.A) fun l => ⟨w l, hw l⟩
  have h1 : z.A.subtype.comp ψ = (aeval w).toRingHom :=
    ringHom_ext (fun r => by simp [ψ]) fun l => by simp [ψ]
  have h2 : z.φ.comp ψ = (aeval (z.val ∘ w)).toRingHom :=
    ringHom_ext (fun r => by simp [ψ]) fun l => by simp [ψ, PointImpl.val, hw l]
  have e : aeval w Q = ψ Q := (congrArg (· Q) h1).symm
  have hmem : aeval w Q ∈ z.A := e ▸ (ψ Q).2
  refine ⟨hmem, ?_⟩
  rw [PointImpl.val, dite_eq_left hmem, show (⟨aeval w Q, hmem⟩ : z.A) = ψ Q from Subtype.ext e]
  exact congrArg (· Q) h2

private theorem valueEqZero_2 {K F : Type} [Field K] [Field F] (z : PointImpl K F) : z.val 0 = 0 := by
  rw [PointImpl.val, dite_eq_left z.A.zero_mem]
  exact map_zero z.φ

private theorem algebraMapInProof_2 {K F : Type} [Field K] [Field F] (z : PointImpl K F) {a b : K}
    (ha : a ∈ z.A) (hb : b ∈ z.A) : z.val (a * b) = z.val a * z.val b := by
  rw [PointImpl.val, dite_eq_left (z.A.mul_mem ha hb), PointImpl.val, dite_eq_left ha, PointImpl.val,
    dite_eq_left hb, ← map_mul]
  rfl

private theorem valuationNeZero {K F : Type} [Field K] [Field F] (z : PointImpl K F) {a : K} (ha : a ≠ 0)
    (h : a ∈ z.A) (h' : a⁻¹ ∈ z.A) : z.val a ≠ 0 := by
  have e := congrArg z.φ (show (⟨a, h⟩ : z.A) * ⟨a⁻¹, h'⟩ = 1 from Subtype.ext (mul_inv_cancel₀ ha))
  rw [map_mul, map_one] at e
  rw [PointImpl.val, dite_eq_left h]
  exact left_ne_zero_of_mul_eq_one e

private theorem heightLeFinrank_6 {F : Type} [Field F] [AdmissibleAbsValues F] {N : ℕ}
    (v : Fin N → F) (i j : Fin N) : logHeight₁ (v i / v j) ≤ logHeight v := by
  rw [logHeight₁_div_eq_logHeight,
    show (![v i, v j] : Fin 2 → F) = v ∘ ![i, j] by ext k; fin_cases k <;> rfl]
  exact logHeight_comp_le _ _

private theorem aevalIdentity_769 {σ K : Type} [Field K] {N : ℕ} (x : σ → K) (f : Fin (N + 1) → K)
    (a b : Fin (N + 1) → MvPolynomial σ ℤ)
    (hab : ∀ i, aeval x (b i) * (f i / f 0) = aeval x (a i)) (i : Fin (N + 1)) :
    (∏ j, aeval x (b j)) / f 0 * f i = aeval x (a i * ∏ j ∈ Finset.univ.erase i, b j) := by
  rw [map_mul, map_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← hab i]
  ring

theorem langCondition : LangCondition_6 := by
  intro G G' hG hL hEvalGtElim hR g P T f logHeightInProof_8 hind hq
  classical
  have hFInProof := hG.1
  obtain ⟨phiInProof_4, toSInProof, integralNormalizationInProof, -, -, -, -, -, valuationCondition_92, -⟩ := hL
  let E : FieldCharZeroCharZeroQuotData := { K := P.K, τ := Fin P.n, y := P.x ∘ T, indep := logHeightInProof_8.2.1 }
  set ρ : Fin P.n → P.K := fun i => f i.succ / f 0 with hρ
  have hxs : ∀ l, AlgOfSize g E.y (P.x l) := logHeightInProof_8.2.2.1
  have hLogEqS : ∀ i, AlgOfSize (G^[1] g) E.y (ρ i) := fun i =>
    (toSInProof E g (Fin (P.M + 1))).1 P.x (ρ i) hxs (hq i.succ)
  choose a b ha hb hb0Impl hab using hq
  set p : Fin (P.n + 1) → MvPolynomial (Fin (P.M + 1)) ℤ :=
    fun i => a i * ∏ j ∈ Finset.univ.erase i, b j with hp
  set q : P.K := (∏ j, aeval P.x (b j)) / f 0 with circleMapInProof_6
  have hqf : ∀ i, q * f i = aeval P.x (p i) := aevalIdentity_769 P.x f a b hab
  have hn : P.n ≤ P.M + 1 := by
    simpa using Fintype.card_le_of_injective T logHeightInProof_8.2.1.injective.of_comp
  have hg1 : g ≤ G^[1] g := hFInProof.bLePow 1 g
  have hn1 : P.n + 1 ≤ G^[1] g := by have := hFInProof.addBound_4 g; have := logHeightInProof_8.1; simp; omega
  have hM1 : P.M + 1 ≤ G^[1] g := by have := hFInProof.addBound_4 g; have := logHeightInProof_8.1; simp; omega
  have hn0Impl : P.n ≤ G^[1] g := (Nat.le_succ _).trans hn1
  have hcard3 : P.n + (P.M + 1) + 1 ≤ G^[3] g :=
    hFInProof.add_memInProof (hFInProof.add_memInProof hn0Impl hM1) ((by omega : 1 ≤ P.M + 1).trans (hFInProof.up hM1 (by norm_num)))
  have hpb : ∀ i, Bounded (G^[3] g) (p i) := fun i => by
    refine boundedDegree (boundedDegree_3 (ha i) (boundedDegreeMembership_3 _ _ fun j _ => hb j)) ?_
    have hc : (Finset.univ.erase i).card ≤ G^[1] g := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
        Nat.add_sub_cancel]
      exact hn0Impl
    exact hFInProof.add_memInProof (hFInProof.up hg1 (by norm_num)) (hFInProof.mulLeMax hc hg1)
  have hDepPos_3 : ∀ l, ∃ R : MvPolynomial (Option (Fin P.n)) ℤ, R ≠ 0 ∧ Bounded (G^[2] g) R ∧
      aeval (fun o : Option (Fin P.n) => o.elim (P.x l) ρ) R = 0 := fun l => by
    refine integralNormalizationInProof E (G^[1] g) (Option (Fin P.n)) _ ⟨?_, ?_, ?_⟩ ?_
    · exact (Fintype.card_fin _).trans_le hn0Impl
    · simpa using hn1
    · rintro (_ | i)
      exacts [algOfSize (hxs l) hg1, hLogEqS i]
    · intro hi
      refine Arithmetic.V.LastSumUnivCastSuccTheory.notAlgebraicIndependent_2 P.aevalEqPolynomial (Fin.cons (P.x l) ρ) ?_
      have e : (Fin.cons (P.x l) ρ : Fin (P.n + 1) → P.K) =
          (fun o : Option (Fin P.n) => o.elim (P.x l) ρ) ∘ finSuccEquiv P.n := by
        ext k
        refine Fin.cases ?_ (fun i => ?_) k <;> simp
      rw [e]
      exact hi.comp _ (finSuccEquiv P.n).injective
  choose R hR0Impl hRb castAddInProof_7 using hDepPos_3
  set c : Fin (P.M + 1) → MvPolynomial (Fin P.n) ℤ :=
    fun l => (optionEquivLeft ℤ (Fin P.n) (R l)).leadingCoeff with hc
  have hc0 : ∀ l, c l ≠ 0 := fun l =>
    Polynomial.leadingCoeff_ne_zero.2 (by simpa using hR0Impl l)
  have hcs : ∀ l, AlgOfSize (G^[4] g) E.y (aeval ρ (c l))⁻¹ := fun l => by
    have h1 : AlgOfSize (G^[3] g) E.y (aeval ρ (c l)) :=
      (toSInProof E (G^[2] g) (Fin P.n)).1 ρ _
        (fun i => algOfSize (hLogEqS i) (hFInProof.powLeSize (by norm_num) le_rfl))
        ⟨c l, 1, (optionEquivLeftInProof (hRb l)).2 _, boundedDegreeMvPolynomial_2 _, by simp, by simp⟩
    exact (phiInProof_4 E _ _ _ h1 h1).2.2.2.1
  have hAlgOfSizeEqBy_29 : AlgOfSize (G^[5] g) E.y (aeval P.x (p 0))⁻¹ := by
    have h1 : AlgOfSize (G^[4] g) E.y (aeval P.x (p 0)) :=
      (toSInProof E (G^[3] g) (Fin (P.M + 1))).1 P.x _
        (fun l => algOfSize (hxs l) (hFInProof.bLePow 3 g))
        ⟨p 0, 1, hpb 0, boundedDegreeMvPolynomial_2 _, by simp, by simp⟩
    exact (phiInProof_4 E _ _ _ h1 h1).2.2.2.1
  set 𝒢 : Finset P.K := insert (aeval P.x (p 0))⁻¹
    (Finset.univ.image ρ ∪ Finset.univ.image fun l => (aeval ρ (c l))⁻¹) with h𝒢
  have naturalInProof_44 : Field.FormsNcardCondition (G^[5] g) E.y 𝒢 := by
    refine ⟨?_, ?_⟩
    · have hcard : 𝒢.card ≤ P.n + (P.M + 1) + 1 :=
        (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ((Finset.card_union_le _ _).trans
          (Nat.add_le_add (Finset.card_image_le.trans (by simp))
            (Finset.card_image_le.trans (by simp)))) 1)
      exact hcard.trans (hFInProof.up hcard3 (by norm_num))
    · intro w hw
      rw [Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_image] at hw
      rcases hw with rfl | ⟨i, -, rfl⟩ | ⟨l, -, rfl⟩
      · exact hAlgOfSizeEqBy_29
      · exact algOfSize (hLogEqS i) (hFInProof.powLeSize (by norm_num) le_rfl)
      · exact algOfSize (hcs l) (hFInProof.powLeSize (by norm_num) le_rfl)
  obtain ⟨h, coneInProof_47, hhx, hptImpl⟩ := hEvalGtElim E (G^[5] g) (Fin (P.M + 1)) P.x 𝒢
    ⟨(Fintype.card_fin _).trans_le (hFInProof.up hn0Impl (by norm_num)),
      (Fintype.card_fin _).trans_le (hFInProof.up hM1 (by norm_num)),
      fun l => algOfSize (hxs l) (hFInProof.bLePow 5 g)⟩ P.hIntermediateFieldEqTop naturalInProof_44
  obtain ⟨H, hH0, boundedDegree_138, cardFinset⟩ := valuationCondition_92 E (G^[6] g) (Fin (P.M + 1)) P.x T h rfl
    (fun l => algOfSize (hxs l) (hFInProof.bLePow 6 g)) coneInProof_47 hhx
  refine ⟨p, q, fun i => ⟨boundedDegree (hpb i) (hG.le le_rfl (by norm_num)), hqf i⟩, ?_⟩
  intro F _ _ y hy
  by_cases hhy : aeval y h = 0
  · exact Or.inl ⟨H, hH0, boundedDegree boundedDegree_138 (hG.le (i := 7) le_rfl (by norm_num)), cardFinset F y hy hhy⟩
  right
  obtain ⟨z, hHbmax, hzx⟩ := hptImpl F y hy hhy
  have hxA : ∀ l, P.x l ∈ z.A := fun l => (hzx l).1
  have hvalImpl : ∀ Q, z.val (aeval P.x Q) = aeval y Q := fun Q => by
    rw [(aevalIdentity_93 z P.x hxA Q).2]
    exact congrArg (aeval · Q) (funext fun l => (hzx l).2)
  have hMem_27 : ∀ i, ρ i ∈ z.A := fun i =>
    hHbmax _ (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem _
      (Finset.mem_univ i))))
  have hCNotMemAdjoin : ∀ l, (aeval ρ (c l))⁻¹ ∈ z.A := fun l =>
    hHbmax _ (Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _
      (Finset.mem_univ l))))
  set pyImpl : Fin (P.n + 1) → F := fun i => aeval y (p i) with hpy
  have valuationInProof_90 : ∀ i, logHeight₁ (z.val (ρ i)) ≤ logHeight pyImpl := fun i => by
    have rEqZero : f 0 ≠ 0 := fun h0 => by
      have h := hind.transcendental i
      rw [show ρ i = 0 by simp [hρ, h0]] at h
      exact h isAlgebraic_zero
    have hp0 : aeval P.x (p 0) ≠ 0 := by
      rw [← hqf 0]
      exact mul_ne_zero (div_ne_zero (Finset.prod_ne_zero_iff.2 fun j _ => hb0Impl j) rEqZero) rEqZero
    have hrel : aeval P.x (p 0) * ρ i = aeval P.x (p i.succ) := by
      rw [← hqf 0, ← hqf i.succ, hρ]
      field_simp
    have hAevalIdentityIdentity_22 := (aevalIdentity_93 z P.x hxA (p 0)).1
    have hu0 : pyImpl 0 ≠ 0 := by
      rw [show pyImpl 0 = aeval y (p 0) from rfl, ← hvalImpl]
      exact valuationNeZero z hp0 hAevalIdentityIdentity_22 (hHbmax _ (Finset.mem_insert_self _ _))
    have e : z.val (ρ i) = pyImpl i.succ / pyImpl 0 := by
      rw [eq_div_iff hu0, show pyImpl i.succ = aeval y (p i.succ) from rfl,
        show pyImpl 0 = aeval y (p 0) from rfl, ← hvalImpl, ← hvalImpl, ← hrel, algebraMapInProof_2 z hAevalIdentityIdentity_22 (hMem_27 i),
        mul_comm]
    rw [e]
    exact heightLeFinrank_6 pyImpl i.succ 0
  have oneLeExpExp : ∀ l, ht (y l) ≤ G (G^[2] g) * (1 + ∑ i, ht (z.val (ρ i))) := fun l => by
    have hzAImpl : ∀ o : Option (Fin P.n), o.elim (P.x l) ρ ∈ z.A := by
      rintro (_ | i)
      exacts [hxA l, hMem_27 i]
    have hAevalIdentity_32 := (aevalIdentity_93 z _ hzAImpl (R l)).2
    rw [castAddInProof_7 l, valueEqZero_2] at hAevalIdentity_32
    have e : z.val ∘ (fun o : Option (Fin P.n) => o.elim (P.x l) ρ) =
        fun o => o.elim (y l) (z.val ∘ ρ) := by
      funext o
      cases o <;> simp [(hzx l).2]
    rw [e, aevalEqOptionEquivLeft_2] at hAevalIdentity_32
    refine hR (G^[2] g) F (Fin P.n) (z.val ∘ ρ) (y l) _ (optionEquivLeftInProof (hRb l))
      ⟨(optionEquivLeft ℤ (Fin P.n) (R l)).natDegree, ?_⟩ hAevalIdentity_32.symm
    have hvImpl := aevalIdentity_93 z ρ hMem_27 (c l)
    change aeval (z.val ∘ ρ) (c l) ≠ 0
    rw [← hvImpl.2]
    exact valuationNeZero z (aevalNeZero_4 hind (hc0 l)) hvImpl.1 (hCNotMemAdjoin l)
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hL0Impl : 0 ≤ logHeight pyImpl := logHeight_nonneg _
  set fEqFinrank : ℝ := (G (G^[2] g) : ℝ) with hC3
  have hC3 : 0 ≤ fEqFinrank := Nat.cast_nonneg _
  have hcoord : ∀ l, logHeight₁ (y l) ≤ fEqFinrank * (finrank ℚ F + P.n * logHeight pyImpl) := fun l => by
    have h2 : ∑ i, ht (z.val (ρ i)) ≤ P.n * (logHeight pyImpl / finrank ℚ F) :=
      (Finset.sum_le_sum fun i _ => div_le_div_of_nonneg_right (valuationInProof_90 i) hd.le).trans
        (by simp)
    have h3 : logHeight₁ (y l) = finrank ℚ F * ht (y l) := by
      rw [ht]; field_simp
    rw [h3]
    calc (finrank ℚ F : ℝ) * ht (y l)
        ≤ finrank ℚ F * (fEqFinrank * (1 + P.n * (logHeight pyImpl / finrank ℚ F))) :=
          mul_le_mul_of_nonneg_left ((oneLeExpExp l).trans
            (mul_le_mul_of_nonneg_left (by linarith) hC3)) hd.le
      _ = fEqFinrank * (finrank ℚ F + P.n * logHeight pyImpl) := by field_simp
  have hconst : (P.M + 1) * (P.n + 1) * G (G^[2] g) ≤ G' g := by
    have h4 : (P.M + 1) * (P.n + 1) ≤ G^[4] g :=
      hFInProof.mulLeMax (hFInProof.up hM1 (by norm_num : 1 ≤ 3)) (hFInProof.up hn1 (by norm_num : 1 ≤ 3))
    have h3 : G (G^[2] g) ≤ G^[4] g :=
      hFInProof.up (Function.iterate_succ_apply' G 2 g).ge (by norm_num : 3 ≤ 4)
    exact hG.le (hFInProof.mulLeMax h4 h3) (by norm_num : 5 ≤ 99)
  calc logHeight y ≤ ∑ l, logHeight₁ (y l) := Arithmetic.V.LastSumUnivCastSuccTheory.heightBound_2 y
    _ ≤ ∑ _l : Fin (P.M + 1), fEqFinrank * (finrank ℚ F + P.n * logHeight pyImpl) :=
      Finset.sum_le_sum fun l _ => hcoord l
    _ = (P.M + 1) * fEqFinrank * (finrank ℚ F + P.n * logHeight pyImpl) := by simp; ring
    _ ≤ (P.M + 1) * fEqFinrank * ((P.n + 1) * (finrank ℚ F + logHeight pyImpl)) :=
      mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    _ = ((P.M + 1) * (P.n + 1) * G (G^[2] g) : ℕ) * (finrank ℚ F + logHeight pyImpl) := by
      push_cast; ring
    _ ≤ G' g * (finrank ℚ F + logHeight pyImpl) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hconst) (by positivity)

end Arithmetic.V.EffectiveForm.LangImpl
