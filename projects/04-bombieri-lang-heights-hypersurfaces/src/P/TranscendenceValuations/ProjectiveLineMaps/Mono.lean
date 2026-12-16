import P.TranscendenceValuations.ProjectiveLineMaps.HcoordEach

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ProjectiveLineDynamics
namespace M
open Polynomial ProjectiveLineDynamics.mvPolynomialInProof_2
open scoped Classical

variable {K : Type} [Field K] {de : ℕ}

def mono (de k : ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 k + Finsupp.single 1 (de - k)

@[simp] theorem monoEqSubmodule_2 (de k : ℕ) : mono de k 0 = k := by simp [mono]
@[simp] theorem monoEqSub (de k : ℕ) : mono de k 1 = de - k := by simp [mono]

theorem fEqMvPolynomial {F : MvPolynomial (Fin 2) K} (hF : F.IsHomogeneous de) :
    F = ∑ k : Fin (de + 1), MvPolynomial.monomial (mono de k) (F.coeff (mono de k)) := by
  ext m
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  by_cases hm : m 0 + m 1 = de
  · have hk : m 0 < de + 1 := by omega
    rw [Finset.sum_eq_single ⟨m 0, hk⟩]
    · have : mono de (m 0) = m := by
        ext i; fin_cases i <;> simp <;> omega
      simp [this]
    · intro b _ hb
      rw [if_neg]
      intro h
      exact hb (Fin.ext (by simpa using congrArg (fun d => d 0) h))
    · simp
  · rw [hF.coeff_eq_zero]
    · symm
      apply Finset.sum_eq_zero
      intro b _
      rw [if_neg]
      intro h
      apply hm
      subst h
      have := b.isLt
      simp
      omega
    · rw [Finsupp.degree_eq_sum]; simpa [Fin.sum_univ_two] using hm

theorem eval₂_eq {L : Type*} [CommSemiring L] (φ : K →+* L) (v : Fin 2 → L)
    {F : MvPolynomial (Fin 2) K} (hF : F.IsHomogeneous de) :
    MvPolynomial.eval₂ φ v F =
      ∑ k : Fin (de + 1), φ (F.coeff (mono de k)) * (v 0 ^ (k : ℕ) * v 1 ^ (de - k)) := by
  conv_lhs => rw [fEqMvPolynomial hF]
  rw [MvPolynomial.eval₂_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [MvPolynomial.eval₂_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
  simp [Fin.prod_univ_two]

theorem ratFuncIdentity (v : Fin 2 → K) {F : MvPolynomial (Fin 2) K} (hF : F.IsHomogeneous de) :
    MvPolynomial.eval v F =
      ∑ k : Fin (de + 1), F.coeff (mono de k) * (v 0 ^ (k : ℕ) * v 1 ^ (de - k)) :=
  eval₂_eq (RingHom.id K) v hF

theorem eval₂_smul {L : Type*} [CommSemiring L] (φ : K →+* L) (c : L) (w : Fin 2 → L)
    {F : MvPolynomial (Fin 2) K} (hF : F.IsHomogeneous de) :
    MvPolynomial.eval₂ φ (c • w) F = c ^ de * MvPolynomial.eval₂ φ w F := by
  rw [eval₂_eq φ _ hF, eval₂_eq φ _ hF, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk : (k : ℕ) + (de - k) = de := Nat.add_sub_cancel' (Nat.le_of_lt_succ k.isLt)
  have hc : c ^ de = c ^ (k : ℕ) * c ^ (de - k) := by rw [← pow_add, hk]
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, hc]
  ring

theorem mvPolynomialEqCoeff_33 {L : Type*} [CommSemiring L] (φ : K →+* L)
    {F : MvPolynomial (Fin 2) K} (hF : F.IsHomogeneous de) :
    MvPolynomial.eval₂ φ ![1, 0] F = φ (F.coeff (mono de de)) := by
  rw [eval₂_eq φ _ hF, Finset.sum_eq_single (Fin.last de)]
  · simp
  · intro b _ hb
    have hb' : de - (b : ℕ) ≠ 0 := by
      have := b.isLt
      have : (b : ℕ) ≠ de := fun h => hb (Fin.ext (by simpa using h))
      omega
    simp [zero_pow hb']
  · simp

theorem polynomialIdentity_177 {F : MvPolynomial (Fin 2) K} (hF : F.IsHomogeneous de) :
    existsDifferentiableOnMetric F = ∑ k : Fin (de + 1), Polynomial.C (F.coeff (mono de k)) * Polynomial.X ^ (k : ℕ) := by
  rw [existsDifferentiableOnMetric, MvPolynomial.aeval_def, eval₂_eq _ _ hF]
  simp [Polynomial.algebraMap_eq]

theorem coeffIdentity_360 {F : MvPolynomial (Fin 2) K} (hF : F.IsHomogeneous de) (k : Fin (de + 1)) :
    (existsDifferentiableOnMetric F).coeff k = F.coeff (mono de k) := by
  rw [polynomialIdentity_177 hF, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single k]
  · simp
  · intro b _ hb
    rw [if_neg]
    exact fun h => hb (Fin.ext h.symm)
  · simp

theorem coeffIdentity_273 {F : MvPolynomial (Fin 2) K} (hF : F.IsHomogeneous de) :
    (existsDifferentiableOnMetric F).coeff de = F.coeff (mono de de) := by
  simpa using coeffIdentity_360 hF (Fin.last de)

theorem natDegreeLeDe {F : MvPolynomial (Fin 2) K} (hF : F.IsHomogeneous de) :
    (existsDifferentiableOnMetric F).natDegree ≤ de := by
  rw [polynomialIdentity_177 hF]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro k _
  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.le_of_lt_succ k.isLt)

theorem evalEqMvPolynomial_9 {L : Type*} [CommSemiring L] (φ : K →+* L) (t : L)
    {F : MvPolynomial (Fin 2) K} (hF : F.IsHomogeneous de) :
    (existsDifferentiableOnMetric F).eval₂ φ t = MvPolynomial.eval₂ φ ![t, 1] F := by
  rw [polynomialIdentity_177 hF, eval₂_eq φ _ hF, Polynomial.eval₂_finsetSum]
  simp

theorem evalEqMvPolynomial_10 (t : K) {F : MvPolynomial (Fin 2) K} (hF : F.IsHomogeneous de) :
    (existsDifferentiableOnMetric F).eval t = MvPolynomial.eval ![t, 1] F := by
  rw [← Polynomial.eval₂_id, evalEqMvPolynomial_9 (RingHom.id K) t hF]
  rfl

theorem valueNeZero_386 (t : K) : (![t, 1] : Fin 2 → K) ≠ 0 := by
  intro h
  have := congrFun h 1
  simp at this

theorem isCoprimeInProof_23 (f : ProjectiveLineEndomorphism K de) : IsCoprime (existsDifferentiableOnMetric f.F) (existsDifferentiableOnMetric f.G) := by
  refine (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed K (AlgebraicClosure K)
    (existsDifferentiableOnMetric f.F) (existsDifferentiableOnMetric f.G)).2 fun a => ?_
  rw [Polynomial.aeval_def, Polynomial.aeval_def, evalEqMvPolynomial_9 _ _ f.isHomogeneous_F, evalEqMvPolynomial_9 _ _ f.isHomogeneous_G,
    ← MvPolynomial.aeval_def, ← MvPolynomial.aeval_def]
  exact f.no_common_zero _ (valueNeZero_386 a)

theorem coeffDistinct_9 (f : ProjectiveLineEndomorphism K de) :
    f.F.coeff (mono de de) ≠ 0 ∨ f.G.coeff (mono de de) ≠ 0 := by
  have h := f.no_common_zero ![1, 0] (by intro h; have := congrFun h 0; simp at this)
  rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, mvPolynomialEqCoeff_33 _ f.isHomogeneous_F,
    mvPolynomialEqCoeff_33 _ f.isHomogeneous_G] at h
  rcases h with h | h
  · exact Or.inl fun h0 => h (by rw [h0, map_zero])
  · exact Or.inr fun h0 => h (by rw [h0, map_zero])

theorem mvPolynomialDistinct_19 (f : ProjectiveLineEndomorphism K de) {E : Type*} [Field E] (φ : K →+* E) (v : Fin 2 → E)
    (hvImpl : v ≠ 0) : MvPolynomial.eval₂ φ v f.F ≠ 0 ∨ MvPolynomial.eval₂ φ v f.G ≠ 0 := by
  by_contra hc
  simp only [not_or, ne_eq, not_not] at hc
  obtain ⟨h1, h2⟩ := hc
  by_cases hv1 : v 1 = 0
  · have hv0Impl : v 0 ≠ 0 := by
      intro h0; apply hvImpl; funext i; fin_cases i <;> simp [h0, hv1]
    have hvv : v = v 0 • ![1, 0] := by
      funext i; fin_cases i <;> simp [hv1]
    rw [hvv, eval₂_smul φ _ _ f.isHomogeneous_F, mvPolynomialEqCoeff_33 φ f.isHomogeneous_F] at h1
    rw [hvv, eval₂_smul φ _ _ f.isHomogeneous_G, mvPolynomialEqCoeff_33 φ f.isHomogeneous_G] at h2
    have hp : v 0 ^ de ≠ 0 := pow_ne_zero _ hv0Impl
    rcases coeffDistinct_9 f with h | h
    · exact h (φ.injective (by simpa [hp] using h1))
    · exact h (φ.injective (by simpa [hp] using h2))
  · have hvv : v = v 1 • ![v 0 / v 1, 1] := by
      funext i
      fin_cases i
      · simp
        field_simp
      · simp
    rw [hvv, eval₂_smul φ _ _ f.isHomogeneous_F, ← evalEqMvPolynomial_9 φ _ f.isHomogeneous_F] at h1
    rw [hvv, eval₂_smul φ _ _ f.isHomogeneous_G, ← evalEqMvPolynomial_9 φ _ f.isHomogeneous_G] at h2
    have hp : v 1 ^ de ≠ 0 := pow_ne_zero _ hv1
    have e1 : (existsDifferentiableOnMetric f.F).eval₂ φ (v 0 / v 1) = 0 := by simpa [hp] using h1
    have e2 : (existsDifferentiableOnMetric f.G).eval₂ φ (v 0 / v 1) = 0 := by simpa [hp] using h2
    obtain ⟨a, b, hab⟩ := isCoprimeInProof_23 f
    have := congrArg (Polynomial.eval₂ φ (v 0 / v 1)) hab
    simp [Polynomial.eval₂_add, Polynomial.eval₂_mul, e1, e2] at this

theorem arithmeticActionEqSum (f : ProjectiveLineEndomorphism K de) (v : Fin 2 → K) (i : Fin 2) :
    f.arithmeticActionImpl v i = ∑ k : Fin (de + 1),
      formCoeffs de ![f.F, f.G] (i, k) * (v 0 ^ (k : ℕ) * v 1 ^ (de - k)) := by
  have h0 := ratFuncIdentity v f.isHomogeneous_F
  have h1 := ratFuncIdentity v f.isHomogeneous_G
  fin_cases i
  · simpa [ProjectiveLineEndomorphism.arithmeticActionImpl, formCoeffs, mono] using h0
  · simpa [ProjectiveLineEndomorphism.arithmeticActionImpl, formCoeffs, mono] using h1

theorem arithmeticActionEqEval (f : ProjectiveLineEndomorphism K de) (x : K) :
    f.arithmeticActionImpl ![x, 1] = ![(existsDifferentiableOnMetric f.F).eval x, (existsDifferentiableOnMetric f.G).eval x] := by
  funext i
  fin_cases i <;> simp [ProjectiveLineEndomorphism.arithmeticActionImpl, evalEqMvPolynomial_10 x f.isHomogeneous_F, evalEqMvPolynomial_10 x f.isHomogeneous_G]

theorem actIdentity (f : ProjectiveLineEndomorphism K de) (c : K) (v : Fin 2 → K) :
    f.arithmeticActionImpl (c • v) = c ^ de • f.arithmeticActionImpl v := by
  have hs : ∀ P : MvPolynomial (Fin 2) K, P.IsHomogeneous de →
      MvPolynomial.eval (c • v) P = c ^ de * MvPolynomial.eval v P :=
    fun P hP => eval₂_smul (RingHom.id K) c v hP
  funext i
  fin_cases i <;> simp [ProjectiveLineEndomorphism.arithmeticActionImpl, hs _ f.isHomogeneous_F, hs _ f.isHomogeneous_G]

theorem arithmeticActionNeZero_3 (f : ProjectiveLineEndomorphism K de) (v : Fin 2 → K) (hvImpl : v ≠ 0) : f.arithmeticActionImpl v ≠ 0 := by
  intro h
  rcases mvPolynomialDistinct_19 f (RingHom.id K) v hvImpl with h' | h'
  · exact h' (by simpa [ProjectiveLineEndomorphism.arithmeticActionImpl] using congrFun h 0)
  · exact h' (by simpa [ProjectiveLineEndomorphism.arithmeticActionImpl] using congrFun h 1)

theorem mvPolynomialModel : mvPolynomialInProof_2.modelInProof_2 := by
  intro K _ de f
  refine ⟨natDegreeLeDe f.isHomogeneous_F, natDegreeLeDe f.isHomogeneous_G, isCoprimeInProof_23 f, ?_, ?_, arithmeticActionEqSum f,
    arithmeticActionEqEval f, arithmeticActionNeZero_3 f, actIdentity f⟩
  · rw [coeffIdentity_273 f.isHomogeneous_F, coeffIdentity_273 f.isHomogeneous_G]
    exact coeffDistinct_9 f
  · intro k
    exact ⟨(coeffIdentity_360 f.isHomogeneous_F k).symm, (coeffIdentity_360 f.isHomogeneous_G k).symm⟩


theorem arithmeticActionEqCoeff_2 (f : ProjectiveLineEndomorphism K de) :
    f.arithmeticActionImpl ![1, 0] = ![f.F.coeff (mono de de), f.G.coeff (mono de de)] := by
  have h0 : MvPolynomial.eval ![1, 0] f.F = _ := mvPolynomialEqCoeff_33 (RingHom.id K) f.isHomogeneous_F
  have h1 : MvPolynomial.eval ![1, 0] f.G = _ := mvPolynomialEqCoeff_33 (RingHom.id K) f.isHomogeneous_G
  funext i
  fin_cases i <;> simp [ProjectiveLineEndomorphism.arithmeticActionImpl, h0, h1]

theorem mulEqZero_79 (w : Fin 2 → K) (y : Option K) (h : abelianVarietyGrpProper w = y) :
    homogeneousCoords y 1 * w 0 - homogeneousCoords y 0 * w 1 = 0 := by
  subst h
  unfold abelianVarietyGrpProper
  split_ifs with h1
  · simp [homogeneousCoords, h1]
  · simp [homogeneousCoords, h1]

theorem sizeDistinct (y : Option K) : homogeneousCoords y 0 ≠ 0 ∨ homogeneousCoords y 1 ≠ 0 := by
  cases y with
  | none => left; simp [homogeneousCoords]
  | some b => right; simp [homogeneousCoords]

theorem finsuppLeCard (P Q : K[X]) (hde : 1 ≤ de) (hNatDegreeLeN : P.natDegree ≤ de) (hNatDegreeLeN_2 : Q.natDegree ≤ de)
    (hcop : IsCoprime P Q) (htop : P.coeff de ≠ 0 ∨ Q.coeff de ≠ 0) (y0Impl y1Impl : K)
    (hy : y0Impl ≠ 0 ∨ y1Impl ≠ 0) (T : Finset (Option K))
    (hsome : ∀ a : K, some a ∈ T → y1Impl * P.eval a - y0Impl * Q.eval a = 0)
    (hnone : none ∈ T → y1Impl * P.coeff de - y0Impl * Q.coeff de = 0) : T.card ≤ de := by
  let R : K[X] := Polynomial.C y1Impl * P - Polynomial.C y0Impl * Q
  have hInsertNotMem : R.natDegree ≤ de :=
    (Polynomial.natDegree_sub_le _ _).trans (max_le ((Polynomial.natDegree_C_mul_le _ _).trans hNatDegreeLeN)
      ((Polynomial.natDegree_C_mul_le _ _).trans hNatDegreeLeN_2))
  have hR0Impl : R ≠ 0 := by
    intro h0
    have e : Polynomial.C y1Impl * P = Polynomial.C y0Impl * Q := sub_eq_zero.mp h0
    obtain ⟨a, b, hab⟩ := hcop
    have hc : P.natDegree = 0 ∧ Q.natDegree = 0 := by
      by_cases hy1 : y1Impl = 0
      · have hy0 : y0Impl ≠ 0 := hy.resolve_right (not_not.mpr hy1)
        have hAevalGtElim : Q = 0 := by
          rw [hy1, map_zero, zero_mul] at e
          exact (mul_eq_zero.mp e.symm).resolve_left (Polynomial.C_ne_zero.mpr hy0)
        rw [hAevalGtElim, mul_zero, add_zero] at hab
        exact ⟨Polynomial.natDegree_eq_zero_of_isUnit (IsUnit.of_mul_eq_one_right a hab),
          by simp [hAevalGtElim]⟩
      · have hPc : P = Polynomial.C (y1Impl⁻¹ * y0Impl) * Q := by
          rw [map_mul, mul_assoc, ← e, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hy1, map_one, one_mul]
        have h1 : (a * Polynomial.C (y1Impl⁻¹ * y0Impl) + b) * Q = 1 := by rw [← hab, hPc]; ring
        have hQ : Q.natDegree = 0 :=
          Polynomial.natDegree_eq_zero_of_isUnit (IsUnit.of_mul_eq_one_right _ h1)
        refine ⟨?_, hQ⟩
        rw [hPc]
        exact Nat.le_zero.mp ((Polynomial.natDegree_C_mul_le _ _).trans hQ.le)
    obtain ⟨hc1, hc2Impl⟩ := hc
    have hP0 : P.coeff de = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have hAevalGtElim : Q.coeff de = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    rcases htop with h | h <;> contradiction
  have hsub : ∀ x ∈ T, x = none ∨ ∃ a ∈ R.roots.toFinset, some a = x := by
    intro x hx
    cases x with
    | none => exact Or.inl rfl
    | some a =>
      right
      refine ⟨a, ?_, rfl⟩
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hR0Impl, Polynomial.IsRoot.def]
      simpa [R] using hsome a hx
  by_cases hn : none ∈ T
  · have hlt : R.natDegree < de := by
      refine lt_of_le_of_ne hInsertNotMem fun heq => hR0Impl ?_
      rw [← Polynomial.leadingCoeff_eq_zero, Polynomial.leadingCoeff, heq]
      simpa [R] using hnone hn
    have hT : T ⊆ insert none (R.roots.toFinset.image some) := by
      intro x hx
      rcases hsub x hx with h | ⟨a, ha, rfl⟩
      · simp [h]
      · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ ha)
    calc T.card ≤ (insert none (R.roots.toFinset.image some)).card := Finset.card_le_card hT
      _ ≤ (R.roots.toFinset.image some).card + 1 := Finset.card_insert_le _ _
      _ ≤ R.roots.toFinset.card + 1 := by gcongr; exact Finset.card_image_le
      _ ≤ R.roots.card + 1 := by gcongr; exact Multiset.toFinset_card_le _
      _ ≤ R.natDegree + 1 := by gcongr; exact Polynomial.card_roots' _
      _ ≤ de := by omega
  · have hT : T ⊆ R.roots.toFinset.image some := by
      intro x hx
      rcases hsub x hx with h | ⟨a, ha, rfl⟩
      · subst h; exact absurd hx hn
      · exact Finset.mem_image_of_mem _ ha
    calc T.card ≤ (R.roots.toFinset.image some).card := Finset.card_le_card hT
      _ ≤ R.roots.toFinset.card := Finset.card_image_le
      _ ≤ R.roots.card := Multiset.toFinset_card_le _
      _ ≤ R.natDegree := Polynomial.card_roots' _
      _ ≤ de := hInsertNotMem

theorem mvPolynomialInProof_375 : mvPolynomialInProof_2.EvalDistinctCardCondition_2 := by
  intro K _ de f y T hde hT
  refine finsuppLeCard (existsDifferentiableOnMetric f.F) (existsDifferentiableOnMetric f.G) hde (natDegreeLeDe f.isHomogeneous_F) (natDegreeLeDe f.isHomogeneous_G)
    (isCoprimeInProof_23 f) ?_ (homogeneousCoords y 0) (homogeneousCoords y 1) (sizeDistinct y) T ?_ ?_
  · rw [coeffIdentity_273 f.isHomogeneous_F, coeffIdentity_273 f.isHomogeneous_G]
    exact coeffDistinct_9 f
  · intro a ha
    have h0 : evalDistinct f (some a) = y := hT (some a) ha
    have hp : homogeneousCoords (some a) = ![a, 1] := rfl
    rw [evalDistinct, hp, arithmeticActionEqEval] at h0
    have h := mulEqZero_79 _ y h0
    simpa using h
  · intro hn
    have h0 : evalDistinct f none = y := hT none hn
    have hp : homogeneousCoords (none : Option K) = ![1, 0] := rfl
    rw [evalDistinct, hp, arithmeticActionEqCoeff_2] at h0
    have h := mulEqZero_79 _ y h0
    simpa [coeffIdentity_273 f.isHomogeneous_F, coeffIdentity_273 f.isHomogeneous_G] using h

def comp {a b e : ℕ} (f : ProjectiveLineEndomorphism K a) (g : ProjectiveLineEndomorphism K b) (h : e = b * a) : ProjectiveLineEndomorphism K e where
  F := MvPolynomial.bind₁ ![g.F, g.G] f.F
  G := MvPolynomial.bind₁ ![g.F, g.G] f.G
  isHomogeneous_F := by
    rw [h]
    exact f.isHomogeneous_F.aeval _ fun i => by fin_cases i <;> simp [g.isHomogeneous_F, g.isHomogeneous_G]
  isHomogeneous_G := by
    rw [h]
    exact f.isHomogeneous_G.aeval _ fun i => by fin_cases i <;> simp [g.isHomogeneous_F, g.isHomogeneous_G]
  no_common_zero v hvImpl := by
    have hw : (fun i => MvPolynomial.aeval v (![g.F, g.G] i)) =
        ![MvPolynomial.aeval v g.F, MvPolynomial.aeval v g.G] := by
      funext i; fin_cases i <;> rfl
    rw [MvPolynomial.aeval_bind₁, MvPolynomial.aeval_bind₁, hw]
    apply f.no_common_zero
    intro h0
    rcases g.no_common_zero v hvImpl with h1 | h1
    · exact h1 (by simpa using congrFun h0 0)
    · exact h1 (by simpa using congrFun h0 1)

theorem actIdentity_6 {a b e : ℕ} (f : ProjectiveLineEndomorphism K a) (g : ProjectiveLineEndomorphism K b) (h : e = b * a)
    (v : Fin 2 → K) : (comp f g h).arithmeticActionImpl v = f.arithmeticActionImpl (g.arithmeticActionImpl v) := by
  have hw : (fun i => MvPolynomial.eval₂Hom (RingHom.id K) v (![g.F, g.G] i)) = g.arithmeticActionImpl v := by
    funext i; fin_cases i <;> rfl
  have key : ∀ P : MvPolynomial (Fin 2) K,
      MvPolynomial.eval v (MvPolynomial.bind₁ ![g.F, g.G] P) = MvPolynomial.eval (g.arithmeticActionImpl v) P := by
    intro P
    change MvPolynomial.eval₂Hom (RingHom.id K) v (MvPolynomial.bind₁ ![g.F, g.G] P) =
      MvPolynomial.eval₂Hom (RingHom.id K) (g.arithmeticActionImpl v) P
    rw [MvPolynomial.eval₂Hom_bind₁, hw]
  funext i
  fin_cases i
  · exact key f.F
  · exact key f.G

def mvPolynomialIsHomogeneous_52 (e : ℕ) (h : e = 1) : ProjectiveLineEndomorphism K e where
  F := MvPolynomial.X 0
  G := MvPolynomial.X 1
  isHomogeneous_F := by rw [h]; exact MvPolynomial.isHomogeneous_X K 0
  isHomogeneous_G := by rw [h]; exact MvPolynomial.isHomogeneous_X K 1
  no_common_zero v hvImpl := by
    by_contra hc
    simp only [not_or, ne_eq, not_not, MvPolynomial.aeval_X] at hc
    apply hvImpl
    funext i
    fin_cases i
    · simpa using hc.1
    · simpa using hc.2

theorem arithmeticActionFinCases (e : ℕ) (h : e = 1) (v : Fin 2 → K) : (mvPolynomialIsHomogeneous_52 (K := K) e h).arithmeticActionImpl v = v := by
  funext i
  fin_cases i <;> simp [ProjectiveLineEndomorphism.arithmeticActionImpl, mvPolynomialIsHomogeneous_52]

noncomputable def isHomogeneousEqMatrix (f : ProjectiveLineEndomorphism K de) : (n : ℕ) → ProjectiveLineEndomorphism K (de ^ n)
  | 0 => mvPolynomialIsHomogeneous_52 _ (pow_zero de)
  | n + 1 => comp f (isHomogeneousEqMatrix f n) (pow_succ de n)

theorem arithmeticActionIdentity_35 (f : ProjectiveLineEndomorphism K de) (n : ℕ) (v : Fin 2 → K) : (isHomogeneousEqMatrix f n).arithmeticActionImpl v = f.arithmeticActionImpl^[n] v := by
  induction n with
  | zero => rw [isHomogeneousEqMatrix]; exact arithmeticActionFinCases _ _ v
  | succ n ih => rw [isHomogeneousEqMatrix, actIdentity_6, ih, Function.iterate_succ_apply']

theorem lamHnLamHu : mvPolynomialInProof_2.NumberFieldValuationCondition_2 := fun _ _ _ n f => ⟨isHomogeneousEqMatrix f n, arithmeticActionIdentity_35 f n⟩

theorem mvPolynomialInProof_459 : mvPolynomialInProof_2.NumberFieldCondition_34 := by
  intro K L _ _ _ _ s de f
  refine ⟨⟨MvPolynomial.C 1 * f.F.map s, MvPolynomial.C 1 * f.G.map s, ?_, ?_, ?_⟩, 1, one_ne_zero,
    rfl, rfl⟩
  · simpa using f.isHomogeneous_F.map s
  · simpa using f.isHomogeneous_G.map s
  · intro v hvImpl
    simp only [map_one, one_mul, MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
    exact mvPolynomialDistinct_19 f _ v hvImpl

end M
end ProjectiveLineDynamics
