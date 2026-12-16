module
public import P.DiophantineApplications.CurveDerivativeSizes.LiftConditionCondition

@[expose] public section

noncomputable section
namespace Corollaries.Curves.HabcdZsmulOneTheory
open NumberField Module Polynomial Arithmetic.V Arithmetic.V.EffectiveForm AbcStatement Corollaries.ModelValuationSubringFieldAdjoinData Corollaries.Curves


theorem detNeZero_26 {ν F : Type} [Fintype ν] [DecidableEq ν] [Field F]
    (A : Matrix ν ν F) (rk : ν → ℕ) (hoff : ∀ r j, j ≠ r → rk r ≤ rk j → A r j = 0)
    (hdiag : ∀ r, A r r ≠ 0) : A.det ≠ 0 := by
  intro h
  obtain ⟨w, hw0, hw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  apply hw0
  have key : ∀ n, ∀ r, rk r = n → w r = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro r hr
      have mulLeAdd := congrFun hw r
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at mulLeAdd
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r)] at mulLeAdd
      have hrestImpl : ∑ j ∈ Finset.univ.erase r, A r j * w j = 0 := by
        apply Finset.sum_eq_zero
        intro j hj
        have hJNeR : j ≠ r := Finset.ne_of_mem_erase hj
        by_cases hlt : rk j < n
        · rw [ih (rk j) hlt j rfl, mul_zero]
        · rw [hoff r j hJNeR (by omega), zero_mul]
      rw [hrestImpl, add_zero] at mulLeAdd
      exact (mul_eq_zero.mp mulLeAdd).resolve_left (hdiag r)
  funext r
  exact key _ r rfl

theorem derivativeNeZero_2 {F K : Type} [Field F] [CharZero F] [Field K] [Algebra F K]
    {P₀ : F[X][X]} {t y : K} (h : IsModel P₀ t y) :
    (derivative P₀).eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y ≠ 0 := by
  intro h0
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  set E : IntermediateField F K := IntermediateField.adjoin F {t} with hE
  let mapMulMulNeZeroEq : E := ⟨t, IntermediateField.mem_adjoin_simple_self F t⟩
  let φ : F[X] →+* E := (Polynomial.aeval mapMulMulNeZeroEq : F[X] →ₐ[F] E).toRingHom
  have hcomp : (algebraMap E K).comp φ = (aeval t : F[X] →ₐ[F] K).toRingHom := by
    apply Polynomial.ringHom_ext
    · intro a; simp [φ]
    · simp [φ, mapMulMulNeZeroEq]
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    have : aeval t f = 0 := by
      have := congrArg (algebraMap E K) hf
      rw [map_zero] at this
      rw [← this]
      exact (RingHom.congr_fun hcomp f).symm
    by_contra hNeInProof
    exact h.transcendental ⟨f, hNeInProof, this⟩
  set p : E[X] := P₀.map φ with hp
  have hdegImpl : p.natDegree = P₀.natDegree := Polynomial.natDegree_map_eq_of_injective hinj _
  have hfin : Module.finrank E K = P₀.natDegree := h.natDegree_eq.symm
  have : FiniteDimensional E K := Module.finite_of_finrank_pos (by rw [hfin]; exact h.natDegree_pos)
  have hint : IsIntegral E y := IsIntegral.of_finite E y
  have hderImpl : aeval y (derivative p) = 0 := by
    rw [hp, Polynomial.derivative_map, Polynomial.aeval_def, Polynomial.eval₂_map, hcomp]
    exact h0
  have hFderivDistinct : derivative p ≠ 0 := by
    intro hz
    have := Polynomial.derivative_eq_zero.mp hz
    rw [hdegImpl] at this
    exact (Nat.pos_iff_ne_zero.mp h.natDegree_pos) this
  have hdvd := minpoly.dvd E y hderImpl
  have hle := Polynomial.natDegree_le_of_dvd hdvd hFderivDistinct
  have hlt : (derivative p).natDegree < p.natDegree :=
    Polynomial.natDegree_derivative_lt (by rw [hdegImpl]; exact Nat.pos_iff_ne_zero.mp h.natDegree_pos)
  have htop : IntermediateField.adjoin E {y} = ⊤ := by
    apply IntermediateField.restrictScalars_injective F
    rw [IntermediateField.adjoin_simple_adjoin_simple, IntermediateField.restrictScalars_top]
    exact h.adjoin_eq
  have hminImpl : (minpoly E y).natDegree = Module.finrank E K := by
    rw [← IntermediateField.adjoin.finrank hint, htop, IntermediateField.finrank_top']
  omega

theorem finrankStrictBound_10 (L : Type) [Field L] [NumberField L] : (0 : ℝ) < finrank ℚ L := by
  exact_mod_cast Module.finrank_pos

theorem valueNonneg_18 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x := by
  unfold ht
  exact div_nonneg (Height.zero_le_logHeight₁ x) (finrankStrictBound_10 F).le

theorem mulLeAdd_2 {F : Type} [Field F] [NumberField F] (x y : F) : ht (x * y) ≤ ht x + ht y := by
  unfold ht
  rw [← add_div]
  exact div_le_div_of_nonneg_right (Height.logHeight₁_mul_le x y) (finrankStrictBound_10 F).le

theorem abcStatementIdentity_2 {F : Type} [Field F] [NumberField F] (x : F) : ht x⁻¹ = ht x := by
  unfold ht
  rw [Height.logHeight₁_inv]

theorem addLeLog_5 {F : Type} [Field F] [NumberField F] (x y : F) :
    ht (x + y) ≤ ht x + ht y + 1 := by
  have hd := finrankStrictBound_10 F
  have h := Height.logHeight₁_add_le x y
  rw [NumberField.totalWeight_eq_finrank] at h
  have hl : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  unfold ht
  calc Height.logHeight₁ (x + y) / (finrank ℚ F : ℝ)
      ≤ ((finrank ℚ F : ℝ) * Real.log 2 + Height.logHeight₁ x + Height.logHeight₁ y) /
          finrank ℚ F :=
        div_le_div_of_nonneg_right h hd.le
    _ = Height.logHeight₁ x / finrank ℚ F + Height.logHeight₁ y / finrank ℚ F + Real.log 2 := by
        rw [add_div, add_div, mul_div_cancel_left₀ _ hd.ne']; ring
    _ ≤ _ := by linarith

theorem unfoldHeightEq {F : Type} [Field F] [NumberField F] : ht (0 : F) = 0 ∧ ht (1 : F) = 0 := by
  unfold ht
  rw [Height.logHeight₁_zero, Height.logHeight₁_one, zero_div]
  exact ⟨rfl, rfl⟩

theorem logBound_10 {F : Type} [Field F] [NumberField F] (n : ℕ) : ht (n : F) ≤ n := by
  induction n with
  | zero => simp [unfoldHeightEq.1]
  | succ n ih =>
    have h := addLeLog_5 (n : F) 1
    rw [unfoldHeightEq.2] at h
    push_cast
    linarith

theorem mulLeAdd_41 {F : Type} [Field F] [NumberField F] (n : ℕ) (x : F) :
    ht ((n : F) * x) ≤ n + ht x := by
  have := mulLeAdd_2 (n : F) x
  have := logBound_10 (F := F) n
  linarith

theorem mvPolynomialIdentity_178 {k L ι : Type} [CommRing k] [CommRing L] [Algebra k L] [Fintype ι]
    (d : Derivation k L L) (w : ι → L) (q : MvPolynomial ι ℤ) :
    d (MvPolynomial.aeval w q) =
      ∑ l, MvPolynomial.aeval w (MvPolynomial.pderiv l q) * d (w l) := by
  classical
  induction q using MvPolynomial.induction_on with
  | C n =>
    have h : d ((n : ℤ) : L) = 0 := by
      rw [← zsmul_one, d.map_smul_of_tower, d.map_one_eq_zero, smul_zero]
    simp [h]
  | add p q hp hq => simp [hp, hq, Finset.sum_add_distrib, add_mul]
  | mul_X p i hp =>
    have e : ∀ l, MvPolynomial.aeval w (MvPolynomial.pderiv l (p * MvPolynomial.X i)) * d (w l) =
        w i * (MvPolynomial.aeval w (MvPolynomial.pderiv l p) * d (w l)) +
          (if l = i then MvPolynomial.aeval w p * d (w i) else 0) := by
      intro l
      rw [Derivation.leibniz, MvPolynomial.pderiv_X]
      by_cases h : l = i
      · subst h; simp; ring
      · simp [h]; ring
    rw [Finset.sum_congr rfl fun l _ => e l, Finset.sum_add_distrib, ← Finset.mul_sum, ← hp,
      Finset.sum_ite_eq']
    simp [Derivation.leibniz]
    ring

theorem evalIdentity_13 {L F : Type} [Field L] [Field F] (z : PointImpl L F) (a : z.A) : z.val a = z.φ a := by
  simp [PointImpl.val]

theorem mvPolynomialIdentity_3 {L F κ : Type} [Field L] [Field F] (z : PointImpl L F) (w : κ → L)
    (hw : ∀ k, w k ∈ z.A) (q : MvPolynomial κ ℤ) :
    MvPolynomial.aeval w q ∈ z.A ∧
      z.val (MvPolynomial.aeval w q) = MvPolynomial.aeval (fun k => z.val (w k)) q := by
  have keyImpl : z.φ (MvPolynomial.aeval (fun k => (⟨w k, hw k⟩ : z.A)) q) =
      MvPolynomial.aeval (fun k => z.val (w k)) q := by
    have hf : (fun k => z.val (w k)) = fun k => z.φ ⟨w k, hw k⟩ :=
      funext fun k => evalIdentity_13 z ⟨w k, hw k⟩
    rw [hf]
    induction q using MvPolynomial.induction_on with
    | C n => simp
    | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
    | mul_X p i hp => rw [map_mul, map_mul, map_mul, hp, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
  have key : MvPolynomial.aeval w q =
      ((MvPolynomial.aeval (fun k => (⟨w k, hw k⟩ : z.A)) q : z.A) : L) := by
    clear keyImpl
    induction q using MvPolynomial.induction_on with
    | C n => simp
    | add p q hp hq => rw [map_add, map_add, hp, hq, Subring.coe_add]
    | mul_X p i hp =>
      rw [map_mul, map_mul, hp, MvPolynomial.aeval_X, MvPolynomial.aeval_X, Subring.coe_mul]
  refine ⟨key ▸ Subtype.property _, ?_⟩
  rw [key, evalIdentity_13, keyImpl]

theorem sumIdentity_42 {L F ι : Type} [Field L] [Field F] [Fintype ι] (z : PointImpl L F)
    (a b : ι → L)
    (ha : ∀ l, a l ∈ z.A) (hb : ∀ l, b l ∈ z.A) :
    z.val (∑ l, a l * b l) = ∑ l, z.val (a l) * z.val (b l) := by
  have e : ∑ l, a l * b l = ((∑ l, (⟨a l, ha l⟩ : z.A) * ⟨b l, hb l⟩ : z.A) : L) := by
    simp
  rw [e, evalIdentity_13, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_mul, ← evalIdentity_13, ← evalIdentity_13]

theorem evalIdentityEq_2 {L F : Type} [Field L] [Field F] (z : PointImpl L F) :
    z.val 0 = 0 ∧ z.val 1 = 1 := by
  constructor
  · have := evalIdentity_13 z 0
    simpa using this
  · have := evalIdentity_13 z 1
    simpa using this

theorem endConditionGt {Z M ν L F : Type} [Finite Z] [Fintype M] [DecidableEq M] [Fintype ν]
    [DecidableEq ν] [Field L] [Field F] [Algebra F L] (z : PointImpl L F)
    (ρ : ν → MvPolynomial (Z ⊕ M ⊕ ν) ℤ)
    (c : Z → F) (W : M ⊕ ν → L) (d : M → Derivation F L L)
    (hc : ∀ j, algebraMap F L (c j) ∈ z.A ∧ z.val (algebraMap F L (c j)) = c j)
    (hW : ∀ l, W l ∈ z.A) (distInProof_16 : ∀ s l, d s (W l) ∈ z.A)
    (transcendentalAlgebraMap_9 : ∀ s t, d s (W (.inl t)) = if s = t then 1 else 0)
    (heq : ∀ i, MvPolynomial.aeval (Sum.elim (fun j => algebraMap F L (c j)) W) (ρ i) = 0)
    (hdetImpl : (Matrix.of fun i j => MvPolynomial.aeval (Sum.elim c fun l => z.val (W l))
      (MvPolynomial.pderiv (.inr (.inr j)) (ρ i))).det ≠ 0) :
    EndCondition ρ c (fun l => z.val (W l)) (fun s l => z.val (d s (W l))) := by
  have := Fintype.ofFinite Z
  set w : Z ⊕ M ⊕ ν → L := Sum.elim (fun j => algebraMap F L (c j)) W with algebraMapInProof_188
  have hwA : ∀ k, w k ∈ z.A := by
    rintro (j | l)
    · exact (hc j).1
    · exact hW l
  have hwv : (fun k => z.val (w k)) = Sum.elim c fun l => z.val (W l) := by
    funext k
    rcases k with j | l
    · exact (hc j).2
    · rfl
  have hvalImpl : ∀ q : MvPolynomial (Z ⊕ M ⊕ ν) ℤ,
      z.val (MvPolynomial.aeval w q) = MvPolynomial.aeval (Sum.elim c fun l => z.val (W l)) q := by
    intro q
    rw [(mvPolynomialIdentity_3 z w hwA q).2, hwv]
  refine ⟨fun i => ?_, hdetImpl, fun s t => ?_, fun s i => ?_⟩
  · rw [← hvalImpl, heq i, (evalIdentityEq_2 z).1]
  · change z.val (d s (W (.inl t))) = _
    rw [transcendentalAlgebraMap_9 s t]
    split_ifs
    · exact (evalIdentityEq_2 z).2
    · exact (evalIdentityEq_2 z).1
  · have h0 := mvPolynomialIdentity_178 (d s) w (ρ i)
    rw [heq i, map_zero, Fintype.sum_sum_type] at h0
    have hZImpl : ∑ j : Z, MvPolynomial.aeval w (MvPolynomial.pderiv (Sum.inl j) (ρ i)) *
        d s (w (Sum.inl j)) = 0 :=
      Finset.sum_eq_zero fun j _ => by simp [w, Derivation.map_algebraMap]
    rw [hZImpl, zero_add] at h0
    have h1 := congrArg z.val h0
    rw [(evalIdentityEq_2 z).1,
      sumIdentity_42 z (fun l => MvPolynomial.aeval w (MvPolynomial.pderiv (Sum.inr l) (ρ i)))
        (fun l => d s (w (Sum.inr l))) (fun l => (mvPolynomialIdentity_3 z w hwA _).1) (fun l => distInProof_16 s l)] at h1
    rw [h1]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hvalImpl, mul_comm]
    rfl

theorem algebraMapEqAeval_25 {F R : Type} [Field F] [CommRing R] [Algebra F R] (B : F[X]) (g : ℕ)
    (h : B.natDegree ≤ g) (T : R) :
    ∑ b : Fin (g + 1), algebraMap F R (B.coeff b) * T ^ (b : ℕ) = aeval T B := by
  rw [aeval_eq_sum_range' (n := g + 1) (by omega),
    ← Fin.sum_univ_eq_sum_range (fun b => B.coeff b • T ^ b)]
  simp [Algebra.smul_def]

theorem algebraMapEqEval_2 {F R : Type} [Field F] [CommRing R] [Algebra F R] (P₀ : F[X][X]) (g : ℕ)
    (h : DegreeLe P₀ g) (T Y : R) :
    ∑ differentiableOnIdentity : Fin (g + 1) × Fin (g + 1),
      algebraMap F R ((P₀.coeff differentiableOnIdentity.1).coeff differentiableOnIdentity.2) * T ^ (differentiableOnIdentity.2 : ℕ) * Y ^ (differentiableOnIdentity.1 : ℕ) =
        P₀.eval₂ (aeval T : F[X] →ₐ[F] R).toRingHom Y := by
  rw [Fintype.sum_prod_type, eval₂_eq_sum_range' _ (n := g + 1) (by have := h.1; omega),
    ← Fin.sum_univ_eq_sum_range
      (fun a => (aeval T : F[X] →ₐ[F] R).toRingHom (P₀.coeff a) * Y ^ a)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ← algebraMapEqAeval_25 _ g (h.2 a) T,
    Finset.sum_mul]

theorem degreeLeEqCoeff {F : Type} [Field F] (P₀ : F[X][X]) (g : ℕ) (h : DegreeLe P₀ g) :
    DegreeLe (derivative P₀) g ∧ ∀ a b, ((derivative P₀).coeff a).coeff b =
      ((P₀.coeff (a + 1)).coeff b) * ((a + 1 : ℕ) : F) := by
  have hc : ∀ a, (derivative P₀).coeff a = P₀.coeff (a + 1) * C ((a + 1 : ℕ) : F) := by
    intro a
    rw [coeff_derivative]
    congr 1
    simp
  refine ⟨⟨(natDegree_derivative_le P₀).trans (by have := h.1; omega), fun i => ?_⟩,
    fun a b => ?_⟩
  · rw [hc]
    exact (natDegree_mul_C_le _ _).trans (h.2 _)
  · rw [hc, coeff_mul_C]

theorem algebraMapEqDerivative {F R : Type} [Field F] [CommRing R] [Algebra F R]
    (P₀ : F[X][X]) (g : ℕ) (h : DegreeLe P₀ g) (T Y : R) :
    ∑ differentiableOnIdentity : Fin (g + 1) × Fin (g + 1), algebraMap F R ((P₀.coeff differentiableOnIdentity.1).coeff differentiableOnIdentity.2) *
      T ^ (differentiableOnIdentity.2 : ℕ) * (((differentiableOnIdentity.1 : ℕ) : R) * Y ^ ((differentiableOnIdentity.1 : ℕ) - 1)) =
        (derivative P₀).eval₂ (aeval T : F[X] →ₐ[F] R).toRingHom Y := by
  have hd := degreeLeEqCoeff P₀ g h
  rw [Fintype.sum_prod_type, eval₂_eq_sum_range' _ (n := g + 1) (by have := hd.1.1; omega)]
  have hl : ∀ a : Fin (g + 1), ∑ b : Fin (g + 1), algebraMap F R ((P₀.coeff a).coeff b) *
      T ^ (b : ℕ) * (((a : ℕ) : R) * Y ^ ((a : ℕ) - 1)) =
        aeval T (P₀.coeff a) * (((a : ℕ) : R) * Y ^ ((a : ℕ) - 1)) := by
    intro a
    rw [← algebraMapEqAeval_25 _ g (h.2 a) T, Finset.sum_mul]
  simp_rw [hl]
  rw [Fin.sum_univ_eq_sum_range (fun a => aeval T (P₀.coeff a) * (((a : ℕ) : R) * Y ^ (a - 1))),
    Finset.sum_range_succ', Finset.sum_range_succ]
  have htop : P₀.coeff (g + 1) = 0 := coeff_eq_zero_of_natDegree_lt (by have := h.1; omega)
  simp only [coeff_derivative, htop, zero_mul, map_zero, add_zero, Nat.cast_zero, zero_mul,
    mul_zero]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, map_add, map_natCast, map_one,
    Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  ring

theorem algebraMapEqAeval_15 {F R : Type} [Field F] [CommRing R] [Algebra F R] (B : F[X]) (g : ℕ)
    (h : B.natDegree ≤ g) (T : R) :
    ∑ b : Fin (g + 1), algebraMap F R (B.coeff b) * T ^ (b : ℕ) = aeval T B :=
  algebraMapEqAeval_25 B g h T

theorem encardLeCard {α ι : Type} [Fintype ι] (s : ι → Set α) (n : ℕ∞)
    (h : ∀ i, (s i).encard ≤ n) :
    (⋃ i, s i).encard ≤ Fintype.card ι * n := by
  classical
  have key : ∀ t : Finset ι, (⋃ i ∈ t, s i).encard ≤ t.card * n := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
      rw [Finset.set_biUnion_insert, Finset.card_insert_of_notMem ha]
      calc (s a ∪ ⋃ i ∈ t, s i).encard ≤ (s a).encard + (⋃ i ∈ t, s i).encard :=
            Set.encard_union_le _ _
        _ ≤ n + t.card * n := add_le_add (h a) ih
        _ = ((t.card + 1 : ℕ) : ℕ∞) * n := by push_cast; ring
  simpa using key Finset.univ

theorem mulIdentity_138 {L F : Type} [Field L] [Field F] (z : PointImpl L F) {a b : L} (ha : a ∈ z.A)
    (hb : b ∈ z.A) :
    z.val (a * b) = z.val a * z.val b := by
  unfold PointImpl.val
  simp only [ha, hb, z.A.mul_mem ha hb, ↓reduceDIte]
  rw [← map_mul]
  rfl

theorem heightNonneg_4 {F : Type} [Field F] [NumberField F] (P : F[X][X]) : 0 ≤ height P :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => valueNonneg_18 _

theorem heightNonneg_3 {F : Type} [Field F] [NumberField F] (P : F[X][X]) (i j : ℕ) :
    ht ((P.coeff i).coeff j) ≤ height P := by
  by_cases hi : P.coeff i = 0
  · rw [hi, Polynomial.coeff_zero, (unfoldHeightEq).1]; exact heightNonneg_4 P
  by_cases hj : (P.coeff i).coeff j = 0
  · rw [hj, (unfoldHeightEq).1]; exact heightNonneg_4 P
  exact le_trans (Finset.single_le_sum (f := fun j => ht ((P.coeff i).coeff j))
    (fun _ _ => valueNonneg_18 _) (Polynomial.mem_support_iff.mpr hj)) (Finset.single_le_sum
      (f := fun i => ∑ j ∈ (P.coeff i).support, ht ((P.coeff i).coeff j))
      (fun _ _ => Finset.sum_nonneg fun _ _ => valueNonneg_18 _) (Polynomial.mem_support_iff.mpr hi))

theorem gLePow_2 (hAlgebraMapIdentity_8 : ValuationConditionJumpCondition) {G : ℕ → ℕ} (hG : ValuationCondition G) (g : ℕ) :
    g ≤ G^[3] g ∧ G g ≤ G^[3] g ∧ 10 ^ 9 ≤ G^[3] g ∧ (G^[3] g) ^ 8 ≤ G^[40] g := by
  obtain ⟨-, -, -, h4, h5, h6Impl, -⟩ := hAlgebraMapIdentity_8 G hG
  have hT := h6Impl g
  refine ⟨h4 0 3 g g (by norm_num) le_rfl, h4 1 3 g g (by norm_num) le_rfl, hT, ?_⟩
  set T := G^[3] g with hTdef
  have h8Impl : 8 ≤ T := le_trans (by norm_num) hT
  calc T ^ 8 ≤ T ^ T := Nat.pow_le_pow_right (by omega) h8Impl
    _ ≤ G^[3 + 1] g := (h5 3 g T T le_rfl le_rfl).2.2.1
    _ ≤ G^[40] g := h4 4 40 g g (by norm_num) le_rfl

theorem powBoundInProof_446 (m T : ℕ) (hm : m ≤ T) (hT : 10 ^ 9 ≤ T) : 100 * (m + 2) ^ 5 ≤ T ^ 8 := by
  have h3 : 3200 ≤ T ^ 3 := le_trans (le_trans (by norm_num) hT) (Nat.le_self_pow (by norm_num) T)
  calc 100 * (m + 2) ^ 5 ≤ 100 * (2 * T) ^ 5 := by gcongr; omega
    _ = 3200 * T ^ 5 := by ring
    _ ≤ T ^ 3 * T ^ 5 := by gcongr
    _ = T ^ 8 := by ring

theorem etaleLamBound {M φ U : Type} [Fintype M] [Fintype φ] [Fintype U] (g Gg : ℕ) (H : ℝ)
    (hM : Fintype.card M ≤ g) (hφ : Fintype.card φ ≤ g) (hU : Fintype.card U ≤ g) (hH : 0 ≤ H)
    (etaleLam eyImpl : M → ℝ) (hConeEquivFrame : M × φ → ℝ) (euImpl : U → ℝ) (het : ∀ i, 0 ≤ etaleLam i) (hValueNonneg_46 : ∀ i, 0 ≤ eyImpl i)
    (hΦ : ∀ p, hConeEquivFrame p ≤ Gg * (1 + H + (etaleLam p.1 + eyImpl p.1)))
    (hu : ∀ u, euImpl u ≤ 2 * (g * (1 + ∑ p, hConeEquivFrame p))) :
    ∑ i, etaleLam i + (0 + (∑ i, eyImpl i + (∑ p, hConeEquivFrame p + ∑ u, euImpl u))) ≤
      ((1 + g * g * Gg + 2 * g * g * (1 + g * g * Gg) : ℕ) : ℝ) * (1 + H + ∑ i, (etaleLam i + eyImpl i)) := by
  set E := ∑ i, (etaleLam i + eyImpl i) with hE
  have hE0 : 0 ≤ E := Finset.sum_nonneg fun i _ => add_nonneg (het i) (hValueNonneg_46 i)
  have hR : 1 ≤ 1 + H + E := by linarith
  have hsplit : ∑ i, etaleLam i + ∑ i, eyImpl i = E := by rw [hE, Finset.sum_add_distrib]
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have hFInProof : (0 : ℝ) ≤ Gg := Nat.cast_nonneg Gg
  have hR0Impl : 0 ≤ 1 + H + E := by linarith
  have latticeInProof_18 : ∀ p, hConeEquivFrame p ≤ Gg * (1 + H + E) := by
    intro p
    have : etaleLam p.1 + eyImpl p.1 ≤ E := Finset.single_le_sum (f := fun i => etaleLam i + eyImpl i)
      (fun i _ => add_nonneg (het i) (hValueNonneg_46 i)) (Finset.mem_univ p.1)
    calc hConeEquivFrame p ≤ Gg * (1 + H + (etaleLam p.1 + eyImpl p.1)) := hΦ p
      _ ≤ Gg * (1 + H + E) := by gcongr
  have hCardEqBy_107 : ((Fintype.card (M × φ) : ℕ) : ℝ) ≤ g * g := by
    rw [Fintype.card_prod]; push_cast
    exact mul_le_mul (by exact_mod_cast hM) (by exact_mod_cast hφ) (Nat.cast_nonneg _) hg
  have hSumEqBy_9 : ∑ p, hConeEquivFrame p ≤ g * g * Gg * (1 + H + E) := by
    calc ∑ p, hConeEquivFrame p ≤ ∑ _p : M × φ, Gg * (1 + H + E) := Finset.sum_le_sum fun p _ => latticeInProof_18 p
      _ = (Fintype.card (M × φ) : ℝ) * (Gg * (1 + H + E)) := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
      _ ≤ (g * g) * (Gg * (1 + H + E)) := by gcongr
      _ = g * g * Gg * (1 + H + E) := by ring
  have hu' : ∀ u, euImpl u ≤ 2 * g * (1 + g * g * Gg) * (1 + H + E) := by
    intro u
    have h1 : 2 * (g * (1 + ∑ p, hConeEquivFrame p)) ≤ 2 * (g * (1 + g * g * Gg * (1 + H + E))) := by gcongr
    have h2 : (2 * g : ℝ) * 1 ≤ 2 * g * (1 + H + E) := mul_le_mul_of_nonneg_left hR (by positivity)
    nlinarith [hu u]
  have hLogEqBy_25 : ∑ u, euImpl u ≤ g * (2 * g * (1 + g * g * Gg) * (1 + H + E)) := by
    calc ∑ u, euImpl u ≤ ∑ _u : U, 2 * g * (1 + g * g * Gg) * (1 + H + E) :=
          Finset.sum_le_sum fun u _ => hu' u
      _ = (Fintype.card U : ℝ) * (2 * g * (1 + g * g * Gg) * (1 + H + E)) := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
      _ ≤ g * (2 * g * (1 + g * g * Gg) * (1 + H + E)) := by
          gcongr
  have hcast : ((1 + g * g * Gg + 2 * g * g * (1 + g * g * Gg) : ℕ) : ℝ) =
      1 + g * g * Gg + 2 * g * g * (1 + g * g * Gg) := by push_cast; ring
  rw [hcast]
  have hEle : E ≤ 1 + H + E := by linarith
  nlinarith [hsplit, hSumEqBy_9, hLogEqBy_25, hEle]

theorem addLePow_93 (g Gg T a b c d N : ℕ) (habcd : a + b + c + d ≤ g) (hgT : g ≤ T) (hGT : Gg ≤ T)
    (hT : 10 ^ 9 ≤ T) (hN : T ^ 8 ≤ N) :
    (g + 1) * (g + 1) + b * ((g + 1) * (g + 1)) + b * (g + 1) + d + a + (a + a * b + c + 1) ≤ N ∧
    3 * (g + 2) ^ 2 ≤ N ∧ Gg + Gg + b * (Gg + Gg) ≤ N ∧ c + c ≤ N ∧ g ≤ N ∧
    1 + g * g * Gg + 2 * g * g * (1 + g * g * Gg) ≤ N ∧
    (g + 1) * (g + 1) + b * ((g + 1) * (g + 1)) + b * (g + 1) + d ≤ N := by
  have hP := powBoundInProof_446 T T le_rfl hT
  have ha : a ≤ T := by omega
  have hb : b ≤ T := by omega
  have hc : c ≤ T := by omega
  have hd : d ≤ T := by omega
  have hQ : 100 * (T + 2) ^ 5 ≤ N := hP.trans hN
  have e5 : (T + 2) ^ 5 = T ^ 5 + 10 * T ^ 4 + 40 * T ^ 3 + 80 * T ^ 2 + 80 * T + 32 := by ring
  have h1 : (g + 1) * (g + 1) + b * ((g + 1) * (g + 1)) + b * (g + 1) + d + a +
      (a + a * b + c + 1) ≤
      (T + 1) * (T + 1) + T * ((T + 1) * (T + 1)) + T * (T + 1) + T + T + (T + T * T + T + 1) := by
    gcongr
  have h2 : 3 * (g + 2) ^ 2 ≤ 3 * (T + 2) ^ 2 := by gcongr
  have h3 : Gg + Gg + b * (Gg + Gg) ≤ T + T + T * (T + T) := by gcongr
  have h6Impl : 1 + g * g * Gg + 2 * g * g * (1 + g * g * Gg) ≤
      1 + T * T * T + 2 * T * T * (1 + T * T * T) := by
    gcongr
  have h7 : (g + 1) * (g + 1) + b * ((g + 1) * (g + 1)) + b * (g + 1) + d ≤
      (T + 1) * (T + 1) + T * ((T + 1) * (T + 1)) + T * (T + 1) + T := by gcongr
  have n1 := Nat.zero_le T
  have n2Impl := Nat.zero_le (T ^ 2)
  have toNNRealSubmodule := Nat.zero_le (T ^ 3)
  have powBoundInProof_3 := Nat.zero_le (T ^ 4)
  have addLePow := Nat.zero_le (T ^ 5)
  have mulLePow_4 := Nat.zero_le (T ^ 6)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine h1.trans (le_trans ?_ hQ); rw [e5]; ring_nf; linarith
  · refine h2.trans (le_trans ?_ hQ); rw [e5]; ring_nf; linarith
  · refine h3.trans (le_trans ?_ hQ); rw [e5]; ring_nf; linarith
  · refine le_trans ?_ hQ; rw [e5]; linarith
  · refine le_trans ?_ hQ; rw [e5]; linarith
  · refine h6Impl.trans (le_trans ?_ hQ); rw [e5]; ring_nf; linarith
  · refine h7.trans (le_trans ?_ hQ); rw [e5]; ring_nf; linarith

theorem algebraMapLeTotalDegree {σ R S : Type} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    (p : MvPolynomial σ R) : (MvPolynomial.map f p).totalDegree ≤ p.totalDegree := by
  unfold MvPolynomial.totalDegree
  exact Finset.sup_mono (MvPolynomial.support_map_subset _ _)

end Corollaries.Curves.HabcdZsmulOneTheory
