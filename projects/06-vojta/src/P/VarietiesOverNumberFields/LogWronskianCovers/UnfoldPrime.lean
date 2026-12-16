import P.VarietiesOverNumberFields.LogWronskianCovers.LogConditionCondition
import P.VarietiesOverNumberFields.LogWronskianCovers.UnfoldPoints
import P.EffectiveFunctionFields.DivisorialForms.BoundedDegree

noncomputable section
namespace Arithmetic.TowerBounds
open AbcStatement MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.DivisorialModels Arithmetic.ExplicitHeights

private def supportCoeff_2 {σ : Type} (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

private theorem supportCoeffEqCoeff {σ : Type} {P : MvPolynomial σ ℤ} {S : Finset (σ →₀ ℕ)}
    (h : P.support ⊆ S) : supportCoeff_2 P = ∑ m ∈ S, (P.coeff m).natAbs := by
  refine Finset.sum_subset h fun m _ hm => ?_
  rw [mem_support_iff, not_not] at hm
  rw [hm, Int.natAbs_zero]

private theorem supportCoeffBound_6 {σ : Type} (P Q : MvPolynomial σ ℤ) :
    supportCoeff_2 (P + Q) ≤ supportCoeff_2 P + supportCoeff_2 Q := by
  classical
  rw [supportCoeffEqCoeff (support_add (p := P) (q := Q)),
    supportCoeffEqCoeff (Finset.subset_union_left (s₂ := Q.support)),
    supportCoeffEqCoeff (Finset.subset_union_right (s₁ := P.support)),
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => by simpa using Int.natAbs_add_le (P.coeff m) (Q.coeff m)

private theorem supportCoeffLeNatAbs_2 {σ : Type} (m : σ →₀ ℕ) (c : ℤ) :
    supportCoeff_2 (monomial m c) = c.natAbs := by
  classical
  unfold supportCoeff_2
  rw [support_monomial]
  split_ifs with h
  · simp [h]
  · simp [coeff_monomial]

private theorem supportCoeffEqOne_3 {σ : Type} : supportCoeff_2 (1 : MvPolynomial σ ℤ) = 1 := by
  rw [← C_1, C_apply, supportCoeffLeNatAbs_2]; rfl

private theorem supportCoeffEqOne_8 {σ : Type} (a : σ) : supportCoeff_2 (X a : MvPolynomial σ ℤ) = 1 := by
  rw [show (X a : MvPolynomial σ ℤ) = monomial (Finsupp.single a 1) 1 from rfl, supportCoeffLeNatAbs_2]; rfl

private theorem supportCoeffBound_4 {σ ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    supportCoeff_2 (∑ j ∈ s, f j) ≤ ∑ j ∈ s, supportCoeff_2 (f j) := by
  classical
  refine Finset.induction_on s (by simp [supportCoeff_2]) fun a s ha ih => ?_
  rw [Finset.sum_insert ha, Finset.sum_insert ha]
  exact (supportCoeffBound_6 _ _).trans (Nat.add_le_add_left ih _)

private theorem supportCoeffBound_8 {σ : Type} (P Q : MvPolynomial σ ℤ) :
    supportCoeff_2 (P * Q) ≤ supportCoeff_2 P * supportCoeff_2 Q := by
  calc supportCoeff_2 (P * Q)
      = supportCoeff_2 (∑ a ∈ P.support, ∑ b ∈ Q.support,
          monomial (a + b) (P.coeff a * Q.coeff b)) := by
        congr 1
    _ ≤ ∑ a ∈ P.support, supportCoeff_2 (∑ b ∈ Q.support,
          monomial (a + b) (P.coeff a * Q.coeff b)) := supportCoeffBound_4 _ _
    _ ≤ ∑ a ∈ P.support, ∑ b ∈ Q.support, (P.coeff a * Q.coeff b).natAbs :=
        Finset.sum_le_sum fun a _ => (supportCoeffBound_4 _ _).trans
          (le_of_eq (Finset.sum_congr rfl fun b _ => supportCoeffLeNatAbs_2 _ _))
    _ = supportCoeff_2 P * supportCoeff_2 Q := by
        unfold supportCoeff_2
        rw [Finset.sum_mul]
        simp only [Int.natAbs_mul, Finset.mul_sum]

private theorem supportCoeffBound_10 {σ : Type} (P : MvPolynomial σ ℤ) (k : ℕ) :
    supportCoeff_2 (P ^ k) ≤ supportCoeff_2 P ^ k := by
  induction k with
  | zero => simp [supportCoeffEqOne_3]
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (supportCoeffBound_8 _ _).trans (Nat.mul_le_mul_right _ ih)

private theorem supportCoeffLeCard {σ ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    supportCoeff_2 (∏ j ∈ s, f j) ≤ ∏ j ∈ s, supportCoeff_2 (f j) := by
  classical
  refine Finset.induction_on s (by simp [supportCoeffEqOne_3]) fun a s ha ih => ?_
  rw [Finset.prod_insert ha, Finset.prod_insert ha]
  exact (supportCoeffBound_8 _ _).trans (Nat.mul_le_mul_left _ ih)

private theorem polynomialLeNatDegree {σ τ R : Type} [CommRing R] (P : MvPolynomial σ ℤ)
    (s : σ → MvPolynomial τ R) (hs : ∀ i, (s i).totalDegree ≤ 1) :
    (aeval s P).totalDegree ≤ P.totalDegree := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
  rw [aeval_monomial, MvPolynomial.algebraMap_apply]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  refine le_trans (Finset.sum_le_sum fun i _ => (totalDegree_pow _ _).trans (Nat.mul_le_mul_left (m i) (hs i)))
    (le_trans (le_of_eq ?_) (le_totalDegree hm))
  simp only [mul_one]
  rfl

private theorem boundedDegreeAeval_3 {σ τ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded g P)
    (s : σ → MvPolynomial τ ℤ) (hs : ∀ i, (s i).totalDegree ≤ 1 ∧ supportCoeff_2 (s i) ≤ 1) :
    Bounded g (aeval s P) := by
  refine ⟨(polynomialLeNatDegree P s fun i => (hs i).1).trans hP.1, ?_⟩
  show supportCoeff_2 _ ≤ _
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (supportCoeffBound_4 _ _).trans (le_trans (Finset.sum_le_sum fun m _ => ?_) hP.2)
  rw [aeval_monomial, algebraMap_eq]
  refine (supportCoeffBound_8 _ _).trans ?_
  rw [C_apply, supportCoeffLeNatAbs_2]
  refine le_trans (Nat.mul_le_mul_left _ ((supportCoeffLeCard _ _).trans ?_)) (le_of_eq (mul_one _))
  calc ∏ i ∈ m.support, supportCoeff_2 (s i ^ m i) ≤ ∏ i ∈ m.support, 1 :=
        Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _) fun i _ =>
          (supportCoeffBound_10 _ _).trans ((Nat.pow_le_pow_left (hs i).2 _).trans (le_of_eq (one_pow _)))
    _ = 1 := Finset.prod_const_one

private theorem evalEqAeval_34 {σ τ R L : Type} [CommRing R] [CommRing L] (ρ : R →+* L) (v : τ → L)
    (s : σ → MvPolynomial τ R) (f : MvPolynomial σ ℤ) :
    eval₂ ρ v (aeval s f) = aeval (fun i => eval₂ ρ v (s i)) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp; exact map_intCast (eval₂Hom ρ v) a
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

private theorem aevalIdentity_110 {σ τ L : Type} [CommRing L] (w : τ → L) (s : σ → MvPolynomial τ ℤ)
    (f : MvPolynomial σ ℤ) : aeval w (aeval s f) = aeval (fun i => aeval w (s i)) f :=
  evalEqAeval_34 (algebraMap ℤ L) w s f

private theorem aevalIdentity_43 {σ R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (v : σ → R)
    (H : MvPolynomial σ ℤ) : aeval (fun i => φ (v i)) H = φ (aeval v H) := by
  induction H using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

private theorem pderivEqAeval_4 {σ R : Type} [CommRing R] [DecidableEq σ] (θ : R) (i : σ)
    (Φ : MvPolynomial (Option σ) ℤ) :
    pderiv i (aeval (fun o : Option σ => o.elim (C θ) X) Φ : MvPolynomial σ R) =
      aeval (fun o : Option σ => o.elim (C θ) X) (pderiv (some i) Φ) := by
  induction Φ using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p o hp =>
    cases o with
    | none => simp [Derivation.leibniz, hp]
    | some j => simp [Derivation.leibniz, hp, pderiv_X, Pi.single_apply]; split_ifs <;> simp

private def commonInProof {L : Type} [One L] {n : ℕ} (v : Option (Fin n) → L) : Fin (n + 2) → L :=
  Fin.cons (α := fun _ => L) 1 (Fin.snoc (α := fun _ => L) (fun j => v (some j)) (v none))

private theorem commonEqOne {L : Type} [One L] {n : ℕ} (v : Option (Fin n) → L) : commonInProof v 0 = 1 := by
  simp [commonInProof]

private theorem lastIdentity_17 {L : Type} [One L] {n : ℕ} (v : Option (Fin n) → L) :
    commonInProof v (Fin.last _) = v none := by
  rw [← Fin.succ_last]; simp [commonInProof]

private theorem succIdentity_22 {L : Type} [One L] {n : ℕ} (v : Option (Fin n) → L) (j : Fin n) :
    commonInProof v j.succ.castSucc = v (some j) := by
  rw [← Fin.succ_castSucc]; simp [commonInProof]

private theorem castSuccIdentity_13 {L : Type} [One L] {n : ℕ} (v : Option (Fin n) → L) (j : Fin n) :
    commonInProof v j.castSucc.succ = v (some j) := by
  simp [commonInProof]

private theorem lastCasesSuccLast {n : ℕ} {p : Fin (n + 2) → Prop} (h0 : p 0) (hl : p (Fin.last _))
    (hs : ∀ j : Fin n, p j.succ.castSucc) (i : Fin (n + 2)) : p i := by
  refine Fin.cases h0 (fun k => ?_) i
  refine Fin.lastCases ?_ (fun j => ?_) k
  · rw [Fin.succ_last]; exact hl
  · rw [Fin.succ_castSucc]; exact hs j

private theorem elimEqU_2 {L : Type} [One L] {n : ℕ} (u : Fin (n + 2) → L) (hu : u 0 = 1) :
    commonInProof (fun o => o.elim (u (Fin.last _)) fun j => u j.succ.castSucc) = u := by
  funext i
  refine lastCasesSuccLast (p := fun i => commonInProof _ i = u i) ?_ ?_ (fun j => ?_) i
  · rw [commonEqOne, hu]
  · rw [lastIdentity_17]; rfl
  · rw [succIdentity_22]; rfl

private def mvPolynomialInProof_691 (n : ℕ) : Option (Fin (n + 2)) → MvPolynomial (Option (Option (Fin n))) ℤ :=
  fun o => o.elim (X none) (commonInProof fun o' => X (some o'))

private theorem mvPolynomialLeSupportCoeff_8 (n : ℕ) (o : Option (Fin (n + 2))) :
    (mvPolynomialInProof_691 n o).totalDegree ≤ 1 ∧ supportCoeff_2 (mvPolynomialInProof_691 n o) ≤ 1 := by
  cases o with
  | none => exact ⟨(totalDegree_X _).le, (supportCoeffEqOne_8 _).le⟩
  | some i =>
    refine lastCasesSuccLast (p := fun i => (mvPolynomialInProof_691 n (some i)).totalDegree ≤ 1 ∧
      supportCoeff_2 (mvPolynomialInProof_691 n (some i)) ≤ 1) ?_ ?_ (fun j => ?_) i
    · simp only [mvPolynomialInProof_691, Option.elim, commonEqOne, totalDegree_one, supportCoeffEqOne_3]; omega
    · simp only [mvPolynomialInProof_691, Option.elim, lastIdentity_17]
      exact ⟨(totalDegree_X _).le, (supportCoeffEqOne_8 _).le⟩
    · simp only [mvPolynomialInProof_691, Option.elim, succIdentity_22]
      exact ⟨(totalDegree_X _).le, (supportCoeffEqOne_8 _).le⟩

private theorem evalIdentity_404 {k L : Type} [Field k] [CommRing L] {n : ℕ} (θ : k)
    (Φ : MvPolynomial (Option (Fin (n + 2))) ℤ) (ρ : k →+* L) (v : Option (Fin n) → L) :
    eval₂ ρ v (aeval (fun o : Option (Option (Fin n)) => o.elim (C θ) X) (aeval (mvPolynomialInProof_691 n) Φ)) =
      eval₂ ρ (commonInProof v) (aeval (fun o : Option (Fin (n + 2)) => o.elim (C θ) X) Φ) := by
  rw [evalEqAeval_34, aevalIdentity_110, evalEqAeval_34]
  refine congrArg (fun w => aeval w Φ) (funext fun o => ?_)
  cases o with
  | none => simp [mvPolynomialInProof_691]
  | some i =>
    refine lastCasesSuccLast (p := fun i => aeval (fun o => eval₂ ρ v (Option.elim o (C θ) X))
      (mvPolynomialInProof_691 n (some i)) = eval₂ ρ (commonInProof v) (Option.elim (some i) (C θ) X)) ?_ ?_ (fun j => ?_) i
    · simp [mvPolynomialInProof_691, commonEqOne]
    · simp [mvPolynomialInProof_691, lastIdentity_17]
    · simp [mvPolynomialInProof_691, succIdentity_22, castSuccIdentity_13]

private theorem valueEqZero_1004 {k : Type} [Field k] [Infinite k] {n N : ℕ}
    {Ψ : MvPolynomial (Fin (n + 2)) k} (hΨ : Ψ.IsHomogeneous N)
    (h : ∀ u : Fin (n + 2) → k, u 0 = 1 → eval u Ψ = 0) : Ψ = 0 := by
  have hX : X 0 * Ψ = 0 := by
    apply MvPolynomial.funext
    intro w
    rw [map_mul, eval_X, map_zero]
    by_cases hw : w 0 = 0
    · rw [hw, zero_mul]
    have hu : w = w 0 • fun i => w i / w 0 := by
      funext i; simp only [Pi.smul_apply, smul_eq_mul]; field_simp
    have h2 := PairForm.evalIdentity_96 hΨ (RingHom.id k) (w 0) fun i => w i / w 0
    rw [← hu] at h2
    have h3 : eval (fun i => w i / w 0) Ψ = 0 := h _ (div_self hw)
    change w 0 * eval₂ (RingHom.id k) w Ψ = 0
    rw [h2]
    change w 0 * (w 0 ^ N * eval (fun i => w i / w 0) Ψ) = 0
    rw [h3, mul_zero, mul_zero]
  exact (mul_eq_zero.1 hX).resolve_left (X_ne_zero _)

private theorem evalIdentity_348 {k : Type} [Field k] {n : ℕ} (p : MvPolynomial (Fin (n + 2)) k) :
    ∃ (D : ℕ) (H : MvPolynomial (Fin (n + 2)) k), H.IsHomogeneous D ∧
      ∀ (L : Type) [CommRing L] (ρ : k →+* L) (u : Fin (n + 2) → L), u 0 = 1 →
        eval₂ ρ u H = eval₂ ρ u p := by
  refine ⟨p.totalDegree, ∑ d ∈ Finset.range (p.totalDegree + 1),
    X 0 ^ (p.totalDegree - d) * homogeneousComponent d p, ?_, ?_⟩
  · refine IsHomogeneous.sum _ _ _ fun d hd => ?_
    have hd' : d ≤ p.totalDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
    have := (isHomogeneous_X_pow (R := k) (0 : Fin (n + 2)) (p.totalDegree - d)).mul
      (homogeneousComponent_isHomogeneous d p)
    rwa [Nat.sub_add_cancel hd'] at this
  · intro L _ ρ u hu
    conv_rhs => rw [← sum_homogeneousComponent p]
    simp [hu]

private theorem oMembership_24 {K : Type} [Field K] {m : ℕ} (O : ValuationSubring K) (x : Fin (m + 1) → K)
    (hx : ∀ b, x b ≠ 0) : ∃ b, ∀ i, x i / x b ∈ O := by
  obtain ⟨b, -, hb⟩ := Finset.exists_max_image Finset.univ (fun i => O.valuation (x i)) ⟨0, Finset.mem_univ _⟩
  refine ⟨b, fun i => ?_⟩
  have hvb : O.valuation (x b) ≠ 0 := (Valuation.ne_zero_iff _).2 (hx b)
  rw [← ValuationSubring.valuation_le_one_iff, div_eq_mul_inv, map_mul, map_inv₀]
  calc O.valuation (x i) * (O.valuation (x b))⁻¹ ≤ O.valuation (x b) * (O.valuation (x b))⁻¹ :=
        by gcongr ?_ * _; exact hb i (Finset.mem_univ _)
    _ = 1 := mul_inv_cancel₀ hvb

private theorem boundedDegree_8 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded g P) (h : g ≤ g') :
    Bounded g' P := (boundedDegree_2 σ σ g g' P P).1 h hP

private theorem boundedDegreeMvPolynomial_59 {σ : Type} (a : σ) : Bounded 1 (X a : MvPolynomial σ ℤ) :=
  (boundedDegree_2 σ σ 1 1 0 0).2.2.1 a

private theorem boundedDegreeMvPolynomial_35 {σ : Type} (g : ℕ) : Bounded g (1 : MvPolynomial σ ℤ) := by
  have := (boundedDegree_2 σ σ g g 1 1).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)
  rwa [C_1] at this

private theorem boundedDegree_52 {σ : Type} (a : σ) {Q : MvPolynomial σ ℤ} (hQ : Bounded 1 Q) :
    Bounded 2 (X a - Q) := by
  rw [sub_eq_add_neg]
  exact (boundedDegree_2 σ σ 1 1 (X a) (-Q)).2.2.2.2.2.1 (boundedDegreeMvPolynomial_59 a) ((boundedDegree_2 σ σ 1 1 Q Q).2.2.2.2.1 hQ)

private theorem boundedDegree_25 {σ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded g P)
    (hQ : Bounded g' Q) : Bounded (g + g') (P * Q) := (boundedDegree_2 σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

private theorem boundedDegreeMvPolynomial_60 {σ : Type} {n : ℕ} (t : Fin n → σ) :
    Bounded n (∏ l, (X (t l) : MvPolynomial σ ℤ)) := by
  have := ((boundedDegree_2 σ (Fin n) 1 1 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 Finset.univ (fun l => X (t l))
    fun l _ => boundedDegreeMvPolynomial_59 (t l)).2
  simpa using this

private theorem boundedDegreePderiv_3 {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded g P) (i : σ) :
    Bounded (2 * g) (pderiv i P) := (boundedDegree_2 σ σ g g P P).2.2.2.2.2.2.2.2.1 hP i

private theorem boundedDegreeRename_7 {σ τ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded g P) (f : σ → τ) :
    Bounded g (rename f P) := (boundedDegree_2 σ τ g g P P).2.2.2.2.2.2.2.2.2.1 hP f

private def pairSnoc (P : Pair) (z : Fin (P.n + 2) → P.K) (t : P.K) (hz0Impl : z 0 = 1) (hz : ∀ i, z i ≠ 0)
    (ht : t ≠ 0) (hadj : IntermediateField.adjoin ℚ (Set.range (Fin.snoc (α := fun _ => P.K) z t)) = ⊤) :
    Pair where
  K := P.K
  M := P.n + 2
  x := Fin.snoc (α := fun _ => P.K) z t
  x_zero := by rw [← Fin.castSucc_zero, Fin.snoc_castSucc]; exact hz0Impl
  x_ne b := by
    refine Fin.lastCases ?_ (fun i => ?_) b
    · rw [Fin.snoc_last]; exact ht
    · rw [Fin.snoc_castSucc]; exact hz i
  hIntermediateFieldEqTop := hadj
  n := P.n
  aevalEqPolynomial := P.aevalEqPolynomial
  r := 1
  g _ := 1
  deg _ := 0
  homogeneous _ := isHomogeneous_one _ _
  proper := ⟨0, by simp⟩

theorem unfoldPrime : PairErrCondition := by
  unfold PairErrCondition NumberFieldMvPolynomialCondition_91
  intro prime model residue primeModel explicitInequalities_2 A e err lang g k _ _ θ n N Φ Ψ hadj hValuePos_26 hθ hΦ hn hnN hhom hsmImpl
    F _ _ _ x hx hx0
  have hΨ : Ψ = aeval (fun o : Option (Fin (n + 2)) => o.elim (C θ) X) Φ := rfl
  clear_value Ψ
  beta_reduce
  haveI : Infinite k := Infinite.of_injective (Nat.cast : ℕ → k) Nat.cast_injective
  have hGcdEqLeOfDvd : g + 2 ≤ (g + 2) ^ 6 := Nat.le_self_pow (by norm_num) _
  have hPowIdentity_521 : 2 * g ≤ (g + 2) ^ 6 :=
    calc 2 * g ≤ (g + 2) ^ 2 := by nlinarith
      _ ≤ (g + 2) ^ 6 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hXIdentity_4 : Ψ ≠ 0 := by
    rintro rfl
    have := hsmImpl (fun _ => 1) fun i => by simp
    exact one_ne_zero (congrFun this 0)
  have hN2 : 2 ≤ N := by omega
  have hUnivGtGood_2 : N ≤ g := by
    rw [← hhom.totalDegree hXIdentity_4, hΨ]
    refine (polynomialLeNatDegree Φ _ fun o => ?_).trans hΦ.1
    cases o with
    | none => simp
    | some i => exact (totalDegree_X _).le
  have hprime : Prime Ψ := prime k (n + 2) N Ψ (by omega) (by omega) hhom hsmImpl
  have hlast : pderiv (Fin.last _) Ψ ≠ 0 := PairForm.pderivNeZero_2 hhom hN2 hsmImpl _
  obtain ⟨P, h, ⟨W⟩⟩ := model k n N Ψ hN2 hhom hprime hlast
  subst h
  have hAevalIdentity_4 : ∀ h : P.n + 2 = P.n + 2, rename (Fin.cast h) Ψ = Ψ := fun h => by
    rw [Fin.cast_refl]; exact rename_id_apply Ψ
  rw [hAevalIdentity_4] at W
  have hEvalEqSpecIdentity : eval₂ W.ι W.z Ψ = 0 := (W.specIdentity N Ψ hhom).2 dvd_rfl
  have hD0 : eval₂ W.ι W.z (pderiv (Fin.last _) Ψ) ≠ 0 := by
    intro h0
    obtain ⟨q, hq⟩ := (W.specIdentity (N - 1) _ hhom.pderiv).1 h0
    have hq0Impl : q ≠ 0 := by rintro rfl; rw [mul_zero] at hq; exact hlast hq
    have h1 := hhom.pderiv.totalDegree hlast
    rw [hq, totalDegree_mul_of_isDomain hprime.ne_zero hq0Impl, hhom.totalDegree hprime.ne_zero] at h1
    omega
  have hz : ∀ i, W.z i ≠ 0 := by
    intro i
    obtain ⟨b, hb⟩ := W.gEqInl i
    have := P.x_ne b
    rw [W.inlEqValueNonpos_2, hb] at this
    exact right_ne_zero_of_mul this
  have hMapNeZeroDistinct_5 : W.ι θ ≠ 0 := (map_ne_zero W.ι).2 hValuePos_26
  have hIntermediateFieldEqTop_5 : IntermediateField.adjoin ℚ (Set.range (Fin.snoc (α := fun _ => P.K) W.z (W.ι θ))) = ⊤ := by
    rw [eq_top_iff, ← P.hIntermediateFieldEqTop, IntermediateField.adjoin_le_iff]
    rintro _ ⟨b, rfl⟩
    rw [W.inlEqValueNonpos_2 b]
    refine mul_mem ?_ (IntermediateField.subset_adjoin _ _ ⟨(W.e b).castSucc, by simp⟩)
    have hγ : W.γ b ∈ IntermediateField.adjoin ℚ {θ} := by rw [hadj]; trivial
    have h1 : W.ι.toRatAlgHom (W.γ b) ∈ (IntermediateField.adjoin ℚ {θ}).map W.ι.toRatAlgHom :=
      (IntermediateField.mem_map _).2 ⟨_, hγ, rfl⟩
    rw [IntermediateField.adjoin_map, Set.image_singleton] at h1
    refine IntermediateField.adjoin_le_iff.2 ?_ h1
    rw [Set.singleton_subset_iff]
    exact IntermediateField.subset_adjoin _ _ ⟨Fin.last _, by rw [Fin.snoc_last]; rfl⟩
  set D := eval₂ W.ι W.z (pderiv (Fin.last _) Ψ) with hD
  obtain ⟨f, hf⟩ : ∃ f : Fin (P.n + 1) → P.K, ∀ i, f i = W.z i.castSucc / D := ⟨_, fun _ => rfl⟩
  have hZZero_3 : ∀ i, ValuationSubringIsDivisorial P 1 0 (f i) := fun i => by
    rw [hf]; exact explicitInequalities_2 P _ (residue k P N Ψ W hnN hhom hsmImpl (Fin.castSucc i))
  set P' := pairSnoc P W.z (W.ι θ) W.z_zero hz hMapNeZeroDistinct_5 hIntermediateFieldEqTop_5
  obtain ⟨T, hT⟩ : ∃ T : Fin P.n → Fin (P.n + 2 + 1), ∀ l, T l = l.succ.castSucc.castSucc :=
    ⟨_, fun _ => rfl⟩
  have hxc : ∀ i, P'.x i.castSucc = W.z i := fun i => Fin.snoc_castSucc (α := fun _ => P.K) _ _ i
  have hLeTransIdentity_46 : ∀ i : Fin P'.M, P'.x i.castSucc = W.z i := fun i => Fin.snoc_castSucc (α := fun _ => P.K) _ _ i
  have hxl : P'.x (Fin.last _) = W.ι θ := Fin.snoc_last (α := fun _ => P.K) _ _
  have hxTImpl : P'.x ∘ T = fun l => W.z l.succ.castSucc := by funext l; show P'.x (T l) = _; rw [hT, hxc]
  have hv1 : ∀ (O : ValuationSubring P.K) (b : Fin (P.M + 1)),
      ∃ j, O.valuation (aeval (fun i => P.x i / P.x b) (P.g j)) = 1 := fun O b => by
    obtain ⟨j, -⟩ := P.proper; exact ⟨j, by rw [W.empty j, map_one, Valuation.map_one]⟩
  have hdivImpl : ∀ i, ValuationSubringIsDivisorial P' 1 0 (f i) := by
    intro i O b' hO _
    obtain ⟨b, hb⟩ := oMembership_24 O P.x P.x_ne
    obtain ⟨u, hu0, hfu, hunit⟩ := hZZero_3 i O b hO hb
    refine ⟨u, hu0, ?_, fun _ => hunit (hv1 O b)⟩
    rw [pow_zero, one_mul, pow_one] at hfu ⊢
    exact hfu
  have hAlgebraicIndependentIdentity_10 : AlgebraicIndependent ℚ (fun l : Fin P.n => W.z l.succ.castSucc) :=
    PairForm.algebraicIndependent_5 _ (fun j => P.aevalEqPolynomial j) fun i j => W.dual i j
  have hind : AlgebraicIndependent ℚ (fun i : Fin P.n => f i.succ / f 0) := by
    have : (fun i : Fin P.n => f i.succ / f 0) = fun i => W.z i.succ.castSucc := by
      funext i
      rw [hf, hf, Fin.castSucc_zero, W.z_zero, div_div_div_cancel_right₀ hD0, div_one]
    rw [this]; exact hAlgebraicIndependentIdentity_10
  have latticeInProof_18 : Bounded g (aeval (mvPolynomialInProof_691 P.n) Φ) := boundedDegreeAeval_3 hΦ _ (mvPolynomialLeSupportCoeff_8 P.n)
  have hMapNeZeroIffDistinct_3 : aeval (fun o : Option (Option (Fin P.n)) => o.elim (C θ) X) (aeval (mvPolynomialInProof_691 P.n) Φ) ≠ 0 := by
    intro h0
    apply hXIdentity_4
    refine valueEqZero_1004 hhom fun u hu => ?_
    have := evalIdentity_404 θ Φ (RingHom.id k) (fun o => o.elim (u (Fin.last _)) fun j => u j.succ.castSucc)
    rw [h0, eval₂_zero, elimEqU_2 u hu, ← hΨ] at this
    exact this.symm
  obtain ⟨H, hH0, boundedDegree_138, hdvd⟩ := primeModel g k (Option (Fin P.n)) θ _ hθ latticeInProof_18 hMapNeZeroIffDistinct_3
  have cardFinset : aeval (fun o : Option (Fin P.n) => o.elim (W.z (Fin.last _)) fun j => W.z j.succ.castSucc) H = 0 := by
    obtain ⟨r, hr⟩ := hdvd
    have h1 := congrArg
      (eval₂ W.ι (fun o : Option (Fin P.n) => o.elim (W.z (Fin.last _)) fun j => W.z j.succ.castSucc)) hr
    rw [eval₂_mul, evalIdentity_404, elimEqU_2 _ W.z_zero, ← hΨ, hEvalEqSpecIdentity, zero_mul, eval₂_map] at h1
    rw [aeval_def, show algebraMap ℤ P.K = W.ι.comp (Int.castRingHom k) from Subsingleton.elim _ _]
    exact h1
  have hrel : ∀ b, AlgOfSize ((g + 2) ^ 6) (P'.x ∘ T) (P'.x b) := by
    rw [hxTImpl]
    intro b
    refine Fin.lastCases ?_ (fun i => ?_) b
    · rw [hxl]
      obtain ⟨H, hH0, boundedDegree_138, hUniqueAlgEquiv_4⟩ := hθ
      unfold AlgOfSize Exceptional
      refine ⟨rename (fun _ => none) H, fun h0 => hH0 (rename_injective _ (fun a b _ => Subsingleton.elim a b)
        (by rw [h0, map_zero])), boundedDegree_8 (boundedDegreeRename_7 boundedDegree_138 _) (by omega), ?_⟩
      rw [aeval_rename]
      have h1 := aevalIdentity_43 W.ι (fun _ => θ) H
      rw [hUniqueAlgEquiv_4, map_zero] at h1
      exact h1
    · rw [hLeTransIdentity_46]
      refine lastCasesSuccLast (p := fun i => AlgOfSize ((g + 2) ^ 6) (fun l : Fin P.n => W.z l.succ.castSucc) (W.z i))
        ?_ ?_ (fun j => ?_) i
      · rw [W.z_zero]
        unfold AlgOfSize Exceptional
        exact ⟨X none - 1, fun h0 => by simpa using congrArg (eval fun _ => (0 : ℤ)) h0,
          boundedDegree_8 (boundedDegree_52 none (boundedDegreeMvPolynomial_35 1)) (by omega), by simp⟩
      · unfold AlgOfSize Exceptional
        exact ⟨H, hH0, boundedDegree_8 boundedDegree_138 le_rfl, cardFinset⟩
      · unfold AlgOfSize Exceptional
        exact ⟨X none - X (some j), fun h0 => by simpa using congrArg (eval fun o => o.elim (1 : ℤ) fun _ => 0) h0,
          boundedDegree_8 (boundedDegree_52 none (boundedDegreeMvPolynomial_59 (some j))) (by omega), by simp⟩
  have hJ0Impl : P.matrixDet (fun l => W.z l.succ.castSucc) = ∏ l : Fin P.n, (W.z l.succ.castSucc)⁻¹ := by
    show (Matrix.of fun a b => P.aevalEqPolynomial b (W.z a.succ.castSucc) / W.z a.succ.castSucc).det = _
    rw [← Matrix.det_diagonal]
    congr 1
    ext a b
    rw [Matrix.of_apply, W.dual, Matrix.diagonal_apply]
    split_ifs <;> simp
  have hJImpl : P'.matrixDet (P'.x ∘ T) = ∏ l : Fin P.n, (W.z l.succ.castSucc)⁻¹ :=
    (congrArg P.matrixDet hxTImpl).trans hJ0Impl
  obtain ⟨bp, hbpImpl⟩ : ∃ bp : MvPolynomial (Fin (P.n + 2 + 1)) ℤ, bp = rename
      (fun o : Option (Fin (P.n + 2)) => o.elim (Fin.last (P.n + 2)) Fin.castSucc) (pderiv (some (Fin.last _)) Φ) :=
    ⟨_, rfl⟩
  have hb : aeval P'.x bp = D := by
    rw [hbpImpl]
    show aeval (Fin.snoc (α := fun _ => P.K) W.z (W.ι θ)) (rename
      (fun o : Option (Fin (P.n + 2)) => o.elim (Fin.last (P.n + 2)) Fin.castSucc) (pderiv (some (Fin.last _)) Φ)) = D
    have hpd : pderiv (Fin.last _) Ψ =
        aeval (fun o : Option (Fin (P.n + 2)) => o.elim (C θ) X) (pderiv (some (Fin.last _)) Φ) := by
      rw [hΨ, pderivEqAeval_4]
    rw [aeval_rename, hD, hpd, evalEqAeval_34]
    refine congrArg (fun w => aeval w _) (funext fun o => ?_)
    cases o with
    | none => simp
    | some j => simp
  have distCone : QuotOfSizeMatrixDetCondition ((g + 2) ^ 6) P' T 1 0 f := by
    unfold QuotOfSizeMatrixDetCondition AlgebraicIndependentAlgOfSize
    refine ⟨⟨?_, ?_, hrel, fun _ => boundedDegreeMvPolynomial_35 _⟩, ?_, fun i => ?_⟩
    · show P.n + 2 + 1 ≤ _; omega
    · have h := hAlgebraicIndependentIdentity_10; rw [← hxTImpl] at h; exact h
    · show 1 + 0 + (P.n + 1) ≤ _; omega
    · unfold QuotOfSize
      refine ⟨X (Fin.castSucc (n := P.n + 2) i.castSucc) * ∏ l, X (T l), bp,
        boundedDegree_8 (boundedDegree_25 (boundedDegreeMvPolynomial_59 _) (boundedDegreeMvPolynomial_60 T)) (by omega),
        by rw [hbpImpl]; exact boundedDegree_8 (boundedDegreeRename_7 (boundedDegreePderiv_3 hΦ _) _) hPowIdentity_521, by rw [hb]; exact hD0, ?_⟩
      rw [hb, pow_one, hf]
      erw [hJImpl]
      show D * (W.z i.castSucc / D / ∏ l : Fin P.n, (W.z l.succ.castSucc)⁻¹) =
        aeval (Fin.snoc (α := fun _ => P.K) W.z (W.ι θ))
          (X (Fin.castSucc (n := P.n + 2) i.castSucc) * ∏ l, X (T l) : MvPolynomial (Fin (P.n + 2 + 1)) ℤ)
      have hA : aeval (Fin.snoc (α := fun _ => P.K) W.z (W.ι θ)) (X (Fin.castSucc (n := P.n + 2) i.castSucc) *
          ∏ l, X (T l) : MvPolynomial (Fin (P.n + 2 + 1)) ℤ) =
          W.z i.castSucc * ∏ l : Fin P.n, W.z l.succ.castSucc := by
        simp only [map_mul, map_prod, aeval_X, hT, Fin.snoc_castSucc]
      refine Eq.trans ?_ hA.symm
      rw [Finset.prod_inv_distrib]
      have hprodImpl : ∏ l : Fin P.n, W.z l.succ.castSucc ≠ 0 := Finset.prod_ne_zero_iff.2 fun l _ => hz _
      field_simp
  set y : Fin (P.n + 2 + 1) → F := Fin.snoc (α := fun _ => F) (fun i => x i / x 0) (algebraMap k F θ) with hy
  have hspec : Specialises P'.x y := by
    show ∀ p : MvPolynomial (Fin (P.n + 2 + 1)) ℤ, aeval (Fin.snoc (α := fun _ => P.K) W.z (W.ι θ)) p = 0 →
      aeval y p = 0
    intro p hp
    obtain ⟨Dg, H, hH, mvPolynomialEval_43⟩ := evalIdentity_348
      (aeval (Fin.snoc (α := fun _ => MvPolynomial (Fin (P.n + 2)) k) X (C θ)) p)
    have hq : ∀ (L : Type) [CommRing L] (ρ : k →+* L) (v : Fin (P.n + 2) → L),
        eval₂ ρ v (aeval (Fin.snoc (α := fun _ => MvPolynomial (Fin (P.n + 2)) k) X (C θ)) p) =
          aeval (Fin.snoc (α := fun _ => L) v (ρ θ)) p := by
      intro L _ ρ v
      rw [evalEqAeval_34]
      refine congrArg (fun w => aeval w p) (funext fun j => ?_)
      refine Fin.lastCases ?_ (fun j => ?_) j <;> simp
    have hHsizeIdentity_2 : eval₂ W.ι W.z H = 0 := by
      rw [mvPolynomialEval_43 _ W.ι W.z W.z_zero, hq]
      exact hp
    obtain ⟨r, hr⟩ := (W.specIdentity Dg H hH).1 hHsizeIdentity_2
    have hxH : aeval x H = 0 := by rw [hr, map_mul, hx, zero_mul]
    have hu0 : (fun i => x i / x 0) 0 = 1 := div_self hx0
    have hxu : (x 0 • fun i => x i / x 0) = x := by
      funext i; simp only [Pi.smul_apply, smul_eq_mul]; field_simp
    have h2 := PairForm.evalIdentity_96 hH (algebraMap k F) (x 0) fun i => x i / x 0
    rw [hxu, ← aeval_def, hxH, mvPolynomialEval_43 F (algebraMap k F) (fun i => x i / x 0) hu0,
      hq F (algebraMap k F) (fun i => x i / x 0)] at h2
    exact (mul_eq_zero.1 h2.symm).resolve_left (pow_ne_zero _ hx0)
  have hyT : y ∘ T = fun l => x l.succ.castSucc / x 0 := by
    funext l; show y (T l) = _; rw [hT, hy, Fin.snoc_castSucc]
  have htc : P'.heightOneSpectrumValuation y = 0 := by
    unfold Pair.heightOneSpectrumValuation
    rw [finsum_eq_zero_of_forall_eq_zero, zero_div]
    intro v
    simp only [finsum_eq_if, ite_eq_right_iff]
    intro hvImpl
    obtain ⟨b, hb⟩ := hvImpl ⟨0, Nat.one_pos⟩
    rw [show P'.g ⟨0, Nat.one_pos⟩ = 1 from rfl, show P'.deg ⟨0, Nat.one_pos⟩ = 0 from rfl, map_one, map_one,
      pow_zero] at hb
    exact absurd hb (lt_irrefl _)
  have hxy : Height.logHeight x ≤ Height.logHeight y := by
    have h1 : x = x 0 • (y ∘ Fin.castSucc) := by
      funext i; simp only [Pi.smul_apply, smul_eq_mul, Function.comp_apply, hy, Fin.snoc_castSucc]
      field_simp
    calc Height.logHeight x = Height.logHeight (y ∘ Fin.castSucc) := by
          conv_lhs => rw [h1]
          exact Height.logHeight_smul_eq_logHeight _ hx0
      _ ≤ Height.logHeight y := Height.logHeight_comp_le _ _
  rcases lang ((g + 2) ^ 6) P' T 1 f distCone hdivImpl hind F y hspec with hex | hle
  · left
    exact (congrArg (fun w : Fin P.n → F => Exceptional (e ((g + 2) ^ 6) (Module.finrank ℚ F)) w) hyT).mp hex
  · right
    rw [htc, mul_zero, zero_add] at hle
    exact (div_le_div_of_nonneg_right hxy (Nat.cast_nonneg _)).trans hle

end Arithmetic.TowerBounds
